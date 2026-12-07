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

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.MainOrbitalStabilization
public import Papers.arxiv_2109_06724.TargetPotentialWell
public import Papers.arxiv_2109_06724.UnderactuatedMechanical

/-!
# Multiple Isolated Potential Wells and Well-Trapped Global Forward Flows

Formalizes multiple isolated potential minima and global forward
existence, uniqueness, well trapping, and orbital attractivity on local potential wells from
Section 3 of Romero and Yi (`arXiv:2109.06724v2`):

- `IIOrbitalDesign.wellEnergyBound`, `IIOrbitalDesign.wellEnergyBound_def`: closed-loop Bernoulli
  comparison energy bound `R_max`.
- `LocalPotentialWell`, `IIOrbitalDesign.canonicalWell`,
  `LocalPotentialWell.strictAnti_strictMono`,
  `LocalPotentialWell.closedLoop_periodic_orbit_in_well`, `LocalPotentialWell.well_trapped`:
  periodic-orbit lifting and well-trapped orbital stabilization on any strict local well.
- `LocalPotentialWell.existsUnique_well_trapped_trajectory`: global forward trajectory existence
  and uniqueness on `[0, ∞)` via compact trapping
  (`ODE.existsUnique_globalForward_of_compactTrapping`).
- `multiple_minima_disjoint_periodic_orbits`, `IIOrbitalDesign.periodic_localPotentialWell`,
  `multiWellPendubot_disjoint_orbits`, `multiWellPendubot_distinct_mod_two_pi_wells`,
  `samplePendubot_offManifold_global_trajectory_exists`:
  simultaneous disjoint periodic orbits across multiple wells (including distinct minima modulo
  `2π` on `AddCircle (2 * Real.pi)`) and unconditional off-manifold global trajectory existence
  on a `2π`-periodic Pendubot model.

## Source correspondence

- Section 3 (`\label{sec4}`, Proposition 2 `\label{pro2}`, Remark 3 `\label{remark:minima}`, lines
  548–874) of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

/-- Energy comparison upper bound `R_max` from the closed-loop Bernoulli inequality. -/
noncomputable def wellEnergyBound (γ₁ γ₂ : ℝ) (x₀ : StateVec 4)
    (m_min M_ratio M_gradU M_dK r₀ : ℝ) : ℝ :=
  let Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2))
  let M_r := max M_ratio 0
  let a₁ := 2 * M_r ^ 2 * max M_dK 0 * Z₀
  let a₂ := M_r * (max M_gradU 0 * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
  let k₁ := dampedOscillatorDecayRate γ₁ γ₂ / 2
  ((Real.sqrt r₀ + (Real.sqrt (2 / m_min) * a₂) / (2 * k₁)) *
    Real.exp (((2 / m_min) * a₁) / (2 * k₁))) ^ 2

theorem wellEnergyBound_def (γ₁ γ₂ : ℝ) (x₀ : StateVec 4)
    (m_min M_ratio M_gradU M_dK r₀ : ℝ) :
    design.wellEnergyBound γ₁ γ₂ x₀ m_min M_ratio M_gradU M_dK r₀ =
      let Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2))
      let M_r := max M_ratio 0
      let a₁ := 2 * M_r ^ 2 * max M_dK 0 * Z₀
      let a₂ := M_r * (max M_gradU 0 * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
      let k₁ := dampedOscillatorDecayRate γ₁ γ₂ / 2
      ((Real.sqrt r₀ + (Real.sqrt (2 / m_min) * a₂) / (2 * k₁)) *
        Real.exp (((2 / m_min) * a₁) / (2 * k₁))) ^ 2 := by rfl

end IIOrbitalDesign

section MultipleMinima

/-- A strict local potential well `[a_min, b_min] ⊆ design.dom` around an isolated minimum
`ξ₁_star` of `design.U_fn`, sharing the same mechanical system and controller `design`. -/
structure LocalPotentialWell {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys) where
  /-- Left endpoint of the local potential well. -/
  a_min : ℝ
  /-- Local minimum coordinate `ξ₁_star ∈ (a_min, b_min)`. -/
  ξ₁_star : ℝ
  /-- Right endpoint of the local potential well. -/
  b_min : ℝ
  /-- Inclusion `[a_min, b_min] ⊆ design.dom`. -/
  Icc_sub_dom : Set.Icc a_min b_min ⊆ design.dom
  /-- Strict ordering `a_min < ξ₁_star`. -/
  a_min_lt : a_min < ξ₁_star
  /-- Strict ordering `ξ₁_star < b_min`. -/
  lt_b_min : ξ₁_star < b_min
  /-- Strict decrease of `U_fn` on `(a_min, ξ₁_star)`. -/
  U_deriv_neg_left : ∀ x₁ ∈ Set.Ioo a_min ξ₁_star,
    (sys.gradU_V x₁ (design.K_fn x₁) / design.s_fn x₁) * design.m_fn x₁ < 0
  /-- Strict increase of `U_fn` on `(ξ₁_star, b_min)`. -/
  U_deriv_pos_right : ∀ x₁ ∈ Set.Ioo ξ₁_star b_min,
    0 < (sys.gradU_V x₁ (design.K_fn x₁) / design.s_fn x₁) * design.m_fn x₁

/-- The primary well `[design.a_min, design.b_min]` packaged as a `LocalPotentialWell`. -/
def IIOrbitalDesign.canonicalWell {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) : LocalPotentialWell design :=
  ⟨design.a_min, design.ξ₁_star, design.b_min, design.Icc_sub_dom, design.a_min_lt,
    design.lt_b_min, design.U_deriv_neg_left, design.U_deriv_pos_right⟩

@[simp] theorem IIOrbitalDesign.canonicalWell_a_min {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) : design.canonicalWell.a_min = design.a_min := by rfl

@[simp] theorem IIOrbitalDesign.canonicalWell_b_min {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) : design.canonicalWell.b_min = design.b_min := by rfl

@[simp] theorem IIOrbitalDesign.canonicalWell_ξ₁_star {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) : design.canonicalWell.ξ₁_star = design.ξ₁_star := by rfl

namespace LocalPotentialWell

variable {sys : Underactuated2DOFSystem} {design : IIOrbitalDesign sys}
  (w : LocalPotentialWell design)

/-- Monotonicity, barrier positivity, and local lower bound `U(ξ₁_star) ≤ U(x₁)` on
`[w.a_min, w.b_min]`. -/
theorem strictAnti_strictMono :
    StrictAntiOn design.U_fn (Set.Icc w.a_min w.ξ₁_star) ∧
      StrictMonoOn design.U_fn (Set.Icc w.ξ₁_star w.b_min) ∧
      design.U_fn w.ξ₁_star < min (design.U_fn w.a_min) (design.U_fn w.b_min) ∧
      ∀ x₁ ∈ Set.Icc w.a_min w.b_min, design.U_fn w.ξ₁_star ≤ design.U_fn x₁ := by
  obtain ⟨hL, hR, hbar⟩ := potential_well_strictAnti_strictMono
    (m := design.m_fn) (U := design.U_fn) (rho := design.rho) w.Icc_sub_dom w.a_min_lt w.lt_b_min
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact design.hasDerivAt_U x hx)
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_neg_left x hx)
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_pos_right x hx)
  refine ⟨hL, hR, hbar, fun x hx ↦ ?_⟩
  rcases le_or_gt x w.ξ₁_star with hle | hgt
  · exact if h : x = w.ξ₁_star then h ▸ le_rfl else
      (hL ⟨hx.1, hle⟩ ⟨w.a_min_lt.le, le_rfl⟩ (lt_of_le_of_ne hle h)).le
  · exact (hR ⟨le_rfl, w.lt_b_min.le⟩ ⟨hgt.le, hx.2⟩ hgt).le

/-- Every point `ξ₀` in `[w.a_min, w.b_min] × ℝ` at energy level
`ℋ(ξ₀) ∈ (U(w.ξ₁_star), min(U(w.a_min), U(w.b_min)))` generates a non-trivial periodic orbit
`π ∘ X` of `design.closedLoopField γ₁ γ₂` on `ℳ` confined to `(w.a_min, w.b_min)`. -/
theorem closedLoop_periodic_orbit_in_well (γ₁ γ₂ : ℝ) {ξ₀ : StateVec 2}
    (hξ₀ : ξ₀ 0 ∈ Set.Icc w.a_min w.b_min)
    (hc : design.targetHamiltonian ξ₀ ∈
      Set.Ioo (design.U_fn w.ξ₁_star) (min (design.U_fn w.a_min) (design.U_fn w.b_min))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo w.a_min w.b_min) ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X) t) = 0) ∧
      (∀ t : ℝ, design.targetHamiltonian (X t) = design.targetHamiltonian ξ₀) := by
  rw [design.targetHamiltonian_eq_val] at hc
  obtain ⟨X, T, hX0, hX_per, hX_Ioo, _, _, hX_H⟩ := conservative_1dof_periodic_orbit_through
    (m := design.m_fn) (U := design.U_fn) (rho := design.rho) (beta := design.beta)
    design.dom_open w.Icc_sub_dom w.a_min_lt w.lt_b_min design.m_pos
    (fun x hx ↦ by rw [design.beta_def]; exact design.hasDerivAt_m x hx)
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact design.hasDerivAt_U x hx)
    (by rw [show design.rho = _ by ext x₁; exact design.rho_def x₁]; exact design.contDiff_rho)
    (by rw [show design.beta = _ by ext x₁; exact design.beta_def x₁]; exact design.contDiff_beta)
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_neg_left x hx)
    (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_pos_right x hx) hξ₀ hc
  rw [← design.targetVectorField_eq_conservativeTargetVF] at hX_per
  obtain ⟨hlift, hman⟩ := design.lift_target_periodic_orbit γ₁ γ₂
    (fun t ↦ w.Icc_sub_dom ⟨(hX_Ioo t).1.le, (hX_Ioo t).2.le⟩) hX_per
  refine ⟨X, T, hX0, hlift, hX_Ioo, hman, fun t ↦ ?_⟩
  rw [design.targetHamiltonian_eq_val, design.targetHamiltonian_eq_val]; exact hX_H t

private lemma le_wellEnergyBound {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (x₀ : StateVec 4)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ} (hm_min_pos : 0 < m_min) (hr₀_pos : 0 < r₀) :
    r₀ ≤ design.wellEnergyBound γ₁ γ₂ x₀ m_min M_ratio M_gradU M_dK r₀ := by
  rw [IIOrbitalDesign.wellEnergyBound_def]
  dsimp only
  have hk₁ : 0 < dampedOscillatorDecayRate γ₁ γ₂ / 2 :=
    half_pos (dampedOscillatorDecayRate_pos hγ₁ hγ₂)
  exact (Real.sq_sqrt hr₀_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (calc Real.sqrt r₀ = Real.sqrt r₀ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (Real.one_le_exp (by positivity)) zero_le_one (by positivity)) 2)

private noncomputable def subDesign {a' b' : ℝ}
    (ha' : a' ∈ Set.Ioo w.a_min w.ξ₁_star) (hb' : b' ∈ Set.Ioo w.ξ₁_star w.b_min) :
    IIOrbitalDesign sys :=
  have hsub : Set.Ioo w.a_min w.b_min ⊆ design.dom := fun _ hx ↦ w.Icc_sub_dom ⟨hx.1.le, hx.2.le⟩
  { dom := Set.Ioo w.a_min w.b_min, dom_open := isOpen_Ioo, s_fn := design.s_fn,
    K_fn := design.K_fn, dK_fn := design.dK_fn, d2K_fn := design.d2K_fn, m_fn := design.m_fn,
    U_fn := design.U_fn, gradA_gradU_V := design.gradA_gradU_V,
    m_au_ne_zero := fun u hu ↦ design.m_au_ne_zero u (hsub hu),
    s_ne_zero := fun u hu ↦ design.s_ne_zero u (hsub hu),
    cont_m_uu := design.cont_m_uu.mono hsub, cont_m_au := design.cont_m_au.mono hsub,
    cont_c_a := design.cont_c_a.mono hsub, cont_c_bar_u := design.cont_c_bar_u.mono hsub,
    cont_s := design.cont_s.mono hsub, cont_d2K := design.cont_d2K.mono hsub,
    contDiff_rho := design.contDiff_rho.mono hsub,
    contDiff_beta := design.contDiff_beta.mono hsub,
    hasDerivAt_K := fun u hu ↦ design.hasDerivAt_K u (hsub hu),
    hasDerivAt_dK := fun u hu ↦ design.hasDerivAt_dK u (hsub hu),
    dK_eq := fun u hu ↦ design.dK_eq u (hsub hu), m_pos := fun u hu ↦ design.m_pos u (hsub hu),
    hasDerivAt_m := fun u hu ↦ design.hasDerivAt_m u (hsub hu),
    hasDerivAt_U := fun u hu ↦ design.hasDerivAt_U u (hsub hu),
    hasDerivAt_gradU_V := fun u hu ↦ design.hasDerivAt_gradU_V u (hsub hu),
    cont_gradA_gradU_V := design.cont_gradA_gradU_V.mono (Set.prod_mono hsub Set.Subset.rfl),
    ξ₁_star := w.ξ₁_star, a_min := a', b_min := b',
    Icc_sub_dom := fun _ hu ↦ ⟨lt_of_lt_of_le ha'.1 hu.1, lt_of_le_of_lt hu.2 hb'.2⟩,
    a_min_lt := ha'.2, lt_b_min := hb'.1,
    U_min_le := fun u hu ↦ w.strictAnti_strictMono.2.2.2 u ⟨hu.1.le, hu.2.le⟩,
    U_deriv_neg_left := fun u hu ↦ w.U_deriv_neg_left u ⟨lt_trans ha'.1 hu.1, hu.2⟩,
    U_deriv_pos_right := fun u hu ↦ w.U_deriv_pos_right u ⟨hu.1, lt_trans hu.2 hb'.2⟩ }

/-- Well-trapped orbital stabilization on any local potential well `w : LocalPotentialWell design`:
trajectories starting in `(w.a_min, w.b_min)` with `wellEnergyBound` below `w`'s barrier remain in
`(w.a_min, w.b_min)` for all `t ≥ 0`, converge to `ℳ`, and have `ω`-limit set inside
`{y | φ(y) = 0 ∧ y₁ ∈ (w.a_min, w.b_min)}`. -/
theorem well_trapped {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx0_Ioo : x 0 0 ∈ Set.Ioo w.a_min w.b_min)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx : ∀ t ≥ 0, x t 0 ∈ design.dom → HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ} (hm_min_pos : 0 < m_min)
    (hm_min_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, m_min ≤ design.m_fn u)
    (hM_ratio_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min,
      |design.m_fn u / design.s_fn u| ≤ M_ratio ∧ |sys.c_bar_u u| ≤ M_ratio ∧
      |sys.m_au u| ≤ M_ratio)
    (hM_gradU_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2)) →
        |sys.gradU_V u (design.K_fn u) - sys.gradU_V u (design.K_fn u + z₁)| ≤ M_gradU * |z₁|)
    (hM_dK_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, |design.dK_fn u| ≤ M_dK) (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
      design.U_fn w.ξ₁_star ≤ r₀)
    (hR_well : design.wellEnergyBound γ₁ γ₂ (x 0) m_min M_ratio M_gradU M_dK r₀ <
      min (design.U_fn w.a_min) (design.U_fn w.b_min) - design.U_fn w.ξ₁_star) :
    (∀ t ≥ 0, x t 0 ∈ Set.Ioo w.a_min w.b_min) ∧
      Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) ∧ (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
      ODE.omegaLimitSet x ⊆
        {y : StateVec 4 | design.manifoldMap y = 0 ∧ y 0 ∈ Set.Ioo w.a_min w.b_min} := by
  set R_max := design.wellEnergyBound γ₁ γ₂ (x 0) m_min M_ratio M_gradU M_dK r₀
  have hr₀_le_R : r₀ ≤ R_max := le_wellEnergyBound design hγ₁ hγ₂ (x 0) hm_min_pos hr₀_pos
  set c_mid := (design.U_fn w.ξ₁_star + R_max + min (design.U_fn w.a_min) (design.U_fn w.b_min)) / 2
  obtain ⟨a', b', ha', hb', hUa', hUb', _, hconf, _⟩ := potential_well_turning_points
    (m := design.m_fn) (U := design.U_fn) (rho := design.rho) (c := c_mid)
    w.Icc_sub_dom w.a_min_lt w.lt_b_min
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact design.hasDerivAt_U y hy)
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_neg_left y hy)
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_pos_right y hy)
    ⟨by dsimp [c_mid]; linarith, by dsimp [c_mid]; linarith⟩
  have hUx0_lt : design.U_fn (x 0 0) < c_mid := by
    have hm0 := design.m_pos (x 0 0) (w.Icc_sub_dom ⟨hx0_Ioo.1.le, hx0_Ioo.2.le⟩)
    rw [targetHamiltonianVal_def] at hH₀; dsimp [c_mid]; nlinarith [sq_nonneg (x 0 2)]
  have hx0_ab := hconf (x 0 0) ⟨hx0_Ioo.1.le, hx0_Ioo.2.le⟩ hUx0_lt.le
  have hsub : Set.Ioo w.a_min w.b_min ⊆ design.dom := fun _ hx ↦ w.Icc_sub_dom ⟨hx.1.le, hx.2.le⟩
  let d' := w.subDesign ha' hb'
  have hman_eq : d'.manifoldMap = design.manifoldMap := by
    ext y i; fin_cases i <;> simp [d', subDesign]
  have hcl_eq : d'.closedLoopField = design.closedLoopField := by
    ext g₁ g₂ y i
    simp [IIOrbitalDesign.closedLoopField_def, IIOrbitalDesign.orbitalController_def, d', subDesign]
  have hsub_Icc : Set.Icc a' b' ⊆ Set.Icc w.a_min w.b_min := fun _ hu ↦
    ⟨ha'.1.le.trans hu.1, hu.2.trans hb'.2.le⟩
  have hres := d'.proposition2_well_trapped hγ₁ hγ₂
    ⟨lt_of_le_of_ne hx0_ab.1 fun h ↦ hUx0_lt.ne (h ▸ hUa'),
     lt_of_le_of_ne hx0_ab.2 fun h ↦ hUx0_lt.ne (h.symm ▸ hUb')⟩
    hx_cont (fun t ht hmem ↦ by rw [hcl_eq]; exact hx t ht (hsub hmem))
    hm_min_pos (fun u hu ↦ hm_min_Icc u (hsub_Icc hu)) (fun u hu ↦ hM_ratio_Icc u (hsub_Icc hu))
    (fun u hu z₁ hz₁ ↦ by rw [hman_eq] at hz₁; exact hM_gradU_Icc u (hsub_Icc hu) z₁ hz₁)
    (fun u hu ↦ hM_dK_Icc u (hsub_Icc hu)) hr₀_pos hH₀
    (by dsimp only; rw [hman_eq]
        change R_max < min (design.U_fn a') (design.U_fn b') - design.U_fn w.ξ₁_star
        rw [hUa', hUb', min_self]; dsimp [c_mid]; linarith)
  rw [hman_eq] at hres; rcases hres with ⟨htrap_ab, hφ_lim, B, hB⟩
  refine ⟨fun t ht ↦ ⟨lt_trans ha'.1 (htrap_ab t ht).1, lt_trans (htrap_ab t ht).2 hb'.2⟩,
    hφ_lim, ⟨B, hB⟩, fun y hy ↦ ?_⟩
  have hy_ab : y 0 ∈ Set.Icc a' b' := closure_minimal (s := x '' Set.Ici 0)
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨(htrap_ab t ht).1.le, (htrap_ab t ht).2.le⟩)
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)
    (by rw [ODE.omegaLimitSet_eq_iInter_closure] at hy; exact Set.mem_iInter.mp hy 0)
  have hy_Ioo : y 0 ∈ Set.Ioo w.a_min w.b_min :=
    ⟨lt_of_lt_of_le ha'.1 hy_ab.1, lt_of_le_of_lt hy_ab.2 hb'.2⟩
  obtain ⟨tseq, _, htseq_top, htseq_lim⟩ :=
    (ODE.mem_omegaLimitSet_iff_exists_seq_ge (γ := x) (x := y) 0).mp hy
  exact ⟨tendsto_nhds_unique ((design.differentiableAt_manifoldMap
    (hsub hy_Ioo)).continuousAt.tendsto.comp htseq_lim) (hφ_lim.comp htseq_top), hy_Ioo⟩

/-- Affine negative-ray extension of a forward ODE solution on `[0, T)`, turning right-derivatives
at `0` into full derivatives on `[0, T)`. -/
private lemma extend_forward_hasDerivAt {v : StateVec 4 → StateVec 4} {x₀ : StateVec 4} {T : ℝ}
    (hT : 0 < T) {γ : ℝ → StateVec 4} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Set.Ici 0) t) :
    let γ_ext : ℝ → StateVec 4 := fun t ↦ if t < 0 then x₀ + t • v x₀ else γ t
    (∀ t ≥ 0, γ_ext t = γ t) ∧
      ∀ t ∈ Set.Ico 0 T, HasDerivAt γ_ext (v (γ_ext t)) t := by
  intro γ_ext
  have hge : ∀ t ≥ (0 : ℝ), γ_ext t = γ t := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
  have h0 : γ_ext 0 = x₀ := (hge 0 le_rfl).trans hγ0
  refine ⟨hge, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • v x₀) (v x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v x₀)).const_add x₀
    have hL : HasDerivWithinAt γ_ext (v x₀) (Set.Iic 0) 0 :=
      hlin.hasDerivWithinAt.congr (fun s hs ↦ by
        rcases lt_or_eq_of_le hs with hlt | rfl
        · dsimp [γ_ext]; split_ifs with h <;> [rfl; exact absurd hlt h]
        · simp [h0]) (by simp [h0])
    have hR : HasDerivWithinAt γ_ext (v x₀) (Set.Ici 0) 0 := by
      have hd0 := hγ 0 ⟨le_rfl, hT⟩
      rw [hγ0] at hd0
      exact hd0.congr hge (h0.trans hγ0.symm)
    rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · have hd := (hγ t ht).hasDerivAt (Ici_mem_nhds ht_pos)
    have hev : γ_ext =ᶠ[𝓝 t] γ := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hge s hs.le
    rw [hge t ht.1]
    exact hd.congr_of_eventuallyEq hev

/-- Global forward trajectory existence, uniqueness, well trapping, and orbital attractivity on any
local potential well `w : LocalPotentialWell design` when `closedLoopField γ₁ γ₂` is `C¹` on
`{y | y 0 ∈ design.dom}` and `wellEnergyBound` lies below `w`'s potential barrier. -/
theorem existsUnique_well_trapped_trajectory {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hC1 : ContDiffOn ℝ 1 (design.closedLoopField γ₁ γ₂) {y : StateVec 4 | y 0 ∈ design.dom})
    {x₀ : StateVec 4} (hx0_Ioo : x₀ 0 ∈ Set.Ioo w.a_min w.b_min)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ} (hm_min_pos : 0 < m_min)
    (hm_min_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, m_min ≤ design.m_fn u)
    (hM_ratio_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min,
      |design.m_fn u / design.s_fn u| ≤ M_ratio ∧ |sys.c_bar_u u| ≤ M_ratio ∧
      |sys.m_au u| ≤ M_ratio)
    (hM_gradU_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2)) →
        |sys.gradU_V u (design.K_fn u) - sys.gradU_V u (design.K_fn u + z₁)| ≤ M_gradU * |z₁|)
    (hM_dK_Icc : ∀ u ∈ Set.Icc w.a_min w.b_min, |design.dK_fn u| ≤ M_dK) (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal design.m_fn design.U_fn (x₀ 0) (x₀ 2) -
      design.U_fn w.ξ₁_star ≤ r₀)
    (hR_well : design.wellEnergyBound γ₁ γ₂ x₀ m_min M_ratio M_gradU M_dK r₀ <
      min (design.U_fn w.a_min) (design.U_fn w.b_min) - design.U_fn w.ξ₁_star) :
    ∃ x : ℝ → StateVec 4,
      x 0 = x₀ ∧
      (∀ t ≥ 0,
        x t 0 ∈ Set.Ioo w.a_min w.b_min ∧ HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) ∧
      Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
      ((ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
        ODE.omegaLimitSet x ⊆
          {y : StateVec 4 | design.manifoldMap y = 0 ∧ y 0 ∈ Set.Ioo w.a_min w.b_min}) ∧
      (∀ δ : ℝ → StateVec 4, δ 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), δ t 0 ∈ design.dom ∧
          HasDerivWithinAt δ (design.closedLoopField γ₁ γ₂ (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ x (Set.Ici 0)) := by
  set R_max := design.wellEnergyBound γ₁ γ₂ x₀ m_min M_ratio M_gradU M_dK r₀
  have hr₀_le_R : r₀ ≤ R_max := le_wellEnergyBound design hγ₁ hγ₂ x₀ hm_min_pos hr₀_pos
  set c_mid := (design.U_fn w.ξ₁_star + R_max + min (design.U_fn w.a_min) (design.U_fn w.b_min)) / 2
  obtain ⟨a', b', ha', hb', hUa', hUb', _, hconf, _⟩ := potential_well_turning_points
    (m := design.m_fn) (U := design.U_fn) (rho := design.rho) (c := c_mid)
    w.Icc_sub_dom w.a_min_lt w.lt_b_min
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact design.hasDerivAt_U y hy)
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_neg_left y hy)
    (fun y hy ↦ by rw [design.rho_def, neg_neg]; exact w.U_deriv_pos_right y hy)
    ⟨by dsimp [c_mid]; linarith, by dsimp [c_mid]; linarith⟩
  have hUx0_lt : design.U_fn (x₀ 0) < c_mid := by
    have hm0 := design.m_pos (x₀ 0) (w.Icc_sub_dom ⟨hx0_Ioo.1.le, hx0_Ioo.2.le⟩)
    rw [targetHamiltonianVal_def] at hH₀; dsimp [c_mid]; nlinarith [sq_nonneg (x₀ 2)]
  have hx0_ab := hconf (x₀ 0) ⟨hx0_Ioo.1.le, hx0_Ioo.2.le⟩ hUx0_lt.le
  have hx0_ab_Ioo : x₀ 0 ∈ Set.Ioo a' b' :=
    ⟨lt_of_le_of_ne hx0_ab.1 fun h ↦ hUx0_lt.ne (h ▸ hUa'),
     lt_of_le_of_ne hx0_ab.2 fun h ↦ hUx0_lt.ne (h.symm ▸ hUb')⟩
  have hsub : Set.Ioo w.a_min w.b_min ⊆ design.dom := fun _ hx ↦ w.Icc_sub_dom ⟨hx.1.le, hx.2.le⟩
  have hsub_Icc : Set.Icc a' b' ⊆ Set.Icc w.a_min w.b_min := fun _ hu ↦
    ⟨ha'.1.le.trans hu.1, hu.2.trans hb'.2.le⟩
  let d' := w.subDesign ha' hb'
  have hman_eq : d'.manifoldMap = design.manifoldMap := by
    ext y i; fin_cases i <;> simp [d', subDesign]
  have hcl_eq : d'.closedLoopField = design.closedLoopField := by
    ext g₁ g₂ y i
    simp [IIOrbitalDesign.closedLoopField_def, IIOrbitalDesign.orbitalController_def, d', subDesign]
  obtain ⟨M_K, hM_K⟩ := (isCompact_Icc.image_of_continuousOn (f := fun u ↦ |design.K_fn u|)
    (fun u hu ↦ (design.hasDerivAt_K u
      (w.Icc_sub_dom (hsub_Icc hu))).continuousAt.abs.continuousWithinAt)).bddAbove
  set Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2))
  set V_x3 := Real.sqrt ((2 / m_min) * R_max)
  set B_K := max |a'| |b'| + (M_K + Z₀) + V_x3 + (max M_dK 0 * V_x3 + Z₀)
  let U_open : Set (StateVec 4) := {y | y 0 ∈ design.dom}
  let K_trap : Set (StateVec 4) := {y | y 0 ∈ Set.Icc a' b' ∧ ‖y‖ ≤ B_K}
  have hU_open : IsOpen U_open :=
    design.dom_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hx₀_U : x₀ ∈ U_open := hsub hx0_Ioo
  have hK_closed : IsClosed K_trap :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_comp : IsCompact K_trap :=
    (isCompact_closedBall (0 : StateVec 4) B_K).of_isClosed_subset hK_closed fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
  have hK_sub_U : K_trap ⊆ U_open := fun y hy ↦ w.Icc_sub_dom (hsub_Icc hy.1)
  have htrap : ∀ (T : ℝ) (γ : ℝ → StateVec 4), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Set.Ico 0 T,
        γ t ∈ U_open ∧ HasDerivWithinAt γ (design.closedLoopField γ₁ γ₂ (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ K_trap := by
    intro T γ hT hγ0 hγ
    obtain ⟨hge, hd_ext⟩ := extend_forward_hasDerivAt hT hγ0 fun s hs ↦ (hγ s hs).2
    let γ_ext : ℝ → StateVec 4 :=
      fun s ↦ if s < 0 then x₀ + s • design.closedLoopField γ₁ γ₂ x₀ else γ s
    have hγ_ext0 : γ_ext 0 = x₀ := (hge 0 le_rfl).trans hγ0
    have hIoo_ab : ∀ t ∈ Set.Ico 0 T, γ_ext t 0 ∈ Set.Ioo a' b' := by
      intro t₁ ht₁; by_contra hnot
      let S : Set ℝ := Set.Icc 0 t₁ ∩ (fun s ↦ γ_ext s 0) ⁻¹' (Set.Ioo a' b')ᶜ
      have hc0 : ContinuousOn (fun s ↦ γ_ext s 0) (Set.Icc 0 t₁) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp_continuousOn fun s hs ↦
          (hd_ext s ⟨hs.1, hs.2.trans_lt ht₁.2⟩).continuousAt.continuousWithinAt
      have hS_cl : IsClosed S :=
        hc0.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      set τ := sInf S
      have hτ_mem : τ ∈ S := hS_cl.csInf_mem ⟨t₁, ⟨ht₁.1, le_rfl⟩, hnot⟩ hS_bdd
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
        exact (h0.symm ▸ hτ_mem).2 (by simpa [hγ_ext0] using hx0_ab_Ioo)
      have hIco : ∀ s ∈ Set.Ico 0 τ, γ_ext s 0 ∈ Set.Ioo a' b' := fun s hs ↦ by
        by_contra hs'
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hs'⟩) hs.2
      have hne : (𝓝[Set.Ico (0 : ℝ) τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ_pos.le, le_rfl⟩)
      have hτ_Icc : γ_ext τ 0 ∈ Set.Icc a' b' := isClosed_Icc.mem_of_tendsto
        ((hc0 τ hτ_mem.1).mono_left
          (nhdsWithin_mono (s := Set.Ico (0 : ℝ) τ) τ fun _ hs ↦ ⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩))
        (eventually_nhdsWithin_of_forall fun s hs ↦ ⟨(hIco s hs).1.le, (hIco s hs).2.le⟩)
      have hIcc_ab : ∀ s ∈ Set.Icc 0 τ, γ_ext s 0 ∈ Set.Icc a' b' := fun s hs ↦
        if h : s = τ then h ▸ hτ_Icc else
          ⟨(hIco s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩).1.le,
           (hIco s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩).2.le⟩
      have hdom_d' : ∀ s ∈ Set.Icc 0 τ, γ_ext s 0 ∈ d'.dom := fun s hs ↦
        ⟨lt_of_lt_of_le ha'.1 (hIcc_ab s hs).1, lt_of_le_of_lt (hIcc_ab s hs).2 hb'.2⟩
      have hd_τ : ∀ s ∈ Set.Icc 0 τ, HasDerivAt γ_ext (d'.closedLoopField γ₁ γ₂ (γ_ext s)) s :=
        fun s hs ↦ by
          rw [hcl_eq]; exact hd_ext s ⟨hs.1, (hs.2.trans hτ_mem.1.2).trans_lt ht₁.2⟩
      have hz1_bd : ∀ s ∈ Set.Icc 0 τ, |d'.manifoldMap (γ_ext s) 0| ≤ Z₀ := fun s hs ↦ by
        have hz_dyn : ∀ u ∈ Set.Icc 0 τ,
            HasDerivAt (fun r ↦ d'.manifoldMap (γ_ext r) 0) (d'.manifoldMap (γ_ext u) 1) u ∧
            HasDerivAt (fun r ↦ d'.manifoldMap (γ_ext r) 1)
              (-γ₁ * d'.manifoldMap (γ_ext u) 0 - γ₂ * d'.manifoldMap (γ_ext u) 1) u :=
          fun u hu ↦ d'.closedLoop_z_dynamics γ₁ γ₂ (hdom_d' u hu) (hd_τ u hu)
        have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
          (fun u hu ↦ (hz_dyn u hu).1) (fun u hu ↦ (hz_dyn u hu).2) s hs
        rw [hman_eq] at hsq ⊢
        rw [hγ_ext0] at hsq
        have hCz := dampedOscillatorBoundC_pos hγ₁ γ₂
        have hlam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
        have hexp : Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have h1 : (design.manifoldMap (γ_ext s) 0) ^ 2 ≤ Z₀ ^ 2 := by
          calc (design.manifoldMap (γ_ext s) 0) ^ 2
              ≤ (design.manifoldMap (γ_ext s) 0) ^ 2 + (design.manifoldMap (γ_ext s) 1) ^ 2 :=
                le_add_of_nonneg_right (sq_nonneg _)
            _ ≤ _ := hsq
            _ ≤ dampedOscillatorBoundC γ₁ γ₂ *
                  ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = Z₀ ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_one]
        exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))
      have hH_τ := (d'.closedLoop_energy_bound_Icc hγ₁ hγ₂ hdom_d' hd_τ hm_min_pos
        (fun s hs ↦ hm_min_Icc _ (hsub_Icc (hIcc_ab s hs)))
        (fun s hs ↦ hM_ratio_Icc _ (hsub_Icc (hIcc_ab s hs)))
        (fun s hs ↦ by
          have hz1 := hz1_bd s hs; rw [hman_eq] at hz1 ⊢
          exact hM_gradU_Icc _ (hsub_Icc (hIcc_ab s hs)) _ hz1)
        (fun s hs ↦ hM_dK_Icc _ (hsub_Icc (hIcc_ab s hs)))
        hr₀_pos (by simpa [d', subDesign, hγ_ext0] using hH₀) τ ⟨hτ_pos.le, le_rfl⟩).2.1
      change targetHamiltonianVal design.m_fn design.U_fn (γ_ext τ 0) (γ_ext τ 2) -
        design.U_fn w.ξ₁_star ≤ _ at hH_τ
      simp only [hman_eq, hγ_ext0] at hH_τ
      have hR_eq : ((Real.sqrt r₀ +
          Real.sqrt (2 / m_min) *
            (max M_ratio 0 * (max M_gradU 0 * Z₀ + max M_ratio 0 * Z₀ ^ 2 +
              max M_ratio 0 * (γ₁ + γ₂) * Z₀)) /
            (2 * (dampedOscillatorDecayRate γ₁ γ₂ / 2))) *
          Real.exp ((2 / m_min * (2 * max M_ratio 0 ^ 2 * max M_dK 0 * Z₀)) /
            (2 * (dampedOscillatorDecayRate γ₁ γ₂ / 2)))) ^ 2 = R_max := rfl
      rw [hR_eq, targetHamiltonianVal_def] at hH_τ
      have hmτ := design.m_pos (γ_ext τ 0) (hsub (hdom_d' τ ⟨hτ_pos.le, le_rfl⟩))
      have hU_eq : design.U_fn (γ_ext τ 0) = c_mid := by
        rcases eq_or_lt_of_le hτ_Icc.1 with ha | ha
        · rw [← ha, hUa']
        · rw [eq_of_le_of_not_lt hτ_Icc.2 fun hb ↦ hτ_mem.2 ⟨ha, hb⟩, hUb']
      dsimp [c_mid] at hU_eq
      nlinarith [sq_nonneg (γ_ext τ 2)]
    intro t ht
    have hIcc_t : ∀ s ∈ Set.Icc 0 t, γ_ext s 0 ∈ Set.Icc a' b' := fun s hs ↦
      ⟨(hIoo_ab s ⟨hs.1, hs.2.trans_lt ht.2⟩).1.le, (hIoo_ab s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.le⟩
    have hdom_t : ∀ s ∈ Set.Icc 0 t, γ_ext s 0 ∈ d'.dom := fun s hs ↦
      ⟨lt_of_lt_of_le ha'.1 (hIcc_t s hs).1, lt_of_le_of_lt (hIcc_t s hs).2 hb'.2⟩
    have hd_t : ∀ s ∈ Set.Icc 0 t, HasDerivAt γ_ext (d'.closedLoopField γ₁ γ₂ (γ_ext s)) s :=
      fun s hs ↦ by rw [hcl_eq]; exact hd_ext s ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hz1_t : ∀ s ∈ Set.Icc 0 t, |d'.manifoldMap (γ_ext s) 0| ≤ Z₀ := fun s hs ↦ by
      have hz_dyn : ∀ u ∈ Set.Icc 0 t,
          HasDerivAt (fun r ↦ d'.manifoldMap (γ_ext r) 0) (d'.manifoldMap (γ_ext u) 1) u ∧
          HasDerivAt (fun r ↦ d'.manifoldMap (γ_ext r) 1)
            (-γ₁ * d'.manifoldMap (γ_ext u) 0 - γ₂ * d'.manifoldMap (γ_ext u) 1) u :=
        fun u hu ↦ d'.closedLoop_z_dynamics γ₁ γ₂ (hdom_t u hu) (hd_t u hu)
      have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
        (fun u hu ↦ (hz_dyn u hu).1) (fun u hu ↦ (hz_dyn u hu).2) s hs
      rw [hman_eq] at hsq ⊢
      rw [hγ_ext0] at hsq
      have hCz := dampedOscillatorBoundC_pos hγ₁ γ₂
      have hlam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
      have hexp : Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have h1 : (design.manifoldMap (γ_ext s) 0) ^ 2 ≤ Z₀ ^ 2 := by
        calc (design.manifoldMap (γ_ext s) 0) ^ 2
            ≤ (design.manifoldMap (γ_ext s) 0) ^ 2 + (design.manifoldMap (γ_ext s) 1) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ ≤ _ := hsq
          _ ≤ dampedOscillatorBoundC γ₁ γ₂ *
                ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = Z₀ ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_one]
      exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))
    have hbds := d'.closedLoop_energy_bound_Icc hγ₁ hγ₂ hdom_t hd_t hm_min_pos
      (fun s hs ↦ hm_min_Icc _ (hsub_Icc (hIcc_t s hs)))
      (fun s hs ↦ hM_ratio_Icc _ (hsub_Icc (hIcc_t s hs)))
      (fun s hs ↦ by
        have hz1 := hz1_t s hs; rw [hman_eq] at hz1 ⊢
        exact hM_gradU_Icc _ (hsub_Icc (hIcc_t s hs)) _ hz1)
      (fun s hs ↦ hM_dK_Icc _ (hsub_Icc (hIcc_t s hs)))
      hr₀_pos (by simpa [d', subDesign, hγ_ext0] using hH₀) t ⟨ht.1, le_rfl⟩
    have hgt_eq : γ_ext t = γ t := hge t ht.1
    have ht_ab : γ t 0 ∈ Set.Icc a' b' := hgt_eq ▸ hIcc_t t ⟨ht.1, le_rfl⟩
    refine ⟨ht_ab, ?_⟩
    have hx0_bd : |γ t 0| ≤ max |a'| |b'| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left |a'| |b'|)).trans ((neg_abs_le a').trans ht_ab.1),
       ht_ab.2.trans ((le_abs_self b').trans (le_max_right _ _))⟩
    have hz1_now : |design.manifoldMap (γ t) 0| ≤ Z₀ := by
      simpa [hman_eq, hgt_eq] using hz1_t t ⟨ht.1, le_rfl⟩
    have hx1_bd : |γ t 1| ≤ M_K + Z₀ := by
      rw [show γ t 1 = design.K_fn (γ t 0) + design.manifoldMap (γ t) 0 by simp]
      exact (abs_add_le _ _).trans (add_le_add (hM_K ⟨γ t 0, ht_ab, rfl⟩) hz1_now)
    have hx2_bd : |γ t 2| ≤ V_x3 := by
      simpa only [hman_eq, hγ_ext0, hgt_eq, ← IIOrbitalDesign.wellEnergyBound_def] using
        hbds.2.2.1
    have hx3_bd : |γ t 3| ≤ max M_dK 0 * V_x3 + Z₀ := by
      simpa only [hman_eq, hγ_ext0, hgt_eq, ← IIOrbitalDesign.wellEnergyBound_def] using
        hbds.2.2.2
    exact (norm_stateVec4_le (γ t)).trans (by dsimp [B_K]; linarith)
  obtain ⟨x, hx0, hx_sol, hx_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU_open hC1 hx₀_U hK_comp hK_sub_U htrap
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦
    (hx_sol t ht).2.2.continuousAt.continuousWithinAt
  obtain ⟨hx_Ioo, hφ_lim, ⟨B, hB⟩, hΩ_sub⟩ := w.well_trapped hγ₁ hγ₂
    (hx0.symm ▸ hx0_Ioo) hx_cont (fun t ht _ ↦ (hx_sol t ht).2.2) hm_min_pos hm_min_Icc
    hM_ratio_Icc (fun u hu z₁ hz₁ ↦ hM_gradU_Icc u hu z₁ (by rw [hx0] at hz₁; exact hz₁))
    hM_dK_Icc hr₀_pos
    (by simpa [hx0] using hH₀) (by simpa [hx0] using hR_well)
  have hcl_comp : IsCompact (closure (x '' Set.Ici 0)) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact (hx_sol t ht).2.1) hK_closed)
  exact ⟨x, hx0, fun t ht ↦ ⟨hx_Ioo t ht, (hx_sol t ht).2.2⟩, hφ_lim, ⟨B, hB⟩,
    ⟨ODE.nonempty_omegaLimitSet_of_isCompact_closure hcl_comp,
     ODE.isCompact_omegaLimitSet_of_isCompact_closure hcl_comp, hΩ_sub⟩, hx_uniq⟩

end LocalPotentialWell

/-- For an indexed family of pairwise-disjoint open wells `(wells i).a_min < (wells i).b_min` of
`design.U_fn` and any energy level `c` active in each well, `design.orbitalController γ₁ γ₂`
simultaneously lifts pairwise-disjoint closed-loop non-trivial periodic orbits onto `ℳ`, and
trajectories trapped in distinct wells have disjoint `ω`-limit sets. -/
theorem multiple_minima_disjoint_periodic_orbits {ι : Type*} {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) (wells : ι → LocalPotentialWell design)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (wells i).a_min (wells i).b_min)
      (Set.Ioo (wells j).a_min (wells j).b_min)) (γ₁ γ₂ : ℝ) {c : ℝ}
    (hc : ∀ i : ι, c ∈ Set.Ioo (design.U_fn (wells i).ξ₁_star)
      (min (design.U_fn (wells i).a_min) (design.U_fn (wells i).b_min))) :
    (∃ (X : ι → ℝ → StateVec 2) (T : ι → ℝ),
      (∀ i : ι,
        IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂)
          (design.immersionMap ∘ X i) (T i) ∧
        (∀ t : ℝ, X i t 0 ∈ Set.Ioo (wells i).a_min (wells i).b_min) ∧
        (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X i) t) = 0) ∧
        (∀ t : ℝ, design.targetHamiltonian (X i t) = c)) ∧
      Pairwise fun i j ↦
        Disjoint (Set.range (design.immersionMap ∘ X i))
          (Set.range (design.immersionMap ∘ X j))) ∧
    (∀ i j : ι, i ≠ j → ∀ x_i x_j : ℝ → StateVec 4,
      ODE.omegaLimitSet x_i ⊆
        {y : StateVec 4 | design.manifoldMap y = 0 ∧
          y 0 ∈ Set.Ioo (wells i).a_min (wells i).b_min} →
      ODE.omegaLimitSet x_j ⊆
        {y : StateVec 4 | design.manifoldMap y = 0 ∧
          y 0 ∈ Set.Ioo (wells j).a_min (wells j).b_min} →
      Disjoint (ODE.omegaLimitSet x_i) (ODE.omegaLimitSet x_j)) := by
  have hex : ∀ i : ι, ∃ (Xi : ℝ → StateVec 2) (Ti : ℝ),
      IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ Xi) Ti ∧
      (∀ t : ℝ, Xi t 0 ∈ Set.Ioo (wells i).a_min (wells i).b_min) ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ Xi) t) = 0) ∧
      (∀ t : ℝ, design.targetHamiltonian (Xi t) = c) := fun i ↦ by
    have hm_pos := design.m_pos (wells i).ξ₁_star
      ((wells i).Icc_sub_dom ⟨(wells i).a_min_lt.le, (wells i).lt_b_min.le⟩)
    let ξ₀ := statePt2 (wells i).ξ₁_star
      (Real.sqrt (2 * (c - design.U_fn (wells i).ξ₁_star) / design.m_fn (wells i).ξ₁_star))
    have hHξ₀ : design.targetHamiltonian ξ₀ = c := by
      rw [design.targetHamiltonian_def]; simp only [ξ₀, statePt2_apply_0, statePt2_apply_1]
      rw [Real.sq_sqrt (div_nonneg (by linarith [(hc i).1]) hm_pos.le)]
      field_simp [hm_pos.ne']; ring
    obtain ⟨Xi, Ti, _, hper, hIoo, hman, hH⟩ := (wells i).closedLoop_periodic_orbit_in_well γ₁ γ₂
      (by simp [ξ₀, (wells i).a_min_lt.le, (wells i).lt_b_min.le]) (hHξ₀.symm ▸ hc i)
    exact ⟨Xi, Ti, hper, hIoo, hman, fun t ↦ (hH t).trans hHξ₀⟩
  choose X T hXT using hex
  refine ⟨⟨X, T, hXT, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩, fun i j hij x_i x_j hi hj ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦ Set.disjoint_left.mp (hdisj hij) (hi hyi).2 (hj hyj).2⟩
  rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
  have h0 : X i t₁ 0 = X j t₂ 0 := by simpa using congrArg (fun w : StateVec 4 ↦ w 0) heq.symm
  exact Set.disjoint_left.mp (hdisj hij) ((hXT i).2.1 t₁) (h0 ▸ (hXT j).2.1 t₂)

/-- Periodic translation of a potential well: if `design.dom = Set.univ` and `design.U_fn` is
`p_per`-periodic, every integer shift `k : ℤ` yields a `LocalPotentialWell` on
`[a_min + k * p_per, b_min + k * p_per]`. -/
def IIOrbitalDesign.periodic_localPotentialWell {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) (hdom_univ : design.dom = Set.univ) {p_per : ℝ}
    (hper : Function.Periodic design.U_fn p_per) (k : ℤ) : LocalPotentialWell design :=
  have hshift : ∀ y : ℝ,
      (sys.gradU_V (y + k * p_per) (design.K_fn (y + k * p_per)) /
          design.s_fn (y + k * p_per)) * design.m_fn (y + k * p_per) =
        (sys.gradU_V y (design.K_fn y) / design.s_fn y) * design.m_fn y := fun y ↦ by
    have hcomp := (design.hasDerivAt_U (y + k * p_per) (by rw [hdom_univ]; trivial)).comp y
      (by simpa using (hasDerivAt_id y).add_const (k * p_per : ℝ) :
        HasDerivAt (fun u : ℝ ↦ u + k * p_per) 1 y)
    rw [show (design.U_fn ∘ fun u : ℝ ↦ u + k * p_per) = design.U_fn by
      ext u; simpa [zsmul_eq_mul] using hper.int_mul k u, mul_one] at hcomp
    exact hcomp.unique (design.hasDerivAt_U y (by rw [hdom_univ]; trivial))
  { a_min := design.a_min + k * p_per, ξ₁_star := design.ξ₁_star + k * p_per,
    b_min := design.b_min + k * p_per, Icc_sub_dom := fun _ _ ↦ by rw [hdom_univ]; trivial,
    a_min_lt := by linarith [design.a_min_lt], lt_b_min := by linarith [design.lt_b_min],
    U_deriv_neg_left := fun x₁ hx₁ ↦ by
      have h := hshift (x₁ - k * p_per); rw [sub_add_cancel] at h; rw [h]
      exact design.U_deriv_neg_left _ ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
    U_deriv_pos_right := fun x₁ hx₁ ↦ by
      have h := hshift (x₁ - k * p_per); rw [sub_add_cancel] at h; rw [h]
      exact design.U_deriv_pos_right _ ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩ }

private noncomputable def samplePendubotSys : Underactuated2DOFSystem :=
  { m_uu := fun _ ↦ 1, m_au := fun q_u ↦ 1 + (1 / 2) * Real.cos q_u,
    m_aa := fun q_u ↦ 4 + Real.cos q_u, c_a := fun _ ↦ 0,
    c_bar_u := fun q_u ↦ (1 / 2) * Real.sin q_u, c_act_uu := fun q_u ↦ -(1 / 2) * Real.sin q_u,
    c_p := fun q_u ↦ -Real.sin q_u, c_s := fun _ ↦ 0,
    V_u := fun q_u q_a ↦ -Real.cos q_a - Real.cos (q_a + q_u),
    gradU_V := fun q_u q_a ↦ Real.sin (q_a + q_u),
    gradA_V := fun q_u q_a ↦ Real.sin q_a + Real.sin (q_a + q_u),
    m_uu_pos := fun _ ↦ zero_lt_one, m_aa_pos := fun q_u ↦ by linarith [Real.neg_one_le_cos q_u],
    det_inertia_pos := fun q_u ↦ by
      nlinarith [Real.neg_one_le_cos q_u, Real.cos_le_one q_u, sq_nonneg (Real.cos q_u)],
    hasDerivAt_V_u := fun q_u q_a ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.cos q_a - Real.cos (q_a + x))
          (0 - (-Real.sin (q_a + q_u)) * 1) q_u :=
        (hasDerivAt_const q_u (-Real.cos q_a)).fun_sub
          ((Real.hasDerivAt_cos (q_a + q_u)).comp q_u ((hasDerivAt_id q_u).const_add q_a))
      convert h1 using 1
      ring,
    hasDerivAt_V_a := fun q_u q_a ↦ by
      have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (y + q_u))
          (-Real.sin (q_a + q_u) * 1) q_a := by
        convert (Real.hasDerivAt_cos (q_a + q_u)).comp q_a
          ((hasDerivAt_id q_a).add_const q_u) using 1
        ext y; rfl
      convert (Real.hasDerivAt_cos q_a).neg.fun_sub hcos using 1
      ring }

private noncomputable def sampleW (x : ℝ) : ℝ := 2 + (1 / 2) * Real.cos x

private lemma sampleW_pos (x : ℝ) : 0 < sampleW x := by
  dsimp [sampleW]; linarith [Real.neg_one_le_cos x]

private lemma hasDerivAt_sampleW_sq (x : ℝ) :
    HasDerivAt (fun u ↦ (sampleW u) ^ 2) (-(sampleW x * Real.sin x)) x := by
  have hw : HasDerivAt sampleW (-(1 / 2) * Real.sin x) x := by
    convert (hasDerivAt_const x (2 : ℝ)).fun_add ((Real.hasDerivAt_cos x).const_mul (1 / 2)) using 1
    · ext y; rw [sampleW]
    · ring
  convert hw.fun_mul hw using 1 <;> [ext u; skip] <;> ring

private noncomputable def samplePendubotDesign : IIOrbitalDesign samplePendubotSys :=
  have hw_c1 : ContDiff ℝ 1 sampleW := contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  { dom := Set.univ, dom_open := isOpen_univ, s_fn := sampleW, K_fn := id,
    dK_fn := fun _ ↦ 1, d2K_fn := fun _ ↦ 0, m_fn := fun x ↦ 1 / (sampleW x) ^ 2,
    U_fn := fun x ↦ 8 * (1 + (1 / 2) * Real.cos x) / (sampleW x) ^ 2,
    gradA_gradU_V := fun x₁ x₂ ↦ Real.cos (x₂ + x₁),
    m_au_ne_zero := fun x _ ↦ by dsimp [samplePendubotSys]; linarith [Real.neg_one_le_cos x],
    s_ne_zero := fun x _ ↦ (sampleW_pos x).ne', cont_m_uu := continuous_const.continuousOn,
    cont_m_au := (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn,
    cont_c_a := continuous_const.continuousOn,
    cont_c_bar_u := (continuous_const.mul Real.continuous_sin).continuousOn,
    cont_s := hw_c1.continuous.continuousOn, cont_d2K := continuous_const.continuousOn,
    contDiff_rho := ((Real.contDiff_sin.comp (contDiff_id.add contDiff_id)).div hw_c1
      fun x ↦ (sampleW_pos x).ne').neg.contDiffOn,
    contDiff_beta := by
      dsimp [samplePendubotSys]
      exact (((contDiff_const.mul Real.contDiff_sin).mul contDiff_const |>.add contDiff_const
        |>.add ((contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).mul
          contDiff_const)).div hw_c1 fun x ↦ (sampleW_pos x).ne').neg.contDiffOn,
    hasDerivAt_K := fun x _ ↦ hasDerivAt_id x, hasDerivAt_dK := fun x _ ↦ hasDerivAt_const x 1,
    dK_eq := fun x _ ↦ by
      dsimp [samplePendubotSys, sampleW]
      have hm1 : 1 + (1 / 2) * Real.cos x ≠ 0 := by linarith [Real.neg_one_le_cos x]
      have hm2 : 2 + Real.cos x ≠ 0 := by linarith [Real.neg_one_le_cos x]
      field_simp [hm1, hm2]; ring,
    m_pos := fun x _ ↦ div_pos zero_lt_one (sq_pos_of_pos (sampleW_pos x)),
    hasDerivAt_m := fun x _ ↦ by
      dsimp [samplePendubotSys]
      convert (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sampleW_sq x)
        (sq_pos_of_pos (sampleW_pos x)).ne' using 1
      have hw_ne := (sampleW_pos x).ne'; field_simp [hw_ne]; ring,
    hasDerivAt_U := fun x _ ↦ by
      dsimp [samplePendubotSys]
      have hn : HasDerivAt (fun u ↦ 8 * (1 + (1 / 2) * Real.cos u)) (-4 * Real.sin x) x := by
        convert ((hasDerivAt_const x (1 : ℝ)).fun_add
          ((Real.hasDerivAt_cos x).const_mul (1 / 2))).const_mul 8 using 1
        ring
      convert hn.div (hasDerivAt_sampleW_sq x) (sq_pos_of_pos (sampleW_pos x)).ne' using 1
      have hw_ne := (sampleW_pos x).ne'
      rw [← two_mul, Real.sin_two_mul]; dsimp [sampleW] at hw_ne ⊢; field_simp [hw_ne]; ring,
    hasDerivAt_gradU_V := fun x₁ _ x₂ ↦ by
      dsimp [samplePendubotSys]
      convert (Real.hasDerivAt_sin (x₂ + x₁)).comp x₂ ((hasDerivAt_id x₂).add_const x₁) using 1
      · ext q_a; rfl
      · ring,
    cont_gradA_gradU_V :=
      (Real.continuous_cos.comp (continuous_snd.add continuous_fst)).continuousOn,
    ξ₁_star := Real.pi, a_min := Real.pi / 2, b_min := 3 * Real.pi / 2,
    Icc_sub_dom := fun _ _ ↦ trivial,
    a_min_lt := by linarith [Real.pi_pos], lt_b_min := by linarith [Real.pi_pos],
    U_min_le := fun x _ ↦ by
      have hw2 : 0 < (sampleW x) ^ 2 := sq_pos_of_pos (sampleW_pos x)
      have hw_pi : sampleW Real.pi = 3 / 2 := by dsimp [sampleW]; rw [Real.cos_pi]; ring
      rw [hw_pi, Real.cos_pi, div_le_div_iff₀ (by norm_num) hw2]; dsimp [sampleW]
      nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x, sq_nonneg (Real.cos x + 1)],
    U_deriv_neg_left := fun x hx ↦ by
      dsimp [samplePendubotSys]
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) hx.2
      have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [Real.pi_pos, hx.2])
      have hsin2 : Real.sin (x + x) < 0 := by rw [← two_mul, Real.sin_two_mul]; nlinarith
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hsin2 (sampleW_pos x))
        (div_pos zero_lt_one (sq_pos_of_pos (sampleW_pos x))),
    U_deriv_pos_right := fun x hx ↦ by
      dsimp [samplePendubotSys]
      have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.1) (by linarith [Real.pi_pos, hx.2])
      have hcos := Real.cos_pos_of_mem_Ioo (x := x - Real.pi)
        ⟨by linarith [Real.pi_pos, hx.1], by linarith [hx.2]⟩
      have hsin2 : 0 < Real.sin (x + x) := by
        rw [show x + x = 2 * (x - Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_two_mul]; positivity
      exact mul_pos (div_pos hsin2 (sampleW_pos x))
        (div_pos zero_lt_one (sq_pos_of_pos (sampleW_pos x))) }

/-- Concrete `2π`-periodic Pendubot witness: a single controller simultaneously generates a
`ℤ`-indexed family of pairwise-disjoint closed-loop non-trivial periodic orbits in the wells
`(π/2 + 2kπ, 3π/2 + 2kπ)` around `(2k + 1)π` at energy `c = 15 / 8`. -/
theorem multiWellPendubot_disjoint_orbits :
    ∃ (sys : Underactuated2DOFSystem) (design : IIOrbitalDesign sys)
      (wells : ℤ → LocalPotentialWell design) (X : ℤ → ℝ → StateVec 2) (T : ℤ → ℝ),
      (∀ k : ℤ, (wells k).ξ₁_star = Real.pi + k * (2 * Real.pi)) ∧
      (∀ k : ℤ,
        IsNonTrivialPeriodicOrbit (design.closedLoopField 1 1)
          (design.immersionMap ∘ X k) (T k) ∧
        (∀ t : ℝ, X k t 0 ∈ Set.Ioo (Real.pi / 2 + k * (2 * Real.pi))
          (3 * Real.pi / 2 + k * (2 * Real.pi))) ∧
        (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X k) t) = 0) ∧
        (∀ t : ℝ, design.targetHamiltonian (X k t) = 15 / 8)) ∧
      Pairwise fun k₁ k₂ : ℤ ↦
        Disjoint (Set.range (design.immersionMap ∘ X k₁))
          (Set.range (design.immersionMap ∘ X k₂)) := by
  have hper : Function.Periodic samplePendubotDesign.U_fn (2 * Real.pi) := fun x ↦ by
    dsimp [samplePendubotDesign, sampleW]; rw [Real.cos_add_two_pi]
  let wells := samplePendubotDesign.periodic_localPotentialWell rfl hper
  have hdisj : Pairwise fun k₁ k₂ : ℤ ↦ Disjoint (Set.Ioo (wells k₁).a_min (wells k₁).b_min)
      (Set.Ioo (wells k₂).a_min (wells k₂).b_min) := fun k₁ k₂ hne ↦ Set.disjoint_left.mpr
    fun x hx₁ hx₂ ↦ by
      dsimp [wells, IIOrbitalDesign.periodic_localPotentialWell, samplePendubotDesign] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        nlinarith [Real.pi_pos, hx₁.2, hx₂.1]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith [Real.pi_pos, hx₂.2, hx₁.1]
  have hc : ∀ k : ℤ, (15 / 8 : ℝ) ∈ Set.Ioo (samplePendubotDesign.U_fn (wells k).ξ₁_star)
      (min (samplePendubotDesign.U_fn (wells k).a_min)
        (samplePendubotDesign.U_fn (wells k).b_min)) := fun k ↦ by
    have hshift : ∀ y : ℝ, samplePendubotDesign.U_fn (y + k * (2 * Real.pi)) =
        samplePendubotDesign.U_fn y := fun y ↦ by simpa [zsmul_eq_mul] using hper.int_mul k y
    dsimp [wells, IIOrbitalDesign.periodic_localPotentialWell]; rw [hshift, hshift, hshift]
    dsimp [samplePendubotDesign, sampleW]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [Real.cos_pi, Real.cos_pi_div_two, hcos3]; norm_num
  obtain ⟨⟨X, T, hXT, hpair⟩, _⟩ :=
    multiple_minima_disjoint_periodic_orbits samplePendubotDesign wells hdisj 1 1 hc
  exact ⟨samplePendubotSys, samplePendubotDesign, wells, X, T, fun _ ↦ rfl, hXT, hpair⟩

private noncomputable def samplePendubot_zeroWell :
    LocalPotentialWell samplePendubotDesign :=
  { a_min := -Real.pi / 2, ξ₁_star := 0, b_min := Real.pi / 2,
    Icc_sub_dom := fun _ _ ↦ trivial,
    a_min_lt := by linarith [Real.pi_pos],
    lt_b_min := by linarith [Real.pi_pos],
    U_deriv_neg_left := fun x hx ↦ by
      dsimp [samplePendubotDesign, samplePendubotSys]
      have hsin : Real.sin x < 0 := by
        have hpos : 0 < Real.sin (-x) :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hx.2) (by linarith [Real.pi_pos, hx.1])
        linarith [Real.sin_neg x]
      have hcos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [Real.pi_pos, hx.2]⟩
      have hsin2 : Real.sin (x + x) < 0 := by
        rw [← two_mul, Real.sin_two_mul]
        nlinarith
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hsin2 (sampleW_pos x))
        (div_pos zero_lt_one (sq_pos_of_pos (sampleW_pos x))),
    U_deriv_pos_right := fun x hx ↦ by
      dsimp [samplePendubotDesign, samplePendubotSys]
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
      have hcos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
      have hsin2 : 0 < Real.sin (x + x) := by
        rw [← two_mul, Real.sin_two_mul]
        positivity
      exact mul_pos (div_pos hsin2 (sampleW_pos x))
        (div_pos zero_lt_one (sq_pos_of_pos (sampleW_pos x))) }

/-- Concrete **Remark 3** witness with two genuinely distinct local
minima modulo `2π` on `AddCircle (2 * Real.pi)` for the same `2π`-periodic Pendubot controller:
well 1 (`[-π/2, π/2]` around `ξ₁* = 0`, `U(0) = 48/25`) and well 2 (`[π/2, 3π/2]` around
`ξ₁* = π`, `U(π) = 16/9`) simultaneously sustain non-trivial closed-loop periodic orbits at shared
energy `c = 49/25` that are disjoint in `ℝ⁴` and even modulo `2π` on `AddCircle (2 * Real.pi)`. -/
theorem multiWellPendubot_distinct_mod_two_pi_wells :
    ∃ (sys : Underactuated2DOFSystem) (design : IIOrbitalDesign sys)
      (w₀ w_pi : LocalPotentialWell design) (X₀ X_pi : ℝ → StateVec 2) (T₀ T_pi : ℝ),
      Function.Periodic design.U_fn (2 * Real.pi) ∧
      w₀.a_min = -Real.pi / 2 ∧ w₀.ξ₁_star = 0 ∧ w₀.b_min = Real.pi / 2 ∧
      w_pi.a_min = Real.pi / 2 ∧ w_pi.ξ₁_star = Real.pi ∧ w_pi.b_min = 3 * Real.pi / 2 ∧
      design.U_fn w₀.ξ₁_star = 48 / 25 ∧ design.U_fn w_pi.ξ₁_star = 16 / 9 ∧
      (0 : AddCircle (2 * Real.pi)) ≠ (Real.pi : AddCircle (2 * Real.pi)) ∧
      IsNonTrivialPeriodicOrbit (design.closedLoopField 1 1) (design.immersionMap ∘ X₀) T₀ ∧
      IsNonTrivialPeriodicOrbit (design.closedLoopField 1 1) (design.immersionMap ∘ X_pi) T_pi ∧
      (∀ t : ℝ, X₀ t 0 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ t : ℝ, X_pi t 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X₀) t) = 0) ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X_pi) t) = 0) ∧
      (∀ t : ℝ, design.targetHamiltonian (X₀ t) = 49 / 25) ∧
      (∀ t : ℝ, design.targetHamiltonian (X_pi t) = 49 / 25) ∧
      (∀ t₁ t₂ : ℝ,
        (X₀ t₁ 0 : AddCircle (2 * Real.pi)) ≠ (X_pi t₂ 0 : AddCircle (2 * Real.pi))) ∧
      Disjoint (Set.range (design.immersionMap ∘ X₀))
        (Set.range (design.immersionMap ∘ X_pi)) := by
  have hper : Function.Periodic samplePendubotDesign.U_fn (2 * Real.pi) := fun x ↦ by
    dsimp [samplePendubotDesign, sampleW]; rw [Real.cos_add_two_pi]
  let w₀ : LocalPotentialWell samplePendubotDesign := samplePendubot_zeroWell
  let w_pi : LocalPotentialWell samplePendubotDesign := samplePendubotDesign.canonicalWell
  let wells : Fin 2 → LocalPotentialWell samplePendubotDesign := ![w₀, w_pi]
  have hdisj : Pairwise fun i j : Fin 2 ↦
      Disjoint (Set.Ioo (wells i).a_min (wells i).b_min)
        (Set.Ioo (wells j).a_min (wells j).b_min) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
        dsimp [wells, w₀, w_pi, samplePendubot_zeroWell] at hx₀ hx₁
        simp only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min] at hx₁
        dsimp [samplePendubotDesign] at hx₁
        linarith [hx₀.2, hx₁.1]
    · exact Set.disjoint_left.mpr fun x hx₁ hx₀ ↦ by
        dsimp [wells, w₀, w_pi, samplePendubot_zeroWell] at hx₀ hx₁
        simp only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min] at hx₁
        dsimp [samplePendubotDesign] at hx₁
        linarith [hx₀.2, hx₁.1]
    · exact absurd rfl hij
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hU0 : samplePendubotDesign.U_fn 0 = 48 / 25 := by
    dsimp [samplePendubotDesign, sampleW]; rw [Real.cos_zero]; norm_num
  have hUpi : samplePendubotDesign.U_fn Real.pi = 16 / 9 := by
    dsimp [samplePendubotDesign, sampleW]; rw [Real.cos_pi]; norm_num
  have hUhalf : samplePendubotDesign.U_fn (Real.pi / 2) = 2 := by
    dsimp [samplePendubotDesign, sampleW]; rw [Real.cos_pi_div_two]; norm_num
  have hUneghalf : samplePendubotDesign.U_fn (-Real.pi / 2) = 2 := by
    dsimp [samplePendubotDesign, sampleW]
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  have hU3half : samplePendubotDesign.U_fn (3 * Real.pi / 2) = 2 := by
    dsimp [samplePendubotDesign, sampleW]; rw [hcos3]; norm_num
  have hc : ∀ i : Fin 2, (49 / 25 : ℝ) ∈ Set.Ioo (samplePendubotDesign.U_fn (wells i).ξ₁_star)
      (min (samplePendubotDesign.U_fn (wells i).a_min)
        (samplePendubotDesign.U_fn (wells i).b_min)) := fun i ↦ by
    fin_cases i
    · dsimp [wells, w₀, samplePendubot_zeroWell]
      rw [hU0, hUneghalf, hUhalf, min_self]; norm_num
    · dsimp [wells, w_pi]
      simp only [IIOrbitalDesign.canonicalWell_ξ₁_star, IIOrbitalDesign.canonicalWell_a_min,
        IIOrbitalDesign.canonicalWell_b_min]
      change (49 / 25 : ℝ) ∈ Set.Ioo (samplePendubotDesign.U_fn Real.pi)
        (min (samplePendubotDesign.U_fn (Real.pi / 2))
          (samplePendubotDesign.U_fn (3 * Real.pi / 2)))
      rw [hUpi, hUhalf, hU3half, min_self]; norm_num
  obtain ⟨⟨X, T, hXT, hpair⟩, _⟩ :=
    multiple_minima_disjoint_periodic_orbits samplePendubotDesign wells hdisj 1 1 hc
  have h0_ne_pi : (0 : AddCircle (2 * Real.pi)) ≠ (Real.pi : AddCircle (2 * Real.pi)) := by
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h.symm
    rw [zsmul_eq_mul] at hk
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk1
      nlinarith [Real.pi_pos]
  have hmod_disj : ∀ t₁ t₂ : ℝ,
      (X 0 t₁ 0 : AddCircle (2 * Real.pi)) ≠ (X 1 t₂ 0 : AddCircle (2 * Real.pi)) := by
    intro t₁ t₂ h
    have hsub : ((X 1 t₂ 0 - X 0 t₁ 0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, ← h, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub
    rw [zsmul_eq_mul] at hk
    have hx₀ := (hXT 0).2.1 t₁
    have hx₁ := (hXT 1).2.1 t₂
    dsimp [wells, w₀, w_pi, samplePendubot_zeroWell] at hx₀ hx₁
    simp only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min] at hx₁
    change X 1 t₂ 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) at hx₁
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos, hx₀.2, hx₁.1]
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk1
      nlinarith [Real.pi_pos, hx₀.1, hx₁.2]
  exact ⟨samplePendubotSys, samplePendubotDesign, w₀, w_pi, X 0, X 1, T 0, T 1,
    hper, rfl, rfl, rfl, rfl, rfl, rfl, hU0, hUpi, h0_ne_pi,
    (hXT 0).1, (hXT 1).1, (hXT 0).2.1, (hXT 1).2.1,
    (hXT 0).2.2.1, (hXT 1).2.2.1, (hXT 0).2.2.2, (hXT 1).2.2.2,
    hmod_disj, hpair (by decide : (0 : Fin 2) ≠ 1)⟩

private lemma contDiff_samplePendubot_closedLoop :
    ContDiff ℝ 1 (samplePendubotDesign.closedLoopField 1 1) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ 1 (fun y : StateVec 4 ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hw : ContDiff ℝ 1 (fun y : StateVec 4 ↦ sampleW (y 0)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (hp 0)))
  have hsin0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ Real.sin (y 0)) :=
    Real.contDiff_sin.comp (hp 0)
  have hcos0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ Real.cos (y 0)) :=
    Real.contDiff_cos.comp (hp 0)
  have hsin10 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ Real.sin (y 1 + y 0)) :=
    Real.contDiff_sin.comp ((hp 1).add (hp 0))
  have hu : ContDiff ℝ 1 (samplePendubotDesign.orbitalController 1 1) := by
    have h1 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
        -((1 * ((y 3) ^ 2 * ((1 / 2) * Real.sin (y 0)) + (y 2) ^ 2 * 0) -
          1 * 0 * (y 2) ^ 2) / sampleW (y 0))) :=
      (((contDiff_const.mul (((hp 3).pow 2).mul (contDiff_const.mul hsin0) |>.add
        (((hp 2).pow 2).mul contDiff_const))).sub
          ((contDiff_const.mul contDiff_const).mul ((hp 2).pow 2))).div hw
            fun y ↦ (sampleW_pos (y 0)).ne').neg
    have h2 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
        (1 * Real.sin (y 1 + y 0) + 1 * (1 * (y 1 - y 0) + 1 * (y 3 - 1 * y 2))) /
          sampleW (y 0)) :=
      ((contDiff_const.mul hsin10).add (contDiff_const.mul
        ((contDiff_const.mul ((hp 1).sub (hp 0))).add
          (contDiff_const.mul ((hp 3).sub (contDiff_const.mul (hp 2))))))).div hw
            fun y ↦ (sampleW_pos (y 0)).ne'
    convert h1.sub h2 using 1
    ext y
    simp [IIOrbitalDesign.orbitalController_def, samplePendubotDesign, samplePendubotSys]
  have hpi : ContDiff ℝ 1
      (fun y : StateVec 4 ↦ fun i : Fin 4 ↦ samplePendubotDesign.closedLoopField 1 1 y i) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 2
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 3
    · have hdrift2 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
          -(1 / (1 : ℝ)) * (((1 / 2) * Real.sin (y 0)) * (y 3) ^ 2 +
            0 * (y 2) ^ 2 + Real.sin (y 1 + y 0)) +
          samplePendubotDesign.orbitalController 1 1 y *
            -((1 + (1 / 2) * Real.cos (y 0)) / 1)) :=
        (contDiff_const.mul ((((contDiff_const.mul hsin0).mul ((hp 3).pow 2)).add
          (contDiff_const.mul ((hp 2).pow 2))).add hsin10)).add
            (hu.mul ((contDiff_const.add (contDiff_const.mul hcos0)).div_const 1).neg)
      convert hdrift2 using 1
      ext y; rw [IIOrbitalDesign.closedLoopField_def]; simp [samplePendubotSys]
    · simpa [IIOrbitalDesign.closedLoopField_def] using hu
  have heq : samplePendubotDesign.closedLoopField 1 1 =
      fun y : StateVec 4 ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun i ↦ samplePendubotDesign.closedLoopField 1 1 y i) := by
    ext y i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm :
    (Fin 4 → ℝ) →L[ℝ] StateVec 4).contDiff.comp hpi

/-- Unconditional off-manifold global trajectory existence on the `2π`-periodic Pendubot model:
there exist a mechanical system, an `IIOrbitalDesign`, and a global forward trajectory `x` starting
strictly off the target manifold (`φ(x(0)) ≠ 0`) that remains in `(π/2, 3π/2)` for all `t ≥ 0` and
converges to `ℳ` (`φ(x(t)) → 0`). -/
theorem samplePendubot_offManifold_global_trajectory_exists :
    ∃ (sys : Underactuated2DOFSystem) (design : IIOrbitalDesign sys) (x : ℝ → StateVec 4),
      design.manifoldMap (x 0) ≠ 0 ∧
      (∀ t ≥ 0, HasDerivAt x (design.closedLoopField 1 1 (x t)) t) ∧
      (∀ t ≥ 0, x t 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∧
      Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) := by
  let δ : ℝ := 1 / 10000
  let x₀ : StateVec 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i ↦
    match i with
    | 0 => Real.pi
    | 1 => Real.pi + δ
    | 2 => 0
    | 3 => 0
  have hx0_0 : x₀ 0 = Real.pi := rfl
  have hx0_1 : x₀ 1 = Real.pi + δ := rfl
  have hx0_2 : x₀ 2 = 0 := rfl
  have hx0_3 : x₀ 3 = 0 := rfl
  have hφ0_0 : samplePendubotDesign.manifoldMap x₀ 0 = δ := by
    simp [samplePendubotDesign, hx0_0, hx0_1]
  have hφ0_1 : samplePendubotDesign.manifoldMap x₀ 1 = 0 := by
    simp [samplePendubotDesign, hx0_2, hx0_3]
  have hφ_ne : samplePendubotDesign.manifoldMap x₀ ≠ 0 := by
    intro h0
    have := congrArg (fun z : StateVec 2 ↦ z 0) h0
    rw [hφ0_0] at this; norm_num [δ] at this
  have hC_eq : dampedOscillatorBoundC 1 1 = 8 := by
    rw [dampedOscillatorBoundC_def]; norm_num
  have hlam_eq : dampedOscillatorDecayRate 1 1 = 1 / 4 := by
    rw [dampedOscillatorDecayRate_def]; norm_num
  have hm_min_Icc : ∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
      (4 / 25 : ℝ) ≤ samplePendubotDesign.m_fn u := fun u _ ↦ by
    dsimp [samplePendubotDesign, sampleW]
    have hw_pos : 0 < 2 + (1 / 2) * Real.cos u := by linarith [Real.neg_one_le_cos u]
    have hw_ub : 2 + (1 / 2) * Real.cos u ≤ 5 / 2 := by linarith [Real.cos_le_one u]
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hw_pos)]
    nlinarith
  have hM_ratio_Icc : ∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
      |samplePendubotDesign.m_fn u / samplePendubotDesign.s_fn u| ≤ 2 ∧
      |samplePendubotSys.c_bar_u u| ≤ 2 ∧ |samplePendubotSys.m_au u| ≤ 2 := fun u _ ↦ by
    dsimp [samplePendubotDesign, samplePendubotSys, sampleW]
    have hw_lb : 3 / 2 ≤ 2 + (1 / 2) * Real.cos u := by linarith [Real.neg_one_le_cos u]
    have hw_pos : 0 < 2 + (1 / 2) * Real.cos u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (div_pos (div_pos zero_lt_one (sq_pos_of_pos hw_pos)) hw_pos), div_div,
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 + (1 / 2) * Real.cos u - 3 / 2)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_sin_le_one u]
    · rw [abs_of_pos (by linarith [Real.neg_one_le_cos u])]
      linarith [Real.cos_le_one u]
  have hM_gradU_Icc : ∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC 1 1 *
        ((samplePendubotDesign.manifoldMap x₀ 0) ^ 2 +
          (samplePendubotDesign.manifoldMap x₀ 1) ^ 2)) →
        |samplePendubotSys.gradU_V u (samplePendubotDesign.K_fn u) -
          samplePendubotSys.gradU_V u (samplePendubotDesign.K_fn u + z₁)| ≤ 1 * |z₁| := by
    intro u _ z₁ _
    exact samplePendubotDesign.gradU_V_lipschitz_of_bound (M := 1) trivial fun s _ ↦
      Real.abs_cos_le_one _
  have hR_well : samplePendubotDesign.wellEnergyBound 1 1 x₀ (4 / 25) 2 1 1 (1 / 100) <
      min (samplePendubotDesign.U_fn (Real.pi / 2))
        (samplePendubotDesign.U_fn (3 * Real.pi / 2)) -
        samplePendubotDesign.U_fn Real.pi := by
    have hbar : min (samplePendubotDesign.U_fn (Real.pi / 2))
        (samplePendubotDesign.U_fn (3 * Real.pi / 2)) -
        samplePendubotDesign.U_fn Real.pi = 2 / 9 := by
      dsimp [samplePendubotDesign, sampleW]
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      rw [Real.cos_pi, Real.cos_pi_div_two, hcos3]; norm_num
    rw [hbar, IIOrbitalDesign.wellEnergyBound_def]
    dsimp only
    rw [hC_eq, hlam_eq, hφ0_0, hφ0_1]
    set Z₀ := Real.sqrt (8 * (δ ^ 2 + 0 ^ 2))
    have hZ₀_nonneg : 0 ≤ Z₀ := Real.sqrt_nonneg _
    have hZ₀_le : Z₀ ≤ 3 / 10000 := by
      have hsq : 8 * (δ ^ 2 + 0 ^ 2) ≤ (3 / 10000 : ℝ) ^ 2 := by norm_num [δ]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hsqrt_m : Real.sqrt (2 / (4 / 25 : ℝ)) ≤ 4 := by
      have hsq : (2 / (4 / 25 : ℝ)) ≤ (4 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hsqrt_r : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    set u_exp := 2 / (4 / 25 : ℝ) * (2 * max (2 : ℝ) 0 ^ 2 * max (1 : ℝ) 0 * Z₀) /
      (2 * ((1 / 4 : ℝ) / 2))
    have hu_nonneg : 0 ≤ u_exp := by dsimp [u_exp]; positivity
    have hu_le : u_exp ≤ 3 / 20 := by
      have h1 : u_exp = 400 * Z₀ := by dsimp [u_exp]; norm_num; ring
      linarith
    have hexp_le : Real.exp u_exp ≤ 20 / 17 := by
      have h1 := Real.add_one_le_exp (-u_exp)
      have h2 : (17 / 20 : ℝ) * Real.exp u_exp ≤ 1 := by
        calc (17 / 20 : ℝ) * Real.exp u_exp ≤ (-u_exp + 1) * Real.exp u_exp :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
          _ ≤ Real.exp (-u_exp) * Real.exp u_exp :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    set a₂ := max (2 : ℝ) 0 *
      (max (1 : ℝ) 0 * Z₀ + max (2 : ℝ) 0 * Z₀ ^ 2 + max (2 : ℝ) 0 * (1 + 1) * Z₀)
    have ha₂_nonneg : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have ha₂_le : a₂ ≤ 1 / 250 := by
      have h1 : a₂ = 10 * Z₀ + 4 * Z₀ ^ 2 := by dsimp [a₂]; norm_num; ring
      nlinarith
    have hterm_le : Real.sqrt (1 / 100 : ℝ) +
        Real.sqrt (2 / (4 / 25 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2)) ≤ 17 / 100 := by
      rw [hsqrt_r]
      have hdiv : Real.sqrt (2 / (4 / 25 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2)) ≤ 16 * a₂ := by
        have hmul : Real.sqrt (2 / (4 / 25 : ℝ)) * a₂ ≤ 4 * a₂ :=
          mul_le_mul_of_nonneg_right hsqrt_m ha₂_nonneg
        rw [show (2 * ((1 / 4 : ℝ) / 2)) = 1 / 4 by norm_num]
        linarith
      linarith
    have hprod_le : (Real.sqrt (1 / 100 : ℝ) +
        Real.sqrt (2 / (4 / 25 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2))) * Real.exp u_exp ≤ 1 / 5 := by
      calc _ ≤ (17 / 100 : ℝ) * (20 / 17 : ℝ) :=
            mul_le_mul hterm_le hexp_le (Real.exp_nonneg _) (by norm_num)
        _ = 1 / 5 := by norm_num
    have hsq_lt : ((Real.sqrt (1 / 100 : ℝ) +
        Real.sqrt (2 / (4 / 25 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2))) *
          Real.exp u_exp) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod_le 2
    linarith [show (1 / 5 : ℝ) ^ 2 < 2 / 9 by norm_num]
  obtain ⟨x, hx0_eq, hx_sol, hφ_lim, _, _, _⟩ :=
    samplePendubotDesign.canonicalWell.existsUnique_well_trapped_trajectory
      zero_lt_one zero_lt_one contDiff_samplePendubot_closedLoop.contDiffOn
      (x₀ := x₀)
      ⟨by dsimp [IIOrbitalDesign.canonicalWell, samplePendubotDesign]
          rw [hx0_0]; linarith [Real.pi_pos],
       by dsimp [IIOrbitalDesign.canonicalWell, samplePendubotDesign]
          rw [hx0_0]; linarith [Real.pi_pos]⟩
      (by norm_num) hm_min_Icc hM_ratio_Icc hM_gradU_Icc
      (fun _ _ ↦ by simp [samplePendubotDesign]) (by norm_num)
      (by dsimp [IIOrbitalDesign.canonicalWell, samplePendubotDesign, sampleW]
          rw [targetHamiltonianVal_def, hx0_0, hx0_2, Real.cos_pi]; norm_num)
      hR_well
  exact ⟨samplePendubotSys, samplePendubotDesign, x, hx0_eq.symm ▸ hφ_ne,
    fun t ht ↦ (hx_sol t ht).2, fun t ht ↦ (hx_sol t ht).1, hφ_lim⟩

end MultipleMinima

end Papers.arxiv_2109_06724
