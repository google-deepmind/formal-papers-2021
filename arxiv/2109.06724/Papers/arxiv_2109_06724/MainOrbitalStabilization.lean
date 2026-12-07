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
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.ImmersionInvariance
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Proposition 2: Closed-Loop Boundedness, Well Trapping, and Orbital Stabilization

This module completes the formalization of Section 3 and **Proposition 2** of Romero and Yi
(`arXiv:2109.06724v2`) on top of `ImmersionDesign`:

- Finite-interval (`[0, T]`) and global (`[0, ∞)`) closed-loop energy and velocity bounds via the
  Bernoulli differential comparison inequality (`\eqref{dot_r}`).
- Compact-domain boundedness and attractivity (`proposition2_of_compact_domain`).
- Global `2π`-periodic circular-domain boundedness on `AddCircle (2 * Real.pi)`
  (`proposition2_of_periodic_domain`).
- Potential-well forward trapping on arbitrary open domains `dom` (`proposition2_well_trapped`).
- **Proposition 2**: end-to-end lifting of the target periodic-orbit family onto
  `ℳ`, `ω`-limit set inclusion `ω(x) ⊆ ℳ`, and distance convergence `dist(x(t), ℳ) → 0`.

## Main declarations

- `IIOrbitalDesign.closedLoop_energy_bound_Icc`: `[0, T]` energy, velocity, and manifold decay
  bounds.
- `IIOrbitalDesign.closedLoop_velocity_bounded_and_attractive`,
  `IIOrbitalDesign.proposition2_closedLoop_bounded_and_attractive`: global bounds on `[0, ∞)`.
- `IIOrbitalDesign.proposition2_of_compact_domain`: compact `K_dom ⊆ dom` boundedness and
  `z(t) → 0`.
- `IIOrbitalDesign.proposition2_of_periodic_domain`: global circular-domain orbital stabilization
  on `AddCircle (2 * Real.pi)`.
- `IIOrbitalDesign.proposition2_well_trapped`: exit-time invariant trapping inside `(a_min, b_min)`.
- `IIOrbitalDesign.eq_manifoldMap_of_isAugmentedTrajectory`,
  `IIOrbitalDesign.proposition2_ii_orbital_stabilization`: full Proposition 2.

## Source correspondence

- Section 3, Proposition 2 (`\label{pro2}`, lines 548–868), and equations
  `\eqref{fsys}`, `\eqref{dotH}`, `\eqref{dot_Hx}`, `\eqref{dot_r}` of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

section EnergyAndBoundedness

/-- Finite-interval `[0, T]` energy, velocity, and off-manifold exponential decay bounds for
closed-loop trajectories staying inside `dom`, using explicit constants `dampedOscillatorBoundC` and
`dampedOscillatorDecayRate`. -/
theorem closedLoop_energy_bound_Icc {γ₁ γ₂ T : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4}
    (hdom : ∀ s ∈ Set.Icc 0 T, x s 0 ∈ design.dom)
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x s)) s)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ}
    (hm_min_pos : 0 < m_min)
    (hm_min_le : ∀ s ∈ Set.Icc 0 T, m_min ≤ design.m_fn (x s 0))
    (hM_ratio : ∀ s ∈ Set.Icc 0 T,
      |design.m_fn (x s 0) / design.s_fn (x s 0)| ≤ M_ratio ∧
      |sys.c_bar_u (x s 0)| ≤ M_ratio ∧
      |sys.m_au (x s 0)| ≤ M_ratio)
    (hM_gradU : ∀ s ∈ Set.Icc 0 T,
      |sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
        sys.gradU_V (x s 0) (design.K_fn (x s 0) + design.manifoldMap (x s) 0)| ≤
        M_gradU * |design.manifoldMap (x s) 0|)
    (hM_dK : ∀ s ∈ Set.Icc 0 T, |design.dK_fn (x s 0)| ≤ M_dK)
    (hr₀_pos : 0 < r₀)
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
    ∀ t ∈ Set.Icc 0 T,
      (|design.manifoldMap (x t) 0| ≤ Z₀ * Real.exp (-k₁ * t) ∧
        |design.manifoldMap (x t) 1| ≤ Z₀ * Real.exp (-k₁ * t)) ∧
      (targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2) -
        design.U_fn design.ξ₁_star ≤ R_max) ∧
      (|x t 2| ≤ Real.sqrt ((2 / m_min) * R_max)) ∧
      (|x t 3| ≤ M_k * Real.sqrt ((2 / m_min) * R_max) + Z₀) := by
  dsimp only
  let C_z := dampedOscillatorBoundC γ₁ γ₂
  let lam := dampedOscillatorDecayRate γ₁ γ₂
  have hCz_pos : 0 < C_z := dampedOscillatorBoundC_pos hγ₁ γ₂
  have hlam_pos : 0 < lam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
  let z₁ : ℝ → ℝ := fun t => design.manifoldMap (x t) 0
  let z₂ : ℝ → ℝ := fun t => design.manifoldMap (x t) 1
  have hz_dyn : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt z₁ (z₂ s) s ∧ HasDerivAt z₂ (-γ₁ * z₁ s - γ₂ * z₂ s) s :=
    fun s hs => design.closedLoop_z_dynamics γ₁ γ₂ (hdom s hs) (hx s hs)
  have hz_sq_bound := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
    (fun s hs => (hz_dyn s hs).1) (fun s hs => (hz_dyn s hs).2)
  set Z₀ : ℝ := Real.sqrt (C_z * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2))
  have hZ₀_nonneg : 0 ≤ Z₀ := Real.sqrt_nonneg _
  have hz_abs_bound : ∀ t ∈ Set.Icc 0 T,
      |z₁ t| ≤ Z₀ * Real.exp (-(lam / 2) * t) ∧ |z₂ t| ≤ Z₀ * Real.exp (-(lam / 2) * t) := by
    intro t ht
    have hsq := hz_sq_bound t ht
    have hsq0 : Z₀ ^ 2 = C_z * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-lam * t) = (Real.exp (-(lam / 2) * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h1 : (z₁ t) ^ 2 ≤ (Z₀ * Real.exp (-(lam / 2) * t)) ^ 2 := by
      calc (z₁ t) ^ 2 ≤ (z₁ t) ^ 2 + (z₂ t) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ C_z * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t) := hsq
      _ = Z₀ ^ 2 * Real.exp (-(lam / 2) * t) ^ 2 := by rw [hsq0, hexp]
      _ = (Z₀ * Real.exp (-(lam / 2) * t)) ^ 2 := by ring
    have h2 : (z₂ t) ^ 2 ≤ (Z₀ * Real.exp (-(lam / 2) * t)) ^ 2 := by
      calc (z₂ t) ^ 2 ≤ (z₁ t) ^ 2 + (z₂ t) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ C_z * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * Real.exp (-lam * t) := hsq
      _ = Z₀ ^ 2 * Real.exp (-(lam / 2) * t) ^ 2 := by rw [hsq0, hexp]
      _ = (Z₀ * Real.exp (-(lam / 2) * t)) ^ 2 := by ring
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' h1 (mul_nonneg hZ₀_nonneg (Real.exp_nonneg _))),
      abs_le.mpr (abs_le_of_sq_le_sq' h2 (mul_nonneg hZ₀_nonneg (Real.exp_nonneg _)))⟩
  let M_r := max M_ratio 0
  let M_g := max M_gradU 0
  let M_k := max M_dK 0
  have hM_k_nonneg : 0 ≤ M_k := le_max_right _ _
  let H_shift : ℝ → ℝ := fun t =>
    targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2) - design.U_fn design.ξ₁_star
  let H_shift' : ℝ → ℝ := fun t =>
    design.energyPerturbEps1 (x t) (design.manifoldMap (x t)) * (x t 2) ^ 2 +
      design.energyPerturbEps2 γ₁ γ₂ (x t) (design.manifoldMap (x t)) * (x t 2)
  set a₁ : ℝ := 2 * M_r ^ 2 * M_k * Z₀
  set a₂ : ℝ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
  set tilde_a₁ : ℝ := (2 / m_min) * a₁
  set tilde_a₂ : ℝ := Real.sqrt (2 / m_min) * a₂
  set k₁ : ℝ := lam / 2
  have hk₁_pos : 0 < k₁ := half_pos hlam_pos
  have hH_ineq : ∀ s ∈ Set.Icc 0 T,
      H_shift' s ≤ tilde_a₁ * Real.exp (-k₁ * s) * H_shift s +
        tilde_a₂ * Real.exp (-k₁ * s) * Real.sqrt (H_shift s) := by
    intro s hs
    obtain ⟨_, hx3_sq, hx3_abs⟩ := conservative_1dof_energy_shifted_bounds (ξ₂ := x s 2)
      hm_min_pos (hm_min_le s hs) (design.U_min_le (x s 0) (hdom s hs))
    obtain ⟨hrat1, hrat2, hrat3⟩ := hM_ratio s hs
    have hrat1' := hrat1.trans (le_max_left M_ratio 0)
    have hrat2' := hrat2.trans (le_max_left M_ratio 0)
    have hrat3' := hrat3.trans (le_max_left M_ratio 0)
    have hdK' := (hM_dK s hs).trans (le_max_left M_dK 0)
    have hgrad' := (hM_gradU s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left M_gradU 0) (abs_nonneg _))
    obtain ⟨hz1_le, hz2_le⟩ := hz_abs_bound s hs
    have hexp_le_one : Real.exp (-k₁ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hs.1]
    have heps1 : |design.energyPerturbEps1 (x s) (design.manifoldMap (x s))| ≤
        a₁ * Real.exp (-k₁ * s) := by
      rw [energyPerturbEps1_def]
      have hrew : -2 * (sys.c_bar_u (x s 0) * design.dK_fn (x s 0) * z₂ s * design.m_fn (x s 0)) /
          design.s_fn (x s 0) =
          -2 * (design.m_fn (x s 0) / design.s_fn (x s 0)) * sys.c_bar_u (x s 0) *
            design.dK_fn (x s 0) * z₂ s := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |design.m_fn (x s 0) / design.s_fn (x s 0)| * |sys.c_bar_u (x s 0)| *
            |design.dK_fn (x s 0)| * |z₂ s|
            ≤ 2 * M_r * M_r * M_k * (Z₀ * Real.exp (-k₁ * s)) := by gcongr
        _ = a₁ * Real.exp (-k₁ * s) := by simp [a₁]; ring
    have heps2 : |design.energyPerturbEps2 γ₁ γ₂ (x s) (design.manifoldMap (x s))| ≤
        a₂ * Real.exp (-k₁ * s) := by
      rw [energyPerturbEps2_def]
      have hterm1 :
          |((sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
              sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) / design.s_fn (x s 0)) *
            design.m_fn (x s 0)| ≤ M_r * M_g * Z₀ * Real.exp (-k₁ * s) := by
        have hrew : ((sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
            sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) / design.s_fn (x s 0)) *
            design.m_fn (x s 0) =
            (design.m_fn (x s 0) / design.s_fn (x s 0)) *
              (sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
                sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) := by ring
        rw [hrew, abs_mul]
        calc
          |design.m_fn (x s 0) / design.s_fn (x s 0)| *
              |sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
                sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)|
              ≤ M_r * (M_g * |z₁ s|) := by gcongr
          _ ≤ M_r * (M_g * (Z₀ * Real.exp (-k₁ * s))) := by gcongr
          _ = M_r * M_g * Z₀ * Real.exp (-k₁ * s) := by ring
      have hterm2 :
          |(sys.c_bar_u (x s 0) * (z₂ s) ^ 2 * design.m_fn (x s 0)) / design.s_fn (x s 0)| ≤
            M_r * (M_r * Z₀ ^ 2) * Real.exp (-k₁ * s) := by
        have hrew : (sys.c_bar_u (x s 0) * (z₂ s) ^ 2 * design.m_fn (x s 0)) / design.s_fn (x s 0) =
            (design.m_fn (x s 0) / design.s_fn (x s 0)) * sys.c_bar_u (x s 0) * (z₂ s) ^ 2 := by
          ring
        rw [hrew, abs_mul, abs_mul, abs_pow]
        have hz2_sq : |z₂ s| ^ 2 ≤ Z₀ ^ 2 * Real.exp (-k₁ * s) := by
          calc
            |z₂ s| ^ 2 ≤ (Z₀ * Real.exp (-k₁ * s)) ^ 2 := by gcongr
            _ = Z₀ ^ 2 * Real.exp (-k₁ * s) * Real.exp (-k₁ * s) := by ring
            _ ≤ Z₀ ^ 2 * Real.exp (-k₁ * s) * 1 := by gcongr
            _ = Z₀ ^ 2 * Real.exp (-k₁ * s) := by ring
        calc
          |design.m_fn (x s 0) / design.s_fn (x s 0)| * |sys.c_bar_u (x s 0)| * |z₂ s| ^ 2
              ≤ M_r * M_r * (Z₀ ^ 2 * Real.exp (-k₁ * s)) := by gcongr
          _ = M_r * (M_r * Z₀ ^ 2) * Real.exp (-k₁ * s) := by ring
      have hterm3 :
          |(design.m_fn (x s 0) / design.s_fn (x s 0)) * sys.m_au (x s 0) *
            (γ₁ * z₁ s + γ₂ * z₂ s)| ≤
            M_r * (M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * s) := by
        rw [abs_mul, abs_mul]
        have hlin : |γ₁ * z₁ s + γ₂ * z₂ s| ≤ (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * s) := by
          calc
            |γ₁ * z₁ s + γ₂ * z₂ s| ≤ |γ₁ * z₁ s| + |γ₂ * z₂ s| := abs_add_le _ _
            _ = γ₁ * |z₁ s| + γ₂ * |z₂ s| := by
                rw [abs_mul, abs_mul, abs_of_pos hγ₁, abs_of_pos hγ₂]
            _ ≤ γ₁ * (Z₀ * Real.exp (-k₁ * s)) + γ₂ * (Z₀ * Real.exp (-k₁ * s)) := by gcongr
            _ = (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * s) := by ring
        calc
          |design.m_fn (x s 0) / design.s_fn (x s 0)| * |sys.m_au (x s 0)| *
              |γ₁ * z₁ s + γ₂ * z₂ s|
              ≤ M_r * M_r * ((γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * s)) := by gcongr
          _ = M_r * (M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * s) := by ring
      have htri := abs_sub
        (((sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
            sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) / design.s_fn (x s 0)) *
          design.m_fn (x s 0))
        ((sys.c_bar_u (x s 0) * (z₂ s) ^ 2 * design.m_fn (x s 0)) / design.s_fn (x s 0))
      have htri2 := abs_add_le
        (((sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
            sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) / design.s_fn (x s 0)) *
          design.m_fn (x s 0) -
          (sys.c_bar_u (x s 0) * (z₂ s) ^ 2 * design.m_fn (x s 0)) / design.s_fn (x s 0))
        ((design.m_fn (x s 0) / design.s_fn (x s 0)) * sys.m_au (x s 0) *
          (γ₁ * z₁ s + γ₂ * z₂ s))
      calc
        |((sys.gradU_V (x s 0) (design.K_fn (x s 0)) -
              sys.gradU_V (x s 0) (design.K_fn (x s 0) + z₁ s)) / design.s_fn (x s 0)) *
            design.m_fn (x s 0) -
            (sys.c_bar_u (x s 0) * (z₂ s) ^ 2 * design.m_fn (x s 0)) / design.s_fn (x s 0) +
            (design.m_fn (x s 0) / design.s_fn (x s 0)) * sys.m_au (x s 0) *
              (γ₁ * z₁ s + γ₂ * z₂ s)|
            ≤ _ := htri2
        _ ≤ _ := add_le_add htri le_rfl
        _ ≤ M_r * M_g * Z₀ * Real.exp (-k₁ * s) + M_r * (M_r * Z₀ ^ 2) * Real.exp (-k₁ * s) +
              M_r * (M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * s) := by
            exact add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = a₂ * Real.exp (-k₁ * s) := by simp [a₂]; ring
    calc
      H_shift' s ≤ |H_shift' s| := le_abs_self _
      _ ≤ |design.energyPerturbEps1 (x s) (design.manifoldMap (x s)) * (x s 2) ^ 2| +
            |design.energyPerturbEps2 γ₁ γ₂ (x s) (design.manifoldMap (x s)) * (x s 2)| :=
          abs_add_le _ _
      _ = |design.energyPerturbEps1 (x s) (design.manifoldMap (x s))| * (x s 2) ^ 2 +
            |design.energyPerturbEps2 γ₁ γ₂ (x s) (design.manifoldMap (x s))| * |x s 2| := by
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ (a₁ * Real.exp (-k₁ * s)) * ((2 / m_min) * H_shift s) +
            (a₂ * Real.exp (-k₁ * s)) * (Real.sqrt (2 / m_min) * Real.sqrt (H_shift s)) := by
          gcongr
      _ = tilde_a₁ * Real.exp (-k₁ * s) * H_shift s +
            tilde_a₂ * Real.exp (-k₁ * s) * Real.sqrt (H_shift s) := by
          simp [tilde_a₁, tilde_a₂]; ring
  set R_max : ℝ := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
  have hH_bounded : ∀ t ∈ Set.Icc 0 T, H_shift t ≤ R_max := fun t ht =>
    (energy_le_comparisonSol_Icc (by positivity) (by positivity) hk₁_pos hr₀_pos
      (fun s hs => (design.closedLoop_energy_deriv_eq γ₁ γ₂ (hdom s hs) (hx s hs)).sub_const _)
      hH_ineq hH₀ ht).trans
      (comparisonSol_le_bound (by positivity) (by positivity) hk₁_pos hk₁_pos ht.1)
  set V_x3 : ℝ := Real.sqrt ((2 / m_min) * R_max)
  have hx3_bound : ∀ t ∈ Set.Icc 0 T, |x t 2| ≤ V_x3 := fun t ht => by
    obtain ⟨_, hx3_sq, _⟩ := conservative_1dof_energy_shifted_bounds
      hm_min_pos (hm_min_le t ht) (design.U_min_le (x t 0) (hdom t ht))
    have hsq : (x t 2) ^ 2 ≤ (2 / m_min) * R_max :=
      hx3_sq.trans (mul_le_mul_of_nonneg_left (hH_bounded t ht) (by positivity))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
  have hx4_bound : ∀ t ∈ Set.Icc 0 T, |x t 3| ≤ M_k * V_x3 + Z₀ := fun t ht => by
    have hz2_const : |z₂ t| ≤ Z₀ := (hz_abs_bound t ht).2.trans
      (mul_le_of_le_one_right hZ₀_nonneg (by rw [Real.exp_le_one_iff]; nlinarith [ht.1]))
    have hx3_eq : x t 3 = design.dK_fn (x t 0) * x t 2 + z₂ t := by simp [z₂]
    have hdK' := (hM_dK t ht).trans (le_max_left M_dK 0)
    rw [hx3_eq]
    calc |design.dK_fn (x t 0) * x t 2 + z₂ t|
        ≤ |design.dK_fn (x t 0)| * |x t 2| + |z₂ t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M_k * V_x3 + Z₀ := add_le_add
          (mul_le_mul hdK' (hx3_bound t ht) (abs_nonneg _) hM_k_nonneg) hz2_const
  intro t ht
  exact ⟨hz_abs_bound t ht, hH_bounded t ht, hx3_bound t ht, hx4_bound t ht⟩

private lemma closedLoop_z_global_bounds {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∀ t ≥ 0, |design.manifoldMap (x t) 0| ≤
        Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
          ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2)) := by
  let z₁ : ℝ → ℝ := fun t => design.manifoldMap (x t) 0
  let z₂ : ℝ → ℝ := fun t => design.manifoldMap (x t) 1
  have hz_dyn : ∀ t ≥ 0,
      HasDerivAt z₁ (z₂ t) t ∧ HasDerivAt z₂ (-γ₁ * z₁ t - γ₂ * z₂ t) t :=
    fun t ht => design.closedLoop_z_dynamics γ₁ γ₂ (hdom t ht) (hx t ht)
  obtain ⟨_, _, _, _, _, hz_tendsto⟩ :=
    damped_oscillator_exp_decay hγ₁ hγ₂ (fun t ht => (hz_dyn t ht).1)
      (fun t ht => (hz_dyn t ht).2)
  have hφ_tendsto : Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) := by
    rw [tendsto_stateVec_iff]
    intro i
    fin_cases i
    · exact (continuous_fst.tendsto (0, 0)).comp hz_tendsto
    · exact (continuous_snd.tendsto (0, 0)).comp hz_tendsto
  refine ⟨hφ_tendsto, fun t ht => ?_⟩
  have hCz_pos := dampedOscillatorBoundC_pos hγ₁ γ₂
  have hlam_pos := dampedOscillatorDecayRate_pos hγ₁ hγ₂
  have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
    (fun s hs => (hz_dyn s hs.1).1) (fun s hs => (hz_dyn s hs.1).2) t ⟨ht, le_rfl⟩
  set Z₀ : ℝ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2))
  have hsq0 : Z₀ ^ 2 = dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) ht
  have h1 : (z₁ t) ^ 2 ≤ Z₀ ^ 2 := by
    calc (z₁ t) ^ 2 ≤ (z₁ t) ^ 2 + (z₂ t) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) *
          Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) := hsq
    _ ≤ dampedOscillatorBoundC γ₁ γ₂ * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Z₀ ^ 2 := by rw [hsq0, mul_one]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))

/-- Core velocity-and-energy boundedness and exponential off-manifold convergence on arbitrary
domain `dom` (without requiring `x₁` or `𝒦(x₁)` bounded in `ℝ`), yielding explicit bounds on
`ℋ_shift(t)`, `|x₃(t)|`, and `|x₄(t)|`. -/
theorem closedLoop_velocity_bounded_and_attractive {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4}
    (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_ratio M_gradU M_dK : ℝ}
    (hm_min_pos : 0 < m_min)
    (hm_min_le : ∀ t ≥ 0, m_min ≤ design.m_fn (x t 0))
    (hM_ratio : ∀ t ≥ 0,
      |design.m_fn (x t 0) / design.s_fn (x t 0)| ≤ M_ratio ∧
      |sys.c_bar_u (x t 0)| ≤ M_ratio ∧
      |sys.m_au (x t 0)| ≤ M_ratio)
    (hM_gradU : ∀ t ≥ 0,
      |sys.gradU_V (x t 0) (design.K_fn (x t 0)) -
        sys.gradU_V (x t 0) (design.K_fn (x t 0) + design.manifoldMap (x t) 0)| ≤
        M_gradU * |design.manifoldMap (x t) 0|)
    (hM_dK : ∀ t ≥ 0, |design.dK_fn (x t 0)| ≤ M_dK) :
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ C_z lam : ℝ, 0 < C_z ∧ 0 < lam ∧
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
      let r₀ := max (targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
        design.U_fn design.ξ₁_star) 1
      let R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
      (∀ t ≥ 0, |design.manifoldMap (x t) 0| ≤ Z₀ * Real.exp (-k₁ * t) ∧
        |design.manifoldMap (x t) 1| ≤ Z₀ * Real.exp (-k₁ * t)) ∧
      (∀ t ≥ 0, targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2) -
        design.U_fn design.ξ₁_star ≤ R_max) ∧
      (∀ t ≥ 0, |x t 2| ≤ Real.sqrt ((2 / m_min) * R_max)) ∧
      (∀ t ≥ 0, |x t 3| ≤ M_k * Real.sqrt ((2 / m_min) * R_max) + Z₀) := by
  have hφ_tendsto := (design.closedLoop_z_global_bounds hγ₁ hγ₂ hdom hx).1
  let r₀ := max (targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
    design.U_fn design.ξ₁_star) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound := fun t ht => design.closedLoop_energy_bound_Icc hγ₁ hγ₂
    (fun s hs => hdom s hs.1) (fun s hs => hx s hs.1) hm_min_pos
    (fun s hs => hm_min_le s hs.1) (fun s hs => hM_ratio s hs.1)
    (fun s hs => hM_gradU s hs.1) (fun s hs => hM_dK s hs.1)
    hr₀_pos (le_max_left _ _) t ⟨ht, le_rfl⟩
  refine ⟨hφ_tendsto, dampedOscillatorBoundC γ₁ γ₂, dampedOscillatorDecayRate γ₁ γ₂,
    dampedOscillatorBoundC_pos hγ₁ γ₂, dampedOscillatorDecayRate_pos hγ₁ hγ₂,
    fun t ht => (hbound t ht).1, fun t ht => (hbound t ht).2.1,
    fun t ht => (hbound t ht).2.2.1, fun t ht => (hbound t ht).2.2.2⟩

/-- Full `StateVec 4` boundedness and exponential attractivity from explicit uniform bounds. -/
theorem proposition2_closedLoop_bounded_and_attractive {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4}
    (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_x1 M_ratio M_gradU M_K M_dK : ℝ}
    (hm_min_pos : 0 < m_min)
    (hm_min_le : ∀ t ≥ 0, m_min ≤ design.m_fn (x t 0))
    (hM_x1 : ∀ t ≥ 0, |x t 0| ≤ M_x1)
    (hM_ratio : ∀ t ≥ 0,
      |design.m_fn (x t 0) / design.s_fn (x t 0)| ≤ M_ratio ∧
      |sys.c_bar_u (x t 0)| ≤ M_ratio ∧
      |sys.m_au (x t 0)| ≤ M_ratio)
    (hM_gradU : ∀ t ≥ 0,
      |sys.gradU_V (x t 0) (design.K_fn (x t 0)) -
        sys.gradU_V (x t 0) (design.K_fn (x t 0) + design.manifoldMap (x t) 0)| ≤
        M_gradU * |design.manifoldMap (x t) 0|)
    (hM_K : ∀ t ≥ 0, |design.K_fn (x t 0)| ≤ M_K)
    (hM_dK : ∀ t ≥ 0, |design.dK_fn (x t 0)| ≤ M_dK) :
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B := by
  obtain ⟨hφ, C_z, lam, hCz_pos, hlam_pos, hz_abs, _, hx2_bd, hx3_bd⟩ :=
    design.closedLoop_velocity_bounded_and_attractive hγ₁ hγ₂ hdom hx hm_min_pos hm_min_le
      hM_ratio hM_gradU hM_dK
  set Z₀ := Real.sqrt (C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
    (design.manifoldMap (x 0) 1) ^ 2))
  set R_max := ((Real.sqrt (max (targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
    design.U_fn design.ξ₁_star) 1) +
    (Real.sqrt (2 / m_min) * (max M_ratio 0 * (max M_gradU 0 * Z₀ + max M_ratio 0 * Z₀ ^ 2 +
      max M_ratio 0 * (γ₁ + γ₂) * Z₀))) / (2 * (lam / 2))) *
    Real.exp ((2 / m_min * (2 * max M_ratio 0 ^ 2 * max M_dK 0 * Z₀)) / (2 * (lam / 2)))) ^ 2
  set V_x3 := Real.sqrt ((2 / m_min) * R_max)
  refine ⟨hφ, M_x1 + (M_K + Z₀) + V_x3 + (max M_dK 0 * V_x3 + Z₀), fun t ht => ?_⟩
  have hexp : Real.exp (-(lam / 2) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hlam_pos).le) ht
  have hz1_const : |design.manifoldMap (x t) 0| ≤ Z₀ :=
    (hz_abs t ht).1.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp)
  have hx1_eq : x t 1 = design.K_fn (x t 0) + design.manifoldMap (x t) 0 := by simp
  have hx1_bd : |x t 1| ≤ M_K + Z₀ := by
    rw [hx1_eq]
    exact (abs_add_le _ _).trans (add_le_add (hM_K t ht) hz1_const)
  calc ‖x t‖ ≤ |x t 0| + |x t 1| + |x t 2| + |x t 3| := norm_stateVec4_le (x t)
    _ ≤ M_x1 + (M_K + Z₀) + V_x3 + (max M_dK 0 * V_x3 + Z₀) :=
        by linarith [hM_x1 t ht, hx1_bd, hx2_bd t ht, hx3_bd t ht]

/-- **Compact-domain Proposition 2**: if `K_dom ⊆ dom` is compact and `x₁(t) ∈ K_dom` for all
`t ≥ 0` along a closed-loop trajectory, all uniform coefficient and FTC gradient bounds hold
automatically, yielding `z(t) → 0` and uniform boundedness of `x(t)` in `ℝ⁴`. -/
theorem proposition2_of_compact_domain {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {K_dom : Set ℝ} (hK_comp : IsCompact K_dom) (hK_sub : K_dom ⊆ design.dom)
    {x : ℝ → StateVec 4} (hx_K : ∀ t ≥ 0, x t 0 ∈ K_dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B := by
  have hK_ne : K_dom.Nonempty := ⟨x 0 0, hx_K 0 le_rfl⟩
  have hdom : ∀ t ≥ 0, x t 0 ∈ design.dom := fun t ht => hK_sub (hx_K t ht)
  have hm_cont : ContinuousOn design.m_fn design.dom := fun y hy =>
    (design.hasDerivAt_m y hy).continuousAt.continuousWithinAt
  have hK_cont : ContinuousOn design.K_fn design.dom := fun y hy =>
    (design.hasDerivAt_K y hy).continuousAt.continuousWithinAt
  have hdK_cont : ContinuousOn design.dK_fn design.dom := fun y hy =>
    (design.hasDerivAt_dK y hy).continuousAt.continuousWithinAt
  have hms_cont : ContinuousOn (fun y => design.m_fn y / design.s_fn y) K_dom :=
    (hm_cont.mono hK_sub).div (design.cont_s.mono hK_sub)
      (fun y hy => design.s_ne_zero y (hK_sub hy))
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hK_comp.exists_isMinOn hK_ne (hm_cont.mono hK_sub)
  have hm_min_pos : 0 < design.m_fn y_min := design.m_pos y_min (hK_sub hy_min_mem)
  obtain ⟨M_x1, hM_x1⟩ := (hK_comp.image continuous_id.abs).bddAbove
  obtain ⟨M_ms, hM_ms⟩ := (hK_comp.image_of_continuousOn hms_cont.abs).bddAbove
  obtain ⟨M_cb, hM_cb⟩ := (hK_comp.image_of_continuousOn
    (design.cont_c_bar_u.mono hK_sub).abs).bddAbove
  obtain ⟨M_ma, hM_ma⟩ := (hK_comp.image_of_continuousOn
    (design.cont_m_au.mono hK_sub).abs).bddAbove
  obtain ⟨M_K, hM_K⟩ := (hK_comp.image_of_continuousOn (hK_cont.mono hK_sub).abs).bddAbove
  obtain ⟨M_dK, hM_dK⟩ := (hK_comp.image_of_continuousOn (hdK_cont.mono hK_sub).abs).bddAbove
  let z₁ : ℝ → ℝ := fun t => design.manifoldMap (x t) 0
  set Z₀ : ℝ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2))
  have hz1_bound : ∀ t ≥ 0, |z₁ t| ≤ Z₀ :=
    (design.closedLoop_z_global_bounds hγ₁ hγ₂ hdom hx).2
  let K_box : Set (ℝ × ℝ) := K_dom ×ˢ Set.Icc (-(M_K + Z₀)) (M_K + Z₀)
  have hK_box_comp : IsCompact K_box := hK_comp.prod isCompact_Icc
  have hK_box_sub : K_box ⊆ design.dom ×ˢ Set.univ :=
    Set.prod_mono hK_sub (Set.subset_univ _)
  obtain ⟨M_gradU, hM_gradU_bd⟩ := (hK_box_comp.image_of_continuousOn
    (design.cont_gradA_gradU_V.mono hK_box_sub).abs).bddAbove
  refine design.proposition2_closedLoop_bounded_and_attractive hγ₁ hγ₂ hdom hx hm_min_pos
    (fun t ht => hy_min (hx_K t ht))
    (fun t ht => hM_x1 ⟨x t 0, hx_K t ht, rfl⟩)
    (M_ratio := max M_ms (max M_cb M_ma))
    (fun t ht => ⟨(hM_ms ⟨x t 0, hx_K t ht, rfl⟩).trans (le_max_left _ _),
      (hM_cb ⟨x t 0, hx_K t ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM_ma ⟨x t 0, hx_K t ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun t ht => design.gradU_V_lipschitz_of_bound (hdom t ht) fun s hs => by
      have hK_mem : |design.K_fn (x t 0)| ≤ M_K := hM_K ⟨x t 0, hx_K t ht, rfl⟩
      have hsz : |design.K_fn (x t 0) + s * z₁ t| ≤ M_K + Z₀ := by
        calc |design.K_fn (x t 0) + s * z₁ t|
            ≤ |design.K_fn (x t 0)| + |s| * |z₁ t| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ M_K + 1 * Z₀ := add_le_add hK_mem
              (mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (hz1_bound t ht)
                (abs_nonneg _) zero_le_one)
          _ = M_K + Z₀ := by ring
      exact hM_gradU_bd ⟨(x t 0, design.K_fn (x t 0) + s * z₁ t),
        ⟨hx_K t ht, abs_le.mp hsz⟩, rfl⟩)
    (fun t ht => hM_K ⟨x t 0, hx_K t ht, rfl⟩)
    (fun t ht => hM_dK ⟨x t 0, hx_K t ht, rfl⟩)

private lemma periodic_abs_bdd {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g p) :
    ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M := by
  have hfact : Fact (0 < p) := ⟨hp⟩
  have hcomp : IsCompact (Set.univ : Set (AddCircle p)) := isCompact_univ
  have hcont_lift : Continuous (AddCircle.liftIco p 0 g) :=
    AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm) hg_cont.continuousOn
  obtain ⟨M, hM⟩ := (hcomp.image hcont_lift.abs).bddAbove
  refine ⟨M, fun x => ?_⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := AddCircle.eq_coe_Ico (p := p) (x : AddCircle p)
  have hsub : ((x - b : ℝ) : AddCircle p) = 0 := by rw [AddCircle.coe_sub, hb_eq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff p).mp hsub
  have hx_eq : x = b + k • p := by linarith
  have hgx : g x = g b := by rw [hx_eq, zsmul_eq_mul]; exact hg_per.int_mul k b
  have hval : g b = AddCircle.liftIco p 0 g (b : AddCircle p) :=
    (AddCircle.liftIco_zero_coe_apply (f := g) hb_mem).symm
  rw [hgx, hval]
  exact hM ⟨(b : AddCircle p), trivial, rfl⟩

private lemma periodic_pos_min {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g p) (hg_pos : ∀ x : ℝ, 0 < g x) :
    ∃ m_min > 0, ∀ x : ℝ, m_min ≤ g x := by
  have hfact : Fact (0 < p) := ⟨hp⟩
  have hcomp : IsCompact (Set.univ : Set (AddCircle p)) := isCompact_univ
  have hcont_lift : Continuous (AddCircle.liftIco p 0 g) :=
    AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm) hg_cont.continuousOn
  obtain ⟨q₀, _, hq₀⟩ := hcomp.exists_isMinOn Set.univ_nonempty hcont_lift.continuousOn
  obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := AddCircle.eq_coe_Ico (p := p) q₀
  refine ⟨g b₀, hg_pos b₀, fun x => ?_⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := AddCircle.eq_coe_Ico (p := p) (x : AddCircle p)
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff p).mp
    (by rw [AddCircle.coe_sub, hb_eq, sub_self] : ((x - b : ℝ) : AddCircle p) = 0)
  have hgx : g x = g b := by
    rw [show x = b + k • p by linarith, zsmul_eq_mul]
    exact hg_per.int_mul k b
  have hmin : AddCircle.liftIco p 0 g q₀ ≤ AddCircle.liftIco p 0 g (b : AddCircle p) :=
    hq₀ (Set.mem_univ (b : AddCircle p))
  rw [← hb₀_eq, AddCircle.liftIco_zero_coe_apply (f := g) hb₀_mem,
    AddCircle.liftIco_zero_coe_apply (f := g) hb_mem] at hmin
  rwa [hgx]

/-- **Periodic / circular-domain Proposition 2** on `AddCircle (2 * Real.pi)`: when `dom = Set.univ`
and the mechanical/target coefficients are `2π`-periodic in `x₁`, every closed-loop trajectory
satisfies `z(t) → 0` exponentially, uniform velocity bounds `|x₃(t)|, |x₄(t)| ≤ B_v`, and compact
trapping on `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) × ℝ × ℝ`. -/
theorem proposition2_of_periodic_domain {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hdom_univ : design.dom = Set.univ)
    (hper_m : Function.Periodic design.m_fn (2 * Real.pi))
    (hper_s : Function.Periodic design.s_fn (2 * Real.pi))
    (hper_cbar : Function.Periodic sys.c_bar_u (2 * Real.pi))
    (hper_mau : Function.Periodic sys.m_au (2 * Real.pi))
    (hper_dK : Function.Periodic design.dK_fn (2 * Real.pi))
    (hper_gradA : ∀ x₁ y : ℝ, design.gradA_gradU_V (x₁ + 2 * Real.pi)
      (design.K_fn (x₁ + 2 * Real.pi) + y) = design.gradA_gradU_V x₁ (design.K_fn x₁ + y))
    {x : ℝ → StateVec 4}
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ B_v : ℝ, (∀ t ≥ 0, |x t 2| ≤ B_v ∧ |x t 3| ≤ B_v) ∧
      ∃ K : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) × ℝ × ℝ),
        IsCompact K ∧ ∀ t ≥ 0,
          ((x t 0 : AddCircle (2 * Real.pi)), (x t 1 : AddCircle (2 * Real.pi)),
            x t 2, x t 3) ∈ K := by
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hdom : ∀ t ≥ 0, x t 0 ∈ design.dom := fun t _ => by rw [hdom_univ]; trivial
  have hm_cont : Continuous design.m_fn := continuous_iff_continuousAt.mpr fun y => by
    have hy : y ∈ design.dom := by rw [hdom_univ]; trivial
    exact (design.hasDerivAt_m y hy).continuousAt
  have hs_cont : Continuous design.s_fn := continuousOn_univ.mp (hdom_univ ▸ design.cont_s)
  have hcb_cont : Continuous sys.c_bar_u := continuousOn_univ.mp (hdom_univ ▸ design.cont_c_bar_u)
  have hma_cont : Continuous sys.m_au := continuousOn_univ.mp (hdom_univ ▸ design.cont_m_au)
  have hdK_cont : Continuous design.dK_fn := continuous_iff_continuousAt.mpr fun y => by
    have hy : y ∈ design.dom := by rw [hdom_univ]; trivial
    exact (design.hasDerivAt_dK y hy).continuousAt
  have hK_cont : Continuous design.K_fn := continuous_iff_continuousAt.mpr fun y => by
    have hy : y ∈ design.dom := by rw [hdom_univ]; trivial
    exact (design.hasDerivAt_K y hy).continuousAt
  obtain ⟨m_min, hm_min_pos, hm_min_le⟩ := periodic_pos_min hpi2 hm_cont hper_m
    (fun y => design.m_pos y (by rw [hdom_univ]; trivial))
  have hms_cont : Continuous (fun y => design.m_fn y / design.s_fn y) :=
    hm_cont.div hs_cont (fun y => design.s_ne_zero y (by rw [hdom_univ]; trivial))
  obtain ⟨M_ms, hM_ms⟩ := periodic_abs_bdd hpi2 hms_cont (hper_m.div hper_s)
  obtain ⟨M_cb, hM_cb⟩ := periodic_abs_bdd hpi2 hcb_cont hper_cbar
  obtain ⟨M_ma, hM_ma⟩ := periodic_abs_bdd hpi2 hma_cont hper_mau
  obtain ⟨M_dK, hM_dK⟩ := periodic_abs_bdd hpi2 hdK_cont hper_dK
  let z₁ : ℝ → ℝ := fun t => design.manifoldMap (x t) 0
  set Z₀ : ℝ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2))
  have hz1_bound : ∀ t ≥ 0, |z₁ t| ≤ Z₀ :=
    (design.closedLoop_z_global_bounds hγ₁ hγ₂ hdom hx).2
  have hgA_cont : Continuous (Function.uncurry design.gradA_gradU_V) := by
    rw [← continuousOn_univ, ← Set.univ_prod_univ]
    exact hdom_univ ▸ design.cont_gradA_gradU_V
  let G : ℝ × ℝ → ℝ := fun p => design.gradA_gradU_V p.1 (design.K_fn p.1 + p.2)
  have hG_cont : Continuous G :=
    hgA_cont.comp (continuous_fst.prodMk ((hK_cont.comp continuous_fst).add continuous_snd))
  have hG_box : IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-Z₀) Z₀) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_gradU, hM_gradU_bd⟩ := (hG_box.image hG_cont.abs).bddAbove
  have hM_gradU_per : ∀ x₁ y : ℝ, y ∈ Set.Icc (-Z₀) Z₀ →
      |design.gradA_gradU_V x₁ (design.K_fn x₁ + y)| ≤ M_gradU := by
    intro x₁ y hy
    have hfact : Fact (0 < 2 * Real.pi) := ⟨hpi2⟩
    obtain ⟨b, hb_mem, hb_eq⟩ :=
      AddCircle.eq_coe_Ico (p := 2 * Real.pi) (x₁ : AddCircle (2 * Real.pi))
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp
      (by rw [AddCircle.coe_sub, hb_eq, sub_self] : ((x₁ - b : ℝ) : AddCircle (2 * Real.pi)) = 0)
    have hper_b : Function.Periodic (fun u => design.gradA_gradU_V u (design.K_fn u + y))
        (2 * Real.pi) := fun u => hper_gradA u y
    have heq : design.gradA_gradU_V x₁ (design.K_fn x₁ + y) = G (b, y) := by
      have hx_eq : x₁ = b + k • (2 * Real.pi) := by linarith
      rw [hx_eq, zsmul_eq_mul]
      exact hper_b.int_mul k b
    rw [heq]
    exact hM_gradU_bd ⟨(b, y), ⟨Set.Ico_subset_Icc_self hb_mem, hy⟩, rfl⟩
  obtain ⟨hφ, C_z2, lam2, _, _, _, _, hx2_bd, hx3_bd⟩ :=
    design.closedLoop_velocity_bounded_and_attractive hγ₁ hγ₂ hdom hx hm_min_pos
      (fun t _ => hm_min_le (x t 0))
      (M_ratio := max M_ms (max M_cb M_ma))
      (fun t _ => ⟨(hM_ms _).trans (le_max_left _ _),
        (hM_cb _).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hM_ma _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
      (fun t ht => design.gradU_V_lipschitz_of_bound (hdom t ht) fun s hs => by
        have hsz : s * z₁ t ∈ Set.Icc (-Z₀) Z₀ := abs_le.mp <| by
          calc |s * z₁ t| = |s| * |z₁ t| := abs_mul _ _
            _ ≤ 1 * Z₀ := mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
                (hz1_bound t ht) (abs_nonneg _) zero_le_one
            _ = Z₀ := one_mul Z₀
        exact hM_gradU_per (x t 0) (s * z₁ t) hsz)
      (fun t _ => hM_dK (x t 0))
  set Z₀2 := Real.sqrt (C_z2 * ((design.manifoldMap (x 0) 0) ^ 2 +
    (design.manifoldMap (x 0) 1) ^ 2))
  set M_r := max (max M_ms (max M_cb M_ma)) 0
  set M_g := max M_gradU 0
  set M_k := max M_dK 0
  set a₁ := 2 * M_r ^ 2 * M_k * Z₀2
  set a₂ := M_r * (M_g * Z₀2 + M_r * Z₀2 ^ 2 + M_r * (γ₁ + γ₂) * Z₀2)
  set tilde_a₁ := (2 / m_min) * a₁
  set tilde_a₂ := Real.sqrt (2 / m_min) * a₂
  set k₁ := lam2 / 2
  set r₀ := max (targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
    design.U_fn design.ξ₁_star) 1
  set R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
  set V_x3 := Real.sqrt ((2 / m_min) * R_max)
  set B_v := max V_x3 (M_k * V_x3 + Z₀2)
  have hBv : ∀ t ≥ 0, |x t 2| ≤ B_v ∧ |x t 3| ≤ B_v := fun t ht =>
    ⟨(hx2_bd t ht).trans (le_max_left _ _), (hx3_bd t ht).trans (le_max_right _ _)⟩
  have hfact : Fact (0 < 2 * Real.pi) := ⟨hpi2⟩
  refine ⟨hφ, B_v, hBv, Set.univ ×ˢ Set.univ ×ˢ Set.Icc (-B_v) B_v ×ˢ Set.Icc (-B_v) B_v,
    isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)),
    fun t ht => ⟨trivial, trivial, abs_le.mp (hBv t ht).1, abs_le.mp (hBv t ht).2⟩⟩

/-- **Well-trapped Proposition 2**: on an arbitrary open `dom`, if `[a_min, b_min] ⊆ dom` and a
continuous closed-loop trajectory starts in `(a_min, b_min)` with energy comparison bound
`R_max < min (U(a_min)) (U(b_min)) - U(ξ₁*)`, then `x₁(t)` remains inside `(a_min, b_min)` for all
`t ≥ 0` (exit-time contradiction), `z(t) → 0`, and `x(t)` is uniformly bounded in `ℝ⁴`. -/
theorem proposition2_well_trapped {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx0_Ioo : x 0 0 ∈ Set.Ioo design.a_min design.b_min)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx : ∀ t ≥ 0, x t 0 ∈ design.dom → HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ}
    (hm_min_pos : 0 < m_min)
    (hm_min_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min, m_min ≤ design.m_fn u)
    (hM_ratio_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min,
      |design.m_fn u / design.s_fn u| ≤ M_ratio ∧
      |sys.c_bar_u u| ≤ M_ratio ∧
      |sys.m_au u| ≤ M_ratio)
    (hM_gradU_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min, ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2)) →
        |sys.gradU_V u (design.K_fn u) - sys.gradU_V u (design.K_fn u + z₁)| ≤
          M_gradU * |z₁|)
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
        min (design.U_fn design.a_min) (design.U_fn design.b_min) -
          design.U_fn design.ξ₁_star) :
    (∀ t ≥ 0, x t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
      Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B := by
  have hx_trapped : ∀ t ≥ 0, x t 0 ∈ Set.Ioo design.a_min design.b_min := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_ge, ht₁_not⟩ := hnot
    let S : Set ℝ := {t ∈ Set.Ici (0 : ℝ) | x t 0 ≤ design.a_min ∨ design.b_min ≤ x t 0}
    have hS_ne : S.Nonempty := by
      refine ⟨t₁, ht₁_ge, ?_⟩
      by_cases hle : x t₁ 0 ≤ design.a_min
      · exact Or.inl hle
      · exact Or.inr (le_of_not_gt fun hlt => ht₁_not ⟨lt_of_not_ge hle, hlt⟩)
    have hx0_cont : ContinuousOn (fun t => x t 0) (Set.Ici 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp_continuousOn hx_cont
    have hS_closed : IsClosed S := by
      have heq : S = Set.Ici 0 ∩ (fun t => x t 0) ⁻¹'
          (Set.Iic design.a_min ∪ Set.Ici design.b_min) := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union,
          Set.mem_Iic, Set.mem_Ici]
      rw [heq]
      exact hx0_cont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic.union isClosed_Ici)
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    set T := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hT_pos : 0 < T := by
      refine lt_of_le_of_ne hT_mem.1 ?_
      intro h0
      have h0_mem : (0 : ℝ) ∈ S := h0.symm ▸ hT_mem
      rcases h0_mem.2 with ha | hb
      · linarith [hx0_Ioo.1]
      · linarith [hx0_Ioo.2]
    have hIco_Ioo : ∀ s ∈ Set.Ico 0 T, x s 0 ∈ Set.Ioo design.a_min design.b_min := by
      intro s hs
      have hs_not : s ∉ S := fun hsS => not_lt_of_ge (csInf_le hS_bdd hsS) hs.2
      refine ⟨lt_of_not_ge fun hle => hs_not ⟨hs.1, Or.inl hle⟩,
        lt_of_not_ge fun hge => hs_not ⟨hs.1, Or.inr hge⟩⟩
    have hT_Icc : x T 0 ∈ Set.Icc design.a_min design.b_min := by
      have hne : (𝓝[Set.Ico (0 : ℝ) T] T).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩)
      have htend : Tendsto (fun t => x t 0) (𝓝[Set.Ico (0 : ℝ) T] T) (𝓝 (x T 0)) :=
        (hx0_cont T hT_mem.1).mono_left (nhdsWithin_mono T Set.Ico_subset_Ici_self)
      exact isClosed_Icc.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs =>
        ⟨(hIco_Ioo s hs).1.le, (hIco_Ioo s hs).2.le⟩)
    have hIcc_x : ∀ s ∈ Set.Icc 0 T, x s 0 ∈ Set.Icc design.a_min design.b_min := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hT_Icc
      · exact ⟨(hIco_Ioo s ⟨hs.1, hlt⟩).1.le, (hIco_Ioo s ⟨hs.1, hlt⟩).2.le⟩
    have hdom_Icc : ∀ s ∈ Set.Icc 0 T, x s 0 ∈ design.dom := fun s hs =>
      design.Icc_sub_dom (hIcc_x s hs)
    have hx_Icc : ∀ s ∈ Set.Icc 0 T, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x s)) s :=
      fun s hs => hx s hs.1 (hdom_Icc s hs)
    let C_z := dampedOscillatorBoundC γ₁ γ₂
    have hCz_pos : 0 < C_z := dampedOscillatorBoundC_pos hγ₁ γ₂
    let lam := dampedOscillatorDecayRate γ₁ γ₂
    set Z₀ := Real.sqrt (C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
      (design.manifoldMap (x 0) 1) ^ 2))
    have hz1_Icc : ∀ s ∈ Set.Icc 0 T, |design.manifoldMap (x s) 0| ≤ Z₀ := fun s hs => by
      have hz_dyn : ∀ u ∈ Set.Icc 0 T,
          HasDerivAt (fun t => design.manifoldMap (x t) 0) (design.manifoldMap (x u) 1) u ∧
          HasDerivAt (fun t => design.manifoldMap (x t) 1)
            (-γ₁ * design.manifoldMap (x u) 0 - γ₂ * design.manifoldMap (x u) 1) u :=
        fun u hu => design.closedLoop_z_dynamics γ₁ γ₂ (hdom_Icc u hu) (hx_Icc u hu)
      have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
        (fun u hu => (hz_dyn u hu).1) (fun u hu => (hz_dyn u hu).2) s hs
      have hsq0 : Z₀ ^ 2 = C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
          (design.manifoldMap (x 0) 1) ^ 2) := Real.sq_sqrt (by positivity)
      have hexp : Real.exp (-lam * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (dampedOscillatorDecayRate_pos hγ₁ hγ₂).le) hs.1
      have h1 : (design.manifoldMap (x s) 0) ^ 2 ≤ Z₀ ^ 2 := by
        calc (design.manifoldMap (x s) 0) ^ 2
            ≤ (design.manifoldMap (x s) 0) ^ 2 + (design.manifoldMap (x s) 1) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ ≤ C_z * ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2) *
                Real.exp (-lam * s) := hsq
          _ ≤ C_z * ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = Z₀ ^ 2 := by rw [hsq0, mul_one]
      exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))
    have hboundT := (design.closedLoop_energy_bound_Icc hγ₁ hγ₂ hdom_Icc hx_Icc
      hm_min_pos (fun s hs => hm_min_Icc _ (hIcc_x s hs))
      (fun s hs => hM_ratio_Icc _ (hIcc_x s hs))
      (fun s hs => hM_gradU_Icc _ (hIcc_x s hs) _ (hz1_Icc s hs))
      (fun s hs => hM_dK_Icc _ (hIcc_x s hs)) hr₀_pos hH₀ T ⟨hT_pos.le, le_rfl⟩).2.1
    have hU_bdry : min (design.U_fn design.a_min) (design.U_fn design.b_min) ≤
        design.U_fn (x T 0) := by
      rcases hT_mem.2 with ha | hb
      · rw [le_antisymm ha hT_Icc.1]; exact min_le_left _ _
      · rw [le_antisymm hT_Icc.2 hb]; exact min_le_right _ _
    have hmT_pos : 0 < design.m_fn (x T 0) := design.m_pos (x T 0) (hdom_Icc T ⟨hT_pos.le, le_rfl⟩)
    have hH_T_lb : min (design.U_fn design.a_min) (design.U_fn design.b_min) -
        design.U_fn design.ξ₁_star ≤
        targetHamiltonianVal design.m_fn design.U_fn (x T 0) (x T 2) -
          design.U_fn design.ξ₁_star := by
      rw [targetHamiltonianVal_def]
      have hkin : 0 ≤ (1 / 2) * design.m_fn (x T 0) * (x T 2) ^ 2 := by positivity
      linarith
    exact (hH_T_lb.trans_lt (hboundT.trans_lt hR_well)).false
  have hx_K : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min := fun t ht =>
    ⟨(hx_trapped t ht).1.le, (hx_trapped t ht).2.le⟩
  have hx_full : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t := fun t ht =>
    hx t ht (design.Icc_sub_dom (hx_K t ht))
  obtain ⟨hφ, B, hB⟩ := design.proposition2_of_compact_domain hγ₁ hγ₂ isCompact_Icc
    design.Icc_sub_dom hx_K hx_full
  exact ⟨hx_trapped, hφ, B, hB⟩

end EnergyAndBoundedness

section MainTheorem

/-- In the augmented system `\eqref{auxsys}` (`IsAugmentedTrajectory`), if `x₁(t) ∈ dom` for all
`t ≥ 0`, then `z(t) = φ(x(t))` identically for all `t ≥ 0` and `x` is a closed-loop trajectory. -/
theorem eq_manifoldMap_of_isAugmentedTrajectory {γ₁ γ₂ : ℝ} {x : ℝ → StateVec 4}
    {z : ℝ → StateVec 2}
    (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (haug : IsAugmentedTrajectory sys.preFeedbackDrift sys.preFeedbackInputMat
      (design.augmentedControlVec γ₁ γ₂) design.manifoldMap x z) :
    (∀ t ≥ 0, z t = design.manifoldMap (x t)) ∧
      IsTrajectoryOf (design.closedLoopField γ₁ γ₂) x := by
  rw [isAugmentedTrajectory_iff] at haug
  rcases haug with ⟨hz0, hx_aug, hz_aug⟩
  have hcomp_deriv : ∀ t ≥ 0, HasDerivAt (fun s => z s - design.manifoldMap (x s)) 0 t := by
    intro t ht
    have hφ_deriv : HasDerivAt (fun s => design.manifoldMap (x s))
        (fderiv ℝ design.manifoldMap (x t)
          (sys.preFeedbackDrift (x t) +
            mulVecState (sys.preFeedbackInputMat (x t))
              (design.augmentedControlVec γ₁ γ₂ (x t) (z t)))) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((design.differentiableAt_manifoldMap (hdom t ht)).hasFDerivAt.comp t
          (hx_aug t ht).hasFDerivAt).hasDerivAt
    simpa only [sub_self] using (hz_aug t ht).fun_sub hφ_deriv
  have hz_eq : ∀ t ≥ 0, z t = design.manifoldMap (x t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hz0
    · have hzero : z t - design.manifoldMap (x t) = 0 := by
        ext i
        have hi : ∀ s ∈ Set.Icc 0 t,
            HasDerivAt (fun u => z u i - design.manifoldMap (x u) i) 0 s := fun s hs => by
          simpa using (hasDerivAt_stateVec_iff.mp (hcomp_deriv s hs.1)) i
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
          (fun u => z u i - design.manifoldMap (x u) i) (fun _ => (0 : ℝ)) ht_pos
          (fun s hs => (hi s hs).continuousAt.continuousWithinAt)
          (fun s hs => hi s ⟨hs.1.le, hs.2.le⟩)
        have hc' : (z t i - design.manifoldMap (x t) i) / t = 0 := by
          simpa [hz0] using hc.symm
        exact (div_eq_zero_iff.mp hc').resolve_right ht_pos.ne'
      exact sub_eq_zero.mp hzero
  refine ⟨hz_eq, ?_⟩
  rw [isTrajectoryOf_iff]
  intro t ht
  have hx' := hx_aug t ht
  rw [sys.mulVecState_preFeedbackInputMat, augmentedControlVec_apply, hz_eq t ht,
    ← design.orbitalController_eq_augmentedControl, ← closedLoopField_def] at hx'
  exact hx'

/-- **Proposition 2** (`\label{pro2}`, global `dom = Set.univ` formulation):
1. (**Y1–Y3**) Every point `ξ₀` in the potential well `[a_min, b_min] × ℝ` with energy
   `ℋ(ξ₀) ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))` generates a non-trivial periodic orbit
   `π ∘ X` of the closed-loop system lying on `ℳ = {x | φ(x) = 0}`.
2. (**Y4**, compact `x₁`) Every closed-loop trajectory `x` whose `x₁(t)` stays in a compact set
   `K_dom` is uniformly bounded in `ℝ⁴`, satisfies `φ(x(t)) → 0`, has nonempty compact `ω`-limit
   set `ω(x) ⊆ ℳ`, and approaches `ℳ` (`infDist(x(t), ℳ) → 0`).
3. (**Y4**, augmented trajectories) Every augmented trajectory `(x, z)` with `x₁(t) ∈ K_dom`
   satisfies `z(t) = φ(x(t)) → 0` and boundedness of `x` in `ℝ⁴`. -/
theorem proposition2_ii_orbital_stabilization {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hdom_univ : design.dom = Set.univ) :
    (∀ ξ₀ : StateVec 2, ξ₀ 0 ∈ Set.Icc design.a_min design.b_min →
      design.targetHamiltonian ξ₀ ∈
        Set.Ioo (design.U_fn design.ξ₁_star)
          (min (design.U_fn design.a_min) (design.U_fn design.b_min)) →
      ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = ξ₀ ∧
        IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
        ∀ t : ℝ, (design.immersionMap ∘ X) t ∈ {y : StateVec 4 | design.manifoldMap y = 0}) ∧
    (∀ (K_dom : Set ℝ), IsCompact K_dom → ∀ (x : ℝ → StateVec 4),
      (∀ t ≥ 0, x t 0 ∈ K_dom) → IsTrajectoryOf (design.closedLoopField γ₁ γ₂) x →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
        (ODE.omegaLimitSet x).Nonempty ∧
        IsCompact (ODE.omegaLimitSet x) ∧
        ODE.omegaLimitSet x ⊆ {y : StateVec 4 | design.manifoldMap y = 0} ∧
        Tendsto (fun t => Metric.infDist (x t) {y : StateVec 4 | design.manifoldMap y = 0})
          atTop (𝓝 0)) ∧
    (∀ (K_dom : Set ℝ), IsCompact K_dom → ∀ (x : ℝ → StateVec 4) (z : ℝ → StateVec 2),
      (∀ t ≥ 0, x t 0 ∈ K_dom) →
      IsAugmentedTrajectory sys.preFeedbackDrift sys.preFeedbackInputMat
        (design.augmentedControlVec γ₁ γ₂) design.manifoldMap x z →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto z atTop (𝓝 0)) := by
  have hdom : ∀ r : ℝ, r ∈ design.dom := fun r => by rw [hdom_univ]; trivial
  have hsub : ∀ K_dom : Set ℝ, K_dom ⊆ design.dom := fun _ r _ => hdom r
  refine ⟨?_, ?_, ?_⟩
  · intro ξ₀ hξ₀ hc
    obtain ⟨X, T, hX0, hX_per, _, hX_dom, _⟩ := design.target_periodic_orbits_in_well hξ₀ hc
    obtain ⟨hlift, hman⟩ := design.lift_target_periodic_orbit γ₁ γ₂ hX_dom hX_per
    exact ⟨X, T, hX0, hlift, hman⟩
  · intro K_dom hK_comp x hx_K hx_traj
    rw [isTrajectoryOf_iff] at hx_traj
    obtain ⟨hφ, B, hB⟩ := design.proposition2_of_compact_domain hγ₁ hγ₂ hK_comp (hsub K_dom)
      hx_K hx_traj
    have hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : StateVec 4)]
      refine ⟨B, ?_⟩
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      simpa [dist_zero_right] using hB t ht
    obtain ⟨hne, hcomp_om, hsub_om, hinf⟩ :=
      closedLoop_omegaLimit_subset_manifold (design.continuous_manifoldMap hdom_univ) hbdd hφ
    exact ⟨hbdd, hφ, hne, hcomp_om, hsub_om, hinf⟩
  · intro K_dom hK_comp x z hx_K haug
    obtain ⟨hz_eq, hx_traj⟩ := design.eq_manifoldMap_of_isAugmentedTrajectory
      (fun t _ => hdom (x t 0)) haug
    rw [isTrajectoryOf_iff] at hx_traj
    obtain ⟨hφ, B, hB⟩ := design.proposition2_of_compact_domain hγ₁ hγ₂ hK_comp (hsub K_dom)
      hx_K hx_traj
    have hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : StateVec 4)]
      refine ⟨B, ?_⟩
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      simpa [dist_zero_right] using hB t ht
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ hφ
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hz_eq t ht).symm
    exact ⟨hbdd, hz_lim⟩

end MainTheorem

end IIOrbitalDesign

end Papers.arxiv_2109_06724
