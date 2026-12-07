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
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Observer Error Dynamics and Quadratic Lyapunov Dissipation for Lipschitz Nonlinear Systems

This module formalizes the discrete-time Lipschitz nonlinear disturbed plant, Luenberger state
observer, estimation error dynamics, $\mathcal{L}_{\infty}$ disturbance norm, quadratic Lyapunov
dissipation theory, and finite-horizon coordinate root-mean-square estimation error (RMSE) from
Section IV, Section V-B, and Appendix D of Nugroho, Vishnoi, Taha, Claudel, and Banerjee,
*Where Should Traffic Sensors Be Placed on Highways?* (`arXiv:2110.00912v4`).

All vector signals and nonlinearities are modeled on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι` so that `‖·‖` is genuinely the Euclidean $\ell_2$ norm
($\|v\|_2 = \sqrt{v^\top v}$) throughout. Parameterizing the nonlinearity codomain by an index type
`g` (`f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g` with distribution matrix
`G : Matrix n g ℝ`) unifies the general state-space format of `\eqref{eq:state_space_gen}` with
the square case `g = n` considered in Section IV.

## Main declarations

- **Uniform state-Lipschitz nonlinearities and `LipschitzOnWith` / `LipschitzWith` bridges**:
  `IsUniformStateLipschitzOn`, `isUniformStateLipschitzOn_iff`,
  `isUniformStateLipschitzOn_iff_lipschitzOnWith`, `IsUniformStateLipschitz`,
  `isUniformStateLipschitz_iff`, `isUniformStateLipschitz_iff_lipschitzWith`,
  `IsUniformStateLipschitz.isUniformStateLipschitzOn`.
- **Disturbed plant, Luenberger observer, and estimation error dynamics**:
  `disturbedPlantStep`, `disturbedPlantOutput`, `disturbedPlantRollout`,
  `discreteLuenbergerStep`, `discreteLuenbergerRollout`, `observerEstError`,
  `observerPerfOutput`, `observerEstError_succ`, `observerEstError_rollout_succ`,
  `exists_eq17a_rhs_typo_counterexample`.
- **$\mathcal{L}_{\infty}$ disturbances and quadratic Lyapunov dissipation**:
  `IsBoundedDisturbance`, `lInftyDisturbanceNorm`, `norm_le_lInftyDisturbanceNorm`,
  `lInftyDisturbanceNorm_nonneg`, `lInftyDisturbanceNorm_zero`, `quadraticLyapunov`,
  `quadraticLyapunov_zero`, `quadraticLyapunov_pos_of_posDef`,
  `exists_pos_mul_norm_sq_le_quadraticLyapunov`, `IsDiscreteLInftyPerfBound`,
  `quadraticLyapunov_le_of_dissipation`, `norm_perf_le_of_dissipation`,
  `norm_error_le_geom_of_zero_disturbance`, `lInfty_bound_of_lyapunov_dissipation`.
- **Finite-horizon trajectory root-mean-square error**:
  `trajectoryRmse`, `trajectoryRmse_def`, `trajectoryRmse_nonneg`,
  `trajectoryRmse_eq_zero_iff`, `trajectoryRmse_le_of_norm_le`.

## Source correspondence

- `` and `\eqref{eq:lipschitz}`:
  `IsUniformStateLipschitzOn`, `isUniformStateLipschitzOn_iff_lipschitzOnWith`,
  `IsUniformStateLipschitz`, `isUniformStateLipschitz_iff_lipschitzWith`.
- `\eqref{eq:state_space_general_noise}`
  (`\eqref{eq:state_space_general_noise_a}`–`\eqref{eq:state_space_general_noise_b}`):
  `disturbedPlantStep`, `disturbedPlantOutput`, `disturbedPlantRollout`.
- `\eqref{eq:nonlinear_observer_dynamics}`:
  `discreteLuenbergerStep`, `discreteLuenbergerRollout`.
- `\eqref{eq:est_error_dynamics}`
  (`\eqref{eq:est_error_dynamics_1}`–`\eqref{eq:est_error_dynamics_2}`):
  `observerEstError`, `observerPerfOutput`, `observerEstError_succ`,
  `observerEstError_rollout_succ`.
- `\eqref{eq:l_inf_lemma}` (`\eqref{eq:l_inf_lemma_1}`–`\eqref{eq:l_inf_lemma_2}`, Appendix D):
  `quadraticLyapunov`, `IsDiscreteLInftyPerfBound`, `lInfty_bound_of_lyapunov_dissipation`.
- Section V-B (`\ref{ssec:traffic_estimation}`, line 773) trajectory RMSE metric:
  `trajectoryRmse`, `trajectoryRmse_eq_zero_iff`, `trajectoryRmse_le_of_norm_le`.

## Formalization Notes

- In `arXiv:2110.00912v4`, Section IV, `\eqref{eq:nonlinear_observer_dynamics}` (line 538), the
  right-hand side of the Luenberger observer update is printed with time index $k + 1$ in the
  linear state term ($\boldsymbol{A}\hat{\boldsymbol{x}}[k+1]$) rather than the standard current
  estimate $\boldsymbol{A}\hat{\boldsymbol{x}}[k]$. Under the literal $k + 1$ reading, subtracting
  `\eqref{eq:nonlinear_observer_dynamics}` from `\eqref{eq:state_space_general_noise_a}` does not
  yield `\eqref{eq:est_error_dynamics_1}`, as witnessed on `Fin 1` by
  `exists_eq17a_rhs_typo_counterexample`. `discreteLuenbergerStep` uses the intended explicit
  update $\boldsymbol{A}\hat{\boldsymbol{x}}[k]$, for which `observerEstError_succ` establishes
  `\eqref{eq:est_error_dynamics_1}` identically.
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix Filter

/-! ### Uniform state-Lipschitz nonlinearities -/

section StateLipschitz

variable {n m g : Type*} [Fintype n] [Fintype g]

/-- Uniform Lipschitz continuity of a state-and-input map
`f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g` in its state argument over
`Xset` uniformly across admissible inputs in `Uset`, with nonnegative Lipschitz constant `γl`. -/
def IsUniformStateLipschitzOn (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (Xset : Set (EuclideanSpace ℝ n)) (Uset : Set (EuclideanSpace ℝ m)) (γl : ℝ) : Prop :=
  0 ≤ γl ∧ ∀ x ∈ Xset, ∀ xHat ∈ Xset, ∀ u ∈ Uset, ‖f x u - f xHat u‖ ≤ γl * ‖x - xHat‖

@[grind =]
theorem isUniformStateLipschitzOn_iff
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ} :
    IsUniformStateLipschitzOn f Xset Uset γl ↔
      0 ≤ γl ∧ ∀ x ∈ Xset, ∀ xHat ∈ Xset, ∀ u ∈ Uset, ‖f x u - f xHat u‖ ≤ γl * ‖x - xHat‖ := by
  rfl

/-- For `0 ≤ γl`, `IsUniformStateLipschitzOn f Xset Uset γl` is equivalent to every input slice
`fun x ↦ f x u` (`u ∈ Uset`) satisfying Mathlib's `LipschitzOnWith ⟨γl, hγl⟩` on `Xset`. -/
theorem isUniformStateLipschitzOn_iff_lipschitzOnWith
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ} (hγl : 0 ≤ γl) :
    IsUniformStateLipschitzOn f Xset Uset γl ↔
      ∀ u ∈ Uset, LipschitzOnWith ⟨γl, hγl⟩ (fun x ↦ f x u) Xset := by
  rw [isUniformStateLipschitzOn_iff]
  exact ⟨fun ⟨_, h⟩ u hu ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun x hx xHat hxHat ↦
      h x hx xHat hxHat u hu,
    fun h ↦ ⟨hγl, fun x hx xHat hxHat u hu ↦
      (lipschitzOnWith_iff_norm_sub_le.mp (h u hu)) hx hxHat⟩⟩

/-- Nonnegativity of the state-Lipschitz constant `γl`. -/
theorem IsUniformStateLipschitzOn.nonneg
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ}
    (hf : IsUniformStateLipschitzOn f Xset Uset γl) : 0 ≤ γl := by exact hf.1

/-- Pointwise state-Lipschitz bound on `‖f x u - f xHat u‖` for `x, xHat ∈ Xset` and `u ∈ Uset`. -/
theorem IsUniformStateLipschitzOn.norm_sub_le
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ}
    (hf : IsUniformStateLipschitzOn f Xset Uset γl) {x xHat : EuclideanSpace ℝ n}
    {u : EuclideanSpace ℝ m} (hx : x ∈ Xset) (hxHat : xHat ∈ Xset) (hu : u ∈ Uset) :
    ‖f x u - f xHat u‖ ≤ γl * ‖x - xHat‖ := by exact hf.2 x hx xHat hxHat u hu

/-- Monotonicity of `IsUniformStateLipschitzOn` under shrinking domains and enlarging the
Lipschitz constant. -/
theorem IsUniformStateLipschitzOn.mono
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset Xset' : Set (EuclideanSpace ℝ n)} {Uset Uset' : Set (EuclideanSpace ℝ m)} {γl γl' : ℝ}
    (hf : IsUniformStateLipschitzOn f Xset Uset γl)
    (hX : Xset' ⊆ Xset) (hU : Uset' ⊆ Uset) (hγ : γl ≤ γl') :
    IsUniformStateLipschitzOn f Xset' Uset' γl' := by
  exact ⟨hf.1.trans hγ, fun x hx xHat hxHat u hu ↦
    (hf.2 x (hX hx) xHat (hX hxHat) u (hU hu)).trans
      (mul_le_mul_of_nonneg_right hγ (norm_nonneg (x - xHat)))⟩

/-- Global uniform state-Lipschitz continuity of
`f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g` across all states and inputs. -/
def IsUniformStateLipschitz
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g) (γl : ℝ) : Prop :=
  IsUniformStateLipschitzOn f Set.univ Set.univ γl

@[grind =]
theorem isUniformStateLipschitz_iff
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ} :
    IsUniformStateLipschitz f γl ↔
      0 ≤ γl ∧ ∀ x xHat u, ‖f x u - f xHat u‖ ≤ γl * ‖x - xHat‖ := by
  simp [IsUniformStateLipschitz, IsUniformStateLipschitzOn]

/-- For `0 ≤ γl`, `IsUniformStateLipschitz f γl` is equivalent to every input slice `fun x ↦ f x u`
satisfying Mathlib's `LipschitzWith ⟨γl, hγl⟩`. -/
theorem isUniformStateLipschitz_iff_lipschitzWith
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ} (hγl : 0 ≤ γl) :
    IsUniformStateLipschitz f γl ↔ ∀ u, LipschitzWith ⟨γl, hγl⟩ (fun x ↦ f x u) := by
  rw [isUniformStateLipschitz_iff]
  exact ⟨fun ⟨_, h⟩ u ↦ lipschitzWith_iff_norm_sub_le.mpr fun x xHat ↦ h x xHat u,
    fun h ↦ ⟨hγl, fun x xHat u ↦ (lipschitzWith_iff_norm_sub_le.mp (h u)) x xHat⟩⟩

/-- Global uniform state-Lipschitz continuity restricts to any state/input subsets `Xset` and
`Uset`. -/
theorem IsUniformStateLipschitz.isUniformStateLipschitzOn
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ}
    (hf : IsUniformStateLipschitz f γl)
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} :
    IsUniformStateLipschitzOn f Xset Uset γl := by
  exact IsUniformStateLipschitzOn.mono hf (Set.subset_univ Xset) (Set.subset_univ Uset) le_rfl

/-- Nonnegativity of the global state-Lipschitz constant `γl`. -/
theorem IsUniformStateLipschitz.nonneg
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ}
    (hf : IsUniformStateLipschitz f γl) : 0 ≤ γl := by exact hf.1

/-- Pointwise state-Lipschitz bound on `‖f x u - f xHat u‖` across all states and inputs. -/
theorem IsUniformStateLipschitz.norm_sub_le
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ}
    (hf : IsUniformStateLipschitz f γl) (x xHat : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    ‖f x u - f xHat u‖ ≤ γl * ‖x - xHat‖ := by
  exact hf.isUniformStateLipschitzOn.norm_sub_le (Set.mem_univ x) (Set.mem_univ xHat)
    (Set.mem_univ u)

end StateLipschitz

/-! ### Disturbed plant, Luenberger observer, and estimation error dynamics -/

section PlantDynamics

variable {n m g q : Type*} [Fintype n] [Fintype g] [Fintype m] [Fintype q]
variable (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (Bw : Matrix n q ℝ)
variable (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)

/-- One-step state update of a discrete-time Lipschitz nonlinear plant subject to known control
input `u` and unknown disturbance `w`. -/
noncomputable def disturbedPlantStep
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ q) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + G *ᵥ (f x u).ofLp + Bu *ᵥ u.ofLp + Bw *ᵥ w.ofLp)

theorem disturbedPlantStep_def
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ q) :
    disturbedPlantStep A G Bu Bw f x u w =
      WithLp.toLp 2 (A *ᵥ x.ofLp + G *ᵥ (f x u).ofLp + Bu *ᵥ u.ofLp + Bw *ᵥ w.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_disturbedPlantStep
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ q) :
    (disturbedPlantStep A G Bu Bw f x u w).ofLp =
      A *ᵥ x.ofLp + G *ᵥ (f x u).ofLp + Bu *ᵥ u.ofLp + Bw *ᵥ w.ofLp := by rfl

/-- State trajectory rollout of the disturbed discrete-time nonlinear plant from initial state
`x₀` under input sequence `u` and disturbance sequence `w`. -/
noncomputable def disturbedPlantRollout
    (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ q) :
    ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => disturbedPlantStep A G Bu Bw f (disturbedPlantRollout x₀ u w k) (u k) (w k)

@[simp, grind =]
theorem disturbedPlantRollout_zero
    (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ q) :
    disturbedPlantRollout A G Bu Bw f x₀ u w 0 = x₀ := by rfl

@[simp, grind =]
theorem disturbedPlantRollout_succ
    (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ q) (k : ℕ) :
    disturbedPlantRollout A G Bu Bw f x₀ u w (k + 1) =
      disturbedPlantStep A G Bu Bw f (disturbedPlantRollout A G Bu Bw f x₀ u w k) (u k) (w k) := by
  rfl

end PlantDynamics

section PlantOutput

variable {n p q : Type*} [Fintype n] [Fintype q]
variable (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ)

/-- Disturbed linear measurement output $y = \tilde{C} x + D_{\mathrm{w}} w$. -/
noncomputable def disturbedPlantOutput
    (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ q) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 (Ctilde *ᵥ x.ofLp + Dw *ᵥ w.ofLp)

theorem disturbedPlantOutput_def (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ q) :
    disturbedPlantOutput Ctilde Dw x w = WithLp.toLp 2 (Ctilde *ᵥ x.ofLp + Dw *ᵥ w.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_disturbedPlantOutput (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ q) :
    (disturbedPlantOutput Ctilde Dw x w).ofLp = Ctilde *ᵥ x.ofLp + Dw *ᵥ w.ofLp := by rfl

end PlantOutput

section LuenbergerObserver

variable {n m g p : Type*} [Fintype n] [Fintype g] [Fintype m] [Fintype p]
variable (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
variable (Ctilde : Matrix p n ℝ) (L : Matrix n p ℝ)
variable (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)

/-- One-step Luenberger state-observer update with observer gain `L` and output injection
$L (y - \tilde{C}\hat{x})$. -/
noncomputable def discreteLuenbergerStep
    (xHat : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ p) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2
    (A *ᵥ xHat.ofLp + G *ᵥ (f xHat u).ofLp + Bu *ᵥ u.ofLp + L *ᵥ (y.ofLp - Ctilde *ᵥ xHat.ofLp))

theorem discreteLuenbergerStep_def
    (xHat : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ p) :
    discreteLuenbergerStep A G Bu Ctilde L f xHat u y =
      WithLp.toLp 2 (A *ᵥ xHat.ofLp + G *ᵥ (f xHat u).ofLp + Bu *ᵥ u.ofLp +
        L *ᵥ (y.ofLp - Ctilde *ᵥ xHat.ofLp)) := by rfl

@[simp, grind =]
theorem ofLp_discreteLuenbergerStep
    (xHat : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ p) :
    (discreteLuenbergerStep A G Bu Ctilde L f xHat u y).ofLp =
      A *ᵥ xHat.ofLp + G *ᵥ (f xHat u).ofLp + Bu *ᵥ u.ofLp +
        L *ᵥ (y.ofLp - Ctilde *ᵥ xHat.ofLp) := by rfl

/-- State-estimate trajectory rollout of the discrete-time Luenberger observer from initial
estimate `xHat₀` driven by input sequence `u` and measured output sequence `y`. -/
noncomputable def discreteLuenbergerRollout
    (xHat₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (y : ℕ → EuclideanSpace ℝ p) :
    ℕ → EuclideanSpace ℝ n
  | 0 => xHat₀
  | k + 1 => discreteLuenbergerStep A G Bu Ctilde L f (discreteLuenbergerRollout xHat₀ u y k)
      (u k) (y k)

@[simp, grind =]
theorem discreteLuenbergerRollout_zero
    (xHat₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (y : ℕ → EuclideanSpace ℝ p) :
    discreteLuenbergerRollout A G Bu Ctilde L f xHat₀ u y 0 = xHat₀ := by rfl

@[simp, grind =]
theorem discreteLuenbergerRollout_succ
    (xHat₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (y : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    discreteLuenbergerRollout A G Bu Ctilde L f xHat₀ u y (k + 1) =
      discreteLuenbergerStep A G Bu Ctilde L f
        (discreteLuenbergerRollout A G Bu Ctilde L f xHat₀ u y k) (u k) (y k) := by rfl

end LuenbergerObserver

section ErrorDynamics

/-- State estimation error trajectory $e[k] = x[k] - \hat{x}[k]$. -/
noncomputable def observerEstError {n : Type*}
    (x xHat : ℕ → EuclideanSpace ℝ n) (k : ℕ) : EuclideanSpace ℝ n := x k - xHat k

theorem observerEstError_def {n : Type*} (x xHat : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    observerEstError x xHat k = x k - xHat k := by rfl

@[simp, grind =]
theorem ofLp_observerEstError {n : Type*} (x xHat : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    (observerEstError x xHat k).ofLp = (x k).ofLp - (xHat k).ofLp := by rfl

/-- Weighted estimation-error performance output trajectory $z[k] = Z e[k]$. -/
noncomputable def observerPerfOutput {n z : Type*} [Fintype n]
    (Z : Matrix z n ℝ) (e : ℕ → EuclideanSpace ℝ n) (k : ℕ) : EuclideanSpace ℝ z :=
  WithLp.toLp 2 (Z *ᵥ (e k).ofLp)

theorem observerPerfOutput_def {n z : Type*} [Fintype n]
    (Z : Matrix z n ℝ) (e : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    observerPerfOutput Z e k = WithLp.toLp 2 (Z *ᵥ (e k).ofLp) := by rfl

@[simp, grind =]
theorem ofLp_observerPerfOutput {n z : Type*} [Fintype n]
    (Z : Matrix z n ℝ) (e : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    (observerPerfOutput Z e k).ofLp = Z *ᵥ (e k).ofLp := by rfl

/-- Exact one-step estimation error dynamics for the disturbed plant and Luenberger observer:
when $y[k] = \tilde{C} x[k] + D_{\mathrm{w}} w[k]$, the known control term $B_{\mathrm{u}} u[k]$
cancels and the estimation error satisfies
$e[k+1] = (A - L \tilde{C}) e[k] + G (f(x[k], u[k]) - f(\hat{x}[k], u[k]))
  + (B_{\mathrm{w}} - L D_{\mathrm{w}}) w[k]$. -/
theorem observerEstError_succ {n m g p q : Type*}
    [Fintype n] [Fintype g] [Fintype m] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ} {L : Matrix n p ℝ}
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {x xHat : ℕ → EuclideanSpace ℝ n} {u : ℕ → EuclideanSpace ℝ m}
    {w : ℕ → EuclideanSpace ℝ q} {y : ℕ → EuclideanSpace ℝ p} {k : ℕ}
    (hx : x (k + 1) = disturbedPlantStep A G Bu Bw f (x k) (u k) (w k))
    (hxHat : xHat (k + 1) = discreteLuenbergerStep A G Bu Ctilde L f (xHat k) (u k) (y k))
    (hy : y k = disturbedPlantOutput Ctilde Dw (x k) (w k)) :
    (observerEstError x xHat (k + 1)).ofLp =
      (A - L * Ctilde) *ᵥ (observerEstError x xHat k).ofLp +
        G *ᵥ (f (x k) (u k) - f (xHat k) (u k)).ofLp +
        (Bw - L * Dw) *ᵥ (w k).ofLp := by
  rw [ofLp_observerEstError, hx, hxHat, hy, ofLp_disturbedPlantStep,
    ofLp_discreteLuenbergerStep, ofLp_disturbedPlantOutput, ofLp_observerEstError]
  have hL :
      L *ᵥ (Ctilde *ᵥ (x k).ofLp + Dw *ᵥ (w k).ofLp - Ctilde *ᵥ (xHat k).ofLp) =
        (L * Ctilde) *ᵥ ((x k).ofLp - (xHat k).ofLp) + (L * Dw) *ᵥ (w k).ofLp := by
    have hsub : Ctilde *ᵥ (x k).ofLp + Dw *ᵥ (w k).ofLp - Ctilde *ᵥ (xHat k).ofLp =
        Ctilde *ᵥ ((x k).ofLp - (xHat k).ofLp) + Dw *ᵥ (w k).ofLp := by
      rw [Matrix.mulVec_sub]; abel
    rw [hsub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hL, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub A, WithLp.ofLp_sub,
    Matrix.mulVec_sub G]
  abel

/-- Rollout specialization of `observerEstError_succ` for `disturbedPlantRollout` and
`discreteLuenbergerRollout`. -/
theorem observerEstError_rollout_succ {n m g p q : Type*}
    [Fintype n] [Fintype g] [Fintype m] [Fintype p] [Fintype q]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (L : Matrix n p ℝ)
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (x₀ xHat₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ q)
    (k : ℕ) :
    let x := disturbedPlantRollout A G Bu Bw f x₀ u w
    let y := fun j ↦ disturbedPlantOutput Ctilde Dw (x j) (w j)
    let xHat := discreteLuenbergerRollout A G Bu Ctilde L f xHat₀ u y
    (observerEstError x xHat (k + 1)).ofLp =
      (A - L * Ctilde) *ᵥ (observerEstError x xHat k).ofLp +
        G *ᵥ (f (x k) (u k) - f (xHat k) (u k)).ofLp + (Bw - L * Dw) *ᵥ (w k).ofLp := by
  intro x y xHat
  exact observerEstError_succ (disturbedPlantRollout_succ A G Bu Bw f x₀ u w k)
    (discreteLuenbergerRollout_succ A G Bu Ctilde L f xHat₀ u y k) rfl

/-- Concrete scalar (`Fin 1`) counterexample witnessing that if the Luenberger observer update is
read literally with the implicit linear term $A \hat{x}[k+1]$ on the right-hand side instead of
$A \hat{x}[k]$, then there exist nontrivial Schur-stable system parameters ($A \neq 0$),
globally Lipschitz nonlinearities, bounded disturbances, and trajectories satisfying that relation
at every step `k` for which the error recursion fails at `k = 0`. -/
theorem exists_eq17a_rhs_typo_counterexample :
    ∃ (A G Bu Bw Ctilde Dw L : Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x xHat u w y : ℕ → EuclideanSpace ℝ (Fin 1)),
      A ≠ 0 ∧ IsUniformStateLipschitz f 0 ∧
      (∀ k, x (k + 1) = disturbedPlantStep A G Bu Bw f (x k) (u k) (w k)) ∧
      (∀ k, y k = disturbedPlantOutput Ctilde Dw (x k) (w k)) ∧
      (∀ k, (xHat (k + 1)).ofLp =
        A *ᵥ (xHat (k + 1)).ofLp + G *ᵥ (f (xHat k) (u k)).ofLp + Bu *ᵥ (u k).ofLp +
          L *ᵥ ((y k).ofLp - Ctilde *ᵥ (xHat k).ofLp)) ∧
      (x 1 - xHat 1).ofLp ≠
        (A - L * Ctilde) *ᵥ (x 0 - xHat 0).ofLp +
          G *ᵥ (f (x 0) (u 0) - f (xHat 0) (u 0)).ofLp + (Bw - L * Dw) *ᵥ (w 0).ofLp := by
  refine ⟨Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)), 0, 0, 0, 1, 0, 0, 0, 0,
    fun k ↦ if k = 0 then WithLp.toLp 2 (fun _ ↦ 1) else 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hA; have h00 := congr_fun (congr_fun hA 0) 0; norm_num at h00
  · rw [isUniformStateLipschitz_iff]; exact ⟨le_rfl, fun _ _ _ ↦ by simp⟩
  · intro k; ext i; simp [disturbedPlantStep]
  · intro k; ext i; simp [disturbedPlantOutput]
  · intro k; ext i; simp
  · intro hEq; have h0 := congr_fun hEq 0; simp [Matrix.mulVec, dotProduct] at h0

end ErrorDynamics

/-! ### Bounded disturbances, quadratic Lyapunov functions, and $\mathcal{L}_{\infty}$ bounds -/

section Disturbances

variable {q : Type*} [Fintype q]

/-- A discrete-time disturbance sequence `w : ℕ → EuclideanSpace ℝ q` belongs to
$\mathcal{L}_{\infty}$ when its Euclidean norms `‖w k‖` are bounded above over `k : ℕ`. -/
def IsBoundedDisturbance (w : ℕ → EuclideanSpace ℝ q) : Prop :=
  BddAbove (Set.range fun k ↦ ‖w k‖)

@[grind =]
theorem isBoundedDisturbance_iff {w : ℕ → EuclideanSpace ℝ q} :
    IsBoundedDisturbance w ↔ BddAbove (Set.range fun k ↦ ‖w k‖) := by rfl

@[simp]
theorem isBoundedDisturbance_zero : IsBoundedDisturbance (0 : ℕ → EuclideanSpace ℝ q) := by
  exact ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩

/-- The discrete-time $\mathcal{L}_{\infty}$ norm $\sup_{k \in \mathbb{N}} \|w[k]\|_2$ of a
disturbance trajectory `w`. -/
noncomputable def lInftyDisturbanceNorm (w : ℕ → EuclideanSpace ℝ q) : ℝ := ⨆ k, ‖w k‖

theorem lInftyDisturbanceNorm_def (w : ℕ → EuclideanSpace ℝ q) :
    lInftyDisturbanceNorm w = ⨆ k, ‖w k‖ := by rfl

/-- Pointwise Euclidean norm bound `‖w k‖ ≤ lInftyDisturbanceNorm w` for any bounded disturbance
sequence `w`. -/
theorem norm_le_lInftyDisturbanceNorm {w : ℕ → EuclideanSpace ℝ q}
    (hw : IsBoundedDisturbance w) (k : ℕ) : ‖w k‖ ≤ lInftyDisturbanceNorm w := by
  exact le_ciSup hw k

/-- Nonnegativity of `lInftyDisturbanceNorm w`. -/
theorem lInftyDisturbanceNorm_nonneg (w : ℕ → EuclideanSpace ℝ q) :
    0 ≤ lInftyDisturbanceNorm w := by
  exact Real.iSup_nonneg fun k ↦ norm_nonneg (w k)

@[simp, grind =]
theorem lInftyDisturbanceNorm_zero : lInftyDisturbanceNorm (0 : ℕ → EuclideanSpace ℝ q) = 0 := by
  simp [lInftyDisturbanceNorm]

end Disturbances

section QuadraticLyapunov

variable {n : Type*} [Fintype n]

/-- Quadratic Lyapunov function $V(e) = e^\top P e$ on `EuclideanSpace ℝ n`. -/
noncomputable def quadraticLyapunov (P : Matrix n n ℝ) (e : EuclideanSpace ℝ n) : ℝ :=
  e.ofLp ⬝ᵥ (P *ᵥ e.ofLp)

theorem quadraticLyapunov_def (P : Matrix n n ℝ) (e : EuclideanSpace ℝ n) :
    quadraticLyapunov P e = e.ofLp ⬝ᵥ (P *ᵥ e.ofLp) := by rfl

@[simp, grind =]
theorem quadraticLyapunov_zero (P : Matrix n n ℝ) : quadraticLyapunov P 0 = 0 := by
  simp [quadraticLyapunov]

/-- Quadratic homogeneity of `quadraticLyapunov P` under scalar multiplication. -/
@[simp, grind =]
theorem quadraticLyapunov_smul (P : Matrix n n ℝ) (c : ℝ) (e : EuclideanSpace ℝ n) :
    quadraticLyapunov P (c • e) = c ^ 2 * quadraticLyapunov P e := by
  simp only [quadraticLyapunov, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Nonnegativity of `quadraticLyapunov P e` for positive semidefinite `P`. -/
theorem quadraticLyapunov_nonneg {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (e : EuclideanSpace ℝ n) : 0 ≤ quadraticLyapunov P e := by
  simpa [quadraticLyapunov] using hP.dotProduct_mulVec_nonneg e.ofLp

/-- Strict positivity of `quadraticLyapunov P e` for positive definite `P` and nonzero `e`. -/
theorem quadraticLyapunov_pos_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef)
    {e : EuclideanSpace ℝ n} (he : e ≠ 0) : 0 < quadraticLyapunov P e := by
  have he' : e.ofLp ≠ 0 := fun h0 ↦ he (WithLp.ofLp_injective 2 h0)
  simpa [quadraticLyapunov] using hP.dotProduct_mulVec_pos he'

private lemma continuous_quadraticLyapunov (P : Matrix n n ℝ) :
    Continuous (quadraticLyapunov P) := by
  have h_eq : quadraticLyapunov P = fun e : EuclideanSpace ℝ n ↦ ∑ i, e i * ∑ j, P i j * e j := by
    ext e; simp [quadraticLyapunov, dotProduct, Matrix.mulVec]
  rw [h_eq]; fun_prop

/-- Coercivity of a positive definite quadratic Lyapunov function on `EuclideanSpace ℝ n`:
there exists `c > 0` such that `c * ‖e‖ ^ 2 ≤ quadraticLyapunov P e` for all `e`. -/
theorem exists_pos_mul_norm_sq_le_quadraticLyapunov {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ e : EuclideanSpace ℝ n, c * ‖e‖ ^ 2 ≤ quadraticLyapunov P e := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    let S : Set (EuclideanSpace ℝ n) := Metric.sphere 0 1
    have hne : S.Nonempty := by
      let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have hv_ne : v ≠ 0 := by
        intro hv0; have hi : v i₀ = 0 := by simp [hv0]
        change (1 : ℝ) = 0 at hi; norm_num at hi
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      exact ⟨‖v‖⁻¹ • v, by simp [S, norm_smul, inv_mul_cancel₀ hv_pos.ne']⟩
    obtain ⟨u₀, hu₀S, hu₀min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn hne
        (continuous_quadraticLyapunov P).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    refine ⟨quadraticLyapunov P u₀, quadraticLyapunov_pos_of_posDef hP hu₀_ne, fun e ↦ ?_⟩
    by_cases he : e = 0
    · simp [he]
    · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
      have hu_mem : ‖e‖⁻¹ • e ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ he_pos.ne']
      have hmin : quadraticLyapunov P u₀ ≤ quadraticLyapunov P (‖e‖⁻¹ • e) := hu₀min hu_mem
      rw [quadraticLyapunov_smul] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_pos_of_pos he_pos).le
      have hcancel : (‖e‖⁻¹) ^ 2 * quadraticLyapunov P e * ‖e‖ ^ 2 = quadraticLyapunov P e := by
        field_simp [he_pos.ne']
      rwa [hcancel] at hmul
  · have hn' : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, fun e ↦ ?_⟩
    have he0 : e = 0 := by ext i; exact hn'.elim i
    simp [he0]

end QuadraticLyapunov

section LyapunovLInfty

/-- Discrete-time $\mathcal{L}_{\infty}$ performance bound of level `μ` from disturbance `w` to
performance output `zOut` with error trajectory `e`:
zero initial error yields the uniform bound `‖zOut k‖ ≤ μ * lInftyDisturbanceNorm w` for all `k`,
and arbitrary initial error yields ultimate convergence to the ball of radius
`μ * lInftyDisturbanceNorm w`. -/
def IsDiscreteLInftyPerfBound {n z q : Type*} [Fintype z] [Fintype q]
    (e : ℕ → EuclideanSpace ℝ n) (zOut : ℕ → EuclideanSpace ℝ z)
    (w : ℕ → EuclideanSpace ℝ q) (μ : ℝ) : Prop :=
  (e 0 = 0 → ∀ k, ‖zOut k‖ ≤ μ * lInftyDisturbanceNorm w) ∧
    (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ‖zOut k‖ ≤ μ * lInftyDisturbanceNorm w + ε)

@[grind =]
theorem isDiscreteLInftyPerfBound_iff {n z q : Type*} [Fintype z] [Fintype q]
    {e : ℕ → EuclideanSpace ℝ n} {zOut : ℕ → EuclideanSpace ℝ z}
    {w : ℕ → EuclideanSpace ℝ q} {μ : ℝ} :
    IsDiscreteLInftyPerfBound e zOut w μ ↔
      (e 0 = 0 → ∀ k, ‖zOut k‖ ≤ μ * lInftyDisturbanceNorm w) ∧
        (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ‖zOut k‖ ≤ μ * lInftyDisturbanceNorm w + ε) := by rfl

/-- Telescoping geometric envelope bound on `quadraticLyapunov P (e k)` from one-step quadratic
dissipation along a bounded disturbance sequence `w`. -/
theorem quadraticLyapunov_le_of_dissipation {n q : Type*} [Fintype n] [Fintype q]
    {P : Matrix n n ℝ} {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ q}
    {α μ₀ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hμ₀ : 0 ≤ μ₀) (hw : IsBoundedDisturbance w)
    (hdiss : ∀ k, quadraticLyapunov P (e (k + 1)) - (1 - α) * quadraticLyapunov P (e k) -
      α * μ₀ * ‖w k‖ ^ 2 ≤ 0) :
    ∀ k, quadraticLyapunov P (e k) ≤ (1 - α) ^ k * quadraticLyapunov P (e 0) +
      μ₀ * (1 - (1 - α) ^ k) * (lInftyDisturbanceNorm w) ^ 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hw_sq : ‖w k‖ ^ 2 ≤ (lInftyDisturbanceNorm w) ^ 2 :=
      sq_le_sq₀ (norm_nonneg (w k)) (lInftyDisturbanceNorm_nonneg w) |>.mpr
        (norm_le_lInftyDisturbanceNorm hw k)
    have hstep : quadraticLyapunov P (e (k + 1)) ≤
        (1 - α) * quadraticLyapunov P (e k) + α * μ₀ * (lInftyDisturbanceNorm w) ^ 2 := by
      linarith [hdiss k, mul_le_mul_of_nonneg_left hw_sq (mul_nonneg hα_pos.le hμ₀)]
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα_le)
    calc quadraticLyapunov P (e (k + 1))
        ≤ (1 - α) * ((1 - α) ^ k * quadraticLyapunov P (e 0) +
            μ₀ * (1 - (1 - α) ^ k) * (lInftyDisturbanceNorm w) ^ 2) +
            α * μ₀ * (lInftyDisturbanceNorm w) ^ 2 := by linarith
      _ = (1 - α) ^ (k + 1) * quadraticLyapunov P (e 0) +
            μ₀ * (1 - (1 - α) ^ (k + 1)) * (lInftyDisturbanceNorm w) ^ 2 := by ring

/-- Pointwise transient-plus-steady-state Euclidean norm bound on the performance output `zOut k`
from quadratic Lyapunov dissipation and squared-output domination. -/
theorem norm_perf_le_of_dissipation {n z q : Type*} [Fintype n] [Fintype z] [Fintype q]
    {P : Matrix n n ℝ} (hP : P.PosDef)
    {e : ℕ → EuclideanSpace ℝ n} {zOut : ℕ → EuclideanSpace ℝ z} {w : ℕ → EuclideanSpace ℝ q}
    {α μ₀ μ₁ μ₂ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) (hw : IsBoundedDisturbance w)
    (hdiss : ∀ k, quadraticLyapunov P (e (k + 1)) - (1 - α) * quadraticLyapunov P (e k) -
      α * μ₀ * ‖w k‖ ^ 2 ≤ 0)
    (hperf : ∀ k, ‖zOut k‖ ^ 2 ≤ μ₁ * quadraticLyapunov P (e k) + μ₂ * ‖w k‖ ^ 2) :
    ∀ k, ‖zOut k‖ ≤ Real.sqrt (μ₁ * quadraticLyapunov P (e 0)) * (Real.sqrt (1 - α)) ^ k +
      Real.sqrt (μ₀ * μ₁ + μ₂) * lInftyDisturbanceNorm w := by
  intro k
  have hV := quadraticLyapunov_le_of_dissipation hα_pos hα_le hμ₀ hw hdiss k
  set W := lInftyDisturbanceNorm w
  have hw_sq : ‖w k‖ ^ 2 ≤ W ^ 2 :=
    sq_le_sq₀ (norm_nonneg (w k)) (lInftyDisturbanceNorm_nonneg w) |>.mpr
      (norm_le_lInftyDisturbanceNorm hw k)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hV0_nonneg : 0 ≤ quadraticLyapunov P (e 0) := quadraticLyapunov_nonneg hP.posSemidef (e 0)
  have hdrop : μ₀ * μ₁ * (1 - (1 - α) ^ k) * W ^ 2 ≤ μ₀ * μ₁ * W ^ 2 := by
    have hle1 : 1 - (1 - α) ^ k ≤ 1 := sub_le_self 1 (pow_nonneg h1α k)
    have hcoeff : 0 ≤ μ₀ * μ₁ * W ^ 2 := by positivity
    nlinarith
  have hsq_bound :
      ‖zOut k‖ ^ 2 ≤ μ₁ * quadraticLyapunov P (e 0) * (1 - α) ^ k + (μ₀ * μ₁ + μ₂) * W ^ 2 := by
    linarith [hperf k, mul_le_mul_of_nonneg_left hV hμ₁, mul_le_mul_of_nonneg_left hw_sq hμ₂]
  set A := Real.sqrt (μ₁ * quadraticLyapunov P (e 0)) * (Real.sqrt (1 - α)) ^ k
  set B := Real.sqrt (μ₀ * μ₁ + μ₂) * W
  have hW_nonneg : 0 ≤ W := lInftyDisturbanceNorm_nonneg w
  have hA_sq : A ^ 2 = μ₁ * quadraticLyapunov P (e 0) * (1 - α) ^ k := by
    dsimp only [A]
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (mul_nonneg hμ₁ hV0_nonneg), Real.sq_sqrt h1α]
  have hB_sq : B ^ 2 = (μ₀ * μ₁ + μ₂) * W ^ 2 := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hAB_sq : ‖zOut k‖ ^ 2 ≤ (A + B) ^ 2 := by
    have hcross : 0 ≤ 2 * A * B := by positivity
    nlinarith [hsq_bound, hA_sq, hB_sq]
  exact (sq_le_sq₀ (norm_nonneg (zOut k)) (by positivity)).mp hAB_sq

/-- Geometric Euclidean norm decay of `e k` from geometric decay of a positive definite quadratic
Lyapunov function `quadraticLyapunov P (e k)`. -/
theorem norm_error_le_geom_of_zero_disturbance {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {e : ℕ → EuclideanSpace ℝ n} {α : ℝ} (hα_le : α ≤ 1)
    (hV : ∀ k, quadraticLyapunov P (e k) ≤ (1 - α) ^ k * quadraticLyapunov P (e 0)) :
    ∃ C ≥ 0, ∀ k, ‖e k‖ ≤ C * (Real.sqrt (1 - α)) ^ k := by
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticLyapunov hP
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hV0_nonneg : 0 ≤ quadraticLyapunov P (e 0) / c :=
    div_nonneg (quadraticLyapunov_nonneg hP.posSemidef (e 0)) hc_pos.le
  refine ⟨Real.sqrt (quadraticLyapunov P (e 0) / c), Real.sqrt_nonneg _, fun k ↦ ?_⟩
  have hck := (hcoerc (e k)).trans (hV k)
  have hdiv : ‖e k‖ ^ 2 ≤ (quadraticLyapunov P (e 0) / c) * (1 - α) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm]; simpa [mul_comm] using hck
  have hrhs_sq :
      (Real.sqrt (quadraticLyapunov P (e 0) / c) * (Real.sqrt (1 - α)) ^ k) ^ 2 =
        (quadraticLyapunov P (e 0) / c) * (1 - α) ^ k := by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt hV0_nonneg, Real.sq_sqrt h1α_nonneg]
  rw [← hrhs_sq] at hdiv
  exact (sq_le_sq₀ (norm_nonneg (e k)) (by positivity)).mp hdiv

/-- Discrete-time quadratic Lyapunov dissipation theorem for $\mathcal{L}_{\infty}$ performance:
if $V(e) = e^\top P e$ with $P \succ 0$ satisfies the one-step dissipation inequality
$V(e[k+1]) - (1 - \alpha) V(e[k]) - \alpha \mu_0 \|w[k]\|_2^2 \le 0$ with $0 < \alpha \le 1$ and
the output domination $\|z[k]\|_2^2 \le \mu_1 V(e[k]) + \mu_2 \|w[k]\|_2^2$ along a bounded
disturbance $w$, then:
1. $V(e[k])$ satisfies the exact geometric-envelope bound at every step $k$;
2. $\|z[k]\|_2$ satisfies the explicit transient-plus-steady-state $\mathcal{L}_{\infty}$ bound;
3. `IsDiscreteLInftyPerfBound e zOut w (Real.sqrt (μ₀ * μ₁ + μ₂))` holds; and
4. when $w = 0$, the error trajectory converges to $0$ as $k \to \infty$. -/
theorem lInfty_bound_of_lyapunov_dissipation {n z q : Type*} [Fintype n] [Fintype z] [Fintype q]
    {P : Matrix n n ℝ} (hP : P.PosDef)
    {e : ℕ → EuclideanSpace ℝ n} {zOut : ℕ → EuclideanSpace ℝ z} {w : ℕ → EuclideanSpace ℝ q}
    {α μ₀ μ₁ μ₂ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) (hw : IsBoundedDisturbance w)
    (hdiss : ∀ k, quadraticLyapunov P (e (k + 1)) - (1 - α) * quadraticLyapunov P (e k) -
      α * μ₀ * ‖w k‖ ^ 2 ≤ 0)
    (hperf : ∀ k, ‖zOut k‖ ^ 2 ≤ μ₁ * quadraticLyapunov P (e k) + μ₂ * ‖w k‖ ^ 2) :
    (∀ k, quadraticLyapunov P (e k) ≤ (1 - α) ^ k * quadraticLyapunov P (e 0) +
        μ₀ * (1 - (1 - α) ^ k) * (lInftyDisturbanceNorm w) ^ 2) ∧
      (∀ k, ‖zOut k‖ ≤ Real.sqrt (μ₁ * quadraticLyapunov P (e 0)) * (Real.sqrt (1 - α)) ^ k +
        Real.sqrt (μ₀ * μ₁ + μ₂) * lInftyDisturbanceNorm w) ∧
      IsDiscreteLInftyPerfBound e zOut w (Real.sqrt (μ₀ * μ₁ + μ₂)) ∧
      (w = 0 → Tendsto e atTop (nhds 0)) := by
  have hV := quadraticLyapunov_le_of_dissipation hα_pos hα_le hμ₀ hw hdiss
  have hz := norm_perf_le_of_dissipation hP hα_pos hα_le hμ₀ hμ₁ hμ₂ hw hdiss hperf
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsqrt_lt_one : Real.sqrt (1 - α) < 1 := by
    by_contra! hge
    have hsq := (sq_le_sq₀ zero_le_one (zero_le_one.trans hge)).mpr hge
    rw [Real.sq_sqrt h1α_nonneg] at hsq; linarith
  refine ⟨hV, hz, ⟨fun he0 k ↦ by simpa [he0] using hz k, ?_⟩, ?_⟩
  · intro ε hε
    have htend : Tendsto
        (fun k : ℕ ↦ Real.sqrt (μ₁ * quadraticLyapunov P (e 0)) * (Real.sqrt (1 - α)) ^ k)
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsqrt_lt_one)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
    exact ⟨K, fun k hk ↦ by linarith [hz k, (hK k hk).le]⟩
  · intro hw0
    have hV0 : ∀ k, quadraticLyapunov P (e k) ≤ (1 - α) ^ k * quadraticLyapunov P (e 0) := by
      intro k; have hVk := hV k; rw [hw0, lInftyDisturbanceNorm_zero] at hVk; linarith
    obtain ⟨C, _, hC⟩ := norm_error_le_geom_of_zero_disturbance hP hα_le hV0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg (e k)) hC ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsqrt_lt_one)

end LyapunovLInfty

/-! ### Finite-horizon coordinate root-mean-square estimation error -/

section TrajectoryRmse

variable {n : Type*}

/-- Coordinate-summed root-mean-square estimation error over discrete horizon `0, …, kf`:
$\mathrm{RMSE} = \sum_{i} \sqrt{\frac{1}{k_f} \sum_{k=0}^{k_f} (e_i[k])^2}$. -/
noncomputable def trajectoryRmse [Fintype n] (e : ℕ → EuclideanSpace ℝ n) (kf : ℕ) : ℝ :=
  ∑ i : n, Real.sqrt ((1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2)

theorem trajectoryRmse_def [Fintype n] (e : ℕ → EuclideanSpace ℝ n) (kf : ℕ) :
    trajectoryRmse e kf =
      ∑ i : n, Real.sqrt ((1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2) := by rfl

@[simp, grind =]
theorem trajectoryRmse_zero_traj [Fintype n] (kf : ℕ) :
    trajectoryRmse (0 : ℕ → EuclideanSpace ℝ n) kf = 0 := by simp [trajectoryRmse]

/-- Nonnegativity of `trajectoryRmse e kf`. -/
theorem trajectoryRmse_nonneg [Fintype n] (e : ℕ → EuclideanSpace ℝ n) (kf : ℕ) :
    0 ≤ trajectoryRmse e kf := by exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- For positive horizon `0 < kf`, `trajectoryRmse e kf = 0` holds if and only if the error
trajectory vanishes at every step `0 ≤ k ≤ kf`. -/
theorem trajectoryRmse_eq_zero_iff [Fintype n] {e : ℕ → EuclideanSpace ℝ n} {kf : ℕ}
    (hkf : 0 < kf) :
    trajectoryRmse e kf = 0 ↔ ∀ k ≤ kf, e k = 0 := by
  have hinv_pos : (0 : ℝ) < 1 / (kf : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hkf)
  rw [trajectoryRmse_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
  constructor
  · intro h k hk
    ext i
    have hi := h i (Finset.mem_univ i)
    have hnonneg : 0 ≤ (1 / (kf : ℝ)) * ∑ j ∈ Finset.range (kf + 1), (e j i) ^ 2 :=
      mul_nonneg hinv_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.sqrt_eq_zero hnonneg, mul_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
    rcases hi with hinv0 | hsum0
    · linarith
    · exact sq_eq_zero_iff.mp (hsum0 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · intro h i _
    have hsum0 : ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp [hsum0]

/-- Pointwise Euclidean-norm upper bound on `trajectoryRmse`: if `‖e k‖ ≤ B` for every `k ≤ kf`
with `0 < kf` and `0 ≤ B`, then
`trajectoryRmse e kf ≤ Fintype.card n * Real.sqrt (((kf : ℝ) + 1) / kf) * B`. -/
theorem trajectoryRmse_le_of_norm_le [Fintype n] {e : ℕ → EuclideanSpace ℝ n} {kf : ℕ} {B : ℝ}
    (hkf : 0 < kf) (hB : 0 ≤ B) (he : ∀ k ≤ kf, ‖e k‖ ≤ B) :
    trajectoryRmse e kf ≤ Fintype.card n * Real.sqrt (((kf : ℝ) + 1) / kf) * B := by
  have hkf_pos : (0 : ℝ) < kf := Nat.cast_pos.mpr hkf
  have hterm : ∀ i : n,
      Real.sqrt ((1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2) ≤
        Real.sqrt (((kf : ℝ) + 1) / kf) * B := fun i ↦ by
    have hsum_le : ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2 ≤ ((kf : ℝ) + 1) * B ^ 2 := by
      calc ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2
          ≤ ∑ _k ∈ Finset.range (kf + 1), B ^ 2 := Finset.sum_le_sum fun k hk ↦ by
            have hk_le : k ≤ kf := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hi_sq : (e k i) ^ 2 ≤ ‖e k‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              simpa only [Real.norm_eq_abs, sq_abs] using
                Finset.single_le_sum (fun j _ ↦ sq_nonneg (e k j)) (Finset.mem_univ i)
            exact hi_sq.trans ((sq_le_sq₀ (norm_nonneg (e k)) hB).mpr (he k hk_le))
        _ = ((kf : ℝ) + 1) * B ^ 2 := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul_le : (1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2 ≤
        (((kf : ℝ) + 1) / kf) * B ^ 2 := by
      calc (1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2
          ≤ (1 / (kf : ℝ)) * (((kf : ℝ) + 1) * B ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hkf_pos).le
        _ = (((kf : ℝ) + 1) / kf) * B ^ 2 := by ring
    calc Real.sqrt ((1 / (kf : ℝ)) * ∑ k ∈ Finset.range (kf + 1), (e k i) ^ 2)
        ≤ Real.sqrt ((((kf : ℝ) + 1) / kf) * B ^ 2) := Real.sqrt_le_sqrt hmul_le
      _ = Real.sqrt (((kf : ℝ) + 1) / kf) * B := by
          rw [Real.sqrt_mul (div_pos (by linarith) hkf_pos).le, Real.sqrt_sq hB]
  calc trajectoryRmse e kf
      ≤ ∑ _i : n, (Real.sqrt (((kf : ℝ) + 1) / kf) * B) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = Fintype.card n * Real.sqrt (((kf : ℝ) + 1) / kf) * B := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end TrajectoryRmse

end Papers.arxiv_2110_00912
