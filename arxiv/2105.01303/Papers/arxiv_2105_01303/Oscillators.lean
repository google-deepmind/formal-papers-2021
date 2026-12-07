module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.Architecture
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Van der Pol Oscillator and Brusselator Planar Benchmarks (`arXiv:2105.01303v3`, §4.4 & SM2)

Formalization under standard Lean axioms of the planar Van der Pol oscillator and Brusselator
systems, second-order scalar equivalence, equilibria, training/test boxes, out-of-distribution
equilibrium frontier, and third-order autonomous Taylor accuracy from Section 4.4 and Supplementary
Material SM2 of *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by
Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis,
and Qianxiao Li (`results.tex` and
`supplementary_materials.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Van der Pol oscillator and planar equivalence** (`namespace Papers.arxiv_2105_01303`):
  - `vanDerPolField`, `vanDerPolTrainingBox`, `vanDerPolSymmTestBox`,
    `hasDerivAt_vanDerPolField_iff`, `forall_hasDerivAt_vanDerPolField_iff`,
    `vanDerPol_second_order_of_hasDerivAt`, `hasDerivAt_vanDerPolField_of_second_order`,
    `contDiff_vanDerPolField`, `vanDerPolField_zero`, `vanDerPolField_eq_zero_iff`,
    `vanDerPolField_ne_zero_of_mem_trainingBox`, `vanDerPolField_neg`,
    `hasDerivAt_neg_vanDerPolField_iff`, `vanDerPol_neg_mem_symmTestBox_iff`,
    `isBigO_autonomousTaylorStep_vanDerPolField`,
    `taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField`,
    `exists_nonconst_orbit_vanDerPolField`.
- **The Brusselator and out-of-distribution equilibrium frontier**:
  - `brusselatorField`, `brusselatorEquilibrium`, `brusselatorTrainingBox`,
    `brusselatorLowerTestBox`, `forall_hasDerivAt_brusselatorField_iff`,
    `contDiff_brusselatorField`, `brusselatorField_add_ofLp`, `brusselatorField_eq_zero_iff`,
    `brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium`,
    `exists_ne_brusselatorField_zero_eq_zero`, `brusselatorField_ne_zero_of_mem_trainingBox`,
    `brusselatorEquilibrium_mem_frontier_lowerTestBox`,
    `isBigO_autonomousTaylorStep_brusselatorField`,
    `taylorOrderRegularizer_autonomousTaylorStep_brusselatorField`,
    `exists_nonconst_orbit_brusselatorField`.

## Source correspondence

- `results.tex` (Section 4.4, Figures 5–8, `results.tex:261–398`): `vanDerPolField`,
  `forall_hasDerivAt_vanDerPolField_iff`, `vanDerPol_second_order_of_hasDerivAt`,
  `hasDerivAt_vanDerPolField_of_second_order`, `vanDerPolField_eq_zero_iff`,
  `vanDerPolField_ne_zero_of_mem_trainingBox`, `vanDerPolField_neg`,
  `isBigO_autonomousTaylorStep_vanDerPolField`, `brusselatorField`,
  `forall_hasDerivAt_brusselatorField_iff`, `brusselatorField_add_ofLp`,
  `brusselatorField_eq_zero_iff`, `brusselatorField_ne_zero_of_mem_trainingBox`,
  `isBigO_autonomousTaylorStep_brusselatorField`.
- `supplementary_materials.tex` (SM2, Figure 12, `supplementary_materials.tex:44–64`):
  `brusselatorEquilibrium`, `brusselatorLowerTestBox`,
  `brusselatorEquilibrium_mem_frontier_lowerTestBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology
open scoped Asymptotics ContDiff NNReal

/-! ### Planar `EuclideanSpace ℝ (Fin 2)` Coordinate Helpers -/

section PlanarHelpers

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordCLM d i y = y.ofLp i := by rfl

private lemma contDiff_ofLp_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
  (coordCLM d i).contDiff

private lemma euclideanSpace_fin2_eq_smul_single (a b : ℝ) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma ext_euclideanSpace_fin2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_euclideanSpace_fin2_iff {u v : ℝ → ℝ} {du dv t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![du, dv]) t ↔
      HasDerivAt u du t ∧ HasDerivAt v dv t := by
  refine ⟨fun hy ↦ ⟨(coordCLM 2 0).hasFDerivAt.comp_hasDerivAt t hy,
    (coordCLM 2 1).hasFDerivAt.comp_hasDerivAt t hy⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  have hcomb := (hu.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
    (hv.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simpa only [← euclideanSpace_fin2_eq_smul_single] using hcomb
end PlanarHelpers

/-! ### Section 4.4: Van der Pol Oscillator and Second-Order Planar Equivalence -/
section VanDerPol

/-- Autonomous planar vector field of the Van der Pol oscillator on `EuclideanSpace ℝ (Fin 2)` with
damping/nonlinearity parameter `a : ℝ`, mapping `y = (u, v)` to `(v, a * (1 - u ^ 2) * v - u)`. -/
noncomputable def vanDerPolField (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![y.ofLp 1, a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0]

lemma vanDerPolField_def (a : ℝ) :
    vanDerPolField a = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![y.ofLp 1, a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0] := by rfl
@[simp, grind =] lemma vanDerPolField_ofLp_zero (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolField a y).ofLp 0 = y.ofLp 1 := by rfl
@[simp, grind =] lemma vanDerPolField_ofLp_one (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolField a y).ofLp 1 = a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0 := by rfl

/-- Planar box `{y | y.ofLp 0 ∈ (-4, -3) ∧ y.ofLp 1 ∈ (0, 2)}` of Van der Pol training initial
conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def vanDerPolTrainingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2}

lemma vanDerPolTrainingBox_def :
    vanDerPolTrainingBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2} := by rfl
@[grind =] lemma mem_vanDerPolTrainingBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vanDerPolTrainingBox ↔ y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2 := Iff.rfl

/-- Odd-reflected planar box `{y | y.ofLp 0 ∈ (3, 4) ∧ y.ofLp 1 ∈ (-2, 0)}` of Van der Pol test
initial conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def vanDerPolSymmTestBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0}

lemma vanDerPolSymmTestBox_def :
    vanDerPolSymmTestBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0} := by rfl
@[grind =] lemma mem_vanDerPolSymmTestBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vanDerPolSymmTestBox ↔ y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0 := Iff.rfl

/-- Pointwise derivative equivalence between the planar Van der Pol vector ODE for
`y(s) = (u(s), v(s))` in `EuclideanSpace ℝ (Fin 2)` and the scalar first-order pair
`u'(t) = v(t)`, `v'(t) = a * (1 - u(t) ^ 2) * v(t) - u(t)`. -/
theorem hasDerivAt_vanDerPolField_iff {a : ℝ} {u v : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
      (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t ↔
      HasDerivAt u (v t) t ∧ HasDerivAt v (a * (1 - (u t) ^ 2) * v t - u t) t :=
  hasDerivAt_euclideanSpace_fin2_iff

/-- Global planar equivalence on `ℝ`: `y(t) = (u(t), v(t))` solves `y'(t) = vanDerPolField a (y t)`
for all `t : ℝ` if and only if `u'(t) = v(t)` and `v'(t) = a * (1 - u(t) ^ 2) * v(t) - u(t)` hold
for all `t : ℝ`. -/
theorem forall_hasDerivAt_vanDerPolField_iff {a : ℝ} {u v : ℝ → ℝ} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
        (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) ↔
      ∀ t : ℝ, HasDerivAt u (v t) t ∧ HasDerivAt v (a * (1 - (u t) ^ 2) * v t - u t) t :=
  forall_congr' fun _ ↦ hasDerivAt_vanDerPolField_iff

/-- Every local solution `y(t) = (u(t), v(t))` of the planar Van der Pol system on an open set
`s : Set ℝ` satisfies `v = deriv u` on `s` and the second-order scalar Van der Pol differential
equation `deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0` for all `t ∈ s`. -/
theorem vanDerPol_second_order_of_hasDerivAt {a : ℝ} {u v : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s)
    (hy : ∀ t ∈ s, HasDerivAt (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u r, v r])
      (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) :
    Set.EqOn v (deriv u) s ∧
      ∀ t ∈ s, deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0 := by
  have hsys : ∀ t ∈ s, HasDerivAt u (v t) t ∧ HasDerivAt v (a * (1 - (u t) ^ 2) * v t - u t) t :=
    fun t ht ↦ hasDerivAt_vanDerPolField_iff.mp (hy t ht)
  have hv_eq : Set.EqOn v (deriv u) s := fun t ht ↦ (hsys t ht).1.deriv.symm
  refine ⟨hv_eq, fun t ht ↦ ?_⟩
  have hdv : HasDerivAt (deriv u) (a * (1 - (u t) ^ 2) * v t - u t) t :=
    (hsys t ht).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs.mem_nhds ht) fun z hz ↦ (hv_eq hz).symm)
  rw [hdv.deriv, ← hv_eq ht]; ring

/-- Converse planar lift: any twice-differentiable scalar function `u : ℝ → ℝ` on `s : Set ℝ`
solving `deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0` for all `t ∈ s` lifts via
`v = deriv u` to a local solution of the planar `vanDerPolField a` system on `s`. -/
theorem hasDerivAt_vanDerPolField_of_second_order {a : ℝ} {u : ℝ → ℝ} {s : Set ℝ}
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u t) (hdu : ∀ t ∈ s, DifferentiableAt ℝ (deriv u) t)
    (heq : ∀ t ∈ s, deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0) :
    ∀ t ∈ s,
      HasDerivAt (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u r, deriv u r])
        (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, deriv u t])) t := by
  intro t ht
  refine hasDerivAt_vanDerPolField_iff.mpr ⟨(hu t ht).hasDerivAt, ?_⟩
  have hdd : deriv (deriv u) t = a * (1 - (u t) ^ 2) * deriv u t - u t := by linarith [heq t ht]
  exact hdd ▸ (hdu t ht).hasDerivAt

/-- `vanDerPolField a` is `C^∞` (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin 2)` for every `a : ℝ`. -/
theorem contDiff_vanDerPolField (a : ℝ) : ContDiff ℝ ⊤ (vanDerPolField a) := by
  rw [vanDerPolField_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_ofLp_coord 1
  · have h0 := contDiff_ofLp_coord (d := 2) 0
    have h1 := contDiff_ofLp_coord (d := 2) 1
    exact ((contDiff_const.mul (contDiff_const.sub (h0.pow 2))).mul h1).sub h0

/-- `vanDerPolField a` vanishes at the origin `0 : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem vanDerPolField_zero (a : ℝ) : vanDerPolField a 0 = 0 := by
  refine ext_euclideanSpace_fin2 ?_ ?_ <;> simp

/-- Unique equilibrium of the Van der Pol oscillator: for every scalar parameter `a : ℝ`,
`vanDerPolField a y = 0` holds if and only if `y = 0`. -/
theorem vanDerPolField_eq_zero_iff (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField a y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vanDerPolField_zero a⟩
  have h0 : y.ofLp 1 = 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
  have h1 : a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
  rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
  exact ext_euclideanSpace_fin2 h1 h0

/-- `vanDerPolField a y₀` is nonzero at every initial condition `y₀ ∈ vanDerPolTrainingBox` for
all `a : ℝ`. -/
theorem vanDerPolField_ne_zero_of_mem_trainingBox (a : ℝ) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ vanDerPolTrainingBox) : vanDerPolField a y₀ ≠ 0 := by
  rw [ne_eq, vanDerPolField_eq_zero_iff]
  intro h0
  have hu0 : y₀.ofLp 0 = 0 := by simp [h0]
  linarith [hy₀.1.2]

/-- Odd reflection symmetry `vanDerPolField a (-y) = -vanDerPolField a y` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem vanDerPolField_neg (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField a (-y) = -vanDerPolField a y := by
  refine ext_euclideanSpace_fin2 (by simp) ?_
  simp only [vanDerPolField_ofLp_one, PiLp.neg_apply, even_two.neg_pow]; ring

/-- Odd orbit symmetry of the Van der Pol system: `y` solves `y'(t) = vanDerPolField a (y t)` if
and only if `s ↦ -y s` solves `(-y)'(t) = vanDerPolField a (-y t)`. -/
theorem hasDerivAt_neg_vanDerPolField_iff {a : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -y s) (vanDerPolField a (-y t)) t) ↔
      ∀ t : ℝ, HasDerivAt y (vanDerPolField a (y t)) t := by
  refine forall_congr' fun t ↦ ?_
  rw [vanDerPolField_neg]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.fun_neg, fun h ↦ h.fun_neg⟩

/-- Negation maps initial conditions in `vanDerPolTrainingBox` (`(-4, -3) × (0, 2)`) bijectively
onto `vanDerPolSymmTestBox` (`(3, 4) × (-2, 0)`). -/
theorem vanDerPol_neg_mem_symmTestBox_iff (y₀ : EuclideanSpace ℝ (Fin 2)) :
    -y₀ ∈ vanDerPolSymmTestBox ↔ y₀ ∈ vanDerPolTrainingBox := by
  simp only [mem_vanDerPolSymmTestBox_iff, mem_vanDerPolTrainingBox_iff, PiLp.neg_apply, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Along any local Van der Pol trajectory `y'(t) = vanDerPolField a (y t)` on an open
neighborhood `s` of `0` with `y 0 = y₀`, the 3rd-order autonomous Taylor integrator achieves
`O(h ^ 4)` local truncation error as `h → 0`. -/
theorem isBigO_autonomousTaylorStep_vanDerPolField {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (vanDerPolField a (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 y₀ h - y h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 4 :=
  isBigO_autonomousTaylorStep_sub_of_hasDerivAt_on
    ((contDiff_vanDerPolField a).of_le le_top) hs hs0 hy hy0

/-- Along any local Van der Pol trajectory `y'(t) = vanDerPolField a (y t)` on an open
neighborhood `s` of `0` with `y 0 = y₀`, the 3rd-order autonomous Taylor integrator identically
annihilates `taylorOrderRegularizer 3`. -/
theorem taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (vanDerPolField a (y t)) t) (hy0 : y 0 = y₀) :
    taylorOrderRegularizer 3 y (fun h z ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 z h) y₀ =
      0 := by
  have hΦ_cd : ContDiffAt ℝ 3 (ODE.autonomousTaylorStep (vanDerPolField a) 3 y₀) 0 :=
    (ODE.contDiff_autonomousTaylorStep (vanDerPolField a) 3 y₀).contDiffAt
  rw [taylorOrderRegularizer_surrogate_eq ((contDiff_vanDerPolField a).of_le le_top) hs hs0 hy hy0
    hΦ_cd le_rfl]
  simp [taylorOrderRegularizer_apply]

/-- Explicit non-constant local trajectory of the Van der Pol system inside the intended training
regime (`a = 3 / 2 ∈ (1, 2)`, `y₀ = (-7 / 2, 1) ∈ vanDerPolTrainingBox`), witnessing non-vacuity
of the local Van der Pol 3rd-order Taylor accuracy theorems via Picard–Lindelöf existence. -/
theorem exists_nonconst_orbit_vanDerPolField :
    ∃ (a : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      a ∈ Ioo (1 : ℝ) 2 ∧ y₀ ∈ vanDerPolTrainingBox ∧ 0 < ε ∧ y 0 = y₀ ∧
        (∃ t ∈ Ioo (-ε) ε, y t ≠ y₀) ∧
        (∀ t ∈ Ioo (-ε) ε, HasDerivAt y (vanDerPolField a (y t)) t) ∧
        ((fun h : ℝ ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 y₀ h - y h) =O[𝓝 0]
          fun h : ℝ ↦ h ^ 4) ∧
        taylorOrderRegularizer 3 y
          (fun h z ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 z h) y₀ = 0 := by
  let a : ℝ := 3 / 2
  let y₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-7 / 2, 1]
  have hy₀_mem : y₀ ∈ vanDerPolTrainingBox := by
    rw [mem_vanDerPolTrainingBox_iff]
    have h0 : y₀.ofLp 0 = -7 / 2 := rfl
    have h1 : y₀.ofLp 1 = 1 := rfl
    rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
  have hf_cd : ContDiffAt ℝ 1 (vanDerPolField a) y₀ :=
    ((contDiff_vanDerPolField a).of_le (by exact_mod_cast (le_top : (1 : ℕ∞ω) ≤ ⊤))).contDiffAt
  obtain ⟨r, hr, ε, hε, hex⟩ :=
    hf_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨y, hy0, hy⟩ := hex y₀ (Metric.mem_closedBall_self hr.le)
  have hs0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hnonconst : ∃ t ∈ Ioo (-ε) ε, y t ≠ y₀ := by
    by_contra hconst
    push Not at hconst
    have hev : y =ᶠ[𝓝 0] fun _ ↦ y₀ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) hconst
    have hd0 : HasDerivAt y 0 0 := (hasDerivAt_const (0 : ℝ) y₀).congr_of_eventuallyEq hev
    have hfv : vanDerPolField a y₀ = 0 := by
      have hy' := hy 0 (by simpa using hs0)
      rw [hy0] at hy'
      exact hy'.unique hd0
    exact vanDerPolField_ne_zero_of_mem_trainingBox a hy₀_mem hfv
  refine ⟨a, y₀, ε, y, by norm_num [a], hy₀_mem, hε, hy0, hnonconst, ?_, ?_, ?_⟩
  · intro t ht; exact hy t (by simpa using ht)
  · exact isBigO_autonomousTaylorStep_vanDerPolField isOpen_Ioo hs0
      (fun t ht ↦ hy t (by simpa using ht)) hy0
  · exact taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField isOpen_Ioo hs0
      (fun t ht ↦ hy t (by simpa using ht)) hy0
end VanDerPol

/-! ### Section 4.4 & SM2: The Brusselator, Equilibrium, and Out-of-Distribution Boundary -/
section Brusselator

/-- Autonomous planar vector field of the Brusselator reaction-diffusion kinetics on
`EuclideanSpace ℝ (Fin 2)` with parameters `a b : ℝ`, mapping `y = (u, v)` to
`(1 - (b + 1) * u + a * u ^ 2 * v, b * u - a * u ^ 2 * v)`. -/
noncomputable def brusselatorField (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1,
      b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1]

lemma brusselatorField_def (a b : ℝ) :
    brusselatorField a b = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1,
          b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1] := by rfl
@[simp, grind =] lemma brusselatorField_ofLp_zero (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 0 =
      1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1 := by rfl
@[simp, grind =] lemma brusselatorField_ofLp_one (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 1 = b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1 := by rfl

/-- Steady-state equilibrium vector `(1, b / a)` of `brusselatorField a b` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def brusselatorEquilibrium (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, b / a]

lemma brusselatorEquilibrium_def (a b : ℝ) :
    brusselatorEquilibrium a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, b / a] := by rfl
@[simp, grind =] lemma brusselatorEquilibrium_ofLp_zero (a b : ℝ) :
    (brusselatorEquilibrium a b).ofLp 0 = 1 := by rfl
@[simp, grind =] lemma brusselatorEquilibrium_ofLp_one (a b : ℝ) :
    (brusselatorEquilibrium a b).ofLp 1 = b / a := by rfl

/-- Planar box `{y | y.ofLp 0 ∈ (3 / 2, 3) ∧ y.ofLp 1 ∈ (2, 3)}` of Brusselator training initial
conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def brusselatorTrainingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3}

lemma brusselatorTrainingBox_def :
    brusselatorTrainingBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3} := by rfl
@[grind =] lemma mem_brusselatorTrainingBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ brusselatorTrainingBox ↔ y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3 := Iff.rfl

/-- Lower-concentration planar box `{y | y.ofLp 0 ∈ (1 / 2, 1) ∧ y.ofLp 1 ∈ (1, 2)}` in
`EuclideanSpace ℝ (Fin 2)` adjacent to the Brusselator equilibrium line `y.ofLp 0 = 1`. -/
def brusselatorLowerTestBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2}

lemma brusselatorLowerTestBox_def :
    brusselatorLowerTestBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2} := by rfl
@[grind =] lemma mem_brusselatorLowerTestBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ brusselatorLowerTestBox ↔ y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2 :=
  Iff.rfl

/-- Coordinate derivative equivalence for the planar Brusselator system on `ℝ`. -/
theorem forall_hasDerivAt_brusselatorField_iff {a b : ℝ} {u v : ℝ → ℝ} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
        (brusselatorField a b ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) ↔
      ∀ t : ℝ, HasDerivAt u (1 - (b + 1) * u t + a * (u t) ^ 2 * v t) t ∧
        HasDerivAt v (b * u t - a * (u t) ^ 2 * v t) t :=
  forall_congr' fun _ ↦ hasDerivAt_euclideanSpace_fin2_iff

/-- `brusselatorField a b` is `C^∞` (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin 2)` for all
`a b : ℝ`. -/
theorem contDiff_brusselatorField (a b : ℝ) : ContDiff ℝ ⊤ (brusselatorField a b) := by
  rw [brusselatorField_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have h0 := contDiff_ofLp_coord (d := 2) 0
  have h1 := contDiff_ofLp_coord (d := 2) 1
  fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul h0)).add
      ((contDiff_const.mul (h0.pow 2)).mul h1)
  · exact (contDiff_const.mul h0).sub ((contDiff_const.mul (h0.pow 2)).mul h1)

/-- Total-concentration rate identity for the Brusselator: the cubic autocatalytic terms cancel
identically upon summing the two reactant rates, yielding `(u + v)' = 1 - u`. -/
theorem brusselatorField_add_ofLp (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 0 + (brusselatorField a b y).ofLp 1 = 1 - y.ofLp 0 := by
  rw [brusselatorField_ofLp_zero, brusselatorField_ofLp_one]; ring

/-- Unique steady-state equilibrium characterization for the Brusselator when `a ≠ 0`:
`brusselatorField a b y = 0` holds if and only if `y.ofLp 0 = 1` and `y.ofLp 1 = b / a`. -/
theorem brusselatorField_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorField a b y = 0 ↔ y.ofLp 0 = 1 ∧ y.ofLp 1 = b / a := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have h0 : (brusselatorField a b y).ofLp 0 = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    have h1 : (brusselatorField a b y).ofLp 1 = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    have hsum := brusselatorField_add_ofLp a b y
    rw [h0, h1, add_zero] at hsum
    have hu : y.ofLp 0 = 1 := by linarith
    rw [brusselatorField_ofLp_one, hu, one_pow, mul_one, mul_one, sub_eq_zero] at h1
    exact ⟨hu, eq_div_of_mul_eq ha (by linarith)⟩
  · refine ext_euclideanSpace_fin2 ?_ ?_ <;>
      · simp only [brusselatorField_ofLp_zero, brusselatorField_ofLp_one, hu, hv, PiLp.zero_apply]
        field_simp [ha]; ring

/-- Vector-equality form of the unique Brusselator equilibrium (`a ≠ 0`):
`brusselatorField a b y = 0 ↔ y = brusselatorEquilibrium a b`. -/
theorem brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorField a b y = 0 ↔ y = brusselatorEquilibrium a b := by
  rw [brusselatorField_eq_zero_iff ha b y]
  exact ⟨fun ⟨h0, h1⟩ ↦ ext_euclideanSpace_fin2 h0 h1, fun h ↦ ⟨by simp [h], by simp [h]⟩⟩

/-- Sharpness of `a ≠ 0` in `brusselatorField_eq_zero_iff`: at `a = 0` and `b = 0`, distinct
states `(1, 0)` and `(1, 1)` both annihilate `brusselatorField 0 0`. -/
theorem exists_ne_brusselatorField_zero_eq_zero :
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
      y₁ ≠ y₂ ∧ brusselatorField 0 0 y₁ = 0 ∧ brusselatorField 0 0 y₂ = 0 := by
  let y₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  refine ⟨y₁, y₂, fun heq ↦ ?_, ext_euclideanSpace_fin2 (by simp [y₁]) (by simp [y₁]),
    ext_euclideanSpace_fin2 (by simp [y₂]) (by simp [y₂])⟩
  have h1 : y₁.ofLp 1 = y₂.ofLp 1 := congrArg (fun z ↦ z.ofLp 1) heq
  norm_num [y₁, y₂] at h1

/-- For `a = 1` and every `b : ℝ`, `brusselatorField 1 b y₀` is nonzero throughout
`brusselatorTrainingBox` (`(3 / 2, 3) × (2, 3)`). -/
theorem brusselatorField_ne_zero_of_mem_trainingBox (b : ℝ) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ brusselatorTrainingBox) : brusselatorField 1 b y₀ ≠ 0 := by
  rw [ne_eq, brusselatorField_eq_zero_iff one_ne_zero b y₀]
  rintro ⟨hu1, _⟩; linarith [hy₀.1.1]

/-- For `a = 1` and `b ∈ (1, 2)`, the steady-state equilibrium `brusselatorEquilibrium 1 b = (1, b)`
annihilates `brusselatorField 1 b`, lies strictly outside `closure brusselatorTrainingBox`, and lies
on `frontier brusselatorLowerTestBox`. -/
theorem brusselatorEquilibrium_mem_frontier_lowerTestBox {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 2) :
    brusselatorField 1 b (brusselatorEquilibrium 1 b) = 0 ∧
      brusselatorEquilibrium 1 b ∉ closure brusselatorTrainingBox ∧
      brusselatorEquilibrium 1 b ∈ frontier brusselatorLowerTestBox := by
  refine ⟨(brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium one_ne_zero b _).mpr rfl, ?_, ?_⟩
  · intro hcl
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | (3 / 2 : ℝ) ≤ y.ofLp 0} :=
      isClosed_le continuous_const (coordCLM 2 0).continuous
    have hle : (3 / 2 : ℝ) ≤ (brusselatorEquilibrium 1 b).ofLp 0 :=
      closure_minimal (s := brusselatorTrainingBox) (fun _ hy ↦ hy.1.1.le) hclosed hcl
    rw [brusselatorEquilibrium_ofLp_zero] at hle; norm_num at hle
  · rw [frontier, Set.mem_sdiff]
    refine ⟨?_, fun hint ↦ ?_⟩
    · let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - ((n : ℝ) + 3)⁻¹, b]
      have hmem : ∀ n : ℕ, seq n ∈ brusselatorLowerTestBox := fun n ↦ by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt : ((n : ℝ) + 3)⁻¹ < 1 / 2 := by
          rw [one_div]; exact inv_strictAnti₀ zero_lt_two (by linarith)
        have h0_val : (seq n).ofLp 0 = 1 - ((n : ℝ) + 3)⁻¹ := rfl
        have h1_val : (seq n).ofLp 1 = b := rfl
        exact ⟨⟨by rw [h0_val]; linarith, by rw [h0_val]; linarith⟩, by rwa [h1_val]⟩
      have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_pi : Tendsto (fun n : ℕ ↦ ![1 - ((n : ℝ) + 3)⁻¹, b]) atTop (𝓝 ![1, b / 1]) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa using tendsto_const_nhds.sub htend_inv
        · simp [div_one]
      exact mem_closure_of_tendsto
        (((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp htend_pi)
        (Eventually.of_forall hmem)
    · have hlt : (brusselatorEquilibrium 1 b).ofLp 0 < 1 := (interior_subset hint).1.2
      rw [brusselatorEquilibrium_ofLp_zero] at hlt; exact lt_irrefl 1 hlt

/-- Along any local Brusselator trajectory `y'(t) = brusselatorField a b (y t)` on an open
neighborhood `s` of `0` with `y 0 = y₀`, the 3rd-order autonomous Taylor integrator achieves
`O(h ^ 4)` local truncation error as `h → 0`. -/
theorem isBigO_autonomousTaylorStep_brusselatorField {a b : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (brusselatorField a b (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ ODE.autonomousTaylorStep (brusselatorField a b) 3 y₀ h - y h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 4 :=
  isBigO_autonomousTaylorStep_sub_of_hasDerivAt_on
    ((contDiff_brusselatorField a b).of_le le_top) hs hs0 hy hy0

/-- Along any local Brusselator trajectory `y'(t) = brusselatorField a b (y t)` on an open
neighborhood `s` of `0` with `y 0 = y₀`, the 3rd-order autonomous Taylor integrator identically
annihilates `taylorOrderRegularizer 3`. -/
theorem taylorOrderRegularizer_autonomousTaylorStep_brusselatorField {a b : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (brusselatorField a b (y t)) t) (hy0 : y 0 = y₀) :
    taylorOrderRegularizer 3 y
      (fun h z ↦ ODE.autonomousTaylorStep (brusselatorField a b) 3 z h) y₀ = 0 := by
  have hΦ_cd : ContDiffAt ℝ 3 (ODE.autonomousTaylorStep (brusselatorField a b) 3 y₀) 0 :=
    (ODE.contDiff_autonomousTaylorStep (brusselatorField a b) 3 y₀).contDiffAt
  rw [taylorOrderRegularizer_surrogate_eq ((contDiff_brusselatorField a b).of_le le_top)
    hs hs0 hy hy0 hΦ_cd le_rfl]
  simp [taylorOrderRegularizer_apply]

/-- Explicit non-constant local trajectory of the Brusselator system inside the intended training
regime (`a = 1`, `b = 1 ∈ (1 / 2, 2)`, `y₀ = (2, 5 / 2) ∈ brusselatorTrainingBox`), witnessing
non-vacuity of the local Brusselator 3rd-order Taylor accuracy theorems via Picard–Lindelöf
existence. -/
theorem exists_nonconst_orbit_brusselatorField :
    ∃ (b : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      b ∈ Ioo (1 / 2 : ℝ) 2 ∧ y₀ ∈ brusselatorTrainingBox ∧ 0 < ε ∧ y 0 = y₀ ∧
        (∃ t ∈ Ioo (-ε) ε, y t ≠ y₀) ∧
        (∀ t ∈ Ioo (-ε) ε, HasDerivAt y (brusselatorField 1 b (y t)) t) ∧
        ((fun h : ℝ ↦ ODE.autonomousTaylorStep (brusselatorField 1 b) 3 y₀ h - y h) =O[𝓝 0]
          fun h : ℝ ↦ h ^ 4) ∧
        taylorOrderRegularizer 3 y
          (fun h z ↦ ODE.autonomousTaylorStep (brusselatorField 1 b) 3 z h) y₀ = 0 := by
  let b : ℝ := 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 5 / 2]
  have hy₀_mem : y₀ ∈ brusselatorTrainingBox := by
    rw [mem_brusselatorTrainingBox_iff]
    have h0 : y₀.ofLp 0 = 2 := rfl
    have h1 : y₀.ofLp 1 = 5 / 2 := rfl
    rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
  have hf_cd : ContDiffAt ℝ 1 (brusselatorField 1 b) y₀ :=
    ((contDiff_brusselatorField 1 b).of_le (by exact_mod_cast (le_top : (1 : ℕ∞ω) ≤ ⊤))).contDiffAt
  obtain ⟨r, hr, ε, hε, hex⟩ :=
    hf_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨y, hy0, hy⟩ := hex y₀ (Metric.mem_closedBall_self hr.le)
  have hs0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hnonconst : ∃ t ∈ Ioo (-ε) ε, y t ≠ y₀ := by
    by_contra hconst
    push Not at hconst
    have hev : y =ᶠ[𝓝 0] fun _ ↦ y₀ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) hconst
    have hd0 : HasDerivAt y 0 0 := (hasDerivAt_const (0 : ℝ) y₀).congr_of_eventuallyEq hev
    have hfv : brusselatorField 1 b y₀ = 0 := by
      have hy' := hy 0 (by simpa using hs0)
      rw [hy0] at hy'
      exact hy'.unique hd0
    exact brusselatorField_ne_zero_of_mem_trainingBox b hy₀_mem hfv
  refine ⟨b, y₀, ε, y, by norm_num [b], hy₀_mem, hε, hy0, hnonconst, ?_, ?_, ?_⟩
  · intro t ht; exact hy t (by simpa using ht)
  · exact isBigO_autonomousTaylorStep_brusselatorField isOpen_Ioo hs0
      (fun t ht ↦ hy t (by simpa using ht)) hy0
  · exact taylorOrderRegularizer_autonomousTaylorStep_brusselatorField isOpen_Ioo hs0
      (fun t ht ↦ hy t (by simpa using ht)) hy0
end Brusselator

end Papers.arxiv_2105_01303
