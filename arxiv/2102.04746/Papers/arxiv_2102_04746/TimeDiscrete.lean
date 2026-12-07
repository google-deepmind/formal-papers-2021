module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Sobolev.HDiv
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Papers.arxiv_2102_04746.Models
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Time-Discrete Population-Level Model: Function Spaces, Energy Inner Product, and Dual Norm

This module formalizes Sections 3.1–3.2 (discrete time grid, Sobolev/Lebesgue spaces, canonical
`SobolevDiv.HDiv` integration by parts, step-$k$ coefficient assumptions, energy inner product,
energy norm, Riesz representation, energy dual norm, and the `unitCube3D` benchmark domain) of
Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the
process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. Section 3.3 (operator norms, linearized and
nonlinear solvability, residual-error identity, uniqueness, and the Section 3.2 positive-cone
erratum) is formalized in `Papers/arxiv-2102.04746/TimeDiscreteWellPosed.lean`.

## Main declarations

- `TimeGrid`, `TimeGrid.t`, `TimeGrid.strictMono_t`: discrete time grid $0 = t_0 < \dots < t_M$.
- `H01`, `HMinus1`, `Euc`, `domainMeasure`, `L2Scalar`, `L2Vec`, `h01ValueL`, `h01GradL`,
  `norm_h01_sq_eq`, `LpNonneg`, `H01Nonneg`: Sobolev/Lebesgue spaces and non-negative cones.
- `HDiv`, `hDiv_field_zero`, `hDiv_div_zero`, `hDiv_inner_grad_add_inner_value_eq_zero`,
  `hDiv_integral_inner_grad_add_mul_value_eq_zero`: weak-divergence Hilbert space
  $\mathbf{H}(\mathrm{div}, \Omega)$ via `SobolevDiv.HDiv` and integration by parts against
  $H_0^1(\Omega)$.
- `inner_matVec_eq_matrixBilinearForm`, `StepCoeff`, `TimeDiscreteCoeffData`, `energyInner`,
  `energyBilinForm`, `isCoercive_energyBilinForm`, `energyNorm`, `abs_energyInner_le`,
  `energyNorm_add_le`, `embeddingConst`, `norm_h01ValueL_le_embeddingConst_mul_energyNorm`:
  step-$k$ coefficient assumptions and energy space $X_k$.
- `energyRieszRep`, `energyDualNorm`, `energyDualNorm_eq_energyNorm_rieszRep`,
  `abs_dualPairing_le`, `energyDualNorm_add_le`, `energyDualNorm_smul`: energy Riesz map and
  dual norm on $H^{-1}(\Omega)$.
- `unitCube3D`, `mem_unitCube3D_iff`, `nonempty_unitCube3D`, `isBounded_unitCube3D`: open unit
  cube $(0, 1)^3$ via `FiniteElement.openBox`.

## Source correspondence

- Section 3 (`\label{sec:timedisc}`, `\label{timediscPDE}`): `TimeGrid`.
- Section 3.1: `H01`, `HMinus1`, `h01ValueL`, `h01GradL`, `H01Nonneg`, `HDiv`.
- Section 3.2 (`\label{assum:coeff}`, `\label{Xinner}`, `\label{Xnorm}`, `\label{defdualnorm}`,
  `\label{Xkcontembedding}`): `StepCoeff`, `TimeDiscreteCoeffData`, `energyInner`, `energyNorm`,
  `embeddingConst`, `energyDualNorm`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient
/-! ### Discrete time grid -/
/-- A discrete time grid $0 = t_0 < t_1 < \dots < t_M$ with $M$ positive time increments. -/
structure TimeGrid (M : ℕ) where
  /-- Time increment $\tau_k$ at step $k \in \{0, \dots, M - 1\}$. -/ τ : Fin M → ℝ
  /-- Each time increment is strictly positive. -/ τ_pos : ∀ k : Fin M, 0 < τ k
namespace TimeGrid
variable {M : ℕ}
/-- Discrete time $t_k = \sum_{j < k} \tau_j$ for $k \in \{0, \dots, M\}$. -/
def t (grid : TimeGrid M) (k : Fin (M + 1)) : ℝ := ∑ j : Fin M, if (j : ℕ) < (k : ℕ) then grid.τ j
    else 0
/-- Definitional unfolding of `TimeGrid.t`. -/
lemma t_def (grid : TimeGrid M) (k : Fin (M + 1)) :
    grid.t k = ∑ j : Fin M, if (j : ℕ) < (k : ℕ) then grid.τ j else 0 := by rfl
/-- At the initial index $k = 0$, the discrete time satisfies $t_0 = 0$. -/
@[simp, grind =] lemma t_zero (grid : TimeGrid M) : grid.t 0 = 0 := by simp [t]
/-- Each discrete time step advances by $\tau_k$: $t_{k+1} = t_k + \tau_k$. -/
@[simp, grind =] lemma t_succ (grid : TimeGrid M) (k : Fin M) : grid.t k.succ = grid.t k.castSucc +
    grid.τ k := by
  simp only [t, Fin.val_succ, Fin.val_castSucc]
  have hsplit : ∀ j : Fin M, (if (j : ℕ) < (k : ℕ) + 1 then grid.τ j else 0) = (if (j : ℕ) < (k : ℕ)
    then grid.τ j else 0) + (if j = k then grid.τ j else 0) := by
    intro j
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, Fin.ne_of_lt hlt]
    · have hj : j = k := Fin.ext heq; subst hj; simp
    · have h1 : ¬ ((j : ℕ) < (k : ℕ) + 1) := by omega
      have h0 : ¬ ((j : ℕ) < (k : ℕ)) := by omega
      simp [h1, h0, Fin.ne_of_gt hgt]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- Consecutive discrete times satisfy $t_k < t_{k+1}$. -/
lemma t_castSucc_lt_t_succ (grid : TimeGrid M) (k : Fin M) : grid.t k.castSucc < grid.t k.succ := by
  rw [grid.t_succ]; linarith [grid.τ_pos k]
/-- The discrete time sequence $k \mapsto t_k$ is strictly increasing. -/
lemma strictMono_t (grid : TimeGrid M) : StrictMono grid.t := by
  intro a b hab; simp only [t]
  have hle : ∀ j : Fin M, (if (j : ℕ) < (a : ℕ) then grid.τ j else 0) ≤ (if (j : ℕ) < (b : ℕ) then
    grid.τ j else 0) := by
    intro j
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_trans h1 hab) h2
    · exact (grid.τ_pos j).le
    · exact le_rfl
  let aFin : Fin M := ⟨a.1, lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)⟩
  have hlt : (if (aFin : ℕ) < (a : ℕ) then grid.τ aFin else 0) < (if (aFin : ℕ) < (b : ℕ) then
    grid.τ aFin else 0) := by
    have ha : ¬ ((aFin : ℕ) < (a : ℕ)) := lt_irrefl _; have hb : (aFin : ℕ) < (b : ℕ) := hab
    simp [ha, hb, grid.τ_pos aFin]
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨aFin, Finset.mem_univ aFin, hlt⟩
end TimeGrid
/-! ### Function spaces and weak divergence -/
/-- Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Restricted Lebesgue measure on $\Omega \subseteq \mathbb{R}^d$. -/
abbrev domainMeasure {d : ℕ} (Ω : Opens (Euc d)) : Measure (Euc d) :=
  volume.restrict (Ω : Set (Euc d))
/-- The scalar Lebesgue space $L^2(\Omega)$ on $\Omega \subseteq \mathbb{R}^d$. -/
abbrev L2Scalar (d : ℕ) (Ω : Opens (Euc d)) := MeasureTheory.Lp ℝ 2 (domainMeasure Ω)
/-- The vector-valued Lebesgue space $[L^2(\Omega)]^d$ on $\Omega \subseteq \mathbb{R}^d$. -/
abbrev L2Vec (d : ℕ) (Ω : Opens (Euc d)) := MeasureTheory.Lp (Euc d) 2 (domainMeasure Ω)

/-- The zero-trace Sobolev space $H_0^1(\Omega) = W_0^{1,2}(\Omega)$. -/
@[ext]
structure H01 (d : ℕ) (Ω : Opens (Euc d)) where
  /-- Underlying element of `TauCeti.W1p0 volume Ω 2`. -/
  toW1p0 : TauCeti.W1p0 volume Ω 2

section H01Instances
variable {d : ℕ} {Ω : Opens (Euc d)}

private def w1p0GradL : TauCeti.W1p0 volume Ω 2 →L[ℝ] L2Vec d Ω :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private def h01InnerFn (u v : H01 d Ω) : ℝ :=
  ⟪TauCeti.W1p0.valueL u.toW1p0, TauCeti.W1p0.valueL v.toW1p0⟫_ℝ +
    ⟪w1p0GradL u.toW1p0, w1p0GradL v.toW1p0⟫_ℝ

private lemma h01InnerFn_conj_symm (x y : H01 d Ω) :
    starRingEnd ℝ (h01InnerFn y x) = h01InnerFn x y := by
  dsimp [h01InnerFn]; rw [starRingEnd_apply, star_trivial]
  exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)

private lemma h01InnerFn_nonneg (u : H01 d Ω) : 0 ≤ RCLike.re (h01InnerFn u u) := by
  dsimp [h01InnerFn, RCLike.re]; exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

private lemma h01InnerFn_definite (u : H01 d Ω) (hu : h01InnerFn u u = 0) : u = ⟨0⟩ := by
  dsimp [h01InnerFn] at hu
  have h1 : ‖TauCeti.W1p0.valueL u.toW1p0‖ ^ 2 = 0 := by
    have ha : ⟪TauCeti.W1p0.valueL u.toW1p0, TauCeti.W1p0.valueL u.toW1p0⟫_ℝ =
        ‖TauCeti.W1p0.valueL u.toW1p0‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hb : ⟪w1p0GradL u.toW1p0, w1p0GradL u.toW1p0⟫_ℝ =
        ‖w1p0GradL u.toW1p0‖ ^ 2 := real_inner_self_eq_norm_sq _
    have ha0 : 0 ≤ ‖TauCeti.W1p0.valueL u.toW1p0‖ ^ 2 := sq_nonneg _
    have hb0 : 0 ≤ ‖w1p0GradL u.toW1p0‖ ^ 2 := sq_nonneg _
    linarith
  have h2 : TauCeti.W1p0.valueL u.toW1p0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  rw [TauCeti.W1p0.valueL_apply] at h2
  have hz : TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p0.valueL_apply, map_zero]
  exact H01.ext (Subtype.ext (TauCeti.W1p.ext_value (h2.trans hz.symm)))

private lemma h01InnerFn_add_left (x y z : H01 d Ω) :
    h01InnerFn ⟨x.toW1p0 + y.toW1p0⟩ z = h01InnerFn x z + h01InnerFn y z := by
  have hv := congrArg (⟪·, TauCeti.W1p0.valueL z.toW1p0⟫_ℝ)
    (TauCeti.W1p0.valueL.map_add x.toW1p0 y.toW1p0)
  have hg := congrArg (⟪·, w1p0GradL z.toW1p0⟫_ℝ) (w1p0GradL.map_add x.toW1p0 y.toW1p0)
  dsimp [h01InnerFn]
  have h1 := hv.trans (inner_add_left _ _ _); have h2 := hg.trans (inner_add_left _ _ _)
  linarith

private lemma l2Scalar_inner_smul_left (f g : L2Scalar d Ω) (r : ℝ) :
    ⟪r • f, g⟫_ℝ = r * ⟪f, g⟫_ℝ := inner_smul_left f g r

private lemma l2Vec_inner_smul_left (f g : L2Vec d Ω) (r : ℝ) :
    ⟪r • f, g⟫_ℝ = r * ⟪f, g⟫_ℝ := inner_smul_left f g r

private lemma h01InnerFn_smul_left (x y : H01 d Ω) (r : ℝ) :
    h01InnerFn ⟨r • x.toW1p0⟩ y = starRingEnd ℝ r * h01InnerFn x y :=
  (congrArg₂ (· + ·)
    ((congrArg (⟪·, TauCeti.W1p0.valueL y.toW1p0⟫_ℝ)
      (TauCeti.W1p0.valueL.map_smul r x.toW1p0)).trans (l2Scalar_inner_smul_left _ _ r))
    ((congrArg (⟪·, w1p0GradL y.toW1p0⟫_ℝ)
      (w1p0GradL.map_smul r x.toW1p0)).trans (l2Vec_inner_smul_left _ _ r))).trans
    ((mul_add r _ _).symm.trans
      (congrArg (· * h01InnerFn x y) (by simp only [starRingEnd_apply, star_trivial])))

section LocalH01Core
/-- Additive commutative group operations on `H01 d Ω` lifted from `TauCeti.W1p0 volume Ω 2`. -/
@[instance_reducible] def H01.addCommGroup : AddCommGroup (H01 d Ω) where
  add u v := ⟨u.toW1p0 + v.toW1p0⟩; zero := ⟨0⟩; neg u := ⟨-u.toW1p0⟩
  sub u v := ⟨u.toW1p0 - v.toW1p0⟩; nsmul n u := ⟨n • u.toW1p0⟩; zsmul n u := ⟨n • u.toW1p0⟩
  add_assoc _ _ _ := H01.ext (add_assoc _ _ _); zero_add _ := H01.ext (zero_add _)
  add_zero _ := H01.ext (add_zero _); neg_add_cancel _ := H01.ext (neg_add_cancel _)
  add_comm _ _ := H01.ext (add_comm _ _); sub_eq_add_neg _ _ := H01.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := H01.ext (zero_nsmul _); nsmul_succ _ _ := H01.ext (succ_nsmul _ _)
  zsmul_zero' _ := H01.ext (zero_zsmul _); zsmul_succ' _ _ := H01.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := H01.ext (SubNegMonoid.zsmul_neg' _ _)
attribute [local instance] H01.addCommGroup

/-- Real scalar-module structure on `H01 d Ω` lifted from `TauCeti.W1p0 volume Ω 2`. -/
@[instance_reducible] def H01.module : Module ℝ (H01 d Ω) where
  smul r u := ⟨r • u.toW1p0⟩; one_smul _ := H01.ext (one_smul ℝ _)
  mul_smul _ _ _ := H01.ext (mul_smul _ _ _); smul_zero _ := H01.ext (smul_zero _)
  smul_add _ _ _ := H01.ext (smul_add _ _ _); add_smul _ _ _ := H01.ext (add_smul _ _ _)
  zero_smul _ := H01.ext (zero_smul ℝ _)
attribute [local instance] H01.module

/-- Inner-product core on `H01 d Ω` transferred from `TauCeti.W1p0 volume Ω 2`. -/
@[instance_reducible] def H01.core : InnerProductSpace.Core ℝ (H01 d Ω) where
  inner u v := h01InnerFn u v; conj_inner_symm := h01InnerFn_conj_symm
  re_inner_nonneg := h01InnerFn_nonneg; definite := h01InnerFn_definite
  add_left := h01InnerFn_add_left; smul_left := h01InnerFn_smul_left

instance instNormedAddCommGroupH01 : NormedAddCommGroup (H01 d Ω) :=
  (H01.core (d := d) (Ω := Ω)).toNormedAddCommGroup
instance instInnerProductSpaceH01 : InnerProductSpace ℝ (H01 d Ω) :=
  InnerProductSpace.ofCore (H01.core (d := d) (Ω := Ω)).toCore
end LocalH01Core

@[simp] lemma toW1p0_zero : (0 : H01 d Ω).toW1p0 = 0 := by rfl
@[simp] lemma toW1p0_add (u v : H01 d Ω) : (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := by rfl
@[simp] lemma toW1p0_neg (u : H01 d Ω) : (-u).toW1p0 = -u.toW1p0 := by rfl
@[simp] lemma toW1p0_sub (u v : H01 d Ω) : (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := by rfl
@[simp] lemma toW1p0_smul (r : ℝ) (u : H01 d Ω) : (r • u).toW1p0 = r • u.toW1p0 := by rfl

lemma norm_h01_eq_toW1p0 (u : H01 d Ω) : ‖u‖ = ‖u.toW1p0‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.toW1p0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u]; change h01InnerFn u u = ‖u.toW1p0‖ ^ 2
    dsimp [h01InnerFn, w1p0GradL]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, TauCeti.W1p0.valueL_apply]
    simp only [TauCeti.W1p.gradientL_apply]
    exact (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _).symm
  nlinarith [norm_nonneg u, norm_nonneg u.toW1p0]

/-- Canonical linear isometry from `H01 d Ω` onto `TauCeti.W1p0 volume Ω 2`. -/
def h01ToW1p0Isometry : H01 d Ω →ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2 where
  toFun := H01.toW1p0
  map_add' _ _ := rfl; map_smul' _ _ := by rw [RingHom.id_apply]; rfl
  norm_map' u := (norm_h01_eq_toW1p0 u).symm

/-- Canonical continuous linear equivalence map `H01 d Ω →L[ℝ] TauCeti.W1p0 volume Ω 2`. -/
def h01ToW1p0L : H01 d Ω →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  (h01ToW1p0Isometry (d := d) (Ω := Ω)).toContinuousLinearMap

@[simp] lemma h01ToW1p0L_apply (u : H01 d Ω) : h01ToW1p0L u = u.toW1p0 := by rfl

instance instCompleteSpaceH01 : CompleteSpace (H01 d Ω) := by
  have hisom : Isometry (h01ToW1p0Isometry (d := d) (Ω := Ω)) :=
    (h01ToW1p0Isometry (d := d) (Ω := Ω)).isometry
  refine hisom.isUniformInducing.completeSpace ?_
  rw [show Set.range (h01ToW1p0Isometry (d := d) (Ω := Ω)) = Set.univ from
    Set.range_eq_univ.mpr fun y => ⟨⟨y⟩, rfl⟩]
  exact completeSpace_iff_isComplete_univ.mp inferInstance
end H01Instances

/-- The dual space $H^{-1}(\Omega) := (H_0^1(\Omega))^*$. -/
abbrev HMinus1 (d : ℕ) (Ω : Opens (Euc d)) := StrongDual ℝ (H01 d Ω)
variable {d : ℕ} {Ω : Opens (Euc d)}
/-- The continuous linear value projection $H_0^1(\Omega) \to L^2(\Omega)$. -/
def h01ValueL : H01 d Ω →L[ℝ] L2Scalar d Ω := TauCeti.W1p0.valueL.comp h01ToW1p0L
/-- Applying `h01ValueL` extracts the $L^2(\Omega)$ value component of the Sobolev jet. -/
@[simp] lemma h01ValueL_apply (u : H01 d Ω) :
    h01ValueL u = TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω 2) :=
  TauCeti.W1p0.valueL_apply u.toW1p0
/-- Compactness of `h01ValueL` on bounded open sets $\Omega$. -/
lemma isCompactOperator_h01ValueL (hΩ : IsBounded (Ω : Set (Euc d))) :
    IsCompactOperator (h01ValueL (d := d) (Ω := Ω) : H01 d Ω →ₗ[ℝ] L2Scalar d Ω) :=
  (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
    (by norm_num) hΩ).comp_clm h01ToW1p0L
/-- The continuous linear weak-gradient projection $H_0^1(\Omega) \to L^2(\Omega; \mathbb{R}^d)$. -/
def h01GradL : H01 d Ω →L[ℝ] L2Vec d Ω := w1p0GradL.comp h01ToW1p0L
/-- Applying `h01GradL` extracts the $L^2(\Omega; \mathbb{R}^d)$ weak-gradient component. -/
@[simp] lemma h01GradL_apply (u : H01 d Ω) :
    h01GradL u = TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω 2) := by
  simp [h01GradL, w1p0GradL]
/-- The squared graph norm on $H_0^1(\Omega)$ equals the sum of squared value and gradient norms. -/
lemma norm_h01_sq_eq (u : H01 d Ω) : ‖u‖ ^ 2 = ‖h01ValueL u‖ ^ 2 + ‖h01GradL u‖ ^ 2 := by
  rw [norm_h01_eq_toW1p0, h01ValueL_apply, h01GradL_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (u.toW1p0 : TauCeti.W1p volume Ω 2)
/-- The $L^2(\Omega)$ value norm is bounded by the $H_0^1(\Omega)$ norm. -/
lemma norm_h01ValueL_le (u : H01 d Ω) : ‖h01ValueL u‖ ≤ ‖u‖ := by
  rw [h01ValueL_apply, norm_h01_eq_toW1p0]
  exact TauCeti.W1p.norm_value_le (u.toW1p0 : TauCeti.W1p volume Ω 2)
/-- The $L^2(\Omega; \mathbb{R}^d)$ weak-gradient norm is bounded by the $H_0^1(\Omega)$ norm. -/
lemma norm_h01GradL_le (u : H01 d Ω) : ‖h01GradL u‖ ≤ ‖u‖ := by
  rw [h01GradL_apply, norm_h01_eq_toW1p0]
  exact TauCeti.W1p.norm_gradient_le (u.toW1p0 : TauCeti.W1p volume Ω 2)
/-- Two elements of $H_0^1(\Omega)$ with equal $L^2(\Omega)$ value projections are equal. -/
lemma h01ValueL_injective : Function.Injective (h01ValueL (d := d) (Ω := Ω)) := fun _ _ huv => by
  rw [h01ValueL_apply, h01ValueL_apply] at huv
  exact H01.ext (Subtype.ext (TauCeti.W1p.ext_value huv))
/-- Canonical embedding of a test function $\varphi \in \mathcal{D}(\Omega)$ into $H_0^1$. -/
def h01OfTestFunction (φ : 𝓓(Ω, ℝ)) : H01 d Ω :=
  ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩⟩
/-- Underlying `W1p0` element of `h01OfTestFunction φ`. -/
@[simp] lemma toW1p0_h01OfTestFunction (φ : 𝓓(Ω, ℝ)) :
    (h01OfTestFunction φ).toW1p0 =
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by rfl
/-- Almost-everywhere evaluation of `h01ValueL (h01OfTestFunction φ)` on $\Omega$. -/
theorem h01ValueL_h01OfTestFunction_ae (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂domainMeasure Ω, h01ValueL (h01OfTestFunction φ) x = φ x := by
  rw [h01ValueL_apply]; dsimp only [h01OfTestFunction]; rw [TauCeti.W1p.value_ofTestFunctionₗ]
  exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
/-- A test function $\varphi \in \mathcal{D}(\Omega)$ nonzero at a point embeds to a nonzero
element of $H_0^1(\Omega)$. -/
lemma h01OfTestFunction_ne_zero {φ : 𝓓(Ω, ℝ)} {x₀ : Euc d} (hx₀ : (φ : Euc d → ℝ) x₀ ≠ 0) :
    h01OfTestFunction φ ≠ 0 := fun hw0 => by
  have hval0 : TauCeti.W1p.value ((h01OfTestFunction φ).toW1p0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← h01ValueL_apply, hw0, map_zero]
  dsimp only [h01OfTestFunction] at hval0; rw [TauCeti.W1p.value_ofTestFunctionₗ] at hval0
  have hzeroTest : TauCeti.testFunctionLp (mu := volume) (Omega := Ω) 2 (0 : 𝓓(Ω, ℝ)) = 0 :=
    Lp.ext (Filter.EventuallyEq.trans
      (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)))
      (Lp.coeFn_zero ℝ 2 (domainMeasure Ω)).symm)
  have hphi : φ = 0 := TauCeti.testFunctionLp_injective 2 (hval0.trans hzeroTest.symm)
  exact hx₀ (by simpa using congrArg (fun q : 𝓓(Ω, ℝ) => q x₀) hphi)
/-- The non-negative cone $L_+^p(\Omega) := \{u \in L^p(\Omega) \mid u \ge 0 \text{ a.e.}\}$. -/
def LpNonneg (Ω : Opens (Euc d)) (p : ℝ≥0∞) : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)) :=
  {u | ∀ᵐ x ∂domainMeasure Ω, 0 ≤ u x}
/-- Membership characterization for `LpNonneg`. -/
@[simp, grind =] lemma mem_LpNonneg_iff {p : ℝ≥0∞} {u : MeasureTheory.Lp ℝ p (domainMeasure Ω)} :
    u ∈ LpNonneg Ω p ↔ ∀ᵐ x ∂domainMeasure Ω, 0 ≤ u x := by rfl
/-- The non-negative cone $H_{0,+}^1(\Omega) := H_0^1(\Omega) \cap L_+^2(\Omega)$. -/
def H01Nonneg (d : ℕ) (Ω : Opens (Euc d)) : Set (H01 d Ω) :=
  {u | ∀ᵐ x ∂domainMeasure Ω, 0 ≤ h01ValueL u x}
/-- Definitional unfolding of `H01Nonneg`. -/
lemma H01Nonneg_def (d : ℕ) (Ω : Opens (Euc d)) :
    H01Nonneg d Ω = {u : H01 d Ω | ∀ᵐ x ∂domainMeasure Ω, 0 ≤ h01ValueL u x} := by rfl
/-- Membership characterization for `H01Nonneg`. -/
@[simp, grind =] lemma mem_H01Nonneg_iff {u : H01 d Ω} :
    u ∈ H01Nonneg d Ω ↔ ∀ᵐ x ∂domainMeasure Ω, 0 ≤ h01ValueL u x := by rfl
/-- The zero function belongs to $H_{0,+}^1(\Omega)$. -/
lemma zero_mem_H01Nonneg : (0 : H01 d Ω) ∈ H01Nonneg d Ω := by
  rw [mem_H01Nonneg_iff, map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hx; rw [hx, Pi.zero_apply]
/-- The cone $H_{0,+}^1(\Omega)$ is closed under addition. -/
lemma add_mem_H01Nonneg {u v : H01 d Ω} (hu : u ∈ H01Nonneg d Ω) (hv : v ∈ H01Nonneg d Ω) :
    u + v ∈ H01Nonneg d Ω := by
  rw [mem_H01Nonneg_iff, map_add]
  filter_upwards [Lp.coeFn_add (h01ValueL u) (h01ValueL v), hu, hv] with x hadd hux hvx
  rw [hadd, Pi.add_apply]; linarith
/-- The cone $H_{0,+}^1(\Omega)$ is closed under non-negative scalar multiplication. -/
lemma smul_mem_H01Nonneg {c : ℝ} (hc : 0 ≤ c) {u : H01 d Ω} (hu : u ∈ H01Nonneg d Ω) :
    c • u ∈ H01Nonneg d Ω := by
  rw [mem_H01Nonneg_iff, map_smul]
  filter_upwards [Lp.coeFn_smul c (h01ValueL u), hu] with x hsmul hux
  rw [hsmul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hux
/-- Weak-divergence Hilbert space $\mathbf{H}(\mathrm{div}, \Omega)$ on
$\Omega \subseteq \mathbb{R}^d$. -/
abbrev HDiv (d : ℕ) (Ω : Opens (Euc d)) := SobolevDiv.HDiv volume Ω
/-- The `L²` vector field of the zero element of `HDiv` vanishes. -/
lemma hDiv_field_zero : SobolevDiv.HDiv.field (0 : HDiv d Ω) = 0 :=
  map_zero SobolevDiv.HDiv.fieldL
/-- The `L²` weak divergence of the zero element of `HDiv` vanishes. -/
lemma hDiv_div_zero : SobolevDiv.HDiv.div (0 : HDiv d Ω) = 0 :=
  map_zero SobolevDiv.HDiv.divL
/-- $L^2(\Omega)$ inner-product form of integration by parts for
$\mathbf{H}(\mathrm{div}, \Omega)$ against $H_0^1(\Omega)$. -/
theorem hDiv_inner_grad_add_inner_value_eq_zero (σ : HDiv d Ω) (v : H01 d Ω) :
    ⟪SobolevDiv.HDiv.field σ, h01GradL v⟫_ℝ + ⟪SobolevDiv.HDiv.div σ, h01ValueL v⟫_ℝ = 0 := by
  rw [h01GradL_apply, h01ValueL_apply, ← TauCeti.W1p0.valueL_apply]
  exact SobolevDiv.HDiv.green_w1p0 σ v.toW1p0
/-- Integration by parts for $\mathbf{H}(\mathrm{div}, \Omega)$ against $H_0^1(\Omega)$. -/
theorem hDiv_integral_inner_grad_add_mul_value_eq_zero (σ : HDiv d Ω) (v : H01 d Ω) :
    ∫ x, ⟪SobolevDiv.HDiv.field σ x, h01GradL v x⟫_ℝ ∂(domainMeasure Ω) +
      ∫ x, SobolevDiv.HDiv.div σ x * h01ValueL v x ∂(domainMeasure Ω) = 0 := by
  rw [h01GradL_apply, h01ValueL_apply, SobolevDiv.HDiv.setIntegral_green_w1p0 σ v.toW1p0,
    neg_add_cancel]
/-! ### Step coefficients and energy space $X_k$ -/
lemma inner_matVec_eq_matrixBilinearForm (A : Matrix (Fin d) (Fin d) ℝ) (ξ η : Euc d) : ⟪matVec A ξ,
    η⟫_ℝ = TauCeti.PDE.matrixBilinearForm A η ξ := by
  rw [inner_matVec_eq_dotProduct, TauCeti.PDE.matrixBilinearForm_apply]
/-- **Single-step coefficient assumptions**. -/
structure StepCoeff (d : ℕ) (Ω : Opens (Euc d)) where
  /-- Time step increment $\tau_k > 0$. -/ τ : ℝ
  /-- Strict positivity $\tau_k > 0$. -/ τ_pos : 0 < τ
  /-- Intrinsic growth rate coefficient $r^k \in L^\infty(\Omega)$. -/ r : Euc d → ℝ
  /-- Local feedback coefficient $b^k \in L^\infty(\Omega)$. -/ b : Euc d → ℝ
  /-- Nonlocal interaction kernel $\alpha^k \in L^\infty(\Omega \times \Omega)$. -/
  α : Euc d × Euc d → ℝ
  /-- Symmetric positive-definite diffusion tensor $g^k \in [L^\infty(\Omega)]^{d \times d}$. -/
  g : Euc d → Matrix (Fin d) (Fin d) ℝ
  /-- Source functional $f^k \in H^{-1}(\Omega)$. -/ f : HMinus1 d Ω
  /-- Quadratic $L^2(\Omega)$ form bound constant $R_k > 0$ for $r^k$. -/ R : ℝ
  /-- Positivity $R_k > 0$. -/ R_pos : 0 < R
  /-- Pointwise $L^\infty(\Omega)$ bound $R_{\max}^k \ge 0$ for $r^k$. -/ R_max : ℝ
  /-- Non-negativity $R_{\max}^k \ge 0$. -/ R_max_nonneg : 0 ≤ R_max
  /-- Pointwise $L^\infty(\Omega)$ bound $B_{\max}^k \ge 0$ for $b^k$. -/ B_max : ℝ
  /-- Non-negativity $B_{\max}^k \ge 0$. -/ B_max_nonneg : 0 ≤ B_max
  /-- Pointwise $L^\infty(\Omega \times \Omega)$ bound $\alpha_{\max}^k \ge 0$ for $\alpha^k$. -/
  α_max : ℝ
  /-- Non-negativity $\alpha_{\max}^k \ge 0$. -/ α_max_nonneg : 0 ≤ α_max
  /-- Lower ellipticity constant $G_k > 0$ for $g^k$. -/ G : ℝ
  /-- Positivity $G_k > 0$. -/ G_pos : 0 < G
  /-- Upper boundedness constant $G_{\max}^k \ge G_k$ for $g^k$. -/ G_max : ℝ
  /-- Ordering $G_k \le G_{\max}^k$. -/ G_le_G_max : G ≤ G_max
  /-- Measurability of $r^k$ on $\Omega$. -/ r_measurable : AEStronglyMeasurable r (domainMeasure Ω)
  /-- Uniform bound $|r^k(x)| \le R_{\max}^k$ on $\Omega$. -/
  r_bound : ∀ x ∈ (Ω : Set (Euc d)), |r x| ≤ R_max
  /-- Quadratic $L^2(\Omega)$ bound $|(r^k u, u)| \le R_k \|u\|^2$ for all $u \in L^2(\Omega)$. -/
  r_l2_bound : ∀ u : L2Scalar d Ω, |∫ x, r x * (u x * u x) ∂(domainMeasure Ω)| ≤ R * ‖u‖ ^ 2
  /-- Measurability of $b^k$ on $\Omega$. -/ b_measurable : AEStronglyMeasurable b (domainMeasure Ω)
  /-- Uniform bound $|b^k(x)| \le B_{\max}^k$ on $\Omega$. -/
  b_bound : ∀ x ∈ (Ω : Set (Euc d)), |b x| ≤ B_max
  /-- Measurability of $\alpha^k$ on $\Omega \times \Omega$. -/
  α_measurable : AEStronglyMeasurable α ((domainMeasure Ω).prod (domainMeasure Ω))
  /-- Uniform bound $|\alpha^k(x, y)| \le \alpha_{\max}^k$ on $\Omega \times \Omega$. -/
  α_bound : ∀ p ∈ (Ω : Set (Euc d)) ×ˢ (Ω : Set (Euc d)), |α p| ≤ α_max
  /-- Time-step smallness condition $\gamma_k := 1 - \tau_k R_k > 0$. -/ γ_pos : 0 < 1 - τ * R
  /-- Measurability of $g^k$ on $\Omega$. -/ g_measurable : AEStronglyMeasurable g (domainMeasure Ω)
  /-- Symmetry of $g^k(x)$ on $\Omega$. -/ g_symm : ∀ x ∈ (Ω : Set (Euc d)), (g x).IsSymm
  /-- Uniform ellipticity $\langle g^k(x) \zeta, \zeta \rangle \ge G_k |\zeta|^2$ on $\Omega$. -/
  g_elliptic : ∀ x ∈ (Ω : Set (Euc d)), ∀ ζ : Euc d, G * ‖ζ‖ ^ 2 ≤ ζ ⬝ᵥ ((g x).mulVec ζ)
  /-- Uniform upper bound $|\langle g^k(x) \zeta, \eta \rangle| \le G_{\max}^k |\eta| |\zeta|$. -/
  g_upper : ∀ x ∈ (Ω : Set (Euc d)), ∀ η ζ : Euc d, |η ⬝ᵥ ((g x).mulVec ζ)| ≤ G_max * ‖η‖ * ‖ζ‖
/-- Multi-step coefficient and initial-condition package for the time-discrete PLM over $M$. -/
structure TimeDiscreteCoeffData (d M : ℕ) (Ω : Opens (Euc d)) where
  /-- The underlying discrete time grid. -/ grid : TimeGrid M
  /-- Step-$k$ coefficient package for each $k \in \{0, \dots, M - 1\}$. -/
  step : Fin M → StepCoeff d Ω
  /-- Compatibility of the step-$k$ increment with the time grid. -/
  step_τ : ∀ k : Fin M, (step k).τ = grid.τ k
  /-- Initial population distribution $n^0 \in H_{0,+}^1(\Omega)$. -/ n0 : H01 d Ω
  /-- Non-negativity of the initial condition $n^0 \in H_{0,+}^1(\Omega)$. -/
  n0_nonneg : n0 ∈ H01Nonneg d Ω
namespace StepCoeff
/-- The coercivity factor $\gamma_k := 1 - \tau_k R_k > 0$. -/
def γ (c : StepCoeff d Ω) : ℝ := 1 - c.τ * c.R
/-- Definitional unfolding of `StepCoeff.γ`. -/
lemma γ_def (c : StepCoeff d Ω) : c.γ = 1 - c.τ * c.R := by rfl
/-- Strict positivity $\gamma_k > 0$. -/
lemma γ_pos' (c : StepCoeff d Ω) : 0 < c.γ := c.γ_pos
/-- Upper constant $G_{\max}^k > 0$. -/
lemma G_max_pos (c : StepCoeff d Ω) : 0 < c.G_max := lt_of_lt_of_le c.G_pos c.G_le_G_max
/-- Essential boundedness of the principal diffusion energy integrand $(g^k, 0, 0)$. -/
lemma memLp_principal (c : StepCoeff d Ω) :
    MemLp (fun x => TauCeti.PDE.energyIntegrand (c.g x) 0 0) ⊤
      (domainMeasure Ω) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := c.G_max) (beta := 0) (gamma := 0)
    c.G_max_pos.le c.g_measurable aestronglyMeasurable_const aestronglyMeasurable_const
    c.g_upper (fun _ _ => by simp) (fun _ _ => by simp)
/-- Essential boundedness of the unit mass energy integrand $(0, 0, 1)$. -/
lemma memLp_unitMass :
    MemLp (fun _ : Euc d =>
      TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) 0 (1 : ℝ)) ⊤
      (domainMeasure Ω) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 0) (beta := 0) (gamma := 1)
    le_rfl aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
/-- Essential boundedness of the growth-rate mass energy integrand $(0, 0, r^k)$. -/
lemma memLp_rMass (c : StepCoeff d Ω) :
    MemLp (fun x => TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) 0 (c.r x)) ⊤
      (domainMeasure Ω) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 0) (beta := 0) (gamma := c.R_max)
    le_rfl aestronglyMeasurable_const aestronglyMeasurable_const c.r_measurable
    (fun _ _ _ _ => by simp) (fun _ _ => by simp)
    (fun x hx => by simpa [Real.norm_eq_abs] using c.r_bound x hx)
/-- Essential boundedness of the reaction mass energy integrand $(0, 0, 1 - \tau_k r^k)$. -/
lemma memLp_reactionMass (c : StepCoeff d Ω) : MemLp (fun x => TauCeti.PDE.energyIntegrand (0 :
    Matrix (Fin d) (Fin d) ℝ) 0 (1 - c.τ * c.r x)) ⊤ (domainMeasure Ω) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds
    (Lam := 0) (beta := 0) (gamma := 1 + c.τ * c.R_max)
    le_rfl aestronglyMeasurable_const aestronglyMeasurable_const
    (aestronglyMeasurable_const.sub (c.r_measurable.const_mul c.τ))
    (fun _ _ _ _ => by simp) (fun _ _ => by simp) fun x hx => ?_
  rw [Real.norm_eq_abs]; have hr := c.r_bound x hx; have hτ : 0 ≤ c.τ := c.τ_pos.le
  calc |1 - c.τ * c.r x| ≤ |(1 : ℝ)| + |c.τ * c.r x| := abs_sub _ _
    _ = 1 + c.τ * |c.r x| := by rw [abs_one, abs_mul, abs_of_nonneg hτ]
    _ ≤ 1 + c.τ * c.R_max := by gcongr
end StepCoeff
/-- The step-$k$ energy inner product
$(u, v)_k := ((1 - \tau_k r^k) u, v) + \tau_k (g^k \nabla u, \nabla v)$. -/
def energyInner (c : StepCoeff d Ω) (u v : H01 d Ω) : ℝ := ∫ x, (1 - c.τ * c.r x) * (h01ValueL u x *
    h01ValueL v x) ∂(domainMeasure Ω) + c.τ * ∫ x, ⟪matVec (c.g x) (h01GradL u x), h01GradL v x⟫_ℝ
    ∂(domainMeasure Ω)
/-- Definitional unfolding of `energyInner`. -/
lemma energyInner_def (c : StepCoeff d Ω) (u v : H01 d Ω) : energyInner c u v =
    ∫ x, (1 - c.τ * c.r x) * (h01ValueL u x * h01ValueL v x) ∂(domainMeasure Ω) +
      c.τ * ∫ x, ⟪matVec (c.g x) (h01GradL u x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω) := by rfl
/-- Lift an $L^\infty$ jet-field energy form on `TauCeti.W1p0` to `H01 d Ω`. -/
def wrapEnergyForm {a : Euc d → Matrix (Fin d) (Fin d) ℝ} {b : Euc d → Euc d}
    {c : Euc d → ℝ}
    (h : MemLp (fun x => TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤ (domainMeasure Ω)) :
    H01 d Ω →L[ℝ] H01 d Ω →L[ℝ] ℝ :=
  (((TauCeti.PDE.energyFormH1L0 h).comp h01ToW1p0L).flip.comp h01ToW1p0L).flip
/-- Evaluation of `wrapEnergyForm` via `TauCeti.PDE.energyFormH1L0` on `.toW1p0`. -/
lemma wrapEnergyForm_apply {a : Euc d → Matrix (Fin d) (Fin d) ℝ} {b : Euc d → Euc d}
    {c : Euc d → ℝ}
    (h : MemLp (fun x => TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤ (domainMeasure Ω))
    (u v : H01 d Ω) :
    wrapEnergyForm h u v = TauCeti.PDE.energyFormH1L0 h u.toW1p0 v.toW1p0 := by rfl
/-- The step-$k$ energy inner product bundled as a continuous bilinear map on $H_0^1(\Omega)$. -/
def energyBilinForm (c : StepCoeff d Ω) : H01 d Ω →L[ℝ] H01 d Ω →L[ℝ] ℝ :=
  wrapEnergyForm c.memLp_reactionMass + c.τ • wrapEnergyForm c.memLp_principal
/-- Evaluating `energyBilinForm` at $(u, v)$ yields `energyInner c u v`. -/
@[simp, grind =] lemma energyBilinForm_apply (c : StepCoeff d Ω) (u v : H01 d Ω) :
    energyBilinForm c u v = energyInner c u v := by
  dsimp only [energyBilinForm, energyInner]
  simp only [add_apply, smul_apply, smul_eq_mul, wrapEnergyForm_apply,
    TauCeti.PDE.energyFormH1L0_apply, h01ValueL_apply, h01GradL_apply]
  congr 1
  · rw [TauCeti.PDE.energyFormH1_def]; exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.massForm_apply, mul_assoc])
  · congr 1; rw [TauCeti.PDE.energyFormH1_def]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [TauCeti.PDE.energyIntegrand_apply])
/-- Additivity of `energyInner` in its first argument. -/
lemma energyInner_add_left (c : StepCoeff d Ω) (u₁ u₂ v : H01 d Ω) :
    energyInner c (u₁ + u₂) v = energyInner c u₁ v + energyInner c u₂ v := by
  simp only [← energyBilinForm_apply, map_add, add_apply]
/-- Additivity of `energyInner` in its second argument. -/
lemma energyInner_add_right (c : StepCoeff d Ω) (u v₁ v₂ : H01 d Ω) : energyInner c u (v₁ + v₂) =
    energyInner c u v₁ + energyInner c u v₂ := by simp only [← energyBilinForm_apply, map_add]
/-- Scalar homogeneity of `energyInner` in its first argument. -/
lemma energyInner_smul_left (c : StepCoeff d Ω) (a : ℝ) (u v : H01 d Ω) :
    energyInner c (a • u) v = a * energyInner c u v := by
  simp only [← energyBilinForm_apply, map_smul, smul_apply, smul_eq_mul]
/-- Scalar homogeneity of `energyInner` in its second argument. -/
lemma energyInner_smul_right (c : StepCoeff d Ω) (a : ℝ) (u v : H01 d Ω) : energyInner c u (a • v) =
    a * energyInner c u v := by simp only [← energyBilinForm_apply, map_smul, smul_eq_mul]
/-- Subtractivity of `energyInner` in its first argument. -/
lemma energyInner_sub_left (c : StepCoeff d Ω) (u₁ u₂ v : H01 d Ω) :
    energyInner c (u₁ - u₂) v = energyInner c u₁ v - energyInner c u₂ v := by
  simp only [← energyBilinForm_apply, map_sub, sub_apply]
/-- Subtractivity of `energyInner` in its second argument. -/
lemma energyInner_sub_right (c : StepCoeff d Ω) (u v₁ v₂ : H01 d Ω) : energyInner c u (v₁ - v₂) =
    energyInner c u v₁ - energyInner c u v₂ := by simp only [← energyBilinForm_apply, map_sub]
/-- `energyInner` vanishes when its first argument is zero. -/
@[simp] lemma energyInner_zero_left (c : StepCoeff d Ω) (v : H01 d Ω) : energyInner c 0 v = 0 := by
  simp only [← energyBilinForm_apply, map_zero, zero_apply]
/-- `energyInner` vanishes when its second argument is zero. -/
@[simp] lemma energyInner_zero_right (c : StepCoeff d Ω) (u : H01 d Ω) : energyInner c u 0 = 0 := by
  simp only [← energyBilinForm_apply, map_zero]
/-- Negation in the first argument of `energyInner`. -/
@[simp] lemma energyInner_neg_left (c : StepCoeff d Ω) (u v : H01 d Ω) : energyInner c (-u) v =
    -energyInner c u v := by simp only [← energyBilinForm_apply, map_neg, neg_apply]
/-- Negation in the second argument of `energyInner`. -/
@[simp] lemma energyInner_neg_right (c : StepCoeff d Ω) (u v : H01 d Ω) : energyInner c u (-v) =
    -energyInner c u v := by simp only [← energyBilinForm_apply, map_neg]
/-- Symmetry of the step-$k$ energy inner product: $(u, v)_k = (v, u)_k$. -/
lemma energyInner_comm (c : StepCoeff d Ω) (u v : H01 d Ω) :
    energyInner c u v = energyInner c v u := by
  simp only [← energyBilinForm_apply]; dsimp only [energyBilinForm]
  simp only [add_apply, smul_apply, smul_eq_mul, wrapEnergyForm_apply,
    TauCeti.PDE.energyFormH1L0_apply]
  congr 1
  · exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Ω)
      (Eventually.of_forall fun _ => Matrix.isSymm_zero) _ _
  · congr 1
    exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Ω) ((ae_restrict_mem
      Ω.isOpen.measurableSet).mono fun x hx => c.g_symm x hx) _ _
/-- Decomposition of the reaction mass integral into unit-mass and growth-rate terms. -/
lemma integral_reactionMass_eq (c : StepCoeff d Ω) (u v : H01 d Ω) : ∫ x, (1 - c.τ * c.r x) *
    (h01ValueL u x * h01ValueL v x) ∂(domainMeasure Ω) = ∫ x, h01ValueL u x * h01ValueL v x
    ∂(domainMeasure Ω) - c.τ * ∫ x, c.r x * (h01ValueL u x * h01ValueL v x) ∂(domainMeasure Ω) := by
  let vu : L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω) u
  let vv : L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω) v
  have hint1 : Integrable (fun x => vu x * vv x) (domainMeasure Ω) :=
    (Lp.memLp vu).integrable_mul (Lp.memLp vv)
  have hint2 : Integrable (fun x => c.r x * (vu x * vv x)) (domainMeasure Ω) :=
    hint1.bdd_mul c.r_measurable ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
        simpa [Real.norm_eq_abs] using c.r_bound x hx)
  have hsub := integral_sub hint1 (hint2.const_mul c.τ)
  have hcmul := integral_const_mul (μ := domainMeasure Ω) c.τ (fun x => c.r x * (vu x * vv x))
  have hcongr :
      ∫ x, (1 - c.τ * c.r x) * (vu x * vv x) ∂(domainMeasure Ω) =
        ∫ x, (vu x * vv x - c.τ * (c.r x * (vu x * vv x))) ∂(domainMeasure Ω) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  exact hcongr.trans (hsub.trans (congrArg (_ - ·) hcmul))
/-- Ellipticity lower bound for the diffusion gradient integral. -/
lemma mul_norm_grad_sq_le_integral_inner_matVec (c : StepCoeff d Ω) (v : H01 d Ω) : c.G * ‖h01GradL
    v‖ ^ 2 ≤ ∫ x, ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω) := by
  let gv : L2Vec d Ω := h01GradL (d := d) (Ω := Ω) v
  change c.G * ‖gv‖ ^ 2 ≤ ∫ x, ⟪matVec (c.g x) (gv x), gv x⟫_ℝ ∂(domainMeasure Ω)
  have h1 : ⟪gv, gv⟫_ℝ = ‖gv‖ ^ 2 := real_inner_self_eq_norm_sq gv
  rw [L2.inner_def] at h1
  have hcmul := integral_const_mul (μ := domainMeasure Ω) c.G (fun x => ⟪gv x, gv x⟫_ℝ)
  have hint_low : Integrable (fun x => c.G * ⟪gv x, gv x⟫_ℝ) (domainMeasure Ω) :=
    (L2.integrable_inner (𝕜 := ℝ) gv gv).const_mul c.G
  have hint_high :
      Integrable (fun x => ⟪matVec (c.g x) (gv x), gv x⟫_ℝ) (domainMeasure Ω) :=
    (TauCeti.PDE.integrable_energyIntegrand_jetField c.memLp_principal
      (v.toW1p0 : TauCeti.W1p volume Ω 2) (v.toW1p0 : TauCeti.W1p volume Ω 2)).congr
      (Eventually.of_forall fun x => by simp [gv, TauCeti.PDE.energyIntegrand_apply])
  have hmono : ∫ x, c.G * ⟪gv x, gv x⟫_ℝ ∂(domainMeasure Ω) ≤
      ∫ x, ⟪matVec (c.g x) (gv x), gv x⟫_ℝ ∂(domainMeasure Ω) := by
    refine integral_mono_ae hint_low hint_high ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hpt : ⟪gv x, gv x⟫_ℝ = ‖gv x‖ ^ 2 := real_inner_self_eq_norm_sq (gv x)
    have hdot := inner_matVec_eq_dotProduct (c.g x) (gv x) (gv x); rw [hpt, hdot]
    exact c.g_elliptic x hx (gv x)
  exact (congrArg (c.G * ·) h1.symm).le.trans (hcmul.symm.le.trans hmono)
/-- Coercivity lower bound for the step-$k$ energy inner product in terms of value and gradient. -/
theorem coercivity_energyInner_components (c : StepCoeff d Ω) (v : H01 d Ω) : c.γ * ‖h01ValueL v‖ ^
    2 + c.τ * c.G * ‖h01GradL v‖ ^ 2 ≤ energyInner c v v := by
  let vv : L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω) v
  let gv : L2Vec d Ω := h01GradL (d := d) (Ω := Ω) v
  change c.γ * ‖vv‖ ^ 2 + c.τ * c.G * ‖gv‖ ^ 2 ≤ energyInner c v v
  rw [energyInner_def]
  refine add_le_add ?_ ?_
  · let valNormSq : ℝ := ‖vv‖ ^ 2
    let rInt : ℝ := ∫ x, c.r x * (vv x * vv x) ∂(domainMeasure Ω)
    have hmass : ∫ x, (1 - c.τ * c.r x) * (vv x * vv x) ∂(domainMeasure Ω) =
        ∫ x, vv x * vv x ∂(domainMeasure Ω) - c.τ * rInt := integral_reactionMass_eq c v v
    have h1 : ⟪vv, vv⟫_ℝ = valNormSq := real_inner_self_eq_norm_sq vv
    rw [L2.inner_def] at h1
    have h2 : ∫ x, ⟪vv x, vv x⟫_ℝ ∂(domainMeasure Ω) =
        ∫ x, vv x * vv x ∂(domainMeasure Ω) :=
      integral_congr_ae (Eventually.of_forall fun x => RCLike.inner_apply _ _)
    have hnorm : ∫ x, vv x * vv x ∂(domainMeasure Ω) = valNormSq := h2.symm.trans h1
    have hr_le : rInt ≤ c.R * valNormSq := (le_abs_self rInt).trans (c.r_l2_bound vv)
    have hmul : c.τ * rInt ≤ c.τ * (c.R * valNormSq) := mul_le_mul_of_nonneg_left hr_le c.τ_pos.le
    calc c.γ * valNormSq = valNormSq - c.τ * (c.R * valNormSq) := by rw [c.γ_def]; ring
      _ ≤ valNormSq - c.τ * rInt := sub_le_sub_left hmul valNormSq
      _ = ∫ x, (1 - c.τ * c.r x) * (vv x * vv x) ∂(domainMeasure Ω) :=
          (congrArg (· - c.τ * rInt) hnorm).symm.trans hmass.symm
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_norm_grad_sq_le_integral_inner_matVec c v) c.τ_pos.le
/-- Explicit $H_0^1(\Omega)$-norm coercivity bound for `energyInner`. -/
theorem mul_norm_sq_le_energyInner_self (c : StepCoeff d Ω) (v : H01 d Ω) : min c.γ (c.τ * c.G) *
    ‖v‖ ^ 2 ≤ energyInner c v v := by
  have hcomp := coercivity_energyInner_components c v; rw [norm_h01_sq_eq v, mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))).trans hcomp
/-- Upper $H_0^1(\Omega)$-norm bound for `energyInner`. -/
theorem energyInner_self_le_mul_norm_sq (c : StepCoeff d Ω) (v : H01 d Ω) : energyInner c v v ≤ (1 +
    c.τ * c.R_max + c.τ * c.G_max) * ‖v‖ ^ 2 := by
  let vv : L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω) v
  let gv : L2Vec d Ω := h01GradL (d := d) (Ω := Ω) v
  rw [energyInner_def]
  change ∫ x, (1 - c.τ * c.r x) * (vv x * vv x) ∂(domainMeasure Ω) +
      c.τ * ∫ x, ⟪matVec (c.g x) (gv x), gv x⟫_ℝ ∂(domainMeasure Ω) ≤
      (1 + c.τ * c.R_max + c.τ * c.G_max) * ‖v‖ ^ 2
  have hvv_int : Integrable (fun x => vv x * vv x) (domainMeasure Ω) :=
    (Lp.memLp vv).integrable_mul (Lp.memLp vv)
  have hvv_norm : ∫ x, vv x * vv x ∂(domainMeasure Ω) = ‖vv‖ ^ 2 := by
    have h1 : ⟪vv, vv⟫_ℝ = ‖vv‖ ^ 2 := real_inner_self_eq_norm_sq vv
    rw [L2.inner_def] at h1
    exact (integral_congr_ae (Eventually.of_forall fun x => RCLike.inner_apply _ _)).symm.trans h1
  have hmass_int : Integrable (fun x => (1 - c.τ * c.r x) * (vv x * vv x)) (domainMeasure Ω) :=
    hvv_int.bdd_mul (aestronglyMeasurable_const.sub (c.r_measurable.const_mul c.τ))
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
        rw [Real.norm_eq_abs]; have hr := c.r_bound x hx; have hτ : 0 ≤ c.τ := c.τ_pos.le
        calc |1 - c.τ * c.r x| ≤ |(1 : ℝ)| + |c.τ * c.r x| := abs_sub _ _
          _ = 1 + c.τ * |c.r x| := by rw [abs_one, abs_mul, abs_of_nonneg hτ]
          _ ≤ 1 + c.τ * c.R_max := by gcongr)
  have hmass_le : ∫ x, (1 - c.τ * c.r x) * (vv x * vv x) ∂(domainMeasure Ω) ≤
      (1 + c.τ * c.R_max) * ‖vv‖ ^ 2 := by
    calc ∫ x, (1 - c.τ * c.r x) * (vv x * vv x) ∂(domainMeasure Ω)
        ≤ ∫ x, (1 + c.τ * c.R_max) * (vv x * vv x) ∂(domainMeasure Ω) := by
          refine integral_mono_ae hmass_int (hvv_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hr : -c.r x ≤ c.R_max := (neg_le_abs (c.r x)).trans (c.r_bound x hx)
          have hcoeff : 1 - c.τ * c.r x ≤ 1 + c.τ * c.R_max := by
            have := mul_le_mul_of_nonneg_left hr c.τ_pos.le; linarith
          exact mul_le_mul_of_nonneg_right hcoeff (mul_self_nonneg (vv x))
      _ = (1 + c.τ * c.R_max) * ‖vv‖ ^ 2 := by
          rw [integral_const_mul (μ := domainMeasure Ω), hvv_norm]
  have hgv_int : Integrable (fun x => ⟪gv x, gv x⟫_ℝ) (domainMeasure Ω) :=
    L2.integrable_inner (𝕜 := ℝ) gv gv
  have hgv_norm : ∫ x, ⟪gv x, gv x⟫_ℝ ∂(domainMeasure Ω) = ‖gv‖ ^ 2 := by
    have h1 : ⟪gv, gv⟫_ℝ = ‖gv‖ ^ 2 := real_inner_self_eq_norm_sq gv
    rwa [L2.inner_def] at h1
  have hgrad_int : Integrable (fun x => ⟪matVec (c.g x) (gv x), gv x⟫_ℝ) (domainMeasure Ω) :=
    (TauCeti.PDE.integrable_energyIntegrand_jetField c.memLp_principal
      (v.toW1p0 : TauCeti.W1p volume Ω 2) (v.toW1p0 : TauCeti.W1p volume Ω 2)).congr
      (Eventually.of_forall fun x => by simp [gv, TauCeti.PDE.energyIntegrand_apply])
  have hgrad_le : ∫ x, ⟪matVec (c.g x) (gv x), gv x⟫_ℝ ∂(domainMeasure Ω) ≤
      c.G_max * ‖gv‖ ^ 2 := by
    calc ∫ x, ⟪matVec (c.g x) (gv x), gv x⟫_ℝ ∂(domainMeasure Ω)
        ≤ ∫ x, c.G_max * ⟪gv x, gv x⟫_ℝ ∂(domainMeasure Ω) := by
          refine integral_mono_ae hgrad_int (hgv_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hpt : ⟪gv x, gv x⟫_ℝ = ‖gv x‖ ^ 2 := real_inner_self_eq_norm_sq (gv x)
          have hdot := inner_matVec_eq_dotProduct (c.g x) (gv x) (gv x)
          have hup : |gv x ⬝ᵥ (c.g x).mulVec (gv x)| ≤ c.G_max * ‖gv x‖ * ‖gv x‖ :=
            c.g_upper x hx (gv x) (gv x)
          rw [hdot, hpt]
          exact (le_abs_self _).trans (hup.trans_eq (by ring))
      _ = c.G_max * ‖gv‖ ^ 2 := by rw [integral_const_mul (μ := domainMeasure Ω), hgv_norm]
  have hcomb : (1 + c.τ * c.R_max) * ‖vv‖ ^ 2 + c.τ * (c.G_max * ‖gv‖ ^ 2) ≤
      (1 + c.τ * c.R_max + c.τ * c.G_max) * (‖vv‖ ^ 2 + ‖gv‖ ^ 2) := by
    have hτ := c.τ_pos.le; have hR := c.R_max_nonneg; have hG := c.G_max_pos.le
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hτ hG))
      (sq_nonneg _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg zero_le_one
      (mul_nonneg hτ hR))) (sq_nonneg _)
  have hnorm_eq : ‖vv‖ ^ 2 + ‖gv‖ ^ 2 = ‖v‖ ^ 2 := (norm_h01_sq_eq v).symm
  exact (add_le_add hmass_le (mul_le_mul_of_nonneg_left hgrad_le c.τ_pos.le)).trans
    (hcomb.trans_eq (congrArg _ hnorm_eq))
/-- The bundled step-$k$ energy bilinear form `energyBilinForm c` is coercive on $H_0^1(\Omega)$. -/
theorem isCoercive_energyBilinForm (c : StepCoeff d Ω) : IsCoercive (energyBilinForm c) := by
  refine ⟨min c.γ (c.τ * c.G), lt_min c.γ_pos (mul_pos c.τ_pos c.G_pos), fun u => ?_⟩
  rw [energyBilinForm_apply, mul_assoc, ← sq]; exact mul_norm_sq_le_energyInner_self c u
/-- Non-negativity of the diagonal energy inner product: $0 \le (v, v)_k$. -/
lemma energyInner_self_nonneg (c : StepCoeff d Ω) (v : H01 d Ω) : 0 ≤ energyInner c v v := le_trans
    (mul_nonneg (le_min c.γ_pos.le (mul_pos c.τ_pos c.G_pos).le) (sq_nonneg _))
    (mul_norm_sq_le_energyInner_self c v)
/-- Positive definiteness of the energy inner product: $(v, v)_k = 0 \leftrightarrow v = 0$. -/
lemma energyInner_self_eq_zero_iff (c : StepCoeff d Ω) (v : H01 d Ω) : energyInner c v v = 0 ↔ v = 0
    := by
  constructor
  · intro h; have hlow := mul_norm_sq_le_energyInner_self c v; rw [h] at hlow
    have hpos : 0 < min c.γ (c.τ * c.G) := lt_min c.γ_pos (mul_pos c.τ_pos c.G_pos)
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlow hpos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl; exact energyInner_zero_left c 0
/-- The step-$k$ energy norm $\vertiii{v}_k := (v, v)_k^{1/2}$ on $H_0^1(\Omega)$. -/
def energyNorm (c : StepCoeff d Ω) (v : H01 d Ω) : ℝ := Real.sqrt (energyInner c v v)
/-- Definitional unfolding of `energyNorm`. -/
lemma energyNorm_def (c : StepCoeff d Ω) (v : H01 d Ω) :
    energyNorm c v = Real.sqrt (energyInner c v v) := by rfl
/-- Non-negativity of the energy norm: $0 \le \vertiii{v}_k$. -/
lemma energyNorm_nonneg (c : StepCoeff d Ω) (v : H01 d Ω) : 0 ≤ energyNorm c v := Real.sqrt_nonneg _
/-- Squaring the energy norm recovers the diagonal energy inner product. -/
@[simp, grind =] lemma energyNorm_sq (c : StepCoeff d Ω) (v : H01 d Ω) : energyNorm c v ^ 2 =
    energyInner c v v := Real.sq_sqrt (energyInner_self_nonneg c v)
/-- The energy norm of zero is zero. -/
@[simp] lemma energyNorm_zero (c : StepCoeff d Ω) : energyNorm c 0 = 0 := by simp [energyNorm]
/-- The energy norm vanishes if and only if the vector vanishes. -/
lemma energyNorm_eq_zero_iff (c : StepCoeff d Ω) (v : H01 d Ω) : energyNorm c v = 0 ↔ v = 0 := by
  rw [energyNorm, Real.sqrt_eq_zero (energyInner_self_nonneg c v), energyInner_self_eq_zero_iff]
/-- The energy norm of a non-zero element of $H_0^1(\Omega)$ is strictly positive. -/
lemma energyNorm_pos_of_ne_zero (c : StepCoeff d Ω) {v : H01 d Ω} (hv : v ≠ 0) : 0 < energyNorm c v
    := lt_of_le_of_ne (energyNorm_nonneg c v) (Ne.symm ((energyNorm_eq_zero_iff c v).not.mpr hv))
/-- Invariance of the energy norm under negation. -/
@[simp] lemma energyNorm_neg (c : StepCoeff d Ω) (v : H01 d Ω) : energyNorm c (-v) = energyNorm c v
    := by simp [energyNorm]
/-- Absolute homogeneity of the energy norm: $\vertiii{a v}_k = |a| \vertiii{v}_k$. -/
lemma energyNorm_smul (c : StepCoeff d Ω) (a : ℝ) (v : H01 d Ω) : energyNorm c (a • v) = |a| *
    energyNorm c v := by
  rw [energyNorm, energyInner_smul_left, energyInner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul
    (sq_nonneg a), Real.sqrt_sq_eq_abs]; rfl
/-- Algebraic expansion of $\vertiii{u + v}_k^2$. -/
lemma energyNorm_add_sq (c : StepCoeff d Ω) (u v : H01 d Ω) : energyNorm c (u + v) ^ 2 = energyNorm
    c u ^ 2 + 2 * energyInner c u v + energyNorm c v ^ 2 := by
  rw [energyNorm_sq, energyNorm_sq, energyNorm_sq, energyInner_add_left, energyInner_add_right,
    energyInner_add_right, energyInner_comm c v u]; ring
/-- Algebraic expansion of $\vertiii{u - v}_k^2$. -/
lemma energyNorm_sub_sq (c : StepCoeff d Ω) (u v : H01 d Ω) : energyNorm c (u - v) ^ 2 = energyNorm
    c u ^ 2 - 2 * energyInner c u v + energyNorm c v ^ 2 := by
  rw [energyNorm_sq, energyNorm_sq, energyNorm_sq, energyInner_sub_left, energyInner_sub_right,
    energyInner_sub_right, energyInner_comm c v u]; ring
/-- Symmetry of the energy distance: $\vertiii{u - v}_k = \vertiii{v - u}_k$. -/
lemma energyNorm_sub_comm (c : StepCoeff d Ω) (u v : H01 d Ω) : energyNorm c (u - v) = energyNorm c
    (v - u) := by rw [← neg_sub v u, energyNorm_neg]
/-- Cauchy–Schwarz inequality for the step-$k$ energy inner product. -/
theorem abs_energyInner_le (c : StepCoeff d Ω) (u v : H01 d Ω) : |energyInner c u v| ≤ energyNorm c
    u * energyNorm c v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < energyInner c v v := by
      have := energyNorm_pos_of_ne_zero c hv; rw [← energyNorm_sq]; positivity
    let t : ℝ := -energyInner c u v / energyInner c v v
    have hnonneg : 0 ≤ energyNorm c (u + t • v) ^ 2 := sq_nonneg _
    rw [energyNorm_add_sq, energyNorm_sq c u, energyInner_smul_right c t u v, energyNorm_smul c t v,
      mul_pow, sq_abs, energyNorm_sq c v] at hnonneg
    have hsq : energyInner c u v ^ 2 ≤ energyInner c u u * energyInner c v v := by
      have hmul := mul_le_mul_of_nonneg_right hnonneg hv_pos.le
      have hident : (energyInner c u u + 2 * (t * energyInner c u v) + t ^ 2 * energyInner c v v) *
        energyInner c v v = energyInner c u u * energyInner c v v - energyInner c u v ^ 2 := by
        dsimp [t]; field_simp [hv_pos.ne']; ring
      linarith
    rw [← energyNorm_sq c u, ← energyNorm_sq c v, ← mul_pow] at hsq
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (energyNorm_nonneg c u) (energyNorm_nonneg c v))
/-- Triangle inequality for the step-$k$ energy norm. -/
theorem energyNorm_add_le (c : StepCoeff d Ω) (u v : H01 d Ω) : energyNorm c (u + v) ≤ energyNorm c
    u + energyNorm c v := by
  have hcs := (le_abs_self _).trans (abs_energyInner_le c u v)
  have hsq : energyNorm c (u + v) ^ 2 ≤ (energyNorm c u + energyNorm c v) ^ 2 := by
    rw [energyNorm_add_sq]; nlinarith
  have hnonneg := add_nonneg (energyNorm_nonneg c u) (energyNorm_nonneg c v)
  nlinarith [sq_nonneg (energyNorm c (u + v) - (energyNorm c u + energyNorm c v)), energyNorm_nonneg
    c (u + v)]
/-- Triangle inequality for differences in the step-$k$ energy norm. -/
theorem energyNorm_sub_le_energyNorm_sub_add (c : StepCoeff d Ω) (u v w : H01 d Ω) : energyNorm c (u
    - w) ≤ energyNorm c (u - v) + energyNorm c (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]; exact energyNorm_add_le c (u - v) (v - w)
/-- Continuous embedding constant $C_k := \gamma_k^{-1/2}$ from the step-$k$ energy space into
$L^2(\Omega)$. -/
def embeddingConst (c : StepCoeff d Ω) : ℝ := 1 / Real.sqrt c.γ
/-- Strict positivity of `embeddingConst c`. -/
lemma embeddingConst_pos (c : StepCoeff d Ω) : 0 < embeddingConst c := div_pos one_pos
    (Real.sqrt_pos.mpr c.γ_pos')
/-- Continuous embedding $X_k \hookrightarrow L^2(\Omega)$. -/
theorem norm_h01ValueL_le_embeddingConst_mul_energyNorm (c : StepCoeff d Ω) (v : H01 d Ω) :
    ‖h01ValueL v‖ ≤ embeddingConst c * energyNorm c v := by
  let val : L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω) v
  let grd : L2Vec d Ω := h01GradL (d := d) (Ω := Ω) v
  have hcomp := coercivity_energyInner_components c v
  have hgrad_nonneg : 0 ≤ c.τ * c.G * ‖grd‖ ^ 2 := by
    have := c.τ_pos.le; have := c.G_pos.le; positivity
  have hval : c.γ * ‖val‖ ^ 2 ≤ energyNorm c v ^ 2 := by
    rw [energyNorm_sq]; exact le_trans (le_add_of_nonneg_right hgrad_nonneg) hcomp
  have hle : Real.sqrt c.γ * ‖val‖ ≤ energyNorm c v := by
    rw [← Real.sqrt_sq (norm_nonneg val), ← Real.sqrt_mul c.γ_pos'.le, ← Real.sqrt_sq
      (energyNorm_nonneg c v)]
    exact Real.sqrt_le_sqrt hval
  rw [embeddingConst, one_div_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr c.γ_pos')]; exact hle
/-- The $H_0^1(\Omega)$ graph norm is controlled by the step-$k$ energy norm. -/
theorem norm_le_inv_sqrt_min_mul_energyNorm (c : StepCoeff d Ω) (v : H01 d Ω) : ‖v‖ ≤ (1 / Real.sqrt
    (min c.γ (c.τ * c.G))) * energyNorm c v := by
  have hpos : 0 < min c.γ (c.τ * c.G) := lt_min c.γ_pos (mul_pos c.τ_pos c.G_pos)
  have hlow := mul_norm_sq_le_energyInner_self c v; rw [← energyNorm_sq] at hlow
  have hle : Real.sqrt (min c.γ (c.τ * c.G)) * ‖v‖ ≤ energyNorm c v := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hpos.le, ← Real.sqrt_sq (energyNorm_nonneg c
      v)]
    exact Real.sqrt_le_sqrt hlow
  rw [one_div_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hpos)]; exact hle
/-- The step-$k$ energy norm is controlled by the $H_0^1(\Omega)$ graph norm. -/
theorem energyNorm_le_sqrt_mul_norm (c : StepCoeff d Ω) (v : H01 d Ω) : energyNorm c v ≤ Real.sqrt
    (1 + c.τ * c.R_max + c.τ * c.G_max) * ‖v‖ := by
  have hhigh := energyInner_self_le_mul_norm_sq c v
  have hC : 0 ≤ 1 + c.τ * c.R_max + c.τ * c.G_max := by
    have := c.τ_pos.le; have := c.R_max_nonneg; have := c.G_max_pos.le; positivity
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hC, energyNorm]; exact Real.sqrt_le_sqrt hhigh
/-- Continuity of the step-$k$ energy norm on $H_0^1(\Omega)$. -/
theorem continuous_energyNorm (c : StepCoeff d Ω) : Continuous (energyNorm c) := by
  let K : ℝ := Real.sqrt (1 + c.τ * c.R_max + c.τ * c.G_max)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun v hv => ?_⟩
  have h1 : energyNorm c u - energyNorm c v ≤ energyNorm c (u - v) := by
    have := energyNorm_add_le c v (u - v); rw [add_sub_cancel] at this; linarith
  have h2 : energyNorm c v - energyNorm c u ≤ energyNorm c (u - v) := by
    have := energyNorm_add_le c u (v - u); rw [add_sub_cancel, energyNorm_sub_comm] at this
    linarith
  have hdiff : dist (energyNorm c v) (energyNorm c u) ≤ K * dist v u := by
    rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm, norm_sub_rev]
    exact ⟨h2.trans (energyNorm_le_sqrt_mul_norm c _), h1.trans (energyNorm_le_sqrt_mul_norm c _)⟩
  have hmul : K * dist v u < (K + 1) * (ε / (K + 1)) :=
    calc K * dist v u ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hv.le hK
      _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one K) (div_pos hε (by positivity))
  have hdiv : (K + 1) * (ε / (K + 1)) = ε := mul_div_cancel₀ _ (by positivity)
  linarith
/-! ### Energy Riesz representation, dual norm, and operator norm -/
/-- The energy Riesz representation map $H^{-1}(\Omega) \toL[\mathbb{R}] H_0^1(\Omega)$. -/
def energyRieszRep (c : StepCoeff d Ω) : HMinus1 d Ω →L[ℝ] H01 d Ω := (isCoercive_energyBilinForm
    c).solutionOfFunctional
/-- Fundamental Riesz representation identity in the step-$k$ energy inner product. -/
@[simp, grind =] theorem energyInner_energyRieszRep (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) (v : H01 d
    Ω) : energyInner c (energyRieszRep c ξ) v = ξ v := by
  rw [← energyBilinForm_apply]; dsimp only [energyRieszRep]
  exact (isCoercive_energyBilinForm c).apply_solutionOfFunctional_eq ξ v
/-- Symmetric form of the energy Riesz representation identity. -/
theorem energyInner_energyRieszRep_right (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) (v : H01 d Ω) :
    energyInner c v (energyRieszRep c ξ) = ξ v := by
  rw [energyInner_comm, energyInner_energyRieszRep]
/-- Uniqueness of the energy Riesz representative. -/
theorem eq_energyRieszRep (c : StepCoeff d Ω) {ξ : HMinus1 d Ω} {u : H01 d Ω} (hu : ∀ v : H01 d Ω,
    energyInner c u v = ξ v) : u = energyRieszRep c ξ := by
  dsimp only [energyRieszRep]
  exact (isCoercive_energyBilinForm c).eq_solutionOfFunctional fun v => (energyBilinForm_apply c u
    v).trans (hu v)
/-- The dual norm on $H^{-1}(\Omega)$ with respect to the step-$k$ energy norm. -/
def energyDualNorm (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) : ℝ := sSup {r : ℝ | ∃ v : H01 d Ω,
    energyNorm c v ≤ 1 ∧ r = ξ v}
/-- Definitional unfolding of `energyDualNorm`. -/
lemma energyDualNorm_def (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) :
    energyDualNorm c ξ = sSup {r : ℝ | ∃ v : H01 d Ω, energyNorm c v ≤ 1 ∧ r = ξ v} := by rfl
/-- Isometric Riesz identity for the energy dual norm. -/
theorem energyDualNorm_eq_energyNorm_rieszRep (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) : energyDualNorm
    c ξ = energyNorm c (energyRieszRep c ξ) := by
  rw [energyDualNorm]; let u := energyRieszRep c ξ
  have hub : ∀ r ∈ {r : ℝ | ∃ v : H01 d Ω, energyNorm c v ≤ 1 ∧ r = ξ v}, r ≤ energyNorm c u := by
    rintro r ⟨v, hv, rfl⟩; rw [← energyInner_energyRieszRep c ξ v]
    calc energyInner c u v ≤ |energyInner c u v| := le_abs_self _
      _ ≤ energyNorm c u * energyNorm c v := abs_energyInner_le c u v
      _ ≤ energyNorm c u * 1 := mul_le_mul_of_nonneg_left hv (energyNorm_nonneg c u)
      _ = energyNorm c u := mul_one _
  have hmem : energyNorm c u ∈ {r : ℝ | ∃ v : H01 d Ω, energyNorm c v ≤ 1 ∧ r = ξ v} := by
    by_cases hu : u = 0
    · refine ⟨0, by simp, by rw [hu, energyNorm_zero, map_zero]⟩
    · have hpos : 0 < energyNorm c u := energyNorm_pos_of_ne_zero c hu
      refine ⟨(energyNorm c u)⁻¹ • u, ?_, ?_⟩
      · rw [energyNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · rw [map_smul, smul_eq_mul, ← energyInner_energyRieszRep c ξ u, ← energyNorm_sq, sq, ←
          mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  exact le_antisymm (csSup_le ⟨energyNorm c u, hmem⟩ hub) (le_csSup ⟨energyNorm c u, hub⟩ hmem)
/-- On any nonempty open domain $\Omega$, the energy dual norm equals the supremum over the unit
energy sphere. -/
theorem energyDualNorm_eq_sSup_unitSphere (c : StepCoeff d Ω) (hΩ : (Ω : Set (Euc d)).Nonempty) (ξ :
    HMinus1 d Ω) : energyDualNorm c ξ = sSup {r : ℝ | ∃ v : H01 d Ω, energyNorm c v = 1 ∧ r = ξ v}
    := by
  rw [energyDualNorm_eq_energyNorm_rieszRep]; let u := energyRieszRep c ξ
  have hub : ∀ r ∈ {r : ℝ | ∃ v : H01 d Ω, energyNorm c v = 1 ∧ r = ξ v}, r ≤ energyNorm c u := by
    rintro r ⟨v, hv, rfl⟩; rw [← energyInner_energyRieszRep c ξ v]
    calc energyInner c u v ≤ |energyInner c u v| := le_abs_self _
      _ ≤ energyNorm c u * energyNorm c v := abs_energyInner_le c u v
      _ = energyNorm c u := by rw [hv, mul_one]
  have hmem : energyNorm c u ∈ {r : ℝ | ∃ v : H01 d Ω, energyNorm c v = 1 ∧ r = ξ v} := by
    by_cases hu : u = 0
    · obtain ⟨w0, hwval⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (p := 2) hΩ
      let w : H01 d Ω := ⟨w0⟩
      have hw : w ≠ 0 := fun h0 => hwval (by
        have hw0 : w0 = 0 := congrArg H01.toW1p0 h0
        rw [hw0, ← TauCeti.W1p0.valueL_apply, map_zero])
      have hw_pos : 0 < energyNorm c w := energyNorm_pos_of_ne_zero c hw
      refine ⟨(energyNorm c w)⁻¹ • w, ?_, ?_⟩
      · rw [energyNorm_smul, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
      · have hξ : ξ ((energyNorm c w)⁻¹ • w) = 0 := by
          rw [← energyInner_energyRieszRep c ξ]; change energyInner c u _ = 0
          rw [hu, energyInner_zero_left]
        rw [hξ, hu, energyNorm_zero]
    · have hpos : 0 < energyNorm c u := energyNorm_pos_of_ne_zero c hu
      refine ⟨(energyNorm c u)⁻¹ • u, ?_, ?_⟩
      · rw [energyNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · rw [map_smul, smul_eq_mul, ← energyInner_energyRieszRep c ξ u, ← energyNorm_sq, sq, ←
          mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  exact le_antisymm (le_csSup ⟨energyNorm c u, hub⟩ hmem) (csSup_le ⟨energyNorm c u, hmem⟩ hub)
/-- Non-negativity of the energy dual norm. -/
lemma energyDualNorm_nonneg (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) : 0 ≤ energyDualNorm c ξ := by
  rw [energyDualNorm_eq_energyNorm_rieszRep]; exact energyNorm_nonneg c _
/-- Sharp dual pairing inequality. -/
theorem abs_dualPairing_le (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) (v : H01 d Ω) : |ξ v| ≤
    energyDualNorm c ξ * energyNorm c v := by
  rw [energyDualNorm_eq_energyNorm_rieszRep, ← energyInner_energyRieszRep c ξ v]
  exact abs_energyInner_le c (energyRieszRep c ξ) v
/-- Upper bound criterion for `energyDualNorm`. -/
theorem energyDualNorm_le_of_forall_le (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) {M : ℝ} (hM : 0 ≤ M) (h
    : ∀ v : H01 d Ω, ξ v ≤ M * energyNorm c v) : energyDualNorm c ξ ≤ M := by
  rw [energyDualNorm_eq_energyNorm_rieszRep]; let u := energyRieszRep c ξ
  by_cases hu : u = 0
  · simpa [u, hu] using hM
  · have hpos : 0 < energyNorm c u := energyNorm_pos_of_ne_zero c hu; have hu_le := h u
    rw [← energyInner_energyRieszRep c ξ u, ← energyNorm_sq, sq] at hu_le
    exact le_of_mul_le_mul_right hu_le hpos
/-- Triangle inequality for the energy dual norm. -/
theorem energyDualNorm_add_le (c : StepCoeff d Ω) (ξ₁ ξ₂ : HMinus1 d Ω) : energyDualNorm c (ξ₁ + ξ₂)
    ≤ energyDualNorm c ξ₁ + energyDualNorm c ξ₂ := by
  simp only [energyDualNorm_eq_energyNorm_rieszRep, map_add]
  exact energyNorm_add_le c _ _
/-- Absolute homogeneity of the energy dual norm. -/
theorem energyDualNorm_smul (c : StepCoeff d Ω) (a : ℝ) (ξ : HMinus1 d Ω) : energyDualNorm c (a • ξ)
    = |a| * energyDualNorm c ξ := by
  rw [energyDualNorm_eq_energyNorm_rieszRep, map_smul, energyNorm_smul, ←
    energyDualNorm_eq_energyNorm_rieszRep]
/-! ### Benchmark domain $\Omega = (0, 1)^3$ -/
/-- The open unit cube $\Omega = (0, 1)^3 \subset \mathbb{R}^3$. -/
abbrev unitCube3D : Opens (Euc 3) := FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
/-- Coordinate characterization of membership in the open unit cube $(0, 1)^3$. -/
@[grind =] lemma mem_unitCube3D_iff (x : Euc 3) :
    x ∈ unitCube3D ↔ ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp [unitCube3D, FiniteElement.mem_openBox_iff]
/-- The unit cube $(0, 1)^3 \subset \mathbb{R}^3$ is nonempty. -/
lemma nonempty_unitCube3D : (unitCube3D : Set (Euc 3)).Nonempty :=
  FiniteElement.nonempty_openBox fun _ => zero_lt_one
/-- The unit cube $(0, 1)^3 \subset \mathbb{R}^3$ is bounded. -/
lemma isBounded_unitCube3D : IsBounded (unitCube3D : Set (Euc 3)) :=
  FiniteElement.isBounded_openBox _ _
end Papers.arxiv_2102_04746
