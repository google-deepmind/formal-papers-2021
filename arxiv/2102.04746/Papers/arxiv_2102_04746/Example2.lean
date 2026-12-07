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

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_04746.Models
public import Papers.arxiv_2102_04746.SpeciesModels
public import Papers.arxiv_2102_04746.TimeDiscrete
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral

/-!
# Benchmark Example 2: 2D Predator-Prey Speciation Parameters and Coefficient Package

This module formalizes the 2D two-species predator-prey speciation benchmark parameters,
disjoint trait domains, Y-shaped branching ridge, mollified distance growth rate, and concrete
`StepCoeff` verification (Section 7.3) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and
Nils Christian Stenseth, *Modeling the process of speciation using a multi-scale framework
including error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. The Section 7.3
monotonicity counterexample for `NonlinearAssum` is formalized in
`Papers/arxiv-2102.04746/Example2Monotonicity.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».ex2PreyDomain`, `Papers.«arxiv-2102.04746».ex2PredDomain`, and
  `Papers.«arxiv-2102.04746».ex2Domain`: disjoint open prey and predator trait domains
  $\Omega_1 = (0,1)^2$, $\Omega_2 = (2,3)^2$, and $\Omega = \Omega_1 \cup \Omega_2$ via
  `FiniteElement.openBox`, together with disjointness, openness, nonemptiness, convexity, and
  boundedness.
* `Papers.«arxiv-2102.04746».ex2PreyInitial`, `Papers.«arxiv-2102.04746».ex2PredInitial`,
  `Papers.«arxiv-2102.04746».ex2InitialEcosystem`, `Papers.«arxiv-2102.04746».ex2YRidge`,
  `Papers.«arxiv-2102.04746».ex2RidgeConvolution`, `Papers.«arxiv-2102.04746».ex2GrowthRate`,
  `Papers.«arxiv-2102.04746».ex2InteractionAlpha`, `Papers.«arxiv-2102.04746».ex2LimitationB`, and
  `Papers.«arxiv-2102.04746».ex2DiffusionG`: parameter set of Example 2, including the three line
  segments of the Y-shaped branching ridge $Y \subset \Omega_1$, 1-Lipschitz mollified distance
  convolution, existence of a smooth unit-mass mollifier supported in $B_\epsilon(0)$, and the
  asymmetric predator-prey interaction kernel.
* `Papers.«arxiv-2102.04746».ex2StepCoeff` and
  `Papers.«arxiv-2102.04746».exists_ex2StepCoeff`: concrete `StepCoeff 2 ex2Domain` package
  verifying Assumption 3.1 for any smooth unit-mass mollifier supported in $B_\epsilon(0)$.

## Source correspondence

* Section 7.3 (eqs. 7.8–7.12): Example 2 domains, initial states, Y-shaped branching ridge
  $Y \subset \Omega_1$, mollified ridge-distance growth rate, predator-prey interaction kernel,
  and verification of Assumption 3.1 (`\label{assum:coeff}`).

## Formalization notes

None in this module (see `Papers/arxiv-2102.04746/Example2Monotonicity.lean` for the Section 7.3
failure of Assumption 3.2 monotonicity).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746

open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped ENNReal InnerProductSpace Topology NNReal Matrix

/-! ### Predator-prey trait domains $\Omega_1$, $\Omega_2$, and $\Omega = \Omega_1 \cup \Omega_2$ -/

/-- Open prey trait domain $\Omega_1 = (0,1)^2 \subset \mathbb{R}^2$. -/
def ex2PreyDomain : Opens (Euc 2) := FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
/-- Definitional unfolding of `ex2PreyDomain`. -/
theorem ex2PreyDomain_def :
    ex2PreyDomain = FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by rfl
/-- Coordinate characterization of membership in `ex2PreyDomain`. -/
@[grind =] theorem mem_ex2PreyDomain_iff (x : Euc 2) :
    x ∈ ex2PreyDomain ↔ ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp [ex2PreyDomain, FiniteElement.mem_openBox_iff, Set.mem_Ioo]
/-- Open predator trait domain $\Omega_2 = (2,3)^2 \subset \mathbb{R}^2$. -/
def ex2PredDomain : Opens (Euc 2) :=
  FiniteElement.openBox (fun _ : Fin 2 => (2 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
/-- Definitional unfolding of `ex2PredDomain`. -/
theorem ex2PredDomain_def :
    ex2PredDomain =
      FiniteElement.openBox (fun _ : Fin 2 => (2 : ℝ)) (fun _ : Fin 2 => (3 : ℝ)) := by rfl
/-- Coordinate characterization of membership in `ex2PredDomain`. -/
@[grind =] theorem mem_ex2PredDomain_iff (x : Euc 2) :
    x ∈ ex2PredDomain ↔ ∀ i : Fin 2, x i ∈ Set.Ioo (2 : ℝ) 3 := by
  simp [ex2PredDomain, FiniteElement.mem_openBox_iff, Set.mem_Ioo]
/-- Combined open trait domain $\Omega = \Omega_1 \cup \Omega_2 = (0,1)^2 \cup (2,3)^2$. -/
def ex2Domain : Opens (Euc 2) := ex2PreyDomain ⊔ ex2PredDomain
/-- Underlying set of `ex2Domain` as the union $\Omega_1 \cup \Omega_2$. -/
@[simp, grind =] theorem coe_ex2Domain :
    (ex2Domain : Set (Euc 2)) =
      (ex2PreyDomain : Set (Euc 2)) ∪ (ex2PredDomain : Set (Euc 2)) := by rfl
/-- Openness of the combined trait domain $\Omega = \Omega_1 \cup \Omega_2$. -/
theorem isOpen_ex2Domain : IsOpen (ex2Domain : Set (Euc 2)) := ex2Domain.isOpen
/-- Empty intersection of $\Omega_1 = (0,1)^2$ and $\Omega_2 = (2,3)^2$. -/
@[simp, grind =] theorem ex2PreyDomain_inter_ex2PredDomain :
    (ex2PreyDomain : Set (Euc 2)) ∩ (ex2PredDomain : Set (Euc 2)) = ∅ := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; rw [SetLike.mem_coe, mem_ex2PreyDomain_iff] at h1
  rw [SetLike.mem_coe, mem_ex2PredDomain_iff] at h2; linarith [(h1 0).2, (h2 0).1]
/-- Disjointness of $\Omega_1$ and $\Omega_2$ as a `Disjoint` predicate. -/
theorem disjoint_ex2PreyDomain_ex2PredDomain :
    Disjoint (ex2PreyDomain : Set (Euc 2)) (ex2PredDomain : Set (Euc 2)) :=
  Set.disjoint_iff_inter_eq_empty.mpr ex2PreyDomain_inter_ex2PredDomain
/-- Any point in $\Omega_1 = (0,1)^2$ lies outside $\Omega_2 = (2,3)^2$. -/
theorem notMem_ex2PredDomain_of_mem_preyDomain {x : Euc 2}
    (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) : x ∉ (ex2PredDomain : Set (Euc 2)) := by
  intro hpred
  have h0 : x ∈ (ex2PreyDomain : Set (Euc 2)) ∩ (ex2PredDomain : Set (Euc 2)) := ⟨hx, hpred⟩
  rw [ex2PreyDomain_inter_ex2PredDomain] at h0; exact h0
/-- Any point in $\Omega_2 = (2,3)^2$ lies outside $\Omega_1 = (0,1)^2$. -/
theorem notMem_ex2PreyDomain_of_mem_predDomain {x : Euc 2}
    (hx : x ∈ (ex2PredDomain : Set (Euc 2))) : x ∉ (ex2PreyDomain : Set (Euc 2)) :=
  fun hprey => notMem_ex2PredDomain_of_mem_preyDomain hprey hx
/-- Convexity of the open prey trait square $\Omega_1 = (0,1)^2$. -/
theorem convex_ex2PreyDomain : Convex ℝ (ex2PreyDomain : Set (Euc 2)) :=
  FiniteElement.convex_openBox _ _
/-- Boundedness of the prey domain $\Omega_1 = (0,1)^2$. -/
theorem isBounded_ex2PreyDomain : IsBounded (ex2PreyDomain : Set (Euc 2)) :=
  FiniteElement.isBounded_openBox _ _
/-- Boundedness of the predator domain $\Omega_2 = (2,3)^2$. -/
theorem isBounded_ex2PredDomain : IsBounded (ex2PredDomain : Set (Euc 2)) :=
  FiniteElement.isBounded_openBox _ _
/-- Boundedness of the combined trait domain $\Omega = \Omega_1 \cup \Omega_2$. -/
theorem isBounded_ex2Domain : IsBounded (ex2Domain : Set (Euc 2)) :=
  isBounded_ex2PreyDomain.union isBounded_ex2PredDomain

/-! ### Simulation parameters, initial states, and Y-shaped branching ridge -/

/-- Micro time increment $\tau_m = 10^{-3}$ for the 2D predator-prey benchmark. -/
def ex2TauMicro : ℝ := 1e-3
/-- Definitional unfolding of `ex2TauMicro`. -/
theorem ex2TauMicro_def : ex2TauMicro = 1e-3 := by rfl
/-- Macro time increment $\tau_M = 10^{-2}$ for the 2D predator-prey benchmark. -/
def ex2TauMacro : ℝ := 1e-2
/-- Final simulation time $T = 600$ for the 2D predator-prey benchmark. -/
def ex2FinalTime : ℝ := 600
/-- Residual relative tolerance $\mathrm{TOL}_{\mathrm{res}} = 10$ for the 2D benchmark. -/
def ex2ResidualTol : ℝ := 10
/-- Number of standard deviations $\nu = 10$ for trait density regions in the 2D benchmark. -/
def ex2StdDevMult : ℕ := 10
/-- Backtrack window duration $250$ time units before initiating speciation in the 2D benchmark. -/
def ex2BacktrackTime : ℝ := 250

/-- Initial state $N_{\mathrm{prey},0}$ of the prey species: $n_{\mathrm{prey},0} = 0.2$,
$x_{\mathrm{prey},0} = (0.5, 0.3)$, and $\upsilon_{\mathrm{prey},0} = 5 \times 10^{-3} I_2$. -/
def ex2PreyInitial : SpeciesState 2 where
  abundance := 0.2
  meanTrait := !₂[0.5, 0.3]
  covariance := (5e-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Initial state $N_{\mathrm{pred},0}$ of the predator species: $n_{\mathrm{pred},0} = 0.2$,
$x_{\mathrm{pred},0} = (2.5, 2.5)$, and $\upsilon_{\mathrm{pred},0} = 5 \times 10^{-3} I_2$. -/
def ex2PredInitial : SpeciesState 2 where
  abundance := 0.2
  meanTrait := !₂[2.5, 2.5]
  covariance := (5e-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Two-species initial ecosystem state $N_0 = (N_{\mathrm{prey},0}, N_{\mathrm{pred},0})$. -/
def ex2InitialEcosystem : EcosystemState 2 2 := ![ex2PreyInitial, ex2PredInitial]

/-- Membership of the initial prey mean trait $(0.5, 0.3)$ in $\Omega_1 = (0,1)^2$. -/
theorem ex2PreyInitial_meanTrait_mem :
    ex2PreyInitial.meanTrait ∈ (ex2PreyDomain : Set (Euc 2)) := by
  rw [SetLike.mem_coe, mem_ex2PreyDomain_iff]
  intro i; fin_cases i <;> simp [ex2PreyInitial, Set.mem_Ioo] <;> norm_num
/-- Membership of the initial predator mean trait $(2.5, 2.5)$ in $\Omega_2 = (2,3)^2$. -/
theorem ex2PredInitial_meanTrait_mem :
    ex2PredInitial.meanTrait ∈ (ex2PredDomain : Set (Euc 2)) := by
  rw [SetLike.mem_coe, mem_ex2PredDomain_iff]
  intro i; fin_cases i <;> simp [ex2PredInitial, Set.mem_Ioo] <;> norm_num
/-- Nonemptiness of the combined trait domain $\Omega = \Omega_1 \cup \Omega_2$. -/
theorem nonempty_ex2Domain : (ex2Domain : Set (Euc 2)).Nonempty :=
  ⟨ex2PreyInitial.meanTrait, Set.mem_union_left _ ex2PreyInitial_meanTrait_mem⟩

/-- Foot node $p_0 = (0.5, 0.3)$ of the Y-shaped branching ridge. -/
def ex2NodeFoot : Euc 2 := !₂[0.5, 0.3]
/-- Branching node $p_{\mathrm{branch}} = (0.5, 0.5)$ of the Y-shaped branching ridge. -/
def ex2NodeBranch : Euc 2 := !₂[0.5, 0.5]
/-- Left upper branch endpoint $p_{\mathrm{left}} = (0.2, 0.7)$ of the Y-shaped ridge. -/
def ex2NodeLeft : Euc 2 := !₂[0.2, 0.7]
/-- Right upper branch endpoint $p_{\mathrm{right}} = (0.8, 0.7)$ of the Y-shaped ridge. -/
def ex2NodeRight : Euc 2 := !₂[0.8, 0.7]
/-- The Y-shaped branching ridge $Y \subset \Omega_1$ formed by the three closed line segments
connecting $(0.5, 0.3)$ to $(0.5, 0.5)$, $(0.5, 0.5)$ to $(0.2, 0.7)$, and $(0.5, 0.5)$ to
$(0.8, 0.7)$. -/
def ex2YRidge : Set (Euc 2) :=
  segment ℝ ex2NodeFoot ex2NodeBranch ∪
    segment ℝ ex2NodeBranch ex2NodeLeft ∪ segment ℝ ex2NodeBranch ex2NodeRight
/-- Definitional unfolding of `ex2YRidge`. -/
theorem ex2YRidge_def :
    ex2YRidge = segment ℝ ex2NodeFoot ex2NodeBranch ∪
      segment ℝ ex2NodeBranch ex2NodeLeft ∪ segment ℝ ex2NodeBranch ex2NodeRight := by rfl
/-- The prey initial mean trait coincides with the foot node $(0.5, 0.3)$ of `ex2YRidge`. -/
@[simp, grind =] theorem ex2PreyInitial_meanTrait_eq_nodeFoot :
    ex2PreyInitial.meanTrait = ex2NodeFoot := by rfl
/-- Membership of the foot node $(0.5, 0.3)$ in $Y \cap \Omega_1$. -/
theorem ex2NodeFoot_mem_ex2YRidge_inter_preyDomain :
    ex2NodeFoot ∈ ex2YRidge ∩ (ex2PreyDomain : Set (Euc 2)) :=
  ⟨Or.inl (Or.inl (left_mem_segment ℝ ex2NodeFoot ex2NodeBranch)), ex2PreyInitial_meanTrait_mem⟩
/-- Membership of the branching node $(0.5, 0.5)$ in $Y \cap \Omega_1$. -/
theorem ex2NodeBranch_mem_ex2YRidge_inter_preyDomain :
    ex2NodeBranch ∈ ex2YRidge ∩ (ex2PreyDomain : Set (Euc 2)) := by
  refine ⟨Or.inl (Or.inl (right_mem_segment ℝ ex2NodeFoot ex2NodeBranch)), ?_⟩
  rw [SetLike.mem_coe, mem_ex2PreyDomain_iff]
  intro i; fin_cases i <;> simp [ex2NodeBranch, Set.mem_Ioo] <;> norm_num
/-- Membership of the left branch node $(0.2, 0.7)$ in $Y \cap \Omega_1$. -/
theorem ex2NodeLeft_mem_ex2YRidge_inter_preyDomain :
    ex2NodeLeft ∈ ex2YRidge ∩ (ex2PreyDomain : Set (Euc 2)) := by
  refine ⟨Or.inl (Or.inr (right_mem_segment ℝ ex2NodeBranch ex2NodeLeft)), ?_⟩
  rw [SetLike.mem_coe, mem_ex2PreyDomain_iff]
  intro i; fin_cases i <;> simp [ex2NodeLeft, Set.mem_Ioo] <;> norm_num
/-- Membership of the right branch node $(0.8, 0.7)$ in $Y \cap \Omega_1$. -/
theorem ex2NodeRight_mem_ex2YRidge_inter_preyDomain :
    ex2NodeRight ∈ ex2YRidge ∩ (ex2PreyDomain : Set (Euc 2)) := by
  refine ⟨Or.inr (right_mem_segment ℝ ex2NodeBranch ex2NodeRight), ?_⟩
  rw [SetLike.mem_coe, mem_ex2PreyDomain_iff]
  intro i; fin_cases i <;> simp [ex2NodeRight, Set.mem_Ioo] <;> norm_num
/-- Distinctness of the left and right upper branch endpoints $(0.2, 0.7) \ne (0.8, 0.7)$. -/
theorem ex2NodeLeft_ne_ex2NodeRight : ex2NodeLeft ≠ ex2NodeRight := by
  intro h; have h0 : ex2NodeLeft 0 = ex2NodeRight 0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [ex2NodeLeft, ex2NodeRight] at h0; norm_num at h0
/-- Compactness of the Y-shaped ridge $Y \subset \mathbb{R}^2$. -/
theorem isCompact_ex2YRidge : IsCompact ex2YRidge := by
  have hseg : ∀ a b : Euc 2, IsCompact (segment ℝ a b) := fun a b => by
    rw [segment_eq_image ℝ a b]; exact isCompact_Icc.image (by fun_prop)
  exact ((hseg _ _).union (hseg _ _)).union (hseg _ _)
/-- Inclusion of the entire Y-shaped branching ridge $Y$ in $\Omega_1 = (0,1)^2$. -/
theorem ex2YRidge_subset_ex2PreyDomain : ex2YRidge ⊆ (ex2PreyDomain : Set (Euc 2)) := by
  rw [ex2YRidge_def]
  refine Set.union_subset (Set.union_subset ?_ ?_) ?_
  · exact convex_ex2PreyDomain.segment_subset
      ex2NodeFoot_mem_ex2YRidge_inter_preyDomain.2 ex2NodeBranch_mem_ex2YRidge_inter_preyDomain.2
  · exact convex_ex2PreyDomain.segment_subset
      ex2NodeBranch_mem_ex2YRidge_inter_preyDomain.2 ex2NodeLeft_mem_ex2YRidge_inter_preyDomain.2
  · exact convex_ex2PreyDomain.segment_subset
      ex2NodeBranch_mem_ex2YRidge_inter_preyDomain.2 ex2NodeRight_mem_ex2YRidge_inter_preyDomain.2
/-- Vanishing of $\mathrm{dist}(x, Y) = \mathrm{infDist}(x, Y)$ on $Y$. -/
@[simp, grind =] theorem infDist_ex2YRidge_eq_zero_of_mem {x : Euc 2} (hx : x ∈ ex2YRidge) :
    Metric.infDist x ex2YRidge = 0 := Metric.infDist_zero_of_mem hx

/-! ### Mollifier ridge convolution, growth rate, and predator-prey interaction kernel -/

/-- Prey baseline growth rate $c_0 = 0$. -/
def ex2C0 : ℝ := 0
/-- Definitional unfolding of `ex2C0`. -/
theorem ex2C0_def : ex2C0 = 0 := by rfl
/-- Prey ridge travel speed $\delta = 0.8$. -/
def ex2Delta : ℝ := 0.8
/-- Definitional unfolding of `ex2Delta`. -/
theorem ex2Delta_def : ex2Delta = 0.8 := by rfl
/-- Predator loss rate $r_0 = 0.5$. -/
def ex2R0 : ℝ := 0.5
/-- Definitional unfolding of `ex2R0`. -/
theorem ex2R0_def : ex2R0 = 0.5 := by rfl
/-- Mollifier support radius $\epsilon = 0.2$. -/
def ex2Epsilon : ℝ := 0.2
/-- Definitional unfolding of `ex2Epsilon`. -/
theorem ex2Epsilon_def : ex2Epsilon = 0.2 := by rfl
/-- Rate of predation upon the prey $\gamma = 3.0$. -/
def ex2Gamma : ℝ := 3.0
/-- Definitional unfolding of `ex2Gamma`. -/
theorem ex2Gamma_def : ex2Gamma = 3.0 := by rfl
/-- Predator growth rate from predation $\beta = 8.0$. -/
def ex2Beta : ℝ := 8.0
/-- Definitional unfolding of `ex2Beta`. -/
theorem ex2Beta_def : ex2Beta = 8.0 := by rfl
/-- Ridge travel direction vector $\mathbf{c} = (0, 1)^\top \in \mathbb{R}^2$. -/
def ex2DirVec : Euc 2 := !₂[0, 1]
/-- Definitional unfolding of `ex2DirVec`. -/
theorem ex2DirVec_def : ex2DirVec = !₂[0, 1] := by rfl

/-- Mollifier convolution $(\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x) :=
\int_{\mathbb{R}^2} \varphi_\epsilon(x - y)\,\mathrm{dist}(y, Y)\,\mathrm{d}y$. -/
def ex2RidgeConvolution (φ_ε : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  ∫ y, φ_ε (x - y) * Metric.infDist y ex2YRidge
/-- Definitional unfolding of `ex2RidgeConvolution`. -/
theorem ex2RidgeConvolution_def (φ_ε : Euc 2 → ℝ) (x : Euc 2) :
    ex2RidgeConvolution φ_ε x = ∫ y, φ_ε (x - y) * Metric.infDist y ex2YRidge := by rfl
/-- Non-negativity of `ex2RidgeConvolution` for any non-negative mollifier $\varphi_\epsilon$. -/
theorem ex2RidgeConvolution_nonneg {φ_ε : Euc 2 → ℝ} (hφ : ∀ z : Euc 2, 0 ≤ φ_ε z) (x : Euc 2) :
    0 ≤ ex2RidgeConvolution φ_ε x :=
  integral_nonneg fun y => mul_nonneg (hφ (x - y)) Metric.infDist_nonneg
/-- Change-of-variables formula $(\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x) =
\int_{\mathbb{R}^2} \varphi_\epsilon(z)\,\mathrm{dist}(x - z, Y)\,\mathrm{d}z$. -/
theorem ex2RidgeConvolution_eq_integral_sub (φ_ε : Euc 2 → ℝ) (x : Euc 2) :
    ex2RidgeConvolution φ_ε x = ∫ z, φ_ε z * Metric.infDist (x - z) ex2YRidge := by
  rw [ex2RidgeConvolution_def]
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun z => φ_ε z * Metric.infDist (x - z) ex2YRidge) volume x
  simp only [sub_sub_cancel] at h
  exact h
/-- Integrability of $z \mapsto \varphi_\epsilon(z)\,\mathrm{dist}(x - z, Y)$ for any continuous,
compactly supported mollifier $\varphi_\epsilon$. -/
theorem integrable_ex2RidgeConvolution_integrand {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε) (x : Euc 2) :
    Integrable (fun z => φ_ε z * Metric.infDist (x - z) ex2YRidge) :=
  (hφ_cont.mul ((Metric.continuous_infDist_pt ex2YRidge).comp
    (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hφ_supp.mul_right

/-- 1-Lipschitz bound $|(\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x_1) -
(\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x_2)| \le \|x_1 - x_2\|$ for a continuous,
compactly supported, non-negative, unit-mass mollifier $\varphi_\epsilon$. -/
theorem abs_ex2RidgeConvolution_sub_le {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1)
    (x₁ x₂ : Euc 2) :
    |ex2RidgeConvolution φ_ε x₁ - ex2RidgeConvolution φ_ε x₂| ≤ ‖x₁ - x₂‖ := by
  rw [ex2RidgeConvolution_eq_integral_sub φ_ε x₁, ex2RidgeConvolution_eq_integral_sub φ_ε x₂]
  have hint1 := integrable_ex2RidgeConvolution_integrand hφ_cont hφ_supp x₁
  have hint2 := integrable_ex2RidgeConvolution_integrand hφ_cont hφ_supp x₂
  have hsub :
      (∫ z, φ_ε z * Metric.infDist (x₁ - z) ex2YRidge) -
          (∫ z, φ_ε z * Metric.infDist (x₂ - z) ex2YRidge) =
        ∫ z, (φ_ε z * Metric.infDist (x₁ - z) ex2YRidge -
          φ_ε z * Metric.infDist (x₂ - z) ex2YRidge) := (integral_sub hint1 hint2).symm
  have hpt : ∀ z : Euc 2,
      ‖φ_ε z * Metric.infDist (x₁ - z) ex2YRidge -
        φ_ε z * Metric.infDist (x₂ - z) ex2YRidge‖ ≤ φ_ε z * ‖x₁ - x₂‖ := fun z => by
    have hd : dist (x₁ - z) (x₂ - z) = ‖x₁ - x₂‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x₁ - z) (y := x₂ - z) (s := ex2YRidge)
    have h2 := Metric.infDist_le_infDist_add_dist (x := x₂ - z) (y := x₁ - z) (s := ex2YRidge)
    rw [hd] at h1; rw [dist_comm, hd] at h2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg z)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (hφ_nonneg z)
  calc |(∫ z, φ_ε z * Metric.infDist (x₁ - z) ex2YRidge) -
          ∫ z, φ_ε z * Metric.infDist (x₂ - z) ex2YRidge|
      = ‖∫ z, φ_ε z * Metric.infDist (x₁ - z) ex2YRidge -
          φ_ε z * Metric.infDist (x₂ - z) ex2YRidge‖ := by rw [hsub, Real.norm_eq_abs]
    _ ≤ ∫ z, ‖φ_ε z * Metric.infDist (x₁ - z) ex2YRidge -
          φ_ε z * Metric.infDist (x₂ - z) ex2YRidge‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, φ_ε z * ‖x₁ - x₂‖ := integral_mono (hint1.sub hint2).norm
          ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const _) hpt
    _ = ‖x₁ - x₂‖ := by rw [integral_mul_const, hφ_int, one_mul]

/-- Continuity of `ex2RidgeConvolution φ_ε` on $\mathbb{R}^2$. -/
theorem continuous_ex2RidgeConvolution {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    Continuous (ex2RidgeConvolution φ_ε) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  exact abs_ex2RidgeConvolution_sub_le hφ_cont hφ_supp hφ_nonneg hφ_int x₁ x₂

/-- Upper bound $(\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x) \le 1$ on $\Omega_1 = (0,1)^2$
when $\mathrm{supp}(\varphi_\epsilon) \subseteq B_{0.2}(0)$. -/
theorem ex2RidgeConvolution_le_one_of_mem_preyDomain {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1)
    {x : Euc 2} (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) :
    ex2RidgeConvolution φ_ε x ≤ 1 := by
  rw [SetLike.mem_coe, mem_ex2PreyDomain_iff] at hx
  have hx_dist : ‖x - ex2NodeBranch‖ ≤ 0.8 := by
    have hsq : ‖x - ex2NodeBranch‖ ^ 2 ≤ (0.8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin 2, ‖(x - ex2NodeBranch) i‖ ^ 2 ≤ (0.5 : ℝ) ^ 2 := fun i => by
        have hxi := hx i; have hbi : ex2NodeBranch i = 0.5 := by fin_cases i <;> rfl
        rw [PiLp.sub_apply, hbi, Real.norm_eq_abs, sq_abs]; nlinarith [hxi.1, hxi.2]
      calc ∑ i : Fin 2, ‖(x - ex2NodeBranch) i‖ ^ 2
          ≤ ∑ _i : Fin 2, (0.5 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ ≤ (0.8 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (x - ex2NodeBranch)]
  have hle : ∀ z : Euc 2, φ_ε z * Metric.infDist (x - z) ex2YRidge ≤ φ_ε z := fun z => by
    by_cases hz : z ∈ Metric.ball (0 : Euc 2) ex2Epsilon
    · have hz_norm : ‖z‖ < 0.2 := by
        rw [Metric.mem_ball, dist_zero_right] at hz; rwa [ex2Epsilon_def] at hz
      have hinf : Metric.infDist (x - z) ex2YRidge ≤ 1 := by
        calc Metric.infDist (x - z) ex2YRidge
            ≤ dist (x - z) ex2NodeBranch :=
              Metric.infDist_le_dist_of_mem ex2NodeBranch_mem_ex2YRidge_inter_preyDomain.1
          _ = ‖(x - ex2NodeBranch) - z‖ := by rw [dist_eq_norm, sub_right_comm]
          _ ≤ ‖x - ex2NodeBranch‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ 1 := by linarith
      exact (mul_le_mul_of_nonneg_left hinf (hφ_nonneg z)).trans (mul_one _).le
    · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_tsupp hm), zero_mul]
  rw [ex2RidgeConvolution_eq_integral_sub]
  exact (integral_mono (integrable_ex2RidgeConvolution_integrand hφ_cont hφ_supp x)
    (hφ_cont.integrable_of_hasCompactSupport hφ_supp) hle).trans_eq hφ_int

/-- Existence of a smooth, non-negative, unit-mass mollifier $\varphi_\epsilon : \mathbb{R}^2 \to
\mathbb{R}$ centered at the origin with topological support inside $B_\epsilon(0)$ for
$\epsilon = 0.2$. -/
theorem exists_ex2_mollifier_kernel :
    ∃ φ_ε : Euc 2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ_ε ∧ HasCompactSupport φ_ε ∧
      tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon ∧
      (∀ z : Euc 2, 0 ≤ φ_ε z) ∧ ∫ z, φ_ε z = 1 := by
  have hε : (0 : ℝ) < ex2Epsilon := by rw [ex2Epsilon_def]; norm_num
  obtain ⟨g, hgs, hgc, hg, hg_Icc, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : Euc 2)) hε))
  have hg_nonneg : ∀ z : Euc 2, 0 ≤ g z := fun z => (hg_Icc (Set.mem_range_self z)).1
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp (hg.continuous.continuousAt (x := (0 : Euc 2))) (1 / 2 : ℝ)
      (by norm_num)
  have hball_lt_top : volume (Metric.ball (0 : Euc 2) r) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hball_pos : 0 < (volume (Metric.ball (0 : Euc 2) r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc 2) hr_pos).ne' hball_lt_top.ne
  let low : Euc 2 → ℝ := (Metric.ball (0 : Euc 2) r).indicator (fun _ => (1 / 2 : ℝ))
  have hlow_int : Integrable low :=
    (integrableOn_const (hs := hball_lt_top.ne)).integrable_indicator
      Metric.isOpen_ball.measurableSet
  have hlow_le : ∀ z : Euc 2, low z ≤ g z := fun z => by
    dsimp only [low]; by_cases hz : z ∈ Metric.ball (0 : Euc 2) r
    · rw [Set.indicator_of_mem hz]
      have hd : dist (g z) (g 0) < 1 / 2 := hr_ball (Metric.mem_ball.mp hz)
      rw [hg0, Real.dist_eq, abs_lt] at hd; linarith
    · rw [Set.indicator_of_notMem hz]; exact hg_nonneg z
  have hint_pos : 0 < ∫ z, g z := by
    have hlow_val : ∫ z, low z = (volume (Metric.ball (0 : Euc 2) r)).toReal * (1 / 2 : ℝ) := by
      dsimp only [low]; rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
        smul_eq_mul, Measure.real]
    have hle := integral_mono hlow_int hg_int hlow_le; rw [hlow_val] at hle; linarith
  let c : ℝ := (∫ z, g z)⁻¹; have hc_pos : 0 < c := inv_pos.mpr hint_pos
  refine ⟨fun z => c * g z, contDiff_const.mul hg, hgc.mul_left,
    (tsupport_mul_subset_right (f := fun _ => c) (g := g)).trans hgs,
    fun z => mul_nonneg hc_pos.le (hg_nonneg z), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hint_pos.ne']

/-- Spatial growth-rate coefficient $r(x)$ on $\Omega = \Omega_1 \cup \Omega_2$, equal to
$c_0 + \delta \langle \mathbf{c}, x\rangle - (\varphi_\epsilon * \mathrm{dist}(\cdot, Y))(x)$ for
$x \in \Omega_1$, $-r_0$ for $x \in \Omega_2$, and $0$ outside $\Omega$. -/
def ex2GrowthRate (c₀ δ r₀ : ℝ) (c_vec : Euc 2) (φ_ε : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  (ex2PreyDomain : Set (Euc 2)).indicator
    (fun z => c₀ + δ * ⟪c_vec, z⟫_ℝ - ex2RidgeConvolution φ_ε z) x +
    (ex2PredDomain : Set (Euc 2)).indicator (fun _ => -r₀) x
/-- Definitional unfolding of `ex2GrowthRate`. -/
theorem ex2GrowthRate_def (c₀ δ r₀ : ℝ) (c_vec : Euc 2) (φ_ε : Euc 2 → ℝ) (x : Euc 2) :
    ex2GrowthRate c₀ δ r₀ c_vec φ_ε x =
      (ex2PreyDomain : Set (Euc 2)).indicator
        (fun z => c₀ + δ * ⟪c_vec, z⟫_ℝ - ex2RidgeConvolution φ_ε z) x +
        (ex2PredDomain : Set (Euc 2)).indicator (fun _ => -r₀) x := by rfl
/-- Evaluation of `ex2GrowthRate` on the prey domain $\Omega_1$. -/
@[simp, grind =] theorem ex2GrowthRate_of_mem_preyDomain (c₀ δ r₀ : ℝ) (c_vec : Euc 2)
    (φ_ε : Euc 2 → ℝ) {x : Euc 2} (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) :
    ex2GrowthRate c₀ δ r₀ c_vec φ_ε x =
      c₀ + δ * ⟪c_vec, x⟫_ℝ - ∫ y, φ_ε (x - y) * Metric.infDist y ex2YRidge := by
  rw [ex2GrowthRate_def, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (notMem_ex2PredDomain_of_mem_preyDomain hx), add_zero,
    ex2RidgeConvolution_def]
/-- Evaluation of `ex2GrowthRate` on the predator domain $\Omega_2$. -/
@[simp, grind =] theorem ex2GrowthRate_of_mem_predDomain (c₀ δ r₀ : ℝ) (c_vec : Euc 2)
    (φ_ε : Euc 2 → ℝ) {x : Euc 2} (hx : x ∈ (ex2PredDomain : Set (Euc 2))) :
    ex2GrowthRate c₀ δ r₀ c_vec φ_ε x = -r₀ := by
  rw [ex2GrowthRate_def, Set.indicator_of_notMem (notMem_ex2PreyDomain_of_mem_predDomain hx),
    Set.indicator_of_mem hx, zero_add]

/-- Pointwise bound $|r(x)| \le 2$ for Example 2's growth rate across $\mathbb{R}^2$. -/
theorem abs_ex2GrowthRate_le_two {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) (x : Euc 2) :
    |ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x| ≤ 2 := by
  by_cases hx1 : x ∈ (ex2PreyDomain : Set (Euc 2))
  · have hval : ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x =
        ex2C0 + ex2Delta * ⟪ex2DirVec, x⟫_ℝ - ex2RidgeConvolution φ_ε x := by
      rw [ex2GrowthRate_of_mem_preyDomain _ _ _ _ φ_ε hx1, ex2RidgeConvolution_def]
    have hinner : ⟪ex2DirVec, x⟫_ℝ = x 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        ex2DirVec_def]
      simp
    have hx_coord := (mem_ex2PreyDomain_iff x).mp hx1 1
    have hconv_nn := ex2RidgeConvolution_nonneg hφ_nonneg x
    have hconv_le :=
      ex2RidgeConvolution_le_one_of_mem_preyDomain hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int hx1
    rw [hval, hinner, ex2C0_def, ex2Delta_def, abs_le]
    constructor <;> linarith [hx_coord.1, hx_coord.2]
  · by_cases hx2 : x ∈ (ex2PredDomain : Set (Euc 2))
    · rw [ex2GrowthRate_of_mem_predDomain _ _ _ _ φ_ε hx2, ex2R0_def]; norm_num
    · rw [ex2GrowthRate_def, Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]
      norm_num

/-- Measurability of `ex2GrowthRate` when the mollifier convolution is continuous. -/
theorem measurable_ex2GrowthRate (c₀ δ r₀ : ℝ) (c_vec : Euc 2) {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    Measurable (ex2GrowthRate c₀ δ r₀ c_vec φ_ε) := by
  have hcont_prey :
      Continuous (fun z : Euc 2 => c₀ + δ * ⟪c_vec, z⟫_ℝ - ex2RidgeConvolution φ_ε z) :=
    (continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))).sub
      (continuous_ex2RidgeConvolution hφ_cont hφ_supp hφ_nonneg hφ_int)
  exact (hcont_prey.measurable.indicator ex2PreyDomain.isOpen.measurableSet).add
    (measurable_const.indicator ex2PredDomain.isOpen.measurableSet)

/-- Almost-everywhere strong measurability of `ex2GrowthRate` on `domainMeasure ex2Domain`. -/
theorem aestronglyMeasurable_ex2GrowthRate (c₀ δ r₀ : ℝ) (c_vec : Euc 2) {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    AEStronglyMeasurable (ex2GrowthRate c₀ δ r₀ c_vec φ_ε) (domainMeasure ex2Domain) :=
  (measurable_ex2GrowthRate c₀ δ r₀ c_vec hφ_cont hφ_supp hφ_nonneg hφ_int).aestronglyMeasurable

/-- Quadratic $L^2(\Omega)$ bound $|\int_\Omega r(x) u(x)^2\,\mathrm{d}x| \le 2 \|u\|^2$ for
Example 2's growth rate. -/
theorem ex2GrowthRate_l2_bound {φ_ε : Euc 2 → ℝ}
    (hφ_cont : Continuous φ_ε) (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1)
    (u : L2Scalar 2 ex2Domain) :
    |∫ x, ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x * (u x * u x)
      ∂(domainMeasure ex2Domain)| ≤ 2 * ‖u‖ ^ 2 := by
  have hpt : ∀ x, ⟪u x, u x⟫_ℝ = u x * u x := fun x => by
    rw [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, abs_mul_abs_self]
  have hint_u2 : Integrable (fun x => u x * u x) (domainMeasure ex2Domain) :=
    (L2.integrable_inner (𝕜 := ℝ) u u).congr (Eventually.of_forall hpt)
  have hr_meas := aestronglyMeasurable_ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec
    hφ_cont hφ_supp hφ_nonneg hφ_int
  have hint_ru2 :
      Integrable (fun x => ‖ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x * (u x * u x)‖)
        (domainMeasure ex2Domain) :=
    (hint_u2.bdd_mul (c := 2) hr_meas (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_ex2GrowthRate_le_two hφ_cont hφ_supp hφ_tsupp hφ_nonneg
        hφ_int x)).norm
  have h1 : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [L2.inner_def] at h1
  have h2 : ∫ x, 2 * (u x * u x) ∂(domainMeasure ex2Domain) = 2 * ‖u‖ ^ 2 := by
    rw [integral_const_mul, ← h1]
    exact congrArg (2 * ·) (integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm))
  calc |∫ x, ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x * (u x * u x)
          ∂(domainMeasure ex2Domain)|
      = ‖∫ x, ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x * (u x * u x)
          ∂(domainMeasure ex2Domain)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε x * (u x * u x)‖
          ∂(domainMeasure ex2Domain) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, 2 * (u x * u x) ∂(domainMeasure ex2Domain) := by
        refine integral_mono hint_ru2 (hint_u2.const_mul 2) fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_self_nonneg (u x))]
        exact mul_le_mul_of_nonneg_right
          (abs_ex2GrowthRate_le_two hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int x)
          (mul_self_nonneg (u x))
    _ = 2 * ‖u‖ ^ 2 := h2

/-- Indicator function $\mathbf{1}_{\Omega_1} : \mathbb{R}^2 \to \mathbb{R}$ of $\Omega_1$. -/
def ex2PreyIndicator (x : Euc 2) : ℝ :=
  (ex2PreyDomain : Set (Euc 2)).indicator (fun _ => (1 : ℝ)) x
/-- Definitional unfolding of `ex2PreyIndicator`. -/
theorem ex2PreyIndicator_def (x : Euc 2) :
    ex2PreyIndicator x = (ex2PreyDomain : Set (Euc 2)).indicator (fun _ => (1 : ℝ)) x := by rfl
/-- Indicator function $\mathbf{1}_{\Omega_2} : \mathbb{R}^2 \to \mathbb{R}$ of $\Omega_2$. -/
def ex2PredIndicator (x : Euc 2) : ℝ :=
  (ex2PredDomain : Set (Euc 2)).indicator (fun _ => (1 : ℝ)) x
/-- Definitional unfolding of `ex2PredIndicator`. -/
theorem ex2PredIndicator_def (x : Euc 2) :
    ex2PredIndicator x = (ex2PredDomain : Set (Euc 2)).indicator (fun _ => (1 : ℝ)) x := by rfl
/-- Value of $\mathbf{1}_{\Omega_1}$ inside $\Omega_1$. -/
@[simp] theorem ex2PreyIndicator_of_mem {x : Euc 2}
    (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) : ex2PreyIndicator x = 1 := Set.indicator_of_mem hx _
/-- Value of $\mathbf{1}_{\Omega_1}$ outside $\Omega_1$. -/
@[simp] theorem ex2PreyIndicator_of_notMem {x : Euc 2}
    (hx : x ∉ (ex2PreyDomain : Set (Euc 2))) : ex2PreyIndicator x = 0 :=
  Set.indicator_of_notMem hx _
/-- Value of $\mathbf{1}_{\Omega_2}$ inside $\Omega_2$. -/
@[simp] theorem ex2PredIndicator_of_mem {x : Euc 2}
    (hx : x ∈ (ex2PredDomain : Set (Euc 2))) : ex2PredIndicator x = 1 := Set.indicator_of_mem hx _
/-- Value of $\mathbf{1}_{\Omega_2}$ outside $\Omega_2$. -/
@[simp] theorem ex2PredIndicator_of_notMem {x : Euc 2}
    (hx : x ∉ (ex2PredDomain : Set (Euc 2))) : ex2PredIndicator x = 0 :=
  Set.indicator_of_notMem hx _
/-- Measurability of $\mathbf{1}_{\Omega_1}$. -/
theorem measurable_ex2PreyIndicator : Measurable ex2PreyIndicator :=
  measurable_const.indicator ex2PreyDomain.isOpen.measurableSet
/-- Measurability of $\mathbf{1}_{\Omega_2}$. -/
theorem measurable_ex2PredIndicator : Measurable ex2PredIndicator :=
  measurable_const.indicator ex2PredDomain.isOpen.measurableSet
/-- Pointwise bound $|\mathbf{1}_{\Omega_1}(x)| \le 1$. -/
theorem abs_ex2PreyIndicator_le_one (x : Euc 2) : |ex2PreyIndicator x| ≤ 1 := by
  by_cases hx : x ∈ (ex2PreyDomain : Set (Euc 2)) <;> simp [hx]
/-- Pointwise bound $|\mathbf{1}_{\Omega_2}(x)| \le 1$. -/
theorem abs_ex2PredIndicator_le_one (x : Euc 2) : |ex2PredIndicator x| ≤ 1 := by
  by_cases hx : x ∈ (ex2PredDomain : Set (Euc 2)) <;> simp [hx]

/-- Predator-prey interaction kernel $\alpha(x, y)$: $-\gamma$ on $\Omega_1 \times \Omega_2$,
$\beta$ on $\Omega_2 \times \Omega_1$, and $0$ otherwise. -/
def ex2InteractionAlpha (γ β : ℝ) (x y : Euc 2) : ℝ :=
  -γ * ex2PreyIndicator x * ex2PredIndicator y +
    β * ex2PredIndicator x * ex2PreyIndicator y
/-- Definitional unfolding of `ex2InteractionAlpha`. -/
theorem ex2InteractionAlpha_def (γ β : ℝ) (x y : Euc 2) :
    ex2InteractionAlpha γ β x y =
      -γ * ex2PreyIndicator x * ex2PredIndicator y +
        β * ex2PredIndicator x * ex2PreyIndicator y := by rfl
/-- On $\Omega_1 \times \Omega_2$, `ex2InteractionAlpha` evaluates to $-\gamma$. -/
@[simp, grind =] theorem ex2InteractionAlpha_prey_pred (γ β : ℝ) {x y : Euc 2}
    (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) (hy : y ∈ (ex2PredDomain : Set (Euc 2))) :
    ex2InteractionAlpha γ β x y = -γ := by
  simp [ex2InteractionAlpha, hx, hy, notMem_ex2PredDomain_of_mem_preyDomain hx]
/-- On $\Omega_2 \times \Omega_1$, `ex2InteractionAlpha` evaluates to $\beta$. -/
@[simp, grind =] theorem ex2InteractionAlpha_pred_prey (γ β : ℝ) {x y : Euc 2}
    (hx : x ∈ (ex2PredDomain : Set (Euc 2))) (hy : y ∈ (ex2PreyDomain : Set (Euc 2))) :
    ex2InteractionAlpha γ β x y = β := by
  simp [ex2InteractionAlpha, hx, hy, notMem_ex2PreyDomain_of_mem_predDomain hx]
/-- Intra-prey interaction vanishes: $\alpha(x, y) = 0$ on $\Omega_1 \times \Omega_1$. -/
@[simp, grind =] theorem ex2InteractionAlpha_prey_prey (γ β : ℝ) {x y : Euc 2}
    (hx : x ∈ (ex2PreyDomain : Set (Euc 2))) (hy : y ∈ (ex2PreyDomain : Set (Euc 2))) :
    ex2InteractionAlpha γ β x y = 0 := by
  simp [ex2InteractionAlpha, notMem_ex2PredDomain_of_mem_preyDomain hx,
    notMem_ex2PredDomain_of_mem_preyDomain hy]
/-- Intra-predator interaction vanishes: $\alpha(x, y) = 0$ on $\Omega_2 \times \Omega_2$. -/
@[simp, grind =] theorem ex2InteractionAlpha_pred_pred (γ β : ℝ) {x y : Euc 2}
    (hx : x ∈ (ex2PredDomain : Set (Euc 2))) (hy : y ∈ (ex2PredDomain : Set (Euc 2))) :
    ex2InteractionAlpha γ β x y = 0 := by
  simp [ex2InteractionAlpha, notMem_ex2PreyDomain_of_mem_predDomain hx,
    notMem_ex2PreyDomain_of_mem_predDomain hy]

/-- Measurability of the product interaction kernel $(x, y) \mapsto \alpha(x, y)$. -/
theorem measurable_ex2InteractionAlpha (γ β : ℝ) :
    Measurable (fun p : Euc 2 × Euc 2 => ex2InteractionAlpha γ β p.1 p.2) :=
  ((measurable_const.mul (measurable_ex2PreyIndicator.comp measurable_fst)).mul
    (measurable_ex2PredIndicator.comp measurable_snd)).add
    ((measurable_const.mul (measurable_ex2PredIndicator.comp measurable_fst)).mul
      (measurable_ex2PreyIndicator.comp measurable_snd))

/-- Uniform pointwise bound $|\alpha(x, y)| \le 8$ for Example 2's interaction kernel. -/
theorem abs_ex2InteractionAlpha_le (x y : Euc 2) :
    |ex2InteractionAlpha ex2Gamma ex2Beta x y| ≤ 8 := by
  rw [ex2InteractionAlpha_def, ex2Gamma_def, ex2Beta_def]
  by_cases hx1 : x ∈ (ex2PreyDomain : Set (Euc 2))
  · have hx2 := notMem_ex2PredDomain_of_mem_preyDomain hx1
    by_cases hy2 : y ∈ (ex2PredDomain : Set (Euc 2)) <;> simp [hx1, hx2, hy2]; norm_num
  · by_cases hx2 : x ∈ (ex2PredDomain : Set (Euc 2)) <;>
      by_cases hy1 : y ∈ (ex2PreyDomain : Set (Euc 2)) <;>
      simp [hx1, hx2, hy1]; norm_num

/-- Zero local self-limitation coefficient $b(x, t) = 0$. -/
def ex2LimitationB (_x : Euc 2) (_t : ℝ) : ℝ := 0
/-- Definitional unfolding of `ex2LimitationB`. -/
theorem ex2LimitationB_def (x : Euc 2) (t : ℝ) : ex2LimitationB x t = 0 := by rfl
/-- Constant isotropic diffusion tensor $g(x, t) = 2 \times 10^{-6} I_2$. -/
def ex2DiffusionG (_x : Euc 2) (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2e-6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Definitional unfolding of `ex2DiffusionG`. -/
theorem ex2DiffusionG_def (x : Euc 2) (t : ℝ) :
    ex2DiffusionG x t = (2e-6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-! ### Step coefficient package (`StepCoeff`) for Example 2 -/

/-- Concrete `StepCoeff 2 ex2Domain` package for any continuous, compactly supported, non-negative,
unit-mass mollifier $\varphi_\epsilon$ supported in $B_{0.2}(0)$, with $\tau = 10^{-3}$,
$r = \mathrm{ex2GrowthRate}$, $b = 0$, $\alpha = \mathrm{ex2InteractionAlpha}$,
$g = 2 \times 10^{-6} I_2$, $R = R_{\max} = 2$, $\alpha_{\max} = 8$, and
$G = G_{\max} = 2 \times 10^{-6}$. -/
def ex2StepCoeff (φ_ε : Euc 2 → ℝ) (hφ_cont : Continuous φ_ε)
    (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    StepCoeff 2 ex2Domain where
  τ := ex2TauMicro
  τ_pos := by rw [ex2TauMicro_def]; norm_num
  r := ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec φ_ε
  b := fun x => ex2LimitationB x 0
  α := fun p => ex2InteractionAlpha ex2Gamma ex2Beta p.1 p.2
  g := fun x => ex2DiffusionG x 0
  f := 0
  R := 2
  R_pos := by norm_num
  R_max := 2
  R_max_nonneg := by norm_num
  B_max := 0
  B_max_nonneg := le_rfl
  α_max := 8
  α_max_nonneg := by norm_num
  G := 2e-6
  G_pos := by norm_num
  G_max := 2e-6
  G_le_G_max := le_rfl
  r_measurable := aestronglyMeasurable_ex2GrowthRate ex2C0 ex2Delta ex2R0 ex2DirVec
    hφ_cont hφ_supp hφ_nonneg hφ_int
  r_bound := fun x _ => abs_ex2GrowthRate_le_two hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int x
  r_l2_bound := ex2GrowthRate_l2_bound hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int
  b_measurable := aestronglyMeasurable_const
  b_bound := fun _ _ => by rw [ex2LimitationB_def]; norm_num
  α_measurable := (measurable_ex2InteractionAlpha ex2Gamma ex2Beta).aestronglyMeasurable
  α_bound := fun p _ => abs_ex2InteractionAlpha_le p.1 p.2
  γ_pos := by rw [ex2TauMicro_def]; norm_num
  g_measurable := aestronglyMeasurable_const
  g_symm := fun _ _ => Matrix.isSymm_one.smul (2e-6 : ℝ)
  g_elliptic := fun _ _ ζ => by
    rw [ex2DiffusionG_def]
    have h := real_inner_self_eq_norm_sq ζ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, h]
  g_upper := fun _ _ η ζ => by
    rw [ex2DiffusionG_def]
    have h := abs_real_inner_le_norm ζ η
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm ‖ζ‖ ‖η‖] at h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2e-6), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Coercivity constant $\gamma = 1 - 2 \times 10^{-3}$ of `ex2StepCoeff`. -/
@[simp, grind =] theorem ex2StepCoeff_γ (φ_ε : Euc 2 → ℝ) (hφ_cont : Continuous φ_ε)
    (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    (ex2StepCoeff φ_ε hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int).γ = 998 / 1000 := by
  rw [StepCoeff.γ_def]; dsimp only [ex2StepCoeff]; rw [ex2TauMicro_def]; norm_num

/-- Time increment $\tau = 10^{-3}$ of `ex2StepCoeff`. -/
@[simp, grind =] theorem ex2StepCoeff_τ (φ_ε : Euc 2 → ℝ) (hφ_cont : Continuous φ_ε)
    (hφ_supp : HasCompactSupport φ_ε)
    (hφ_tsupp : tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon)
    (hφ_nonneg : ∀ z : Euc 2, 0 ≤ φ_ε z) (hφ_int : ∫ z, φ_ε z = 1) :
    (ex2StepCoeff φ_ε hφ_cont hφ_supp hφ_tsupp hφ_nonneg hφ_int).τ = 1e-3 := by
  dsimp only [ex2StepCoeff]; rw [ex2TauMicro_def]

/-- Existence of a smooth, compactly supported, non-negative unit-mass mollifier supported in
$B_\epsilon(0)$ together with a concrete `StepCoeff 2 ex2Domain` package for Example 2. -/
theorem exists_ex2StepCoeff :
    ∃ φ_ε : Euc 2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ_ε ∧ HasCompactSupport φ_ε ∧
      tsupport φ_ε ⊆ Metric.ball (0 : Euc 2) ex2Epsilon ∧
      (∀ z : Euc 2, 0 ≤ φ_ε z) ∧ (∫ z, φ_ε z = 1) ∧ Nonempty (StepCoeff 2 ex2Domain) := by
  obtain ⟨φ_ε, hcont, hsupp, htsupp, hnonneg, hint⟩ := exists_ex2_mollifier_kernel
  exact ⟨φ_ε, hcont, hsupp, htsupp, hnonneg, hint,
    ⟨ex2StepCoeff φ_ε hcont.continuous hsupp htsupp hnonneg hint⟩⟩

end Papers.arxiv_2102_04746
