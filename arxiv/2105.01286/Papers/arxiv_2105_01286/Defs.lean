module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Fu, Lei Xing, Stephen Boyd, "Operator
   Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics", arXiv:2105.01286
   (v1), https://arxiv.org/abs/2105.01286. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Dose Maps, Dose Penalties, and Discrete-Time Health Dynamics

This module formalizes the dose-deposition and health-dynamics primitives from Section 2
(``) of Fu, Xing, and Boyd (arXiv:2105.01286v2), covering the linear dose map,
quadratic and extended-real dose penalties, previous-session indexing, discrete-time health
trajectories bridged to `Dynamics.stateRollout`, and the linear-quadratic (LQ) cell survival
transition map.

## Main declarations

* `Papers.arxiv_2105_01286.doseMap`: linear dose deposition map $d_t = A_t b_t$.
* `Papers.arxiv_2105_01286.hadamardSq`: elementwise square $d_t^{\circ 2} = d_t \odot d_t$.
* `Papers.arxiv_2105_01286.quadDosePenalty`: separable quadratic session dose penalty
  $\phi_t(d_t) = \theta_t^T d_t + \xi_t^T d_t^{\circ 2}$.
* `Papers.arxiv_2105_01286.totalDosePenalty`: cumulative extended-real dose penalty
  $\phi(d) = \sum_{t=1}^T \phi_t(d_t)$.
* `Papers.arxiv_2105_01286.prevHealth`, `Papers.arxiv_2105_01286.IsHealthTrajectory`, and
  `Papers.arxiv_2105_01286.rolloutHealth`: discrete-time health dynamics
  $h_t = f_t(h_{t-1}, d_t)$ and recursive rollout bridged to `Dynamics.stateRollout`.
* `Papers.arxiv_2105_01286.lqHealthStep`: LQ transition map
  $f_{t,i}(h_{t-1}, d_t) = h_{t-1,i} - \alpha_{t,i} d_{t,i} - \beta_{t,i} d_{t,i}^2 + \gamma_{t,i}$.

## Source correspondence

* Section 2 (``): `doseMap`, `hadamardSq`, `quadDosePenalty`, `totalDosePenalty`,
  Equation (1) (``: `prevHealth`, `IsHealthTrajectory`, `rolloutHealth`,
  `rolloutHealth_eq_stateRollout_succ`), and Equation (2) (``:
  `lqHealthStep`, `concaveOn_lqHealthStep_coord`, `lqHealthStep_zero_beta_combo`).
-/

public section

noncomputable section

namespace PaperLib
end PaperLib

namespace Papers.arxiv_2105_01286

open Finset PaperLib

/-! ### Section 2: Anatomy, Doses, and Dose Penalties -/

section DoseAndPenalty

variable {T K n : ℕ}

/-- The linear dose map $d_t = A_t b_t$ assigning the radiation dose received by each of the $K$
anatomical structures from $n$ beam intensities $b_t$ via the physical dose deposition matrix
$A_t \in \mathbb{R}^{K \times n}$. -/
def doseMap (A : Matrix (Fin K) (Fin n) ℝ) (b : Fin n → ℝ) : Fin K → ℝ := A.mulVec b

/-- Definitional unfolding of `doseMap`. -/
theorem doseMap_def (A : Matrix (Fin K) (Fin n) ℝ) (b : Fin n → ℝ) :
    doseMap A b = A.mulVec b := by rfl

@[simp, grind =]
theorem doseMap_apply (A : Matrix (Fin K) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin K) :
    doseMap A b i = ∑ j : Fin n, A i j * b j := by rfl

@[simp, grind =]
theorem doseMap_zero (A : Matrix (Fin K) (Fin n) ℝ) : doseMap A 0 = 0 := by
  rw [doseMap_def, Matrix.mulVec_zero]

/-- Additivity of the linear dose map $b_t \mapsto A_t b_t$. -/
theorem doseMap_add (A : Matrix (Fin K) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) :
    doseMap A (b₁ + b₂) = doseMap A b₁ + doseMap A b₂ := by
  rw [doseMap_def, Matrix.mulVec_add, ← doseMap_def, ← doseMap_def]

/-- Scalar homogeneity of the linear dose map $b_t \mapsto A_t b_t$. -/
theorem doseMap_smul (A : Matrix (Fin K) (Fin n) ℝ) (c : ℝ) (b : Fin n → ℝ) :
    doseMap A (c • b) = c • doseMap A b := by
  rw [doseMap_def, Matrix.mulVec_smul, ← doseMap_def]

/-- When the dose deposition matrix $A_t$ and beam intensity vector $b_t$ are componentwise
nonnegative, the resulting structure dose vector $d_t = A_t b_t$ is componentwise nonnegative. -/
theorem doseMap_nonneg {A : Matrix (Fin K) (Fin n) ℝ} {b : Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ j, 0 ≤ b j) (i : Fin K) : 0 ≤ doseMap A b i := by
  rw [doseMap_apply]
  exact sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hb j)

/-- Elementwise (Hadamard) square $d_t^{\circ 2} = d_t \odot d_t$ of a structure dose vector
$d_t \in \mathbb{R}^K$. -/
def hadamardSq (d : Fin K → ℝ) : Fin K → ℝ := fun i ↦ (d i) ^ 2

/-- Definitional unfolding of `hadamardSq`. -/
theorem hadamardSq_def (d : Fin K → ℝ) : hadamardSq d = fun i ↦ (d i) ^ 2 := by rfl

@[simp, grind =]
theorem hadamardSq_apply (d : Fin K → ℝ) (i : Fin K) : hadamardSq d i = (d i) ^ 2 := by rfl

@[simp, grind =]
theorem hadamardSq_zero : hadamardSq (0 : Fin K → ℝ) = 0 := by ext i; simp [hadamardSq_apply]

/-- Every component of the elementwise square $d_t^{\circ 2}$ is nonnegative. -/
theorem hadamardSq_nonneg (d : Fin K → ℝ) (i : Fin K) : 0 ≤ hadamardSq d i := by
  rw [hadamardSq_apply]; exact sq_nonneg (d i)

/-- The separable quadratic session dose penalty
$\phi_t(d_t) = \theta_t^T d_t + \xi_t^T d_t^{\circ 2} =
\sum_{i=1}^K (\theta_{t,i} d_{t,i} + \xi_{t,i} d_{t,i}^2)$. -/
def quadDosePenalty (θ ξ d : Fin K → ℝ) : ℝ := ∑ i : Fin K, (θ i * d i + ξ i * (d i) ^ 2)

/-- Definitional unfolding of `quadDosePenalty`. -/
theorem quadDosePenalty_def (θ ξ d : Fin K → ℝ) :
    quadDosePenalty θ ξ d = ∑ i : Fin K, (θ i * d i + ξ i * (d i) ^ 2) := by rfl

@[simp, grind =]
theorem quadDosePenalty_apply (θ ξ d : Fin K → ℝ) :
    quadDosePenalty θ ξ d = ∑ i : Fin K, (θ i * d i + ξ i * (d i) ^ 2) := by rfl

/-- Zero-dose evaluation of `quadDosePenalty`. -/
theorem quadDosePenalty_zero (θ ξ : Fin K → ℝ) : quadDosePenalty θ ξ 0 = 0 := by
  simp [quadDosePenalty_apply]

/-- If the linear weights $\theta$, quadratic weights $\xi$, and doses $d$ are componentwise
nonnegative, then the quadratic dose penalty $\phi_t(d)$ is nonnegative. -/
theorem quadDosePenalty_nonneg_of_nonneg {θ ξ d : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hξ : ∀ i, 0 ≤ ξ i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ quadDosePenalty θ ξ d := by
  rw [quadDosePenalty_apply]
  exact Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (hθ i) (hd i)) (mul_nonneg (hξ i) (sq_nonneg (d i)))

/-- For componentwise nonnegative quadratic weights $\xi_t \in \mathbb{R}_+^K$, the quadratic
session dose penalty $\phi_t(d_t) = \theta_t^T d_t + \xi_t^T d_t^{\circ 2}$ is convex on
$\mathbb{R}^K$. -/
theorem convexOn_quadDosePenalty {θ ξ : Fin K → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    ConvexOn ℝ Set.univ (quadDosePenalty θ ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadDosePenalty_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hb_eq : b = 1 - a := by linarith
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff :
      a * (θ i * x i + ξ i * x i ^ 2) + b * (θ i * y i + ξ i * y i ^ 2) -
        (θ i * (a * x i + b * y i) + ξ i * (a * x i + b * y i) ^ 2) =
      ξ i * a * b * (x i - y i) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ ξ i * a * b * (x i - y i) ^ 2 := by have := hξ i; positivity
  linarith

/-- The cumulative dose penalty $\phi(d) = \sum_{t=1}^T \phi_t(d_t)$ across all $T$ treatment
sessions for extended-real session dose penalties $\phi_t : \mathbb{R}^K \to \overline{\mathbb{R}}$.
-/
def totalDosePenalty (φ : Fin T → (Fin K → ℝ) → EReal) (d : Fin T → Fin K → ℝ) : EReal :=
  ∑ t : Fin T, φ t (d t)

/-- Definitional unfolding of `totalDosePenalty`. -/
theorem totalDosePenalty_def (φ : Fin T → (Fin K → ℝ) → EReal) (d : Fin T → Fin K → ℝ) :
    totalDosePenalty φ d = ∑ t : Fin T, φ t (d t) := by rfl

@[simp, grind =]
theorem totalDosePenalty_apply (φ : Fin T → (Fin K → ℝ) → EReal) (d : Fin T → Fin K → ℝ) :
    totalDosePenalty φ d = ∑ t : Fin T, φ t (d t) := by rfl

/-- Real-valued specialization of `totalDosePenalty`. -/
theorem totalDosePenalty_coe (φ : Fin T → (Fin K → ℝ) → ℝ) (d : Fin T → Fin K → ℝ) :
    totalDosePenalty (fun t x ↦ (φ t x : EReal)) d = ((∑ t : Fin T, φ t (d t) : ℝ) : EReal) := by
  rw [totalDosePenalty_apply, EReal.coe_finsetSum]

private theorem finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf i (Finset.mem_insert_self i s), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

private theorem finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {i : ι} (his : i ∈ s) (htop : f i = ⊤) :
    ∑ j ∈ s, f j = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd his (Finset.notMem_empty i)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    rcases Finset.mem_insert.mp his with rfl | his'
    · rw [htop, EReal.top_add_of_ne_bot
        (finset_sum_ne_bot s fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))]
    · rw [ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)) his',
        EReal.add_top_of_ne_bot (hbot k (Finset.mem_insert_self k s))]

/-- If no session penalty takes $-\infty$, then the cumulative dose penalty never takes $-\infty$.
-/
theorem totalDosePenalty_ne_bot {φ : Fin T → (Fin K → ℝ) → EReal} (hbot : ∀ t x, φ t x ≠ ⊥)
    (d : Fin T → Fin K → ℝ) : totalDosePenalty φ d ≠ ⊥ := by
  rw [totalDosePenalty_apply]
  exact finset_sum_ne_bot Finset.univ fun t _ ↦ hbot t (d t)

/-- If no session dose penalty takes $-\infty$ and each is finite at `d t`, then the cumulative
dose penalty is finite at `d` and equals the sum of real representatives. -/
theorem totalDosePenalty_ne_top {φ : Fin T → (Fin K → ℝ) → EReal} (hbot : ∀ t x, φ t x ≠ ⊥)
    {d : Fin T → Fin K → ℝ} : totalDosePenalty φ d ≠ ⊤ ↔ ∀ t : Fin T, φ t (d t) ≠ ⊤ := by
  rw [totalDosePenalty_apply]
  constructor
  · intro hne t ht
    exact hne
      (finset_sum_eq_top_of_mem Finset.univ (fun s _ ↦ hbot s (d s)) (Finset.mem_univ t) ht)
  · intro hne
    have heq : (∑ t : Fin T, φ t (d t)) = ((∑ t : Fin T, (φ t (d t)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun t _ ↦ (EReal.coe_toReal (hne t) (hbot t (d t))).symm
    rw [heq]
    exact EReal.coe_ne_top _

/-- If each session dose penalty $\phi_t$ has convex epigraph and never takes $-\infty$, then the
cumulative dose penalty $\phi(d) = \sum_{t=1}^T \phi_t(d_t)$ has convex epigraph on
$(\mathbb{R}^K)^T \times \mathbb{R}$. -/
theorem convex_epigraph_totalDosePenalty {φ : Fin T → (Fin K → ℝ) → EReal}
    (hbot : ∀ t x, φ t x ≠ ⊥)
    (hφ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : (Fin T → Fin K → ℝ) × ℝ | totalDosePenalty φ p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hnotTop₁ : ∀ t : Fin T, φ t (p₁.1 t) ≠ ⊤ :=
    (totalDosePenalty_ne_top hbot).mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁)
  have hnotTop₂ : ∀ t : Fin T, φ t (p₂.1 t) ≠ ⊤ :=
    (totalDosePenalty_ne_top hbot).mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂)
  have hstep : ∀ t : Fin T,
      φ t ((a • p₁.1 + b • p₂.1) t) ≤
        ((a * (φ t (p₁.1 t)).toReal + b * (φ t (p₂.1 t)).toReal : ℝ) : EReal) :=
    fun t ↦ TauCeti.le_coe_of_convex_epigraph (hφ t) (hnotTop₁ t) (hnotTop₂ t) ha hb hab
  have hsum :
      totalDosePenalty φ (a • p₁.1 + b • p₂.1) ≤
        ((∑ t : Fin T, (a * (φ t (p₁.1 t)).toReal + b * (φ t (p₂.1 t)).toReal) : ℝ) : EReal) := by
    rw [totalDosePenalty_apply, EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun t _ ↦ hstep t
  have hle1 : (∑ t : Fin T, (φ t (p₁.1 t)).toReal) ≤ p₁.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_finsetSum]
    simpa only [EReal.coe_toReal (hnotTop₁ _) (hbot _ _), totalDosePenalty_apply] using hp₁
  have hle2 : (∑ t : Fin T, (φ t (p₂.1 t)).toReal) ≤ p₂.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_finsetSum]
    simpa only [EReal.coe_toReal (hnotTop₂ _) (hbot _ _), totalDosePenalty_apply] using hp₂
  have hreal :
      ∑ t : Fin T, (a * (φ t (p₁.1 t)).toReal + b * (φ t (p₂.1 t)).toReal) ≤
        a * p₁.2 + b * p₂.2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)
  exact hsum.trans (EReal.coe_le_coe_iff.mpr hreal)

/-- Epigraph convexity criterion for real-valued functions coerced into `EReal`. -/
theorem convex_epigraph_coe_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] (u : E → ℝ) :
    Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ (p.2 : EReal)} ↔ ConvexOn ℝ Set.univ u := by
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set E)) (u := u)).symm
  convert h using 3 with p
  simp only [Set.mem_univ, ↓reduceIte]

end DoseAndPenalty

/-! ### Section 2: Health Dynamics (1) and Linear-Quadratic Model (2) -/

section HealthDynamics

variable {T K : ℕ}

/-- Previous-session health vector $h_{t-1}$ for session $t \in \{0, \ldots, T - 1\}$, returning
the initial health status $h_0$ when $t = 0$ and $h_{t-1}$ when $t > 0$. -/
def prevHealth (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ) (t : Fin T) : Fin K → ℝ :=
  if t.val = 0 then h₀ else h ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

/-- Definitional unfolding of `prevHealth`. -/
theorem prevHealth_def (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ) (t : Fin T) :
    prevHealth h₀ h t =
      if t.val = 0 then h₀
      else h ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ := by rfl

/-- At the first treatment session $t = 0$, `prevHealth` returns the initial health $h_0$. -/
theorem prevHealth_of_val_eq_zero (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    {t : Fin T} (ht : t.val = 0) : prevHealth h₀ h t = h₀ := by
  rw [prevHealth_def, ite_eq_left_iff.mpr (fun hne ↦ absurd ht hne)]

/-- At any session $t$ with $t > 0$, `prevHealth` returns $h_{t-1}$. -/
theorem prevHealth_of_val_pos (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    {t : Fin T} (ht : 0 < t.val) :
    prevHealth h₀ h t = h ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ := by
  rw [prevHealth_def, ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Nat.ne_of_gt ht))]

@[simp, grind =]
theorem prevHealth_zero (h₀ : Fin K → ℝ) (h : Fin (T + 1) → Fin K → ℝ) :
    prevHealth h₀ h 0 = h₀ :=
  prevHealth_of_val_eq_zero h₀ h rfl

@[simp, grind =]
theorem prevHealth_succ (h₀ : Fin K → ℝ) (h : Fin (T + 1) → Fin K → ℝ) (t : Fin T) :
    prevHealth h₀ h t.succ = h t.castSucc := by
  rw [prevHealth_of_val_pos h₀ h (Nat.succ_pos t.val)]
  congr 1

/-- Affine-combination linearity of `prevHealth` when $a + b = 1$. -/
theorem prevHealth_combo (h₀ : Fin K → ℝ) (h₁ h₂ : Fin T → Fin K → ℝ)
    {a b : ℝ} (hab : a + b = 1) (t : Fin T) :
    prevHealth h₀ (a • h₁ + b • h₂) t =
      a • prevHealth h₀ h₁ t + b • prevHealth h₀ h₂ t := by
  by_cases ht : t.val = 0
  · ext i
    simp only [prevHealth_of_val_eq_zero _ _ ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      h₀ i = (a + b) * h₀ i := by rw [hab, one_mul]
      _ = a * h₀ i + b * h₀ i := by ring
  · simp [prevHealth_of_val_pos _ _ (Nat.pos_of_ne_zero ht)]

/-- Updating a health trajectory at session $s$ does not affect the previous health at session $t$
whenever $s + 1 \neq t$. -/
theorem prevHealth_update_of_ne (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (s t : Fin T) (v : Fin K → ℝ) (hne : s.val + 1 ≠ t.val) :
    prevHealth h₀ (Function.update h s v) t = prevHealth h₀ h t := by
  by_cases ht : t.val = 0
  · simp [prevHealth_of_val_eq_zero _ _ ht]
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    rw [prevHealth_of_val_pos _ _ hpos, prevHealth_of_val_pos _ _ hpos]
    refine Function.update_of_ne ?_ v h
    intro hEq
    have hval : t.val - 1 = s.val := congrArg Fin.val hEq
    omega

/-- Updating a health trajectory at session $s$ sets the previous health at session $s + 1$ to the
updated value $v$. -/
theorem prevHealth_update_succ (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (s : Fin T) (v : Fin K → ℝ) (ht : s.val + 1 < T) :
    prevHealth h₀ (Function.update h s v) ⟨s.val + 1, ht⟩ = v := by
  rw [prevHealth_of_val_pos _ _ (Nat.succ_pos s.val)]
  have hEq :
      (⟨(s.val + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le (s.val + 1) 1) ht⟩ : Fin T) = s := by
    ext; simp
  rw [hEq, Function.update_self]

/-- Predicate stating that $h = (h_1, \ldots, h_T)$ satisfies the discrete-time health dynamics
$h_t = f_t(h_{t-1}, d_t)$ for $t = 1, \ldots, T$ from initial health status $h_0$. -/
def IsHealthTrajectory (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (d h : Fin T → Fin K → ℝ) : Prop :=
  ∀ t : Fin T, h t = f t (prevHealth h₀ h t) (d t)

/-- Definitional unfolding of `IsHealthTrajectory`. -/
theorem isHealthTrajectory_def (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) :
    IsHealthTrajectory h₀ f d h = ∀ t : Fin T, h t = f t (prevHealth h₀ h t) (d t) := by rfl

@[simp, grind =]
theorem isHealthTrajectory_iff (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) :
    IsHealthTrajectory h₀ f d h ↔ ∀ t : Fin T, h t = f t (prevHealth h₀ h t) (d t) := Iff.rfl

private def natStep (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (k : ℕ) (hPrev d : Fin K → ℝ) : Fin K → ℝ :=
  if hk : k < T then f ⟨k, hk⟩ hPrev d else hPrev

private def natSeq (d : Fin T → Fin K → ℝ) (k : ℕ) : Fin K → ℝ :=
  if hk : k < T then d ⟨k, hk⟩ else 0

/-- The unique health trajectory $h = (h_1, \ldots, h_T)$ obtained by rolling out the health
transition maps $h_t = f_t(h_{t-1}, d_t)$ via `Dynamics.stateRollout`. -/
def rolloutHealth (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (d : Fin T → Fin K → ℝ) (t : Fin T) : Fin K → ℝ :=
  Dynamics.stateRollout (natStep f) h₀ (natSeq d) (t.val + 1)

/-- Bridge relating `rolloutHealth` at session `t` to `Dynamics.stateRollout` at step `t.val + 1`.
-/
theorem rolloutHealth_eq_stateRollout_succ (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (d : Fin T → Fin K → ℝ) (t : Fin T) :
    rolloutHealth h₀ f d t =
      Dynamics.stateRollout (fun k s u ↦ if hk : k < T then f ⟨k, hk⟩ s u else s)
        h₀ (fun k ↦ if hk : k < T then d ⟨k, hk⟩ else 0) (t.val + 1) := by rfl

/-- The rolled-out trajectory `rolloutHealth h₀ f d` satisfies the exact health dynamics
`IsHealthTrajectory h₀ f d`. -/
theorem rolloutHealth_spec (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d : Fin T → Fin K → ℝ) :
    IsHealthTrajectory h₀ f d (rolloutHealth h₀ f d) := by
  rw [isHealthTrajectory_def]
  intro t
  rw [rolloutHealth, Dynamics.stateRollout_succ]
  have hs :
      natStep f t.val (Dynamics.stateRollout (natStep f) h₀ (natSeq d) t.val) (natSeq d t.val) =
      f t (Dynamics.stateRollout (natStep f) h₀ (natSeq d) t.val) (d t) := by
    simp [natStep, natSeq, t.isLt]
  rw [hs]
  congr 1
  rw [prevHealth_def]
  split_ifs with ht
  · rw [ht, Dynamics.stateRollout_zero]
  · simp [rolloutHealth, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]

/-- A trajectory $h$ satisfies the exact health dynamics $h_t = f_t(h_{t-1}, d_t)$ if and only if
$h$ equals the rollout `rolloutHealth h₀ f d`. -/
theorem isHealthTrajectory_iff_eq_rolloutHealth (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) :
    IsHealthTrajectory h₀ f d h ↔ h = rolloutHealth h₀ f d := by
  constructor
  · intro hh
    let x : ℕ → Fin K → ℝ := fun k ↦ if hk : k = 0 then h₀ else
      if hlt : k - 1 < T then h ⟨k - 1, hlt⟩ else 0
    have htrajUp : x 0 = h₀ ∧ ∀ k < T, x (k + 1) = natStep f k (x k) (natSeq d k) := by
      refine ⟨by simp [x], fun k hk ↦ ?_⟩
      simp only [x, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
        hk, natStep, natSeq]
      rw [hh ⟨k, hk⟩]
      congr 1
      rw [prevHealth_def]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp [hk0, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk]
    ext ⟨k, hk⟩ i
    have hEq := (Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout
      (natStep f) h₀ (natSeq d) x T).mp htrajUp (k + 1) hk
    simp only [x, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hEq
    simp only [hk, ↓reduceDIte] at hEq
    exact congrFun hEq i
  · rintro rfl
    exact rolloutHealth_spec h₀ f d

/-- Single-session linear-quadratic (LQ) health transition map
$f_{t,i}(h_{t-1}, d_t) = h_{t-1,i} - \alpha_{t,i} d_{t,i} - \beta_{t,i} d_{t,i}^2 + \gamma_{t,i}$
for $i = 1, \ldots, K$. -/
def lqHealthStep (α β γ hPrev d : Fin K → ℝ) : Fin K → ℝ :=
  fun i ↦ hPrev i - α i * d i - β i * (d i) ^ 2 + γ i

/-- Definitional unfolding of `lqHealthStep`. -/
theorem lqHealthStep_def (α β γ hPrev d : Fin K → ℝ) :
    lqHealthStep α β γ hPrev d = fun i ↦ hPrev i - α i * d i - β i * (d i) ^ 2 + γ i := by rfl

@[simp, grind =]
theorem lqHealthStep_apply (α β γ hPrev d : Fin K → ℝ) (i : Fin K) :
    lqHealthStep α β γ hPrev d i = hPrev i - α i * d i - β i * (d i) ^ 2 + γ i := by rfl

/-- Under zero radiation dose $d_t = 0$, the LQ health transition reduces to
$h_{t-1,i} + \gamma_{t,i}$. -/
theorem lqHealthStep_zero_dose (α β γ hPrev : Fin K → ℝ) (i : Fin K) :
    lqHealthStep α β γ hPrev 0 i = hPrev i + γ i := by simp [lqHealthStep_apply]

/-- Under the linear-quadratic model, the next-session health of structure $i$ depends only on the
previous health $h_{t-1,i}$ and dose $d_{t,i}$ of structure $i$ itself. -/
theorem lqHealthStep_congr_coord (α β γ : Fin K → ℝ)
    {hPrev₁ hPrev₂ d₁ d₂ : Fin K → ℝ} {i : Fin K}
    (hh : hPrev₁ i = hPrev₂ i) (hd : d₁ i = d₂ i) :
    lqHealthStep α β γ hPrev₁ d₁ i = lqHealthStep α β γ hPrev₂ d₂ i := by
  simp [lqHealthStep_apply, hh, hd]

/-- Perturbing the previous health of structure $j \neq i$ leaves the LQ health transition of
structure $i$ unchanged. -/
theorem lqHealthStep_update_ne (α β γ hPrev d : Fin K → ℝ)
    {j i : Fin K} (x : ℝ) (hne : j ≠ i) :
    lqHealthStep α β γ (Function.update hPrev j x) d i = lqHealthStep α β γ hPrev d i := by
  simp [lqHealthStep_apply, Function.update_of_ne hne.symm]

/-- The LQ health transition $f_{t,i}(h_{t-1}, d_t)$ is nondecreasing in the previous health
$h_{t-1,i}$ of structure $i$. -/
theorem lqHealthStep_mono_prev (α β γ : Fin K → ℝ)
    {hPrev₁ hPrev₂ : Fin K → ℝ} (d : Fin K → ℝ) {i : Fin K} (hh : hPrev₁ i ≤ hPrev₂ i) :
    lqHealthStep α β γ hPrev₁ d i ≤ lqHealthStep α β γ hPrev₂ d i := by
  simp only [lqHealthStep_apply]; linarith

/-- The LQ health transition $f_{t,i}(h_{t-1}, d_t)$ is strictly increasing in the previous health
$h_{t-1,i}$ of structure $i$. -/
theorem lqHealthStep_strictMono_prev (α β γ : Fin K → ℝ)
    {hPrev₁ hPrev₂ : Fin K → ℝ} (d : Fin K → ℝ) {i : Fin K} (hh : hPrev₁ i < hPrev₂ i) :
    lqHealthStep α β γ hPrev₁ d i < lqHealthStep α β γ hPrev₂ d i := by
  simp only [lqHealthStep_apply]; linarith

/-- When $\beta_{t,i} \ge 0$, the $i$-th coordinate of the LQ health transition map
$(h_{t-1}, d_t) \mapsto f_{t,i}(h_{t-1}, d_t)$ is jointly concave on
$\mathbb{R}^K \times \mathbb{R}^K$. -/
theorem concaveOn_lqHealthStep_coord (α β γ : Fin K → ℝ) {i : Fin K} (hβ : 0 ≤ β i) :
    ConcaveOn ℝ Set.univ
      (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ lqHealthStep α β γ p.1 p.2 i) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [lqHealthStep_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      ((a * p₁.1 i + b * p₂.1 i) - α i * (a * p₁.2 i + b * p₂.2 i) -
          β i * (a * p₁.2 i + b * p₂.2 i) ^ 2 + γ i) -
        (a * (p₁.1 i - α i * p₁.2 i - β i * (p₁.2 i) ^ 2 + γ i) +
          b * (p₂.1 i - α i * p₂.2 i - β i * (p₂.2 i) ^ 2 + γ i)) =
      β i * a * b * (p₁.2 i - p₂.2 i) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ β i * a * b * (p₁.2 i - p₂.2 i) ^ 2 := by positivity
  linarith

/-- When the quadratic dose effect vanishes ($\beta_t = 0$), the LQ health transition simplifies to
$h_{t-1,i} - \alpha_{t,i} d_{t,i} + \gamma_{t,i}$. -/
theorem lqHealthStep_zero_beta_eq (α γ hPrev d : Fin K → ℝ) (i : Fin K) :
    lqHealthStep α 0 γ hPrev d i = hPrev i - α i * d i + γ i := by
  simp [lqHealthStep_apply]

/-- When the quadratic dose effect vanishes ($\beta_t = 0$), the LQ health transition map
$f_t(h_{t-1}, d_t) = h_{t-1} - \alpha_t \odot d_t + \gamma_t$ is affine: it preserves any affine
combination with $a + b = 1$. -/
theorem lqHealthStep_zero_beta_combo (α γ h₁ h₂ d₁ d₂ : Fin K → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    lqHealthStep α 0 γ (a • h₁ + b • h₂) (a • d₁ + b • d₂) =
      a • lqHealthStep α 0 γ h₁ d₁ + b • lqHealthStep α 0 γ h₂ d₂ := by
  ext i
  simp only [lqHealthStep_zero_beta_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    a * h₁ i + b * h₂ i - α i * (a * d₁ i + b * d₂ i) + γ i
      = a * h₁ i + b * h₂ i - α i * (a * d₁ i + b * d₂ i) + (a + b) * γ i := by rw [hab, one_mul]
    _ = a * (h₁ i - α i * d₁ i + γ i) + b * (h₂ i - α i * d₂ i + γ i) := by ring

/-- When $\beta_t = 0$ for all sessions $t$, the rolled-out LQ health trajectory preserves affine
combinations of dose sequences $d$ when $a + b = 1$. -/
theorem rolloutHealth_zero_beta_combo (h₀ : Fin K → ℝ) (α γ : Fin T → Fin K → ℝ)
    (d₁ d₂ : Fin T → Fin K → ℝ) {a b : ℝ} (hab : a + b = 1) :
    rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) (a • d₁ + b • d₂) =
      a • rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) d₁ +
        b • rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) d₂ := by
  symm
  rw [← isHealthTrajectory_iff_eq_rolloutHealth]
  intro t
  have h1 : rolloutHealth h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₁ t =
      lqHealthStep (α t) 0 (γ t)
        (prevHealth h₀ (rolloutHealth h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₁) t) (d₁ t) :=
    rolloutHealth_spec h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₁ t
  have h2 : rolloutHealth h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₂ t =
      lqHealthStep (α t) 0 (γ t)
        (prevHealth h₀ (rolloutHealth h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₂) t) (d₂ t) :=
    rolloutHealth_spec h₀ (fun s ↦ lqHealthStep (α s) 0 (γ s)) d₂ t
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [prevHealth_combo h₀ _ _ hab t, lqHealthStep_zero_beta_combo (α t) (γ t) _ _ _ _ hab,
    ← h1, ← h2]

end HealthDynamics

end Papers.arxiv_2105_01286
