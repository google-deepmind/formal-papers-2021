module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions and Remarks for Anisotropic Integral Equations on the Upper Half-Space

This module defines the geometric domains, reflection operators, anisotropic Neumann Green's
function $K_b(x,y)$, Kelvin transform, integral equation and system solution predicates, 1D ODE
reduction problems, and explicit bubble profiles from Yating Niu, *Liouville type theorem of
integral equation with anisotropic structure* (`arXiv:2107.03902v2`), and proves Remark 1.1
(`\label{r1}`) and Remark 1.2 under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology

variable {n : ℕ}

/-- The index `n - 1` of the anisotropic vertical coordinate $x_n$ in `Fin n`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

theorem lastIdx_def (n : ℕ) [NeZero n] :
    lastIdx n = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by rfl

@[simp]
theorem val_lastIdx (n : ℕ) [NeZero n] : (lastIdx n).val = n - 1 := by rfl

theorem zero_ne_lastIdx {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ lastIdx n := by
  intro h
  have hval : (0 : ℕ) = n - 1 := congrArg Fin.val h
  omega

/-- The open upper half-space $\mathbb{R}^n_+ = \{x \in \mathbb{R}^n \mid x_n > 0\}$. -/
def upperHalfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < x (lastIdx n)}

theorem upperHalfSpace_def (n : ℕ) [NeZero n] :
    upperHalfSpace n = {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx n)} := by rfl

@[simp]
theorem mem_upperHalfSpace_iff [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ upperHalfSpace n ↔ 0 < x (lastIdx n) := by rfl

/-- The closed upper half-space
$\overline{\mathbb{R}^n_+} = \{x \in \mathbb{R}^n \mid x_n \ge 0\}$. -/
def closedUpperHalfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ x (lastIdx n)}

theorem closedUpperHalfSpace_def (n : ℕ) [NeZero n] :
    closedUpperHalfSpace n = {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastIdx n)} := by rfl

@[simp]
theorem mem_closedUpperHalfSpace_iff [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedUpperHalfSpace n ↔ 0 ≤ x (lastIdx n) := by rfl

/-- The boundary hyperplane $\partial \mathbb{R}^n_+ = \{x \in \mathbb{R}^n \mid x_n = 0\}$. -/
def boundaryUpperHalfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x (lastIdx n) = 0}

theorem boundaryUpperHalfSpace_def (n : ℕ) [NeZero n] :
    boundaryUpperHalfSpace n = {x : EuclideanSpace ℝ (Fin n) | x (lastIdx n) = 0} := by rfl

@[simp]
theorem mem_boundaryUpperHalfSpace_iff [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundaryUpperHalfSpace n ↔ x (lastIdx n) = 0 := by rfl

theorem upperHalfSpace_subset_closedUpperHalfSpace [NeZero n] :
    upperHalfSpace n ⊆ closedUpperHalfSpace n := by
  intro x hx
  rw [mem_closedUpperHalfSpace_iff]
  exact le_of_lt (mem_upperHalfSpace_iff.mp hx)

theorem isOpen_upperHalfSpace [NeZero n] : IsOpen (upperHalfSpace n) := by
  rw [upperHalfSpace_def]
  exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (lastIdx n))

theorem isClosed_closedUpperHalfSpace [NeZero n] : IsClosed (closedUpperHalfSpace n) := by
  rw [closedUpperHalfSpace_def]
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ (lastIdx n))

theorem boundaryUpperHalfSpace_subset_closedUpperHalfSpace [NeZero n] :
    boundaryUpperHalfSpace n ⊆ closedUpperHalfSpace n := by
  intro x hx
  rw [mem_closedUpperHalfSpace_iff]
  exact le_of_eq (mem_boundaryUpperHalfSpace_iff.mp hx).symm

/-- Vertical reflection $y^* = (y_1, \dots, y_{n-1}, -y_n)$ across $\partial \mathbb{R}^n_+$. -/
noncomputable def vertReflect [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ if i = lastIdx n then -y i else y i)

theorem vertReflect_def [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect y =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ if i = lastIdx n then -y i else y i) := by rfl

@[simp]
theorem vertReflect_apply [NeZero n] (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vertReflect y i = if i = lastIdx n then -y i else y i := by rfl

theorem vertReflect_lastIdx [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect y (lastIdx n) = -y (lastIdx n) := by
  simp [vertReflect_apply]

@[simp]
theorem vertReflect_involutive [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    vertReflect (vertReflect y) = y := by
  ext i
  by_cases hi : i = lastIdx n <;> simp [hi]

@[simp]
theorem norm_vertReflect [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    ‖vertReflect y‖ = ‖y‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = lastIdx n <;> simp [hi]

/-- Moving-plane half-space $\Sigma_\lambda = \{x \in \mathbb{R}^n_+ \mid x_1 \ge \lambda\}$. -/
def movingHalfSpace [NeZero n] (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ upperHalfSpace n | lam ≤ x 0}

theorem movingHalfSpace_def [NeZero n] (lam : ℝ) :
    movingHalfSpace lam = {x ∈ upperHalfSpace n | lam ≤ x 0} := by rfl

@[simp]
theorem mem_movingHalfSpace_iff [NeZero n] {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingHalfSpace lam ↔ 0 < x (lastIdx n) ∧ lam ≤ x 0 := by rfl

theorem movingHalfSpace_subset_upperHalfSpace [NeZero n] (lam : ℝ) :
    movingHalfSpace (n := n) lam ⊆ upperHalfSpace n := by
  intro _ hx
  exact hx.1

/-- Moving-plane hyperplane $T_\lambda = \{x \in \mathbb{R}^n_+ \mid x_1 = \lambda\}$. -/
def movingHyperplane [NeZero n] (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ upperHalfSpace n | x 0 = lam}

theorem movingHyperplane_def [NeZero n] (lam : ℝ) :
    movingHyperplane lam = {x ∈ upperHalfSpace n | x 0 = lam} := by rfl

@[simp]
theorem mem_movingHyperplane_iff [NeZero n] {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingHyperplane lam ↔ 0 < x (lastIdx n) ∧ x 0 = lam := by rfl

/-- Reflection $x^\lambda = (2\lambda - x_1, x_2, \dots, x_n)$ across $T_\lambda$. -/
noncomputable def reflectCoord1 [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ if i = 0 then 2 * lam - x 0 else x i)

theorem reflectCoord1_def [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord1 lam x =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ if i = 0 then 2 * lam - x 0 else x i) := by rfl

@[simp]
theorem reflectCoord1_apply [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectCoord1 lam x i = if i = 0 then 2 * lam - x 0 else x i := by rfl

theorem reflectCoord1_zero [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord1 lam x 0 = 2 * lam - x 0 := by
  simp [reflectCoord1_apply]

theorem reflectCoord1_lastIdx [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord1 lam x (lastIdx n) = x (lastIdx n) := by
  have hne : lastIdx n ≠ (0 : Fin n) := (zero_ne_lastIdx hn).symm
  simp [reflectCoord1_apply, hne]

@[simp]
theorem reflectCoord1_involutive [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord1 lam (reflectCoord1 lam x) = x := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- Reflected function $u_\lambda(x) = u(x^\lambda)$. -/
noncomputable def reflectedFun [NeZero n] (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u (reflectCoord1 lam x)

theorem reflectedFun_def [NeZero n] (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectedFun lam u x = u (reflectCoord1 lam x) := by rfl

@[simp]
theorem reflectedFun_apply [NeZero n] (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectedFun lam u x = u (reflectCoord1 lam x) := by rfl

/-- Violation region $\Sigma_\lambda^- = \{y \in \Sigma_\lambda \mid v(y) > v_\lambda(y)\}$
from the proof of Lemma 2.2 (`\label{lem2}`, line 271) and Lemma 4.2 (`\label{lem5}`, line 743). -/
def movingViolationSet [NeZero n] (lam : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ movingHalfSpace lam | reflectedFun lam v y < v y}

theorem movingViolationSet_def [NeZero n] (lam : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    movingViolationSet lam v = {y ∈ movingHalfSpace lam | reflectedFun lam v y < v y} := by rfl

@[simp]
theorem mem_movingViolationSet_iff [NeZero n] {lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ movingViolationSet lam v ↔ y ∈ movingHalfSpace lam ∧ reflectedFun lam v y < v y := by rfl

theorem movingViolationSet_subset_movingHalfSpace [NeZero n] (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    movingViolationSet lam v ⊆ movingHalfSpace lam := by
  intro _ hy
  exact hy.1

/-- Normalization constant $D_b = 2^{b-2} \pi^{-n/2} \frac{\Gamma((n+b-2)/2)}{\Gamma(b/2)}$
from equation (2.1) (`\eqref{G1}`). -/
noncomputable def greenConstD (n : ℕ) (b : ℝ) : ℝ :=
  (2 : ℝ) ^ (b - 2) * Real.pi ^ (-(n : ℝ) / 2) *
    (Real.Gamma (((n : ℝ) + b - 2) / 2) / Real.Gamma (b / 2))

theorem greenConstD_def (n : ℕ) (b : ℝ) :
    greenConstD n b =
      (2 : ℝ) ^ (b - 2) * Real.pi ^ (-(n : ℝ) / 2) *
        (Real.Gamma (((n : ℝ) + b - 2) / 2) / Real.Gamma (b / 2)) := by rfl

theorem greenConstD_pos {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) : 0 < greenConstD n b := by
  rw [greenConstD_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : 0 < (2 : ℝ) ^ (b - 2) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.pi ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h3 : 0 < Real.Gamma (((n : ℝ) + b - 2) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (b / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- The anisotropic Neumann Green's function $K_b(x,y)$ on $\mathbb{R}^n_+$ from equation (2.1)
(`\eqref{G1}`):
$$K_b(x,y) = D_b \int_0^1 (|x-y|^2(1-\tau) + |x-y^*|^2 \tau)^{-\frac{n+b-2}{2}}
  [\tau(1-\tau)]^{\frac{b}{2}-1} \, d\tau.$$ -/
noncomputable def greenKernelK [NeZero n] (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  greenConstD n b *
    ∫ τ in Ioo (0 : ℝ) 1,
      (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
        (τ * (1 - τ)) ^ (b / 2 - 1)

theorem greenKernelK_def [NeZero n] (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    greenKernelK b x y =
      greenConstD n b *
        ∫ τ in Ioo (0 : ℝ) 1,
          (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ * (1 - τ)) ^ (b / 2 - 1) := by rfl

/-- The critical exponent $\tilde{\tau} = \frac{n+b+2}{n+b-2}$ from Section 2. -/
noncomputable def critExp (n : ℕ) (b : ℝ) : ℝ :=
  ((n : ℝ) + b + 2) / ((n : ℝ) + b - 2)

theorem critExp_def (n : ℕ) (b : ℝ) :
    critExp n b = ((n : ℝ) + b + 2) / ((n : ℝ) + b - 2) := by rfl

theorem one_lt_critExp {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) : 1 < critExp n b := by
  rw [critExp_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : 0 < (n : ℝ) + b - 2 := by linarith
  rw [one_lt_div hden]
  linarith

theorem critExp_pos {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) : 0 < critExp n b :=
  zero_lt_one.trans (one_lt_critExp hn hb)

theorem critExp_sub_one {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) :
    critExp n b - 1 = 4 / ((n : ℝ) + b - 2) := by
  rw [critExp_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (n : ℝ) + b - 2 ≠ 0 := by linarith
  rw [div_sub_one hden]
  ring

theorem critExp_add_one {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) :
    critExp n b + 1 = 2 * ((n : ℝ) + b) / ((n : ℝ) + b - 2) := by
  rw [critExp_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (n : ℝ) + b - 2 ≠ 0 := by linarith
  rw [div_add_one hden]
  ring

/-- The quotient nonlinearity $g(t) = \frac{f(t)}{t^{(n+b+2)/(n+b-2)}}$ from Theorem 1.1(ii). -/
noncomputable def quotientNonlinearity (n : ℕ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / t ^ critExp n b

theorem quotientNonlinearity_def (n : ℕ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    quotientNonlinearity n b f t = f t / t ^ critExp n b := by rfl

@[simp]
theorem quotientNonlinearity_apply (n : ℕ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    quotientNonlinearity n b f t = f t / t ^ critExp n b := by rfl

theorem quotientNonlinearity_mul_rpow {n : ℕ} {b : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    quotientNonlinearity n b f t * t ^ critExp n b = f t := by
  rw [quotientNonlinearity_apply, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']

/-- Standing hypotheses on a nonlinearity $f : [0,+\infty) \to \mathbb{R}$ from Theorem 1.1
(`\label{thm0}`):
- $f$ is continuous on $[0,+\infty)$,
- (i) $f(t)$ is non-decreasing on $[0,+\infty)$,
- (ii) $g(t) = f(t) / t^{(n+b+2)/(n+b-2)}$ is non-increasing on $(0,+\infty)$. -/
def IsAdmissibleNonlinearity (n : ℕ) (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧
    MonotoneOn f (Ici 0) ∧
    AntitoneOn (quotientNonlinearity n b f) (Ioi 0)

theorem isAdmissibleNonlinearity_def (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleNonlinearity n b f =
      (ContinuousOn f (Ici 0) ∧
        MonotoneOn f (Ici 0) ∧
        AntitoneOn (quotientNonlinearity n b f) (Ioi 0)) := by rfl

@[simp]
theorem isAdmissibleNonlinearity_iff (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleNonlinearity n b f ↔
      ContinuousOn f (Ici 0) ∧
        MonotoneOn f (Ici 0) ∧
        AntitoneOn (quotientNonlinearity n b f) (Ioi 0) := by rfl

/-- Conditions (i) and (ii) of Theorem 1.1 imply $f(t) \ge 0$ for all $t > 0$. -/
theorem nonneg_of_monotoneOn_of_antitoneOn_quotient {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hg_anti : AntitoneOn (quotientNonlinearity n b f) (Ioi 0))
    {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  have hτ : 0 < critExp n b := critExp_pos hn hb
  by_contra hlt
  push Not at hlt
  have ht2 : 0 < t / 2 := half_pos ht
  have hle_t : t / 2 ≤ t := half_le_self ht.le
  have hlt_t : t / 2 < t := half_lt_self ht
  have hft2 : f (t / 2) ≤ f t := hf_mono ht2.le ht.le hle_t
  have hg_le : quotientNonlinearity n b f t ≤ quotientNonlinearity n b f (t / 2) :=
    hg_anti ht2 ht hle_t
  rw [quotientNonlinearity_apply, quotientNonlinearity_apply] at hg_le
  have hpow_lt : (t / 2) ^ critExp n b < t ^ critExp n b :=
    Real.rpow_lt_rpow ht2.le hlt_t hτ
  have hpow_t2_pos : 0 < (t / 2) ^ critExp n b := Real.rpow_pos_of_pos ht2 _
  have hpow_t_pos : 0 < t ^ critExp n b := Real.rpow_pos_of_pos ht _
  have hdiv1 : f (t / 2) / (t / 2) ^ critExp n b ≤ f t / (t / 2) ^ critExp n b :=
    div_le_div_of_nonneg_right hft2 hpow_t2_pos.le
  have hdiv2 : f t / (t / 2) ^ critExp n b < f t / t ^ critExp n b := by
    rw [div_lt_div_iff₀ hpow_t2_pos hpow_t_pos]
    nlinarith
  linarith

/-- **Remark 1.1** (`\label{r1}`, lines 180–182):
Under the assumptions of Theorem 1.1 (`\label{thm0}`), $f(t) \ge 0$ for all $t \in [0,+\infty)$.

*Source correspondence*: Remark 1.1 (`\label{r1}`), lines 180–182 of `arXiv:2107.03902v2`. -/
theorem remark_1_1_nonneg {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcont : ContinuousWithinAt f (Ici 0) 0 := hf.1 0 (le_refl (0 : ℝ))
    have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k ↦ ?_⟩
      change (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1)
      positivity
    have hf_lim : Tendsto (fun k : ℕ ↦ f ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (f 0)) :=
      hcont.tendsto.comp hseq
    refine ge_of_tendsto' hf_lim fun k ↦ ?_
    exact nonneg_of_monotoneOn_of_antitoneOn_quotient hn hb hf.2.1 hf.2.2 (by positivity)
  · exact nonneg_of_monotoneOn_of_antitoneOn_quotient hn hb hf.2.1 hf.2.2 ht_pos

/-- Corollary of Remark 1.1 (`\label{r1}`): the quotient $g(t) = f(t) / t^{\tilde{\tau}}$ is
nonnegative on $(0,+\infty)$. -/
theorem quotientNonlinearity_nonneg {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {t : ℝ} (ht : 0 < t) :
    0 ≤ quotientNonlinearity n b f t := by
  rw [quotientNonlinearity_apply]
  exact div_nonneg (remark_1_1_nonneg hn hb hf ht.le) (Real.rpow_pos_of_pos ht _).le

/-- **Remark 1.2** (lines 190–192):
Under the conditions of Theorem 1.2 (`\label{thm1}`), $f(t) \ge 0$ and $g(t) \ge 0$ for all
$t \in [0,+\infty)$.

*Source correspondence*: Remark 1.2, lines 190–192 of `arXiv:2107.03902v2`. -/
theorem remark_1_2_nonneg {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t ∧ 0 ≤ g t :=
  ⟨remark_1_1_nonneg hn hb hf ht, remark_1_1_nonneg hn hb hg ht⟩

/-- Positivity dichotomy from the proof of Lemma 3.4 (`\label{lem10}`, line 599):
if $f$ satisfies `IsAdmissibleNonlinearity n b f` and $f(t_0) = 0$ for some $t_0 > 0$, then
$f(t) = 0$ for all $t \ge 0$; hence either $f \equiv 0$ on $[0,+\infty)$ or $f(t) > 0$ for all
$t > 0$. -/
theorem eq_zero_on_Ici_of_eq_zero_at_pos {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hf₀ : f t₀ = 0) {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  have hnn : 0 ≤ f t := remark_1_1_nonneg hn hb hf ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hle : f t ≤ f t₀ := hf.2.1 ht ht₀.le htt₀
    linarith
  · have ht_pos : 0 < t := ht₀.trans_le ht₀t
    have hg_le : quotientNonlinearity n b f t ≤ quotientNonlinearity n b f t₀ :=
      hf.2.2 ht₀ ht_pos ht₀t
    rw [quotientNonlinearity_apply, quotientNonlinearity_apply, hf₀, zero_div] at hg_le
    have hpow : 0 < t ^ critExp n b := Real.rpow_pos_of_pos ht_pos _
    have hft_le : f t ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hg_le hpow.le
      rwa [div_mul_cancel₀ _ hpow.ne'] at this
    linarith

theorem eq_zero_or_forall_pos_of_isAdmissibleNonlinearity {n : ℕ} {b : ℝ}
    (hn : 3 ≤ n) (hb : 0 < b) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) :
    (∀ t ≥ 0, f t = 0) ∨ (∀ t > 0, 0 < f t) := by
  by_cases h : ∃ t₀ > 0, f t₀ = 0
  · rcases h with ⟨t₀, ht₀, hf₀⟩
    exact Or.inl fun t ht ↦ eq_zero_on_Ici_of_eq_zero_at_pos hn hb hf ht₀ hf₀ ht
  · push Not at h
    refine Or.inr fun t ht ↦ ?_
    exact lt_of_le_of_ne (remark_1_1_nonneg hn hb hf ht.le) (h t ht).symm

/-- Weighted Kelvin transform $v(x) = |x|^{-(n+b-2)} u(x/|x|^2)$ from Section 2 (line 224) and
Section 4 (line 705). -/
noncomputable def anisotropicKelvin (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-((n : ℝ) + b - 2)) * u ((‖x‖ ^ 2)⁻¹ • x)

theorem anisotropicKelvin_def (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    anisotropicKelvin b u x = ‖x‖ ^ (-((n : ℝ) + b - 2)) * u ((‖x‖ ^ 2)⁻¹ • x) := by rfl

@[simp]
theorem anisotropicKelvin_apply (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    anisotropicKelvin b u x = ‖x‖ ^ (-((n : ℝ) + b - 2)) * u ((‖x‖ ^ 2)⁻¹ • x) := by rfl

/-- Shifted Kelvin transform $v_{x_0}(x) = |x - x_0|^{-(n+b-2)} u((x - x_0)/|x - x_0|^2)$
centered at $x_0 \in \partial \mathbb{R}^n_+$ from Section 2 (line 216). -/
noncomputable def anisotropicKelvinAt (b : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - x₀‖ ^ (-((n : ℝ) + b - 2)) * u ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))

theorem anisotropicKelvinAt_def (b : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    anisotropicKelvinAt b x₀ u x =
      ‖x - x₀‖ ^ (-((n : ℝ) + b - 2)) * u ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)) := by rfl

/-- Predicate for a solution $u \in C(\overline{\mathbb{R}^n_+})$ of the anisotropic integral
equation (1.1) (`\eqref{s3}`, lines 108–110):
$$u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b f(u(y)) \, dy \quad (x \in \mathbb{R}^n_+).$$ -/
def IsIntegralEquationSolution [NeZero n] (b : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u (closedUpperHalfSpace n) ∧
    (∀ x ∈ closedUpperHalfSpace n, 0 ≤ u x) ∧
    (∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (u y))
        (upperHalfSpace n) volume ∧
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * f (u y))

theorem isIntegralEquationSolution_def [NeZero n] (b : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIntegralEquationSolution b f u =
      (ContinuousOn u (closedUpperHalfSpace n) ∧
        (∀ x ∈ closedUpperHalfSpace n, 0 ≤ u x) ∧
        (∀ x ∈ upperHalfSpace n,
          IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (u y))
            (upperHalfSpace n) volume ∧
          u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * f (u y))) := by
  rfl

/-- Predicate for a strictly positive solution $u \in C(\overline{\mathbb{R}^n_+})$ of the
anisotropic integral equation (1.1) (`\eqref{s3}`). -/
def IsPositiveIntegralSolution [NeZero n] (b : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsIntegralEquationSolution b f u ∧ ∀ x ∈ closedUpperHalfSpace n, 0 < u x

theorem isPositiveIntegralSolution_def [NeZero n] (b : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPositiveIntegralSolution b f u =
      (IsIntegralEquationSolution b f u ∧ ∀ x ∈ closedUpperHalfSpace n, 0 < u x) := by rfl

/-- Predicate for a solution $(u, v) \in C(\overline{\mathbb{R}^n_+}) \times
C(\overline{\mathbb{R}^n_+})$ of the anisotropic integral system (1.2) (`\eqref{p2}`,
lines 112–119). -/
def IsIntegralSystemSolution [NeZero n] (b : ℝ) (f g : ℝ → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u (closedUpperHalfSpace n) ∧
    ContinuousOn v (closedUpperHalfSpace n) ∧
    (∀ x ∈ closedUpperHalfSpace n, 0 ≤ u x ∧ 0 ≤ v x) ∧
    (∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (v y))
        (upperHalfSpace n) volume ∧
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * f (v y)) ∧
    (∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g (u y))
        (upperHalfSpace n) volume ∧
      v x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * g (u y))

theorem isIntegralSystemSolution_def [NeZero n] (b : ℝ) (f g : ℝ → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIntegralSystemSolution b f g u v =
      (ContinuousOn u (closedUpperHalfSpace n) ∧
        ContinuousOn v (closedUpperHalfSpace n) ∧
        (∀ x ∈ closedUpperHalfSpace n, 0 ≤ u x ∧ 0 ≤ v x) ∧
        (∀ x ∈ upperHalfSpace n,
          IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (v y))
            (upperHalfSpace n) volume ∧
          u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * f (v y)) ∧
        (∀ x ∈ upperHalfSpace n,
          IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g (u y))
            (upperHalfSpace n) volume ∧
          v x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * g (u y))) := by
  rfl

/-- Predicate for a strictly positive solution $(u, v)$ of the anisotropic integral system (1.2)
(`\eqref{p2}`). -/
def IsPositiveIntegralSystemSolution [NeZero n] (b : ℝ) (f g : ℝ → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsIntegralSystemSolution b f g u v ∧ ∀ x ∈ closedUpperHalfSpace n, 0 < u x ∧ 0 < v x

theorem isPositiveIntegralSystemSolution_def [NeZero n] (b : ℝ) (f g : ℝ → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPositiveIntegralSystemSolution b f g u v =
      (IsIntegralSystemSolution b f g u v ∧
        ∀ x ∈ closedUpperHalfSpace n, 0 < u x ∧ 0 < v x) := by rfl

/-- The Kelvin-transformed integrand
$y_n^b g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}}$ from equation (2.4) (line 230) and Section 4
equation (4.2) (lines 720–725). -/
noncomputable def kelvinSourceTerm (b : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) * (v y) ^ critExp n b

theorem kelvinSourceTerm_def (b : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kelvinSourceTerm b g v y =
      g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) * (v y) ^ critExp n b := by rfl

@[simp]
theorem kelvinSourceTerm_apply (b : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kelvinSourceTerm b g v y =
      g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) * (v y) ^ critExp n b := by rfl

/-- Predicate that $v$ satisfies the Kelvin-transformed integral equation (2.4) (line 230):
$$v(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}} \, dy
  \quad (x \in \mathbb{R}^n_+).$$ -/
def SatisfiesKelvinIntegralEq [NeZero n] (b : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ upperHalfSpace n,
    IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y)
      (upperHalfSpace n) volume ∧
    v x = ∫ y in upperHalfSpace n,
      greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y

theorem satisfiesKelvinIntegralEq_def [NeZero n] (b : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesKelvinIntegralEq b g v =
      (∀ x ∈ upperHalfSpace n,
        IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y)
          (upperHalfSpace n) volume ∧
        v x = ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y) := by rfl

/-- Predicate that $(w, z)$ satisfies the Kelvin-transformed integral system (4.2)
(lines 720–725). -/
def SatisfiesKelvinIntegralSystem [NeZero n] (b : ℝ) (h k : ℝ → ℝ)
    (w z : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∈ upperHalfSpace n,
    IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
      (upperHalfSpace n) volume ∧
    w x = ∫ y in upperHalfSpace n,
      greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y) ∧
  (∀ x ∈ upperHalfSpace n,
    IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b k w y)
      (upperHalfSpace n) volume ∧
    z x = ∫ y in upperHalfSpace n,
      greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b k w y)

theorem satisfiesKelvinIntegralSystem_def [NeZero n] (b : ℝ) (h k : ℝ → ℝ)
    (w z : EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesKelvinIntegralSystem b h k w z =
      ((∀ x ∈ upperHalfSpace n,
        IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
          (upperHalfSpace n) volume ∧
        w x = ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y) ∧
      (∀ x ∈ upperHalfSpace n,
        IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b k w y)
          (upperHalfSpace n) volume ∧
        z x = ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b k w y)) := by rfl

/-- Predicate for a positive $C^2$ solution of the 1D anisotropic ODE problem (3.7) (`\eqref{pr1}`,
lines 535–542):
$$\begin{cases}
  t^b u''(t) + b t^{b-1} u'(t) + t^b f(u(t)) = 0 & t \in [0,+\infty), \\
  u'(0) = 0.
\end{cases}$$ -/
def IsAnisotropicODESolution (b : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ t ≥ 0, 0 < u t) ∧
    (∀ t ≥ 0, t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (u t) = 0) ∧
    deriv u 0 = 0

theorem isAnisotropicODESolution_def (b : ℝ) (f u : ℝ → ℝ) :
    IsAnisotropicODESolution b f u =
      (ContDiff ℝ 2 u ∧
        (∀ t ≥ 0, 0 < u t) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (u t) = 0) ∧
        deriv u 0 = 0) := by rfl

@[simp]
theorem isAnisotropicODESolution_iff (b : ℝ) (f u : ℝ → ℝ) :
    IsAnisotropicODESolution b f u ↔
      ContDiff ℝ 2 u ∧
        (∀ t ≥ 0, 0 < u t) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (u t) = 0) ∧
        deriv u 0 = 0 := by rfl

/-- Predicate for a positive $C^2$ solution $(\tilde{u}, \tilde{v})$ of the 1D anisotropic ODE
system (4.10)–(4.11) (`\eqref{o1}`, `\eqref{o2}`, lines 835–848):
$$\begin{cases}
  t^b \tilde{u}''(t) + b t^{b-1} \tilde{u}'(t) + t^b f(\tilde{v}(t)) = 0, & \tilde{u}'(0) = 0, \\
  t^b \tilde{v}''(t) + b t^{b-1} \tilde{v}'(t) + t^b g(\tilde{u}(t)) = 0, & \tilde{v}'(0) = 0.
\end{cases}$$ -/
def IsAnisotropicODESystemSolution (b : ℝ) (f g u v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    ContDiff ℝ 2 v ∧
    (∀ t ≥ 0, 0 < u t ∧ 0 < v t) ∧
    (∀ t ≥ 0, t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (v t) = 0) ∧
    (∀ t ≥ 0, t ^ b * deriv (deriv v) t + b * t ^ (b - 1) * deriv v t + t ^ b * g (u t) = 0) ∧
    deriv u 0 = 0 ∧
    deriv v 0 = 0

theorem isAnisotropicODESystemSolution_def (b : ℝ) (f g u v : ℝ → ℝ) :
    IsAnisotropicODESystemSolution b f g u v =
      (ContDiff ℝ 2 u ∧
        ContDiff ℝ 2 v ∧
        (∀ t ≥ 0, 0 < u t ∧ 0 < v t) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (v t) = 0) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv v) t + b * t ^ (b - 1) * deriv v t + t ^ b * g (u t) = 0) ∧
        deriv u 0 = 0 ∧
        deriv v 0 = 0) := by rfl

@[simp]
theorem isAnisotropicODESystemSolution_iff (b : ℝ) (f g u v : ℝ → ℝ) :
    IsAnisotropicODESystemSolution b f g u v ↔
      ContDiff ℝ 2 u ∧
        ContDiff ℝ 2 v ∧
        (∀ t ≥ 0, 0 < u t ∧ 0 < v t) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv u) t + b * t ^ (b - 1) * deriv u t + t ^ b * f (v t) = 0) ∧
        (∀ t ≥ 0,
          t ^ b * deriv (deriv v) t + b * t ^ (b - 1) * deriv v t + t ^ b * g (u t) = 0) ∧
        deriv u 0 = 0 ∧
        deriv v 0 = 0 := by rfl

/-- Normalization constant $c = \sqrt{\frac{(n+b)(n+b-2)}{\bar{c}}}$ in the bubble profile of
Theorem 1.1 (`\label{thm0}`, line 178). -/
noncomputable def bubbleScaleConst (n : ℕ) (b cBar : ℝ) : ℝ :=
  Real.sqrt (((n : ℝ) + b) * ((n : ℝ) + b - 2) / cBar)

theorem bubbleScaleConst_def (n : ℕ) (b cBar : ℝ) :
    bubbleScaleConst n b cBar = Real.sqrt (((n : ℝ) + b) * ((n : ℝ) + b - 2) / cBar) := by rfl

/-- Explicit bubble solution profile
$$u_{a,x_0}(x) = \left(\frac{ca}{a^2 + |x - x_0|^2}\right)^{\frac{n+b-2}{2}}$$
from Theorem 1.1 (`\label{thm0}`, line 178) and Theorem 1.2 (`\label{thm1}`, line 188). -/
noncomputable def anisotropicBubble (b c a : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c * a / (a ^ 2 + ‖x - x₀‖ ^ 2)) ^ (((n : ℝ) + b - 2) / 2)

theorem anisotropicBubble_def (b c a : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    anisotropicBubble b c a x₀ x =
      (c * a / (a ^ 2 + ‖x - x₀‖ ^ 2)) ^ (((n : ℝ) + b - 2) / 2) := by rfl

@[simp]
theorem anisotropicBubble_apply (b c a : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    anisotropicBubble b c a x₀ x =
      (c * a / (a ^ 2 + ‖x - x₀‖ ^ 2)) ^ (((n : ℝ) + b - 2) / 2) := by rfl

theorem anisotropicBubble_pos {b c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 < anisotropicBubble b c a x₀ x := by
  rw [anisotropicBubble_apply]
  refine Real.rpow_pos_of_pos ?_ _
  have hden : 0 < a ^ 2 + ‖x - x₀‖ ^ 2 := by positivity
  positivity

end Papers.arxiv_2107_03902
