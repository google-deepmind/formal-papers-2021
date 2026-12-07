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

public import Papers.arxiv_2105_01286.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Health Penalties, Coordinatewise Monotonicity, and Extended-Real Bounds

This module formalizes the health-penalty, monotonicity, box-bound, and total-objective
primitives from Section 2 (``) of Fu, Xing, and Boyd (arXiv:2105.01286v2).

## Main declarations

* `Papers.arxiv_2105_01286.posPart` and `Papers.arxiv_2105_01286.negPart`:
  positive part $(x)_+ = \max(x, 0)$ and negative part $(x)_- = -\min(x, 0)$.
* `Papers.arxiv_2105_01286.IsCoordHealthMonotone` and
  `Papers.arxiv_2105_01286.IsStrictCoordHealthMonotone`: weak and strict coordinatewise
  monotonicity of extended-real health penalties $\psi_t : \mathbb{R}^K \to \overline{\mathbb{R}}$.
* `Papers.arxiv_2105_01286.hingeHealthPenalty` and
  `Papers.arxiv_2105_01286.totalHealthPenalty`: piecewise-linear hinge penalty and cumulative
  extended-real health penalty $\psi(h) = \sum_{t=1}^T \psi_t(h_t)$.
* `Papers.arxiv_2105_01286.IsHealthBounded`, `Papers.arxiv_2105_01286.IsDoseBounded`,
  `Papers.arxiv_2105_01286.IsBeamBounded`, and `Papers.arxiv_2105_01286.totalObjective`:
  extended-real sessionwise bounds and total treatment objective $\phi(d) + \psi(h)$.

## Source correspondence

* Section 2 (``), Condition (3) (``), hinge health
  penalty, extended-real bounds ($B_t, D_t, H_t$), and total objective in Problem (4)
  (``).

## Formalization Notes

* The hinge penalty example in Section 2 (``) satisfies only weak
  coordinatewise monotonicity (`isCoordHealthMonotone_hingeHealthPenalty`) and fails strict
  coordinatewise monotonicity on its zero half-lines
  (`not_isStrictCoordHealthMonotone_hingeHealthPenalty`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset

/-! ### Positive/Negative Parts and Coordinatewise Monotonicity (Condition (3)) -/

section Monotonicity

variable {K : ℕ}

/-- Positive part $(x)_+ = \max(x, 0)$ of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Negative part $(x)_- = -\min(x, 0)$ of a real number. -/
def negPart (x : ℝ) : ℝ := -min x 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Definitional unfolding of `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = -min x 0 := by rfl

@[simp, grind =]
theorem posPart_apply (x : ℝ) : posPart x = max x 0 := by rfl

@[simp, grind =]
theorem negPart_apply (x : ℝ) : negPart x = -min x 0 := by rfl

/-- Nonnegativity of $(x)_+$. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by rw [posPart_apply]; exact le_max_right x 0

/-- Nonnegativity of $(x)_-$. -/
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := by
  rw [negPart_apply, neg_nonneg]; exact min_le_right x 0

/-- Negative part expressed as $\max(-x, 0)$. -/
theorem negPart_eq_max_neg (x : ℝ) : negPart x = max (-x) 0 := by
  rw [negPart_apply, ← max_neg_neg, neg_zero]

/-- Decomposition of a real number into its positive and negative parts: $(x)_+ - (x)_- = x$. -/
theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  simp only [posPart_apply, negPart_apply, sub_neg_eq_add]
  exact (max_add_min x 0).trans (add_zero x)

/-- $(x)_+ = 0$ whenever $x \le 0$. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by
  rw [posPart_apply]; exact max_eq_right hx

/-- $(x)_+ = x$ whenever $0 \le x$. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by
  rw [posPart_apply]; exact max_eq_left hx

/-- $(x)_- = 0$ whenever $0 \le x$. -/
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := by
  rw [negPart_apply, min_eq_right hx, neg_zero]

/-- $(x)_- = -x$ whenever $x \le 0$. -/
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x := by
  rw [negPart_apply, min_eq_left hx]

/-- The positive part function $x \mapsto (x)_+$ is nondecreasing on $\mathbb{R}$. -/
theorem monotone_posPart : Monotone posPart := fun _ _ hxy ↦ by
  rw [posPart_apply, posPart_apply]; exact max_le_max_right 0 hxy

/-- The negative part function $x \mapsto (x)_-$ is nonincreasing on $\mathbb{R}$. -/
theorem antitone_negPart : Antitone negPart := fun _ _ hxy ↦ by
  rw [negPart_apply, negPart_apply]; exact neg_le_neg (min_le_min_right 0 hxy)

/-- The positive part function $x \mapsto (x)_+$ is convex on $\mathbb{R}$. -/
theorem convexOn_posPart : ConvexOn ℝ Set.univ posPart := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [posPart_apply, smul_eq_mul]
  refine max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
    (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))

/-- The negative part function $x \mapsto (x)_-$ is convex on $\mathbb{R}$. -/
theorem convexOn_negPart : ConvexOn ℝ Set.univ negPart := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [negPart_eq_max_neg, smul_eq_mul]
  refine max_le ?_
    (add_nonneg (mul_nonneg ha (le_max_right (-x) 0)) (mul_nonneg hb (le_max_right (-y) 0)))
  calc
    -(a * x + b * y) = a * (-x) + b * (-y) := by ring
    _ ≤ a * max (-x) 0 + b * max (-y) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left (-x) 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hb)

/-- Weak coordinatewise health monotonicity (Condition (3)): an extended-real health penalty
$\psi_t : \mathbb{R}^K \to \overline{\mathbb{R}}$ is nondecreasing in $h_{t,i}$ for every target
structure $i \in \mathcal{T}$ and nonincreasing in $h_{t,i}$ for every OAR $i \notin \mathcal{T}$.
-/
def IsCoordHealthMonotone (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) : Prop :=
  (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
    x ≤ y → ψ (Function.update h i x) ≤ ψ (Function.update h i y)) ∧
  (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
    x ≤ y → ψ (Function.update h i y) ≤ ψ (Function.update h i x))

/-- Definitional unfolding of `IsCoordHealthMonotone`. -/
theorem isCoordHealthMonotone_def (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) :
    IsCoordHealthMonotone targets ψ =
      ((∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i x) ≤ ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i y) ≤ ψ (Function.update h i x))) := by rfl

@[simp, grind =]
theorem isCoordHealthMonotone_iff (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) :
    IsCoordHealthMonotone targets ψ ↔
      (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i x) ≤ ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i y) ≤ ψ (Function.update h i x)) := Iff.rfl

/-- Real-valued characterization of `IsCoordHealthMonotone`. -/
theorem isCoordHealthMonotone_coe_iff (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → ℝ) :
    IsCoordHealthMonotone targets (fun h ↦ (ψ h : EReal)) ↔
      (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i x) ≤ ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x ≤ y → ψ (Function.update h i y) ≤ ψ (Function.update h i x)) := by
  simp only [isCoordHealthMonotone_iff, EReal.coe_le_coe_iff]

/-- Strict coordinatewise health monotonicity: an extended-real health penalty
$\psi_t : \mathbb{R}^K \to \overline{\mathbb{R}}$ is strictly increasing in $h_{t,i}$ for every
target $i \in \mathcal{T}$ (whenever the larger argument is finite) and strictly decreasing in
$h_{t,i}$ for every OAR $i \notin \mathcal{T}$ (whenever the smaller argument is finite). -/
def IsStrictCoordHealthMonotone (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) : Prop :=
  (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
    x < y → ψ (Function.update h i y) ≠ ⊤ →
      ψ (Function.update h i x) < ψ (Function.update h i y)) ∧
  (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
    x < y → ψ (Function.update h i x) ≠ ⊤ →
      ψ (Function.update h i y) < ψ (Function.update h i x))

/-- Definitional unfolding of `IsStrictCoordHealthMonotone`. -/
theorem isStrictCoordHealthMonotone_def (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) :
    IsStrictCoordHealthMonotone targets ψ =
      ((∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i y) ≠ ⊤ →
          ψ (Function.update h i x) < ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i x) ≠ ⊤ →
          ψ (Function.update h i y) < ψ (Function.update h i x))) := by rfl

@[simp, grind =]
theorem isStrictCoordHealthMonotone_iff (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → EReal) :
    IsStrictCoordHealthMonotone targets ψ ↔
      (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i y) ≠ ⊤ →
          ψ (Function.update h i x) < ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i x) ≠ ⊤ →
          ψ (Function.update h i y) < ψ (Function.update h i x)) := Iff.rfl

/-- Real-valued characterization of `IsStrictCoordHealthMonotone`. -/
theorem isStrictCoordHealthMonotone_coe_iff (targets : Set (Fin K)) (ψ : (Fin K → ℝ) → ℝ) :
    IsStrictCoordHealthMonotone targets (fun h ↦ (ψ h : EReal)) ↔
      (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i x) < ψ (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x < y → ψ (Function.update h i y) < ψ (Function.update h i x)) := by
  simp only [isStrictCoordHealthMonotone_iff, EReal.coe_ne_top, ne_eq, not_false_eq_true,
    forall_const, EReal.coe_lt_coe_iff]

/-- Strict coordinatewise health monotonicity implies weak coordinatewise health monotonicity. -/
theorem IsStrictCoordHealthMonotone.toIsCoordHealthMonotone
    {targets : Set (Fin K)} {ψ : (Fin K → ℝ) → EReal}
    (hψ : IsStrictCoordHealthMonotone targets ψ) :
    IsCoordHealthMonotone targets ψ := by
  refine ⟨fun h i hi x y hxy ↦ ?_, fun h i hi x y hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_cases htop : ψ (Function.update h i y) = ⊤
      · simp [htop]
      · exact le_of_lt (hψ.1 h i hi x y hlt htop)
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_cases htop : ψ (Function.update h i x) = ⊤
      · simp [htop]
      · exact le_of_lt (hψ.2 h i hi x y hlt htop)

/-- Sum of two weakly coordinatewise monotone penalties preserves `IsCoordHealthMonotone`. -/
theorem IsCoordHealthMonotone.add {targets : Set (Fin K)} {ψ₁ ψ₂ : (Fin K → ℝ) → EReal}
    (h₁ : IsCoordHealthMonotone targets ψ₁) (h₂ : IsCoordHealthMonotone targets ψ₂) :
    IsCoordHealthMonotone targets (fun h ↦ ψ₁ h + ψ₂ h) :=
  ⟨fun h i hi x y hxy ↦ add_le_add (h₁.1 h i hi x y hxy) (h₂.1 h i hi x y hxy),
    fun h i hi x y hxy ↦ add_le_add (h₁.2 h i hi x y hxy) (h₂.2 h i hi x y hxy)⟩

/-- Scaling a real-valued weakly monotone penalty by a nonnegative constant preserves weak
coordinatewise monotonicity. -/
theorem isCoordHealthMonotone_smul_coe {targets : Set (Fin K)} {ψ : (Fin K → ℝ) → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hψ : IsCoordHealthMonotone targets (fun h ↦ (ψ h : EReal))) :
    IsCoordHealthMonotone targets (fun h ↦ ((c * ψ h : ℝ) : EReal)) := by
  rw [isCoordHealthMonotone_coe_iff] at hψ ⊢
  exact ⟨fun h i hi x y hxy ↦ mul_le_mul_of_nonneg_left (hψ.1 h i hi x y hxy) hc,
    fun h i hi x y hxy ↦ mul_le_mul_of_nonneg_left (hψ.2 h i hi x y hxy) hc⟩

/-- Adding a finite-valued weakly monotone penalty to a strictly monotone penalty preserves
`IsStrictCoordHealthMonotone`. -/
theorem IsStrictCoordHealthMonotone.add_coe_isCoordHealthMonotone
    {targets : Set (Fin K)} {ψ₁ : (Fin K → ℝ) → EReal} {ψ₂ : (Fin K → ℝ) → ℝ}
    (h₁ : IsStrictCoordHealthMonotone targets ψ₁)
    (h₂ : IsCoordHealthMonotone targets (fun h ↦ (ψ₂ h : EReal))) :
    IsStrictCoordHealthMonotone targets (fun h ↦ ψ₁ h + (ψ₂ h : EReal)) := by
  refine ⟨fun h i hi x y hlt htop ↦ ?_, fun h i hi x y hlt htop ↦ ?_⟩
  · have htop₁ : ψ₁ (Function.update h i y) ≠ ⊤ := fun hy ↦ htop (by simp [hy])
    have hlt₁ := h₁.1 h i hi x y hlt htop₁
    have hle₂ : ψ₂ (Function.update h i x) ≤ ψ₂ (Function.update h i y) :=
      (isCoordHealthMonotone_coe_iff targets ψ₂).mp h₂ |>.1 h i hi x y hlt.le
    exact EReal.add_lt_add_of_lt_of_le' hlt₁ (EReal.coe_le_coe_iff.mpr hle₂)
      (EReal.coe_ne_bot _) (fun htop' _ ↦ absurd htop' (EReal.coe_ne_top _))
  · have htop₁ : ψ₁ (Function.update h i x) ≠ ⊤ := fun hx ↦ htop (by simp [hx])
    have hlt₁ := h₁.2 h i hi x y hlt htop₁
    have hle₂ : ψ₂ (Function.update h i y) ≤ ψ₂ (Function.update h i x) :=
      (isCoordHealthMonotone_coe_iff targets ψ₂).mp h₂ |>.2 h i hi x y hlt.le
    exact EReal.add_lt_add_of_lt_of_le' hlt₁ (EReal.coe_le_coe_iff.mpr hle₂)
      (EReal.coe_ne_bot _) (fun htop' _ ↦ absurd htop' (EReal.coe_ne_top _))

/-- Coordinatewise monotonicity yields a pointwise order comparison between two health vectors. -/
theorem apply_le_apply_of_isCoordHealthMonotone
    {targets : Set (Fin K)} {ψ : (Fin K → ℝ) → EReal} (hmono : IsCoordHealthMonotone targets ψ)
    {u v : Fin K → ℝ} (hTarget : ∀ i ∈ targets, u i ≤ v i) (hOar : ∀ i ∉ targets, v i ≤ u i) :
    ψ u ≤ ψ v := by
  let mix (m : ℕ) : Fin K → ℝ := fun i ↦ if i.val < m then v i else u i
  have hStep : ∀ m : ℕ, m ≤ K → ψ u ≤ ψ (mix m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : mix 0 = u := by ext i; simp [mix]
      rw [h0]
    | succ r ihr =>
      intro hr
      have hrlt : r < K := Nat.lt_of_succ_le hr
      let ir : Fin K := ⟨r, hrlt⟩
      have hEqL : mix r = Function.update (mix r) ir (u ir) := by
        ext j
        by_cases hj : j = ir
        · subst hj; simp [mix, ir]
        · simp [Function.update_of_ne hj]
      have hEqR : mix (r + 1) = Function.update (mix r) ir (v ir) := by
        ext j
        by_cases hj : j = ir
        · subst hj; simp [mix, ir]
        · have hjval : j.val ≠ r := fun hEq ↦ hj (Fin.ext hEq)
          have hiff : j.val < r + 1 ↔ j.val < r := by omega
          simp [Function.update_of_ne hj, mix, hiff]
      have hle : ψ (mix r) ≤ ψ (mix (r + 1)) := by
        rw [hEqL, hEqR]
        by_cases hir : ir ∈ targets
        · exact hmono.1 (mix r) ir hir (u ir) (v ir) (hTarget ir hir)
        · exact hmono.2 (mix r) ir hir (v ir) (u ir) (hOar ir hir)
      exact (ihr (le_of_lt hrlt)).trans hle
  have hK : mix K = v := by ext i; simp [mix, i.isLt]
  exact hK ▸ hStep K le_rfl

end Monotonicity

/-! ### Hinge Health Penalty, Cumulative Penalty, Bounds, and Total Objective -/

section HingeAndConstraints

variable {T K n : ℕ}

/-- The piecewise-linear hinge health penalty
$\psi_t(h_t) = \overline{w}^T (h_t - h_t^{\mathrm{goal}})_+ +
\underline{w}^T (h_t - h_t^{\mathrm{goal}})_-$. -/
def hingeHealthPenalty (wOver wUnder hGoal h : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (wOver i * posPart (h i - hGoal i) + wUnder i * negPart (h i - hGoal i))

/-- Definitional unfolding of `hingeHealthPenalty`. -/
theorem hingeHealthPenalty_def (wOver wUnder hGoal h : Fin K → ℝ) :
    hingeHealthPenalty wOver wUnder hGoal h =
      ∑ i : Fin K, (wOver i * posPart (h i - hGoal i) + wUnder i * negPart (h i - hGoal i)) := by
  rfl

@[simp, grind =]
theorem hingeHealthPenalty_apply (wOver wUnder hGoal h : Fin K → ℝ) :
    hingeHealthPenalty wOver wUnder hGoal h =
      ∑ i : Fin K, (wOver i * posPart (h i - hGoal i) + wUnder i * negPart (h i - hGoal i)) := by
  rfl

/-- For nonnegative weights $\overline{w}, \underline{w} \ge 0$, the hinge health penalty is
nonnegative everywhere. -/
theorem hingeHealthPenalty_nonneg {wOver wUnder : Fin K → ℝ}
    (hwOver : ∀ i, 0 ≤ wOver i) (hwUnder : ∀ i, 0 ≤ wUnder i) (hGoal h : Fin K → ℝ) :
    0 ≤ hingeHealthPenalty wOver wUnder hGoal h := by
  rw [hingeHealthPenalty_apply]
  exact sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (hwOver i) (posPart_nonneg _))
      (mul_nonneg (hwUnder i) (negPart_nonneg _))

/-- Evaluating the hinge penalty at the goal health vector yields zero. -/
theorem hingeHealthPenalty_self (wOver wUnder hGoal : Fin K → ℝ) :
    hingeHealthPenalty wOver wUnder hGoal hGoal = 0 := by
  simp [hingeHealthPenalty_apply, posPart_apply, negPart_apply]

/-- For nonnegative weights $\overline{w}, \underline{w} \ge 0$, the hinge health penalty is
convex on $\mathbb{R}^K$. -/
theorem convexOn_hingeHealthPenalty {wOver wUnder : Fin K → ℝ}
    (hwOver : ∀ i, 0 ≤ wOver i) (hwUnder : ∀ i, 0 ≤ wUnder i) (hGoal : Fin K → ℝ) :
    ConvexOn ℝ Set.univ (hingeHealthPenalty wOver wUnder hGoal) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hingeHealthPenalty_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hshift : a * x i + b * y i - hGoal i = a * (x i - hGoal i) + b * (y i - hGoal i) := by
    calc
      a * x i + b * y i - hGoal i = a * x i + b * y i - (a + b) * hGoal i := by rw [hab, one_mul]
      _ = a * (x i - hGoal i) + b * (y i - hGoal i) := by ring
  rw [hshift]
  have hpos := convexOn_posPart.2 trivial trivial ha hb hab
    (x := x i - hGoal i) (y := y i - hGoal i)
  have hneg := convexOn_negPart.2 trivial trivial ha hb hab
    (x := x i - hGoal i) (y := y i - hGoal i)
  simp only [smul_eq_mul] at hpos hneg
  have h1 := mul_le_mul_of_nonneg_left hpos (hwOver i)
  have h2 := mul_le_mul_of_nonneg_left hneg (hwUnder i)
  linarith

/-- When $\overline{w}, \underline{w} \ge 0$, $\underline{w}_i = 0$ for targets
$i \in \mathcal{T}$, and $\overline{w}_i = 0$ for OARs $i \notin \mathcal{T}$, the hinge health
penalty satisfies weak coordinatewise monotonicity (`IsCoordHealthMonotone`). -/
theorem isCoordHealthMonotone_hingeHealthPenalty {targets : Set (Fin K)}
    {wOver wUnder : Fin K → ℝ} (hGoal : Fin K → ℝ)
    (hwOver : ∀ i, 0 ≤ wOver i) (hwUnder : ∀ i, 0 ≤ wUnder i)
    (hTargetUnder : ∀ i ∈ targets, wUnder i = 0)
    (hOarOver : ∀ i ∉ targets, wOver i = 0) :
    IsCoordHealthMonotone targets
      (fun h ↦ (hingeHealthPenalty wOver wUnder hGoal h : EReal)) := by
  rw [isCoordHealthMonotone_coe_iff]
  refine ⟨fun h i hi x y hxy ↦ sum_le_sum fun j _ ↦ ?_,
    fun h i hi x y hxy ↦ sum_le_sum fun j _ ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, hTargetUnder j hi, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (monotone_posPart (sub_le_sub_right hxy _)) (hwOver j)
    · simp [Function.update_of_ne hji]
  · by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, hOarOver j hi, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (antitone_negPart (sub_le_sub_right hxy _)) (hwUnder j)
    · simp [Function.update_of_ne hji]

/-- For $K > 0$, the hinge health penalty with $\underline{w}_i = 0$ for $i \in \mathcal{T}$ and
$\overline{w}_i = 0$ for $i \notin \mathcal{T}$ is never strictly coordinatewise monotone
(`¬ IsStrictCoordHealthMonotone`). -/
theorem not_isStrictCoordHealthMonotone_hingeHealthPenalty [NeZero K]
    {targets : Set (Fin K)} {wOver wUnder : Fin K → ℝ} (hGoal : Fin K → ℝ)
    (hTargetUnder : ∀ i ∈ targets, wUnder i = 0)
    (hOarOver : ∀ i ∉ targets, wOver i = 0) :
    ¬ IsStrictCoordHealthMonotone targets
      (fun h ↦ (hingeHealthPenalty wOver wUnder hGoal h : EReal)) := by
  rw [isStrictCoordHealthMonotone_coe_iff]
  intro hstrict
  let i₀ : Fin K := 0
  by_cases hi₀ : i₀ ∈ targets
  · have hlt := hstrict.1 hGoal i₀ hi₀ (hGoal i₀ - 1) (hGoal i₀) (by linarith)
    have hEq :
        hingeHealthPenalty wOver wUnder hGoal (Function.update hGoal i₀ (hGoal i₀ - 1)) =
          hingeHealthPenalty wOver wUnder hGoal (Function.update hGoal i₀ (hGoal i₀)) := by
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i₀
      · subst hji; simp [Function.update_self, hTargetUnder i₀ hi₀, posPart_apply]
      · simp [Function.update_of_ne hji]
    exact lt_irrefl _ (hEq ▸ hlt)
  · have hlt := hstrict.2 hGoal i₀ hi₀ (hGoal i₀) (hGoal i₀ + 1) (by linarith)
    have hEq :
        hingeHealthPenalty wOver wUnder hGoal (Function.update hGoal i₀ (hGoal i₀ + 1)) =
          hingeHealthPenalty wOver wUnder hGoal (Function.update hGoal i₀ (hGoal i₀)) := by
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i₀
      · subst hji; simp [Function.update_self, hOarOver i₀ hi₀, negPart_apply]
      · simp [Function.update_of_ne hji]
    exact lt_irrefl _ (hEq ▸ hlt)

/-- The cumulative health penalty $\psi(h) = \sum_{t=1}^T \psi_t(h_t)$ across all $T$ treatment
sessions. -/
def totalHealthPenalty (ψ : Fin T → (Fin K → ℝ) → EReal) (h : Fin T → Fin K → ℝ) : EReal :=
  ∑ t : Fin T, ψ t (h t)

/-- Definitional unfolding of `totalHealthPenalty`. -/
theorem totalHealthPenalty_def (ψ : Fin T → (Fin K → ℝ) → EReal) (h : Fin T → Fin K → ℝ) :
    totalHealthPenalty ψ h = ∑ t : Fin T, ψ t (h t) := by rfl

@[simp, grind =]
theorem totalHealthPenalty_apply (ψ : Fin T → (Fin K → ℝ) → EReal) (h : Fin T → Fin K → ℝ) :
    totalHealthPenalty ψ h = ∑ t : Fin T, ψ t (h t) := by rfl

/-- Real-valued specialization of `totalHealthPenalty`. -/
theorem totalHealthPenalty_coe (ψ : Fin T → (Fin K → ℝ) → ℝ) (h : Fin T → Fin K → ℝ) :
    totalHealthPenalty (fun t x ↦ (ψ t x : EReal)) h = ((∑ t : Fin T, ψ t (h t) : ℝ) : EReal) := by
  rw [totalHealthPenalty_apply, ← totalDosePenalty_apply (fun t x ↦ (ψ t x : EReal)) h]
  exact totalDosePenalty_coe ψ h

/-- If no session health penalty takes $-\infty$, then `totalHealthPenalty` never takes $-\infty$.
-/
theorem totalHealthPenalty_ne_bot {ψ : Fin T → (Fin K → ℝ) → EReal} (hbot : ∀ t x, ψ t x ≠ ⊥)
    (h : Fin T → Fin K → ℝ) : totalHealthPenalty ψ h ≠ ⊥ := by
  rw [totalHealthPenalty_apply, ← totalDosePenalty_apply ψ h]
  exact totalDosePenalty_ne_bot hbot h

/-- Characterization of finiteness of `totalHealthPenalty`. -/
theorem totalHealthPenalty_ne_top {ψ : Fin T → (Fin K → ℝ) → EReal} (hbot : ∀ t x, ψ t x ≠ ⊥)
    {h : Fin T → Fin K → ℝ} : totalHealthPenalty ψ h ≠ ⊤ ↔ ∀ t : Fin T, ψ t (h t) ≠ ⊤ := by
  rw [totalHealthPenalty_apply, ← totalDosePenalty_apply ψ h]
  exact totalDosePenalty_ne_top hbot

/-- If each $\psi_t$ has convex epigraph and never takes $-\infty$, then `totalHealthPenalty ψ` has
convex epigraph. -/
theorem convex_epigraph_totalHealthPenalty {ψ : Fin T → (Fin K → ℝ) → EReal}
    (hbot : ∀ t x, ψ t x ≠ ⊥)
    (hψ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : (Fin T → Fin K → ℝ) × ℝ | totalHealthPenalty ψ p.1 ≤ (p.2 : EReal)} := by
  convert convex_epigraph_totalDosePenalty hbot hψ using 3 with p
  simp only [totalHealthPenalty_apply, totalDosePenalty_apply]

/-- Extended-real sessionwise health bound constraints: $h_{t,i} \le H_{t,i}$ for targets
$i \in \mathcal{T}$ and $h_{t,i} \ge H_{t,i}$ for organs-at-risk $i \notin \mathcal{T}$, with
$H_t \in \overline{\mathbb{R}}^K$. -/
def IsHealthBounded (targets : Set (Fin K)) (H : Fin T → Fin K → EReal)
    (h : Fin T → Fin K → ℝ) : Prop :=
  (∀ t : Fin T, ∀ i ∈ targets, (h t i : EReal) ≤ H t i) ∧
  (∀ t : Fin T, ∀ i ∉ targets, H t i ≤ (h t i : EReal))

/-- Definitional unfolding of `IsHealthBounded`. -/
theorem isHealthBounded_def (targets : Set (Fin K)) (H : Fin T → Fin K → EReal)
    (h : Fin T → Fin K → ℝ) :
    IsHealthBounded targets H h =
      ((∀ t : Fin T, ∀ i ∈ targets, (h t i : EReal) ≤ H t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets, H t i ≤ (h t i : EReal))) := by rfl

@[simp, grind =]
theorem isHealthBounded_iff (targets : Set (Fin K)) (H : Fin T → Fin K → EReal)
    (h : Fin T → Fin K → ℝ) :
    IsHealthBounded targets H h ↔
      (∀ t : Fin T, ∀ i ∈ targets, (h t i : EReal) ≤ H t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets, H t i ≤ (h t i : EReal)) := Iff.rfl

/-- Real-bound characterization of `IsHealthBounded`. -/
theorem isHealthBounded_coe_iff (targets : Set (Fin K)) (H h : Fin T → Fin K → ℝ) :
    IsHealthBounded targets (fun t i ↦ (H t i : EReal)) h ↔
      (∀ t : Fin T, ∀ i ∈ targets, h t i ≤ H t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets, H t i ≤ h t i) := by
  simp only [isHealthBounded_iff, EReal.coe_le_coe_iff]

/-- The set of health trajectories $h$ satisfying `IsHealthBounded targets H h` is convex for any
extended-real bounds $H_t \in \overline{\mathbb{R}}^K$. -/
theorem convex_setOf_isHealthBounded (targets : Set (Fin K)) (H : Fin T → Fin K → EReal) :
    Convex ℝ {h : Fin T → Fin K → ℝ | IsHealthBounded targets H h} := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨fun t i hi ↦ ?_, fun t i hi ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (h₁ t i) (h₂ t i) with hle | hle
    · have hcomb : a * h₁ t i + b * h₂ t i ≤ h₂ t i := by
        calc a * h₁ t i + b * h₂ t i ≤ a * h₂ t i + b * h₂ t i := by nlinarith
          _ = (a + b) * h₂ t i := by ring
          _ = h₂ t i := by rw [hab, one_mul]
      exact (EReal.coe_le_coe_iff.mpr hcomb).trans (hh₂.1 t i hi)
    · have hcomb : a * h₁ t i + b * h₂ t i ≤ h₁ t i := by
        calc a * h₁ t i + b * h₂ t i ≤ a * h₁ t i + b * h₁ t i := by nlinarith
          _ = (a + b) * h₁ t i := by ring
          _ = h₁ t i := by rw [hab, one_mul]
      exact (EReal.coe_le_coe_iff.mpr hcomb).trans (hh₁.1 t i hi)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (h₁ t i) (h₂ t i) with hle | hle
    · have hcomb : h₁ t i ≤ a * h₁ t i + b * h₂ t i := by
        calc h₁ t i = (a + b) * h₁ t i := by rw [hab, one_mul]
          _ = a * h₁ t i + b * h₁ t i := by ring
          _ ≤ a * h₁ t i + b * h₂ t i := by nlinarith
      exact (hh₁.2 t i hi).trans (EReal.coe_le_coe_iff.mpr hcomb)
    · have hcomb : h₂ t i ≤ a * h₁ t i + b * h₂ t i := by
        calc h₂ t i = (a + b) * h₂ t i := by rw [hab, one_mul]
          _ = a * h₂ t i + b * h₂ t i := by ring
          _ ≤ a * h₁ t i + b * h₂ t i := by nlinarith
      exact (hh₂.2 t i hi).trans (EReal.coe_le_coe_iff.mpr hcomb)

/-- Extended-real sessionwise dose box constraints $0 \le d_t \le D_t$
($D_t \in \overline{\mathbb{R}}_+^K$). -/
def IsDoseBounded (D : Fin T → Fin K → EReal) (d : Fin T → Fin K → ℝ) : Prop :=
  ∀ t : Fin T, ∀ i : Fin K, 0 ≤ d t i ∧ (d t i : EReal) ≤ D t i

/-- Definitional unfolding of `IsDoseBounded`. -/
theorem isDoseBounded_def (D : Fin T → Fin K → EReal) (d : Fin T → Fin K → ℝ) :
    IsDoseBounded D d = ∀ t : Fin T, ∀ i : Fin K, 0 ≤ d t i ∧ (d t i : EReal) ≤ D t i := by rfl

@[simp, grind =]
theorem isDoseBounded_iff (D : Fin T → Fin K → EReal) (d : Fin T → Fin K → ℝ) :
    IsDoseBounded D d ↔ ∀ t : Fin T, ∀ i : Fin K, 0 ≤ d t i ∧ (d t i : EReal) ≤ D t i := Iff.rfl

/-- Real-bound characterization of `IsDoseBounded`. -/
theorem isDoseBounded_coe_iff (D d : Fin T → Fin K → ℝ) :
    IsDoseBounded (fun t i ↦ (D t i : EReal)) d ↔
      ∀ t : Fin T, ∀ i : Fin K, 0 ≤ d t i ∧ d t i ≤ D t i := by
  simp only [isDoseBounded_iff, EReal.coe_le_coe_iff]

/-- The set of dose sequences $d$ satisfying `IsDoseBounded D d` is convex. -/
theorem convex_setOf_isDoseBounded (D : Fin T → Fin K → EReal) :
    Convex ℝ {d : Fin T → Fin K → ℝ | IsDoseBounded D d} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab t i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hd₁ t i).1) (mul_nonneg hb (hd₂ t i).1), ?_⟩
  rcases le_total (d₁ t i) (d₂ t i) with hle | hle
  · have hcomb : a * d₁ t i + b * d₂ t i ≤ d₂ t i := by
      calc a * d₁ t i + b * d₂ t i ≤ a * d₂ t i + b * d₂ t i := by nlinarith
        _ = (a + b) * d₂ t i := by ring
        _ = d₂ t i := by rw [hab, one_mul]
    exact (EReal.coe_le_coe_iff.mpr hcomb).trans (hd₂ t i).2
  · have hcomb : a * d₁ t i + b * d₂ t i ≤ d₁ t i := by
      calc a * d₁ t i + b * d₂ t i ≤ a * d₁ t i + b * d₁ t i := by nlinarith
        _ = (a + b) * d₁ t i := by ring
        _ = d₁ t i := by rw [hab, one_mul]
    exact (EReal.coe_le_coe_iff.mpr hcomb).trans (hd₁ t i).2

/-- Extended-real sessionwise beam intensity box constraints $0 \le b_t \le B_t$
($B_t \in \overline{\mathbb{R}}_+^n$). -/
def IsBeamBounded (B : Fin T → Fin n → EReal) (b : Fin T → Fin n → ℝ) : Prop :=
  ∀ t : Fin T, ∀ j : Fin n, 0 ≤ b t j ∧ (b t j : EReal) ≤ B t j

/-- Definitional unfolding of `IsBeamBounded`. -/
theorem isBeamBounded_def (B : Fin T → Fin n → EReal) (b : Fin T → Fin n → ℝ) :
    IsBeamBounded B b = ∀ t : Fin T, ∀ j : Fin n, 0 ≤ b t j ∧ (b t j : EReal) ≤ B t j := by rfl

@[simp, grind =]
theorem isBeamBounded_iff (B : Fin T → Fin n → EReal) (b : Fin T → Fin n → ℝ) :
    IsBeamBounded B b ↔ ∀ t : Fin T, ∀ j : Fin n, 0 ≤ b t j ∧ (b t j : EReal) ≤ B t j := Iff.rfl

/-- Real-bound characterization of `IsBeamBounded`. -/
theorem isBeamBounded_coe_iff (B b : Fin T → Fin n → ℝ) :
    IsBeamBounded (fun t j ↦ (B t j : EReal)) b ↔
      ∀ t : Fin T, ∀ j : Fin n, 0 ≤ b t j ∧ b t j ≤ B t j := by
  simp only [isBeamBounded_iff, EReal.coe_le_coe_iff]

/-- The set of treatment plans $b$ satisfying `IsBeamBounded B b` is convex. -/
theorem convex_setOf_isBeamBounded (B : Fin T → Fin n → EReal) :
    Convex ℝ {b : Fin T → Fin n → ℝ | IsBeamBounded B b} :=
  convex_setOf_isDoseBounded B

/-- The total treatment planning objective
$\phi(d) + \psi(h) = \sum_{t=1}^T \phi_t(d_t) + \sum_{t=1}^T \psi_t(h_t)$ in
$\overline{\mathbb{R}}$. -/
def totalObjective (φ ψ : Fin T → (Fin K → ℝ) → EReal) (d h : Fin T → Fin K → ℝ) : EReal :=
  totalDosePenalty φ d + totalHealthPenalty ψ h

/-- Definitional unfolding of `totalObjective`. -/
theorem totalObjective_def (φ ψ : Fin T → (Fin K → ℝ) → EReal) (d h : Fin T → Fin K → ℝ) :
    totalObjective φ ψ d h = totalDosePenalty φ d + totalHealthPenalty ψ h := by rfl

@[simp, grind =]
theorem totalObjective_apply (φ ψ : Fin T → (Fin K → ℝ) → EReal) (d h : Fin T → Fin K → ℝ) :
    totalObjective φ ψ d h = totalDosePenalty φ d + totalHealthPenalty ψ h := by rfl

/-- Real-valued specialization of `totalObjective`. -/
theorem totalObjective_coe (φ ψ : Fin T → (Fin K → ℝ) → ℝ) (d h : Fin T → Fin K → ℝ) :
    totalObjective (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) d h =
      (((∑ t : Fin T, φ t (d t)) + (∑ t : Fin T, ψ t (h t)) : ℝ) : EReal) := by
  rw [totalObjective_apply, totalDosePenalty_coe, totalHealthPenalty_coe, EReal.coe_add]

/-- When all session dose penalties $\phi_t$ and health penalties $\psi_t$ have convex epigraphs
and never take $-\infty$, the total objective $(d, h) \mapsto \phi(d) + \psi(h)$ has jointly convex
epigraph. -/
theorem convex_epigraph_totalObjective {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hφ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (hψ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ
      {p : ((Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ)) × ℝ |
        totalObjective φ ψ p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, totalObjective_apply] at hp₁ hp₂ ⊢
  have hdbot : ∀ d, totalDosePenalty φ d ≠ ⊥ := totalDosePenalty_ne_bot hφ_bot
  have hhbot : ∀ h, totalHealthPenalty ψ h ≠ ⊥ := totalHealthPenalty_ne_bot hψ_bot
  have hd_top₁ : totalDosePenalty φ p₁.1.1 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hhbot _), top_le_iff] at hp₁
    exact EReal.coe_ne_top _ hp₁
  have hh_top₁ : totalHealthPenalty ψ p₁.1.2 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (hdbot _), top_le_iff] at hp₁
    exact EReal.coe_ne_top _ hp₁
  have hd_top₂ : totalDosePenalty φ p₂.1.1 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hhbot _), top_le_iff] at hp₂
    exact EReal.coe_ne_top _ hp₂
  have hh_top₂ : totalHealthPenalty ψ p₂.1.2 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (hdbot _), top_le_iff] at hp₂
    exact EReal.coe_ne_top _ hp₂
  have hd := TauCeti.le_coe_of_convex_epigraph (convex_epigraph_totalDosePenalty hφ_bot hφ)
    hd_top₁ hd_top₂ ha hb hab
  have hh := TauCeti.le_coe_of_convex_epigraph (convex_epigraph_totalHealthPenalty hψ_bot hψ)
    hh_top₁ hh_top₂ ha hb hab
  have h1 : (totalDosePenalty φ p₁.1.1).toReal + (totalHealthPenalty ψ p₁.1.2).toReal ≤ p₁.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hd_top₁ (hdbot _),
      EReal.coe_toReal hh_top₁ (hhbot _)]
    exact hp₁
  have h2 : (totalDosePenalty φ p₂.1.1).toReal + (totalHealthPenalty ψ p₂.1.2).toReal ≤ p₂.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hd_top₂ (hdbot _),
      EReal.coe_toReal hh_top₂ (hhbot _)]
    exact hp₂
  have hsum : totalDosePenalty φ (a • p₁.1.1 + b • p₂.1.1) +
      totalHealthPenalty ψ (a • p₁.1.2 + b • p₂.1.2) ≤
      (((a * (totalDosePenalty φ p₁.1.1).toReal + b * (totalDosePenalty φ p₂.1.1).toReal) +
        (a * (totalHealthPenalty ψ p₁.1.2).toReal +
          b * (totalHealthPenalty ψ p₂.1.2).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_add]; exact add_le_add hd hh
  refine hsum.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  linarith

end HingeAndConstraints

end Papers.arxiv_2105_01286
