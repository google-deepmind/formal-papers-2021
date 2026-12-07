module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej,
   "Boussinesq's equations for (2+1)-dimensional gravity-surface waves in an ideal fluid model",
   arXiv:2108.11150, https://arxiv.org/abs/2108.11150, DOI:
   https://doi.org/10.1007/s11071-022-07385-8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11150.Case2Boussinesq

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 4: Elimination of $\eta$ and Second-Order Single Nonlinear Wave Equation

This module formalizes the elimination of the free-surface elevation $\eta$ and the resulting
second-order (2+1)-dimensional single nonlinear wave equation for the velocity-potential function
$f(x, y, t)$ in Section 4 (``, ``, ``, lines 277–372)
of `arXiv:2108.11150v3` (Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for
(2+1)-dimensional surface gravity waves in an ideal fluid model*), under the Case 2 scaling
$\alpha = A\beta, \gamma = G\beta, \delta = D\beta^2$. All proofs rely exclusively on standard
Lean axioms.

## Main declarations & source correspondence (`main.tex` §4)

- `` (lines 278–281): `case2DynamicRhsExact`, `case2DynamicRhsPaper`,
  `case2Boussinesq2ExactRes_eq_rearranged`, `case2Boussinesq2PaperRes_eq_rearranged_paper`.
- `` (lines 282–285): `case2SurfaceFromFExact`, `case2SurfaceFromFPaper`,
  `case2Boussinesq2ExactRes_case2SurfaceFromFExact_eq`,
  `case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO`, `r8c3eta_misprint_counterexample`.
- `` (lines 288–372): `case2WaveEqExactRes`, `case2WaveEqPaperRes`,
  `case2Boussinesq1ExactRes_case2SurfaceFromFExact_isBigO`,
  `case2WaveEqExactRes_reconstruct_boussinesq_isBigO`,
  `scaledKinematicRes_case2SurfaceFromFExact_sub_waveEq_isBigO`,
  `scaledDynamicRes_zeroST_case2SurfaceFromFExact_isBigO`,
  `case2WaveEqExactRes_reconstruct_euler_isBigO`, `r7_8fin_misprint_counterexample`,
  `r7_8fin_bottom_misprint_counterexample`.

## Formalization Notes

- In `` (line 279), the left-hand side silently corrects $+\eta f_{yyt}$ of
  `` (line 274) to $\eta(1 - \alpha\beta f_{xxt} - \alpha\gamma f_{yyt})$, while
  retaining the omitted $\frac{1}{2}$ factor on $\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$.
- In `` (line 284), multiplying by $(1 + \alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$
  is printed with $+f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$ outside $-\{\cdots\}$
  instead of $-f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$ (`r8c3eta_misprint_counterexample`).
- In `` (lines 291–365), $-A(f_{tt} f_{2xt} + f_t f_{2x2t}) -
  AG(f_{tt} f_{yyt} + f_t f_{2y2t})$ is printed at $O(1)$ outside $\beta^2[\cdots]$, $-2 f_x f_{xt}$
  omits $A$, $-D(h f_x + h f_{xx})$ misprints $h_x f_x$ as $h f_x$ (and $h_y$ as $h_h$ on line 342),
  $f_{yt}$ is misprinted as $f_{xy}$ in $-2GA f_y f_{xy}$, $+AG^2 f_{xy} f_{3y}$, and
  $+AG f_{xy} f_{2xy}$, and $O(\beta^3)$ cubic products are retained at $O(\beta)$ and $O(\beta^2)$
  (`r7_8fin_misprint_counterexample`, `r7_8fin_bottom_misprint_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

/-! ### Private Calculus and Derivative Helpers -/

local infixl:65 " +ₛ " => IsSmooth3.add
local infixl:65 " -ₛ " => IsSmooth3.sub
local infixl:70 " *ₛ " => IsSmooth3.mul

private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t

private lemma iterate_const_mul_op (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hL : ∀ c g, L (fun x y t ↦ c * g x y t) = fun x y t ↦ c * L g x y t) (c : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) : ∀ k, L^[k] (fun x y t ↦ c * g x y t) = fun x y t ↦ c * L^[k] g x y t
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply' L k, Function.iterate_succ_apply' L k,
      iterate_const_mul_op L hL c g k, hL]

private lemma deriv3_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun x y t ↦ c * g x y t) = fun x y t ↦ c * deriv3 nx ny nt g x y t := by
  rw [deriv3_def, deriv3_def, iterate_const_mul_op partialT partialT_const_mul c g nt,
    iterate_const_mul_op partialY partialY_const_mul c _ ny,
    iterate_const_mul_op partialX partialX_const_mul c _ nx]

private noncomputable def d3Mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ deriv3 a₁ b₁ c₁ f x y t * deriv3 a₂ b₂ c₂ f x y t

private lemma isSmooth3_d3Mul {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    IsSmooth3 (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) := (hf.deriv3 a₁ b₁ c₁).mul (hf.deriv3 a₂ b₂ c₂)

private lemma sm_c (r : ℝ) {a : ℝ → ℝ → ℝ → ℝ} (ha : IsSmooth3 a) :
    IsSmooth3 (fun x y t ↦ r * a x y t) := ha.const_mul r

private lemma partialOp_d3Mul (L : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hmul : ∀ a b, IsSmooth3 a → IsSmooth3 b → ∀ x y t,
      L (fun x' y' t' ↦ a x' y' t' * b x' y' t') x y t = L a x y t * b x y t + a x y t * L b x y t)
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (x y t : ℝ) :
    L (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t =
      L (deriv3 a₁ b₁ c₁ f) x y t * deriv3 a₂ b₂ c₂ f x y t +
        deriv3 a₁ b₁ c₁ f x y t * L (deriv3 a₂ b₂ c₂ f) x y t :=
  hmul _ _ (hf.deriv3 a₁ b₁ c₁) (hf.deriv3 a₂ b₂ c₂) x y t

private lemma partialX_d3Mul {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ x y t) :
    partialX (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t =
      deriv3 (a₁ + 1) b₁ c₁ f x y t * deriv3 a₂ b₂ c₂ f x y t +
        deriv3 a₁ b₁ c₁ f x y t * deriv3 (a₂ + 1) b₂ c₂ f x y t := by
  rw [partialOp_d3Mul partialX (fun _ _ ha hb ↦ partialX_mul_apply ha hb) hf,
    partialX_deriv3, partialX_deriv3]

private lemma partialY_d3Mul {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ x y t) :
    partialY (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t =
      deriv3 a₁ (b₁ + 1) c₁ f x y t * deriv3 a₂ b₂ c₂ f x y t +
        deriv3 a₁ b₁ c₁ f x y t * deriv3 a₂ (b₂ + 1) c₂ f x y t := by
  rw [partialOp_d3Mul partialY (fun _ _ ha hb ↦ partialY_mul_apply ha hb) hf,
    partialY_deriv3 hf, partialY_deriv3 hf]

private lemma partialT_d3Mul {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ x y t) :
    partialT (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t =
      deriv3 a₁ b₁ (c₁ + 1) f x y t * deriv3 a₂ b₂ c₂ f x y t +
        deriv3 a₁ b₁ c₁ f x y t * deriv3 a₂ b₂ (c₂ + 1) f x y t := by
  rw [partialOp_d3Mul partialT (fun _ _ ha hb ↦ partialT_mul_apply ha hb) hf,
    partialT_deriv3 hf, partialT_deriv3 hf]

private noncomputable def sep3 (p q r : ℝ → ℝ) (x y t : ℝ) : ℝ := p x * q y * r t

private lemma partialX_sep3 {p : ℝ → ℝ} (hp : IsSmooth1 p) (q r : ℝ → ℝ) :
    partialX (sep3 p q r) = sep3 (deriv p) q r := ext3 fun x y t ↦ by
  rw [partialX_apply, sep3]; exact (((hp.hasDerivAt x).mul_const (q y)).mul_const (r t)).deriv

private lemma partialY_sep3 (p : ℝ → ℝ) {q : ℝ → ℝ} (hq : IsSmooth1 q) (r : ℝ → ℝ) :
    partialY (sep3 p q r) = sep3 p (deriv q) r := ext3 fun x y t ↦ by
  rw [partialY_apply, sep3]; exact (((hq.hasDerivAt y).const_mul (p x)).mul_const (r t)).deriv

private lemma partialT_sep3 (p q : ℝ → ℝ) {r : ℝ → ℝ} (hr : IsSmooth1 r) :
    partialT (sep3 p q r) = sep3 p q (deriv r) := ext3 fun x y t ↦ by
  rw [partialT_apply, sep3]
  exact (((hr.hasDerivAt t).const_mul (p x * q y)).congr_deriv (by ring)).deriv

private lemma iterate_sep3_coord {P : (ℝ → ℝ) → Prop}
    (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ)) (M : (ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hLM : ∀ {u}, P u → L (M u) = M (deriv u)) {u : ℝ → ℝ} (hu : ∀ k, P (deriv^[k] u)) :
    ∀ k, L^[k] (M u) = M (deriv^[k] u)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply' L k, iterate_sep3_coord L M hLM hu k,
      hLM (hu k), ← Function.iterate_succ_apply' deriv k]

private lemma deriv3_sep3 {p q r : ℝ → ℝ} (hp : IsSmooth1 p) (hq : IsSmooth1 q)
    (hr : IsSmooth1 r) (nx ny nt : ℕ) :
    deriv3 nx ny nt (sep3 p q r) = sep3 (deriv^[nx] p) (deriv^[ny] q) (deriv^[nt] r) := by
  rw [deriv3_def,
    iterate_sep3_coord (P := IsSmooth1) partialT (sep3 p q) (fun hu ↦ partialT_sep3 p q hu)
      hr.iterate_deriv nt,
    iterate_sep3_coord (P := IsSmooth1) partialY (fun u ↦ sep3 p u (deriv^[nt] r))
      (fun hu ↦ partialY_sep3 p hu _) hq.iterate_deriv ny,
    iterate_sep3_coord (P := IsSmooth1) partialX (fun u ↦ sep3 u (deriv^[ny] q) (deriv^[nt] r))
      (fun hu ↦ partialX_sep3 hu _ _) hp.iterate_deriv nx]

private lemma deriv_iterate_zero : ∀ k, deriv^[k] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', deriv_iterate_zero k]; ext; simp

private lemma deriv_iterate_const (c : ℝ) : ∀ k ≥ 1, deriv^[k] (fun _ : ℝ ↦ c) = fun _ ↦ 0
  | 1, _ => by ext x; simp
  | k + 2, _ => by
    rw [Function.iterate_succ_apply', deriv_iterate_const c (k + 1) (by omega)]; ext x; simp

private lemma deriv3_sep3_const_mid {p r : ℝ → ℝ} (hp : IsSmooth1 p) (c : ℝ) (hr : IsSmooth1 r)
    (nx k nt : ℕ) (x y t : ℝ) : deriv3 nx (k + 1) nt (sep3 p (fun _ ↦ c) r) x y t = 0 := by
  rw [deriv3_sep3 hp (IsSmooth1.const c) hr, deriv_iterate_const c (k + 1) (by omega)]; simp [sep3]

private lemma deriv3_sep3_const_right {p q : ℝ → ℝ} (hp : IsSmooth1 p) (hq : IsSmooth1 q) (c : ℝ)
    (nx ny k : ℕ) (x y t : ℝ) : deriv3 nx ny (k + 1) (sep3 p q (fun _ ↦ c)) x y t = 0 := by
  rw [deriv3_sep3 hp hq (IsSmooth1.const c), deriv_iterate_const c (k + 1) (by omega)]; simp [sep3]

private lemma deriv_one_id : deriv (fun u : ℝ ↦ u) = fun _ ↦ 1 := by ext u; exact deriv_id u

private lemma deriv_one_sq : deriv (fun u : ℝ ↦ u ^ 2) = fun u ↦ 2 * u := by
  ext u; rw [deriv_fun_pow differentiableAt_id 2]; simp

private lemma deriv_one_one_add_sq : deriv (fun u : ℝ ↦ 1 + u ^ 2) = fun u ↦ 2 * u := by
  ext u; rw [deriv_const_add, deriv_fun_pow differentiableAt_id 2]; simp

private lemma deriv_two_one_add_sq : deriv^[2] (fun u : ℝ ↦ 1 + u ^ 2) = fun _ ↦ 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_one_one_add_sq]; ext u; simp

/-! ### Dynamic Rearrangement (``) -/

/-- Exact $f$-only dynamic Boussinesq right-hand side (``) isolating
$\eta(1 - \alpha\beta f_{xxt} - \alpha\gamma f_{yyt})$ in `case2Boussinesq2ExactRes`. -/
noncomputable def case2DynamicRhsExact (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT f x y t + (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
    (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
    α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
      (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
        partialY f x y t * deriv3 2 1 0 f x y t) +
      (1 / 2) * (γ / β) *
        (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
    (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 1 f x y t)

theorem case2DynamicRhsExact_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case2DynamicRhsExact α β γ f = fun x y t ↦ partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
      (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
      α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
        (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
          partialY f x y t * deriv3 2 1 0 f x y t) +
        (1 / 2) * (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

@[simp, grind =] theorem case2DynamicRhsExact_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2DynamicRhsExact α β γ f x y t = partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
      (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
      α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
        (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
          partialY f x y t * deriv3 2 1 0 f x y t) +
        (1 / 2) * (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

/-- Smoothness closure of `case2DynamicRhsExact`. -/
theorem IsSmooth3.case2DynamicRhsExact {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case2DynamicRhsExact α β γ f) := by
  rw [case2DynamicRhsExact_def]
  exact hf.partialT +ₛ
    sm_c ((1 / 2) * α) (hf.partialX.pow 2 +ₛ sm_c (γ / β) (hf.partialY.pow 2)) -ₛ
    sm_c ((1 / 2) * β) (hf.deriv3 2 0 1 +ₛ sm_c (γ / β) (hf.deriv3 0 2 1)) +ₛ
    sm_c ((1 / 2) * α * β) ((hf.deriv3 2 0 0).pow 2 -ₛ hf.partialX *ₛ hf.deriv3 3 0 0) +ₛ
    sm_c (α * γ) (hf.deriv3 2 0 0 *ₛ hf.deriv3 0 2 0 -ₛ
      sm_c (1 / 2) (hf.partialX *ₛ hf.deriv3 1 2 0 +ₛ hf.partialY *ₛ hf.deriv3 2 1 0) +ₛ
      sm_c ((1 / 2) * (γ / β)) ((hf.deriv3 0 2 0).pow 2 -ₛ hf.partialY *ₛ hf.deriv3 0 3 0)) +ₛ
    sm_c ((1 / 24) * β ^ 2) (hf.deriv3 4 0 1 +ₛ sm_c (2 * (γ / β)) (hf.deriv3 2 2 1) +ₛ
      sm_c ((γ / β) ^ 2) (hf.deriv3 0 4 1))

/-- Verbatim printed $f$-only bracket in `` (lines 279–281) and ``
(lines 284–285), omitting the factor $\frac{1}{2}$ on $\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$.
-/
noncomputable def case2DynamicRhsPaper (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT f x y t + (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
    (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
    α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
      (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
        partialY f x y t * deriv3 2 1 0 f x y t) +
      (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
    (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 1 f x y t)

theorem case2DynamicRhsPaper_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case2DynamicRhsPaper α β γ f = fun x y t ↦ partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
      (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
      α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
        (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
          partialY f x y t * deriv3 2 1 0 f x y t) +
        (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

@[simp, grind =] theorem case2DynamicRhsPaper_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2DynamicRhsPaper α β γ f x y t = partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
      (1 / 2) * α * β * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
      α * γ * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
        (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
          partialY f x y t * deriv3 2 1 0 f x y t) +
        (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

/-- Smoothness closure of `case2DynamicRhsPaper`. -/
theorem IsSmooth3.case2DynamicRhsPaper {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case2DynamicRhsPaper α β γ f) := by
  rw [case2DynamicRhsPaper_def]
  exact hf.partialT +ₛ
    sm_c ((1 / 2) * α) (hf.partialX.pow 2 +ₛ sm_c (γ / β) (hf.partialY.pow 2)) -ₛ
    sm_c ((1 / 2) * β) (hf.deriv3 2 0 1 +ₛ sm_c (γ / β) (hf.deriv3 0 2 1)) +ₛ
    sm_c ((1 / 2) * α * β) ((hf.deriv3 2 0 0).pow 2 -ₛ hf.partialX *ₛ hf.deriv3 3 0 0) +ₛ
    sm_c (α * γ) (hf.deriv3 2 0 0 *ₛ hf.deriv3 0 2 0 -ₛ
      sm_c (1 / 2) (hf.partialX *ₛ hf.deriv3 1 2 0 +ₛ hf.partialY *ₛ hf.deriv3 2 1 0) +ₛ
      sm_c (γ / β) ((hf.deriv3 0 2 0).pow 2 -ₛ hf.partialY *ₛ hf.deriv3 0 3 0)) +ₛ
    sm_c ((1 / 24) * β ^ 2) (hf.deriv3 4 0 1 +ₛ sm_c (2 * (γ / β)) (hf.deriv3 2 2 1) +ₛ
      sm_c ((γ / β) ^ 2) (hf.deriv3 0 4 1))

/-- Exact algebraic rearrangement (``) of `case2Boussinesq2ExactRes`. -/
theorem case2Boussinesq2ExactRes_eq_rearranged
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2ExactRes α β γ f η x y t =
      η x y t * (1 - α * β * deriv3 2 0 1 f x y t - α * γ * deriv3 0 2 1 f x y t) +
        case2DynamicRhsExact α β γ f x y t := by
  rw [case2Boussinesq2ExactRes_apply, case2DynamicRhsExact_apply]; ring

/-- Rearrangement of `case2Boussinesq2PaperRes`, showing how `` silently corrected
$+\alpha\gamma \eta f_{yyt}$ of `` to $-\alpha\gamma \eta f_{yyt}$. -/
theorem case2Boussinesq2PaperRes_eq_rearranged_paper
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2PaperRes α β γ f η x y t =
      η x y t * (1 - α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) +
        case2DynamicRhsPaper α β γ f x y t := by
  rw [case2Boussinesq2PaperRes_apply, case2DynamicRhsPaper_apply]; ring

/-- Exact difference between `case2DynamicRhsExact` and `case2DynamicRhsPaper`. -/
theorem case2DynamicRhsExact_sub_paper (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2DynamicRhsExact α β γ f x y t - case2DynamicRhsPaper α β γ f x y t =
      -(1 / 2) * α * γ * (γ / β) *
        (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t) := by
  rw [case2DynamicRhsExact_apply, case2DynamicRhsPaper_apply]; ring

/-! ### Asymptotic Inversion for $\eta$ (``) -/

/-- Exact second-order asymptotic inversion (``) expressing $\eta$ in terms of $f$
from `case2Boussinesq2ExactRes = 0`, carrying $-f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$
and the $\frac{1}{2}$ factor on $\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$. -/
noncomputable def case2SurfaceFromFExact
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -case2DynamicRhsExact α β γ f x y t -
    partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t)

theorem case2SurfaceFromFExact_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case2SurfaceFromFExact α β γ f = fun x y t ↦
      -case2DynamicRhsExact α β γ f x y t -
        partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) := rfl

@[simp, grind =] theorem case2SurfaceFromFExact_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2SurfaceFromFExact α β γ f x y t =
      -case2DynamicRhsExact α β γ f x y t -
        partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) := rfl

/-- Smoothness closure of `case2SurfaceFromFExact`. -/
theorem IsSmooth3.case2SurfaceFromFExact
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case2SurfaceFromFExact α β γ f) := by
  rw [case2SurfaceFromFExact_def]
  exact (hf.case2DynamicRhsExact α β γ).neg.sub
    (hf.partialT.mul (((hf.deriv3 2 0 1).const_mul (α * β)).add
      ((hf.deriv3 0 2 1).const_mul (α * γ))))

/-- Verbatim printed surface-profile formula `` (lines 284–285), carrying
$+f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$ outside $-\{\cdots\}$ and omitting $\frac{1}{2}$
on $\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$. -/
noncomputable def case2SurfaceFromFPaper
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -case2DynamicRhsPaper α β γ f x y t +
    partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t)

theorem case2SurfaceFromFPaper_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case2SurfaceFromFPaper α β γ f = fun x y t ↦
      -case2DynamicRhsPaper α β γ f x y t +
        partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) := rfl

@[simp, grind =] theorem case2SurfaceFromFPaper_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2SurfaceFromFPaper α β γ f x y t =
      -case2DynamicRhsPaper α β γ f x y t +
        partialT f x y t * (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) := rfl

/-- Smoothness closure of `case2SurfaceFromFPaper`. -/
theorem IsSmooth3.case2SurfaceFromFPaper
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case2SurfaceFromFPaper α β γ f) := by
  rw [case2SurfaceFromFPaper_def]
  exact (hf.case2DynamicRhsPaper α β γ).neg.add
    (hf.partialT.mul (((hf.deriv3 2 0 1).const_mul (α * β)).add
      ((hf.deriv3 0 2 1).const_mul (α * γ))))

/-- Exact algebraic residual of `case2Boussinesq2ExactRes` evaluated at
$\eta = \mathrm{case2SurfaceFromFExact}$. -/
theorem case2Boussinesq2ExactRes_case2SurfaceFromFExact_eq
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2ExactRes α β γ f (case2SurfaceFromFExact α β γ f) x y t =
      (case2DynamicRhsExact α β γ f x y t - partialT f x y t) *
        (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) +
      partialT f x y t *
        (α * β * deriv3 2 0 1 f x y t + α * γ * deriv3 0 2 1 f x y t) ^ 2 := by
  rw [case2Boussinesq2ExactRes_eq_rearranged, case2SurfaceFromFExact_apply]; ring

/-- Under $\alpha = A\beta, \gamma = G\beta$, substituting $\eta = \mathrm{case2SurfaceFromFExact}$
solves `case2Boussinesq2ExactRes` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)` (``). -/
theorem case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO
    (A G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun β ↦ case2Boussinesq2ExactRes (A * β) β (G * β) f
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  set R₁ : ℝ → ℝ := fun β ↦
    (1 / 2) * A * (partialX f x y t ^ 2 + G * partialY f x y t ^ 2) -
      (1 / 2) * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
      β * ((1 / 2) * A * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) +
        A * G * (deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
          (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
            partialY f x y t * deriv3 2 1 0 f x y t) +
          (1 / 2) * G * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
        (1 / 24) * (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t +
          G ^ 2 * deriv3 0 4 1 f x y t))
  set S₀ : ℝ := A * deriv3 2 0 1 f x y t + A * G * deriv3 0 2 1 f x y t
  set Q : ℝ → ℝ := fun β ↦ R₁ β * S₀ + β * partialT f x y t * S₀ ^ 2
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hr : case2DynamicRhsExact (A * β) β (G * β) f x y t - partialT f x y t = β * R₁ β := by
    rw [case2DynamicRhsExact_apply, mul_div_cancel_right₀ G hβ.ne']; dsimp only [R₁]; ring
  have hs : (A * β) * β * deriv3 2 0 1 f x y t +
      (A * β) * (G * β) * deriv3 0 2 1 f x y t = β ^ 2 * S₀ := by dsimp only [S₀]; ring
  rw [case2Boussinesq2ExactRes_case2SurfaceFromFExact_eq, hr, hs]; dsimp only [Q]; ring

private noncomputable def case2BotUnit
    (G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  D * (partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t +
    G * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t))

private lemma isSmooth3_case2BotUnit
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D : ℝ) :
    IsSmooth3 (case2BotUnit G D f h) := by
  have heq : case2BotUnit G D f h = case2BottomF 1 G D f h :=
    ext3 fun x y t ↦ by rw [case2BottomF_eq hf hh]; simp [case2BotUnit]
  rw [heq]; exact hf.case2BottomF hh 1 G D

private lemma case2BottomF_eq_unit_mul
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (β G D : ℝ) :
    case2BottomF β G D f h = fun x y t ↦ β ^ 3 * case2BotUnit G D f h x y t :=
  ext3 fun x y t ↦ by rw [case2BottomF_eq hf hh]; dsimp only [case2BotUnit]; ring

private lemma case2_varying_surface_deriv_decomp
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (η₀ : ℝ → ℝ) (hη₀ : ContinuousAt η₀ 0) (A G D x y t : ℝ) :
    (∃ Ax : ℝ → ℝ, ContinuousAt Ax 0 ∧ ∀ β,
      partial4X (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η₀ β) t = partialX f x y t -
        (1 / 2) * β * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) + β ^ 2 * Ax β) ∧
    (∃ Ay : ℝ → ℝ, ContinuousAt Ay 0 ∧ ∀ β,
      partial4Y (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η₀ β) t = partialY f x y t -
        (1 / 2) * β * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) + β ^ 2 * Ay β) ∧
    (∃ Az : ℝ → ℝ, ContinuousAt Az 0 ∧ ∀ β,
      partial4Z (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η₀ β) t =
        -β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) + β ^ 2 * Az β) := by
  set U := case2BotUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η₀ β
  have hz : ContinuousAt z 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hη₀)
  refine ⟨⟨fun β ↦ -(1 / 2) * (2 * A * η₀ β + A ^ 2 * β * η₀ β ^ 2) * (deriv3 3 0 0 f x y t +
      G * deriv3 1 2 0 f x y t) + (1 / 24) * z β ^ 4 * (deriv3 5 0 0 f x y t +
      2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) - (1 / 720) * z β ^ 6 * β *
      (deriv3 7 0 0 f x y t + 3 * G * deriv3 5 2 0 f x y t + 3 * G ^ 2 * deriv3 3 4 0 f x y t +
      G ^ 3 * deriv3 1 6 0 f x y t) + z β * β * partialX U x y t - (1 / 6) * z β ^ 3 * β ^ 2 *
      (deriv3 3 0 0 U x y t + G * deriv3 1 2 0 U x y t) + (1 / 120) * z β ^ 5 * β ^ 3 *
      (deriv3 5 0 0 U x y t + 2 * G * deriv3 3 2 0 U x y t + G ^ 2 * deriv3 1 4 0 U x y t),
      by fun_prop, fun β ↦ ?_⟩,
    ⟨fun β ↦ -(1 / 2) * (2 * A * η₀ β + A ^ 2 * β * η₀ β ^ 2) * (deriv3 2 1 0 f x y t +
      G * deriv3 0 3 0 f x y t) + (1 / 24) * z β ^ 4 * (deriv3 4 1 0 f x y t +
      2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) - (1 / 720) * z β ^ 6 * β *
      (deriv3 6 1 0 f x y t + 3 * G * deriv3 4 3 0 f x y t + 3 * G ^ 2 * deriv3 2 5 0 f x y t +
      G ^ 3 * deriv3 0 7 0 f x y t) + z β * β * partialY U x y t - (1 / 6) * z β ^ 3 * β ^ 2 *
      (deriv3 2 1 0 U x y t + G * deriv3 0 3 0 U x y t) + (1 / 120) * z β ^ 5 * β ^ 3 *
      (deriv3 4 1 0 U x y t + 2 * G * deriv3 2 3 0 U x y t + G ^ 2 * deriv3 0 5 0 U x y t),
      by fun_prop, fun β ↦ ?_⟩,
    ⟨fun β ↦ β * U x y t - A * η₀ β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) -
      (1 / 2) * z β ^ 2 * β ^ 2 * (deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) +
      (1 / 6) * z β ^ 3 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
      G ^ 2 * deriv3 0 4 0 f x y t) + (1 / 24) * z β ^ 4 * β ^ 3 * (deriv3 4 0 0 U x y t +
      2 * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) - (1 / 120) * z β ^ 5 * β *
      (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t + 3 * G ^ 2 * deriv3 2 4 0 f x y t +
      G ^ 3 * deriv3 0 6 0 f x y t), by fun_prop, fun β ↦ ?_⟩⟩
  · rw [partial4X_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_unit_mul hf hh β G D]; simp only [partialX_const_mul, deriv3_const_mul]
    dsimp only [z, U]; ring
  · rw [partial4Y_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_unit_mul hf hh β G D]; simp only [partialY_const_mul, deriv3_const_mul]
    dsimp only [z, U]; ring
  · rw [partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_unit_mul hf hh β G D]; simp only [deriv3_const_mul]; dsimp only [z, U]; ring

private lemma scaledDynamicRes_zeroST_case2_varying_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ) (A G D x y t : ℝ) (hη0 : ContinuousAt (fun β ↦ η β x y t) 0) :
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) (η β) x y t -
      case2Boussinesq2ExactRes (A * β) β (G * β) f (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨⟨Ax, hAx, hx_eq⟩, ⟨Ay, hAy, hy_eq⟩, ⟨Az, hAz, hz_eq⟩⟩ :=
    case2_varying_surface_deriv_decomp hf hh (fun β ↦ η β x y t) hη0 A G D x y t
  set U := case2BotUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η β x y t
  have hz : ContinuousAt z 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hη0)
  set Qt : ℝ → ℝ := fun β ↦ -(1 / 2) * A ^ 2 * η β x y t ^ 2 * (deriv3 2 0 1 f x y t +
      G * deriv3 0 2 1 f x y t) + (1 / 24) * (4 * A * η β x y t + 6 * A ^ 2 * β * η β x y t ^ 2 +
      4 * A ^ 3 * β ^ 2 * η β x y t ^ 3 + A ^ 4 * β ^ 3 * η β x y t ^ 4) *
      (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t + G ^ 2 * deriv3 0 4 1 f x y t) -
      (1 / 720) * z β ^ 6 * (deriv3 6 0 1 f x y t + 3 * G * deriv3 4 2 1 f x y t +
      3 * G ^ 2 * deriv3 2 4 1 f x y t + G ^ 3 * deriv3 0 6 1 f x y t) + z β * partialT U x y t -
      (1 / 6) * z β ^ 3 * β * (deriv3 2 0 1 U x y t + G * deriv3 0 2 1 U x y t) +
      (1 / 120) * z β ^ 5 * β ^ 2 * (deriv3 4 0 1 U x y t + 2 * G * deriv3 2 2 1 U x y t +
      G ^ 2 * deriv3 0 4 1 U x y t)
  set Bx : ℝ := -(1 / 2) * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t)
  set By : ℝ := -(1 / 2) * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t)
  set Bz : ℝ := -(deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t)
  set Q : ℝ → ℝ := fun β ↦ Qt β + (1 / 2) * A * (2 * partialX f x y t * Ax β +
      (Bx + β * Ax β) ^ 2) + (1 / 2) * A * G * (2 * partialY f x y t * Ay β +
      (By + β * Ay β) ^ 2) + (1 / 2) * A * (2 * Bz * Az β + β * Az β ^ 2)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have ht_id : partial4T (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
      x y (1 + A * β * η β x y t) t = partialT f x y t -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) -
    A * β ^ 2 * η β x y t * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
    (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t +
      G ^ 2 * deriv3 0 4 1 f x y t) + β ^ 3 * Qt β := by
    rw [partial4T_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_unit_mul hf hh β G D]
    simp only [partialT_const_mul, deriv3_const_mul]; dsimp only [Qt, z, U]; ring
  have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ0
  have h1bz :
      (1 / β) * (-β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) + β ^ 2 * Az β) ^ 2 =
        β * (Bz + β * Az β) ^ 2 := by dsimp only [Bz]; field_simp [hβ0]
  rw [scaledDynamicRes_apply, scaledSurfaceTensionExact_apply, case2Boussinesq2ExactRes_apply,
    ht_id, hx_eq β, hy_eq β, hz_eq β, hdiv, h1bz]
  simp only [neg_zero, zero_mul, add_zero]; dsimp only [Q, Bx, By, Bz]; ring

private lemma scaledKinematicRes_case2_varying_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ) (A G D x y t : ℝ) (hη_sm : ∀ β > 0, IsSmooth3 (η β))
    (hη0 : ContinuousAt (fun β ↦ η β x y t) 0)
    (hηx : ContinuousAt (fun β ↦ partialX (η β) x y t) 0)
    (hηy : ContinuousAt (fun β ↦ partialY (η β) x y t) 0) :
    (fun β ↦ scaledKinematicRes (A * β) β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) (η β) x y t -
      case2Boussinesq1ExactRes (A * β) β (G * β) (D * β ^ 2) f (η β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨⟨Ax, hAx, hx_eq⟩, ⟨Ay, hAy, hy_eq⟩, _⟩ :=
    case2_varying_surface_deriv_decomp hf hh (fun β ↦ η β x y t) hη0 A G D x y t
  set U := case2BotUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η β x y t
  have hz : ContinuousAt z 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hη0)
  set Qz : ℝ → ℝ := fun β ↦ (1 / 2) * z β ^ 2 * (deriv3 2 0 0 U x y t +
      G * deriv3 0 2 0 U x y t) - (1 / 6) * (3 * A ^ 2 * η β x y t ^ 2 +
      A ^ 3 * β * η β x y t ^ 3) * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
      G ^ 2 * deriv3 0 4 0 f x y t) - (1 / 24) * z β ^ 4 * β * (deriv3 4 0 0 U x y t +
      2 * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) + (1 / 120) *
      (5 * A * η β x y t + 10 * A ^ 2 * β * η β x y t ^ 2 + 10 * A ^ 3 * β ^ 2 * η β x y t ^ 3 +
      5 * A ^ 4 * β ^ 3 * η β x y t ^ 4 + A ^ 5 * β ^ 4 * η β x y t ^ 5) *
      (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t + 3 * G ^ 2 * deriv3 2 4 0 f x y t +
      G ^ 3 * deriv3 0 6 0 f x y t)
  set Q : ℝ → ℝ := fun β ↦
    A * partialX (η β) x y t * Ax β + A * G * partialY (η β) x y t * Ay β + Qz β
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  set Mz : ℝ → ℝ := fun β ↦ -((deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
    A * β * η β x y t * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) -
    (1 / 6) * (β + 3 * A * β ^ 2 * η β x y t) * (deriv3 4 0 0 f x y t +
      2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 120) * β ^ 2 * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
      3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t) -
    β ^ 2 * U x y t + β ^ 3 * Qz β)
  have hz_prod : partial4Z (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
      x y (1 + A * β * η β x y t) t = β * Mz β := by
    rw [partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_unit_mul hf hh β G D]
    simp only [deriv3_const_mul]; dsimp only [Mz, Qz, z, U]; ring
  have h1b : (1 / β) * (β * Mz β) = Mz β := by field_simp [hβ0]
  have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ0
  have hdiv2 : A * β * (G * β) ^ 2 / β = A * β ^ 2 * G ^ 2 := by field_simp [hβ0]
  have hU_eq : U x y t = D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := by
    change _ = D * (partialX (fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t')
      x y t + G * partialY (fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t') x y t)
    rw [partialX_mul_apply hh.liftBathymetry hf.partialX,
      partialY_mul_apply hh.liftBathymetry hf.partialY]
    simp only [partialX_liftBathymetry, partialY_liftBathymetry, liftBathymetry_apply,
      ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]; dsimp only [U, case2BotUnit]
  have hηβ := hη_sm β hβ
  rw [scaledKinematicRes_apply, hx_eq β, hy_eq β, hz_prod, h1b, case2Boussinesq1ExactRes_apply,
    partialX_mul_apply hηβ hf.partialX, partialY_mul_apply hηβ hf.partialY,
    partialX_mul_apply hηβ (hf.deriv3 3 0 0), partialY_mul_apply hηβ (hf.deriv3 0 3 0),
    partialX_deriv3 3 0 0 f, partialY_deriv3 hf 0 3 0, ← deriv3_two_zero_zero,
    ← deriv3_zero_two_zero, hdiv, hdiv2]
  dsimp only [Mz, Q]; rw [hU_eq]; ring

private noncomputable def sum3 : List (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | g :: gs, x, y, t => g x y t + sum3 gs x y t

private lemma isSmooth3_sum3 : ∀ {gs : List (ℝ → ℝ → ℝ → ℝ)},
    (∀ g ∈ gs, IsSmooth3 g) → IsSmooth3 (sum3 gs)
  | [], _ => IsSmooth3.const 0
  | g :: gs, h => (h g (by simp)).add (isSmooth3_sum3 fun g' hg' ↦ h g' (by simp [hg']))

private lemma partialOp_sum3 (L : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (h0 : ∀ x y t, L (fun _ _ _ ↦ 0) x y t = 0)
    (hadd : ∀ a b, IsSmooth3 a → IsSmooth3 b → ∀ x y t,
      L (fun x' y' t' ↦ a x' y' t' + b x' y' t') x y t = L a x y t + L b x y t) :
    ∀ {gs : List (ℝ → ℝ → ℝ → ℝ)}, (∀ g ∈ gs, IsSmooth3 g) →
      ∀ x y t, L (sum3 gs) x y t = sum3 (gs.map L) x y t
  | [], _, x, y, t => h0 x y t
  | g :: gs, h, x, y, t => by
    have hg := h g (by simp)
    have hgs : ∀ g' ∈ gs, IsSmooth3 g' := fun g' hg' ↦ h g' (by simp [hg'])
    change L (fun x' y' t' ↦ g x' y' t' + sum3 gs x' y' t') x y t = _
    rw [hadd g (sum3 gs) hg (isSmooth3_sum3 hgs), partialOp_sum3 L h0 hadd hgs]; rfl

private lemma op_poly3 (L : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hadd : ∀ a b, IsSmooth3 a → IsSmooth3 b → ∀ x y t,
      L (fun x' y' t' ↦ a x' y' t' + b x' y' t') x y t = L a x y t + L b x y t)
    (hmul : ∀ c a x y t, L (fun x' y' t' ↦ c * a x' y' t') x y t = c * L a x y t)
    {g₀ g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hg₀ : IsSmooth3 g₀) (hg₁ : IsSmooth3 g₁) (hg₂ : IsSmooth3 g₂) (β x y t : ℝ) :
    L (fun x' y' t' ↦ g₀ x' y' t' + β * g₁ x' y' t' + β ^ 2 * g₂ x' y' t') x y t =
      L g₀ x y t + β * L g₁ x y t + β ^ 2 * L g₂ x y t := by
  rw [hadd _ _ (hg₀.add (hg₁.const_mul β)) (hg₂.const_mul (β ^ 2)),
    hadd _ _ hg₀ (hg₁.const_mul β), hmul, hmul]

private noncomputable def surf0 (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ -deriv3 0 0 1 f x y t

private noncomputable def scM (c : ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ := fun x y t ↦ c * d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f x y t

private noncomputable def scD (c : ℝ) (a b c' : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ c * deriv3 a b c' f x y t

private lemma partialOp_scM (L : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hmul : ∀ c a x y t, L (fun x' y' t' ↦ c * a x' y' t') x y t = c * L a x y t)
    (c : ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    L (scM c a₁ b₁ c₁ a₂ b₂ c₂ f) x y t = c * L (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t :=
  hmul c (d3Mul a₁ b₁ c₁ a₂ b₂ c₂ f) x y t

private lemma partialOp_scD (L : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hmul : ∀ c a x y t, L (fun x' y' t' ↦ c * a x' y' t') x y t = c * L a x y t)
    (c : ℝ) (a b c' : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    L (scD c a b c' f) x y t = c * L (deriv3 a b c' f) x y t :=
  hmul c (deriv3 a b c' f) x y t

private noncomputable def surf1List (A G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : List (ℝ → ℝ → ℝ → ℝ) :=
  [scM (-(1 / 2) * A) 1 0 0 1 0 0 f, scM (-(1 / 2) * A * G) 0 1 0 0 1 0 f,
   scD (1 / 2) 2 0 1 f, scD ((1 / 2) * G) 0 2 1 f]

private noncomputable def surf1 (A G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  sum3 (surf1List A G f)

private noncomputable def surf2List (A G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : List (ℝ → ℝ → ℝ → ℝ) :=
  [scM (-(1 / 2) * A) 2 0 0 2 0 0 f, scM ((1 / 2) * A) 1 0 0 3 0 0 f,
   scM (-A * G) 2 0 0 0 2 0 f, scM ((1 / 2) * A * G) 1 0 0 1 2 0 f,
   scM ((1 / 2) * A * G) 0 1 0 2 1 0 f, scM (-(1 / 2) * A * G ^ 2) 0 2 0 0 2 0 f,
   scM ((1 / 2) * A * G ^ 2) 0 1 0 0 3 0 f, scD (-(1 / 24)) 4 0 1 f,
   scD (-(1 / 12) * G) 2 2 1 f, scD (-(1 / 24) * G ^ 2) 0 4 1 f,
   scM (-A) 0 0 1 2 0 1 f, scM (-A * G) 0 0 1 0 2 1 f]

private noncomputable def surf2 (A G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  sum3 (surf2List A G f)

private lemma isSmooth3_surf0 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) : IsSmooth3 (surf0 f) :=
  (hf.deriv3 0 0 1).neg

private lemma surf1List_smooth {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G : ℝ) :
    ∀ g ∈ surf1List A G f, IsSmooth3 g := by
  have hm := isSmooth3_d3Mul hf; have hd := hf.deriv3
  simp only [surf1List, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;>
    first | exact (hm _ _ _ _ _ _).const_mul _ | exact (hd _ _ _).const_mul _

private lemma surf2List_smooth {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G : ℝ) :
    ∀ g ∈ surf2List A G f, IsSmooth3 g := by
  have hm := isSmooth3_d3Mul hf; have hd := hf.deriv3
  simp only [surf2List, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact (hm _ _ _ _ _ _).const_mul _ | exact (hd _ _ _).const_mul _

private lemma isSmooth3_surf1 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G : ℝ) :
    IsSmooth3 (surf1 A G f) := isSmooth3_sum3 (surf1List_smooth hf A G)

private lemma isSmooth3_surf2 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G : ℝ) :
    IsSmooth3 (surf2 A G f) := isSmooth3_sum3 (surf2List_smooth hf A G)

private lemma case2SurfaceFromFExact_eq_poly (A G β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case2SurfaceFromFExact (A * β) β (G * β) f =
      fun x y t ↦ surf0 f x y t + β * surf1 A G f x y t + β ^ 2 * surf2 A G f x y t :=
  ext3 fun x y t ↦ by
    by_cases hβ : β = 0
    · subst hβ; simp [case2SurfaceFromFExact_apply, case2DynamicRhsExact_apply,
        surf0, deriv3_zero_zero_one]
    · rw [case2SurfaceFromFExact_apply, case2DynamicRhsExact_apply, mul_div_cancel_right₀ G hβ]
      simp only [surf0, surf1, surf2, surf1List, surf2List, scM, scD, sum3, d3Mul,
        deriv3_one_zero_zero, deriv3_zero_one_zero, deriv3_zero_zero_one]; ring

private lemma case2SurfaceFromFExact_continuousAt
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G x y t : ℝ) :
    ContinuousAt (fun β ↦ case2SurfaceFromFExact (A * β) β (G * β) f x y t) 0 ∧
    ContinuousAt (fun β ↦ partialX (case2SurfaceFromFExact (A * β) β (G * β) f) x y t) 0 ∧
    ContinuousAt (fun β ↦ partialY (case2SurfaceFromFExact (A * β) β (G * β) f) x y t) 0 := by
  have hs0 := isSmooth3_surf0 hf; have hs1 := isSmooth3_surf1 hf A G
  have hs2 := isSmooth3_surf2 hf A G
  have hpoly : ∀ β, case2SurfaceFromFExact (A * β) β (G * β) f =
      fun x' y' t' ↦ surf0 f x' y' t' + β * surf1 A G f x' y' t' + β ^ 2 * surf2 A G f x' y' t' :=
    fun β ↦ case2SurfaceFromFExact_eq_poly A G β f
  refine ⟨by simpa only [hpoly] using (by fun_prop : ContinuousAt
      (fun β ↦ surf0 f x y t + β * surf1 A G f x y t + β ^ 2 * surf2 A G f x y t) 0), ?_, ?_⟩
  · simpa only [hpoly, op_poly3 partialX (fun _ _ ha hb ↦ partialX_add_apply ha hb)
      partialX_const_mul_apply hs0 hs1 hs2 _ x y t] using (by fun_prop : ContinuousAt
      (fun β ↦ partialX (surf0 f) x y t + β * partialX (surf1 A G f) x y t +
        β ^ 2 * partialX (surf2 A G f) x y t) 0)
  · simpa only [hpoly, op_poly3 partialY (fun _ _ ha hb ↦ partialY_add_apply ha hb)
      partialY_const_mul_apply hs0 hs1 hs2 _ x y t] using (by fun_prop : ContinuousAt
      (fun β ↦ partialY (surf0 f) x y t + β * partialY (surf1 A G f) x y t +
        β ^ 2 * partialY (surf2 A G f) x y t) 0)

/-- Smooth counterexample separating `case2SurfaceFromFExact` from the printed inversion formula
`case2SurfaceFromFPaper` (``, line 284): on $f(x, y, t) = t(1 + x^2)$ and $h = 0$
at $(0, 0, 1)$, the two formulas differ by $-4\alpha\beta \neq 0$, and the printed formula fails
to satisfy either `case2Boussinesq2ExactRes` or `scaledDynamicRes` ($\tau = 0$) to $O(\beta^3)$ on
`𝓝[>] (0 : ℝ)` whenever $A \neq 0$. -/
theorem r8c3eta_misprint_counterexample {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (γ : ℝ)
    {A : ℝ} (hA : A ≠ 0) (G D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ t * (1 + x ^ 2)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth2 h ∧
      case2SurfaceFromFExact α β γ f 0 0 1 ≠ case2SurfaceFromFPaper α β γ f 0 0 1 ∧
      ¬ (fun b ↦ case2Boussinesq2ExactRes (A * b) b (G * b) f
          (case2SurfaceFromFPaper (A * b) b (G * b) f) 0 0 1)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) ∧
      ¬ (fun b ↦ scaledDynamicRes (A * b) b (G * b) 0
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h))
          (case2SurfaceFromFPaper (A * b) b (G * b) f) 0 0 1)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ t * (1 + x ^ 2)
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordT.mul ((IsSmooth3.const 1).add (isSmooth3_coordX.pow 2))
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hfs : f = sep3 (fun x ↦ 1 + x ^ 2) (fun _ ↦ 1) (fun t ↦ t) :=
    ext3 fun x y t ↦ by simp [f, sep3]; ring
  have hp : IsSmooth1 (fun x : ℝ ↦ 1 + x ^ 2) := (IsSmooth1.const 1).add (isSmooth1_id.pow 2)
  have hft : partialT f 0 0 1 = 1 := by
    rw [hfs, ← deriv3_zero_zero_one, deriv3_sep3 hp (IsSmooth1.const 1) isSmooth1_id]; simp [sep3]
  have hfxxt : deriv3 2 0 1 f 0 0 1 = 2 := by
    rw [hfs, deriv3_sep3 hp (IsSmooth1.const 1) isSmooth1_id, deriv_two_one_add_sq]; simp [sep3]
  have hmid : ∀ k nt, deriv3 0 (k + 1) nt f 0 0 1 = 0 := fun k nt ↦ by
    rw [hfs]; exact deriv3_sep3_const_mid hp 1 isSmooth1_id 0 k nt 0 0 1
  have hfy : partialY f 0 0 1 = 0 := by rw [← deriv3_zero_one_zero]; exact hmid 0 0
  have hsub : ∀ a b g, case2SurfaceFromFExact a b g f 0 0 1 -
      case2SurfaceFromFPaper a b g f 0 0 1 = -4 * a * b := fun a b g ↦ by
    have hd := case2DynamicRhsExact_sub_paper a b g f 0 0 1
    rw [hfy, hmid 1 0, hmid 2 0] at hd
    rw [case2SurfaceFromFExact_apply, case2SurfaceFromFPaper_apply, hft, hfxxt, hmid 1 1]; linarith
  have hsub_b : ∀ b, case2SurfaceFromFPaper (A * b) b (G * b) f 0 0 1 =
      case2SurfaceFromFExact (A * b) b (G * b) f 0 0 1 + 4 * A * b ^ 2 :=
    fun b ↦ by linarith [hsub (A * b) b (G * b)]
  have hrem_b2 : (fun b ↦ case2Boussinesq2ExactRes (A * b) b (G * b) f
      (case2SurfaceFromFPaper (A * b) b (G * b) f) 0 0 1 - 4 * A * b ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
    refine ((case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO A G f 0 0 1).add
      (isBigO_pow_nhdsGT_of_eq_mul (Q := fun b ↦ -8 * A ^ 2 * b) (by fun_prop)
        fun _ _ ↦ rfl)).congr' (Filter.Eventually.of_forall fun b ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [case2Boussinesq2ExactRes_eq_rearranged (A * b) b (G * b) f
        (case2SurfaceFromFPaper (A * b) b (G * b) f),
      case2Boussinesq2ExactRes_eq_rearranged (A * b) b (G * b) f
        (case2SurfaceFromFExact (A * b) b (G * b) f), hsub_b b, hfxxt, hmid 1 1]; ring
  have hnot_b2 : ¬ (fun b ↦ case2Boussinesq2ExactRes (A * b) b (G * b) f
      (case2SurfaceFromFPaper (A * b) b (G * b) f) 0 0 1)
      =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) :=
    not_isBigO_pow_nhdsGT_of_eq_add_bigO (mul_ne_zero (by norm_num) hA) (by omega) hrem_b2
  have hcont_pap : ContinuousAt (fun b ↦ case2SurfaceFromFPaper (A * b) b (G * b) f 0 0 1) 0 := by
    have heq2 : (fun b ↦ case2SurfaceFromFPaper (A * b) b (G * b) f 0 0 1) =
        fun b ↦ case2SurfaceFromFExact (A * b) b (G * b) f 0 0 1 + 4 * A * b ^ 2 := funext hsub_b
    rw [heq2]; exact (case2SurfaceFromFExact_continuousAt hf A G 0 0 1).1.add (by fun_prop)
  refine ⟨hf, hh, fun heq ↦
    mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) hα) hβ (by linarith [hsub α β γ]),
    hnot_b2, fun hd ↦ hnot_b2 ?_⟩
  simpa only [sub_sub_cancel] using hd.sub (scaledDynamicRes_zeroST_case2_varying_isBigO hf hh
    (fun b ↦ case2SurfaceFromFPaper (A * b) b (G * b) f) A G D 0 0 1 hcont_pap)

/-! ### Second-Order Single Nonlinear Wave Equation (``) -/

/-- Exact second-order (2+1)-dimensional single nonlinear wave equation residual (``,
lines 291–365) for the velocity-potential function $f(x, y, t)$ under $\alpha = A\beta$,
$\gamma = G\beta$, $\delta = D\beta^2$, grouped by powers $\beta^0, \beta^1, \beta^2$. -/
noncomputable def case2WaveEqExactRes
    (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t) +
    β * (-A * (partialT f x y t * deriv3 2 0 0 f x y t +
        2 * partialX f x y t * deriv3 1 0 1 f x y t) -
      A * G * (partialT f x y t * deriv3 0 2 0 f x y t +
        2 * partialY f x y t * deriv3 0 1 1 f x y t) +
      (1 / 2) * deriv3 2 0 2 f x y t + (1 / 2) * G * deriv3 0 2 2 f x y t -
      (1 / 6) * deriv3 4 0 0 f x y t - (1 / 3) * G * deriv3 2 2 0 f x y t -
      (1 / 6) * G ^ 2 * deriv3 0 4 0 f x y t) +
    β ^ 2 * ((-(1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) * deriv3 6 0 0 f x y t +
        G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) * deriv3 4 2 0 f x y t) +
        G ^ 2 * (-(1 / 24) * deriv3 0 4 2 f x y t + (1 / 40) * deriv3 2 4 0 f x y t) +
        (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t) +
      (-D * (partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t) -
        D * G * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t)) +
      (-A * (deriv3 0 0 2 f x y t * deriv3 2 0 1 f x y t + partialT f x y t *
          deriv3 2 0 2 f x y t) + A * (-(1 / 2) * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t +
          deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t + partialX f x y t * deriv3 3 0 1 f x y t +
          (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t)) +
      (-A * G * (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t + partialT f x y t *
          deriv3 0 2 2 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
          partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
          deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
          deriv3 0 1 1 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
          partialT f x y t * deriv3 2 2 0 f x y t)) +
      A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t +
        deriv3 0 1 1 f x y t * deriv3 0 3 0 f x y t + partialY f x y t * deriv3 0 3 1 f x y t +
        (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) +
      (-(3 / 2) * A ^ 2 * partialX f x y t ^ 2 * deriv3 2 0 0 f x y t + A ^ 2 * G *
        (-(1 / 2) * deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
          deriv3 2 0 0 f x y t - 2 * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t) -
        (3 / 2) * A ^ 2 * G ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t))

theorem case2WaveEqExactRes_def (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2WaveEqExactRes A G D β f h = fun x y t ↦ (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t -
      deriv3 0 0 2 f x y t) + β * (-A * (partialT f x y t * deriv3 2 0 0 f x y t + 2 *
      partialX f x y t * deriv3 1 0 1 f x y t) - A * G * (partialT f x y t * deriv3 0 2 0 f x y t +
      2 * partialY f x y t * deriv3 0 1 1 f x y t) + (1 / 2) * deriv3 2 0 2 f x y t + (1 / 2) * G *
      deriv3 0 2 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t - (1 / 3) * G * deriv3 2 2 0 f x y t -
      (1 / 6) * G ^ 2 * deriv3 0 4 0 f x y t) + β ^ 2 * ((-(1 / 24) * deriv3 4 0 2 f x y t +
      (1 / 120) * deriv3 6 0 0 f x y t + G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) *
      deriv3 4 2 0 f x y t) + G ^ 2 * (-(1 / 24) * deriv3 0 4 2 f x y t + (1 / 40) *
      deriv3 2 4 0 f x y t) + (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t) + (-D * (partial2X h x y *
      partialX f x y t + h x y * deriv3 2 0 0 f x y t) - D * G * (partial2Y h x y *
      partialY f x y t + h x y * deriv3 0 2 0 f x y t)) + (-A * (deriv3 0 0 2 f x y t *
      deriv3 2 0 1 f x y t + partialT f x y t * deriv3 2 0 2 f x y t) + A * (-(1 / 2) *
      deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t + deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t +
      partialX f x y t * deriv3 3 0 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t)) +
      (-A * G * (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t + partialT f x y t *
      deriv3 0 2 2 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
      partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 0 1 1 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
      partialT f x y t * deriv3 2 2 0 f x y t)) + A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t *
      deriv3 0 2 1 f x y t + deriv3 0 1 1 f x y t * deriv3 0 3 0 f x y t + partialY f x y t *
      deriv3 0 3 1 f x y t + (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) + (-(3 / 2) *
      A ^ 2 * partialX f x y t ^ 2 * deriv3 2 0 0 f x y t + A ^ 2 * G * (-(1 / 2) *
      deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
      deriv3 2 0 0 f x y t - 2 * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t) -
      (3 / 2) * A ^ 2 * G ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t)) := rfl

@[simp, grind =] theorem case2WaveEqExactRes_apply
    (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2WaveEqExactRes A G D β f h x y t = (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t -
      deriv3 0 0 2 f x y t) + β * (-A * (partialT f x y t * deriv3 2 0 0 f x y t + 2 *
      partialX f x y t * deriv3 1 0 1 f x y t) - A * G * (partialT f x y t * deriv3 0 2 0 f x y t +
      2 * partialY f x y t * deriv3 0 1 1 f x y t) + (1 / 2) * deriv3 2 0 2 f x y t + (1 / 2) * G *
      deriv3 0 2 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t - (1 / 3) * G * deriv3 2 2 0 f x y t -
      (1 / 6) * G ^ 2 * deriv3 0 4 0 f x y t) + β ^ 2 * ((-(1 / 24) * deriv3 4 0 2 f x y t +
      (1 / 120) * deriv3 6 0 0 f x y t + G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) *
      deriv3 4 2 0 f x y t) + G ^ 2 * (-(1 / 24) * deriv3 0 4 2 f x y t + (1 / 40) *
      deriv3 2 4 0 f x y t) + (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t) + (-D * (partial2X h x y *
      partialX f x y t + h x y * deriv3 2 0 0 f x y t) - D * G * (partial2Y h x y *
      partialY f x y t + h x y * deriv3 0 2 0 f x y t)) + (-A * (deriv3 0 0 2 f x y t *
      deriv3 2 0 1 f x y t + partialT f x y t * deriv3 2 0 2 f x y t) + A * (-(1 / 2) *
      deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t + deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t +
      partialX f x y t * deriv3 3 0 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t)) +
      (-A * G * (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t + partialT f x y t *
      deriv3 0 2 2 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
      partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 0 1 1 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
      partialT f x y t * deriv3 2 2 0 f x y t)) + A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t *
      deriv3 0 2 1 f x y t + deriv3 0 1 1 f x y t * deriv3 0 3 0 f x y t + partialY f x y t *
      deriv3 0 3 1 f x y t + (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) + (-(3 / 2) *
      A ^ 2 * partialX f x y t ^ 2 * deriv3 2 0 0 f x y t + A ^ 2 * G * (-(1 / 2) *
      deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
      deriv3 2 0 0 f x y t - 2 * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t) -
      (3 / 2) * A ^ 2 * G ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t)) := rfl

/-- Verbatim printed second-order nonlinear wave equation residual `` (lines
291–365 of `main.tex`, interpreting `h_h` on line 342 as
`partial2Y h`). -/
noncomputable def case2WaveEqPaperRes
    (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t - A * G *
    (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t + partialT f x y t * deriv3 0 2 2 f x y t) - A *
    (deriv3 0 0 2 f x y t * deriv3 2 0 1 f x y t + partialT f x y t * deriv3 2 0 2 f x y t) +
    β * (-G * A ^ 2 * (deriv3 0 2 1 f x y t * partialX f x y t * deriv3 1 0 1 f x y t +
      partialT f x y t * partialX f x y t * deriv3 1 2 1 f x y t * A ^ 2 + partialT f x y t *
      deriv3 0 2 1 f x y t * deriv3 2 0 0 f x y t + partialY f x y t * deriv3 1 1 0 f x y t *
      deriv3 2 0 1 f x y t + partialT f x y t * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t -
      partialT f x y t * partialY f x y t * deriv3 2 1 1 f x y t + partialT f x y t *
      deriv3 0 2 0 f x y t) - G ^ 2 * A ^ 2 * (partialY f x y t * deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t + partialT f x y t * deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t +
      partialT f x y t * partialY f x y t * deriv3 0 3 1 f x y t) - A ^ 2 * (partialX f x y t *
      deriv3 1 0 1 f x y t * deriv3 2 0 1 f x y t - partialT f x y t * deriv3 2 0 0 f x y t *
      deriv3 2 0 1 f x y t - partialT f x y t * partialX f x y t * deriv3 3 0 1 f x y t) - 2 * G *
      A * partialY f x y t * deriv3 1 1 0 f x y t - 2 * partialX f x y t * deriv3 1 0 1 f x y t -
      A * partialT f x y t * deriv3 2 0 0 f x y t + (1 / 2) * G * deriv3 0 2 2 f x y t - (1 / 6) *
      G ^ 2 * deriv3 0 4 0 f x y t + (1 / 2) * deriv3 2 0 2 f x y t - (1 / 3) * G *
      deriv3 2 2 0 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) + β ^ 2 * (A ^ 2 * G ^ 3 *
      (deriv3 1 1 0 f x y t * deriv3 0 2 1 f x y t * deriv3 0 3 0 f x y t + partialT f x y t *
      deriv3 0 3 0 f x y t * deriv3 0 3 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 0 4 0 f x y t) + (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t + A ^ 2 * G ^ 2 *
      (-(3 / 2) * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t + (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 1 2 0 f x y t * deriv3 1 2 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 4 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 1 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 2 2 0 f x y t) + A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 0 3 0 f x y t + partialY f x y t * deriv3 0 3 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) + A ^ 2 * G * (-(1 / 2) *
      deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
      deriv3 2 0 0 f x y t + (1 / 2) * deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t *
      deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t * deriv3 2 0 1 f x y t *
      deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t * deriv3 2 1 0 f x y t *
      deriv3 2 1 1 f x y t + (1 / 2) * deriv3 0 2 1 f x y t * deriv3 1 0 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 0 f x y t *
      deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 4 0 0 f x y t + partialT f x y t * deriv3 2 0 1 f x y t * deriv3 2 2 0 f x y t - 2 *
      partialY f x y t * partialX f x y t * deriv3 1 1 0 f x y t) + G ^ 2 * (-(1 / 24) *
      deriv3 0 4 2 f x y t + (1 / 40) * deriv3 2 4 0 f x y t) + D * G * (-partial2Y h x y *
      partialY f x y t - h x y * deriv3 0 2 0 f x y t) - D * (h x y * partialX f x y t + h x y *
      deriv3 2 0 0 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
      partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
      partialT f x y t * deriv3 2 2 0 f x y t) + G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) *
      deriv3 4 2 0 f x y t) + A * (-(1 / 2) * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t + partialX f x y t * deriv3 3 0 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t) + A ^ 2 * ((1 / 2) * deriv3 1 0 1 f x y t *
      deriv3 2 0 1 f x y t * deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 3 0 0 f x y t * deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 2 0 1 f x y t * deriv3 4 0 0 f x y t) - (1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) *
      deriv3 6 0 0 f x y t)

theorem case2WaveEqPaperRes_def (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2WaveEqPaperRes A G D β f h = fun x y t ↦ deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t -
      deriv3 0 0 2 f x y t - A * G * (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t +
      partialT f x y t * deriv3 0 2 2 f x y t) - A * (deriv3 0 0 2 f x y t * deriv3 2 0 1 f x y t +
      partialT f x y t * deriv3 2 0 2 f x y t) + β * (-G * A ^ 2 * (deriv3 0 2 1 f x y t *
      partialX f x y t * deriv3 1 0 1 f x y t + partialT f x y t * partialX f x y t *
      deriv3 1 2 1 f x y t * A ^ 2 + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t + partialY f x y t * deriv3 1 1 0 f x y t * deriv3 2 0 1 f x y t +
      partialT f x y t * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t - partialT f x y t *
      partialY f x y t * deriv3 2 1 1 f x y t + partialT f x y t * deriv3 0 2 0 f x y t) - G ^ 2 *
      A ^ 2 * (partialY f x y t * deriv3 1 1 0 f x y t * deriv3 0 2 1 f x y t + partialT f x y t *
      deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t + partialT f x y t * partialY f x y t *
      deriv3 0 3 1 f x y t) - A ^ 2 * (partialX f x y t * deriv3 1 0 1 f x y t *
      deriv3 2 0 1 f x y t - partialT f x y t * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t -
      partialT f x y t * partialX f x y t * deriv3 3 0 1 f x y t) - 2 * G * A * partialY f x y t *
      deriv3 1 1 0 f x y t - 2 * partialX f x y t * deriv3 1 0 1 f x y t - A * partialT f x y t *
      deriv3 2 0 0 f x y t + (1 / 2) * G * deriv3 0 2 2 f x y t - (1 / 6) * G ^ 2 *
      deriv3 0 4 0 f x y t + (1 / 2) * deriv3 2 0 2 f x y t - (1 / 3) * G * deriv3 2 2 0 f x y t -
      (1 / 6) * deriv3 4 0 0 f x y t) + β ^ 2 * (A ^ 2 * G ^ 3 * (deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t * deriv3 0 3 0 f x y t + partialT f x y t * deriv3 0 3 0 f x y t *
      deriv3 0 3 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t * deriv3 0 4 0 f x y t) +
      (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t + A ^ 2 * G ^ 2 * (-(3 / 2) *
      partialY f x y t ^ 2 * deriv3 0 2 0 f x y t + (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 1 2 0 f x y t * deriv3 1 2 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 4 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 1 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 2 2 0 f x y t) + A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 0 3 0 f x y t + partialY f x y t * deriv3 0 3 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) + A ^ 2 * G * (-(1 / 2) *
      deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
      deriv3 2 0 0 f x y t + (1 / 2) * deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t *
      deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t * deriv3 2 0 1 f x y t *
      deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t * deriv3 2 1 0 f x y t *
      deriv3 2 1 1 f x y t + (1 / 2) * deriv3 0 2 1 f x y t * deriv3 1 0 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 0 f x y t *
      deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 4 0 0 f x y t + partialT f x y t * deriv3 2 0 1 f x y t * deriv3 2 2 0 f x y t - 2 *
      partialY f x y t * partialX f x y t * deriv3 1 1 0 f x y t) + G ^ 2 * (-(1 / 24) *
      deriv3 0 4 2 f x y t + (1 / 40) * deriv3 2 4 0 f x y t) + D * G * (-partial2Y h x y *
      partialY f x y t - h x y * deriv3 0 2 0 f x y t) - D * (h x y * partialX f x y t + h x y *
      deriv3 2 0 0 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
      partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
      partialT f x y t * deriv3 2 2 0 f x y t) + G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) *
      deriv3 4 2 0 f x y t) + A * (-(1 / 2) * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t + partialX f x y t * deriv3 3 0 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t) + A ^ 2 * ((1 / 2) * deriv3 1 0 1 f x y t *
      deriv3 2 0 1 f x y t * deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 3 0 0 f x y t * deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 2 0 1 f x y t * deriv3 4 0 0 f x y t) - (1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) *
      deriv3 6 0 0 f x y t) := rfl

@[simp, grind =] theorem case2WaveEqPaperRes_apply
    (A G D β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2WaveEqPaperRes A G D β f h x y t = deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t -
      deriv3 0 0 2 f x y t - A * G * (deriv3 0 0 2 f x y t * deriv3 0 2 1 f x y t +
      partialT f x y t * deriv3 0 2 2 f x y t) - A * (deriv3 0 0 2 f x y t * deriv3 2 0 1 f x y t +
      partialT f x y t * deriv3 2 0 2 f x y t) + β * (-G * A ^ 2 * (deriv3 0 2 1 f x y t *
      partialX f x y t * deriv3 1 0 1 f x y t + partialT f x y t * partialX f x y t *
      deriv3 1 2 1 f x y t * A ^ 2 + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t + partialY f x y t * deriv3 1 1 0 f x y t * deriv3 2 0 1 f x y t +
      partialT f x y t * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t - partialT f x y t *
      partialY f x y t * deriv3 2 1 1 f x y t + partialT f x y t * deriv3 0 2 0 f x y t) - G ^ 2 *
      A ^ 2 * (partialY f x y t * deriv3 1 1 0 f x y t * deriv3 0 2 1 f x y t + partialT f x y t *
      deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t + partialT f x y t * partialY f x y t *
      deriv3 0 3 1 f x y t) - A ^ 2 * (partialX f x y t * deriv3 1 0 1 f x y t *
      deriv3 2 0 1 f x y t - partialT f x y t * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t -
      partialT f x y t * partialX f x y t * deriv3 3 0 1 f x y t) - 2 * G * A * partialY f x y t *
      deriv3 1 1 0 f x y t - 2 * partialX f x y t * deriv3 1 0 1 f x y t - A * partialT f x y t *
      deriv3 2 0 0 f x y t + (1 / 2) * G * deriv3 0 2 2 f x y t - (1 / 6) * G ^ 2 *
      deriv3 0 4 0 f x y t + (1 / 2) * deriv3 2 0 2 f x y t - (1 / 3) * G * deriv3 2 2 0 f x y t -
      (1 / 6) * deriv3 4 0 0 f x y t) + β ^ 2 * (A ^ 2 * G ^ 3 * (deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t * deriv3 0 3 0 f x y t + partialT f x y t * deriv3 0 3 0 f x y t *
      deriv3 0 3 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t * deriv3 0 4 0 f x y t) +
      (1 / 120) * G ^ 3 * deriv3 0 6 0 f x y t + A ^ 2 * G ^ 2 * (-(3 / 2) *
      partialY f x y t ^ 2 * deriv3 0 2 0 f x y t + (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 1 2 0 f x y t * deriv3 1 2 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 4 0 f x y t * deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t *
      deriv3 0 2 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 1 f x y t * deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 0 3 0 f x y t * deriv3 2 1 1 f x y t + partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 2 2 0 f x y t) + A * G ^ 2 * (-(1 / 2) * deriv3 0 2 0 f x y t * deriv3 0 2 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 0 3 0 f x y t + partialY f x y t * deriv3 0 3 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 0 4 0 f x y t) + A ^ 2 * G * (-(1 / 2) *
      deriv3 0 2 0 f x y t * partialX f x y t ^ 2 - (1 / 2) * partialY f x y t ^ 2 *
      deriv3 2 0 0 f x y t + (1 / 2) * deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t *
      deriv3 2 0 1 f x y t + (1 / 2) * deriv3 1 1 0 f x y t * deriv3 2 0 1 f x y t *
      deriv3 2 1 0 f x y t + (1 / 2) * partialT f x y t * deriv3 2 1 0 f x y t *
      deriv3 2 1 1 f x y t + (1 / 2) * deriv3 0 2 1 f x y t * deriv3 1 0 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 1 f x y t *
      deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t * deriv3 1 2 0 f x y t *
      deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t * deriv3 0 2 1 f x y t *
      deriv3 4 0 0 f x y t + partialT f x y t * deriv3 2 0 1 f x y t * deriv3 2 2 0 f x y t - 2 *
      partialY f x y t * partialX f x y t * deriv3 1 1 0 f x y t) + G ^ 2 * (-(1 / 24) *
      deriv3 0 4 2 f x y t + (1 / 40) * deriv3 2 4 0 f x y t) + D * G * (-partial2Y h x y *
      partialY f x y t - h x y * deriv3 0 2 0 f x y t) - D * (h x y * partialX f x y t + h x y *
      deriv3 2 0 0 f x y t) + A * G * (deriv3 1 0 1 f x y t * deriv3 1 2 0 f x y t +
      partialX f x y t * deriv3 1 2 1 f x y t - (1 / 2) * deriv3 0 2 1 f x y t *
      deriv3 2 0 0 f x y t - (1 / 2) * deriv3 0 2 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 1 0 f x y t * deriv3 2 1 0 f x y t + partialY f x y t * deriv3 2 1 1 f x y t +
      partialT f x y t * deriv3 2 2 0 f x y t) + G * (-(1 / 12) * deriv3 2 2 2 f x y t + (1 / 40) *
      deriv3 4 2 0 f x y t) + A * (-(1 / 2) * deriv3 2 0 0 f x y t * deriv3 2 0 1 f x y t +
      deriv3 1 0 1 f x y t * deriv3 3 0 0 f x y t + partialX f x y t * deriv3 3 0 1 f x y t +
      (1 / 2) * partialT f x y t * deriv3 4 0 0 f x y t) + A ^ 2 * ((1 / 2) * deriv3 1 0 1 f x y t *
      deriv3 2 0 1 f x y t * deriv3 3 0 0 f x y t + (1 / 2) * partialT f x y t *
      deriv3 3 0 0 f x y t * deriv3 3 0 1 f x y t + (1 / 2) * partialT f x y t *
      deriv3 2 0 1 f x y t * deriv3 4 0 0 f x y t) - (1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) *
      deriv3 6 0 0 f x y t) := rfl

private lemma sm_m3 {a b c : ℝ → ℝ → ℝ → ℝ}
    (ha : IsSmooth3 a) (hb : IsSmooth3 b) (hc : IsSmooth3 c) :
    IsSmooth3 (fun x y t ↦ a x y t * b x y t * c x y t) := ha *ₛ hb *ₛ hc

private lemma sm_cm2 {a b : ℝ → ℝ → ℝ → ℝ} (r : ℝ) (ha : IsSmooth3 a) (hb : IsSmooth3 b) :
    IsSmooth3 (fun x y t ↦ r * a x y t * b x y t) := sm_c r ha *ₛ hb

private lemma sm_cm3 {a b c : ℝ → ℝ → ℝ → ℝ} (r : ℝ)
    (ha : IsSmooth3 a) (hb : IsSmooth3 b) (hc : IsSmooth3 c) :
    IsSmooth3 (fun x y t ↦ r * a x y t * b x y t * c x y t) := sm_c r ha *ₛ hb *ₛ hc

private lemma isSmooth3_lift_const {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g) :
    IsSmooth3 (fun x y (_ : ℝ) ↦ g x y) := by
  rw [← liftBathymetry_def g]; exact hg.liftBathymetry

/-- Smoothness closure of `case2WaveEqExactRes`. -/
theorem IsSmooth3.case2WaveEqExactRes
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D β : ℝ) :
    IsSmooth3 (case2WaveEqExactRes A G D β f h) := by
  have hd := hf.deriv3; have hfx := hf.partialX; have hfy := hf.partialY; have hft := hf.partialT
  have hh0 := isSmooth3_lift_const hh; have hhx := isSmooth3_lift_const hh.partial2X
  have hhy := isSmooth3_lift_const hh.partial2Y
  rw [case2WaveEqExactRes_def]
  let b0 := hd 2 0 0 +ₛ sm_c G (hd 0 2 0) -ₛ hd 0 0 2
  let b1 := sm_c (-A) (hft *ₛ hd 2 0 0 +ₛ sm_cm2 2 hfx (hd 1 0 1)) -ₛ
    sm_c (A * G) (hft *ₛ hd 0 2 0 +ₛ sm_cm2 2 hfy (hd 0 1 1)) +ₛ sm_c (1 / 2) (hd 2 0 2) +ₛ
    sm_c ((1 / 2) * G) (hd 0 2 2) -ₛ sm_c (1 / 6) (hd 4 0 0) -ₛ
    sm_c ((1 / 3) * G) (hd 2 2 0) -ₛ sm_c ((1 / 6) * G ^ 2) (hd 0 4 0)
  let s1 := sm_c (-(1 / 24)) (hd 4 0 2) +ₛ sm_c (1 / 120) (hd 6 0 0) +ₛ
    sm_c G (sm_c (-(1 / 12)) (hd 2 2 2) +ₛ sm_c (1 / 40) (hd 4 2 0)) +ₛ
    sm_c (G ^ 2) (sm_c (-(1 / 24)) (hd 0 4 2) +ₛ sm_c (1 / 40) (hd 2 4 0)) +ₛ
    sm_c ((1 / 120) * G ^ 3) (hd 0 6 0)
  let s2 := sm_c (-D) (hhx *ₛ hfx +ₛ hh0 *ₛ hd 2 0 0) -ₛ
    sm_c (D * G) (hhy *ₛ hfy +ₛ hh0 *ₛ hd 0 2 0)
  let s3 := sm_c (-A) (hd 0 0 2 *ₛ hd 2 0 1 +ₛ hft *ₛ hd 2 0 2) +ₛ
    sm_c A (sm_cm2 (-(1 / 2)) (hd 2 0 0) (hd 2 0 1) +ₛ hd 1 0 1 *ₛ hd 3 0 0 +ₛ
      hfx *ₛ hd 3 0 1 +ₛ sm_cm2 (1 / 2) hft (hd 4 0 0))
  let s4 := sm_c (-A * G) (hd 0 0 2 *ₛ hd 0 2 1 +ₛ hft *ₛ hd 0 2 2) +ₛ
    sm_c (A * G) (hd 1 0 1 *ₛ hd 1 2 0 +ₛ hfx *ₛ hd 1 2 1 -ₛ
      sm_cm2 (1 / 2) (hd 0 2 1) (hd 2 0 0) -ₛ sm_cm2 (1 / 2) (hd 0 2 0) (hd 2 0 1) +ₛ
      hd 0 1 1 *ₛ hd 2 1 0 +ₛ hfy *ₛ hd 2 1 1 +ₛ hft *ₛ hd 2 2 0)
  let s5 := sm_c (A * G ^ 2) (sm_cm2 (-(1 / 2)) (hd 0 2 0) (hd 0 2 1) +ₛ
    hd 0 1 1 *ₛ hd 0 3 0 +ₛ hfy *ₛ hd 0 3 1 +ₛ sm_cm2 (1 / 2) hft (hd 0 4 0))
  let s6 := sm_cm2 (-(3 / 2) * A ^ 2) (hfx.pow 2) (hd 2 0 0) +ₛ
    sm_c (A ^ 2 * G) (sm_cm2 (-(1 / 2)) (hd 0 2 0) (hfx.pow 2) -ₛ
      sm_cm2 (1 / 2) (hfy.pow 2) (hd 2 0 0) -ₛ sm_cm3 2 hfx hfy (hd 1 1 0)) -ₛ
    sm_cm2 ((3 / 2) * A ^ 2 * G ^ 2) (hfy.pow 2) (hd 0 2 0)
  exact b0 +ₛ sm_c β b1 +ₛ sm_c (β ^ 2) (s1 +ₛ s2 +ₛ s3 +ₛ s4 +ₛ s5 +ₛ s6)

/-- Smoothness closure of `case2WaveEqPaperRes`. -/
theorem IsSmooth3.case2WaveEqPaperRes
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D β : ℝ) :
    IsSmooth3 (case2WaveEqPaperRes A G D β f h) := by
  have hd := hf.deriv3; have hfx := hf.partialX; have hfy := hf.partialY; have hft := hf.partialT
  have hh0 := isSmooth3_lift_const hh; have hhy := isSmooth3_lift_const hh.partial2Y
  rw [case2WaveEqPaperRes_def]
  let b0 := hd 2 0 0 +ₛ sm_c G (hd 0 2 0) -ₛ hd 0 0 2 -ₛ
    sm_c (A * G) (hd 0 0 2 *ₛ hd 0 2 1 +ₛ hft *ₛ hd 0 2 2) -ₛ
    sm_c A (hd 0 0 2 *ₛ hd 2 0 1 +ₛ hft *ₛ hd 2 0 2)
  let p1 := sm_c (-G * A ^ 2) (sm_m3 (hd 0 2 1) hfx (hd 1 0 1) +ₛ
    sm_m3 hft hfx (hd 1 2 1) *ₛ IsSmooth3.const (A ^ 2) +ₛ sm_m3 hft (hd 0 2 1) (hd 2 0 0) +ₛ
    sm_m3 hfy (hd 1 1 0) (hd 2 0 1) +ₛ sm_m3 hft (hd 0 2 0) (hd 2 0 1) -ₛ
    sm_m3 hft hfy (hd 2 1 1) +ₛ hft *ₛ hd 0 2 0)
  let p2 := sm_c (G ^ 2 * A ^ 2) (sm_m3 hfy (hd 1 1 0) (hd 0 2 1) +ₛ
    sm_m3 hft (hd 0 2 0) (hd 0 2 1) +ₛ sm_m3 hft hfy (hd 0 3 1))
  let p3 := sm_c (A ^ 2) (sm_m3 hfx (hd 1 0 1) (hd 2 0 1) -ₛ
    sm_m3 hft (hd 2 0 0) (hd 2 0 1) -ₛ sm_m3 hft hfx (hd 3 0 1))
  let b1 := p1 -ₛ p2 -ₛ p3 -ₛ sm_cm2 (2 * G * A) hfy (hd 1 1 0) -ₛ sm_cm2 2 hfx (hd 1 0 1) -ₛ
    sm_cm2 A hft (hd 2 0 0) +ₛ sm_c ((1 / 2) * G) (hd 0 2 2) -ₛ
    sm_c ((1 / 6) * G ^ 2) (hd 0 4 0) +ₛ sm_c (1 / 2) (hd 2 0 2) -ₛ
    sm_c ((1 / 3) * G) (hd 2 2 0) -ₛ sm_c (1 / 6) (hd 4 0 0)
  let q1 := sm_c (A ^ 2 * G ^ 3) (sm_m3 (hd 1 1 0) (hd 0 2 1) (hd 0 3 0) +ₛ
    sm_m3 hft (hd 0 3 0) (hd 0 3 1) +ₛ sm_m3 hft (hd 0 2 1) (hd 0 4 0))
  let q2 := sm_c (A ^ 2 * G ^ 2) (sm_cm2 (-(3 / 2)) (hfy.pow 2) (hd 0 2 0) +ₛ
    sm_cm3 (1 / 2) (hd 0 2 1) (hd 1 0 1) (hd 1 2 0) +ₛ sm_cm3 (1 / 2) hft (hd 1 2 0) (hd 1 2 1) +ₛ
    sm_cm3 (1 / 2) (hd 1 1 0) (hd 0 3 0) (hd 2 0 1) +ₛ sm_cm3 (1 / 2) hft (hd 0 4 0) (hd 2 0 1) +ₛ
    sm_cm3 (1 / 2) (hd 1 1 0) (hd 0 2 1) (hd 2 1 0) +ₛ sm_cm3 (1 / 2) hft (hd 0 3 1) (hd 2 1 0) +ₛ
    sm_cm3 (1 / 2) hft (hd 0 3 0) (hd 2 1 1) +ₛ sm_m3 hft (hd 0 2 1) (hd 2 2 0))
  let q3 := sm_c (A * G ^ 2) (sm_cm2 (-(1 / 2)) (hd 0 2 0) (hd 0 2 1) +ₛ
    hd 1 1 0 *ₛ hd 0 3 0 +ₛ hfy *ₛ hd 0 3 1 +ₛ sm_cm2 (1 / 2) hft (hd 0 4 0))
  let q4 := sm_c (A ^ 2 * G) (sm_cm2 (-(1 / 2)) (hd 0 2 0) (hfx.pow 2) -ₛ
    sm_cm2 (1 / 2) (hfy.pow 2) (hd 2 0 0) +ₛ sm_cm3 (1 / 2) (hd 1 0 1) (hd 1 2 0) (hd 2 0 1) +ₛ
    sm_cm3 (1 / 2) (hd 1 1 0) (hd 2 0 1) (hd 2 1 0) +ₛ sm_cm3 (1 / 2) hft (hd 2 1 0) (hd 2 1 1) +ₛ
    sm_cm3 (1 / 2) (hd 0 2 1) (hd 1 0 1) (hd 3 0 0) +ₛ sm_cm3 (1 / 2) hft (hd 1 2 1) (hd 3 0 0) +ₛ
    sm_cm3 (1 / 2) hft (hd 1 2 0) (hd 3 0 1) +ₛ sm_cm3 (1 / 2) hft (hd 0 2 1) (hd 4 0 0) +ₛ
    sm_m3 hft (hd 2 0 1) (hd 2 2 0) -ₛ sm_cm3 2 hfy hfx (hd 1 1 0))
  let q5 := sm_c (A * G) (hd 1 0 1 *ₛ hd 1 2 0 +ₛ hfx *ₛ hd 1 2 1 -ₛ
    sm_cm2 (1 / 2) (hd 0 2 1) (hd 2 0 0) -ₛ sm_cm2 (1 / 2) (hd 0 2 0) (hd 2 0 1) +ₛ
    hd 1 1 0 *ₛ hd 2 1 0 +ₛ hfy *ₛ hd 2 1 1 +ₛ hft *ₛ hd 2 2 0)
  let q6 := sm_c A (sm_cm2 (-(1 / 2)) (hd 2 0 0) (hd 2 0 1) +ₛ hd 1 0 1 *ₛ hd 3 0 0 +ₛ
    hfx *ₛ hd 3 0 1 +ₛ sm_cm2 (1 / 2) hft (hd 4 0 0))
  let q7 := sm_c (A ^ 2) (sm_cm3 (1 / 2) (hd 1 0 1) (hd 2 0 1) (hd 3 0 0) +ₛ
    sm_cm3 (1 / 2) hft (hd 3 0 0) (hd 3 0 1) +ₛ sm_cm3 (1 / 2) hft (hd 2 0 1) (hd 4 0 0))
  let b2 := q1 +ₛ sm_c ((1 / 120) * G ^ 3) (hd 0 6 0) +ₛ q2 +ₛ q3 +ₛ q4 +ₛ
    sm_c (G ^ 2) (sm_c (-(1 / 24)) (hd 0 4 2) +ₛ sm_c (1 / 40) (hd 2 4 0)) +ₛ
    sm_c (D * G) (hhy.neg *ₛ hfy -ₛ hh0 *ₛ hd 0 2 0) -ₛ
    sm_c D (hh0 *ₛ hfx +ₛ hh0 *ₛ hd 2 0 0) +ₛ q5 +ₛ
    sm_c G (sm_c (-(1 / 12)) (hd 2 2 2) +ₛ sm_c (1 / 40) (hd 4 2 0)) +ₛ q6 +ₛ q7 -ₛ
    sm_c (1 / 24) (hd 4 0 2) +ₛ sm_c (1 / 120) (hd 6 0 0)
  exact b0 +ₛ sm_c β b1 +ₛ sm_c (β ^ 2) b2

private lemma partialX_surf0 {f : ℝ → ℝ → ℝ → ℝ} (x y t : ℝ) :
    partialX (surf0 f) x y t = -deriv3 1 0 1 f x y t := by
  change partialX (fun x y t ↦ -deriv3 0 0 1 f x y t) x y t = _
  rw [partialX_neg_apply, partialX_deriv3]

private lemma partialY_surf0 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (x y t : ℝ) :
    partialY (surf0 f) x y t = -deriv3 0 1 1 f x y t := by
  change partialY (fun x y t ↦ -deriv3 0 0 1 f x y t) x y t = _
  rw [partialY_neg_apply, partialY_deriv3 hf]

private lemma partialT_surf0 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (x y t : ℝ) :
    partialT (surf0 f) x y t = -deriv3 0 0 2 f x y t := by
  change partialT (fun x y t ↦ -deriv3 0 0 1 f x y t) x y t = _
  rw [partialT_neg_apply, partialT_deriv3 hf]

private lemma partialX_surf1 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G x y t : ℝ) :
    partialX (surf1 A G f) x y t = -A * (deriv3 1 0 0 f x y t * deriv3 2 0 0 f x y t +
      G * deriv3 0 1 0 f x y t * deriv3 1 1 0 f x y t) +
        (1 / 2) * (deriv3 3 0 1 f x y t + G * deriv3 1 2 1 f x y t) := by
  rw [surf1, partialOp_sum3 partialX (partialX_const_apply 0)
    (fun _ _ ha hb ↦ partialX_add_apply ha hb) (surf1List_smooth hf A G)]
  simp only [surf1List, List.map, sum3, partialOp_scM partialX partialX_const_mul_apply,
    partialOp_scD partialX partialX_const_mul_apply, partialX_d3Mul hf,
    partialX_deriv3, Nat.reduceAdd]; ring

private lemma partialY_surf1 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G x y t : ℝ) :
    partialY (surf1 A G f) x y t = -A * (deriv3 1 0 0 f x y t * deriv3 1 1 0 f x y t +
      G * deriv3 0 1 0 f x y t * deriv3 0 2 0 f x y t) +
        (1 / 2) * (deriv3 2 1 1 f x y t + G * deriv3 0 3 1 f x y t) := by
  rw [surf1, partialOp_sum3 partialY (partialY_const_apply 0)
    (fun _ _ ha hb ↦ partialY_add_apply ha hb) (surf1List_smooth hf A G)]
  simp only [surf1List, List.map, sum3, partialOp_scM partialY partialY_const_mul_apply,
    partialOp_scD partialY partialY_const_mul_apply, partialY_d3Mul hf,
    partialY_deriv3 hf, Nat.reduceAdd]; ring

private lemma partialT_surf1 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (A G x y t : ℝ) :
    partialT (surf1 A G f) x y t = -A * (deriv3 1 0 0 f x y t * deriv3 1 0 1 f x y t +
      G * deriv3 0 1 0 f x y t * deriv3 0 1 1 f x y t) +
        (1 / 2) * (deriv3 2 0 2 f x y t + G * deriv3 0 2 2 f x y t) := by
  rw [surf1, partialOp_sum3 partialT (partialT_const_apply 0)
    (fun _ _ ha hb ↦ partialT_add_apply ha hb) (surf1List_smooth hf A G)]
  simp only [surf1List, List.map, sum3, partialOp_scM partialT partialT_const_mul_apply,
    partialOp_scD partialT partialT_const_mul_apply, partialT_d3Mul hf,
    partialT_deriv3 hf, Nat.reduceAdd]; ring

/-- Elimination theorem (``, lines 288–367): under $\alpha = A\beta, \gamma = G\beta,
\delta = D\beta^2$, substituting $\eta = \mathrm{case2SurfaceFromFExact}$ into
`case2Boussinesq1ExactRes` yields `case2WaveEqExactRes` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`. -/
theorem case2Boussinesq1ExactRes_case2SurfaceFromFExact_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ case2Boussinesq1ExactRes (A * β) β (G * β) (D * β ^ 2) f
        (case2SurfaceFromFExact (A * β) β (G * β) f) h x y t -
      case2WaveEqExactRes A G D β f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  have hs0 := isSmooth3_surf0 hf; have hs1 := isSmooth3_surf1 hf A G
  have hs2 := isSmooth3_surf2 hf A G
  set s0 := surf0 f x y t; set s1 := surf1 A G f x y t; set s2 := surf2 A G f x y t
  set s0x := partialX (surf0 f) x y t; set s1x := partialX (surf1 A G f) x y t
  set s2x := partialX (surf2 A G f) x y t; set s0y := partialY (surf0 f) x y t
  set s1y := partialY (surf1 A G f) x y t; set s2y := partialY (surf2 A G f) x y t
  set Q : ℝ → ℝ := fun β ↦ A * ((s2x * partialX f x y t + s2 * deriv3 2 0 0 f x y t) +
      G * (s2y * partialY f x y t + s2 * deriv3 0 2 0 f x y t)) -
    (1 / 2) * A * ((s1x + β * s2x) * deriv3 3 0 0 f x y t + (s1 + β * s2) * deriv3 4 0 0 f x y t) -
    (1 / 2) * A * G * ((s1x + β * s2x) * deriv3 1 2 0 f x y t +
      2 * (s1 + β * s2) * deriv3 2 2 0 f x y t + (s1y + β * s2y) * deriv3 2 1 0 f x y t) -
    (1 / 2) * A * G ^ 2 * ((s1y + β * s2y) * deriv3 0 3 0 f x y t +
      (s1 + β * s2) * deriv3 0 4 0 f x y t)
  have ht2 : partialT (surf2 A G f) x y t = sum3 ((surf2List A G f).map partialT) x y t := by
    rw [surf2, partialOp_sum3 partialT (partialT_const_apply 0)
      (fun _ _ ha hb ↦ partialT_add_apply ha hb) (surf2List_smooth hf A G)]
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have hηβ : IsSmooth3 (fun x' y' t' ↦
      surf0 f x' y' t' + β * surf1 A G f x' y' t' + β ^ 2 * surf2 A G f x' y' t') :=
    hs0 +ₛ sm_c β hs1 +ₛ sm_c (β ^ 2) hs2
  have hx := op_poly3 partialX (fun _ _ ha hb ↦ partialX_add_apply ha hb)
    partialX_const_mul_apply hs0 hs1 hs2 β x y t
  have hy := op_poly3 partialY (fun _ _ ha hb ↦ partialY_add_apply ha hb)
    partialY_const_mul_apply hs0 hs1 hs2 β x y t
  have ht := op_poly3 partialT (fun _ _ ha hb ↦ partialT_add_apply ha hb)
    partialT_const_mul_apply hs0 hs1 hs2 β x y t
  have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ0
  have hdiv2 : A * β * (G * β) ^ 2 / β = A * G ^ 2 * β ^ 2 := by field_simp [hβ0]
  rw [case2SurfaceFromFExact_eq_poly A G β f,
    case2Boussinesq1ExactRes_eq hf hηβ hh (A * β) β (G * β) (D * β ^ 2) x y t,
    hx, hy, ht, hdiv, hdiv2, case2WaveEqExactRes_apply]
  dsimp only [Q, s0, s1, s2, s0x, s1x, s2x, s0y, s1y, s2y]
  rw [partialT_surf0 hf, partialT_surf1 hf, ht2, partialX_surf0, partialY_surf0 hf,
    partialX_surf1 hf, partialY_surf1 hf]
  simp only [surf0, surf1, surf1List, surf2List, scM, scD, List.map, sum3,
    partialOp_scM partialT partialT_const_mul_apply,
    partialOp_scD partialT partialT_const_mul_apply,
    partialT_d3Mul hf, partialT_deriv3 hf, Nat.reduceAdd]
  simp only [d3Mul, ← deriv3_one_zero_zero, ← deriv3_zero_one_zero, ← deriv3_zero_zero_one]; ring

/-- Converse asymptotic reconstruction (``, line 370): if $f$ satisfies the
second-order single nonlinear wave equation `case2WaveEqExactRes` up to $O(\beta^3)$ on
`𝓝[>] (0 : ℝ)`, then $f$ and $\eta = \mathrm{case2SurfaceFromFExact}$ jointly satisfy both
second-order (2+1)-dimensional Boussinesq equations (`case2Boussinesq1ExactRes` and
`case2Boussinesq2ExactRes`) up to $O(\beta^3)$. -/
theorem case2WaveEqExactRes_reconstruct_boussinesq_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) {A G D x y t : ℝ}
    (hw : (fun β ↦ case2WaveEqExactRes A G D β f h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3)) :
    (fun β ↦ case2Boussinesq1ExactRes (A * β) β (G * β) (D * β ^ 2) f
        (case2SurfaceFromFExact (A * β) β (G * β) f) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) ∧
    (fun β ↦ case2Boussinesq2ExactRes (A * β) β (G * β) f
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) :=
  ⟨by simpa only [sub_add_cancel] using
      (case2Boussinesq1ExactRes_case2SurfaceFromFExact_isBigO hf hh A G D x y t).add hw,
    case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO A G f x y t⟩

/-- Unconditional $O(\beta^3)$ bridge from the scaled Euler kinematic boundary residual at
$\varphi = \mathrm{potentialTrunc}\;6\;\beta\;(G\beta)\;f\;
(\mathrm{case2BottomF}\;\beta\;G\;D\;f\;h)$ and
$\eta = \mathrm{case2SurfaceFromFExact}\;(A\beta)\;\beta\;(G\beta)\;f$ to `case2WaveEqExactRes`. -/
theorem scaledKinematicRes_case2SurfaceFromFExact_sub_waveEq_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ scaledKinematicRes (A * β) β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t -
      case2WaveEqExactRes A G D β f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨hη0, hηx, hηy⟩ := case2SurfaceFromFExact_continuousAt hf A G x y t
  simpa only [sub_add_sub_cancel] using (scaledKinematicRes_case2_varying_isBigO hf hh
    (fun β ↦ case2SurfaceFromFExact (A * β) β (G * β) f) A G D x y t
    (fun β _ ↦ hf.case2SurfaceFromFExact (A * β) β (G * β)) hη0 hηx hηy).add
    (case2Boussinesq1ExactRes_case2SurfaceFromFExact_isBigO hf hh A G D x y t)

/-- Unconditional $O(\beta^3)$ satisfaction of the scaled Euler dynamic free-surface boundary
residual ($\tau = 0$) by $\varphi = \mathrm{potentialTrunc}\;6$ and
$\eta = \mathrm{case2SurfaceFromFExact}\;(A\beta)\;\beta\;(G\beta)\;f$. -/
theorem scaledDynamicRes_zeroST_case2SurfaceFromFExact_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨hη0, _, _⟩ := case2SurfaceFromFExact_continuousAt hf A G x y t
  simpa only [sub_add_cancel] using (scaledDynamicRes_zeroST_case2_varying_isBigO hf hh
    (fun β ↦ case2SurfaceFromFExact (A * β) β (G * β) f) A G D x y t hη0).add
    (case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO A G f x y t)

/-- End-to-end Euler reconstruction from the single nonlinear wave equation (``):
if $f$ solves `case2WaveEqExactRes` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`, then the truncated
velocity potential and reconstructed surface $\eta = \mathrm{case2SurfaceFromFExact}$ jointly
satisfy the scaled kinematic residual ($O(\beta^3)$), scaled dynamic residual at $\tau = 0$
($O(\beta^3)$), scaled bottom residual ($O(\beta^5)$), and scaled Laplace residual at the free
surface ($O(\beta^4)$). -/
theorem case2WaveEqExactRes_reconstruct_euler_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) {A G D x y t : ℝ}
    (hw : (fun β ↦ case2WaveEqExactRes A G D β f h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3)) :
    (fun β ↦ scaledKinematicRes (A * β) β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) ∧
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
        (case2SurfaceFromFExact (A * β) β (G * β) f) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) ∧
    (fun β ↦ scaledBottomRes β (G * β) (D * β ^ 2)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 5) ∧
    (fun β ↦ scaledLaplaceRes β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) x y
        (1 + A * β * case2SurfaceFromFExact (A * β) β (G * β) f x y t) t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
  obtain ⟨hη0, _, _⟩ := case2SurfaceFromFExact_continuousAt hf A G x y t
  have hζ : ContinuousAt
      (fun β ↦ 1 + A * β * case2SurfaceFromFExact (A * β) β (G * β) f x y t) 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hη0)
  exact ⟨by simpa only [sub_add_cancel] using
      (scaledKinematicRes_case2SurfaceFromFExact_sub_waveEq_isBigO hf hh A G D x y t).add hw,
    scaledDynamicRes_zeroST_case2SurfaceFromFExact_isBigO hf hh A G D x y t,
    scaledBottomRes_case2BottomF_isBigO hf hh G D x y t,
    scaledLaplaceRes_case2_surface_isBigO hζ hf hh G D x y t⟩

/-- Smooth counterexample separating `case2WaveEqExactRes` from the verbatim printed equation
`case2WaveEqPaperRes` (``, lines 291–365): on $f(x, y, t) = (1 + x^2) t^2$ and
$h = 0$ at $(0, 0, 1)$, `case2WaveEqExactRes` vanishes at $\beta = 0$ whereas
`case2WaveEqPaperRes` equals $-16A \neq 0$, and the printed residual fails to match either
`case2WaveEqExactRes` or `scaledKinematicRes` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)` whenever
$A \neq 0$. -/
theorem r7_8fin_misprint_counterexample {A : ℝ} (hA : A ≠ 0) (G D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ (1 + x ^ 2) * t ^ 2
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth2 h ∧
      case2WaveEqExactRes A G D 0 f h 0 0 1 = 0 ∧
      case2WaveEqPaperRes A G D 0 f h 0 0 1 ≠ 0 ∧
      ¬ (fun b ↦ case2WaveEqPaperRes A G D b f h 0 0 1) =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) ∧
      ¬ (fun b ↦ scaledKinematicRes (A * b) b (G * b)
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h))
          (case2SurfaceFromFExact (A * b) b (G * b) f) 0 0 1 -
        case2WaveEqPaperRes A G D b f h 0 0 1)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ (1 + x ^ 2) * t ^ 2
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f :=
    ((IsSmooth3.const 1).add (isSmooth3_coordX.pow 2)).mul (isSmooth3_coordT.pow 2)
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hfs : f = sep3 (fun x ↦ 1 + x ^ 2) (fun _ ↦ 1) (fun t ↦ t ^ 2) :=
    ext3 fun x y t ↦ by simp [f, sep3]
  have hp : IsSmooth1 (fun x : ℝ ↦ 1 + x ^ 2) := (IsSmooth1.const 1).add (isSmooth1_id.pow 2)
  have hr : IsSmooth1 (fun t : ℝ ↦ t ^ 2) := isSmooth1_id.pow 2
  have hsep := deriv3_sep3 hp (IsSmooth1.const 1) hr
  have hr2 : deriv^[2] (fun t : ℝ ↦ t ^ 2) = fun _ ↦ 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, deriv_one_sq]; ext t; simp
  have hx1 : ∀ ny nt, deriv3 1 ny nt f 0 0 1 = 0 := fun ny nt ↦ by
    rw [hfs, hsep, Function.iterate_one, deriv_one_one_add_sq]; simp [sep3]
  have hx3 : ∀ k ny nt, deriv3 (k + 3) ny nt f 0 0 1 = 0 := fun k ny nt ↦ by
    rw [hfs, hsep, Function.iterate_add_apply, Function.iterate_succ_apply' deriv 2,
      deriv_two_one_add_sq]; simp [deriv_iterate_zero, sep3]
  have hy1 : ∀ nx k nt, deriv3 nx (k + 1) nt f 0 0 1 = 0 := fun nx k nt ↦ by
    rw [hfs]; exact deriv3_sep3_const_mid hp 1 hr nx k nt 0 0 1
  have h002 : deriv3 0 0 2 f 0 0 1 = 2 := by rw [hfs, hsep, hr2]; simp [sep3]
  have h200 : deriv3 2 0 0 f 0 0 1 = 2 := by rw [hfs, hsep, deriv_two_one_add_sq]; simp [sep3]
  have h201 : deriv3 2 0 1 f 0 0 1 = 4 := by
    rw [hfs, hsep, deriv_two_one_add_sq, Function.iterate_one, deriv_one_sq]; simp [sep3]; norm_num
  have h202 : deriv3 2 0 2 f 0 0 1 = 4 := by
    rw [hfs, hsep, deriv_two_one_add_sq, hr2]; simp [sep3]; norm_num
  have h001 : partialT f 0 0 1 = 2 := by
    rw [hfs, ← deriv3_zero_zero_one, hsep, Function.iterate_one, deriv_one_sq]; simp [sep3]
  have hfx0 : partialX f 0 0 1 = 0 := by rw [← deriv3_one_zero_zero]; exact hx1 0 0
  have hfy0 : partialY f 0 0 1 = 0 := by rw [← deriv3_zero_one_zero]; exact hy1 0 0 0
  have hh0 : h 0 0 = 0 := rfl; have hhx0 : partial2X h 0 0 = 0 := partial2X_const_apply 0 0 0
  have hhy0 : partial2Y h 0 0 = 0 := partial2Y_const_apply 0 0 0
  have hex : ∀ b, case2WaveEqExactRes A G D b f h 0 0 1 =
      b * (-4 * A + 2) + b ^ 2 * (-20 * A) := fun b ↦ by
    rw [case2WaveEqExactRes_apply]
    simp only [hx1, hx3, hy1, h002, h200, h201, h202, h001, hfx0, hfy0, hh0, hhx0, hhy0]; ring
  have hpap : ∀ b, case2WaveEqPaperRes A G D b f h 0 0 1 =
      -16 * A + b * (16 * A ^ 2 - 4 * A + 2) + b ^ 2 * (-4 * A) := fun b ↦ by
    rw [case2WaveEqPaperRes_apply]
    simp only [hx1, hx3, hy1, h002, h200, h201, h202, h001, hfx0, hfy0, hh0, hhy0]; ring
  have hb31 : (fun b : ℝ ↦ b ^ 3) =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 1) :=
    isBigO_pow_nhdsGT_of_eq_mul (Q := fun b ↦ b ^ 2) (by fun_prop) fun _ _ ↦ by ring
  have hnot_pap1 : ¬ (fun b ↦ case2WaveEqPaperRes A G D b f h 0 0 1)
      =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 1) :=
    not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -16 * A) (mul_ne_zero (by norm_num) hA)
      Nat.zero_lt_one (isBigO_pow_nhdsGT_of_eq_mul
        (Q := fun b ↦ 16 * A ^ 2 - 4 * A + 2 - 4 * A * b) (by fun_prop)
        fun b _ ↦ by rw [hpap b]; ring)
  have hnot_diff1 : ¬ (fun b ↦ scaledKinematicRes (A * b) b (G * b)
        (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h))
        (case2SurfaceFromFExact (A * b) b (G * b) f) 0 0 1 -
      case2WaveEqPaperRes A G D b f h 0 0 1) =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 1) := by
    refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := 16 * A) (mul_ne_zero (by norm_num) hA)
      Nat.zero_lt_one ?_
    refine (((scaledKinematicRes_case2SurfaceFromFExact_sub_waveEq_isBigO hf hh A G D 0 0 1).trans
        hb31).add (isBigO_pow_nhdsGT_of_eq_mul (Q := fun b ↦ -16 * A ^ 2 - 16 * A * b)
        (by fun_prop) fun _ _ ↦ rfl)).congr' (Filter.Eventually.of_forall fun b ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [hex b, hpap b]; ring
  have hpap0 : case2WaveEqPaperRes A G D 0 f h 0 0 1 = -16 * A := by rw [hpap 0]; ring
  refine ⟨hf, hh, by rw [hex 0]; ring, ?_, fun h3 ↦ hnot_pap1 (h3.trans hb31),
    fun h3 ↦ hnot_diff1 (h3.trans hb31)⟩
  rw [hpap0]; exact mul_ne_zero (by norm_num) hA

/-- Smooth counterexample separating the bottom topography term in `case2WaveEqExactRes` from
`case2WaveEqPaperRes` (``, line 342, where $-D(h_x f_x + h f_{xx})$ is misprinted
as $-D(h f_x + h f_{xx})$): on $f(x, y, t) = x$ and $h(x, y) = x$ at $(0, 0, 0)$, the printed
wave equation vanishes identically for all $\beta$, whereas `case2WaveEqExactRes` equals
$-D\beta^2 \neq 0$ and the scaled kinematic residual is not $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`
whenever $D \neq 0$. -/
theorem r7_8fin_bottom_misprint_counterexample {D : ℝ} (hD : D ≠ 0) {β : ℝ} (hβ : β ≠ 0)
    (A G : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    let h : ℝ → ℝ → ℝ := fun x _ ↦ x
    IsSmooth3 f ∧ IsSmooth2 h ∧
      case2WaveEqExactRes A G D β f h 0 0 0 ≠ case2WaveEqPaperRes A G D β f h 0 0 0 ∧
      (∀ b : ℝ, case2WaveEqPaperRes A G D b f h 0 0 0 = 0) ∧
      ¬ (fun b ↦ scaledKinematicRes (A * b) b (G * b)
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h))
          (case2SurfaceFromFExact (A * b) b (G * b) f) 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
  set h : ℝ → ℝ → ℝ := fun x _ ↦ x
  have hf : IsSmooth3 f := isSmooth3_coordX; have hh : IsSmooth2 h := isSmooth2_fst
  have hfs : f = sep3 (fun x ↦ x) (fun _ ↦ 1) (fun _ ↦ 1) :=
    ext3 fun x y t ↦ by simp [f, sep3]
  have hsep := deriv3_sep3 isSmooth1_id (IsSmooth1.const 1) (IsSmooth1.const 1)
  have hx2 : ∀ k ny nt, deriv3 (k + 2) ny nt f 0 0 0 = 0 := fun k ny nt ↦ by
    rw [hfs, hsep, Function.iterate_add_apply, Function.iterate_succ_apply' deriv 1,
      Function.iterate_one, deriv_one_id]; simp [deriv_iterate_zero, sep3]
  have hy1 : ∀ nx k nt, deriv3 nx (k + 1) nt f 0 0 0 = 0 := fun nx k nt ↦ by
    rw [hfs]; exact deriv3_sep3_const_mid isSmooth1_id 1 (IsSmooth1.const 1) nx k nt 0 0 0
  have ht1 : ∀ nx ny k, deriv3 nx ny (k + 1) f 0 0 0 = 0 := fun nx ny k ↦ by
    rw [hfs]; exact deriv3_sep3_const_right isSmooth1_id (IsSmooth1.const 1) 1 nx ny k 0 0 0
  have hfx0 : partialX f 0 0 0 = 1 := by rw [← deriv3_one_zero_zero, hfs, hsep]; simp [sep3]
  have hfy0 : partialY f 0 0 0 = 0 := by rw [← deriv3_zero_one_zero]; exact hy1 0 0 0
  have hft0 : partialT f 0 0 0 = 0 := by rw [← deriv3_zero_zero_one]; exact ht1 0 0 0
  have hh0 : h 0 0 = 0 := rfl; have hhx0 : partial2X h 0 0 = 1 := by simp [h, partial2X_apply]
  have hhy0 : partial2Y h 0 0 = 0 := by simp [h, partial2Y_apply]
  have hex : ∀ b, case2WaveEqExactRes A G D b f h 0 0 0 = -D * b ^ 2 := fun b ↦ by
    rw [case2WaveEqExactRes_apply]
    simp only [hx2, hy1, ht1, hfx0, hfy0, hft0, hh0, hhx0, hhy0]; ring
  have hpap : ∀ b, case2WaveEqPaperRes A G D b f h 0 0 0 = 0 := fun b ↦ by
    rw [case2WaveEqPaperRes_apply]
    simp only [hx2, hy1, ht1, hfx0, hfy0, hft0, hh0, hhy0]; ring
  refine ⟨hf, hh, ?_, hpap, ?_⟩
  · rw [hex β, hpap β]; exact mul_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero 2 hβ)
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -D) (m := 2) (n := 3)
      (neg_ne_zero.mpr hD) (by omega) ?_
    refine (scaledKinematicRes_case2SurfaceFromFExact_sub_waveEq_isBigO hf hh A G D 0 0 0).congr'
      (Filter.Eventually.of_forall fun b ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hex b]

end Papers.arxiv_2108_11150

