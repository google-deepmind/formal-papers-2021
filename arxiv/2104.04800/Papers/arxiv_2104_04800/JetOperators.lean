module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Jet Coordinates, Total Derivatives, and Differential Chains

Formalizes Section 1 and the core jet-prolongation definitions of Section 2 of C. Muriel and
M. C. Nucci, *Generalized symmetries, first integrals, and exact solutions of chains of differential
equations* (`arXiv:2104.04800v2`):

1. **Jet space and trajectory prolongation**: infinite-order jet coordinates
   `JetPoint := ℝ × (ℕ → ℝ)` with independent variable `jetT`, dependent jet coordinates `jetU k`,
   and trajectory jet lift `jetOf φ t = (t, fun k ↦ iteratedDeriv k φ t)`.
2. **Total derivative operator $\mathbf{D}_t$ and chain rule**: order-bounded total derivative
   `totalDeriv r F`, Leibniz product rule, and the trajectory chain rule `hasDerivAt_comp_jetOf`
   connecting $\mathbf{D}_t F$ to `deriv (fun t ↦ F (jetOf φ t))`.
3. **Differential operators $\mathbb{D}_g$ and power chains $P_n$**: operator
   `diffOp g r F = totalDeriv r F + g(u₀) * F`, iterates `iterDiffOp`, power-chain sequence
   `chainPoly k m n` ($P_0 = u_0$, $P_n = (\mathbf{D}_t + k u_0^m)^n u_0$), order bounds, and
   `t`-independence (`hasJetOrder_chainPoly`, `chainPoly_indep_t`, `partialT_chainPoly`).
4. **Evolutionary and $\lambda$-prolongations**: `evolProlong`
   ($\mathrm{pr}^{(n)}(\rho \partial_u)$), specialized `lambdaProlong` ($\mathbf{v}^{[\lambda,(n)]}$
   for $\mathbf{v} = \partial_u$), and general `generalLambdaProlong` for
   $\mathbf{v} = \xi \partial_t + \eta \partial_u$ (Eq. (9)–(10)).

## Main declarations

* `Papers.arxiv_2104_04800.JetPoint`, `Papers.arxiv_2104_04800.jetT`,
  `Papers.arxiv_2104_04800.jetU`, `Papers.arxiv_2104_04800.jetOf`.
* `Papers.arxiv_2104_04800.HasJetOrder`, `Papers.arxiv_2104_04800.partialT`,
  `Papers.arxiv_2104_04800.partialU`, `Papers.arxiv_2104_04800.totalDeriv`,
  `Papers.arxiv_2104_04800.hasDerivAt_comp_jetOf`.
* `Papers.arxiv_2104_04800.diffOp`, `Papers.arxiv_2104_04800.iterDiffOp`,
  `Papers.arxiv_2104_04800.chainPoly`, `Papers.arxiv_2104_04800.hasJetOrder_chainPoly`,
  `Papers.arxiv_2104_04800.chainPoly_indep_t`, `Papers.arxiv_2104_04800.partialT_chainPoly`.
* `Papers.arxiv_2104_04800.evolProlong`, `Papers.arxiv_2104_04800.lambdaCoeff`,
  `Papers.arxiv_2104_04800.lambdaProlong`, `Papers.arxiv_2104_04800.hasJetOrder_lambdaCoeff`,
  `Papers.arxiv_2104_04800.generalLambdaCoeff`,
  `Papers.arxiv_2104_04800.generalLambdaProlong`,
  `Papers.arxiv_2104_04800.generalLambdaProlong_zero_one`.

## Source correspondence

- `main.tex` (`arXiv:2104.04800v2`):
  - Section 1, Eq. (1)–(3): `diffOp`, `totalDeriv`, `iterDiffOp`.
  - Section 1–2, Eq. (5) and Eq. (7): `chainPoly`.
  - Section 1–2, Eq. (4) and Eq. (10): `evolProlong`, `lambdaCoeff`,
    `lambdaProlong`, `generalLambdaCoeff`, `generalLambdaProlong`.

## Source notes

None in this module; see `Papers/arxiv_2104_04800/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset

/-! ### 1. Jet Coordinates and Trajectory Jet Prolongation -/

/-- A point `(t, u)` in the infinite-order scalar jet space over `ℝ`, where `t : ℝ` is the
independent variable and `u k : ℝ` represents the `k`-th derivative `d^k u / dt^k` (`u 0 = u`). -/
@[nolint defsWithUnderscore]
abbrev JetPoint : Type := ℝ × (ℕ → ℝ)

/-- Independent variable coordinate `t` on `JetPoint`. -/
@[expose, nolint defsWithUnderscore]
def jetT (p : JetPoint) : ℝ := p.1

theorem jetT_def (p : JetPoint) : jetT p = p.1 := rfl

/-- `k`-th jet coordinate `u_k` on `JetPoint` (`jetU 0 p = u`, `jetU 1 p = u₁`, ...). -/
@[expose, nolint defsWithUnderscore]
def jetU (k : ℕ) (p : JetPoint) : ℝ := p.2 k

theorem jetU_def (k : ℕ) (p : JetPoint) : jetU k p = p.2 k := rfl

@[simp] theorem jetT_mk (t : ℝ) (u : ℕ → ℝ) : jetT (t, u) = t := rfl

@[simp] theorem jetU_mk (k : ℕ) (t : ℝ) (u : ℕ → ℝ) : jetU k (t, u) = u k := rfl

/-- Jet prolongation `t ↦ (t, φ(t), φ'(t), φ''(t), ...)` of a scalar function `φ : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jetOf (φ : ℝ → ℝ) (t : ℝ) : JetPoint :=
  (t, fun k ↦ iteratedDeriv k φ t)

theorem jetOf_def (φ : ℝ → ℝ) (t : ℝ) :
    jetOf φ t = (t, fun k ↦ iteratedDeriv k φ t) := rfl

@[simp] theorem jetT_jetOf (φ : ℝ → ℝ) (t : ℝ) : jetT (jetOf φ t) = t := rfl

@[simp] theorem jetU_jetOf (k : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    jetU k (jetOf φ t) = iteratedDeriv k φ t := rfl

/-- A jet function `F : JetPoint → ℝ` has differential order at most `r` if its value depends only
on `t` and the coordinates `u 0, ..., u r`. -/
@[expose, nolint defsWithUnderscore]
def HasJetOrder (r : ℕ) (F : JetPoint → ℝ) : Prop :=
  ∀ t u v, (∀ k ≤ r, u k = v k) → F (t, u) = F (t, v)

theorem hasJetOrder_def (r : ℕ) (F : JetPoint → ℝ) :
    HasJetOrder r F = (∀ t u v, (∀ k ≤ r, u k = v k) → F (t, u) = F (t, v)) := rfl

theorem HasJetOrder.mono {r s : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder r F) (hrs : r ≤ s) :
    HasJetOrder s F :=
  fun t u v huv ↦ hF t u v fun k hk ↦ huv k (hk.trans hrs)

theorem hasJetOrder_const (r : ℕ) (c : ℝ) : HasJetOrder r (fun _ ↦ c) :=
  fun _ _ _ _ ↦ rfl

theorem hasJetOrder_jetT (r : ℕ) : HasJetOrder r jetT :=
  fun _ _ _ _ ↦ rfl

theorem hasJetOrder_jetU {k r : ℕ} (hkr : k ≤ r) : HasJetOrder r (jetU k) :=
  fun _ _ _ huv ↦ huv k hkr

theorem HasJetOrder.add {r : ℕ} {F G : JetPoint → ℝ}
    (hF : HasJetOrder r F) (hG : HasJetOrder r G) : HasJetOrder r (fun p ↦ F p + G p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv, hG t u v huv]

theorem HasJetOrder.sub {r : ℕ} {F G : JetPoint → ℝ}
    (hF : HasJetOrder r F) (hG : HasJetOrder r G) : HasJetOrder r (fun p ↦ F p - G p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv, hG t u v huv]

theorem HasJetOrder.neg {r : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder r F) :
    HasJetOrder r (fun p ↦ -F p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv]

theorem HasJetOrder.mul {r : ℕ} {F G : JetPoint → ℝ}
    (hF : HasJetOrder r F) (hG : HasJetOrder r G) : HasJetOrder r (fun p ↦ F p * G p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv, hG t u v huv]

theorem HasJetOrder.div {r : ℕ} {F G : JetPoint → ℝ}
    (hF : HasJetOrder r F) (hG : HasJetOrder r G) : HasJetOrder r (fun p ↦ F p / G p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv, hG t u v huv]

theorem HasJetOrder.smul {r : ℕ} (c : ℝ) {F : JetPoint → ℝ} (hF : HasJetOrder r F) :
    HasJetOrder r (fun p ↦ c * F p) :=
  fun t u v huv ↦ by dsimp only; rw [hF t u v huv]

/-! ### 2. Partial Derivatives and Total Derivative Operator `D_t` -/

/-- Partial derivative `∂_t F` of a jet function with respect to `t` holding all jet coordinates
`u_k` fixed. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialT (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  deriv (fun s ↦ F (s, p.2)) p.1

theorem partialT_def (F : JetPoint → ℝ) (p : JetPoint) :
    partialT F p = deriv (fun s ↦ F (s, p.2)) p.1 := rfl

/-- Partial derivative `∂_{u_k} F` of a jet function with respect to the `k`-th jet coordinate
`u_k` holding `t` and all other `u_j` (`j ≠ k`) fixed. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialU (k : ℕ) (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  deriv (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k)

theorem partialU_def (k : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    partialU k F p = deriv (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k) := rfl

@[simp] theorem partialT_const (c : ℝ) (p : JetPoint) : partialT (fun _ ↦ c) p = 0 := by
  simp [partialT]

@[simp] theorem partialU_const (k : ℕ) (c : ℝ) (p : JetPoint) : partialU k (fun _ ↦ c) p = 0 := by
  simp [partialU]

@[simp] theorem partialT_jetT (p : JetPoint) : partialT jetT p = 1 := by
  simp [partialT, jetT]

@[simp] theorem partialU_jetT (k : ℕ) (p : JetPoint) : partialU k jetT p = 0 := by
  simp [partialU, jetT]

@[simp] theorem partialT_jetU (k : ℕ) (p : JetPoint) : partialT (jetU k) p = 0 := by
  simp [partialT, jetU]

@[simp] theorem partialU_jetU_self (k : ℕ) (p : JetPoint) : partialU k (jetU k) p = 1 := by
  simp [partialU, jetU]

theorem partialU_jetU_of_ne {j k : ℕ} (hjk : j ≠ k) (p : JetPoint) :
    partialU j (jetU k) p = 0 := by
  simp [partialU, jetU, Function.update_of_ne hjk.symm]

theorem partialU_eq_zero_of_hasJetOrder {r k : ℕ} {F : JetPoint → ℝ}
    (hF : HasJetOrder r F) (hrk : r < k) (p : JetPoint) : partialU k F p = 0 := by
  have hconst : (fun x ↦ F (p.1, Function.update p.2 k x)) = fun _ ↦ F p := by
    ext x
    refine hF p.1 (Function.update p.2 k x) p.2 fun j hj ↦ ?_
    have hjk : j ≠ k := Nat.ne_of_lt (Nat.lt_of_le_of_lt hj hrk)
    exact Function.update_of_ne hjk x p.2
  simp [partialU, hconst]

theorem partialT_add {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, p.2)) p.1) :
    partialT (fun q ↦ F q + G q) p = partialT F p + partialT G p :=
  deriv_add hF hG

theorem partialT_sub {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, p.2)) p.1) :
    partialT (fun q ↦ F q - G q) p = partialT F p - partialT G p :=
  deriv_sub hF hG

theorem partialT_mul {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, p.2)) p.1) :
    partialT (fun q ↦ F q * G q) p = partialT F p * G p + F p * partialT G p :=
  deriv_fun_mul hF hG

theorem partialT_const_mul (c : ℝ) {F : JetPoint → ℝ} {p : JetPoint} :
    partialT (fun q ↦ c * F q) p = c * partialT F p :=
  deriv_const_mul_field c

theorem partialU_add (k : ℕ) {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k))
    (hG : DifferentiableAt ℝ (fun x ↦ G (p.1, Function.update p.2 k x)) (p.2 k)) :
    partialU k (fun q ↦ F q + G q) p = partialU k F p + partialU k G p :=
  deriv_add hF hG

theorem partialU_sub (k : ℕ) {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k))
    (hG : DifferentiableAt ℝ (fun x ↦ G (p.1, Function.update p.2 k x)) (p.2 k)) :
    partialU k (fun q ↦ F q - G q) p = partialU k F p - partialU k G p :=
  deriv_sub hF hG

theorem partialU_mul (k : ℕ) {F G : JetPoint → ℝ} {p : JetPoint}
    (hF : DifferentiableAt ℝ (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k))
    (hG : DifferentiableAt ℝ (fun x ↦ G (p.1, Function.update p.2 k x)) (p.2 k)) :
    partialU k (fun q ↦ F q * G q) p = partialU k F p * G p + F p * partialU k G p := by
  unfold partialU
  have h := deriv_fun_mul hF hG
  simpa only [Function.update_eq_self] using h

theorem partialU_const_mul (k : ℕ) (c : ℝ) {F : JetPoint → ℝ} {p : JetPoint} :
    partialU k (fun q ↦ c * F q) p = c * partialU k F p :=
  deriv_const_mul_field c

/-- Total derivative operator `D_t F = ∂_t F + ∑_{k=0}^r u_{k+1} ∂_{u_k} F` truncated at jet
order `r` (Eq. (2) of `arXiv:2104.04800v2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalDeriv (r : ℕ) (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  partialT F p + ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k F p

theorem totalDeriv_def (r : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    totalDeriv r F p = partialT F p + ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k F p := rfl

@[simp] theorem totalDeriv_const (r : ℕ) (c : ℝ) (p : JetPoint) :
    totalDeriv r (fun _ ↦ c) p = 0 := by
  simp [totalDeriv]

@[simp] theorem totalDeriv_jetT (r : ℕ) (p : JetPoint) :
    totalDeriv r jetT p = 1 := by
  simp [totalDeriv]

theorem totalDeriv_jetU {k r : ℕ} (hkr : k ≤ r) (p : JetPoint) :
    totalDeriv r (jetU k) p = jetU (k + 1) p := by
  unfold totalDeriv
  rw [partialT_jetU, zero_add, sum_eq_single k]
  · simp [jetU]
  · intro j _ hjk
    rw [partialU_jetU_of_ne hjk, mul_zero]
  · intro hk
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hkr)) hk

theorem totalDeriv_mono {r s : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder r F) (hrs : r ≤ s)
    (p : JetPoint) : totalDeriv s F p = totalDeriv r F p := by
  unfold totalDeriv
  congr 1
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hrs)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [partialU_eq_zero_of_hasJetOrder hF (Nat.lt_of_succ_le hk), mul_zero]

theorem hasJetOrder_totalDeriv {r : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder r F) :
    HasJetOrder (r + 1) (totalDeriv r F) := by
  intro t u v huv
  unfold totalDeriv partialT partialU
  have ht : (fun s ↦ F (s, u)) = (fun s ↦ F (s, v)) := by
    ext s
    exact hF s u v fun k hk ↦ huv k (Nat.le_succ_of_le hk)
  rw [ht]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have huk : u (k + 1) = v (k + 1) := huv (k + 1) (Nat.succ_le_succ hkr)
  have hupd : (fun x ↦ F (t, Function.update u k x)) = (fun x ↦ F (t, Function.update v k x)) := by
    ext x
    refine hF t (Function.update u k x) (Function.update v k x) fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, huv j (Nat.le_succ_of_le hj)]
  dsimp only
  rw [huk, hupd, huv k (Nat.le_succ_of_le hkr)]

theorem totalDeriv_add (r : ℕ) {F G : JetPoint → ℝ} {p : JetPoint}
    (hFt : DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hGt : DifferentiableAt ℝ (fun s ↦ G (s, p.2)) p.1)
    (hFu : ∀ k ≤ r, DifferentiableAt ℝ (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k))
    (hGu : ∀ k ≤ r, DifferentiableAt ℝ (fun x ↦ G (p.1, Function.update p.2 k x)) (p.2 k)) :
    totalDeriv r (fun q ↦ F q + G q) p = totalDeriv r F p + totalDeriv r G p := by
  unfold totalDeriv
  rw [partialT_add hFt hGt]
  have hsum :
      ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k (fun q ↦ F q + G q) p =
        ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k F p +
          ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k G p := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [partialU_add k (hFu k hkr) (hGu k hkr), mul_add]
  rw [hsum]
  ring

theorem totalDeriv_mul (r : ℕ) {F G : JetPoint → ℝ} {p : JetPoint}
    (hFt : DifferentiableAt ℝ (fun s ↦ F (s, p.2)) p.1)
    (hGt : DifferentiableAt ℝ (fun s ↦ G (s, p.2)) p.1)
    (hFu : ∀ k ≤ r, DifferentiableAt ℝ (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k))
    (hGu : ∀ k ≤ r, DifferentiableAt ℝ (fun x ↦ G (p.1, Function.update p.2 k x)) (p.2 k)) :
    totalDeriv r (fun q ↦ F q * G q) p = totalDeriv r F p * G p + F p * totalDeriv r G p := by
  unfold totalDeriv
  rw [partialT_mul hFt hGt]
  have hsum :
      ∑ k ∈ range (r + 1), p.2 (k + 1) * partialU k (fun q ↦ F q * G q) p =
        ∑ k ∈ range (r + 1),
          (p.2 (k + 1) * partialU k F p * G p + F p * (p.2 (k + 1) * partialU k G p)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [partialU_mul k (hFu k hkr) (hGu k hkr)]
    ring
  rw [hsum, sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

/-- **Fundamental chain rule for `totalDeriv` along trajectories**: if `F` factors through a `C^1`
function on `ℝ × (Fin (r + 1) → ℝ)` and `φ : ℝ → ℝ` has `r + 1` derivatives at `t`, then
`s ↦ F (jetOf φ s)` has derivative `totalDeriv r F (jetOf φ t)` at `t`. -/
theorem hasDerivAt_comp_jetOf {r : ℕ} {F : JetPoint → ℝ}
    {f : ℝ × (Fin (r + 1) → ℝ) → ℝ}
    (hFf : ∀ p : JetPoint, F p = f (p.1, fun i : Fin (r + 1) ↦ p.2 i.1))
    {φ : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t, fun i : Fin (r + 1) ↦ iteratedDeriv i.1 φ t))
    (hφ : ∀ k ≤ r, DifferentiableAt ℝ (iteratedDeriv k φ) t) :
    HasDerivAt (fun s ↦ F (jetOf φ s)) (totalDeriv r F (jetOf φ t)) t := by
  let g : ℝ → ℝ × (Fin (r + 1) → ℝ) := fun s ↦ (s, fun i : Fin (r + 1) ↦ iteratedDeriv i.1 φ s)
  have hg : HasDerivAt g (1, fun i : Fin (r + 1) ↦ iteratedDeriv (i.1 + 1) φ t) t := by
    refine (hasDerivAt_id t).prodMk (hasDerivAt_pi.2 fun i ↦ ?_)
    have hi : HasDerivAt (iteratedDeriv i.1 φ) (deriv (iteratedDeriv i.1 φ) t) t :=
      (hφ i.1 (Nat.lt_succ_iff.mp i.2)).hasDerivAt
    rwa [← iteratedDeriv_succ] at hi
  have hcomp : HasDerivAt (fun s ↦ f (g s))
      (fderiv ℝ f (g t) (1, fun i : Fin (r + 1) ↦ iteratedDeriv (i.1 + 1) φ t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hg
  have heq_fun : (fun s ↦ F (jetOf φ s)) = (fun s ↦ f (g s)) := by
    ext s; exact hFf (jetOf φ s)
  rw [heq_fun]
  convert hcomp using 1
  unfold totalDeriv partialT partialU
  let x₀ := g t
  have h_decomp : (1, fun i : Fin (r + 1) ↦ iteratedDeriv (i.1 + 1) φ t) =
      ((1 : ℝ), (0 : Fin (r + 1) → ℝ)) +
        ∑ i : Fin (r + 1), (iteratedDeriv (i.1 + 1) φ t) • ((0 : ℝ), Pi.single i 1) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h_decomp, map_add, map_sum]
  have ht_term : fderiv ℝ f x₀ ((1 : ℝ), (0 : Fin (r + 1) → ℝ)) =
      deriv (fun s ↦ F (s, (jetOf φ t).2)) (jetOf φ t).1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, x₀.2)) (1, (0 : Fin (r + 1) → ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x₀.2)
    have h2 : HasDerivAt (fun s ↦ F (s, (jetOf φ t).2))
        (fderiv ℝ f x₀ (1, (0 : Fin (r + 1) → ℝ))) t := by
      have h2' := hf.hasFDerivAt.comp_hasDerivAt t h1
      convert h2' using 1
      ext s; exact hFf (s, (jetOf φ t).2)
    exact h2.deriv.symm
  rw [ht_term]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  let ui := iteratedDeriv i.1 φ t
  have h1 : HasDerivAt (fun x : ℝ ↦ (x₀.1, Function.update x₀.2 i x))
      ((0 : ℝ), Pi.single i 1) ui := by
    refine (hasDerivAt_const ui x₀.1).prodMk (hasDerivAt_pi.2 fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa using hasDerivAt_id' ui
    · simp [hji, hasDerivAt_const]
  have hfp : HasFDerivAt f (fderiv ℝ f x₀) (x₀.1, Function.update x₀.2 i ui) := by
    simpa [ui, x₀, g] using hf.hasFDerivAt
  have h2 : HasDerivAt (fun x ↦ F (t, Function.update (jetOf φ t).2 i.1 x))
      (fderiv ℝ f x₀ ((0 : ℝ), Pi.single i 1)) ((jetOf φ t).2 i.1) := by
    have h2' := hfp.comp_hasDerivAt ui h1
    convert h2' using 1
    · ext x
      dsimp only [Function.comp_apply]
      rw [hFf]
      congr 1
      apply Prod.ext
      · rfl
      · funext j
        by_cases hji : j = i
        · subst hji; simp [x₀, g]
        · have hval : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
          simp [Function.update_of_ne hji, Function.update_of_ne hval, x₀, g, jetOf]
    · rfl
  change deriv (fun x ↦ F (t, Function.update (jetOf φ t).2 i.1 x)) ((jetOf φ t).2 i.1) =
    fderiv ℝ f x₀ ((0 : ℝ), Pi.single i 1)
  exact h2.deriv

/-! ### 3. Differential Operator `D_g` and Power-Chain Sequence `P_n` -/

/-- Differential operator `D_g F = D_t F + g(u₀) * F` at truncation order `r` (Eq. (1)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffOp (g : ℝ → ℝ) (r : ℕ) (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  totalDeriv r F p + g (jetU 0 p) * F p

theorem diffOp_def (g : ℝ → ℝ) (r : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    diffOp g r F p = totalDeriv r F p + g (jetU 0 p) * F p := rfl

/-- Iterates `D_g^n u` of the differential operator `D_g` applied to `u₀` (Eq. (3)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def iterDiffOp (g : ℝ → ℝ) : ℕ → JetPoint → ℝ
  | 0 => jetU 0
  | n + 1 => diffOp g n (iterDiffOp g n)

theorem iterDiffOp_def (g : ℝ → ℝ) :
    iterDiffOp g 0 = jetU 0 ∧ ∀ n, iterDiffOp g (n + 1) = diffOp g n (iterDiffOp g n) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp] theorem iterDiffOp_zero (g : ℝ → ℝ) : iterDiffOp g 0 = jetU 0 := rfl

theorem iterDiffOp_succ (g : ℝ → ℝ) (n : ℕ) :
    iterDiffOp g (n + 1) = diffOp g n (iterDiffOp g n) := rfl

theorem hasJetOrder_iterDiffOp (g : ℝ → ℝ) : ∀ n : ℕ, HasJetOrder n (iterDiffOp g n)
  | 0 => hasJetOrder_jetU le_rfl
  | n + 1 => by
    intro t u v huv
    unfold iterDiffOp diffOp
    rw [hasJetOrder_totalDeriv (hasJetOrder_iterDiffOp g n) t u v huv]
    have hu0 : jetU 0 (t, u) = jetU 0 (t, v) := huv 0 (Nat.zero_le _)
    rw [hu0,
      hasJetOrder_iterDiffOp g n t u v (fun k hk ↦ huv k (Nat.le_succ_of_le hk))]

/-- Power-chain sequence `P_n = (D_t + k * u^m)^n(u)` (Eq. (5)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chainPoly (k m : ℝ) : ℕ → JetPoint → ℝ :=
  iterDiffOp (fun u ↦ k * u ^ m)

theorem chainPoly_def (k m : ℝ) (n : ℕ) (p : JetPoint) :
    chainPoly k m n p = iterDiffOp (fun u ↦ k * u ^ m) n p := rfl

@[simp] theorem chainPoly_zero (k m : ℝ) : chainPoly k m 0 = jetU 0 := rfl

theorem chainPoly_succ (k m : ℝ) (n : ℕ) (p : JetPoint) :
    chainPoly k m (n + 1) p =
      totalDeriv n (chainPoly k m n) p + k * (jetU 0 p) ^ m * chainPoly k m n p := rfl

theorem hasJetOrder_chainPoly (k m : ℝ) (n : ℕ) : HasJetOrder n (chainPoly k m n) :=
  hasJetOrder_iterDiffOp _ n

theorem chainPoly_indep_t (k m : ℝ) :
    ∀ (n : ℕ) (t s : ℝ) (u : ℕ → ℝ), chainPoly k m n (t, u) = chainPoly k m n (s, u)
  | 0, _, _, _ => rfl
  | n + 1, t, s, u => by
    have hind := chainPoly_indep_t k m n
    rw [chainPoly_succ, chainPoly_succ]
    unfold totalDeriv partialT partialU
    have ht1 : (fun s' ↦ chainPoly k m n (s', u)) = (fun _ ↦ chainPoly k m n (s, u)) := by
      ext s'; exact hind s' s u
    have ht2 : (fun s' ↦ chainPoly k m n (s', u)) = (fun _ ↦ chainPoly k m n (s, u)) := by
      ext s'; exact hind s' s u
    have hd1 : deriv (fun s' ↦ chainPoly k m n (s', u)) t = 0 := by
      rw [ht1]; simp
    have hd2 : deriv (fun s' ↦ chainPoly k m n (s', u)) s = 0 := by
      rw [ht2]; simp
    dsimp only
    rw [hd1, hd2, zero_add, zero_add]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hupd : (fun x ↦ chainPoly k m n (t, Function.update u j x)) =
          (fun x ↦ chainPoly k m n (s, Function.update u j x)) := by
        ext x; exact hind t s (Function.update u j x)
      rw [hupd]
    · rw [hind t s u]; rfl

@[simp] theorem partialT_chainPoly (k m : ℝ) (n : ℕ) (p : JetPoint) :
    partialT (chainPoly k m n) p = 0 := by
  have hconst : (fun s ↦ chainPoly k m n (s, p.2)) = fun _ ↦ chainPoly k m n p := by
    ext s; exact chainPoly_indep_t k m n s p.1 p.2
  simp [partialT, hconst]

/-! ### 4. Evolutionary and `λ`-Prolongations -/

/-- `n`-th order evolutionary prolongation `pr^{(n)}(ρ ∂_u)(F) = ∑_{k=0}^n (D_t^k ρ) ∂_{u_k} F`
of an evolutionary vector field `ρ ∂_u` (Eq. (11) with `λ = 0`, `ξ = 0`, `η = ρ`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def evolProlong (n : ℕ) (ρ F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  ∑ k ∈ range (n + 1), (Nat.iterate (totalDeriv (n + k)) k ρ p) * partialU k F p

theorem evolProlong_def (n : ℕ) (ρ F : JetPoint → ℝ) (p : JetPoint) :
    evolProlong n ρ F p =
      ∑ k ∈ range (n + 1), (Nat.iterate (totalDeriv (n + k)) k ρ p) * partialU k F p := rfl

/-- Recursive `λ`-prolongation coefficients `η^{[λ,(i)]}` for `v = ∂_u` (`ξ = 0`, `η = 1`)
from Eq. (10): `η^{[λ,(0)]} = 1`, `η^{[λ,(i+1)]} = (D_t + λ)(η^{[λ,(i)]})`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaCoeff (lam : JetPoint → ℝ) : ℕ → JetPoint → ℝ
  | 0 => fun _ ↦ 1
  | i + 1 => fun p ↦ totalDeriv i (lambdaCoeff lam i) p + lam p * lambdaCoeff lam i p

theorem lambdaCoeff_def (lam : JetPoint → ℝ) :
    lambdaCoeff lam 0 = (fun _ ↦ 1) ∧
      ∀ i p, lambdaCoeff lam (i + 1) p =
        totalDeriv i (lambdaCoeff lam i) p + lam p * lambdaCoeff lam i p :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- `n`-th order `λ`-prolongation `v^{[λ,(n)]}(F) = ∑_{k=0}^n η^{[λ,(k)]} ∂_{u_k} F` for `v = ∂_u`
(Eq. (9)–(10)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaProlong (lam : JetPoint → ℝ) (n : ℕ) (F : JetPoint → ℝ)
    (p : JetPoint) : ℝ :=
  ∑ k ∈ range (n + 1), lambdaCoeff lam k p * partialU k F p

theorem lambdaProlong_def (lam : JetPoint → ℝ) (n : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    lambdaProlong lam n F p =
      ∑ k ∈ range (n + 1), lambdaCoeff lam k p * partialU k F p := rfl

/-- If `λ` has differential order at most `1`, then each prolongation coefficient `η^{[λ,(k)]}`
has differential order at most `k`. -/
theorem hasJetOrder_lambdaCoeff {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) :
    ∀ k : ℕ, HasJetOrder k (lambdaCoeff lam k)
  | 0 => hasJetOrder_const 0 1
  | k + 1 => by
    have hk := hasJetOrder_lambdaCoeff hlam k
    exact (hasJetOrder_totalDeriv hk).add
      ((hlam.mono (by omega : 1 ≤ k + 1)).mul (hk.mono (Nat.le_succ k)))

/-- Recursive `λ`-prolongation coefficients `η^{[λ,(i)]}` for a general vector field
`v = ξ ∂_t + η ∂_u` (Eq. (10)):
`η^{[λ,(0)]} = η`, `η^{[λ,(i+1)]} = (D_t + λ)(η^{[λ,(i)]}) - u_{i+1}(D_t + λ)(ξ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalLambdaCoeff (lam xi eta : JetPoint → ℝ) : ℕ → JetPoint → ℝ
  | 0 => eta
  | i + 1 => fun p ↦
      totalDeriv (i + 1) (generalLambdaCoeff lam xi eta i) p +
        lam p * generalLambdaCoeff lam xi eta i p -
        jetU (i + 1) p * (totalDeriv 1 xi p + lam p * xi p)

theorem generalLambdaCoeff_def (lam xi eta : JetPoint → ℝ) :
    generalLambdaCoeff lam xi eta 0 = eta ∧
      ∀ i p, generalLambdaCoeff lam xi eta (i + 1) p =
        totalDeriv (i + 1) (generalLambdaCoeff lam xi eta i) p +
          lam p * generalLambdaCoeff lam xi eta i p -
          jetU (i + 1) p * (totalDeriv 1 xi p + lam p * xi p) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- `n`-th order `λ`-prolongation
`v^{[λ,(n)]}(F) = ξ ∂_t F + ∑_{k=0}^n η^{[λ,(k)]} ∂_{u_k} F` of `v = ξ ∂_t + η ∂_u`
(Eq. (9)–(10)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalLambdaProlong (lam xi eta : JetPoint → ℝ) (n : ℕ)
    (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  xi p * partialT F p + ∑ k ∈ range (n + 1), generalLambdaCoeff lam xi eta k p * partialU k F p

theorem generalLambdaProlong_def (lam xi eta : JetPoint → ℝ) (n : ℕ) (F : JetPoint → ℝ)
    (p : JetPoint) :
    generalLambdaProlong lam xi eta n F p =
      xi p * partialT F p +
        ∑ k ∈ range (n + 1), generalLambdaCoeff lam xi eta k p * partialU k F p :=
  rfl

/-- If `λ` has order at most `1` and `ξ, η` have order at most `0` (functions of `(t, u)`), then
each general `λ`-prolongation coefficient `η^{[λ,(k)]}` has differential order at most `k`. -/
theorem hasJetOrder_generalLambdaCoeff {lam xi eta : JetPoint → ℝ} (hlam : HasJetOrder 1 lam)
    (hxi : HasJetOrder 0 xi) (heta : HasJetOrder 0 eta) :
    ∀ k : ℕ, HasJetOrder k (generalLambdaCoeff lam xi eta k)
  | 0 => heta
  | i + 1 => by
    have hi := hasJetOrder_generalLambdaCoeff hlam hxi heta i
    have htd : totalDeriv (i + 1) (generalLambdaCoeff lam xi eta i) =
        totalDeriv i (generalLambdaCoeff lam xi eta i) :=
      funext fun p ↦ totalDeriv_mono hi (Nat.le_succ i) p
    have htd_xi : totalDeriv 1 xi = totalDeriv 0 xi :=
      funext fun p ↦ totalDeriv_mono hxi (Nat.zero_le 1) p
    change HasJetOrder (i + 1) fun p ↦
      totalDeriv (i + 1) (generalLambdaCoeff lam xi eta i) p +
        lam p * generalLambdaCoeff lam xi eta i p -
        jetU (i + 1) p * (totalDeriv 1 xi p + lam p * xi p)
    rw [htd, htd_xi]
    exact ((hasJetOrder_totalDeriv hi).add
      ((hlam.mono (by omega : 1 ≤ i + 1)).mul (hi.mono (Nat.le_succ i)))).sub
      ((hasJetOrder_jetU le_rfl).mul
        (((hasJetOrder_totalDeriv hxi).mono (by omega : 1 ≤ i + 1)).add
          ((hlam.mono (by omega : 1 ≤ i + 1)).mul (hxi.mono (Nat.zero_le (i + 1))))))

/-- Specialization of `generalLambdaCoeff` to `v = ∂_u` (`ξ = 0`, `η = 1`). -/
theorem generalLambdaCoeff_zero_one {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) :
    ∀ k : ℕ, generalLambdaCoeff lam (fun _ ↦ 0) (fun _ ↦ 1) k = lambdaCoeff lam k
  | 0 => rfl
  | i + 1 => by
    ext p
    have hind := generalLambdaCoeff_zero_one hlam i
    simp only [generalLambdaCoeff, lambdaCoeff, hind, totalDeriv_const, mul_zero, add_zero,
      sub_zero]
    rw [totalDeriv_mono (hasJetOrder_lambdaCoeff hlam i) (Nat.le_succ i) p]

/-- Specialization of `generalLambdaProlong` to `v = ∂_u` (`ξ = 0`, `η = 1`) recovers
`lambdaProlong`. -/
theorem generalLambdaProlong_zero_one {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam)
    (n : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    generalLambdaProlong lam (fun _ ↦ 0) (fun _ ↦ 1) n F p = lambdaProlong lam n F p := by
  simp [generalLambdaProlong, lambdaProlong, generalLambdaCoeff_zero_one hlam]

end Papers.arxiv_2104_04800
