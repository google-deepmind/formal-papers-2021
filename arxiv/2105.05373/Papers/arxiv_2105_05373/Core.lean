module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Capture–Recapture Core Model, Observed Distribution, and Implicit Parameter Calculus

This module establishes the foundational mathematical objects for $K$-sample capture–recapture
designs:

- Capture histories `CaptureHistory K := Fin K → Bool` with the unobserved (zero) history
  `zeroHistory K` and the finite type of observable nonzero histories `ObservedHistory K`.
- Full-data distributions (`IsFullDist`) on `CaptureHistory K`, strictly interior capture
  probability (`fullTarget P* := 1 - P*(0)`), and the induced observed-data conditional
  distribution `observedDist P*` on `ObservedHistory K`, together with the inverse reconstruction
  map `reconstructFullDist P ψ` (`P*(0) = 1 - ψ`, `P*(b) = ψ · P(b)` for `b ≠ 0`).
- Saturated linear and log-linear interaction expansions on `CaptureHistory K`, Mobius inversion
  showing that the $K$-way interaction coefficient equals `∑ b, (-1)^(K + ∑ b_k) · g(b)`, and the
  alternating parity sign function `interactionSign K b := (-1)^(K + ∑ b_k)`.
- Directional (Gateaux) derivatives via Mathlib's `lineDeriv ℝ` on `ObservedHistory K → ℝ`, the
  single-observation Dirac perturbation `diracObserved b - P`, the nonparametric efficient
  influence function formula `eifFromGateaux`, and the general implicit-constraint efficient
  influence function derivation via the chain rule (Section 2.5 of
  `main.tex`).

## Main declarations

- `Papers.arxiv_2105_05373.CaptureHistory`, `Papers.arxiv_2105_05373.zeroHistory`,
  `Papers.arxiv_2105_05373.ObservedHistory`: $K$-sample binary capture histories and observable
  cells.
- `Papers.arxiv_2105_05373.IsFullDist`, `Papers.arxiv_2105_05373.IsObservedDist`,
  `Papers.arxiv_2105_05373.fullTarget`, `Papers.arxiv_2105_05373.observedDist`,
  `Papers.arxiv_2105_05373.reconstructFullDist`: full and observed distributions and their exact
  bijection at fixed capture probability $\psi \in (0, 1)$.
- `Papers.arxiv_2105_05373.interactionSign`,
  `Papers.arxiv_2105_05373.sum_interactionSign_eq_zero`,
  `Papers.arxiv_2105_05373.sum_interactionSign_observed_eq_neg_zero`,
  `Papers.arxiv_2105_05373.saturatedExpansion`,
  `Papers.arxiv_2105_05373.sum_interactionSign_mul_saturatedExpansion`:
  the $K$-way interaction sign function and exact top-order coefficient extraction.
- `Papers.arxiv_2105_05373.diracObserved`, `Papers.arxiv_2105_05373.eifFromGateaux`,
  `Papers.arxiv_2105_05373.lineDeriv_implicit_constraint`,
  `Papers.arxiv_2105_05373.eif_implicit_constraint`: single-observation empirical perturbation and
  implicit-constraint efficient influence function formula via `lineDeriv ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.1 (lines 80–92): `CaptureHistory`, `zeroHistory`, `ObservedHistory`, `observedDist`.
- Section 2.2 (lines 93–164): `fullTarget`, `interactionSign`, `saturatedExpansion`,
  `sum_interactionSign_mul_saturatedExpansion`.
- Section 2.3 (lines 165–201): `reconstructFullDist`, `reconstructFullDist_observedDist`,
  `observedDist_reconstructFullDist`.
- Section 2.5 (lines 304–340): `diracObserved`, `eifFromGateaux`,
  `lineDeriv_implicit_constraint`, `eif_implicit_constraint`.

## Formalization Notes

In Section 2.5 (line 322), the paper writes $P^*_{P,\psi}(b) = P(b) I(b \neq 0) + (1-\psi)I(b=0)$
(omitting the factor $\psi$ on $P(b)$ that was defined on line 195), which omits the
$\sum_{b \neq 0} P(b) \cdot (\dots)$ term from $\frac{d}{d\psi} P^*_{P,\psi}$ and the factor
$\psi$ from $\frac{d}{dP} P^*_{P,\psi}(h)$. Both the exact directional derivatives
(`reconstructPsiDir`, `liftObservedDir`, `lineDeriv_implicit_constraint`) and the resulting exact
implicit-constraint EIF (`eif_implicit_constraint`) are proved here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators
open Finset

section Histories

/-- A capture history across $K$ samples is a binary vector $b \in \{0, 1\}^K$ modeled as
`Fin K → Bool`. -/
abbrev CaptureHistory (K : ℕ) := Fin K → Bool

/-- The all-zero capture history representing an individual never captured by any sample. -/
@[expose] def zeroHistory (K : ℕ) : CaptureHistory K := fun _ ↦ false

/-- Definitional unfolding of `zeroHistory`. -/
lemma zeroHistory_def (K : ℕ) : zeroHistory K = fun _ ↦ false := by rfl

/-- Evaluation of `zeroHistory` at any sample index. -/
@[simp, grind =]
theorem zeroHistory_apply (K : ℕ) (k : Fin K) : zeroHistory K k = false := by rfl

/-- The finite type of observable (nonzero) capture histories $\{b \in \{0, 1\}^K : b \neq 0\}$. -/
abbrev ObservedHistory (K : ℕ) := {b : CaptureHistory K // b ≠ zeroHistory K}

/-- Number of samples in which an individual with capture history $b$ was captured. -/
@[expose] def captureCount {K : ℕ} (b : CaptureHistory K) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ b k = true).card

/-- Definitional unfolding of `captureCount`. -/
lemma captureCount_def {K : ℕ} (b : CaptureHistory K) :
    captureCount b = (Finset.univ.filter fun k : Fin K ↦ b k = true).card := by rfl

/-- The unobserved history `zeroHistory K` has zero captures. -/
@[simp, grind =]
theorem captureCount_zeroHistory (K : ℕ) : captureCount (zeroHistory K) = 0 := by
  simp [captureCount_def]

/-- A capture history equals `zeroHistory K` if and only if its capture count is zero. -/
theorem eq_zeroHistory_iff_captureCount_eq_zero {K : ℕ} (b : CaptureHistory K) :
    b = zeroHistory K ↔ captureCount b = 0 := by
  rw [captureCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hb k _
    simp [hb]
  · intro h
    ext k
    have hk := h (Finset.mem_univ k)
    cases hbk : b k with
    | false => rfl
    | true => exact absurd hbk hk

/-- Splitting a sum over all `CaptureHistory K` into `zeroHistory K` and `ObservedHistory K`. -/
theorem sum_captureHistory_eq_zero_add_observed {K : ℕ} {M : Type*} [AddCommMonoid M]
    (g : CaptureHistory K → M) :
    ∑ b : CaptureHistory K, g b = g (zeroHistory K) + ∑ b : ObservedHistory K, g b.1 := by
  classical
  have h1 : ∑ b : CaptureHistory K, g b =
      g (zeroHistory K) + ∑ b ∈ Finset.univ.erase (zeroHistory K), g b :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ (zeroHistory K))).symm
  rw [h1]
  congr 1
  symm
  refine Finset.sum_nbij (fun b : ObservedHistory K ↦ b.1) ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ b.1⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro x hx
    exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Explicit expansion of a sum over all $8$ capture histories in `CaptureHistory 3`. -/
theorem sum_captureHistory_three {M : Type*} [AddCommMonoid M] (g : CaptureHistory 3 → M) :
    ∑ b : CaptureHistory 3, g b =
      g ![false, false, false] + g ![false, false, true] +
      g ![false, true, false] + g ![false, true, true] +
      g ![true, false, false] + g ![true, false, true] +
      g ![true, true, false] + g ![true, true, true] := by
  let e : Bool × Bool × Bool ≃ CaptureHistory 3 :=
    { toFun := fun ⟨b0, b1, b2⟩ ↦ ![b0, b1, b2]
      invFun := fun b ↦ (b 0, b 1, b 2)
      left_inv := fun ⟨b0, b1, b2⟩ ↦ rfl
      right_inv := fun b ↦ by
        ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

end Histories

section Distributions

/-- A real-valued function on `CaptureHistory K` is a valid full-data capture–recapture
distribution if it is a probability distribution with $0 < P^*(0) < 1$ (equivalently
$0 < \Psi^F(P^*) < 1$). -/
@[expose] def IsFullDist {K : ℕ} (Pstar : CaptureHistory K → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist Pstar ∧ 0 < Pstar (zeroHistory K) ∧ Pstar (zeroHistory K) < 1

/-- Definitional unfolding of `IsFullDist`. -/
lemma isFullDist_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    IsFullDist Pstar =
      (ProbabilityTheory.IsProbDist Pstar ∧ 0 < Pstar (zeroHistory K) ∧
        Pstar (zeroHistory K) < 1) := by rfl

/-- Characterization of `IsFullDist`. -/
@[simp, grind =]
theorem isFullDist_iff {K : ℕ} {Pstar : CaptureHistory K → ℝ} :
    IsFullDist Pstar ↔
      ProbabilityTheory.IsProbDist Pstar ∧ 0 < Pstar (zeroHistory K) ∧
        Pstar (zeroHistory K) < 1 := by exact Iff.rfl

/-- A real-valued function on `ObservedHistory K` is an observed-data probability distribution if
it is nonnegative and sums to $1$ over all nonzero capture histories. -/
@[expose] def IsObservedDist {K : ℕ} (P : ObservedHistory K → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist P

/-- Definitional unfolding of `IsObservedDist`. -/
lemma isObservedDist_def {K : ℕ} (P : ObservedHistory K → ℝ) :
    IsObservedDist P = ProbabilityTheory.IsProbDist P := by rfl

/-- Characterization of `IsObservedDist`. -/
@[simp, grind =]
theorem isObservedDist_iff {K : ℕ} {P : ObservedHistory K → ℝ} :
    IsObservedDist P ↔ (∀ b, 0 ≤ P b) ∧ ∑ b, P b = 1 := by exact Iff.rfl

/-- The full-data target parameter $\Psi^F(P^*) = P^*(B^* \neq 0) = 1 - P^*(0)$. -/
def fullTarget {K : ℕ} (Pstar : CaptureHistory K → ℝ) : ℝ :=
  1 - Pstar (zeroHistory K)

/-- Definitional unfolding of `fullTarget`. -/
lemma fullTarget_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    fullTarget Pstar = 1 - Pstar (zeroHistory K) := by rfl

/-- Under a full-data distribution, `fullTarget Pstar` equals the sum of cell probabilities over all
observable capture histories. -/
theorem fullTarget_eq_sum_observed {K : ℕ} {Pstar : CaptureHistory K → ℝ}
    (hP : ProbabilityTheory.IsProbDist Pstar) :
    fullTarget Pstar = ∑ b : ObservedHistory K, Pstar b.1 := by
  have hsum := hP.sum_eq_one
  rw [sum_captureHistory_eq_zero_add_observed] at hsum
  rw [fullTarget_def]
  linarith

/-- For any `IsFullDist Pstar`, the target probability $\Psi^F(P^*)$ lies strictly in $(0, 1)$. -/
theorem fullTarget_mem_Ioo {K : ℕ} {Pstar : CaptureHistory K → ℝ} (hP : IsFullDist Pstar) :
    fullTarget Pstar ∈ Set.Ioo 0 1 := by
  rw [Set.mem_Ioo, fullTarget_def]
  exact ⟨by linarith [hP.2.2], by linarith [hP.2.1]⟩

/-- Strict positivity of `fullTarget Pstar` for `IsFullDist Pstar`. -/
theorem fullTarget_pos {K : ℕ} {Pstar : CaptureHistory K → ℝ} (hP : IsFullDist Pstar) :
    0 < fullTarget Pstar := (fullTarget_mem_Ioo hP).1

/-- Strict upper bound `fullTarget Pstar < 1` for `IsFullDist Pstar`. -/
theorem fullTarget_lt_one {K : ℕ} {Pstar : CaptureHistory K → ℝ} (hP : IsFullDist Pstar) :
    fullTarget Pstar < 1 := (fullTarget_mem_Ioo hP).2

/-- The observed-data conditional distribution $P_{P^*}(b) = P^*(b) / \Psi^F(P^*)$ on
`ObservedHistory K`. -/
@[expose] noncomputable def observedDist {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    ObservedHistory K → ℝ :=
  fun b ↦ Pstar b.1 / fullTarget Pstar

/-- Definitional unfolding of `observedDist`. -/
lemma observedDist_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    observedDist Pstar = fun b ↦ Pstar b.1 / fullTarget Pstar := by rfl

/-- Evaluation of `observedDist` at an observable capture history. -/
@[simp, grind =]
theorem observedDist_apply {K : ℕ} (Pstar : CaptureHistory K → ℝ) (b : ObservedHistory K) :
    observedDist Pstar b = Pstar b.1 / fullTarget Pstar := by rfl

/-- The induced observed distribution of any `IsFullDist` is an `IsObservedDist`. -/
theorem isObservedDist_observedDist {K : ℕ} {Pstar : CaptureHistory K → ℝ}
    (hP : IsFullDist Pstar) : IsObservedDist (observedDist Pstar) := by
  have hpos : 0 < fullTarget Pstar := fullTarget_pos hP
  refine ⟨fun b ↦ div_nonneg (hP.1.nonneg b.1) hpos.le, ?_⟩
  simp_rw [observedDist_apply, ← Finset.sum_div, ← fullTarget_eq_sum_observed hP.1]
  exact div_self hpos.ne'

/-- Expectation of a function $g$ on `CaptureHistory K` under a full-data distribution $P^*$. -/
@[expose] def fullExpectation {K : ℕ} (Pstar : CaptureHistory K → ℝ)
    (g : CaptureHistory K → ℝ) : ℝ :=
  ∑ b : CaptureHistory K, g b * Pstar b

/-- Definitional unfolding of `fullExpectation`. -/
lemma fullExpectation_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) (g : CaptureHistory K → ℝ) :
    fullExpectation Pstar g = ∑ b : CaptureHistory K, g b * Pstar b := by rfl

/-- Expectation of a function $g$ on `ObservedHistory K` under an observed distribution $P$. -/
@[expose] def observedExpectation {K : ℕ} (P : ObservedHistory K → ℝ)
    (g : ObservedHistory K → ℝ) : ℝ :=
  ∑ b : ObservedHistory K, g b * P b

/-- Definitional unfolding of `observedExpectation`. -/
lemma observedExpectation_def {K : ℕ} (P : ObservedHistory K → ℝ) (g : ObservedHistory K → ℝ) :
    observedExpectation P g = ∑ b : ObservedHistory K, g b * P b := by rfl

/-- Reconstructing a full-data distribution $P^*_{P,\psi}$ from an observed distribution $P$ and
capture probability $\psi$: $P^*_{P,\psi}(0) = 1 - \psi$ and $P^*_{P,\psi}(b) = \psi P(b)$ for
$b \neq 0$. -/
def reconstructFullDist {K : ℕ} (P : ObservedHistory K → ℝ) (ψ : ℝ) : CaptureHistory K → ℝ :=
  fun b ↦ if h : b = zeroHistory K then 1 - ψ else ψ * P ⟨b, h⟩

/-- Definitional unfolding of `reconstructFullDist`. -/
lemma reconstructFullDist_def {K : ℕ} (P : ObservedHistory K → ℝ) (ψ : ℝ) :
    reconstructFullDist P ψ =
      fun b ↦ if h : b = zeroHistory K then 1 - ψ else ψ * P ⟨b, h⟩ := by rfl

/-- Value of `reconstructFullDist P ψ` at the zero history. -/
@[simp, grind =]
theorem reconstructFullDist_zero {K : ℕ} (P : ObservedHistory K → ℝ) (ψ : ℝ) :
    reconstructFullDist P ψ (zeroHistory K) = 1 - ψ := by
  simp [reconstructFullDist_def]

/-- Value of `reconstructFullDist P ψ` at any observable history. -/
@[simp, grind =]
theorem reconstructFullDist_observed {K : ℕ} (P : ObservedHistory K → ℝ) (ψ : ℝ)
    (b : ObservedHistory K) :
    reconstructFullDist P ψ b.1 = ψ * P b := by
  simp [reconstructFullDist_def, b.2]

/-- `reconstructFullDist P ψ` is a valid full-data distribution whenever `P` is an observed
distribution and $\psi \in (0, 1)$. -/
theorem isFullDist_reconstructFullDist {K : ℕ} {P : ObservedHistory K → ℝ} {ψ : ℝ}
    (hP : IsObservedDist P) (hψ0 : 0 < ψ) (hψ1 : ψ < 1) :
    IsFullDist (reconstructFullDist P ψ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro b
    by_cases hb : b = zeroHistory K
    · subst hb; simp only [reconstructFullDist_zero]; linarith
    · have := reconstructFullDist_observed P ψ ⟨b, hb⟩
      simpa only [this] using mul_nonneg hψ0.le (hP.1 ⟨b, hb⟩)
  · rw [sum_captureHistory_eq_zero_add_observed, reconstructFullDist_zero]
    simp_rw [reconstructFullDist_observed, ← Finset.mul_sum, hP.2, mul_one]
    ring
  · simp only [reconstructFullDist_zero]; linarith
  · simp only [reconstructFullDist_zero]; linarith

/-- Reconstructing from `(observedDist Pstar, fullTarget Pstar)` recovers `Pstar` exactly. -/
theorem reconstructFullDist_observedDist {K : ℕ} {Pstar : CaptureHistory K → ℝ}
    (hP : IsFullDist Pstar) :
    reconstructFullDist (observedDist Pstar) (fullTarget Pstar) = Pstar := by
  ext b
  by_cases hb : b = zeroHistory K
  · subst hb
    rw [reconstructFullDist_zero, fullTarget_def]
    ring
  · have hpos := (fullTarget_pos hP).ne'
    have := reconstructFullDist_observed (observedDist Pstar) (fullTarget Pstar) ⟨b, hb⟩
    rw [this, observedDist_apply, mul_div_cancel₀ _ hpos]

/-- The full target of `reconstructFullDist P ψ` is `ψ`. -/
@[simp, grind =]
theorem fullTarget_reconstructFullDist {K : ℕ} (P : ObservedHistory K → ℝ) (ψ : ℝ) :
    fullTarget (reconstructFullDist P ψ) = ψ := by
  rw [fullTarget_def, reconstructFullDist_zero]
  ring

/-- For $\psi \neq 0$, the observed distribution of `reconstructFullDist P ψ` recovers `P`. -/
theorem observedDist_reconstructFullDist {K : ℕ} (P : ObservedHistory K → ℝ) {ψ : ℝ}
    (hψ : ψ ≠ 0) : observedDist (reconstructFullDist P ψ) = P := by
  ext b
  rw [observedDist_apply, reconstructFullDist_observed, fullTarget_reconstructFullDist,
    mul_div_cancel_left₀ _ hψ]

/-- Full expectation splits into the zero-history term and $\Psi^F(P^*)$ times the observed
expectation. -/
theorem fullExpectation_eq_zero_add_fullTarget_mul_observed {K : ℕ}
    {Pstar : CaptureHistory K → ℝ} (hP : IsFullDist Pstar) (g : CaptureHistory K → ℝ) :
    fullExpectation Pstar g =
      g (zeroHistory K) * (1 - fullTarget Pstar) +
        fullTarget Pstar * observedExpectation (observedDist Pstar) (fun b ↦ g b.1) := by
  have hpos : fullTarget Pstar ≠ 0 := (fullTarget_pos hP).ne'
  rw [fullExpectation_def, sum_captureHistory_eq_zero_add_observed, observedExpectation_def,
    Finset.mul_sum]
  have h0 : 1 - fullTarget Pstar = Pstar (zeroHistory K) := by rw [fullTarget_def]; ring
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [observedDist_apply]
  field_simp [hpos]

end Distributions

section InteractionSign

/-- The alternating parity sign function $f_I(b) = (-1)^{K + \sum_{k=1}^K b_k}$ used for the
$K$-way interaction in linear and log-linear models. -/
def interactionSign (K : ℕ) (b : CaptureHistory K) : ℝ :=
  (-1 : ℝ) ^ (K + captureCount b)

/-- Definitional unfolding of `interactionSign`. -/
lemma interactionSign_def (K : ℕ) (b : CaptureHistory K) :
    interactionSign K b = (-1 : ℝ) ^ (K + captureCount b) := by rfl

/-- Value of `interactionSign` at the zero capture history: $f_I(0) = (-1)^K$. -/
@[simp, grind =]
theorem interactionSign_zero (K : ℕ) : interactionSign K (zeroHistory K) = (-1 : ℝ) ^ K := by
  simp [interactionSign_def]

/-- `interactionSign K b` is always $\pm 1$, hence nonzero. -/
theorem interactionSign_ne_zero (K : ℕ) (b : CaptureHistory K) : interactionSign K b ≠ 0 := by
  rw [interactionSign_def]
  exact pow_ne_zero _ (by norm_num)

/-- Square of `interactionSign` is always $1$. -/
@[simp, grind =]
theorem interactionSign_sq (K : ℕ) (b : CaptureHistory K) : interactionSign K b ^ 2 = 1 := by
  rw [interactionSign_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Product formula: $f_I(b) = (-1)^K \prod_{k : \mathrm{Fin}\,K} (-1)^{b_k}$. -/
theorem interactionSign_eq_neg_one_pow_mul_prod (K : ℕ) (b : CaptureHistory K) :
    interactionSign K b =
      (-1 : ℝ) ^ K * ∏ k : Fin K, if b k = true then (-1 : ℝ) else 1 := by
  rw [interactionSign_def, pow_add, captureCount_def]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- For $K \ge 1$, the sum of `interactionSign K` over all $2^K$ capture histories vanishes:
$\sum_{b \in \{0,1\}^K} f_I(b) = 0$. -/
theorem sum_interactionSign_eq_zero {K : ℕ} (hK : 0 < K) :
    ∑ b : CaptureHistory K, interactionSign K b = 0 := by
  simp_rw [interactionSign_eq_neg_one_pow_mul_prod, ← Finset.mul_sum]
  have hprod :
      (∑ b : CaptureHistory K, ∏ k : Fin K, if b k = true then (-1 : ℝ) else 1) =
        ∏ _k : Fin K, ∑ x : Bool, if x = true then (-1 : ℝ) else 1 :=
    (Fintype.prod_sum (fun (_ : Fin K) (x : Bool) ↦ if x = true then (-1 : ℝ) else 1)).symm
  rw [hprod]
  have hinner : (∑ x : Bool, if x = true then (-1 : ℝ) else 1) = 0 := by
    rw [Fintype.sum_bool]; norm_num
  rw [hinner, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hK⟩) rfl, mul_zero]

/-- For $K \ge 1$, the sum of `interactionSign K` over all observable capture histories equals
$-f_I(0) = -(-1)^K$. -/
theorem sum_interactionSign_observed_eq_neg_zero {K : ℕ} (hK : 0 < K) :
    ∑ b : ObservedHistory K, interactionSign K b.1 = -interactionSign K (zeroHistory K) := by
  have h := sum_interactionSign_eq_zero hK
  rw [sum_captureHistory_eq_zero_add_observed] at h
  linarith

/-- Saturated $K$-way expansion
$g(b) = \sum_{b' \in \{0,1\}^K} \alpha_{b'} \prod_{j : b'_j = 1} b_j$ evaluated at $b$. -/
def saturatedExpansion {K : ℕ} (α : CaptureHistory K → ℝ) (b : CaptureHistory K) : ℝ :=
  ∑ b' : CaptureHistory K,
    α b' * ∏ j : Fin K, if b' j = true then (if b j = true then 1 else 0) else 1

/-- Definitional unfolding of `saturatedExpansion`. -/
lemma saturatedExpansion_def {K : ℕ} (α : CaptureHistory K → ℝ) (b : CaptureHistory K) :
    saturatedExpansion α b =
      ∑ b' : CaptureHistory K,
        α b' * ∏ j : Fin K, if b' j = true then (if b j = true then 1 else 0) else 1 := by rfl

/-- The all-ones capture history $(1, \dots, 1)$. -/
@[expose] def allOnesHistory (K : ℕ) : CaptureHistory K := fun _ ↦ true

/-- Definitional unfolding of `allOnesHistory`. -/
lemma allOnesHistory_def (K : ℕ) : allOnesHistory K = fun _ ↦ true := by rfl

/-- Evaluation of `allOnesHistory` at any sample index. -/
@[simp, grind =]
theorem allOnesHistory_apply (K : ℕ) (k : Fin K) : allOnesHistory K k = true := by rfl

/-- Mobius inversion for the saturated expansion: for any coefficient vector $\alpha$, the
alternating sum $\sum_b (-1)^{K + \sum b_k} g(b)$ extracts the $K$-way interaction coefficient
$\alpha_{(1,\dots,1)}$ exactly. -/
theorem sum_interactionSign_mul_saturatedExpansion {K : ℕ} (α : CaptureHistory K → ℝ) :
    ∑ b : CaptureHistory K, interactionSign K b * saturatedExpansion α b =
      α (allOnesHistory K) := by
  simp_rw [saturatedExpansion_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ b' : CaptureHistory K,
      ∑ b : CaptureHistory K, interactionSign K b *
        (α b' * ∏ j : Fin K, if b' j = true then (if b j = true then (1 : ℝ) else 0) else 1) =
        if b' = allOnesHistory K then α b' else 0 := by
    intro b'
    have hrew :
        (∑ b : CaptureHistory K, interactionSign K b *
          (α b' * ∏ j : Fin K, if b' j = true then (if b j = true then (1 : ℝ) else 0) else 1)) =
        α b' * (-1 : ℝ) ^ K *
          ∑ b : CaptureHistory K, ∏ j : Fin K,
            (if b j = true then (-1 : ℝ) else 1) *
              (if b' j = true then (if b j = true then (1 : ℝ) else 0) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [interactionSign_eq_neg_one_pow_mul_prod, Finset.prod_mul_distrib]
      ring
    rw [hrew, ← Fintype.prod_sum
      (fun (j : Fin K) (x : Bool) ↦ (if x = true then (-1 : ℝ) else 1) *
        (if b' j = true then (if x = true then (1 : ℝ) else 0) else 1))]
    by_cases h1 : b' = allOnesHistory K
    · subst h1
      simp only [ite_true, allOnesHistory_apply]
      have hfac :
          (∑ x : Bool, (if x = true then (-1 : ℝ) else 1) *
            (if x = true then (1 : ℝ) else 0)) = -1 := by
        rw [Fintype.sum_bool]; norm_num
      rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_assoc, ← mul_pow]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hex : ∃ j : Fin K, b' j = false := by
        by_contra hall
        push Not at hall
        apply h1
        ext j
        cases hbj : b' j with
        | false => exact absurd hbj (hall j)
        | true => rfl
      obtain ⟨j₀, hj₀⟩ := hex
      have hzero :
          (∑ x : Bool, (if x = true then (-1 : ℝ) else 1) *
            (if b' j₀ = true then (if x = true then (1 : ℝ) else 0) else 1)) = 0 := by
        simp [hj₀]
      have hprod0 :
          (∏ j : Fin K, ∑ x : Bool, (if x = true then (-1 : ℝ) else 1) *
            (if b' j = true then (if x = true then (1 : ℝ) else 0) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hzero
      rw [hprod0, mul_zero]
  simp_rw [hterm]
  simp

end InteractionSign

section GateauxAndImplicitEIF

/-- Single-observation empirical point-mass distribution $P_{n=1, B}$ placing mass $1$ at $B$. -/
def diracObserved {K : ℕ} (B : ObservedHistory K) : ObservedHistory K → ℝ :=
  fun b ↦ if b = B then 1 else 0

/-- Definitional unfolding of `diracObserved`. -/
lemma diracObserved_def {K : ℕ} (B : ObservedHistory K) :
    diracObserved B = fun b ↦ if b = B then 1 else 0 := by rfl

/-- Evaluation of `diracObserved`. -/
@[simp, grind =]
theorem diracObserved_apply {K : ℕ} (B b : ObservedHistory K) :
    diracObserved B b = if b = B then 1 else 0 := by rfl

/-- `diracObserved B` is a valid observed probability distribution. -/
theorem isObservedDist_diracObserved {K : ℕ} (B : ObservedHistory K) :
    IsObservedDist (diracObserved B) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · by_cases h : b = B <;> simp [h]
  · simp [diracObserved_apply]

/-- Nonparametric efficient influence function via directional (Gateaux) derivative `lineDeriv ℝ`
at $P$ in the centered point-mass direction $P_{n=1, B} - P$:
$D^*(P)(B) = d\Psi(P)(P_{n=1, B} - P)$. -/
noncomputable def eifFromGateaux {K : ℕ} (Ψ : (ObservedHistory K → ℝ) → ℝ)
    (P : ObservedHistory K → ℝ) (B : ObservedHistory K) : ℝ :=
  lineDeriv ℝ Ψ P (fun b ↦ diracObserved B b - P b)

/-- Definitional unfolding of `eifFromGateaux`. -/
lemma eifFromGateaux_def {K : ℕ} (Ψ : (ObservedHistory K → ℝ) → ℝ)
    (P : ObservedHistory K → ℝ) (B : ObservedHistory K) :
    eifFromGateaux Ψ P B = lineDeriv ℝ Ψ P (fun b ↦ diracObserved B b - P b) := by rfl

/-- If `lineDeriv ℝ Ψ P` is a linear functional of the direction $h$ with representation
$\sum_{b} w(b) h(b)$, then `eifFromGateaux Ψ P B = w(B) - ∑_b w(b) P(b)`. -/
theorem eifFromGateaux_eq_of_linear {K : ℕ} {Ψ : (ObservedHistory K → ℝ) → ℝ}
    {P w : ObservedHistory K → ℝ}
    (hlin : ∀ h : ObservedHistory K → ℝ,
      lineDeriv ℝ Ψ P h = ∑ b : ObservedHistory K, w b * h b)
    (B : ObservedHistory K) :
    eifFromGateaux Ψ P B = w B - ∑ b : ObservedHistory K, w b * P b := by
  rw [eifFromGateaux_def, hlin]
  simp_rw [mul_sub, Finset.sum_sub_distrib, diracObserved_apply, mul_ite, mul_one, mul_zero]
  simp

/-- Any nonparametric efficient influence function of the linear-representation form
$w(B) - \sum_b w(b) P(b)$ has zero expectation under $P$. -/
theorem observedExpectation_eifFromGateaux_eq_zero {K : ℕ} {Ψ : (ObservedHistory K → ℝ) → ℝ}
    {P w : ObservedHistory K → ℝ} (hP : IsObservedDist P)
    (hlin : ∀ h : ObservedHistory K → ℝ,
      lineDeriv ℝ Ψ P h = ∑ b : ObservedHistory K, w b * h b) :
    observedExpectation P (eifFromGateaux Ψ P) = 0 := by
  rw [observedExpectation_def]
  simp_rw [eifFromGateaux_eq_of_linear hlin, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hP.2, mul_one, sub_self]

/-- Derivative of `reconstructFullDist P ψ` with respect to $\psi$: the direction vector has
component $-1$ at `zeroHistory K` and $P(b)$ at every observable $b$. -/
def reconstructPsiDir {K : ℕ} (P : ObservedHistory K → ℝ) : CaptureHistory K → ℝ :=
  fun b ↦ if h : b = zeroHistory K then -1 else P ⟨b, h⟩

/-- Definitional unfolding of `reconstructPsiDir`. -/
lemma reconstructPsiDir_def {K : ℕ} (P : ObservedHistory K → ℝ) :
    reconstructPsiDir P = fun b ↦ if h : b = zeroHistory K then -1 else P ⟨b, h⟩ := by rfl

/-- Value of `reconstructPsiDir P` at the zero history. -/
@[simp, grind =]
theorem reconstructPsiDir_zero {K : ℕ} (P : ObservedHistory K → ℝ) :
    reconstructPsiDir P (zeroHistory K) = -1 := by
  simp [reconstructPsiDir_def]

/-- Value of `reconstructPsiDir P` at any observable history. -/
@[simp, grind =]
theorem reconstructPsiDir_observed {K : ℕ} (P : ObservedHistory K → ℝ) (b : ObservedHistory K) :
    reconstructPsiDir P b.1 = P b := by
  simp [reconstructPsiDir_def, b.2]

/-- Lift of a perturbation $h$ on `ObservedHistory K` to `CaptureHistory K`, scaled by $\psi$ on
nonzero histories and $0$ at `zeroHistory K`. -/
def liftObservedDir {K : ℕ} (ψ : ℝ) (h : ObservedHistory K → ℝ) : CaptureHistory K → ℝ :=
  fun b ↦ if hb : b = zeroHistory K then 0 else ψ * h ⟨b, hb⟩

/-- Definitional unfolding of `liftObservedDir`. -/
lemma liftObservedDir_def {K : ℕ} (ψ : ℝ) (h : ObservedHistory K → ℝ) :
    liftObservedDir ψ h = fun b ↦ if hb : b = zeroHistory K then 0 else ψ * h ⟨b, hb⟩ := by rfl

/-- Value of `liftObservedDir ψ h` at the zero history. -/
@[simp, grind =]
theorem liftObservedDir_zero {K : ℕ} (ψ : ℝ) (h : ObservedHistory K → ℝ) :
    liftObservedDir ψ h (zeroHistory K) = 0 := by
  simp [liftObservedDir_def]

/-- Value of `liftObservedDir ψ h` at any observable history. -/
@[simp, grind =]
theorem liftObservedDir_observed {K : ℕ} (ψ : ℝ) (h : ObservedHistory K → ℝ)
    (b : ObservedHistory K) :
    liftObservedDir ψ h b.1 = ψ * h b := by
  simp [liftObservedDir_def, b.2]

/-- Exact linearization of `reconstructFullDist` along a simultaneous curve
`ε ↦ (P + ε • h, ψ(ε))`: for a differentiable $\Phi : (\mathrm{CaptureHistory}\ K \to \mathbb{R})
\to \mathbb{R}$ and an implicitly defined $\Psi$ satisfying $\Phi(P^*_{P + \varepsilon h,
\Psi(P + \varepsilon h)}) = 0$ near $\varepsilon = 0$, the implicit-constraint directional
derivative satisfies
`lineDeriv ℝ Ψ P h = -(d_ψ Φ)⁻¹ * d_P Φ(h)`, where
$d_\psi \Phi = d\Phi(P^*_{P,\Psi(P)})(\mathrm{reconstructPsiDir}\ P)$ and
$d_P \Phi(h) = d\Phi(P^*_{P,\Psi(P)})(\mathrm{liftObservedDir}\ (\Psi P)\ h)$. -/
theorem lineDeriv_implicit_constraint {K : ℕ}
    (Φ : (CaptureHistory K → ℝ) → ℝ) (Ψ : (ObservedHistory K → ℝ) → ℝ)
    (P h : ObservedHistory K → ℝ)
    (hΦ : DifferentiableAt ℝ Φ (reconstructFullDist P (Ψ P)))
    (hΨ : LineDifferentiableAt ℝ Ψ P h)
    (himp : ∀ᶠ ε in nhds (0 : ℝ),
      Φ (reconstructFullDist (P + ε • h) (Ψ (P + ε • h))) = 0)
    (hdenom :
      fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P) ≠ 0) :
    lineDeriv ℝ Ψ P h =
      -(fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P))⁻¹ *
        fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (liftObservedDir (Ψ P) h) := by
  let ψCurve : ℝ → ℝ := fun ε ↦ Ψ (P + ε • h)
  let PstarCurve : ℝ → CaptureHistory K → ℝ :=
    fun ε ↦ reconstructFullDist (P + ε • h) (ψCurve ε)
  have hψ0 : ψCurve 0 = Ψ P := by
    change Ψ (P + (0 : ℝ) • h) = Ψ P
    simp
  have hP0 : PstarCurve 0 = reconstructFullDist P (Ψ P) := by
    change reconstructFullDist (P + (0 : ℝ) • h) (ψCurve 0) = reconstructFullDist P (Ψ P)
    rw [hψ0, zero_smul, add_zero]
  have hderiv_psi : HasDerivAt ψCurve (lineDeriv ℝ Ψ P h) 0 :=
    hΨ.hasLineDerivAt
  let v : CaptureHistory K → ℝ :=
    lineDeriv ℝ Ψ P h • reconstructPsiDir P + liftObservedDir (Ψ P) h
  have hderiv_coord : ∀ b : CaptureHistory K,
      HasDerivAt (fun ε ↦ PstarCurve ε b) (v b) 0 := by
    intro b
    by_cases hb : b = zeroHistory K
    · subst hb
      have hfun : (fun ε ↦ PstarCurve ε (zeroHistory K)) = fun ε ↦ 1 - ψCurve ε := by
        ext ε; simp [PstarCurve, reconstructFullDist_zero]
      rw [hfun]
      have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hderiv_psi
      convert hd using 1
      simp [v]
    · have hfun : (fun ε ↦ PstarCurve ε b) =
          fun ε ↦ ψCurve ε * (P ⟨b, hb⟩ + ε * h ⟨b, hb⟩) := by
        ext ε
        change reconstructFullDist (P + ε • h) (ψCurve ε)
          (⟨b, hb⟩ : ObservedHistory K).1 = _
        rw [reconstructFullDist_observed]
        rfl
      rw [hfun]
      have hlin : HasDerivAt (fun ε : ℝ ↦ P ⟨b, hb⟩ + ε * h ⟨b, hb⟩) (h ⟨b, hb⟩) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h ⟨b, hb⟩)).const_add (P ⟨b, hb⟩)
      have hmul := hderiv_psi.mul hlin
      convert hmul using 1
      simp [v, reconstructPsiDir_def, liftObservedDir_def, hb, hψ0]
  have hderiv_curve : HasFDerivAt PstarCurve
      (ContinuousLinearMap.pi fun b ↦
        ContinuousLinearMap.toSpanSingleton ℝ (v b)) 0 :=
    hasFDerivAt_pi.mpr fun b ↦ (hderiv_coord b).hasFDerivAt
  have hcomp_fderiv : HasFDerivAt (Φ ∘ PstarCurve)
      ((fderiv ℝ Φ (reconstructFullDist P (Ψ P))).comp
        (ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.toSpanSingleton ℝ (v b))) 0 := by
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (reconstructFullDist P (Ψ P))) (PstarCurve 0) := by
      rw [hP0]; exact hΦ.hasFDerivAt
    exact hΦ'.comp 0 hderiv_curve
  have hzero_fderiv : HasFDerivAt (Φ ∘ PstarCurve) (0 : ℝ →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq himp
  have hmap_eq := hcomp_fderiv.unique hzero_fderiv
  have heq : fderiv ℝ Φ (reconstructFullDist P (Ψ P)) v = 0 := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hmap_eq
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply] using h1
  change fderiv ℝ Φ (reconstructFullDist P (Ψ P))
      (lineDeriv ℝ Ψ P h • reconstructPsiDir P + liftObservedDir (Ψ P) h) = 0 at heq
  rw [map_add, map_smul, smul_eq_mul] at heq
  have hsol : lineDeriv ℝ Ψ P h * fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P) =
      -fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (liftObservedDir (Ψ P) h) := by
    linarith
  have hfin := congrArg
    (fun x ↦ x * (fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P))⁻¹) hsol
  rw [mul_assoc, mul_inv_cancel₀ hdenom, mul_one] at hfin
  rw [hfin]
  ring

/-- Efficient influence function formula for an implicitly defined capture–recapture target
parameter $\Psi$ under a smooth scalar constraint $\Phi(P^*_{P,\Psi(P)}) = 0$. -/
theorem eif_implicit_constraint {K : ℕ}
    (Φ : (CaptureHistory K → ℝ) → ℝ) (Ψ : (ObservedHistory K → ℝ) → ℝ)
    (P : ObservedHistory K → ℝ) (B : ObservedHistory K)
    (hΦ : DifferentiableAt ℝ Φ (reconstructFullDist P (Ψ P)))
    (hΨ : LineDifferentiableAt ℝ Ψ P (fun b ↦ diracObserved B b - P b))
    (himp : ∀ᶠ ε in nhds (0 : ℝ),
      Φ (reconstructFullDist (P + ε • (fun b ↦ diracObserved B b - P b))
        (Ψ (P + ε • (fun b ↦ diracObserved B b - P b)))) = 0)
    (hdenom :
      fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P) ≠ 0) :
    eifFromGateaux Ψ P B =
      -(fderiv ℝ Φ (reconstructFullDist P (Ψ P)) (reconstructPsiDir P))⁻¹ *
        fderiv ℝ Φ (reconstructFullDist P (Ψ P))
          (liftObservedDir (Ψ P) (fun b ↦ diracObserved B b - P b)) :=
  lineDeriv_implicit_constraint Φ Ψ P (fun b ↦ diracObserved B b - P b) hΦ hΨ himp hdenom

end GateauxAndImplicitEIF

end Papers.arxiv_2105_05373
