module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.ODE.ParametricLinear

/-!
# Complex Scalar Linear Ordinary Differential Operators and Local Smooth Existence

This module formalizes scalar complex-valued `m`-th order linear ordinary differential operators
$$L_m(h)(t) = \sum_{j = 0}^{m} c_j(t) \, h^{(j)}(t)$$
on `ℝ` and proves local `C^∞` Cauchy existence around any non-singular point `t₀ : ℝ` where the
principal coefficient `c (Fin.last m) t₀` is non-zero, using companion-matrix reduction, compact
interval clamping via `TauCeti.extendIcc`, the Banach-algebra left Dyson series
`TauCeti.dysonSeriesLeft`, and an inductive `C^k` smoothness bootstrap on open intervals.

## Main declarations

* **Operator & `ℂ`-linearity API**:
  * `Papers.arxiv_2112_09945.complexLinearODEOp`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_def`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_apply`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_zero`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_one`.
  * `Papers.arxiv_2112_09945.complexLinearODEOp_zero_fun`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_add`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_smul`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_sub`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_sum`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_congr_nhds`.
* **Local `C^∞` Cauchy existence and non-trivial solution corollaries**:
  * `Papers.arxiv_2112_09945.exists_contDiffOn_sol_complexLinearODEOp`: local `C^∞` existence for
    any prescribed initial jet `v : Fin m → ℂ` at `t₀` when `1 ≤ m` and `c (Fin.last m) t₀ ≠ 0`.
  * `Papers.arxiv_2112_09945.exists_nonzero_sol_complexLinearODEOp`: local existence of a smooth
    solution `h` with `h t₀ = 1` (hence `h t₀ ≠ 0`) when `1 ≤ m` and `c (Fin.last m) t₀ ≠ 0`.
  * `Papers.arxiv_2112_09945.exists_nonconstant_sol_complexLinearODEOp`: local existence of a
    non-constant smooth solution `h` with `h t₀ = 1` and `deriv h t₀ = 1` when `2 ≤ m` and
    `c (Fin.last m) t₀ ≠ 0`.
* **Positive exponential witnesses & order-sharpness benchmarks**:
  * `Papers.arxiv_2112_09945.iteratedDeriv_cexp_const_mul`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_cexp`,
    `Papers.arxiv_2112_09945.complexLinearODEOp_one_cexp`.
  * `Papers.arxiv_2112_09945.eq_zero_of_complexLinearODEOp_zero`,
    `Papers.arxiv_2112_09945.eq_zero_on_of_complexLinearODEOp_zero_one`,
    `Papers.arxiv_2112_09945.eq_const_on_Ioo_of_complexLinearODEOp_one_deriv`.

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Lemma 2 (`main.tex`, lines 305–315): exponential action on `m`-th order operators via
  `Papers.arxiv_2112_09945.iteratedDeriv_cexp_const_mul` and
  `Papers.arxiv_2112_09945.complexLinearODEOp_cexp`.
* Section 2, proof of Theorem 3 (`main.tex`, lines 382–395): local smooth existence of a non-zero
  solution to the reduced scalar ODE `D' h = 0` of order `m ≥ 1` via
  `Papers.arxiv_2112_09945.exists_nonzero_sol_complexLinearODEOp`.
* Section 2, Remark 2 (`main.tex`, lines 410–415) and Section 3 (`main.tex`, lines 450–455):
  local smooth existence of a non-constant solution to `D' h = 0` when the order satisfies `m ≥ 2`
  via `Papers.arxiv_2112_09945.exists_nonconstant_sol_complexLinearODEOp`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2112_09945

/-! ### 1. Complex Scalar `m`-th Order Linear Differential Operator and Linearity -/

section OperatorAPI

/-- Scalar complex **`m`-th order linear differential operator** on `ℝ`,
`L_m(h)(t) = ∑ j : Fin (m + 1), c j t * h^{(j)}(t)`. -/
noncomputable def complexLinearODEOp (m : ℕ) (c : Fin (m + 1) → ℝ → ℂ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ j : Fin (m + 1), c j t * iteratedDeriv (j : ℕ) h t

/-- Function-level unfolding of `complexLinearODEOp`. -/
theorem complexLinearODEOp_def (m : ℕ) (c : Fin (m + 1) → ℝ → ℂ) (h : ℝ → ℂ) :
    complexLinearODEOp m c h =
      fun t ↦ ∑ j : Fin (m + 1), c j t * iteratedDeriv (j : ℕ) h t := by rfl

@[simp, grind =]
theorem complexLinearODEOp_apply (m : ℕ) (c : Fin (m + 1) → ℝ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    complexLinearODEOp m c h t =
      ∑ j : Fin (m + 1), c j t * iteratedDeriv (j : ℕ) h t := by rfl

/-- Zeroth-order specialization `complexLinearODEOp 0 c h t = c 0 t * h t`. -/
theorem complexLinearODEOp_zero (c : Fin 1 → ℝ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    complexLinearODEOp 0 c h t = c 0 t * h t := by
  simp [complexLinearODEOp_apply]

/-- First-order specialization `complexLinearODEOp 1 c h t = c 0 t * h t + c 1 t * deriv h t`. -/
theorem complexLinearODEOp_one (c : Fin 2 → ℝ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    complexLinearODEOp 1 c h t = c 0 t * h t + c 1 t * deriv h t := by
  simp [complexLinearODEOp_apply, Fin.sum_univ_two]

section Linearity

variable {m : ℕ} (c : Fin (m + 1) → ℝ → ℂ)

/-- `complexLinearODEOp` maps the zero function to `0`. -/
theorem complexLinearODEOp_zero_fun (t : ℝ) : complexLinearODEOp m c 0 t = 0 := by
  simp [complexLinearODEOp_apply]

/-- Pointwise additivity of `complexLinearODEOp` for functions that are `C^m` over `ℝ` at `t`. -/
theorem complexLinearODEOp_add {h₁ h₂ : ℝ → ℂ} {t : ℝ} (hh₁ : ContDiffAt ℝ m h₁ t)
    (hh₂ : ContDiffAt ℝ m h₂ t) :
    complexLinearODEOp m c (h₁ + h₂) t =
      complexLinearODEOp m c h₁ t + complexLinearODEOp m c h₂ t := by
  simp only [complexLinearODEOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((j : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [iteratedDeriv_add (hh₁.of_le hj) (hh₂.of_le hj), mul_add]

/-- Pointwise complex-scalar homogeneity of `complexLinearODEOp`. -/
theorem complexLinearODEOp_smul (z : ℂ) (h : ℝ → ℂ) (t : ℝ) :
    complexLinearODEOp m c (z • h) t = z * complexLinearODEOp m c h t := by
  simp only [complexLinearODEOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- Pointwise subtractivity of `complexLinearODEOp` for functions that are `C^m` over `ℝ` at `t`. -/
theorem complexLinearODEOp_sub {h₁ h₂ : ℝ → ℂ} {t : ℝ} (hh₁ : ContDiffAt ℝ m h₁ t)
    (hh₂ : ContDiffAt ℝ m h₂ t) :
    complexLinearODEOp m c (h₁ - h₂) t =
      complexLinearODEOp m c h₁ t - complexLinearODEOp m c h₂ t := by
  have hneg : ContDiffAt ℝ m (-h₂) t := hh₂.neg
  have hsmul : complexLinearODEOp m c (-h₂) t = -complexLinearODEOp m c h₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using complexLinearODEOp_smul c (-1 : ℂ) h₂ t
  rw [sub_eq_add_neg, complexLinearODEOp_add c hh₁ hneg, hsmul, sub_eq_add_neg]

/-- Pointwise finite-sum additivity of `complexLinearODEOp` for functions that are `C^m` over `ℝ`
at `t`. -/
theorem complexLinearODEOp_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℂ} {t : ℝ}
    (hh : ∀ i ∈ s, ContDiffAt ℝ m (h i) t) :
    complexLinearODEOp m c (∑ i ∈ s, h i) t = ∑ i ∈ s, complexLinearODEOp m c (h i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hhs : ∀ k ∈ s, ContDiffAt ℝ m (h k) t :=
      fun k hk ↦ hh k (Finset.mem_insert_of_mem hk)
    have hsum : ContDiffAt ℝ m (∑ k ∈ s, h k) t := by
      rw [show (∑ k ∈ s, h k) = fun τ ↦ ∑ k ∈ s, h k τ from
        funext fun τ ↦ Finset.sum_apply τ s h]
      exact ContDiffAt.sum fun k hk ↦ hhs k hk
    rw [Finset.sum_insert hi, complexLinearODEOp_add c (hh i (Finset.mem_insert_self i s)) hsum,
      ih hhs, Finset.sum_insert hi]

/-- Local neighborhood congruence of `complexLinearODEOp`: if `h₁` and `h₂` agree on a
neighborhood of `t`, then `complexLinearODEOp m c h₁ t = complexLinearODEOp m c h₂ t`. -/
theorem complexLinearODEOp_congr_nhds {h₁ h₂ : ℝ → ℂ} {t : ℝ} (h : h₁ =ᶠ[𝓝 t] h₂) :
    complexLinearODEOp m c h₁ t = complexLinearODEOp m c h₂ t := by
  simp only [complexLinearODEOp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h.iteratedDeriv_eq (j : ℕ)]

end Linearity

end OperatorAPI

/-! ### 2. Companion Matrix, Dyson Propagator, and Smooth Cauchy Existence -/

section LocalExistence

/-- Companion matrix `A(t) : Matrix (Fin m) (Fin m) ℂ` associated to the `m`-th order scalar ODE
`∑ j, c j t * h^{(j)}(t) = 0`, with superdiagonal `1`s in rows `i` (`i + 1 < m`) and normalized
coefficients `-c j.castSucc t / c (Fin.last m) t` in the final row. -/
private noncomputable def companionMatrix {m : ℕ} (c : Fin (m + 1) → ℝ → ℂ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) + 1 < m then
      if j = ⟨(i : ℕ) + 1, hi⟩ then 1 else 0
    else
      -c j.castSucc t / c (Fin.last m) t

private lemma companionMatrix_mulVec_of_lt {m : ℕ} (c : Fin (m + 1) → ℝ → ℂ) (t : ℝ)
    (y : Fin m → ℂ) {i : Fin m} (hi : (i : ℕ) + 1 < m) :
    (companionMatrix c t *ᵥ y) i = y ⟨(i : ℕ) + 1, hi⟩ := by
  simp [companionMatrix, Matrix.mulVec, dotProduct, hi]

private lemma companionMatrix_mulVec_of_not_lt {m : ℕ} (c : Fin (m + 1) → ℝ → ℂ) (t : ℝ)
    (y : Fin m → ℂ) {i : Fin m} (hi : ¬ ((i : ℕ) + 1 < m)) :
    (companionMatrix c t *ᵥ y) i =
      ∑ j : Fin m, (-c j.castSucc t / c (Fin.last m) t) * y j := by
  simp [companionMatrix, Matrix.mulVec, dotProduct, hi]

private lemma contDiffOn_companionMatrix_entry {m : ℕ} {U : Set ℝ} {c : Fin (m + 1) → ℝ → ℂ}
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) U) (hcm : ∀ t ∈ U, c (Fin.last m) t ≠ 0) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun t ↦ companionMatrix c t i j) U := by
  by_cases hi : (i : ℕ) + 1 < m
  · simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceDIte]
    exact contDiffOn_const
  · simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceDIte, div_eq_mul_inv]
    exact (hc j.castSucc).neg.mul ((hc (Fin.last m)).inv hcm)

private lemma continuousOn_companionMatrix_shift {m : ℕ} {t₀ a b : ℝ} {c : Fin (m + 1) → ℝ → ℂ}
    (hc : ∀ j, ContinuousOn (c j) (Icc (t₀ + a) (t₀ + b)))
    (hcm : ∀ t ∈ Icc (t₀ + a) (t₀ + b), c (Fin.last m) t ≠ 0) :
    ContinuousOn (fun s ↦ companionMatrix c (t₀ + s)) (Icc a b) := by
  have hshift : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc a b) (Icc (t₀ + a) (t₀ + b)) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hentry : ∀ i j : Fin m,
      ContinuousOn (fun s ↦ companionMatrix c (t₀ + s) i j) (Icc a b) := by
    intro i j
    by_cases hi : (i : ℕ) + 1 < m
    · simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceDIte]
      exact continuousOn_const
    · simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceDIte]
      have hnum : ContinuousOn (fun s ↦ -c j.castSucc (t₀ + s)) (Icc a b) :=
        ((hc j.castSucc).comp (continuous_const.add continuous_id).continuousOn hshift).neg
      have hden : ContinuousOn (fun s ↦ c (Fin.last m) (t₀ + s)) (Icc a b) :=
        (hc (Fin.last m)).comp (continuous_const.add continuous_id).continuousOn hshift
      exact hnum.div hden fun s hs ↦ hcm (t₀ + s) (hshift hs)
  change @ContinuousOn ℝ (Matrix (Fin m) (Fin m) ℂ) _
    (Matrix.linftyOpTopologicalSpace (Fin m) (Fin m) ℂ)
    (fun s ↦ companionMatrix c (t₀ + s)) (Icc a b)
  rw [Matrix.linftyOpTopologicalSpace_eq]
  exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hentry i j

private lemma hasDerivAt_dysonSeriesLeft_shift_mulVec {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hM : Continuous M) (v : Fin m → ℂ) (t₀ t : ℝ) :
    HasDerivAt (fun τ ↦ TauCeti.dysonSeriesLeft M (τ - t₀) *ᵥ v)
      (M (t - t₀) *ᵥ (TauCeti.dysonSeriesLeft M (t - t₀) *ᵥ v)) t := by
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℝ] (Fin m → ℂ) :=
    (((Matrix.mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ).toContinuousLinearMap
  have hdyson : HasDerivAt (fun τ ↦ TauCeti.dysonSeriesLeft M (τ - t₀))
      (M (t - t₀) * TauCeti.dysonSeriesLeft M (t - t₀)) t :=
    (TauCeti.hasDerivAt_dysonSeriesLeft hM (t - t₀)).comp_sub_const t t₀
  rw [Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t hdyson

private lemma contDiffOn_infty_of_hasDerivAt_companion {m : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {c : Fin (m + 1) → ℝ → ℂ} (hc : ∀ j, ContDiffOn ℝ ∞ (c j) U)
    (hcm : ∀ t ∈ U, c (Fin.last m) t ≠ 0) {Y : ℝ → Fin m → ℂ}
    (hY_deriv : ∀ t ∈ U, HasDerivAt Y (companionMatrix c t *ᵥ Y t) t) :
    ContDiffOn ℝ ∞ Y U := by
  have hY_diff : DifferentiableOn ℝ Y U :=
    fun t ht ↦ (hY_deriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (fun t ↦ companionMatrix c t *ᵥ Y t) (deriv Y) U :=
    fun t ht ↦ (hY_deriv t ht).deriv.symm
  have hk : ∀ k : ℕ, ContDiffOn ℝ k Y U := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr hY_diff.continuousOn
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨hY_diff, by simp, ?_⟩
      refine (contDiffOn_pi.mpr fun i ↦ ?_).congr hderiv_eq.symm
      have hmulVec_eq : (fun t ↦ (companionMatrix c t *ᵥ Y t) i) =
          fun t ↦ ∑ j : Fin m, companionMatrix c t i j * Y t j := by
        ext t
        simp [Matrix.mulVec, dotProduct]
      rw [hmulVec_eq]
      exact ContDiffOn.sum fun j _ ↦
        ((contDiffOn_companionMatrix_entry hc hcm i j).of_le (by simp)).mul
          ((contDiffOn_pi.mp ih) j)
  exact contDiffOn_infty.mpr hk

private lemma iteratedDeriv_first_eq_of_hasDerivAt_companion {m : ℕ} (hm : 1 ≤ m) {U : Set ℝ}
    (hU : IsOpen U) {c : Fin (m + 1) → ℝ → ℂ} {Y : ℝ → Fin m → ℂ}
    (hY_deriv : ∀ t ∈ U, HasDerivAt Y (companionMatrix c t *ᵥ Y t) t) :
    ∀ (k : ℕ) (hk : k < m), ∀ t ∈ U,
      iteratedDeriv k (fun τ ↦ Y τ ⟨0, hm⟩) t = Y t ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk t _
    simp
  | succ k ih =>
    intro hk1 t ht
    have hk : k < m := Nat.lt_of_succ_lt hk1
    have hev : iteratedDeriv k (fun τ ↦ Y τ ⟨0, hm⟩) =ᶠ[𝓝 t] fun τ ↦ Y τ ⟨k, hk⟩ :=
      eventually_of_mem (hU.mem_nhds ht) fun τ hτ ↦ ih hk τ hτ
    have hproj : HasDerivAt (fun τ ↦ Y τ ⟨k, hk⟩)
        ((companionMatrix c t *ᵥ Y t) ⟨k, hk⟩) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ)
        ⟨k, hk⟩).hasFDerivAt.comp_hasDerivAt t (hY_deriv t ht)
    rw [iteratedDeriv_succ, hev.deriv_eq, hproj.deriv, companionMatrix_mulVec_of_lt c t (Y t) hk1]

/-- **Local smooth Cauchy existence for complex scalar `m`-th order linear ODEs.**
Given `1 ≤ m`, `0 < r`, smooth coefficients `c j` on `(t₀ - r, t₀ + r)` with non-vanishing
leading coefficient `c (Fin.last m) t₀ ≠ 0`, and any prescribed initial jet `v : Fin m → ℂ`,
there exist `ε > 0` (`ε ≤ r`) and a function `h : ℝ → ℂ` smooth on `(t₀ - ε, t₀ + ε)` satisfying
`h^{(k)}(t₀) = v k` for all `k : Fin m` and `complexLinearODEOp m c h t = 0` on
`(t₀ - ε, t₀ + ε)`. -/
theorem exists_contDiffOn_sol_complexLinearODEOp {m : ℕ} (hm : 1 ≤ m) {t₀ r : ℝ} (hr : 0 < r)
    {c : Fin (m + 1) → ℝ → ℂ}
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (Ioo (t₀ - r) (t₀ + r)))
    (hcm : c (Fin.last m) t₀ ≠ 0) (v : Fin m → ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ h : ℝ → ℂ,
      ContDiffOn ℝ ∞ h (Ioo (t₀ - ε) (t₀ + ε)) ∧
      (∀ k : Fin m, iteratedDeriv (k : ℕ) h t₀ = v k) ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), complexLinearODEOp m c h t = 0 := by
  have ht₀_mem : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have hcm_contAt : ContinuousAt (c (Fin.last m)) t₀ :=
    (hc (Fin.last m)).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht₀_mem)
  obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.eventually_nhds_iff.mp (hcm_contAt.eventually_ne hcm)
  let ε : ℝ := min (δ / 4) (r / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2ε_lt_r : 2 * ε < r := by
    have hle : ε ≤ r / 4 := min_le_right _ _
    linarith
  have h2ε_lt_δ : 2 * ε < δ := by
    have hle : ε ≤ δ / 4 := min_le_left _ _
    linarith
  have hIcc_sub : Icc (t₀ - 2 * ε) (t₀ + 2 * ε) ⊆ Ioo (t₀ - r) (t₀ + r) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcm_Icc : ∀ t ∈ Icc (t₀ - 2 * ε) (t₀ + 2 * ε), c (Fin.last m) t ≠ 0 := by
    intro t ht
    apply hδ_ne
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U : Set ℝ := Ioo (t₀ - 2 * ε) (t₀ + 2 * ε)
  have hU_sub_Icc : U ⊆ Icc (t₀ - 2 * ε) (t₀ + 2 * ε) := Ioo_subset_Icc_self
  have hU_sub : U ⊆ Ioo (t₀ - r) (t₀ + r) := hU_sub_Icc.trans hIcc_sub
  have hc_U : ∀ j, ContDiffOn ℝ ∞ (c j) U := fun j ↦ (hc j).mono hU_sub
  have hcm_U : ∀ t ∈ U, c (Fin.last m) t ≠ 0 := fun t ht ↦ hcm_Icc t (hU_sub_Icc ht)
  have hab : -2 * ε ≤ 2 * ε := by linarith
  have hIcc_shift_eq : Icc (t₀ + -2 * ε) (t₀ + 2 * ε) = Icc (t₀ - 2 * ε) (t₀ + 2 * ε) := by
    congr 1; ring
  have hB_cont : ContinuousOn (fun s ↦ companionMatrix c (t₀ + s)) (Icc (-2 * ε) (2 * ε)) :=
    continuousOn_companionMatrix_shift
      (fun j ↦ (hc j).continuousOn.mono (hIcc_shift_eq.symm ▸ hIcc_sub))
      (fun t ht ↦ hcm_Icc t (hIcc_shift_eq ▸ ht))
  let B_ext : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    TauCeti.extendIcc (-2 * ε) (2 * ε) hab (fun s ↦ companionMatrix c (t₀ + s))
  have hB_ext_cont : Continuous B_ext :=
    TauCeti.continuous_extendIcc_of_continuousOn hab hB_cont
  let Y : ℝ → Fin m → ℂ := fun t ↦ TauCeti.dysonSeriesLeft B_ext (t - t₀) *ᵥ v
  have hY_t₀ : Y t₀ = v := by
    simp [Y, TauCeti.dysonSeriesLeft_zero]
  have hY_deriv : ∀ t ∈ U, HasDerivAt Y (companionMatrix c t *ᵥ Y t) t := by
    intro t ht
    have hs_mem : t - t₀ ∈ Icc (-2 * ε) (2 * ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hB_eq : B_ext (t - t₀) = companionMatrix c t := by
      dsimp only [B_ext]
      rw [TauCeti.extendIcc_of_mem hab _ hs_mem]
      congr 1
      ring
    simpa only [Y, hB_eq] using hasDerivAt_dysonSeriesLeft_shift_mulVec hB_ext_cont v t₀ t
  have hY_smooth : ContDiffOn ℝ ∞ Y U :=
    contDiffOn_infty_of_hasDerivAt_companion isOpen_Ioo hc_U hcm_U hY_deriv
  let h : ℝ → ℂ := fun t ↦ Y t ⟨0, hm⟩
  have hjet_U := iteratedDeriv_first_eq_of_hasDerivAt_companion hm isOpen_Ioo hY_deriv
  have ht₀_U : t₀ ∈ U := ⟨by linarith, by linarith⟩
  have hsub_ε : Ioo (t₀ - ε) (t₀ + ε) ⊆ U :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ε, hε_pos, by linarith, h, ((contDiffOn_pi.mp hY_smooth) ⟨0, hm⟩).mono hsub_ε, ?_, ?_⟩
  · intro k
    rw [hjet_U (k : ℕ) k.isLt t₀ ht₀_U, hY_t₀]
  · intro t ht
    have htU : t ∈ U := hsub_ε ht
    have hm1_lt : m - 1 < m := Nat.sub_lt hm zero_lt_one
    have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hev_last : iteratedDeriv (m - 1) h =ᶠ[𝓝 t] fun τ ↦ Y τ ⟨m - 1, hm1_lt⟩ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds htU) fun τ hτ ↦ hjet_U (m - 1) hm1_lt τ hτ
    have hproj_last : HasDerivAt (fun τ ↦ Y τ ⟨m - 1, hm1_lt⟩)
        ((companionMatrix c t *ᵥ Y t) ⟨m - 1, hm1_lt⟩) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ)
        ⟨m - 1, hm1_lt⟩).hasFDerivAt.comp_hasDerivAt t (hY_deriv t htU)
    have hnot_lt : ¬ ((⟨m - 1, hm1_lt⟩ : Fin m) : ℕ) + 1 < m := by
      simp [hm_eq]
    have hiter_m : iteratedDeriv m h t = iteratedDeriv ((m - 1) + 1) h t := by
      rw [hm_eq]
    have hderiv_m : iteratedDeriv m h t =
        ∑ j : Fin m, (-c j.castSucc t / c (Fin.last m) t) * iteratedDeriv (j : ℕ) h t := by
      rw [hiter_m, iteratedDeriv_succ, hev_last.deriv_eq, hproj_last.deriv,
        companionMatrix_mulVec_of_not_lt c t (Y t) hnot_lt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hjet_U (j : ℕ) j.isLt t htU]
    rw [complexLinearODEOp_apply, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hderiv_m, Finset.mul_sum]
    have hcm_ne : c (Fin.last m) t ≠ 0 := hcm_U t htU
    have hcancel : (∑ j : Fin m, c (Fin.last m) t *
          ((-c j.castSucc t / c (Fin.last m) t) * iteratedDeriv (j : ℕ) h t)) =
        -∑ j : Fin m, c j.castSucc t * iteratedDeriv (j : ℕ) h t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hcm_ne]
    rw [hcancel, add_neg_cancel]

/-- **Local existence of a smooth non-zero solution for order `m ≥ 1`.**
When `1 ≤ m`, `0 < r`, `c j` is smooth on `(t₀ - r, t₀ + r)` for all `j`, and
`c (Fin.last m) t₀ ≠ 0`, there exist `ε > 0` (`ε ≤ r`) and a smooth function `h : ℝ → ℂ` on
`(t₀ - ε, t₀ + ε)` with `h t₀ = 1` (hence `h t₀ ≠ 0`) solving
`complexLinearODEOp m c h t = 0` on `(t₀ - ε, t₀ + ε)`. -/
theorem exists_nonzero_sol_complexLinearODEOp {m : ℕ} (hm : 1 ≤ m) {t₀ r : ℝ} (hr : 0 < r)
    {c : Fin (m + 1) → ℝ → ℂ}
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (Ioo (t₀ - r) (t₀ + r)))
    (hcm : c (Fin.last m) t₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ h : ℝ → ℂ,
      ContDiffOn ℝ ∞ h (Ioo (t₀ - ε) (t₀ + ε)) ∧
      h t₀ = 1 ∧ h t₀ ≠ 0 ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), complexLinearODEOp m c h t = 0 := by
  let v : Fin m → ℂ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
  obtain ⟨ε, hε, hεr, h, hh_smooth, hh_jet, hh_ode⟩ :=
    exists_contDiffOn_sol_complexLinearODEOp hm hr hc hcm v
  have hh₀ : h t₀ = 1 := by
    simpa [v] using hh_jet ⟨0, hm⟩
  exact ⟨ε, hε, hεr, h, hh_smooth, hh₀, hh₀ ▸ one_ne_zero, hh_ode⟩

/-- **Local existence of a smooth non-constant solution for order `m ≥ 2`.**
When `2 ≤ m`, `0 < r`, `c j` is smooth on `(t₀ - r, t₀ + r)` for all `j`, and
`c (Fin.last m) t₀ ≠ 0`, there exist `ε > 0` (`ε ≤ r`) and a smooth function `h : ℝ → ℂ` on
`(t₀ - ε, t₀ + ε)` with `h t₀ = 1` and `deriv h t₀ = 1` that is non-constant on
`(t₀ - ε, t₀ + ε)` and solves `complexLinearODEOp m c h t = 0` on `(t₀ - ε, t₀ + ε)`. -/
theorem exists_nonconstant_sol_complexLinearODEOp {m : ℕ} (hm : 2 ≤ m) {t₀ r : ℝ} (hr : 0 < r)
    {c : Fin (m + 1) → ℝ → ℂ}
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (Ioo (t₀ - r) (t₀ + r)))
    (hcm : c (Fin.last m) t₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ h : ℝ → ℂ,
      ContDiffOn ℝ ∞ h (Ioo (t₀ - ε) (t₀ + ε)) ∧
      h t₀ = 1 ∧ deriv h t₀ = 1 ∧
      ¬ (∃ z : ℂ, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), h t = z) ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), complexLinearODEOp m c h t = 0 := by
  let v : Fin m → ℂ := fun k ↦ if (k : ℕ) ≤ 1 then 1 else 0
  obtain ⟨ε, hε, hεr, h, hh_smooth, hh_jet, hh_ode⟩ :=
    exists_contDiffOn_sol_complexLinearODEOp (by omega) hr hc hcm v
  have hh₀ : h t₀ = 1 := by
    simpa [v] using hh_jet ⟨0, by omega⟩
  have hdh₀ : deriv h t₀ = 1 := by
    simpa [v] using hh_jet ⟨1, hm⟩
  have hnonconst : ¬ (∃ z : ℂ, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), h t = z) := by
    rintro ⟨z, hz⟩
    have hev : h =ᶠ[𝓝 t₀] fun _ : ℝ ↦ z :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) hz
    have h0 : deriv h t₀ = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact one_ne_zero (hdh₀.symm.trans h0)
  exact ⟨ε, hε, hεr, h, hh_smooth, hh₀, hdh₀, hnonconst, hh_ode⟩

end LocalExistence

/-! ### 3. Exponential Benchmark Solutions and Order-Sharpness Witnesses -/

section Benchmarks

/-- The `k`-th real iterated derivative of `τ ↦ Complex.exp (μ * τ)` at `t : ℝ` equals
`μ ^ k * Complex.exp (μ * t)`. -/
theorem iteratedDeriv_cexp_const_mul (k : ℕ) (μ : ℂ) (t : ℝ) :
    iteratedDeriv k (fun τ : ℝ ↦ Complex.exp (μ * τ)) t = μ ^ k * Complex.exp (μ * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun τ : ℝ ↦ Complex.exp (μ * τ)) =
        fun τ : ℝ ↦ μ ^ k * Complex.exp (μ * τ) from funext ih]
    have hlin : HasDerivAt (fun τ : ℝ ↦ μ * τ) μ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
    have hexp : HasDerivAt (fun τ : ℝ ↦ μ ^ k * Complex.exp (μ * τ))
        (μ ^ k * (Complex.exp (μ * t) * μ)) t :=
      hlin.cexp.const_mul (μ ^ k)
    rw [hexp.deriv, pow_succ]
    ring

/-- Action of `complexLinearODEOp` on an exponential mode `τ ↦ Complex.exp (μ * τ)`:
`L_m(e^{μ ·})(t) = (∑ j, c j t * μ ^ j) * e^{μ t}`. -/
theorem complexLinearODEOp_cexp (m : ℕ) (c : Fin (m + 1) → ℝ → ℂ) (μ : ℂ) (t : ℝ) :
    complexLinearODEOp m c (fun τ : ℝ ↦ Complex.exp (μ * τ)) t =
      (∑ j : Fin (m + 1), c j t * μ ^ (j : ℕ)) * Complex.exp (μ * t) := by
  simp only [complexLinearODEOp_apply, iteratedDeriv_cexp_const_mul, Finset.sum_mul, mul_assoc]

/-- Positive first-order benchmark: `τ ↦ Complex.exp (μ * τ)` solves the homogeneous scalar ODE
`h'(t) - μ * h(t) = 0` (`c = ![-μ, 1]`) for every `μ : ℂ` and `t : ℝ`. -/
theorem complexLinearODEOp_one_cexp (μ : ℂ) (t : ℝ) :
    complexLinearODEOp 1 ![(fun _ : ℝ ↦ -μ), (fun _ : ℝ ↦ (1 : ℂ))]
      (fun τ : ℝ ↦ Complex.exp (μ * τ)) t = 0 := by
  rw [complexLinearODEOp_cexp, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, pow_zero, pow_one]
  ring

/-- **Order `m = 0` sharpness**: if `c 0` never vanishes on `s` and
`complexLinearODEOp 0 c h t = 0` for all `t ∈ s`, then `h` vanishes identically on `s`. -/
theorem eq_zero_of_complexLinearODEOp_zero {c : Fin 1 → ℝ → ℂ} {h : ℝ → ℂ} {s : Set ℝ}
    (hc : ∀ t ∈ s, c 0 t ≠ 0) (hsol : ∀ t ∈ s, complexLinearODEOp 0 c h t = 0) :
    ∀ t ∈ s, h t = 0 := by
  intro t ht
  have h0 := hsol t ht
  rw [complexLinearODEOp_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (hc t ht)

/-- **Order `m = 0` sharpness on `(t₀ - ε, t₀ + ε)` (`c 0 = 1`)**: every solution of
`complexLinearODEOp 0 1 h t = 0` on `(t₀ - ε, t₀ + ε)` equals `0` on `(t₀ - ε, t₀ + ε)`, showing
that the hypothesis `1 ≤ m` in `exists_nonzero_sol_complexLinearODEOp` cannot be dropped. -/
theorem eq_zero_on_of_complexLinearODEOp_zero_one {h : ℝ → ℂ} {t₀ ε : ℝ}
    (hsol : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      complexLinearODEOp 0 (fun _ _ ↦ (1 : ℂ)) h t = 0) :
    ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), h t = 0 :=
  eq_zero_of_complexLinearODEOp_zero (fun _ _ ↦ one_ne_zero) hsol

/-- **Order `m = 1` sharpness on `(t₀ - ε, t₀ + ε)` (`c = ![0, 1]`)**: every differentiable
solution of `complexLinearODEOp 1 ![0, 1] h t = 0` on `(t₀ - ε, t₀ + ε)` (`0 < ε`) is constant on
`(t₀ - ε, t₀ + ε)`, showing that the hypothesis `2 ≤ m` in
`exists_nonconstant_sol_complexLinearODEOp` cannot be weakened to `1 ≤ m`. -/
theorem eq_const_on_Ioo_of_complexLinearODEOp_one_deriv {h : ℝ → ℂ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hd : DifferentiableOn ℝ h (Ioo (t₀ - ε) (t₀ + ε)))
    (hsol : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      complexLinearODEOp 1 ![(fun _ : ℝ ↦ (0 : ℂ)), (fun _ : ℝ ↦ (1 : ℂ))] h t = 0) :
    ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), h t = h t₀ := by
  have hderiv : EqOn (deriv h) 0 (Ioo (t₀ - ε) (t₀ + ε)) := by
    intro t ht
    have h0 := hsol t ht
    rw [complexLinearODEOp_one] at h0
    simpa using h0
  intro t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd hderiv ht
    ⟨by linarith, by linarith⟩

end Benchmarks

end Papers.arxiv_2112_09945
