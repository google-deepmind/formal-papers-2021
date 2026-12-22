/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.Unbiased

/-
The variance estimator of §5 and Appendix B.
- `E_Y_Y_Q`: `yᵢ yⱼ Qᵢⱼ = τ̂ᵢ τ̂ⱼ`, so it is unbiased for `E[τ̂ᵢ τ̂ⱼ]`.
- `E_Y_Y_S`: if `(a, b, c)` solves the normal equations, `E[yᵢ yⱼ Sᵢⱼ] = βᵢ βⱼ`.
- `E_covHat`: the pairwise estimator is unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)` (Prop B.1).
- `varHat_unbiased`: **Thm 5.1**, `E[V̂] = Var(τ̂)`.
- Closed forms (App. B.1): Cramer's rule off the diagonal (`cramer_solves`) and on it
  (`diag_solves`). The printed diagonal `b_ii = +Cov(x, x²)/det` solves the system only
  when `Var x · Cov(x, x²) = 0` (`paper_diag_solves_iff`).
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

section Pair

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ)

/-- The product of two exposures, `xᵢ xⱼ`. -/
@[expose] def prod (i j : O) : Ω → ℝ := fun z => X i z * X j z

/-- The [normal equations](goal) `Σᵢⱼ (a, b, c)ᵀ = (1, 0, 0)ᵀ` for the pair `(i, j)` (§5.1):
`Σᵢⱼ` is the covariance matrix of `(xᵢ xⱼ, xᵢ, xⱼ)`. -/
structure Solves (i j : O) (a b c : ℝ) : Prop where
  row1 : a * P.Var (prod X i j) + b * P.Cov (X i) (prod X i j)
      + c * P.Cov (X j) (prod X i j) = 1
  row2 : a * P.Cov (prod X i j) (X i) + b * P.Var (X i) + c * P.Cov (X j) (X i) = 0
  row3 : a * P.Cov (prod X i j) (X j) + b * P.Cov (X i) (X j) + c * P.Var (X j) = 0

/-- The [weight `Qᵢⱼ`](goal): the product of the two normalized exposure deviations. -/
@[expose] noncomputable def Q (i j : O) (z : Ω) : ℝ :=
  (X i z - P.E (X i)) / P.Var (X i) * ((X j z - P.E (X j)) / P.Var (X j))

/-- The [weight `Sᵢⱼ`](goal) `a (xᵢxⱼ − E xᵢxⱼ) + b (xᵢ − E xᵢ) + c (xⱼ − E xⱼ)`. -/
@[expose] noncomputable def S (i j : O) (a b c : ℝ) (z : Ω) : ℝ :=
  a * (prod X i j z - P.E (prod X i j)) + b * (X i z - P.E (X i))
    + c * (X j z - P.E (X j))

omit [Fintype O] in
/-- `E[S · W]` is `a Cov(xᵢxⱼ, W) + b Cov(xᵢ, W) + c Cov(xⱼ, W)`. -/
lemma E_S_mul (i j : O) (a b c : ℝ) (W : Ω → ℝ) :
    P.E (fun z => S P X i j a b c z * W z) =
      a * P.Cov (prod X i j) W + b * P.Cov (X i) W + c * P.Cov (X j) W := by
  have h : (fun z => S P X i j a b c z * W z) = fun z =>
      a * (W z * (prod X i j z - P.E (prod X i j))) + b * (W z * (X i z - P.E (X i)))
        + c * (W z * (X j z - P.E (X j))) := by
    funext z; unfold S; ring
  rw [h, P.E_add, P.E_add, P.E_const_mul, P.E_const_mul, P.E_const_mul,
    E_mul_centered, E_mul_centered, E_mul_centered]

omit [Fintype O] in
/-- `E[S] = 0`. -/
lemma E_S (i j : O) (a b c : ℝ) : P.E (S P X i j a b c) = 0 := by
  have h := E_S_mul P X i j a b c (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp [FiniteDesign.Cov, FiniteDesign.E, P.p_sum]

variable (α β : O → ℝ)

/-- Linear outcomes `yₖ = αₖ + βₖ xₖ`. -/
@[expose] def linY : O → Ω → ℝ := fun k z => α k + β k * X k z

omit [Fintype O] in
/-- **The `S` part.** If `(a, b, c)` solves the normal equations, then `yᵢ yⱼ Sᵢⱼ` is
unbiased for `βᵢ βⱼ = E[τ̂ᵢ] E[τ̂ⱼ]`. -/
theorem E_Y_Y_S (i j : O) (a b c : ℝ) (h : Solves P X i j a b c) :
    P.E (fun z => linY X α β i z * linY X α β j z * S P X i j a b c z) = β i * β j := by
  have key : (fun z => linY X α β i z * linY X α β j z * S P X i j a b c z) = fun z =>
      α i * α j * S P X i j a b c z + α i * β j * (S P X i j a b c z * X j z)
        + β i * α j * (S P X i j a b c z * X i z)
        + β i * β j * (S P X i j a b c z * prod X i j z) := by
    funext z; unfold linY prod; ring
  rw [key, P.E_add, P.E_add, P.E_add, P.E_const_mul, P.E_const_mul, P.E_const_mul,
    P.E_const_mul, E_S, E_S_mul, E_S_mul, E_S_mul]
  have r1 := h.row1
  have r2 := h.row2
  have r3 := h.row3
  rw [← P.Cov_self (prod X i j)] at r1
  rw [← P.Cov_self (X i)] at r2
  rw [← P.Cov_self (X j)] at r3
  linear_combination (α i * β j) * r3 + (β i * α j) * r2 + (β i * β j) * r1

omit [Fintype O] in
/-- **The `Q` part.** `yᵢ yⱼ Qᵢⱼ` equals `τ̂ᵢ τ̂ⱼ` pointwise. -/
lemma Y_Y_Q (Y : O → Ω → ℝ) (i j : O) (z : Ω) :
    Y i z * Y j z * Q P X i j z = tauI P X Y i z * tauI P X Y j z := by
  unfold Q tauI; ring

/-- The [pairwise covariance estimator](goal) `ĉᵢⱼ = yᵢ yⱼ (Qᵢⱼ − Sᵢⱼ)`. -/
@[expose] noncomputable def covHat (Y : O → Ω → ℝ) (i j : O) (a b c : ℝ) (z : Ω) : ℝ :=
  Y i z * Y j z * (Q P X i j z - S P X i j a b c z)

omit [Fintype O] in
/-- **Prop B.1.** Under linear responses, `Var xᵢ, Var xⱼ ≠ 0`, and a solution of the
normal equations, `ĉᵢⱼ` is unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)`. The same statement covers
`i = j` (with the 2×2 system, see `solves_diag`). -/
theorem E_covHat (i j : O) (a b c : ℝ) (h : Solves P X i j a b c)
    (hVi : P.Var (X i) ≠ 0) (hVj : P.Var (X j) ≠ 0) :
    P.E (covHat P X (linY X α β) i j a b c) =
      P.Cov (tauI P X (linY X α β) i) (tauI P X (linY X α β) j) := by
  have hsplit : covHat P X (linY X α β) i j a b c = fun z =>
      tauI P X (linY X α β) i z * tauI P X (linY X α β) j z
        - linY X α β i z * linY X α β j z * S P X i j a b c z := by
    funext z; unfold covHat; rw [mul_sub, Y_Y_Q]
  have hi : P.E (tauI P X (linY X α β) i) = β i := E_tauI_linear P X α β i hVi
  have hj : P.E (tauI P X (linY X α β) j) = β j := E_tauI_linear P X α β j hVj
  rw [hsplit, P.E_sub, E_Y_Y_S P X α β i j a b c h, P.Cov_eq, hi, hj]

omit [Fintype O] in
/-- On the diagonal, set `c = 0`. Then the 3×3 system reduces to the paper's 2×2 system in
`(xᵢ², xᵢ)`. -/
lemma solves_diag (i : O) (a b : ℝ)
    (h1 : a * P.Var (prod X i i) + b * P.Cov (X i) (prod X i i) = 1)
    (h2 : a * P.Cov (prod X i i) (X i) + b * P.Var (X i) = 0) :
    Solves P X i i a b 0 := by
  refine ⟨by simpa using h1, by simpa using h2, by rw [P.Cov_self]; simpa using h2⟩

end Pair

section Theorem51

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ)

/-- The [variance estimator](goal) `V̂ = (1/n²) ∑ᵢ ∑ⱼ yᵢ yⱼ Rᵢⱼ` with `Rᵢⱼ = Qᵢⱼ − Sᵢⱼ` and
coefficients `a b c : O → O → ℝ`. -/
noncomputable def varHat (Y : O → Ω → ℝ) (a b c : O → O → ℝ) (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j, covHat P X Y i j (a i j) (b i j) (c i j) z

/-- `Var(τ̂) = (1/n²) ∑ᵢ ∑ⱼ Cov(τ̂ᵢ, τ̂ⱼ)`. -/
lemma Var_erl (Y : O → Ω → ℝ) :
    P.Var (erl P X Y) = (1 / (Fintype.card O : ℝ)) ^ 2 *
      ∑ i, ∑ j, P.Cov (tauI P X Y i) (tauI P X Y j) := by
  have h : erl P X Y = fun z => ∑ i, (1 / (Fintype.card O : ℝ)) * tauI P X Y i z := by
    funext z; unfold erl; rw [Finset.mul_sum]
  rw [h, P.Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Thm 5.1 (unbiased variance estimator).** Under linear responses, positive exposure
variances (implied by Assumption 4), and coefficients that solve every pair's normal
equations (which exist uniquely under Assumption 4), `E[V̂] = Var(τ̂)`. -/
theorem varHat_unbiased (a b c : O → O → ℝ)
    (hS : ∀ i j, Solves P X i j (a i j) (b i j) (c i j)) (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (varHat P X (linY X α β) a b c) = P.Var (erl P X (linY X α β)) := by
  unfold varHat
  rw [Var_erl, P.E_const_mul, P.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.E_sum]
  exact Finset.sum_congr rfl fun j _ => E_covHat P X α β i j _ _ _ (hS i j) (hV i) (hV j)

end Theorem51

section ClosedForms

/-- **App. B.1, off the diagonal.** Write `V12 = Var(xᵢxⱼ)`, `C1 = Cov(xᵢxⱼ, xᵢ)`,
`C2 = Cov(xᵢxⱼ, xⱼ)`, `C12 = Cov(xᵢ, xⱼ)`, `V1 = Var xᵢ`, `V2 = Var xⱼ`. When `det ≠ 0`,
the paper's Cramer's-rule coefficients solve the system (they are printed correctly). -/
theorem cramer_solves (V12 C1 C2 C12 V1 V2 det : ℝ)
    (hd : det = V12 * (V1 * V2 - C12 ^ 2) - V1 * C2 ^ 2 - V2 * C1 ^ 2 + 2 * C12 * C2 * C1)
    (h0 : det ≠ 0) :
    (V1 * V2 - C12 ^ 2) / det * V12 + (C12 * C2 - V2 * C1) / det * C1
        + (C12 * C1 - V1 * C2) / det * C2 = 1 ∧
      (V1 * V2 - C12 ^ 2) / det * C1 + (C12 * C2 - V2 * C1) / det * V1
        + (C12 * C1 - V1 * C2) / det * C12 = 0 ∧
      (V1 * V2 - C12 ^ 2) / det * C2 + (C12 * C2 - V2 * C1) / det * C12
        + (C12 * C1 - V1 * C2) / det * V2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [hd] <;> ring

/-- **App. B.1, on the diagonal (corrected).** With `V2 = Var(xᵢ²)`, `C = Cov(xᵢ, xᵢ²)`,
`V = Var xᵢ` and `det = V V2 − C² ≠ 0`, the solution is `a = V/det`, `b = −C/det`. -/
theorem diag_solves (V2 C V : ℝ) (hdet : V * V2 - C ^ 2 ≠ 0) :
    (V / (V * V2 - C ^ 2)) * V2 + (-C / (V * V2 - C ^ 2)) * C = 1 ∧
      (V / (V * V2 - C ^ 2)) * C + (-C / (V * V2 - C ^ 2)) * V = 0 := by
  constructor <;> field_simp <;> ring

/-- **The printed `b_ii` is wrong.** The paper's `b_ii = +C/det` satisfies the second
equation only when `V · C = 0`. -/
theorem paper_diag_solves_iff (V2 C V : ℝ) (hdet : V * V2 - C ^ 2 ≠ 0) :
    (V / (V * V2 - C ^ 2)) * C + (C / (V * V2 - C ^ 2)) * V = 0 ↔ V * C = 0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hdet
  · intro h; left; linarith

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ)

/-- The [determinant of `Σᵢⱼ`](goal), the covariance matrix of `(xᵢxⱼ, xᵢ, xⱼ)`. -/
@[expose] noncomputable def detSigma (i j : O) : ℝ :=
  P.Var (prod X i j) * (P.Var (X i) * P.Var (X j) - P.Cov (X i) (X j) ^ 2)
    - P.Var (X i) * P.Cov (prod X i j) (X j) ^ 2 - P.Var (X j) * P.Cov (prod X i j) (X i) ^ 2
    + 2 * P.Cov (X i) (X j) * P.Cov (prod X i j) (X j) * P.Cov (prod X i j) (X i)

omit [Fintype O] in
/-- **Assumption 4 gives the hypothesis of Thm 5.1, off the diagonal.** If `det Σᵢⱼ ≠ 0`,
the Cramer's-rule coefficients of App. B.1 solve the normal equations. -/
theorem solves_of_det (i j : O) (h0 : detSigma P X i j ≠ 0) :
    Solves P X i j
      ((P.Var (X i) * P.Var (X j) - P.Cov (X i) (X j) ^ 2) / detSigma P X i j)
      ((P.Cov (X i) (X j) * P.Cov (prod X i j) (X j)
        - P.Var (X j) * P.Cov (prod X i j) (X i)) / detSigma P X i j)
      ((P.Cov (X i) (X j) * P.Cov (prod X i j) (X i)
        - P.Var (X i) * P.Cov (prod X i j) (X j)) / detSigma P X i j) := by
  obtain ⟨r1, r2, r3⟩ := cramer_solves (P.Var (prod X i j)) (P.Cov (prod X i j) (X i))
    (P.Cov (prod X i j) (X j)) (P.Cov (X i) (X j)) (P.Var (X i)) (P.Var (X j))
    (detSigma P X i j) rfl h0
  refine ⟨?_, ?_, ?_⟩
  · rw [P.Cov_comm (X i) (prod X i j), P.Cov_comm (X j) (prod X i j)]; exact r1
  · rw [P.Cov_comm (X j) (X i)]; exact r2
  · exact r3

omit [Fintype O] in
/-- **Assumption 4 on the diagonal.** If `det Σᵢᵢ = Var xᵢ Var xᵢ² − Cov(xᵢ, xᵢ²)² ≠ 0`, the
corrected coefficients `a = Var xᵢ/det`, `b = −Cov(xᵢ, xᵢ²)/det`, `c = 0` solve the system. -/
theorem solves_diag_of_det (i : O)
    (h0 : P.Var (X i) * P.Var (prod X i i) - P.Cov (X i) (prod X i i) ^ 2 ≠ 0) :
    Solves P X i i
      (P.Var (X i) / (P.Var (X i) * P.Var (prod X i i) - P.Cov (X i) (prod X i i) ^ 2))
      (-P.Cov (X i) (prod X i i) /
        (P.Var (X i) * P.Var (prod X i i) - P.Cov (X i) (prod X i i) ^ 2)) 0 := by
  obtain ⟨h1, h2⟩ := diag_solves (P.Var (prod X i i)) (P.Cov (X i) (prod X i i)) (P.Var (X i)) h0
  refine solves_diag P X i _ _ h1 ?_
  rw [P.Cov_comm (prod X i i) (X i)]; exact h2

end ClosedForms

end Bipartite

end Papers.arxiv_2103_06392
