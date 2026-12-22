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

public import Papers.arxiv_2103_06392.Bipartite.Setting

/-
The Exposure-Reweighted Linear (ERL) estimator (eq. 1) and its expectation.
Thm 6.1 (arbitrary responses): `E[τ̂] = (1/n) ∑ᵢ Cov(xᵢ, yᵢ)/Var(xᵢ)`, for any design with
`Var xᵢ > 0`. Thm 4.1 (unbiasedness): under linear responses and `Var xᵢ > 0`,
`E[τ̂] = ATTE`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

/-- For [a design](hyp:P), [exposures](hyp:X) and [outcomes](hyp:Y), the [unit-level ERL
term](goal) `τ̂ᵢ = yᵢ (xᵢ − E xᵢ)/Var xᵢ`. -/
@[expose] noncomputable def tauI (P : FiniteDesign Ω) (X Y : O → Ω → ℝ) (i : O) (z : Ω) : ℝ :=
  Y i z * (X i z - P.E (X i)) / P.Var (X i)

/-- The [ERL estimator](goal) `τ̂ = (1/n) ∑ᵢ τ̂ᵢ` (eq. 1). -/
@[expose] noncomputable def erl (P : FiniteDesign Ω) (X Y : O → Ω → ℝ) (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) * ∑ i, tauI P X Y i z

/-- `E[Y (X − E X)] = Cov(X, Y)`. -/
lemma E_mul_centered (P : FiniteDesign Ω) (X Y : Ω → ℝ) :
    P.E (fun z => Y z * (X z - P.E X)) = P.Cov X Y := by
  rw [P.Cov_eq]
  have h : (fun z => Y z * (X z - P.E X)) = fun z => X z * Y z - P.E X * Y z := by
    funext z; ring
  rw [h, P.E_sub, P.E_const_mul]

omit [Fintype O] in
/-- The mean of a unit-level term is the OLS slope `Cov(xᵢ, yᵢ)/Var(xᵢ)`, for an
exposure that varies. -/
lemma E_tauI (P : FiniteDesign Ω) (X Y : O → Ω → ℝ) (i : O)
    (hV : P.Var (X i) ≠ 0) :
    P.E (tauI P X Y i) = P.Cov (X i) (Y i) / P.Var (X i) := by
  rw [eq_div_iff hV, ← P.E_mul_const, ← E_mul_centered]
  exact P.E_congr fun z => div_mul_cancel₀ _ hV

/-- **Thm 6.1 (arbitrary responses).** For any design with
[`Var xᵢ > 0`](hyp:hV) and any outcomes, ERL's expectation
is the average of the unit-level OLS slopes of outcome on exposure. -/
theorem E_erl (P : FiniteDesign Ω) (X Y : O → Ω → ℝ) (hV : ∀ i, 0 < P.Var (X i)) :
    P.E (erl P X Y) =
      (1 / (Fintype.card O : ℝ)) * ∑ i, P.Cov (X i) (Y i) / P.Var (X i) := by
  unfold erl
  rw [P.E_const_mul, P.E_sum]
  simp_rw [fun i => E_tauI P X Y i (hV i).ne']

/-- Under a linear response `y = α + β x`, `Cov(x, y) = β Var x`. -/
lemma Cov_linear (P : FiniteDesign Ω) (X : Ω → ℝ) (a b : ℝ) :
    P.Cov X (fun z => a + b * X z) = b * P.Var X := by
  unfold FiniteDesign.Cov FiniteDesign.Var
  have hE : P.E (fun z => a + b * X z) = a + b * P.E X := by
    rw [P.E_add, P.E_const_mul]
    simp [FiniteDesign.E, ← Finset.sum_mul, P.p_sum]
  rw [hE, show b * P.E (fun z => (X z - P.E X) ^ 2)
      = P.E (fun z => b * (X z - P.E X) ^ 2) from (P.E_const_mul _ _).symm]
  exact P.E_congr fun z => by ring

omit [Fintype O] in
/-- Under a linear response and positive exposure variance, each unit-level term is
unbiased for that unit's slope. -/
lemma E_tauI_linear (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ) (i : O)
    (hV : P.Var (X i) ≠ 0) :
    P.E (tauI P X (fun k z => α k + β k * X k z) i) = β i := by
  rw [E_tauI _ _ _ _ hV, Cov_linear, mul_div_assoc, div_self hV, mul_one]

/-- **Thm 4.1 (unbiasedness), design-agnostic form.** Under a linear response and positive
exposure variances, ERL is unbiased for the mean slope. -/
theorem E_erl_linear (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ)
    (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (erl P X (fun k z => α k + β k * X k z)) = (1 / (Fintype.card O : ℝ)) * ∑ i, β i := by
  unfold erl
  rw [P.E_const_mul, P.E_sum]
  simp_rw [E_tauI_linear P X α β _ (hV _)]

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Thm 4.1 (unbiasedness).** In a bipartite experiment with the linear exposure-response
model, ERL is unbiased for the ATTE under any design with `Var xᵢ > 0`. -/
theorem erl_unbiased (G : BGraph O D) (α β : O → ℝ) (P : FiniteDesign (D → Bool))
    (hV : ∀ i, 0 < P.Var (G.x i)) :
    P.E (erl P G.x (G.y α β)) = atte (G.y α β) := by
  rw [atte_linear]
  exact E_erl_linear P G.x α β fun i => (hV i).ne'

end Bipartite

end Papers.arxiv_2103_06392
