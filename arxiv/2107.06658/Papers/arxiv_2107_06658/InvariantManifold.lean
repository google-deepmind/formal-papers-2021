module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.MultiscaleODE

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Invariant Manifold, Lorenz '63, and Two-Layer NN Approximation (`arXiv:2107.06658`)

Formalizes Section 5.3.2 (`\label{eq:hdag}`, `\label{eq:fgmdag2}`, `\label{eq:identity}`),
Section 6.4 Examples 1 & 2 (`\label{eq:l63_4da}`, `\label{eq:l63_4db}`), and the vector-valued
two-layer neural network approximation lemma in Section 8.3 (Appendix) (`\label{eq:ghapprox}`)
of Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model Error in
Dynamical Systems* (`arXiv:2107.06658v3`):

1. **Invariant manifold identity (`\label{eq:identity}`) & Lorenz '63 examples**:
   `contDiff_errorTimeDerivField` (`C¹` regularity of `h†`),
   `hasDerivAt_error_discrepancy_augmented` (`e'(t) = -∇_x m†(x, y)[e(t)]`),
   `coupledSol_lifted_solves_augmented` (invariance of `{m = m†(x, y)}`), and the exact Lorenz '63
   conservation laws `l63_example1_conservation` and `l63_example2_conservation`.
2. **Vector-valued Cybenko/Hornik approximation with surjective output matrix**
   (`exists_surjective_twoLayerNN_approx`): built directly on
   `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt` for continuous maps
   `F : ℝ^{dx} × ℝ^{dy} → ℝ^k` with full-row-rank output matrix `C`.

## Main declarations

* `Papers.arxiv_2107_06658.contDiff_errorTimeDerivField`: `C¹` regularity of `h†` for
  `f₀, g† ∈ C¹` and `m† ∈ C²`.
* `Papers.arxiv_2107_06658.hasDerivAt_error_discrepancy_augmented`: invariant-manifold
  differential identity `\label{eq:identity}`.
* `Papers.arxiv_2107_06658.coupledSol_lifted_solves_augmented`: invariance of `{m = m†(x, y)}`
  under `\label{eq:fgmdag2}`.
* `Papers.arxiv_2107_06658.l63_example1_conservation`,
  `Papers.arxiv_2107_06658.l63_example2_conservation`: Section 6.4 Examples 1 & 2 conservation
  identities (`\label{eq:l63_4da}`, `\label{eq:l63_4db}`).
* `Papers.arxiv_2107_06658.exists_surjective_twoLayerNN_approx`: vector-valued Cybenko/Hornik
  approximation for continuous maps with surjective output matrix `C`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.3.2 (`\label{eq:hdag}`, `\label{eq:fgmdag2}`, `\label{eq:identity}`):
  `contDiff_errorTimeDerivField`, `hasDerivAt_error_discrepancy_augmented`,
  `coupledSol_lifted_solves_augmented`.
* Section 6.4 (`\label{eq:l63_4da}`, `\label{eq:l63_4db}`):
  `l63_example1_conservation`, `l63_example2_conservation`.
* Section 8.3 (Appendix) (`\label{eq:ghapprox}`): `exists_surjective_twoLayerNN_approx`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology WithLp
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section InvariantManifold

variable {dx dy : ℕ}

/-- **Smoothness of the derived invariant-manifold field `h†`** (`\label{eq:hdag}`):
if `f₀ ∈ C¹`, `m† ∈ C²`, and `g† ∈ C¹`, then `errorTimeDerivField f₀ mDag gDag ∈ C¹`. -/
theorem contDiff_errorTimeDerivField
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    (hf₀ : ContDiff ℝ 1 f₀) (hm : ContDiff ℝ 2 mDag) (hg : ContDiff ℝ 1 gDag) :
    ContDiff ℝ 1 (errorTimeDerivField f₀ mDag gDag) := by
  have hm1 : ContDiff ℝ 1 mDag := hm.of_le (by norm_num)
  have hv : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      (f₀ p.1 + mDag p, gDag p)) := ((hf₀.comp contDiff_fst).add hm1).prodMk hg
  have hfd : ContDiff ℝ 1 (fderiv ℝ mDag) := hm.fderiv_right (by norm_num)
  have heq : errorTimeDerivField f₀ mDag gDag =
      fun p ↦ (fderiv ℝ mDag p) (f₀ p.1 + mDag p, gDag p) :=
    funext (errorTimeDerivField_def f₀ mDag gDag)
  rw [heq]
  exact hfd.clm_apply hv

/-- **Invariant manifold differential identity** (Section 5.3.2, `\label{eq:identity}`):
if `(x, y, m)` is differentiable at `t` and satisfies the augmented ODE `\label{eq:fgmdag2}`
(`x'(t) = f₀(x(t)) + m(t)`, `y'(t) = g†(x(t), y(t))`, `m'(t) = h†(x(t), y(t))`), and `m†` is
differentiable at `(x(t), y(t))`, then the discrepancy `e(s) = m(s) - m†(x(s), y(s))` satisfies
`e'(t) = - D m†(x(t), y(t)) (e(t), 0)` (i.e. `-∇_x m†(x(t), y(t))[m(t) - m†(x(t), y(t))]`). -/
theorem hasDerivAt_error_discrepancy_augmented
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {x m : ℝ → EuclideanSpace ℝ (Fin dx)} {y : ℝ → EuclideanSpace ℝ (Fin dy)} {t : ℝ}
    (hx : HasDerivAt x (f₀ (x t) + m t) t)
    (hy : HasDerivAt y (gDag (x t, y t)) t)
    (hm : HasDerivAt m (errorTimeDerivField f₀ mDag gDag (x t, y t)) t)
    (hmDag : DifferentiableAt ℝ mDag (x t, y t)) :
    HasDerivAt (fun s ↦ m s - mDag (x s, y s))
      (-(fderiv ℝ mDag (x t, y t) (m t - mDag (x t, y t), 0))) t := by
  have hcomp : HasDerivAt (fun s ↦ mDag (x s, y s))
      (fderiv ℝ mDag (x t, y t) (f₀ (x t) + m t, gDag (x t, y t))) t :=
    hmDag.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)
  have hsub := hm.sub hcomp
  have hvec : errorTimeDerivField f₀ mDag gDag (x t, y t) -
      fderiv ℝ mDag (x t, y t) (f₀ (x t) + m t, gDag (x t, y t)) =
      -(fderiv ℝ mDag (x t, y t) (m t - mDag (x t, y t), 0)) := by
    rw [errorTimeDerivField_def, ← map_sub, ← map_neg]
    congr 1
    ext i <;> simp
  rwa [hvec] at hsub

/-- **Invariance of `{m = m†(x, y)}` under `\label{eq:fgmdag2}`** (Section 5.3.2):
if `(x(t), y(t))` is the global solution of `\label{eq:fgmdag}` (`ε = 1`) and `m†` is
differentiable everywhere, then the lifted curve `t ↦ ((x(t), y(t)), m†(x(t), y(t)))` satisfies
the augmented ODE `\label{eq:fgmdag2}` at every `t ∈ ℝ`. -/
theorem coupledSol_lifted_solves_augmented
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {K : ℝ≥0} (hLip : LipschitzWith K (coupledRHS f₀ mDag gDag 1))
    (hmDag : Differentiable ℝ mDag)
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) (t : ℝ) :
    HasDerivAt (fun s ↦ (coupledSol f₀ mDag gDag hLip z₀ s,
        mDag (coupledSol f₀ mDag gDag hLip z₀ s)))
      (augmentedInvariantRHS f₀ mDag gDag
        (coupledSol f₀ mDag gDag hLip z₀ t, mDag (coupledSol f₀ mDag gDag hLip z₀ t))) t := by
  have hz : HasDerivAt (coupledSol f₀ mDag gDag hLip z₀)
      (coupledRHS f₀ mDag gDag 1 (coupledSol f₀ mDag gDag hLip z₀ t)) t :=
    ODE.hasDerivAt_globalSolution (coupledRHS f₀ mDag gDag 1) hLip z₀ t
  have hm : HasDerivAt (fun s ↦ mDag (coupledSol f₀ mDag gDag hLip z₀ s))
      (fderiv ℝ mDag (coupledSol f₀ mDag gDag hLip z₀ t)
        (coupledRHS f₀ mDag gDag 1 (coupledSol f₀ mDag gDag hLip z₀ t))) t :=
    (hmDag _).hasFDerivAt.comp_hasDerivAt t hz
  have hrhs : (coupledRHS f₀ mDag gDag 1 (coupledSol f₀ mDag gDag hLip z₀ t),
      fderiv ℝ mDag (coupledSol f₀ mDag gDag hLip z₀ t)
        (coupledRHS f₀ mDag gDag 1 (coupledSol f₀ mDag gDag hLip z₀ t))) =
      augmentedInvariantRHS f₀ mDag gDag
        (coupledSol f₀ mDag gDag hLip z₀ t, mDag (coupledSol f₀ mDag gDag hLip z₀ t)) := by
    simp [coupledRHS_def, augmentedInvariantRHS_def, errorTimeDerivField_def]
  rw [← hrhs]
  exact hz.prodMk hm

/-- **Section 6.4 Example 1 conservation identity (`\label{eq:l63_4da}`)**:
in Lorenz '63 with `x = u_x`, `y = (u_y, u_z)`, `f₀(u_x) = -a u_x`, `m†(u_x, u_y, u_z) = a u_y`,
`m†` does not depend on `x = u_x`, so along any solution of the 4D augmented system
`\label{eq:l63_4da}`, `d/dt (m(t) - a u_y(t)) = 0`, hence `m(t) - a u_y(t)` is constant in time. -/
theorem l63_example1_conservation (a b : ℝ) {ux uy uz m : ℝ → ℝ}
    (huy : ∀ t, HasDerivAt uy (b * ux t - uy t - ux t * uz t) t)
    (hm : ∀ t, HasDerivAt m (a * (b * ux t - uy t - ux t * uz t)) t) :
    ∀ t : ℝ, m t - a * uy t = m 0 - a * uy 0 := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ m s - a * uy s) 0 t := fun t ↦ by
    have h1 := (hm t).sub ((huy t).const_mul a)
    convert h1 using 1
    ring
  intro t
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- **Section 6.4 Example 2 conservation identity (`\label{eq:l63_4db}`)**:
in Lorenz '63 with `x = u_z`, `y = (u_x, u_y)`, `f₀(u_z) = -c u_z`,
`m†(u_z, u_x, u_y) = u_x u_y`, `m†` does not depend on `x = u_z`, so along any solution of the 4D
augmented system `\label{eq:l63_4db}`, `d/dt (m(t) - u_x(t) u_y(t)) = 0`, hence
`m(t) - u_x(t) u_y(t)` is constant. -/
theorem l63_example2_conservation (a b : ℝ) {ux uy uz m : ℝ → ℝ}
    (hux : ∀ t, HasDerivAt ux (a * (uy t - ux t)) t)
    (huy : ∀ t, HasDerivAt uy (b * ux t - uy t - ux t * uz t) t)
    (hm : ∀ t, HasDerivAt m (ux t * (b * ux t - uy t - ux t * uz t) +
      uy t * (a * (uy t - ux t))) t) :
    ∀ t : ℝ, m t - ux t * uy t = m 0 - ux 0 * uy 0 := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ m s - ux s * uy s) 0 t := fun t ↦ by
    have hprod := (hux t).mul (huy t)
    have h1 := (hm t).sub hprod
    have h0 : ux t * (b * ux t - uy t - ux t * uz t) + uy t * (a * (uy t - ux t)) -
        (a * (uy t - ux t) * uy t + ux t * (b * ux t - uy t - ux t * uz t)) = 0 := by ring
    rwa [h0] at h1
  intro t
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

end InvariantManifold

section TwoLayerApproximation

private def prodToSum (dx dy : ℕ) :
    LinearEquiv (RingHom.id ℝ)
      (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
      (EuclideanSpace ℝ (Fin (dx + dy))) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  invFun v := (WithLp.toLp 2 fun i ↦ v.ofLp (Fin.castAdd dy i),
               WithLp.toLp 2 fun j ↦ v.ofLp (Fin.natAdd dx j))
  map_add' p q := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c p := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Fin.append_left, Fin.append_right]
  left_inv p := by
    ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv v := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Fin.append_left, Fin.append_right]

private lemma prodToSum_continuous (dx dy : ℕ) : Continuous (prodToSum dx dy) :=
  (prodToSum dx dy).toLinearMap.toContinuousLinearMap.continuous

/-- **Vector-valued Cybenko/Hornik compact uniform approximation with surjective output matrix**
(Section 8.3 (Appendix), `\label{eq:ghapprox}` and full-rank remark):
for any bounded non-constant `C¹` activation `σ₀ : ℝ → ℝ`, any compact set `K ⊆ ℝ^{dx} × ℝ^{dy}`,
any continuous vector field `F : ℝ^{dx} × ℝ^{dy} → ℝ^k`, and any `η > 0`, there exist a width
`N ≥ 1` and parameters `C ∈ ℝ^{k × N}`, `B ∈ ℝ^{N × dx}`, `A ∈ ℝ^{N × dy}`, `c ∈ ℝ^N` such that:
1. `C.toEuclideanLin : ℝ^N → ℝ^k` is surjective (full row rank), and
2. `‖F(x, y) - C σ(B x + A y + c)‖ ≤ η` for all `(x, y) ∈ K`. -/
theorem exists_surjective_twoLayerNN_approx {dx dy k : ℕ}
    {σ₀ : ℝ → ℝ} (hσ_cd : ContDiff ℝ 1 σ₀) (hσ_bdd : ∃ M : ℝ, ∀ t : ℝ, |σ₀ t| ≤ M)
    (hσ_nc : ∃ t₁ t₂ : ℝ, σ₀ t₁ ≠ σ₀ t₂)
    {K : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))} (hK : IsCompact K)
    {F : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin k)}
    (hF : Continuous F) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (C : Matrix (Fin k) (Fin N) ℝ)
      (B : Matrix (Fin N) (Fin dx) ℝ) (A : Matrix (Fin N) (Fin dy) ℝ)
      (c : EuclideanSpace ℝ (Fin N)),
      0 < N ∧ Function.Surjective C.toEuclideanLin ∧
      ∀ p ∈ K,
        ‖F p - C.toEuclideanLin (entrywiseActivation σ₀
          (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))‖ ≤ η := by
  obtain ⟨M, hM⟩ := hσ_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (σ₀ 0)).trans (hM 0)
  let e := prodToSum dx dy
  let K' : Set (EuclideanSpace ℝ (Fin (dx + dy))) := (⇑e) '' K
  have hK' : IsCompact K' := hK.image (prodToSum_continuous dx dy)
  have hη_comp : 0 < η / (2 * Real.sqrt ((k : ℝ) + 1)) := by positivity
  have hcomp_approx : ∀ i : Fin k, ∃ (Ni : ℕ) (Pi : ShallowNetwork.Params (dx + dy) Ni),
      ∀ z ∈ K', |ShallowNetwork.eval σ₀ Pi z - (F (e.symm z)).ofLp i| <
        η / (2 * Real.sqrt ((k : ℝ) + 1)) := fun i ↦ by
    have hψ_cd : ContDiff ℝ (0 : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (dx + dy)) ↦
        (F (e.symm z)).ofLp i) :=
      contDiff_zero.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hF.comp e.symm.toLinearMap.toContinuousLinearMap.continuous))
    have hσ0 : ContDiff ℝ (0 : ℕ∞) σ₀ := hσ_cd.of_le (by simp)
    obtain ⟨Ni, Pi, hPi⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt (k := 0)
      hσ0 ⟨M, hM⟩ hσ_nc hK' hψ_cd hη_comp
    refine ⟨Ni, Pi, fun z hz ↦ ?_⟩
    have h0 := hPi 0 le_rfl z hz
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  choose Nw Pw hPw using hcomp_approx
  let ι := (Σ i : Fin k, Fin (Nw i)) ⊕ Fin (k + 1)
  let N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := by
    dsimp [N, ι]
    simp [Fintype.card_sum, Fintype.card_fin]
  let eqv : ι ≃ Fin N := Fintype.equivFin ι
  let τ : ℝ := η / (2 * (M + 1) * Real.sqrt ((k : ℝ) + 1))
  have hτ_pos : 0 < τ := by positivity
  let C : Matrix (Fin k) (Fin N) ℝ := Matrix.of fun i j ↦
    match eqv.symm j with
    | Sum.inl ⟨i', r⟩ => if _h : i = i' then (Pw i').weights r else 0
    | Sum.inr r => if r.val = i.val then τ else 0
  let B : Matrix (Fin N) (Fin dx) ℝ := Matrix.of fun j l ↦
    match eqv.symm j with
    | Sum.inl ⟨i', r⟩ => ((Pw i').dirs r).ofLp (Fin.castAdd dy l)
    | Sum.inr _ => 0
  let A : Matrix (Fin N) (Fin dy) ℝ := Matrix.of fun j l ↦
    match eqv.symm j with
    | Sum.inl ⟨i', r⟩ => ((Pw i').dirs r).ofLp (Fin.natAdd dx l)
    | Sum.inr _ => 0
  let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦
    match eqv.symm j with
    | Sum.inl ⟨i', r⟩ => (Pw i').biases r
    | Sum.inr _ => 0
  refine ⟨N, C, B, A, c, hN_pos, ?_, ?_⟩
  · intro v
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦
      match eqv.symm j with
      | Sum.inl _ => 0
      | Sum.inr r => if h : r.val < k then τ⁻¹ * v.ofLp ⟨r.val, h⟩ else 0
    refine ⟨u, ?_⟩
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    have hleft :
        ∑ s : Σ i' : Fin k, Fin (Nw i'),
          C i (eqv (Sum.inl s)) * u.ofLp (eqv (Sum.inl s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [u]
    have hright :
        ∑ r : Fin (k + 1), C i (eqv (Sum.inr r)) * u.ofLp (eqv (Sum.inr r)) = v.ofLp i := by
      let r₀ : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      rw [Finset.sum_eq_single r₀]
      · simp [C, u, r₀, i.isLt, mul_inv_cancel_left₀ hτ_pos.ne']
      · intro r _ hr
        have hne : r.val ≠ i.val := fun heq ↦ hr (Fin.ext heq)
        simp [C, hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    rw [hleft, zero_add, hright]
  · intro p hp
    have hcoord (i : Fin k) :
        (C.toEuclideanLin (entrywiseActivation σ₀
          (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))).ofLp i =
        ShallowNetwork.eval σ₀ (Pw i) (e p) + τ * σ₀ 0 := by
      have hpre_inl (i' : Fin k) (r : Fin (Nw i')) :
          (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c).ofLp (eqv (Sum.inl ⟨i', r⟩)) =
            ⟪(Pw i').dirs r, e p⟫_ℝ + (Pw i').biases r := by
        simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, B, A, c, Matrix.of_apply, Equiv.symm_apply_apply]
        congr 1
        rw [PiLp.inner_apply, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [e, prodToSum, Fin.append_left, mul_comm]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [e, prodToSum, Fin.append_right, mul_comm]
      have hpre_inr (r : Fin (k + 1)) :
          (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c).ofLp (eqv (Sum.inr r)) = 0 := by
        simp [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, B, A, c]
      have hleft :
          ∑ s : Σ i' : Fin k, Fin (Nw i'),
            C i (eqv (Sum.inl s)) *
              (entrywiseActivation σ₀ (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c)).ofLp
                (eqv (Sum.inl s)) =
          ShallowNetwork.eval σ₀ (Pw i) (e p) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · rw [ShallowNetwork.eval_def]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [entrywiseActivation_apply, hpre_inl i r, ShallowNetwork.ridgeAtom_def]
          simp [C]
        · intro i' _ hne
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [C, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hright :
          ∑ r : Fin (k + 1),
            C i (eqv (Sum.inr r)) *
              (entrywiseActivation σ₀ (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c)).ofLp
                (eqv (Sum.inr r)) = τ * σ₀ 0 := by
        let r₀ : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rw [Finset.sum_eq_single r₀]
        · rw [entrywiseActivation_apply, hpre_inr r₀]
          simp [C, r₀]
        · intro r _ hr
          have hne : r.val ≠ i.val := fun heq ↦ hr (Fin.ext heq)
          simp [C, hne]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      have hsum :
          (C.toEuclideanLin (entrywiseActivation σ₀
            (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))).ofLp i =
          ∑ x : ι,
            C i (eqv x) *
              (entrywiseActivation σ₀
                (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c)).ofLp (eqv x) := by
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          ofLp_toLp] using
          (Equiv.sum_comp eqv fun j ↦
            C i j *
              (entrywiseActivation σ₀
                (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c)).ofLp j).symm
      rw [hsum, Fintype.sum_sum_type, hleft, hright]
    have hcomp_err (i : Fin k) :
        |(F p).ofLp i - (C.toEuclideanLin (entrywiseActivation σ₀
          (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))).ofLp i| ≤
        η / Real.sqrt ((k : ℝ) + 1) := by
      rw [hcoord i]
      have h1 : |ShallowNetwork.eval σ₀ (Pw i) (e p) - (F p).ofLp i| <
          η / (2 * Real.sqrt ((k : ℝ) + 1)) := by
        have := hPw i (e p) ⟨p, hp, rfl⟩
        simpa [e.symm_apply_apply] using this
      have h2 : |τ * σ₀ 0| ≤ η / (2 * Real.sqrt ((k : ℝ) + 1)) := by
        rw [abs_mul, abs_of_pos hτ_pos]
        have hM1 : |σ₀ 0| ≤ M + 1 := (hM 0).trans (by linarith)
        have hpos : (0 : ℝ) < M + 1 := by linarith
        calc
          τ * |σ₀ 0| ≤ τ * (M + 1) := mul_le_mul_of_nonneg_left hM1 hτ_pos.le
          _ = η / (2 * Real.sqrt ((k : ℝ) + 1)) := by
            dsimp [τ]; field_simp
      have hsplit : (F p).ofLp i - (ShallowNetwork.eval σ₀ (Pw i) (e p) + τ * σ₀ 0) =
          -((ShallowNetwork.eval σ₀ (Pw i) (e p) - (F p).ofLp i) + τ * σ₀ 0) := by ring
      rw [hsplit, abs_neg]
      calc
        |(ShallowNetwork.eval σ₀ (Pw i) (e p) - (F p).ofLp i) + τ * σ₀ 0|
            ≤ |ShallowNetwork.eval σ₀ (Pw i) (e p) - (F p).ofLp i| + |τ * σ₀ 0| := abs_add_le _ _
        _ ≤ η / (2 * Real.sqrt ((k : ℝ) + 1)) + η / (2 * Real.sqrt ((k : ℝ) + 1)) := by linarith
        _ = η / Real.sqrt ((k : ℝ) + 1) := by ring
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin k, ‖(F p - C.toEuclideanLin (entrywiseActivation σ₀
        (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))).ofLp i‖ ^ 2 ≤ η ^ 2 := by
      calc
        ∑ i : Fin k, ‖(F p - C.toEuclideanLin (entrywiseActivation σ₀
            (B.toEuclideanLin p.1 + A.toEuclideanLin p.2 + c))).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin k, (η / Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_err i) 2
        _ = (k : ℝ) * (η / Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℝ) / ((k : ℝ) + 1)) * η ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ 1 * η ^ 2 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
        _ = η ^ 2 := one_mul _
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hη.le)

end TwoLayerApproximation

end Papers.arxiv_2107_06658
