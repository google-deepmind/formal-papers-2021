module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youhei Akimoto, "Saddle Point Optimization
   with Approximate Minimization Oracle", arXiv:2103.15985 (v2),
   https://arxiv.org/abs/2103.15985, DOI: https://doi.org/10.1145/3449639.3459266. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15985.Defs
public import Papers.arxiv_2103_15985.Discussion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Real.Sqrt

/-!
# Counterexamples and Sharpness Results

This module formalizes counterexamples on canonical Euclidean carriers refuting the literal
statements of several results in Youhei Akimoto, *Saddle Point Optimization with Approximate
Minimization Oracle* (`arXiv:2103.15985v2`), together with a sharpness theorem for the repaired
contraction rate. All proofs use only standard Lean axioms. See `README.md`
(Formalization Notes) for discussion and the corresponding repaired statements.

- `counterexample_thm_glc_literal`: refutes literal Theorem 4.1 (`gecco.tex:401-438`), exhibiting a
  globally strongly convex–concave quadratic saddle problem (`δ = 0`, `\bar{σ} = 2`) and valid
  global oracles (`ε_x = ε_y = 1/4`, `η = 3/10 < 24/79`) whose iterates diverge at rate `89/80`.
- `counterexample_thm_llc_literal`: refutes literal Theorem 4.2 (`gecco.tex:447-469`) for all local
  radii and all neighborhoods of the saddle point, with oracle outputs remaining strictly inside
  the oracle balls.
- `counterexample_nonsquared_oracle_literal`: shows that omitting the `\sqrt{1 + \bar{σ}^2}`
  cross-term independently breaks the literal bound even under the stronger unsquared oracle
  contraction condition.
- `sharpness_repaired_rate`: proves that the repaired local contraction bound
  `rateBound η s (repairedLocalErr s εBar)` is attained with exact equality for every `s ≥ 0`,
  `εBar ≥ 0`, and `η ∈ (0, 1]`.
- `counterexample_eq_optimal_gammaStar`: refutes literal Equation (17) (`gecco.tex:484`) for
  `\bar{γ}^*`.
- `counterexample_optimalEta_limit_sigma_zero`: shows `0 < \bar{σ}` is necessary for
  `\eta^* \downarrow 0` as `\bar{ε} \uparrow 1` (`gecco.tex:487`).
- `counterexample_two_step_formula`: refutes the literal two-step coordinate recurrence in
  Section 4.3 (`gecco.tex:498`).
- `counterexample_subopt_approx_lower_bound`: refutes `(1 - 2 \bar{ε}) G(x, y) ≤ F(x, y)` in
  Section 5.1 (`gecco.tex:555`) on a 2D strongly convex–concave quadratic saddle problem.
-/

namespace Papers.arxiv_2103_15985

open Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology

public section

/-- The literal expression for the optimal convergence rate `\bar{γ}^*` printed in Equation (17)
(`gecco.tex:484`). -/
noncomputable def paperGammaStar (σ ε : ℝ) : ℝ :=
  (σ * (1 + σ ^ 2) + (ε + ε ^ 2 * σ) * Real.sqrt (1 - ε ^ 2 + σ ^ 2)) /
    ((1 + σ ^ 2) * Real.sqrt (1 - ε ^ 2 + σ ^ 2))

lemma paperGammaStar_def (σ ε : ℝ) :
    paperGammaStar σ ε =
      (σ * (1 + σ ^ 2) + (ε + ε ^ 2 * σ) * Real.sqrt (1 - ε ^ 2 + σ ^ 2)) /
        ((1 + σ ^ 2) * Real.sqrt (1 - ε ^ 2 + σ ^ 2)) := by rfl

/-! ### Private Auxiliary Constructions: Oracles and 1D/2D Quadratic Saddle Problems -/

private lemma isUniqueMinOn_unique {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin ℓ))} {z1 z2 : EuclideanSpace ℝ (Fin ℓ)}
    (h1 : IsUniqueMinOn g s z1) (h2 : IsUniqueMinOn g s z2) : z1 = z2 := by
  by_contra hne
  have hlt1 : g z1 < g z2 := h1.2 z2 h2.1 (Ne.symm hne)
  have hlt2 : g z2 < g z1 := h2.2 z1 h1.1 hne
  linarith

private noncomputable def signedOracle {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c : ℝ)
    (r : WithTop ℝ) (g : EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (z : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin ℓ) :=
  @dite _ (∃ zStar, IsUniqueMinOn g (matrixBall A z r) zStar) (Classical.propDecidable _)
    (fun h => h.choose + c • (z - h.choose))
    (fun _ => z)

private lemma signedOracle_apply_of_uniqueMin {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {c : ℝ} {r : WithTop ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {z zStar : EuclideanSpace ℝ (Fin ℓ)}
    (hz : IsUniqueMinOn g (matrixBall A z r) zStar) :
    signedOracle A c r g z = zStar + c • (z - zStar) := by
  have hex : ∃ w, IsUniqueMinOn g (matrixBall A z r) w := ⟨zStar, hz⟩
  rw [signedOracle, dite_eq_left (h := Classical.propDecidable _) hex]
  have heq : hex.choose = zStar := isUniqueMinOn_unique hex.choose_spec hz
  rw [heq]

private lemma matrixNormSq_smul {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNormSq A (c • v) = c ^ 2 * matrixNormSq A v := by
  simp only [matrixNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

private lemma signedOracle_isApproxMinOracle_of_sq_eq {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c ε : ℝ) (r : WithTop ℝ) (hc : c ^ 2 = ε) :
    IsApproxMinOracle A ε r (signedOracle A c r) := by
  intro g z zStar hz
  rw [signedOracle_apply_of_uniqueMin hz, add_sub_cancel_left, matrixNormSq_smul, hc]

private lemma signedOracle_isApproxMinOracle_of_posSemidef {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c ε : ℝ) (r : WithTop ℝ)
    (hA : ∀ v, 0 ≤ matrixNormSq A v) (hc : c ^ 2 ≤ ε) :
    IsApproxMinOracle A ε r (signedOracle A c r) := by
  intro g z zStar hz
  rw [signedOracle_apply_of_uniqueMin hz, add_sub_cancel_left, matrixNormSq_smul]
  exact mul_le_mul_of_nonneg_right hc (hA (z - zStar))

private lemma signedOracle_nonsquared {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c ε : ℝ)
    (r : WithTop ℝ) (hc : |c| ≤ ε) :
    ∀ g z zStar, IsUniqueMinOn g (matrixBall A z r) zStar →
      matrixNorm A (signedOracle A c r g z - zStar) ≤ ε * matrixNorm A (z - zStar) := by
  intro g z zStar hz
  rw [signedOracle_apply_of_uniqueMin hz, add_sub_cancel_left, matrixNorm_def, matrixNorm_def,
    matrixNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

/-! #### 1D Quadratic Saddle Function `f_s(x, y) = x₀²/2 + s x₀ y₀ - y₀²/2` -/

private noncomputable def quad1D (s : ℝ) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun p => (p.1.ofLp 0) ^ 2 / 2 + s * p.1.ofLp 0 * p.2.ofLp 0 - (p.2.ofLp 0) ^ 2 / 2

private lemma hasFDerivAt_proj1D (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => (z.ofLp 0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma hasFDerivAt_quad1D_x (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x' => quad1D s (x', y))
      ((x.ofLp 0 + s * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  have hp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) => (x'.ofLp 0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := hasFDerivAt_proj1D x
  have h1 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) => (x'.ofLp 0) ^ 2 / 2)
      ((x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have h1' := (hp.pow 2).const_mul (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) • (((2 : ℕ) • (x.ofLp 0 : ℝ) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
        (x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v
      simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [hder] at h1'
    exact h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => by ring)
  have h2 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) => s * x'.ofLp 0 * y.ofLp 0)
      ((s * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (hp.const_mul (s * y.ofLp 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' => by ring)
  have h3 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) => (y.ofLp 0) ^ 2 / 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    hasFDerivAt_const _ _
  have hsum := (h1.add h2).sub h3
  have hder : (x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) +
      (s * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) -
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      (x.ofLp 0 + s * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  rw [hder] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' => by simp only [quad1D, Pi.add_apply, Pi.sub_apply])

private lemma hasFDerivAt_quad1D_y (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y' => quad1D s (x, y'))
      ((s * x.ofLp 0 - y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := by
  have hp : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) => (y'.ofLp 0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := hasFDerivAt_proj1D y
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) => (x.ofLp 0) ^ 2 / 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) => s * x.ofLp 0 * y'.ofLp 0)
      ((s * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y :=
    (hp.const_mul (s * x.ofLp 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' => by ring)
  have h3 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) => (y'.ofLp 0) ^ 2 / 2)
      ((y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := by
    have h3' := (hp.pow 2).const_mul (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) • (((2 : ℕ) • (y.ofLp 0 : ℝ) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
        (y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v
      simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [hder] at h3'
    exact h3'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => by ring)
  have hsum := (h1.add h2).sub h3
  have hder : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) +
      (s * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) -
      (y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) =
      (s * x.ofLp 0 - y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  rw [hder] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y' => by simp only [quad1D, Pi.add_apply, Pi.sub_apply])

private lemma gradX_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    gradX (quad1D s) (x, y) = x + s • y := by
  ext i
  fin_cases i
  rw [gradX_ofLp, (hasFDerivAt_quad1D_x s x y).fderiv]
  simp [PiLp.proj_apply]

private lemma gradY_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    gradY (quad1D s) (x, y) = s • x - y := by
  ext i
  fin_cases i
  rw [gradY_ofLp, (hasFDerivAt_quad1D_y s x y).fderiv]
  simp [PiLp.proj_apply]

private lemma hessXX_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    hessXX (quad1D s) (x, y) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  rw [hessXX_apply]
  have hf : (fun x' => gradX (quad1D s) (x', y)) = fun x' => x' + s • y := by
    funext x'; exact gradX_quad1D s x' y
  rw [hf]
  have hd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) => x' + s • y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
    (hasFDerivAt_id x).add_const (s • y)
  rw [hd.fderiv]
  simp

private lemma hessXY_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    hessXY (quad1D s) (x, y) = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  rw [hessXY_apply]
  have hf : (fun y' => gradX (quad1D s) (x, y')) = fun y' => x + s • y' := by
    funext y'; exact gradX_quad1D s x y'
  rw [hf]
  have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) => x + s • y')
      (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
    ((hasFDerivAt_id y).const_smul s).const_add x
  rw [hd.fderiv]
  simp

private lemma hessYX_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    hessYX (quad1D s) (x, y) = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  rw [hessYX_apply]
  have hf : (fun x' => gradY (quad1D s) (x', y)) = fun x' => s • x' - y := by
    funext x'; exact gradY_quad1D s x' y
  rw [hf]
  have hd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) => s • x' - y)
      (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
    ((hasFDerivAt_id x).const_smul s).sub_const y
  rw [hd.fderiv]
  simp

private lemma hessYY_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    hessYY (quad1D s) (x, y) = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  rw [hessYY_apply]
  have hf : (fun y' => gradY (quad1D s) (x, y')) = fun y' => s • x - y' := by
    funext y'; exact gradY_quad1D s x y'
  rw [hf]
  have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) => s • x - y')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
    (hasFDerivAt_id y).const_sub (s • x)
  rw [hd.fderiv]
  simp

private lemma schurGXX_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    schurGXX (quad1D s) x y = (1 + s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [schurGXX_def, hessXX_quad1D, hessXY_quad1D, hessYY_quad1D, hessYX_quad1D]
  ext i j
  fin_cases i; fin_cases j
  simp only [neg_neg, inv_one, mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.ext_iff, Fin.val_zero, smul_eq_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte]
  ring

private lemma schurGYY_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    schurGYY (quad1D s) x y = (1 + s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [schurGYY_def, hessXX_quad1D, hessXY_quad1D, hessYY_quad1D, hessYX_quad1D]
  ext i j
  fin_cases i; fin_cases j
  simp only [neg_neg, inv_one, mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.ext_iff, Fin.val_zero, smul_eq_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte]
  ring

private lemma cfc_sqrt_smul_one_fin1 {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have ha : 0 ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hc)
  have hb : 0 ≤ Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c))
  rw [CFC.sqrt_eq_iff _ _ ha hb]
  rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hc]

private lemma inv_smul_one_fin1 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

private lemma interactionMatrix_quad1D (s : ℝ) :
    interactionMatrix (quad1D s) 0 0 = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [interactionMatrix_def, schurGXX_quad1D, schurGYY_quad1D, hessXX_quad1D, hessXY_quad1D]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [cfc_sqrt_smul_one_fin1 hpos.le, inv_one, mul_one]
  rw [inv_smul_one_fin1 (Real.sqrt_pos.mpr hpos).ne']
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one]
  congr 1
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma norm_one_matrix_fin1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [Matrix.l2_opNorm_def]
  have h1 : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    simp
  rw [h1, ContinuousLinearMap.norm_id]

private lemma barSigma_quad1D {s : ℝ} (hs : 0 ≤ s) :
    barSigma (quad1D s) 0 0 = s := by
  rw [barSigma_def, interactionMatrix_quad1D, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    norm_one_matrix_fin1, mul_one]

private lemma contDiff_quad1D (s : ℝ) : ContDiff ℝ 2 (quad1D s) := by
  have hx : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1.ofLp 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_fst
  have hy : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.2.ofLp 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_snd
  exact (((hx.pow 2).div_const 2).add ((contDiff_const.mul hx).mul hy)).sub
    ((hy.pow 2).div_const 2)

private lemma norm_sq_fin1 (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sq_sqrt (sq_nonneg _)]

private lemma isStrongConvexConcave_quad1D (s : ℝ) :
    IsStrongConvexConcave 1 (quad1D s) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro y _
    refine ⟨convex_univ, ?_⟩
    intro x1 _ x2 _ a b ha hb hab
    have hnorm : ‖x1 - x2‖ ^ 2 = (x1.ofLp 0 - x2.ofLp 0) ^ 2 := norm_sq_fin1 (x1 - x2)
    simp only [quad1D, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hnorm]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (x1.ofLp 0 - x2.ofLp 0)]
  · intro x _
    refine ⟨convex_univ, ?_⟩
    intro y1 _ y2 _ a b ha hb hab
    have hnorm : ‖y1 - y2‖ ^ 2 = (y1.ofLp 0 - y2.ofLp 0) ^ 2 := norm_sq_fin1 (y1 - y2)
    simp only [quad1D, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hnorm]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (y1.ofLp 0 - y2.ofLp 0)]

private lemma isGlobalSaddlePoint_quad1D (s : ℝ) :
    IsGlobalSaddlePoint (quad1D s) 0 0 := by
  intro x _ y _
  simp only [Function.curry_apply, quad1D, WithLp.ofLp_zero, Pi.zero_apply]
  nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (y.ofLp 0)]

private lemma inGlobalClassF_quad1D (s : ℝ) :
    InGlobalClassF 0 (quad1D s) 0 0 := by
  refine ⟨le_refl 0, by norm_num, contDiff_quad1D s, ⟨1, isStrongConvexConcave_quad1D s⟩,
    isGlobalSaddlePoint_quad1D s, ?_, ?_⟩
  · intro x y
    have hd : deltaXY (quad1D s) 0 0 x y = 0 := by
      rw [deltaXY_def, hessXX_quad1D, hessXY_quad1D, hessXX_quad1D, hessXY_quad1D, sub_self]
    simp [hd]
  · intro x y
    have hd : deltaYX (quad1D s) 0 0 x y = 0 := by
      rw [deltaYX_def, hessYY_quad1D, hessYX_quad1D, hessYY_quad1D, hessYX_quad1D, sub_self]
    simp [hd]

private lemma matrixNormSq_smul_one_fin1 (a : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    matrixNormSq (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z = a * (z.ofLp 0) ^ 2 := by
  rw [matrixNormSq_def]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

private lemma approxSuboptError_quad1D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    approxSuboptError (quad1D s) 0 0 x y =
      ((1 + s ^ 2) / 2) * ((x.ofLp 0) ^ 2 + (y.ofLp 0) ^ 2) := by
  rw [approxSuboptError_def, schurGXX_quad1D, schurGYY_quad1D, sub_zero, sub_zero,
    matrixNormSq_smul_one_fin1, matrixNormSq_smul_one_fin1]
  ring

private lemma isUniqueMinOn_quad1D_x (s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hmem : (-s) • y ∈ S) :
    IsUniqueMinOn (fun x' => quad1D s (x', y)) S ((-s) • y) := by
  refine ⟨hmem, ?_⟩
  intro x' _ hne
  have hne0 : x'.ofLp 0 ≠ (-s) * y.ofLp 0 := by
    intro h
    apply hne
    ext i
    fin_cases i
    simpa using h
  have hne1 : x'.ofLp 0 + s * y.ofLp 0 ≠ 0 := by
    intro h
    apply hne0
    linarith
  have hpos : 0 < (x'.ofLp 0 + s * y.ofLp 0) ^ 2 := sq_pos_of_ne_zero hne1
  simp only [quad1D, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma isUniqueMinOn_quad1D_y (s : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hmem : s • x ∈ S) :
    IsUniqueMinOn (fun y' => -quad1D s (x, y')) S (s • x) := by
  refine ⟨hmem, ?_⟩
  intro y' _ hne
  have hne0 : y'.ofLp 0 ≠ s * x.ofLp 0 := by
    intro h
    apply hne
    ext i
    fin_cases i
    simpa using h
  have hne1 : y'.ofLp 0 - s * x.ofLp 0 ≠ 0 := sub_ne_zero.mpr hne0
  have hpos : 0 < (y'.ofLp 0 - s * x.ofLp 0) ^ 2 := sq_pos_of_ne_zero hne1
  simp only [quad1D, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma signedOracle_step_quad1D (s cx cy η : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    let Mx := signedOracle (schurGXX (quad1D s) 0 0) cx ⊤
    let My := signedOracle (schurGYY (quad1D s) 0 0) cy ⊤
    (oracleStep Mx My η (quad1D s) (x, y)).1.ofLp 0 =
      ((1 - η + η * cx) * x.ofLp 0 - η * (1 - cx) * s * y.ofLp 0) ∧
    (oracleStep Mx My η (quad1D s) (x, y)).2.ofLp 0 =
      (η * (1 - cy) * s * x.ofLp 0 + (1 - η + η * cy) * y.ofLp 0) := by
  intro Mx My
  have hmx : Mx (fun x' => quad1D s (x', y)) x = (-s) • y + cx • (x - (-s) • y) :=
    signedOracle_apply_of_uniqueMin (isUniqueMinOn_quad1D_x s y (by simp))
  have hmy : My (fun y' => -quad1D s (x, y')) y = s • x + cy • (y - s • x) :=
    signedOracle_apply_of_uniqueMin (isUniqueMinOn_quad1D_y s x (by simp))
  constructor
  · simp only [oracleStep_fst, hmx, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [oracleStep_snd, hmy, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### 1. Counterexample to Literal Theorem 4.1 (`gecco.tex:401-438`) -/

private lemma glc_counterexample_params :
    let η : ℝ := 3 / 10
    let ε : ℝ := 1 / 4
    η < etaThreshold 2 ε ∧ rateBound η 2 ε < 1 := by
  intro η ε
  constructor
  · rw [etaThreshold_def]
    norm_num [η, ε]
  · rw [rateBound_def]
    have hsq : Real.sqrt ((1 - (3 / 10 : ℝ)) ^ 2 + (3 / 10 : ℝ) ^ 2 * 2 ^ 2) < 37 / 40 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp only [η, ε]
    linarith

/-- Counterexample to literal Theorem 4.1 (`gecco.tex:401-438`): on the globally strongly
convex–concave quadratic `f(x, y) = x₀²/2 + 2 x₀ y₀ - y₀²/2` with `δ = 0`, `ε_x = ε_y = 1/4`,
and `η = 3/10 < 24/79`, all hypotheses of literal Theorem 4.1 hold simultaneously, yet for every
nonzero starting point `(x₀, y₀)` and every `t ≥ 1`,
`\tilde{G}(x_t, y_t) = (89/80)^t \tilde{G}(x₀, y₀)` diverges exponentially to `+∞`. -/
theorem counterexample_thm_glc_literal :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (εx εy η : ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (My : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      InGlobalClassF 0 f 0 0 ∧
      barSigma f 0 0 = 2 ∧
      0 < εx ∧ εx < 1 ∧ 0 < εy ∧ εy < 1 ∧
      IsApproxMinOracle (schurGXX f 0 0) εx ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) εy ⊤ My ∧
      max εx εy < 1 - 0 ∧
      0 < η ∧ η < etaThreshold (barSigma f 0 0) (max εx εy + 0) ∧
      rateBound η (barSigma f 0 0) (max εx εy + 0) < 1 ∧
      ∀ (x0 y0 : EuclideanSpace ℝ (Fin 1)), (x0, y0) ≠ (0, 0) → ∀ t : ℕ, 1 ≤ t →
        approxSuboptError f 0 0
          (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 =
            (89 / 80 : ℝ) ^ t * approxSuboptError f 0 0 x0 y0 ∧
        approxSuboptError f 0 0 x0 y0 <
          approxSuboptError f 0 0
            (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 ∧
        (rateBound η (barSigma f 0 0) (max εx εy + 0)) ^ (2 * t) *
            approxSuboptError f 0 0 x0 y0 <
          approxSuboptError f 0 0
            (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 := by
  let f := quad1D 2
  let ε : ℝ := 1 / 4
  let η : ℝ := 3 / 10
  let Mx := signedOracle (schurGXX f 0 0) (-1 / 2) ⊤
  let My := signedOracle (schurGYY f 0 0) (-1 / 2) ⊤
  have hbar : barSigma f 0 0 = 2 := barSigma_quad1D (by norm_num)
  have hparams := glc_counterexample_params
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin 1),
      approxSuboptError f 0 0
        (oracleStep Mx My η f (x, y)).1 (oracleStep Mx My η f (x, y)).2 =
        (89 / 80 : ℝ) * approxSuboptError f 0 0 x y := by
    intro x y
    obtain ⟨h1, h2⟩ := signedOracle_step_quad1D 2 (-1 / 2) (-1 / 2) η x y
    rw [approxSuboptError_quad1D, approxSuboptError_quad1D, h1, h2]
    dsimp only [η]
    ring
  have hiter : ∀ (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      approxSuboptError f 0 0
        (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 =
        (89 / 80 : ℝ) ^ t * approxSuboptError f 0 0 x0 y0 := by
    intro x0 y0 t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [oracleIter_succ, hstep, ih, pow_succ']
      ring
  refine ⟨f, ε, ε, η, Mx, My, inGlobalClassF_quad1D 2, hbar,
    by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε],
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num [ε]),
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num [ε]),
    by norm_num [ε], by norm_num [η], ?_, ?_, ?_⟩
  · simpa [hbar, ε, η] using hparams.1
  · simpa [hbar, ε, η] using hparams.2
  · intro x0 y0 hne t ht
    have hGpos : 0 < approxSuboptError f 0 0 x0 y0 := by
      rw [approxSuboptError_quad1D]
      have hsq : 0 < (x0.ofLp 0) ^ 2 + (y0.ofLp 0) ^ 2 := by
        by_contra hle
        push Not at hle
        have hx0 : x0.ofLp 0 = 0 := by nlinarith [sq_nonneg (x0.ofLp 0), sq_nonneg (y0.ofLp 0)]
        have hy0 : y0.ofLp 0 = 0 := by nlinarith [sq_nonneg (x0.ofLp 0), sq_nonneg (y0.ofLp 0)]
        apply hne
        ext i <;> fin_cases i
        · simpa using hx0
        · simpa using hy0
      nlinarith
    have hpow : (1 : ℝ) < (89 / 80 : ℝ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
    have hrate_nonneg : 0 ≤ rateBound η (barSigma f 0 0) (max ε ε + 0) := by
      rw [rateBound_def]
      positivity
    have hrate_lt : rateBound η (barSigma f 0 0) (max ε ε + 0) < 1 := by
      simpa [hbar, ε, η] using hparams.2
    have hrate_pow : (rateBound η (barSigma f 0 0) (max ε ε + 0)) ^ (2 * t) ≤ 1 :=
      pow_le_one₀ hrate_nonneg hrate_lt.le
    refine ⟨hiter x0 y0 t, ?_, ?_⟩
    · rw [hiter x0 y0 t]
      nlinarith
    · rw [hiter x0 y0 t]
      nlinarith

/-! ### 2. Counterexample to Literal Theorem 4.2 (`gecco.tex:447-469`) -/

/-- Refutation of literal Theorem 4.2 (`gecco.tex:447-469`): for the same `C²` locally
strongly convex–concave quadratic `f(x, y) = x₀²/2 + 2 x₀ y₀ - y₀²/2` with `ε_x = ε_y = 1/4`
and `η = 3/10`, for every target rate `γ ∈ (rateBound η \bar{σ} \bar{ε}, 1)`, every pair of
radii `r_x ∈ (0, \bar{r}_x)`, `r_y ∈ (0, \bar{r}_y)`, and every neighborhood `U` of `(0, 0)`,
there exists `(x₀, y₀) ∈ U` whose oracle outputs remain strictly inside the oracle balls yet
whose first iterate violates `\tilde{G}(x₁, y₁) ≤ γ² \tilde{G}(x₀, y₀)`. -/
theorem counterexample_thm_llc_literal :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (εx εy η : ℝ)
      (Mx : ℝ → (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (My : ℝ → (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 2 f ∧
      IsLocallyStrongConvexConcave f 0 0 ∧
      IsLocalSaddlePoint f 0 0 ∧
      barSigma f 0 0 = 2 ∧
      0 < εx ∧ εx < 1 ∧ 0 < εy ∧ εy < 1 ∧
      max εx εy < 1 ∧
      0 < η ∧ η < etaThreshold (barSigma f 0 0) (max εx εy) ∧
      rateBound η (barSigma f 0 0) (max εx εy) < 1 ∧
      (∀ r : ℝ, 0 < r → IsApproxMinOracle (schurGXX f 0 0) εx (r : WithTop ℝ) (Mx r)) ∧
      (∀ r : ℝ, 0 < r → IsApproxMinOracle (schurGYY f 0 0) εy (r : WithTop ℝ) (My r)) ∧
      ∀ γ ∈ Set.Ioo (rateBound η (barSigma f 0 0) (max εx εy)) 1,
        ∀ rBarX > 0, ∀ rBarY > 0,
          ∀ rx ∈ Set.Ioo 0 rBarX, ∀ ry ∈ Set.Ioo 0 rBarY,
            ∀ U ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))),
              ∃ x0 y0 : EuclideanSpace ℝ (Fin 1), (x0, y0) ∈ U ∧
                matrixNorm (schurGXX f 0 0)
                  (Mx rx (fun x' => f (x', y0)) x0 - x0) < rx ∧
                matrixNorm (schurGYY f 0 0)
                  (My ry (fun y' => -f (x0, y')) y0 - y0) < ry ∧
                γ ^ 2 * approxSuboptError f 0 0 x0 y0 <
                  approxSuboptError f 0 0
                    (oracleIter (Mx rx) (My ry) η f x0 y0 1).1
                    (oracleIter (Mx rx) (My ry) η f x0 y0 1).2 := by
  let f := quad1D 2
  let ε : ℝ := 1 / 4
  let η : ℝ := 3 / 10
  let Mx : ℝ → _ := fun r => signedOracle (schurGXX f 0 0) (-1 / 2) (r : WithTop ℝ)
  let My : ℝ → _ := fun r => signedOracle (schurGYY f 0 0) (-1 / 2) (r : WithTop ℝ)
  have hbar : barSigma f 0 0 = 2 := barSigma_quad1D (by norm_num)
  have hparams := glc_counterexample_params
  have hlocSCC : IsLocallyStrongConvexConcave f 0 0 :=
    ⟨Set.univ, Set.univ, 1, isOpen_univ, isOpen_univ, convex_univ, convex_univ,
      Set.mem_univ 0, Set.mem_univ 0, isStrongConvexConcave_quad1D 2⟩
  have hlocSP : IsLocalSaddlePoint f 0 0 :=
    ⟨Set.univ, Set.univ, Filter.univ_mem, Filter.univ_mem, isGlobalSaddlePoint_quad1D 2⟩
  refine ⟨f, ε, ε, η, Mx, My, contDiff_quad1D 2, hlocSCC, hlocSP, hbar,
    by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε],
    by norm_num [η], by simpa [hbar, ε, η] using hparams.1,
    by simpa [hbar, ε, η] using hparams.2,
    fun r _ => signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num [ε]),
    fun r _ => signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num [ε]), ?_⟩
  intro γ hγ rBarX _ rBarY _ rx hrx ry hry U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ρ, hρpos, hball⟩
  let α : ℝ := min (ρ / 2) (min rx ry / 10)
  have hαpos : 0 < α := lt_min (by linarith) (div_pos (lt_min hrx.1 hry.1) (by norm_num))
  have hα_lt_ρ : α < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα_rx : 10 * α ≤ rx := by
    have h1 : α ≤ min rx ry / 10 := min_le_right _ _
    have h2 : min rx ry ≤ rx := min_le_left _ _
    linarith
  have hα_ry : 10 * α ≤ ry := by
    have h1 : α ≤ min rx ry / 10 := min_le_right _ _
    have h2 : min rx ry ≤ ry := min_le_right _ _
    linarith
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => α)
  let y0 : EuclideanSpace ℝ (Fin 1) := 0
  have hx0_norm : ‖x0‖ = α := by
    rw [EuclideanSpace.norm_eq]
    simp [x0, Real.sqrt_sq hαpos.le]
  have hmemU : (x0, y0) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, hx0_norm, norm_zero,
      max_eq_left hαpos.le]
    exact hα_lt_ρ
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hnorm_G : ∀ v : EuclideanSpace ℝ (Fin 1),
      matrixNorm (schurGXX f 0 0) v = Real.sqrt 5 * |v.ofLp 0| := by
    intro v
    rw [matrixNorm_def, schurGXX_quad1D, matrixNormSq_smul_one_fin1]
    have h5 : (1 + (2 : ℝ) ^ 2) = 5 := by norm_num
    rw [h5, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have hnorm_GY : ∀ v : EuclideanSpace ℝ (Fin 1),
      matrixNorm (schurGYY f 0 0) v = Real.sqrt 5 * |v.ofLp 0| := by
    intro v
    rw [matrixNorm_def, schurGYY_quad1D, matrixNormSq_smul_one_fin1]
    have h5 : (1 + (2 : ℝ) ^ 2) = 5 := by norm_num
    rw [h5, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have hxHat_mem : (-2 : ℝ) • y0 ∈ matrixBall (schurGXX f 0 0) x0 (rx : WithTop ℝ) := by
    rw [mem_matrixBall_coe_iff, hnorm_G]
    simp only [y0, smul_zero, zero_sub, WithLp.ofLp_neg, Pi.neg_apply, abs_neg, x0,
      abs_of_pos hαpos]
    nlinarith [Real.sqrt_nonneg 5]
  have hyHat_mem : (2 : ℝ) • x0 ∈ matrixBall (schurGYY f 0 0) y0 (ry : WithTop ℝ) := by
    rw [mem_matrixBall_coe_iff, hnorm_GY]
    simp only [y0, sub_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, x0, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hαpos]
    nlinarith [Real.sqrt_nonneg 5]
  have hmx : Mx rx (fun x' => f (x', y0)) x0 = (-1 / 2 : ℝ) • x0 := by
    dsimp only [Mx, f]
    rw [signedOracle_apply_of_uniqueMin (isUniqueMinOn_quad1D_x 2 y0 hxHat_mem)]
    simp [y0]
  have hmy : My ry (fun y' => -f (x0, y')) y0 = (3 : ℝ) • x0 := by
    dsimp only [My, f]
    rw [signedOracle_apply_of_uniqueMin (isUniqueMinOn_quad1D_y 2 x0 hyHat_mem)]
    ext i
    fin_cases i
    simp [y0, x0]
    ring
  refine ⟨x0, y0, hmemU, ?_, ?_, ?_⟩
  · rw [hmx, hnorm_G]
    have hval : ((-1 / 2 : ℝ) • x0 - x0).ofLp 0 = -(3 / 2) * α := by
      simp [x0]; ring
    rw [hval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hαpos]
    nlinarith
  · rw [hmy, hnorm_GY]
    have hval : ((3 : ℝ) • x0 - y0).ofLp 0 = 3 * α := by
      simp [x0, y0]
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hαpos]
    nlinarith
  · have hx1 : (oracleIter (Mx rx) (My ry) η f x0 y0 1).1.ofLp 0 = (11 / 20) * α := by
      simp only [oracleIter_succ, oracleIter_zero, oracleStep_fst, hmx, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x0, η]
      ring
    have hy1 : (oracleIter (Mx rx) (My ry) η f x0 y0 1).2.ofLp 0 = (9 / 10) * α := by
      simp only [oracleIter_succ, oracleIter_zero, oracleStep_snd, hmy, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x0, y0, WithLp.ofLp_zero,
        Pi.zero_apply, η]
      ring
    have hG0 : approxSuboptError f 0 0 x0 y0 = (5 / 2) * α ^ 2 := by
      rw [approxSuboptError_quad1D]
      simp only [x0, y0, WithLp.ofLp_zero, Pi.zero_apply]
      ring
    have hG1 : approxSuboptError f 0 0
        (oracleIter (Mx rx) (My ry) η f x0 y0 1).1
        (oracleIter (Mx rx) (My ry) η f x0 y0 1).2 = (89 / 80) * ((5 / 2) * α ^ 2) := by
      rw [approxSuboptError_quad1D, hx1, hy1]
      ring
    have hγpos : 0 < γ := by
      have hrb : 0 ≤ rateBound η (barSigma f 0 0) (max ε ε) := by
        rw [rateBound_def]; positivity
      linarith [hγ.1]
    have hγsq : γ ^ 2 < 1 := by nlinarith [hγ.2]
    rw [hG0, hG1]
    nlinarith [sq_pos_of_pos hαpos]

/-! ### 3. Independent Failure Without Squared Oracle Error -/

/-- Even if the oracle condition had no square on the `A`-norm, omitting the `\sqrt{1 + \bar{σ}^2}`
cross-term factor in Equation (24) independently breaks literal Theorems 4.1 and 4.2: on
`f(x, y) = x₀²/2 + 10 x₀ y₀ - y₀²/2` with `ε = 1/2` and `η = 99/10000 < 4/403`, deterministic
oracles satisfying the stronger unsquared bound `‖M(g, z) - z*‖_A ≤ ε ‖z - z*‖_A` strictly
increase `\tilde{G}` at `(x₀, y₀) = (1, 0)`. -/
theorem counterexample_nonsquared_oracle_literal :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (ε η : ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (My : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x0 y0 : EuclideanSpace ℝ (Fin 1)),
      InGlobalClassF 0 f 0 0 ∧
      barSigma f 0 0 = 10 ∧
      ε = 1 / 2 ∧
      0 < η ∧ η < etaThreshold (barSigma f 0 0) ε ∧
      rateBound η (barSigma f 0 0) ε < 1 ∧
      (∀ g z zStar, IsUniqueMinOn g (matrixBall (schurGXX f 0 0) z ⊤) zStar →
        matrixNorm (schurGXX f 0 0) (Mx g z - zStar) ≤
          ε * matrixNorm (schurGXX f 0 0) (z - zStar)) ∧
      (∀ g z zStar, IsUniqueMinOn g (matrixBall (schurGYY f 0 0) z ⊤) zStar →
        matrixNorm (schurGYY f 0 0) (My g z - zStar) ≤
          ε * matrixNorm (schurGYY f 0 0) (z - zStar)) ∧
      IsApproxMinOracle (schurGXX f 0 0) ε ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) ε ⊤ My ∧
      (rateBound η (barSigma f 0 0) ε) ^ 2 * approxSuboptError f 0 0 x0 y0 <
        approxSuboptError f 0 0 x0 y0 ∧
      approxSuboptError f 0 0 x0 y0 <
        approxSuboptError f 0 0
          (oracleStep Mx My η f (x0, y0)).1 (oracleStep Mx My η f (x0, y0)).2 := by
  let f := quad1D 10
  let ε : ℝ := 1 / 2
  let η : ℝ := 99 / 10000
  let Mx := signedOracle (schurGXX f 0 0) (1 / 2) ⊤
  let My := signedOracle (schurGYY f 0 0) (-1 / 2) ⊤
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let y0 : EuclideanSpace ℝ (Fin 1) := 0
  have hbar : barSigma f 0 0 = 10 := barSigma_quad1D (by norm_num)
  have heta : η < etaThreshold 10 ε := by
    rw [etaThreshold_def]
    norm_num [η, ε]
  have hrate : rateBound η 10 ε < 1 := by
    rw [rateBound_def]
    have hsq : Real.sqrt ((1 - (99 / 10000 : ℝ)) ^ 2 + (99 / 10000 : ℝ) ^ 2 * 10 ^ 2) <
        19901 / 20000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp only [η, ε]
    linarith
  have hposX : ∀ v, 0 ≤ matrixNormSq (schurGXX f 0 0) v := by
    intro v; rw [schurGXX_quad1D, matrixNormSq_smul_one_fin1]; positivity
  have hposY : ∀ v, 0 ≤ matrixNormSq (schurGYY f 0 0) v := by
    intro v; rw [schurGYY_quad1D, matrixNormSq_smul_one_fin1]; positivity
  have hG0 : approxSuboptError f 0 0 x0 y0 = 101 / 2 := by
    rw [approxSuboptError_quad1D]
    simp [x0, y0]
    norm_num
  have hG1 : approxSuboptError f 0 0
      (oracleStep Mx My η f (x0, y0)).1 (oracleStep Mx My η f (x0, y0)).2 =
      (101 / 2) * (404870701 / 400000000) := by
    obtain ⟨h1, h2⟩ := signedOracle_step_quad1D 10 (1 / 2) (-1 / 2) η x0 y0
    rw [approxSuboptError_quad1D, h1, h2]
    simp only [x0, y0, WithLp.ofLp_zero, Pi.zero_apply, η]
    norm_num
  have hrate_nonneg : 0 ≤ rateBound η (barSigma f 0 0) ε := by
    rw [rateBound_def]; positivity
  refine ⟨f, ε, η, Mx, My, x0, y0, inGlobalClassF_quad1D 10, hbar, rfl, by norm_num [η],
    by simpa [hbar] using heta, by simpa [hbar] using hrate,
    signedOracle_nonsquared _ _ _ _ (by norm_num [ε]),
    signedOracle_nonsquared _ _ _ _ (by norm_num [ε]),
    signedOracle_isApproxMinOracle_of_posSemidef _ _ _ _ hposX (by norm_num [ε]),
    signedOracle_isApproxMinOracle_of_posSemidef _ _ _ _ hposY (by norm_num [ε]), ?_, ?_⟩
  · have hrate_lt : rateBound η (barSigma f 0 0) ε < 1 := by simpa [hbar] using hrate
    rw [hG0]
    nlinarith
  · rw [hG0, hG1]
    norm_num

/-! ### 4. Sharpness of the Repaired Local Contraction Rate -/

/-- Exact sharpness of the repaired local contraction rate: for every `s ≥ 0`, `εBar ≥ 0`,
and `η ∈ (0, 1]`, on `f(x, y) = x₀²/2 + s x₀ y₀ - y₀²/2` there exist valid global oracles
`M_x, M_y` with error `εBar` and a nonzero point `(x₀, y₀)` attaining exact equality
`\tilde{G}(x₁, y₁) = (rateBound η s (repairedLocalErr s εBar))² \tilde{G}(x₀, y₀)`. -/
theorem sharpness_repaired_rate {s εBar η : ℝ}
    (hs : 0 ≤ s) (hε0 : 0 ≤ εBar) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (My : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x0 y0 : EuclideanSpace ℝ (Fin 1)),
      InGlobalClassF 0 f 0 0 ∧
      barSigma f 0 0 = s ∧
      IsApproxMinOracle (schurGXX f 0 0) εBar ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) εBar ⊤ My ∧
      (x0, y0) ≠ (0, 0) ∧
      approxSuboptError f 0 0
        (oracleStep Mx My η f (x0, y0)).1 (oracleStep Mx My η f (x0, y0)).2 =
          (rateBound η s (repairedLocalErr s εBar)) ^ 2 *
            approxSuboptError f 0 0 x0 y0 := by
  let f := quad1D s
  let r : ℝ := Real.sqrt εBar
  let Mx := signedOracle (schurGXX f 0 0) r ⊤
  let My := signedOracle (schurGYY f 0 0) (-r) ⊤
  have hr_sq : r ^ 2 = εBar := Real.sq_sqrt hε0
  have hnr_sq : (-r) ^ 2 = εBar := by rw [neg_sq, hr_sq]
  let A : ℝ := Real.sqrt ((1 - η) ^ 2 + η ^ 2 * s ^ 2)
  let B : ℝ := Real.sqrt (1 + s ^ 2)
  let p1 : ℝ := (1 - η) + η * s ^ 2
  let p2 : ℝ := (1 - 2 * η) * s
  let R : ℝ := A * B
  have hA_sq : A ^ 2 = (1 - η) ^ 2 + η ^ 2 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hR_nonneg : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR_sq : R ^ 2 = p1 ^ 2 + p2 ^ 2 := by
    have h1 : R ^ 2 = A ^ 2 * B ^ 2 := mul_pow A B 2
    rw [h1, hA_sq, hB_sq]
    dsimp only [p1, p2]
    ring
  have hstep_id : ∀ u v : ℝ,
      let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => u)
      let y0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => v)
      ((oracleStep Mx My η f (x0, y0)).1.ofLp 0) ^ 2 +
        ((oracleStep Mx My η f (x0, y0)).2.ofLp 0) ^ 2 =
        (A ^ 2 + (η * r * B) ^ 2) * (u ^ 2 + v ^ 2) +
          2 * (η * r) * (p1 * (u ^ 2 - v ^ 2) + p2 * (2 * u * v)) := by
    intro u v x0 y0
    obtain ⟨h1, h2⟩ := signedOracle_step_quad1D s r (-r) η x0 y0
    rw [h1, h2]
    have hAB : (A ^ 2 + (η * r * B) ^ 2) =
        ((1 - η) ^ 2 + η ^ 2 * s ^ 2) + (η * r) ^ 2 * (1 + s ^ 2) := by
      rw [hA_sq, mul_pow, hB_sq]
    rw [hAB]
    simp only [x0, y0]
    dsimp only [p1, p2]
    ring
  have hchoose : ∃ u v : ℝ, u ^ 2 + v ^ 2 > 0 ∧
      p1 * (u ^ 2 - v ^ 2) + p2 * (2 * u * v) = R * (u ^ 2 + v ^ 2) := by
    by_cases hR0 : R = 0
    · refine ⟨1, 0, by norm_num, ?_⟩
      have hp : p1 ^ 2 + p2 ^ 2 = 0 := by rw [← hR_sq, hR0]; ring
      have hp1 : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
      rw [hR0, hp1]
      ring
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hp1_le : |p1| ≤ R := by
        have hsq : p1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg p2, hR_sq]
        have habs : |p1| ≤ |R| := sq_le_sq.mp hsq
        rwa [abs_of_nonneg hR_nonneg] at habs
      have hRp1 : 0 ≤ R + p1 := by linarith [(abs_le.mp hp1_le).1]
      have hRm1 : 0 ≤ R - p1 := by linarith [(abs_le.mp hp1_le).2]
      let sgn : ℝ := if 0 ≤ p2 then 1 else -1
      let u : ℝ := Real.sqrt (R + p1)
      let v : ℝ := sgn * Real.sqrt (R - p1)
      have hsgn_sq : sgn ^ 2 = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hu2 : u ^ 2 = R + p1 := Real.sq_sqrt hRp1
      have hv2 : v ^ 2 = R - p1 := by
        dsimp only [v]
        rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hRm1]
      have huv : u * v = p2 := by
        have hprod : Real.sqrt (R + p1) * Real.sqrt (R - p1) = |p2| := by
          rw [← Real.sqrt_mul hRp1]
          have hdiff : (R + p1) * (R - p1) = p2 ^ 2 := by linarith [hR_sq]
          rw [hdiff, Real.sqrt_sq_eq_abs]
        dsimp only [u, v, sgn]
        split_ifs with hp2
        · rw [one_mul, hprod, abs_of_nonneg hp2]
        · push Not at hp2
          rw [mul_comm (-1 : ℝ), ← mul_assoc, hprod, abs_of_neg hp2]
          ring
      refine ⟨u, v, by linarith, ?_⟩
      rw [hu2, hv2, mul_assoc 2 u v, huv]
      nlinarith [hR_sq]
  rcases hchoose with ⟨u, v, huv_pos, halign⟩
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => u)
  let y0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => v)
  have hne : (x0, y0) ≠ (0, 0) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨hx0, hy0⟩
    dsimp only at hx0 hy0
    have hx : x0.ofLp 0 = 0 := by rw [hx0]; simp
    have hy : y0.ofLp 0 = 0 := by rw [hy0]; simp
    simp only [x0, y0] at hx hy
    nlinarith
  refine ⟨f, Mx, My, x0, y0, inGlobalClassF_quad1D s, barSigma_quad1D hs,
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ hr_sq,
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ hnr_sq, hne, ?_⟩
  rw [approxSuboptError_quad1D, approxSuboptError_quad1D, hstep_id u v, halign,
    rateBound_def, repairedLocalErr_def]
  simp only [x0, y0]
  dsimp only [A, B, R, r]
  ring

/-! ### 5. Counterexample to Literal Equation (17) (`gecco.tex:484, 487`) -/

/-- Counterexample to literal Equation (17) (`gecco.tex:484`): at `σ = 1, ε = 1/2`, the printed
formula `paperGammaStar 1 (1/2)` strictly exceeds `1`, whereas `rateBound (1/2) 1 (1/2) < 1`. -/
theorem counterexample_eq_optimal_gammaStar :
    rateBound (1 / 2) 1 (1 / 2) < 1 ∧ 1 < paperGammaStar 1 (1 / 2) := by
  constructor
  · rw [rateBound_def]
    have hsq : Real.sqrt ((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 * 1 ^ 2) < 3 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · rw [paperGammaStar_def]
    have hden_pos : 0 < (1 + (1 : ℝ) ^ 2) * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
      apply mul_pos (by norm_num)
      exact Real.sqrt_pos.mpr (by norm_num)
    rw [one_lt_div hden_pos]
    have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 + 1 ^ 2) < 8 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- Counterexample showing that `0 < \bar{σ}` is necessary for `\eta^* \downarrow 0` as
`\bar{\epsilon} \uparrow 1` (`gecco.tex:487`): for the decoupled 1D quadratic
`f(x, y) = x₀²/2 - y₀²/2` in `\mathcal{F}(0)` with `\bar{σ} = 0`, `\eta^*(\bar{σ}, ε) = 1`
identically for all `ε : ℝ`, so `\eta^*(\bar{σ}, ε)` does not converge to `0` as `ε ↑ 1`. -/
theorem counterexample_optimalEta_limit_sigma_zero :
    ∃ f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ,
      InGlobalClassF 0 f 0 0 ∧
      barSigma f 0 0 = 0 ∧
      (∀ ε : ℝ, optimalEta (barSigma f 0 0) ε = 1) ∧
      ¬ Tendsto (fun ε => optimalEta (barSigma f 0 0) ε) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨quad1D 0, inGlobalClassF_quad1D 0, barSigma_quad1D le_rfl, ?_, ?_⟩
  · intro ε
    rw [barSigma_quad1D le_rfl, optimalEta_def]
    norm_num
  · intro ht
    have hev : (fun ε => optimalEta (barSigma (quad1D 0) 0 0) ε) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun _ => (1 : ℝ)) :=
      Filter.Eventually.of_forall fun ε => by
        dsimp only
        rw [barSigma_quad1D le_rfl, optimalEta_def]
        norm_num
    have ht1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) :=
      ht.congr' hev
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht1 tendsto_const_nhds
    norm_num at h01

/-! ### 6. Counterexample to the Literal Two-Step Recurrence (`gecco.tex:498`) -/

/-- Counterexample to the literal two-step coordinate formula in Section 4.3 (`gecco.tex:498`):
for `f(x, y) = x₀²/2 + x₀ y₀ - y₀²/2` (`\bar{σ} = 1`), `η = 1/2`, exact oracles (`ε = 0`), and
`(x₀, y₀) = (1, 0)`, we have `x₂ = 0 ≠ ((1 - η)² + η² \bar{σ}²) x₀ = 1/2`. -/
theorem counterexample_two_step_formula :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (My : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x0 y0 : EuclideanSpace ℝ (Fin 1)),
      InGlobalClassF 0 f 0 0 ∧
      barSigma f 0 0 = 1 ∧
      IsApproxMinOracle (schurGXX f 0 0) 0 ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) 0 ⊤ My ∧
      x0.ofLp 0 = 1 ∧ y0.ofLp 0 = 0 ∧
      (oracleIter Mx My (1 / 2) f x0 y0 2).1.ofLp 0 = 0 ∧
      (oracleIter Mx My (1 / 2) f x0 y0 2).1.ofLp 0 ≠
        ((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 * (barSigma f 0 0) ^ 2) * x0.ofLp 0 := by
  let f := quad1D 1
  let Mx := signedOracle (schurGXX f 0 0) 0 ⊤
  let My := signedOracle (schurGYY f 0 0) 0 ⊤
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let y0 : EuclideanSpace ℝ (Fin 1) := 0
  have hbar : barSigma f 0 0 = 1 := barSigma_quad1D (by norm_num)
  have hstep1 := signedOracle_step_quad1D 1 0 0 (1 / 2) x0 y0
  have hstep2 := signedOracle_step_quad1D 1 0 0 (1 / 2)
    (oracleStep Mx My (1 / 2) f (x0, y0)).1 (oracleStep Mx My (1 / 2) f (x0, y0)).2
  have hx2 : (oracleIter Mx My (1 / 2) f x0 y0 2).1.ofLp 0 = 0 := by
    rw [oracleIter_succ, oracleIter_succ, oracleIter_zero, hstep2.1, hstep1.1, hstep1.2]
    simp only [x0, y0, WithLp.ofLp_zero, Pi.zero_apply]
    norm_num
  refine ⟨f, Mx, My, x0, y0, inGlobalClassF_quad1D 1, hbar,
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num),
    signedOracle_isApproxMinOracle_of_sq_eq _ _ _ _ (by norm_num),
    rfl, by simp [y0], hx2, ?_⟩
  rw [hx2, hbar]
  simp only [x0]
  norm_num

/-! ### 7. Counterexample to `(1 - 2 \bar{ε}) G(x, y) ≤ F(x, y)` (`gecco.tex:555`) -/

private noncomputable def quad2D :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p =>
    ((p.1.ofLp 0) ^ 2 + (p.1.ofLp 1) ^ 2) / 2 + 10 * p.1.ofLp 0 * p.2.ofLp 0 -
      ((p.2.ofLp 0) ^ 2 + (p.2.ofLp 1) ^ 2) / 2

private lemma hasFDerivAt_quad2D_x (x y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x' => quad2D (x', y))
      ((x.ofLp 0 + 10 * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp0 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) => (x'.ofLp 0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) => (x'.ofLp 1 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt
      (fun x' : EuclideanSpace ℝ (Fin 2) => ((x'.ofLp 0) ^ 2 + (x'.ofLp 1) ^ 2) / 2)
      ((x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1' := ((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) •
        (((2 : ℕ) • (x.ofLp 0 : ℝ) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         ((2 : ℕ) • (x.ofLp 1 : ℝ) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        (x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [hder] at h1'
    exact h1'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' => by simp only [Pi.add_apply]; ring)
  have h2 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) => 10 * x'.ofLp 0 * y.ofLp 0)
      ((10 * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (hp0.const_mul (10 * y.ofLp 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' => by ring)
  have h3 : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin 2) => ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) / 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    hasFDerivAt_const _ _
  have hsum := (h1.add h2).sub h3
  have hder : ((x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
      (10 * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      ((x.ofLp 0 + 10 * y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  rw [hder] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' => by simp only [quad2D, Pi.add_apply, Pi.sub_apply])

private lemma hasFDerivAt_quad2D_y (x y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y' => quad2D (x, y'))
      ((10 * x.ofLp 0 - y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (y.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
  have hp0 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) => (y'.ofLp 0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) => (y'.ofLp 1 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin 2) => ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) / 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) => 10 * x.ofLp 0 * y'.ofLp 0)
      ((10 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (hp0.const_mul (10 * x.ofLp 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' => by ring)
  have h3 : HasFDerivAt
      (fun y' : EuclideanSpace ℝ (Fin 2) => ((y'.ofLp 0) ^ 2 + (y'.ofLp 1) ^ 2) / 2)
      ((y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (y.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
    have h3' := ((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) •
        (((2 : ℕ) • (y.ofLp 0 : ℝ) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         ((2 : ℕ) • (y.ofLp 1 : ℝ) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        (y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (y.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [hder] at h3'
    exact h3'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' => by simp only [Pi.add_apply]; ring)
  have hsum := (h1.add h2).sub h3
  have hder : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (10 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
      ((y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (y.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
      ((10 * x.ofLp 0 - y.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (y.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  rw [hder] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y' => by simp only [quad2D, Pi.add_apply, Pi.sub_apply])

private noncomputable def couple2D :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((10 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
    (EuclideanSpace.single 0 (1 : ℝ))

private lemma couple2D_apply (z : EuclideanSpace ℝ (Fin 2)) :
    (couple2D z).ofLp 0 = 10 * z.ofLp 0 ∧ (couple2D z).ofLp 1 = 0 := by
  simp [couple2D, PiLp.proj_apply]

private lemma gradX_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    gradX quad2D (x, y) = x + couple2D y := by
  ext i
  fin_cases i
  · rw [gradX_ofLp, (hasFDerivAt_quad2D_x x y).fderiv]
    simp [PiLp.proj_apply, couple2D_apply]
  · rw [gradX_ofLp, (hasFDerivAt_quad2D_x x y).fderiv]
    simp [PiLp.proj_apply, couple2D_apply]

private lemma gradY_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    gradY quad2D (x, y) = couple2D x - y := by
  ext i
  fin_cases i
  · rw [gradY_ofLp, (hasFDerivAt_quad2D_y x y).fderiv]
    simp [PiLp.proj_apply, couple2D_apply]
  · rw [gradY_ofLp, (hasFDerivAt_quad2D_y x y).fderiv]
    simp [PiLp.proj_apply, couple2D_apply]

private lemma hessXX_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessXX quad2D (x, y) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hf : (fun x' => gradX quad2D (x', y)) = fun x' => x' + couple2D y := by
    funext x'; exact gradX_quad2D x' y
  have hd : HasFDerivAt (fun x' => gradX quad2D (x', y))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    rw [hf]
    exact (hasFDerivAt_id x).add_const (couple2D y)
  ext i j
  rw [hessXX_apply, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp

private lemma hessYY_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessYY quad2D (x, y) = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hf : (fun y' => gradY quad2D (x, y')) = fun y' => couple2D x - y' := by
    funext y'; exact gradY_quad2D x y'
  have hd : HasFDerivAt (fun y' => gradY quad2D (x, y'))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y := by
    rw [hf]
    exact (hasFDerivAt_id y).const_sub (couple2D x)
  ext i j
  rw [hessYY_apply, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp

private lemma hessXY_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessXY quad2D (x, y) = Matrix.diagonal ![10, 0] := by
  have hf : (fun y' => gradX quad2D (x, y')) = fun y' => x + couple2D y' := by
    funext y'; exact gradX_quad2D x y'
  have hd : HasFDerivAt (fun y' => gradX quad2D (x, y')) couple2D y := by
    rw [hf]
    exact couple2D.hasFDerivAt.const_add x
  ext i j
  rw [hessXY_apply, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [couple2D_apply]

private lemma hessYX_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessYX quad2D (x, y) = Matrix.diagonal ![10, 0] := by
  have hf : (fun x' => gradY quad2D (x', y)) = fun x' => couple2D x' - y := by
    funext x'; exact gradY_quad2D x' y
  have hd : HasFDerivAt (fun x' => gradY quad2D (x', y)) couple2D x := by
    rw [hf]
    exact couple2D.hasFDerivAt.sub_const y
  ext i j
  rw [hessYX_apply, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [couple2D_apply]

private lemma schurGXX_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    schurGXX quad2D x y = Matrix.diagonal ![101, 1] := by
  rw [schurGXX_def, hessXX_quad2D, hessXY_quad2D, hessYY_quad2D, hessYX_quad2D, neg_neg, inv_one,
    mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  norm_num

private lemma schurGYY_quad2D (x y : EuclideanSpace ℝ (Fin 2)) :
    schurGYY quad2D x y = Matrix.diagonal ![101, 1] := by
  rw [schurGYY_def, hessXX_quad2D, hessXY_quad2D, hessYY_quad2D, hessYX_quad2D, neg_neg, inv_one,
    mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  norm_num

private lemma matrixNormSq_diag101 (z : EuclideanSpace ℝ (Fin 2)) :
    matrixNormSq (Matrix.diagonal ![101, 1]) z = 101 * (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
  rw [matrixNormSq_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal]
  norm_num
  ring

private lemma inGlobalClassF_quad2D : InGlobalClassF 0 quad2D 0 0 := by
  have hx0 : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1.ofLp 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).comp contDiff_fst
  have hx1 : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1.ofLp 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).comp contDiff_fst
  have hy0 : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.2.ofLp 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).comp contDiff_snd
  have hy1 : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.2.ofLp 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).comp contDiff_snd
  have hC2 : ContDiff ℝ 2 quad2D :=
    (((((hx0.pow 2).add (hx1.pow 2)).div_const 2).add
      ((contDiff_const.mul hx0).mul hy0)).sub
      (((hy0.pow 2).add (hy1.pow 2)).div_const 2))
  have hnorm2 : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]
  have hSCC : IsStrongConvexConcave 1 quad2D := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro y _
      refine ⟨convex_univ, ?_⟩
      intro x1 _ x2 _ a b ha hb hab
      have hn := hnorm2 (x1 - x2)
      simp only [quad2D, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [sq_nonneg (x1.ofLp 0 - x2.ofLp 0), sq_nonneg (x1.ofLp 1 - x2.ofLp 1)]
    · intro x _
      refine ⟨convex_univ, ?_⟩
      intro y1 _ y2 _ a b ha hb hab
      have hn := hnorm2 (y1 - y2)
      simp only [quad2D, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [sq_nonneg (y1.ofLp 0 - y2.ofLp 0), sq_nonneg (y1.ofLp 1 - y2.ofLp 1)]
  have hSP : IsGlobalSaddlePoint quad2D 0 0 := by
    intro x _ y _
    simp only [Function.curry_apply, quad2D, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1),
      sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
  refine ⟨le_refl 0, by norm_num, hC2, ⟨1, hSCC⟩, hSP, ?_, ?_⟩
  · intro x y
    have hd : deltaXY quad2D 0 0 x y = 0 := by
      rw [deltaXY_def, hessXX_quad2D, hessXY_quad2D, hessXX_quad2D, hessXY_quad2D, sub_self]
    simp [hd]
  · intro x y
    have hd : deltaYX quad2D 0 0 x y = 0 := by
      rw [deltaYX_def, hessYY_quad2D, hessYX_quad2D, hessYY_quad2D, hessYX_quad2D, sub_self]
    simp [hd]

private noncomputable def shiftAxis1Oracle (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  @dite _ (∃ zStar, IsUniqueMinOn g (matrixBall A z ⊤) zStar) (Classical.propDecidable _)
    (fun h => h.choose + WithLp.toLp 2 ![0, Real.sqrt (ε * matrixNormSq A (z - h.choose))])
    (fun _ => z)

/-- Counterexample to `(1 - 2 \bar{ε}) G(x, y) ≤ F(x, y)` in Section 5.1 (`gecco.tex:555`):
on the 2D globally strongly convex–concave quadratic
`f(x, y) = (x₀² + x₁²)/2 + 10 x₀ y₀ - (y₀² + y₁²)/2` with `ε_x = ε_y = 1/10`, at
`x₀ = (1, 0), y₀ = (0, 0)`, valid global oracles `M_x, M_y` with `A_x = G_{x,x}^*` and
`A_y = G_{y,y}^*` yield `F(x₀, y₀) = -909/2 < 202/5 = (1 - 2/10) G(x₀, y₀)`. -/
theorem counterexample_subopt_approx_lower_bound :
    ∃ (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (εx εy : ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (My : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 y0 : EuclideanSpace ℝ (Fin 2)),
      InGlobalClassF 0 f 0 0 ∧
      εx = 1 / 10 ∧ εy = 1 / 10 ∧
      IsApproxMinOracle (schurGXX f 0 0) εx ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) εy ⊤ My ∧
      f (x0, My (fun y' => -f (x0, y')) y0) - f (Mx (fun x' => f (x', y0)) x0, y0) <
        (1 - 2 * max εx εy) * suboptError f x0 y0 := by
  let ε : ℝ := 1 / 10
  let Mx := signedOracle (schurGXX quad2D 0 0) 0 ⊤
  let My := shiftAxis1Oracle (schurGYY quad2D 0 0) ε
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y0 : EuclideanSpace ℝ (Fin 2) := 0
  let yHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  have hposX : ∀ v, 0 ≤ matrixNormSq (schurGXX quad2D 0 0) v := by
    intro v; rw [schurGXX_quad2D, matrixNormSq_diag101]; positivity
  have hMx : IsApproxMinOracle (schurGXX quad2D 0 0) ε ⊤ Mx :=
    signedOracle_isApproxMinOracle_of_posSemidef _ _ _ _ hposX (by norm_num [ε])
  have hMy : IsApproxMinOracle (schurGYY quad2D 0 0) ε ⊤ My := by
    intro g z zStar hz
    have hex : ∃ w, IsUniqueMinOn g (matrixBall (schurGYY quad2D 0 0) z ⊤) w := ⟨zStar, hz⟩
    have hch : hex.choose = zStar := isUniqueMinOn_unique hex.choose_spec hz
    dsimp only [My]
    rw [shiftAxis1Oracle, dite_eq_left (h := Classical.propDecidable _) hex, hch,
      add_sub_cancel_left]
    rw [schurGYY_quad2D, matrixNormSq_diag101, matrixNormSq_diag101]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, mul_zero, zero_add]
    have hnn : 0 ≤ ε * (101 * ((z - zStar).ofLp 0 * (z - zStar).ofLp 0) +
        (z - zStar).ofLp 1 * (z - zStar).ofLp 1) :=
      mul_nonneg (by norm_num [ε])
        (add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _)) (mul_self_nonneg _))
    rw [Real.mul_self_sqrt hnn]
  have hminX : IsUniqueMinOn (fun x' => quad2D (x', y0))
      (matrixBall (schurGXX quad2D 0 0) x0 ⊤) 0 := by
    refine ⟨by simp, ?_⟩
    intro x' _ hne
    have hpos : 0 < (x'.ofLp 0) ^ 2 + (x'.ofLp 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x'.ofLp 0 = 0 := by nlinarith [sq_nonneg (x'.ofLp 0), sq_nonneg (x'.ofLp 1)]
      have h1 : x'.ofLp 1 = 0 := by nlinarith [sq_nonneg (x'.ofLp 0), sq_nonneg (x'.ofLp 1)]
      apply hne
      ext i; fin_cases i <;> simpa using ‹_›
    simp only [quad2D, y0, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith
  have hminY : IsUniqueMinOn (fun y' => -quad2D (x0, y'))
      (matrixBall (schurGYY quad2D 0 0) y0 ⊤) yHat := by
    refine ⟨by simp, ?_⟩
    intro y' _ hne
    have hpos : 0 < (y'.ofLp 0 - 10) ^ 2 + (y'.ofLp 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : y'.ofLp 0 = 10 := by
        nlinarith [sq_nonneg (y'.ofLp 0 - 10), sq_nonneg (y'.ofLp 1)]
      have h1 : y'.ofLp 1 = 0 := by
        nlinarith [sq_nonneg (y'.ofLp 0 - 10), sq_nonneg (y'.ofLp 1)]
      apply hne
      ext i; fin_cases i
      · simpa [yHat] using h0
      · simpa [yHat] using h1
    simp only [quad2D, x0, yHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hMx_val : Mx (fun x' => quad2D (x', y0)) x0 = 0 := by
    dsimp only [Mx]
    rw [signedOracle_apply_of_uniqueMin hminX]
    simp
  have hMy_val : My (fun y' => -quad2D (x0, y')) y0 =
      WithLp.toLp 2 ![10, Real.sqrt 1010] := by
    have hex : ∃ w, IsUniqueMinOn (fun y' => -quad2D (x0, y'))
        (matrixBall (schurGYY quad2D 0 0) y0 ⊤) w := ⟨yHat, hminY⟩
    have hch : hex.choose = yHat := isUniqueMinOn_unique hex.choose_spec hminY
    dsimp only [My]
    rw [shiftAxis1Oracle, dite_eq_left (h := Classical.propDecidable _) hex, hch,
      schurGYY_quad2D, matrixNormSq_diag101]
    have hnorm :
        ε * (101 * ((y0 - yHat).ofLp 0) ^ 2 + ((y0 - yHat).ofLp 1) ^ 2) = 1010 := by
      simp only [y0, yHat, WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ε]
      norm_num
    rw [hnorm]
    ext i
    fin_cases i <;> simp [yHat]
  have hSup : sSup ((fun y' => quad2D (x0, y')) '' Set.univ) = 101 / 2 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨yHat, Set.mem_univ _, ?_⟩, ?_⟩
    · simp only [quad2D, x0, yHat, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · rintro _ ⟨y', -, rfl⟩
      simp only [quad2D, x0, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (y'.ofLp 0 - 10), sq_nonneg (y'.ofLp 1)]
  have hInf : sInf ((fun x' => quad2D (x', y0)) '' Set.univ) = 0 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨0, Set.mem_univ _, ?_⟩, ?_⟩
    · simp [quad2D, y0]
    · rintro _ ⟨x', -, rfl⟩
      simp only [quad2D, y0, WithLp.ofLp_zero, Pi.zero_apply]
      nlinarith [sq_nonneg (x'.ofLp 0), sq_nonneg (x'.ofLp 1)]
  have hG : suboptError quad2D x0 y0 = 101 / 2 := by
    rw [suboptError_def, suboptErrorOn_def, hSup, hInf, sub_zero]
  refine ⟨quad2D, ε, ε, Mx, My, x0, y0, inGlobalClassF_quad2D, rfl, rfl, hMx, hMy, ?_⟩
  rw [hMx_val, hMy_val, hG]
  simp only [quad2D, x0, y0, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, max_self, ε]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1010)]
  norm_num

end

end Papers.arxiv_2103_15985
