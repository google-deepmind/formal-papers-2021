module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaroslav Hrdina, Ales Navrat, Petr Vasik,
   Lenka Zalabova, "Note on geometric algebras and control problems with SO(3)-symmetries",
   arXiv:2111.11088, https://arxiv.org/abs/2111.11088. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11088.CarnotSymmetries
public import Papers.arxiv_2111_11088.GeometricAlgebra
public import Papers.arxiv_2111_11088.RotorConstruction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# $(3,6)$ Sub-Riemannian Geodesics, $M/SO(3)$ Invariants, and Rotor Steering in $\mathbb{G}_3$

This module formalizes Sections 4.1 and 5.1 of Hrdina, Návrat, Vašík, and Zalabová,
*A note on geometric algebras and control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`),
under standard Lean axioms:

- **$\mathbb{G}_3$ embedding of
  $M \cong \bigwedge^1 \mathbb{R}^3 \oplus \bigwedge^2 \mathbb{R}^3$**
  (Section 4.1): linear, injective, $\mathrm{Spin}(3)$-equivariant embedding
  `embed36 (x, z) = ι x + (ι z) I₃`, basis bivector expansions, cross-product duality
  `embed36Bivec (u ⨯₃ v) = wedge2 u v`, and the repaired horizontal ODE correspondence
  `embed36Bivec ((1 / 2) • (x ⨯₃ h)) = (1 / 2) • wedge2 x h`.
- **Canonical $(3,6)$ geodesics** (Section 4.1, Proposition `\label{geodesics}`, `\eqref{Gx}`):
  explicit closed-form curve `canonicalGeodesic36` and its 6-term $\mathbb{G}_3$ representation
  `canonicalGeodesic36GA`, explicit unit-speed normal sub-Riemannian extremal lift on `Set.univ`,
  and classification showing that every origin-based unit-speed normal extremal with nonzero
  vertical momentum is an $SO(3)$ / $\mathrm{Spin}(3)$ image of `canonicalGeodesic36`.
- **$M/SO(3)$ invariants and moduli curves** (Section 4.1, Proposition `\label{prop4}` /
  `\label{invp}`): the three $\mathbb{G}_3$ invariants `(x · x, z · z, (x ∧ z)*)`,
  complete orbit separation on $M/SO(3)$, and the exact invariant formulas along
  `canonicalGeodesic36`.
- **Five-step geodesic steering and concrete target** (Section 5.1): reduction of boundary-value
  steering to $M/SO(3)$ invariant matching, constructive rotor synthesis via `algorRotor` on the
  flag basis `(x, z, x ⨯₃ z)` whenever `x ⨯₃ z ≠ 0`, and verification of the target point
  `example51Target` with its $\mathbb{G}_3$ expansion, invariants `(14, -9, 3)`, and flag
  linear independence.

## Main declarations
- `embed36Vec`, `embed36Bivec`, `embed36`, `embed36_injective`, `spinConj_embed36`,
  `spinToMatrixSO_surjective`, `embed36Bivec_half_crossProduct`.
- `canonicalGeodesic36`, `canonicalGeodesic36GA`, `canonicalCovector36`,
  `embed36_canonicalGeodesic36`, `isNormalExtremal_canonicalGeodesic36`,
  `exists_so3_canonicalGeodesic36_of_normalExtremal`.
- `invariants36`, `embed36Vec_mul_self`, `embed36Bivec_mul_self`,
  `leftContract_pseudoscalarDual_embed36Bivec`, `extMul_embed36Bivec_dual`,
  `exists_so3Action36_eq_iff_invariants36_eq`, `invariants36_canonicalGeodesic36`.
- `flagBasis36`, `steeringRotor36`, `exists_geodesic36_steering`,
  `geodesic36_steering_constructive`, `example51Target`, `embed36_example51Target`,
  `invariants36_example51Target`, `linearIndependent_flagBasis36_example51Target`.

## Source correspondence
- `arxiv_version.tex`:
  - Section 4.1: `\eqref{rr1GA}` (`embed36Bivec_half_crossProduct`,
    `embed36_deriv_of_baseSystem36`), Proposition `\label{geodesics}` and `\eqref{Gx}`
    (`canonicalGeodesic36`, `canonicalGeodesic36GA`, `isNormalExtremal_canonicalGeodesic36`,
    `exists_so3_canonicalGeodesic36_of_normalExtremal`), $M/SO(3)$ invariants
    (`invariants36`, `exists_so3Action36_eq_iff_invariants36_eq`), Proposition `\label{prop4}` /
    `\label{invp}` (`invariants36_canonicalGeodesic36`).
  - Section 5.1: five-step steering scheme (`exists_geodesic36_steering`,
    `geodesic36_steering_constructive`), Example 5.1 (`example51Target`,
    `embed36_example51Target`, `invariants36_example51Target`,
    `example51Target_cross_ne_zero`, `linearIndependent_flagBasis36_example51Target`).
-/

public section

namespace Papers.arxiv_2111_11088

open CliffordAlgebra Matrix TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Matrix

/-! ### 1. Embedding of $(3,6)$ into $\mathbb{G}_3$ and $\mathrm{Spin}(3)$ Equivariance -/

/-- Vector embedding of $x \in \mathbb{R}^3$ into $\mathbb{G}_3$ as a grade-$1$ multivector. -/
noncomputable def embed36Vec (x : Fin 3 → ℝ) : GeometricAlgebra 3 := ι (euclideanForm 3) x
/-- Definitional unfolding of `embed36Vec`. -/
theorem embed36Vec_def (x : Fin 3 → ℝ) : embed36Vec x = ι (euclideanForm 3) x := by rfl
/-- `embed36Vec` maps zero to zero. -/
@[simp] theorem embed36Vec_zero : embed36Vec 0 = 0 := by simp [embed36Vec_def]
/-- `embed36Vec` preserves vector addition. -/
@[simp] theorem embed36Vec_add (x y : Fin 3 → ℝ) :
    embed36Vec (x + y) = embed36Vec x + embed36Vec y := by simp [embed36Vec_def]
/-- `embed36Vec` preserves scalar multiplication. -/
@[simp] theorem embed36Vec_smul (c : ℝ) (x : Fin 3 → ℝ) :
    embed36Vec (c • x) = c • embed36Vec x := by simp [embed36Vec_def]

/-- Bivector embedding of $z \in \mathbb{R}^3$ into $\mathbb{G}_3$ via pseudoscalar duality. -/
noncomputable def embed36Bivec (z : Fin 3 → ℝ) : GeometricAlgebra 3 :=
  pseudoscalarDual (ι (euclideanForm 3) z)
/-- Definitional unfolding of `embed36Bivec`. -/
theorem embed36Bivec_def (z : Fin 3 → ℝ) :
    embed36Bivec z = pseudoscalarDual (ι (euclideanForm 3) z) := by rfl
/-- `embed36Bivec` maps zero to zero. -/
@[simp] theorem embed36Bivec_zero : embed36Bivec 0 = 0 := by
  simp [embed36Bivec_def, pseudoscalarDual_def]
/-- `embed36Bivec` preserves vector addition. -/
@[simp] theorem embed36Bivec_add (u v : Fin 3 → ℝ) :
    embed36Bivec (u + v) = embed36Bivec u + embed36Bivec v := by
  simp [embed36Bivec_def, pseudoscalarDual_add]
/-- `embed36Bivec` preserves scalar multiplication. -/
@[simp] theorem embed36Bivec_smul (c : ℝ) (z : Fin 3 → ℝ) :
    embed36Bivec (c • z) = c • embed36Bivec z := by
  simp [embed36Bivec_def, pseudoscalarDual_smul]

/-- Embedding of $(x, z) \in \mathbb{R}^3 \times \mathbb{R}^3$ into
$\bigwedge^1 \mathbb{R}^3 \oplus \bigwedge^2 \mathbb{R}^3 \subset \mathbb{G}_3$. -/
noncomputable def embed36 (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : GeometricAlgebra 3 :=
  embed36Vec q.1 + embed36Bivec q.2
/-- Definitional unfolding of `embed36`. -/
theorem embed36_def (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    embed36 q = embed36Vec q.1 + embed36Bivec q.2 := by rfl
/-- `embed36` maps the origin to zero. -/
@[simp] theorem embed36_zero : embed36 0 = 0 := by simp [embed36_def]
/-- `embed36` preserves addition. -/
@[simp] theorem embed36_add (q₁ q₂ : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    embed36 (q₁ + q₂) = embed36 q₁ + embed36 q₂ := by
  simp only [embed36_def, Prod.fst_add, Prod.snd_add, embed36Vec_add, embed36Bivec_add]; abel
/-- `embed36` preserves scalar multiplication. -/
@[simp] theorem embed36_smul (c : ℝ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    embed36 (c • q) = c • embed36 q := by simp [embed36_def, smul_add]

/-- Pseudoscalar duality sends the cross product $u \times v$ to the bivector $u \wedge v$. -/
theorem pseudoscalarDual_ι_crossProduct (u v : Fin 3 → ℝ) :
    pseudoscalarDual (ι (euclideanForm 3) (u ⨯₃ v)) = wedge2 u v := by
  rw [crossProduct_eq_neg_dual_wedge2, pseudoscalarDual_def, neg_mul, ← pseudoscalarDual_def,
    pseudoscalarDual_pseudoscalarDual]
  norm_num

/-- `embed36Bivec` maps the cross product $u \times v$ to the bivector $u \wedge v$. -/
theorem embed36Bivec_crossProduct (u v : Fin 3 → ℝ) :
    embed36Bivec (u ⨯₃ v) = wedge2 u v := pseudoscalarDual_ι_crossProduct u v

/-- Basis bivector expansion $e_3^* = e_1 \wedge e_2$ in $\mathbb{G}_3$. -/
theorem pseudoscalarDual_eVec_two :
    pseudoscalarDual (eVec 3 2) = wedge2 (stdVec 3 0) (stdVec 3 1) := by
  have h : stdVec 3 0 ⨯₃ stdVec 3 1 = stdVec 3 2 := by
    ext i; fin_cases i <;> simp [stdVec_apply, cross_apply]
  rw [eVec_def, ← h, pseudoscalarDual_ι_crossProduct]

/-- Basis bivector expansion $e_2^* = e_3 \wedge e_1$ in $\mathbb{G}_3$. -/
theorem pseudoscalarDual_eVec_one :
    pseudoscalarDual (eVec 3 1) = wedge2 (stdVec 3 2) (stdVec 3 0) := by
  have h : stdVec 3 2 ⨯₃ stdVec 3 0 = stdVec 3 1 := by
    ext i; fin_cases i <;> simp [stdVec_apply, cross_apply]
  rw [eVec_def, ← h, pseudoscalarDual_ι_crossProduct]

/-- Basis bivector expansion $e_1^* = e_2 \wedge e_3$ in $\mathbb{G}_3$. -/
theorem pseudoscalarDual_eVec_zero :
    pseudoscalarDual (eVec 3 0) = wedge2 (stdVec 3 1) (stdVec 3 2) := by
  have h : stdVec 3 1 ⨯₃ stdVec 3 2 = stdVec 3 0 := by
    ext i; fin_cases i <;> simp [stdVec_apply, cross_apply]
  rw [eVec_def, ← h, pseudoscalarDual_ι_crossProduct]

/-- Coordinate expansion of `embed36Vec x` in the standard generators $e_1, e_2, e_3$. -/
theorem embed36Vec_eq_sum (x : Fin 3 → ℝ) :
    embed36Vec x = x 0 • eVec 3 0 + x 1 • eVec 3 1 + x 2 • eVec 3 2 := by
  rw [embed36Vec_def]
  conv_lhs => rw [eq_sum_smul_stdVec x, Fin.sum_univ_three]
  simp [map_add, map_smul, eVec_def]

/-- Coordinate expansion of `embed36Bivec z` in the basis bivectors
$e_1 \wedge e_2$, $e_3 \wedge e_1$, and $e_2 \wedge e_3$. -/
theorem embed36Bivec_eq_sum (z : Fin 3 → ℝ) :
    embed36Bivec z = z 2 • wedge2 (stdVec 3 0) (stdVec 3 1) +
      z 1 • wedge2 (stdVec 3 2) (stdVec 3 0) + z 0 • wedge2 (stdVec 3 1) (stdVec 3 2) := by
  rw [embed36Bivec_def]
  conv_lhs => rw [eq_sum_smul_stdVec z, Fin.sum_univ_three]
  simp only [map_add, map_smul, ← eVec_def, pseudoscalarDual_add, pseudoscalarDual_smul,
    pseudoscalarDual_eVec_zero, pseudoscalarDual_eVec_one, pseudoscalarDual_eVec_two]
  abel

private theorem involute_pseudoscalar_three : involute (pseudoscalar 3) = -pseudoscalar 3 := by
  have hp : pseudoscalar 3 = eVec 3 0 * eVec 3 1 * eVec 3 2 := by
    simp [pseudoscalar_def, List.finRange_succ, mul_assoc]
  rw [hp]; simp only [map_mul, eVec_def, involute_ι]; noncomm_ring

private theorem involute_embed36Bivec (z : Fin 3 → ℝ) :
    involute (embed36Bivec z) = embed36Bivec z := by
  rw [embed36Bivec_def, pseudoscalarDual_def, map_mul, involute_ι, involute_pseudoscalar_three,
    neg_mul_neg]

/-- The multivector embedding `embed36` is injective. -/
theorem embed36_injective : Function.Injective embed36 := by
  intro q₁ q₂ h
  have h0 : embed36 (q₁ - q₂) = 0 := by
    rw [sub_eq_add_neg, embed36_add, show embed36 (-q₂) = -embed36 q₂ from by
      simpa using embed36_smul (-1 : ℝ) q₂, h, add_neg_cancel]
  have hsum : embed36Vec (q₁.1 - q₂.1) + embed36Bivec (q₁.2 - q₂.2) = 0 := by
    simpa [embed36_def] using h0
  have hinv : -embed36Vec (q₁.1 - q₂.1) + embed36Bivec (q₁.2 - q₂.2) = 0 := by
    have hi := congrArg involute hsum
    rw [map_add, map_zero, embed36Vec_def, involute_ι, ← embed36Vec_def,
      involute_embed36Bivec] at hi
    exact hi
  have hvec : embed36Vec (q₁.1 - q₂.1) = 0 := by
    have h2 : (2 : ℝ) • embed36Vec (q₁.1 - q₂.1) = 0 := by
      rw [two_smul]
      calc embed36Vec (q₁.1 - q₂.1) + embed36Vec (q₁.1 - q₂.1)
          = (embed36Vec (q₁.1 - q₂.1) + embed36Bivec (q₁.2 - q₂.2)) -
              (-embed36Vec (q₁.1 - q₂.1) + embed36Bivec (q₁.2 - q₂.2)) := by abel
        _ = 0 := by rw [hsum, hinv, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbiv : embed36Bivec (q₁.2 - q₂.2) = 0 := by simpa [hvec] using hsum
  have hx : q₁.1 - q₂.1 = 0 :=
    ι_injective (euclideanForm 3) (by simpa [embed36Vec_def] using hvec)
  have hz : q₁.2 - q₂.2 = 0 := by
    apply ι_injective (euclideanForm 3); apply mul_pseudoscalar_injective 3
    simpa [embed36Bivec_def, pseudoscalarDual_def] using hbiv
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hz)

/-- `Spin(3)` conjugation on `embed36Vec` agrees with the matrix action `spinToMatrixSO 3`. -/
@[simp] theorem spinConj_embed36Vec (s : spinGroup (euclideanForm 3)) (x : Fin 3 → ℝ) :
    spinConj s (embed36Vec x) =
      embed36Vec ((spinToMatrixSO 3 s : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
  rw [embed36Vec_def, embed36Vec_def, spinConj_ι, spinToMatrixSO_mulVec]

/-- `Spin(3)` conjugation on `embed36Bivec` agrees with the matrix action `spinToMatrixSO 3`. -/
@[simp] theorem spinConj_embed36Bivec (s : spinGroup (euclideanForm 3)) (z : Fin 3 → ℝ) :
    spinConj s (embed36Bivec z) =
      embed36Bivec ((spinToMatrixSO 3 s : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ z) := by
  rw [embed36Bivec_def, embed36Bivec_def, spinConj_pseudoscalarDual, spinConj_ι,
    spinToMatrixSO_mulVec]

/-- `embed36` is $\mathrm{Spin}(3)$-equivariant with respect to `spinConj` and `so3Action36`. -/
@[simp] theorem spinConj_embed36 (s : spinGroup (euclideanForm 3))
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    spinConj s (embed36 q) = embed36 (so3Action36 (spinToMatrixSO 3 s) q) := by
  rw [embed36_def, spinConj_add, spinConj_embed36Vec, spinConj_embed36Bivec, embed36_def,
    so3Action36_fst, so3Action36_snd]

/-- The double-cover homomorphism `spinToMatrixSO m : Spin(m) →* SO(m, ℝ)` is surjective. -/
theorem spinToMatrixSO_surjective (m : ℕ) : Function.Surjective (spinToMatrixSO m) := by
  intro R
  have hpos : (euclideanForm m).PosDef := fun v hv ↦
    lt_of_le_of_ne (euclideanForm_nonneg m v) (Ne.symm (mt euclideanForm_eq_zero_iff.mp hv))
  have hTR : R.1ᵀ * R.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
  have hRT : R.1 * R.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.2
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' R.1) (Matrix.toLin' R.1ᵀ)
      (by rw [← Matrix.toLin'_mul, hRT, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hTR, Matrix.toLin'_one])
  have he_orth : e ∈ TauCeti.QuadraticMap.orthogonalGroup (euclideanForm m) := by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro v
    rw [← dotProduct_self_eq_euclideanForm, ← dotProduct_self_eq_euclideanForm]
    change (R.1 *ᵥ v) ⬝ᵥ (R.1 *ᵥ v) = v ⬝ᵥ v
    calc (R.1 *ᵥ v) ⬝ᵥ (R.1 *ᵥ v)
        = (v ᵥ* R.1ᵀ) ⬝ᵥ (R.1 *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ ((R.1ᵀ * R.1) *ᵥ v) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hTR, Matrix.one_mulVec]
  have he_det : LinearEquiv.det e = 1 := by
    apply Units.ext; rw [LinearEquiv.coe_det]
    change LinearMap.det (Matrix.toLin' R.1) = 1
    rw [LinearMap.det_toLin']; exact R.2.2
  obtain ⟨s, hs⟩ := spinToSpecialOrthogonal_surjective_of_posDef (euclideanForm m) hpos
    ⟨e, TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr ⟨he_orth, he_det⟩⟩
  refine ⟨s, Subtype.ext ?_⟩
  apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
  change (spinToMatrixSO m s : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = R.1 *ᵥ v
  rw [spinToMatrixSO_mulVec]
  have hv := congrFun (congrArg (fun g : TauCeti.QuadraticMap.specialOrthogonalGroup
    (euclideanForm m) ↦ ((g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) → (Fin m → ℝ))) hs) v
  simpa [e, coe_spinToSpecialOrthogonal_apply] using hv

/-- Algebraic horizontal ODE correspondence in $\mathbb{G}_3$:
`embed36Bivec ((1 / 2) • (x ⨯₃ h)) = (1 / 2) • wedge2 x h`. -/
theorem embed36Bivec_half_crossProduct (x h : Fin 3 → ℝ) :
    embed36Bivec ((1 / 2 : ℝ) • (x ⨯₃ h)) = (1 / 2 : ℝ) • wedge2 x h := by
  rw [embed36Bivec_smul, embed36Bivec_crossProduct]

/-- Along any horizontal curve satisfying $\dot x = h$ and $\dot z = \frac{1}{2}(x \times h)$,
the embedded velocity in $\mathbb{G}_3$ satisfies
`embed36Vec (deriv x t) = embed36Vec (h t)` and
`embed36Bivec (deriv z t) = (1 / 2) • wedge2 (x t) (h t)`. -/
theorem embed36_deriv_of_baseSystem36
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {h : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx : deriv (fun τ ↦ (q τ).1) t = h t)
    (hz : deriv (fun τ ↦ (q τ).2) t = (1 / 2 : ℝ) • ((q t).1 ⨯₃ h t)) :
    embed36Vec (deriv (fun τ ↦ (q τ).1) t) = embed36Vec (h t) ∧
      embed36Bivec (deriv (fun τ ↦ (q τ).2) t) = (1 / 2 : ℝ) • wedge2 (q t).1 (h t) :=
  ⟨congrArg embed36Vec hx, by rw [hz, embed36Bivec_half_crossProduct]⟩

/-! ### 2. Canonical $(3,6)$ Geodesics and Classification up to $SO(3)$ -/

/-- Canonical unit-speed $(3,6)$ geodesic representative `(x(t), z(t))` starting at the origin. -/
noncomputable def canonicalGeodesic36 (K D C₃ t : ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![(D / K) * (1 - Real.cos (K * t)), (D / K) * Real.sin (K * t), C₃ * t],
   ![(C₃ * D / (2 * K ^ 2)) * (2 - K * t * Real.sin (K * t) - 2 * Real.cos (K * t)),
     -(C₃ * D / (2 * K ^ 2)) * (K * t - 2 * Real.sin (K * t) + K * t * Real.cos (K * t)),
     -(D ^ 2 / (2 * K ^ 2)) * (K * t - Real.sin (K * t))])

/-- Definitional unfolding of `canonicalGeodesic36`. -/
theorem canonicalGeodesic36_def (K D C₃ t : ℝ) :
    canonicalGeodesic36 K D C₃ t =
      (![(D / K) * (1 - Real.cos (K * t)), (D / K) * Real.sin (K * t), C₃ * t],
       ![(C₃ * D / (2 * K ^ 2)) * (2 - K * t * Real.sin (K * t) - 2 * Real.cos (K * t)),
         -(C₃ * D / (2 * K ^ 2)) * (K * t - 2 * Real.sin (K * t) + K * t * Real.cos (K * t)),
         -(D ^ 2 / (2 * K ^ 2)) * (K * t - Real.sin (K * t))]) := by rfl

/-- `canonicalGeodesic36` starts at the origin at `t = 0`. -/
@[simp] theorem canonicalGeodesic36_zero (K D C₃ : ℝ) :
    canonicalGeodesic36 K D C₃ 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [canonicalGeodesic36_def])

/-- The six-term $\mathbb{G}_3$ multivector expression of the canonical $(3,6)$ geodesic. -/
noncomputable def canonicalGeodesic36GA (K D C₃ t : ℝ) : GeometricAlgebra 3 :=
  ((D / K) * (1 - Real.cos (K * t))) • eVec 3 0 +
    ((D / K) * Real.sin (K * t)) • eVec 3 1 +
    (C₃ * t) • eVec 3 2 -
    ((D ^ 2 / (2 * K ^ 2)) * (K * t - Real.sin (K * t))) •
      wedge2 (stdVec 3 0) (stdVec 3 1) -
    ((C₃ * D / (2 * K ^ 2)) * (K * t - 2 * Real.sin (K * t) + K * t * Real.cos (K * t))) •
      wedge2 (stdVec 3 2) (stdVec 3 0) +
    ((C₃ * D / (2 * K ^ 2)) * (2 - K * t * Real.sin (K * t) - 2 * Real.cos (K * t))) •
      wedge2 (stdVec 3 1) (stdVec 3 2)

/-- Definitional unfolding of `canonicalGeodesic36GA`. -/
theorem canonicalGeodesic36GA_def (K D C₃ t : ℝ) :
    canonicalGeodesic36GA K D C₃ t =
      ((D / K) * (1 - Real.cos (K * t))) • eVec 3 0 +
        ((D / K) * Real.sin (K * t)) • eVec 3 1 +
        (C₃ * t) • eVec 3 2 -
        ((D ^ 2 / (2 * K ^ 2)) * (K * t - Real.sin (K * t))) •
          wedge2 (stdVec 3 0) (stdVec 3 1) -
        ((C₃ * D / (2 * K ^ 2)) * (K * t - 2 * Real.sin (K * t) + K * t * Real.cos (K * t))) •
          wedge2 (stdVec 3 2) (stdVec 3 0) +
        ((C₃ * D / (2 * K ^ 2)) * (2 - K * t * Real.sin (K * t) - 2 * Real.cos (K * t))) •
          wedge2 (stdVec 3 1) (stdVec 3 2) := by rfl

/-- Embedding `canonicalGeodesic36` into $\mathbb{G}_3$ reproduces `canonicalGeodesic36GA`. -/
theorem embed36_canonicalGeodesic36 (K D C₃ t : ℝ) :
    embed36 (canonicalGeodesic36 K D C₃ t) = canonicalGeodesic36GA K D C₃ t := by
  rw [embed36_def, embed36Vec_eq_sum, embed36Bivec_eq_sum, canonicalGeodesic36_def,
    canonicalGeodesic36GA_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul, neg_smul, sub_eq_add_neg]
  abel

private noncomputable def coord36Fst (i : Fin 3) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

private noncomputable def coord36Snd (i : Fin 3) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

/-- Explicit covector lift `p(t)` making `canonicalGeodesic36 K D C₃` a normal sub-Riemannian
extremal with horizontal momentum `(D sin(Kt), D cos(Kt), C₃)` and vertical momentum `(-K, 0, 0)`.
-/
noncomputable def canonicalCovector36 (K D C₃ t : ℝ) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  ((D / 2) * Real.sin (K * t)) • coord36Fst 0 +
    ((D / 2) * (1 + Real.cos (K * t))) • coord36Fst 1 +
    C₃ • coord36Fst 2 + (-K) • coord36Snd 2

private theorem canonicalCovector36_def (K D C₃ t : ℝ) :
    canonicalCovector36 K D C₃ t =
      ((D / 2) * Real.sin (K * t)) • coord36Fst 0 +
        ((D / 2) * (1 + Real.cos (K * t))) • coord36Fst 1 +
        C₃ • coord36Fst 2 + (-K) • coord36Snd 2 := by rfl

/-- Evaluation formula for `canonicalCovector36`. -/
@[simp] theorem canonicalCovector36_apply (K D C₃ t : ℝ) (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    canonicalCovector36 K D C₃ t v =
      (D / 2) * Real.sin (K * t) * v.1 0 + (D / 2) * (1 + Real.cos (K * t)) * v.1 1 +
        C₃ * v.1 2 - K * v.2 2 := by
  simp only [canonicalCovector36_def, coord36Fst, coord36Snd, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, neg_mul, sub_eq_add_neg]

private theorem hasDerivAt_canonicalGeodesic36_fst {K : ℝ} (hK : K ≠ 0) (D C₃ t : ℝ) :
    HasDerivAt (fun τ ↦ (canonicalGeodesic36 K D C₃ τ).1)
      ![D * Real.sin (K * t), D * Real.cos (K * t), C₃] t := by
  have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun τ ↦ (D / K) * (1 - Real.cos (K * τ))) (D * Real.sin (K * t)) t
    refine (((hasDerivAt_const t (1 : ℝ)).sub hkt.cos).const_mul (D / K)).congr_deriv ?_
    field_simp [hK]; ring
  · change HasDerivAt (fun τ ↦ (D / K) * Real.sin (K * τ)) (D * Real.cos (K * t)) t
    refine (hkt.sin.const_mul (D / K)).congr_deriv ?_
    field_simp [hK]
  · change HasDerivAt (fun τ ↦ C₃ * τ) C₃ t
    simpa using (hasDerivAt_id t).const_mul C₃

private theorem hasDerivAt_canonicalGeodesic36_snd {K : ℝ} (hK : K ≠ 0) (D C₃ t : ℝ) :
    HasDerivAt (fun τ ↦ (canonicalGeodesic36 K D C₃ τ).2)
      ((1 / 2 : ℝ) • ((canonicalGeodesic36 K D C₃ t).1 ⨯₃
        ![D * Real.sin (K * t), D * Real.cos (K * t), C₃])) t := by
  have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun τ ↦ (C₃ * D / (2 * K ^ 2)) *
        (2 - K * τ * Real.sin (K * τ) - 2 * Real.cos (K * τ))) _ t
    have hd := (((hasDerivAt_const t (2 : ℝ)).sub (hkt.mul hkt.sin)).sub
      (hkt.cos.const_mul 2)).const_mul (C₃ * D / (2 * K ^ 2))
    refine hd.congr_deriv ?_
    simp only [canonicalGeodesic36_def, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    dsimp; field_simp [hK]; ring
  · change HasDerivAt (fun τ ↦ -(C₃ * D / (2 * K ^ 2)) *
        (K * τ - 2 * Real.sin (K * τ) + K * τ * Real.cos (K * τ))) _ t
    have hd := ((hkt.sub (hkt.sin.const_mul 2)).add (hkt.mul hkt.cos)).const_mul
      (-(C₃ * D / (2 * K ^ 2)))
    refine hd.congr_deriv ?_
    simp only [canonicalGeodesic36_def, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    dsimp; field_simp [hK]; ring
  · change HasDerivAt (fun τ ↦ -(D ^ 2 / (2 * K ^ 2)) * (K * τ - Real.sin (K * τ))) _ t
    have hd := (hkt.sub hkt.sin).const_mul (-(D ^ 2 / (2 * K ^ 2)))
    refine hd.congr_deriv ?_
    simp only [canonicalGeodesic36_def, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    dsimp; field_simp [hK]; ring_nf; simp only [Real.sin_sq]; ring

/-- Horizontal momentum coordinates of `(canonicalGeodesic36, canonicalCovector36)` equal
`(D sin(Kt), D cos(Kt), C₃)`. -/
theorem horCoord36_canonicalGeodesic36 {K : ℝ} (hK : K ≠ 0) (D C₃ t : ℝ) :
    horCoord36 (canonicalGeodesic36 K D C₃) (canonicalCovector36 K D C₃) t =
      ![D * Real.sin (K * t), D * Real.cos (K * t), C₃] := by
  ext i; rw [horCoord36_apply, canonicalCovector36_apply]
  fin_cases i <;>
    ( simp only [frame36_fst, frame36_snd, canonicalGeodesic36_def, Pi.smul_apply, smul_eq_mul,
        cross_apply, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp; field_simp [hK]; ring )

/-- Vertical momentum coordinates of `(canonicalGeodesic36, canonicalCovector36)` are constant
and equal to `(-K, 0, 0)`. -/
theorem vertCoord36_canonicalGeodesic36 (K D C₃ t : ℝ) :
    vertCoord36 (canonicalGeodesic36 K D C₃) (canonicalCovector36 K D C₃) t = ![-K, 0, 0] := by
  ext j; rw [vertCoord36_apply]
  fin_cases j <;> simp [verticalFrame36_def, canonicalCovector36_apply]

/-- For `K > 0` and `D² + C₃² = 1`, `canonicalGeodesic36 K D C₃` starts at `0` and lifts via
`canonicalCovector36 K D C₃` to a unit-speed normal sub-Riemannian extremal on `Set.univ`. -/
theorem isNormalExtremal_canonicalGeodesic36 {K D C₃ : ℝ} (hK : 0 < K)
    (hlevel : D ^ 2 + C₃ ^ 2 = 1) :
    TauCeti.IsNormalSubRiemannianExtremalOn frame36
        (canonicalGeodesic36 K D C₃) (canonicalCovector36 K D C₃) Set.univ ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame36
        (canonicalGeodesic36 K D C₃ t) (canonicalCovector36 K D C₃ t) = 1 / 2) ∧
      canonicalGeodesic36 K D C₃ 0 = 0 := by
  have hKne : K ≠ 0 := hK.ne'
  refine ⟨(normalExtremal_frame36_iff _ _ _).mpr fun t _ ↦ ?_, fun t ↦ ?_,
    canonicalGeodesic36_zero K D C₃⟩
  · have hq1 := hasDerivAt_canonicalGeodesic36_fst hKne D C₃ t
    have hq2 := hasDerivAt_canonicalGeodesic36_snd hKne D C₃ t
    have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
    have hp : DifferentiableAt ℝ (canonicalCovector36 K D C₃) t := by
      have heq : canonicalCovector36 K D C₃ = fun τ ↦
          ((D / 2) * Real.sin (K * τ)) • coord36Fst 0 +
            ((D / 2) * (1 + Real.cos (K * τ))) • coord36Fst 1 +
            C₃ • coord36Fst 2 + (-K) • coord36Snd 2 :=
        funext (canonicalCovector36_def K D C₃)
      rw [heq]
      exact ((((hkt.sin.const_mul (D / 2)).differentiableAt.smul_const _).add
        ((((hasDerivAt_const t (1 : ℝ)).add hkt.cos).const_mul
          (D / 2)).differentiableAt.smul_const _)).add
        (differentiableAt_const _)).add (differentiableAt_const _)
    have hhor_fun : horCoord36 (canonicalGeodesic36 K D C₃) (canonicalCovector36 K D C₃) =
        fun τ ↦ ![D * Real.sin (K * τ), D * Real.cos (K * τ), C₃] :=
      funext (horCoord36_canonicalGeodesic36 hKne D C₃)
    have hvert_fun : vertCoord36 (canonicalGeodesic36 K D C₃) (canonicalCovector36 K D C₃) =
        fun _ ↦ ![-K, 0, 0] :=
      funext (vertCoord36_canonicalGeodesic36 K D C₃)
    have hdh : HasDerivAt (fun τ ↦ ![D * Real.sin (K * τ), D * Real.cos (K * τ), C₃])
        ![K * D * Real.cos (K * t), -K * D * Real.sin (K * t), 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hkt.sin.const_mul D).congr_deriv (by dsimp; ring)
      · exact (hkt.cos.const_mul D).congr_deriv (by dsimp; ring)
      · exact hasDerivAt_const t C₃
    refine ⟨hq1.differentiableAt.prodMk hq2.differentiableAt, hp,
      by rw [hq1.deriv, horCoord36_canonicalGeodesic36 hKne],
      by rw [hq2.deriv, horCoord36_canonicalGeodesic36 hKne], ?_, by rw [hvert_fun, deriv_const]⟩
    rw [hhor_fun, hvert_fun, hdh.deriv]
    ext i; fin_cases i <;> simp [omega36_mulVec, mul_assoc]
  · simp only [TauCeti.subRiemannianHamiltonian_apply, ← horCoord36_apply,
      horCoord36_canonicalGeodesic36 hKne, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.sin_sq_add_cos_sq (K * t), hlevel]

private theorem const_on_convex_of_deriv_eq_zero' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → E}
    (hd : ∀ t ∈ s, DifferentiableAt ℝ f t ∧ deriv f t = 0) {t t₀ : ℝ}
    (ht : t ∈ s) (ht₀ : t₀ ∈ s) : f t = f t₀ := by
  have hwithin : ∀ τ ∈ s, HasDerivWithinAt f 0 s τ := fun τ hτ ↦
    let ⟨h1, h2⟩ := hd τ hτ; (h2 ▸ h1.hasDerivAt).hasDerivWithinAt
  exact sub_eq_zero.mp (by
    simpa using hs.norm_image_sub_le_of_norm_hasDerivWithin_le hwithin (C := 0)
      (fun _ _ ↦ by simp) ht₀ ht)

private theorem ofFrame_mulVec_vec3 (u v : Fin 3 → ℝ) (a b c : ℝ) :
    ofFrame u v *ᵥ ![a, b, c] = a • u + b • v + c • (u ⨯₃ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ofFrame_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Classification of $(3,6)$ normal sub-Riemannian geodesics up to $SO(3)$ / $\mathrm{Spin}(3)$:
every unit-speed normal extremal on a convex domain containing `0` with `q 0 = 0` and nonzero
vertical momentum `vertCoord36 q p 0 ≠ 0` is the image of `canonicalGeodesic36 K D C₃` under a
rotation `R ∈ SO(3)` (and a lifted rotor `s_rot ∈ Spin(3)`), with `K = normK (vertCoord36 q p 0)`,
`0 ≤ D`, and `D² + C₃² = 1`. -/
theorem exists_so3_canonicalGeodesic36_of_normalExtremal
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s)
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hq0 : q 0 = 0)
    (hunit : TauCeti.subRiemannianHamiltonian frame36 (q 0) (p 0) = 1 / 2)
    (hvert : vertCoord36 q p 0 ≠ 0) :
    let K := normK (vertCoord36 q p 0)
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (s_rot : spinGroup (euclideanForm 3)) (D C₃ : ℝ),
      spinToMatrixSO 3 s_rot = R ∧ 0 ≤ D ∧ D ^ 2 + C₃ ^ 2 = 1 ∧
      ∀ t ∈ s, q t = so3Action36 R (canonicalGeodesic36 K D C₃ t) ∧
        embed36 (q t) = spinConj s_rot (canonicalGeodesic36GA K D C₃ t) := by
  intro K
  have hKne : K ≠ 0 := (normK_pos_iff.mpr hvert).ne'
  obtain ⟨v₁, v₂, v₃, C₁, C₂, c₃, h11, h22, h33, h12, h13, h23, hcr, hexp⟩ :=
    exists_fiberSol36_eq_exp (vertCoord36 q p 0) (horCoord36 q p 0)
  have hhor_s : ∀ t ∈ s, horCoord36 q p t = fiberSol36 v₁ v₂ v₃ K C₁ C₂ c₃ t := fun t ht ↦ by
    rw [horCoord36_eq_exp_neg_smul_mulVec hext hs h0 t ht, hexp t]
  have hnorm_sq : C₁ ^ 2 + C₂ ^ 2 + c₃ ^ 2 = 1 := by
    have hH : (1 / 2 : ℝ) * ∑ i : Fin 3, (horCoord36 q p 0 i) ^ 2 = 1 / 2 := by
      simpa [TauCeti.subRiemannianHamiltonian_apply, horCoord36_apply] using hunit
    have hdot : horCoord36 q p 0 ⬝ᵥ horCoord36 q p 0 = 1 := by
      have hsum : horCoord36 q p 0 ⬝ᵥ horCoord36 q p 0 =
          ∑ i : Fin 3, (horCoord36 q p 0 i) ^ 2 := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      linarith
    rwa [hhor_s 0 h0, fiberSol36_dot_self h11 h22 h33 h12 h13 h23] at hdot
  let D : ℝ := Real.sqrt (C₁ ^ 2 + C₂ ^ 2)
  let C₃ : ℝ := -c₃
  have hD_sq : D ^ 2 = C₁ ^ 2 + C₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hlevel : D ^ 2 + C₃ ^ 2 = 1 := by simp only [C₃, neg_sq]; linarith
  have h21 : v₂ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h12
  have hcr21 : v₂ ⨯₃ v₁ = -v₃ := by rw [← cross_anticomm, hcr]
  have hexists_R : ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ t : ℝ, fiberSol36 v₁ v₂ v₃ K C₁ C₂ c₃ t =
        R.1 *ᵥ ![D * Real.sin (K * t), D * Real.cos (K * t), C₃] := by
    by_cases hD0 : D = 0
    · have hC1 : C₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [hD_sq, hD0, sq_nonneg C₂])
      have hC2 : C₂ = 0 := sq_eq_zero_iff.mp (by nlinarith [hD_sq, hD0, sq_nonneg C₁])
      refine ⟨⟨ofFrame v₂ v₁, ofFrame_mem_iff.mpr ⟨h22, h11, h21⟩⟩, fun t ↦ ?_⟩
      rw [ofFrame_mulVec_vec3, hcr21, fiberSol36_def, hD0, hC1, hC2]; simp [C₃]
    · let u₁ : Fin 3 → ℝ := D⁻¹ • (-C₂ • v₁ + C₁ • v₂)
      let u₂ : Fin 3 → ℝ := D⁻¹ • (C₁ • v₁ + C₂ • v₂)
      have hu11 : u₁ ⬝ᵥ u₁ = 1 := by
        simp only [u₁, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
          smul_eq_mul, h11, h22, h12, h21]
        field_simp [hD0]; nlinarith [hD_sq]
      have hu22 : u₂ ⬝ᵥ u₂ = 1 := by
        simp only [u₂, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
          smul_eq_mul, h11, h22, h12, h21]
        field_simp [hD0]; nlinarith [hD_sq]
      have hu12 : u₁ ⬝ᵥ u₂ = 0 := by
        simp only [u₁, u₂, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
          smul_eq_mul, h11, h22, h12, h21]; ring
      have hucr : u₁ ⨯₃ u₂ = -v₃ := by
        simp only [u₁, u₂, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
          map_neg, LinearMap.neg_apply, cross_self, hcr, hcr21, smul_zero, add_zero,
          smul_neg, neg_smul, smul_smul]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
        field_simp [hD0]; rw [hD_sq]; ring
      refine ⟨⟨ofFrame u₁ u₂, ofFrame_mem_iff.mpr ⟨hu11, hu22, hu12⟩⟩, fun t ↦ ?_⟩
      rw [ofFrame_mulVec_vec3, hucr, fiberSol36_def]
      ext i
      simp only [u₁, u₂, C₃, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hD0]; ring
  obtain ⟨R, hR⟩ := hexists_R
  obtain ⟨s_rot, hs_rot⟩ := spinToMatrixSO_surjective 3 R
  let q_ref : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun t ↦
    so3Action36 R (canonicalGeodesic36 K D C₃ t)
  have hbase_ref :=
    baseSystem36_so3Action36 R (q := canonicalGeodesic36 K D C₃) (s := s) fun t _ ↦
    let h1 := hasDerivAt_canonicalGeodesic36_fst hKne D C₃ t
    let h2 := hasDerivAt_canonicalGeodesic36_snd hKne D C₃ t
    ⟨h1.differentiableAt.prodMk h2.differentiableAt, h1.deriv, h2.deriv⟩
  have hiff := (normalExtremal_frame36_iff q p s).mp hext
  have hfst_eq : ∀ t ∈ s, (q t).1 = (q_ref t).1 := fun t ht ↦ by
    have hdiff := const_on_convex_of_deriv_eq_zero' hs (f := fun τ ↦ (q τ).1 - (q_ref τ).1)
      (fun τ hτ ↦ by
        obtain ⟨hqτ, _, hdx, _, _, _⟩ := hiff τ hτ
        obtain ⟨hrτ, hdr1, _⟩ := hbase_ref τ hτ
        exact ⟨hqτ.fst.sub hrτ.fst, by
          rw [(hqτ.fst.hasDerivAt.fun_sub hrτ.fst.hasDerivAt).deriv, hdx, hdr1, hhor_s τ hτ, hR τ,
            sub_self]⟩) ht h0
    exact sub_eq_zero.mp (hdiff.trans (by simp [q_ref, hq0]))
  have hsnd_eq : ∀ t ∈ s, (q t).2 = (q_ref t).2 := fun t ht ↦ by
    have hdiff := const_on_convex_of_deriv_eq_zero' hs (f := fun τ ↦ (q τ).2 - (q_ref τ).2)
      (fun τ hτ ↦ by
        obtain ⟨hqτ, _, _, hdz, _, _⟩ := hiff τ hτ
        obtain ⟨hrτ, _, hdr2⟩ := hbase_ref τ hτ
        exact ⟨hqτ.snd.sub hrτ.snd, by
          rw [(hqτ.snd.hasDerivAt.fun_sub hrτ.snd.hasDerivAt).deriv, hdz, hdr2, hfst_eq τ hτ,
            hhor_s τ hτ, hR τ, sub_self]⟩) ht h0
    exact sub_eq_zero.mp (hdiff.trans (by simp [q_ref, hq0]))
  refine ⟨R, s_rot, D, C₃, hs_rot, Real.sqrt_nonneg _, hlevel, fun t ht ↦ ?_⟩
  have hqt : q t = so3Action36 R (canonicalGeodesic36 K D C₃ t) :=
    Prod.ext (hfst_eq t ht) (hsnd_eq t ht)
  exact ⟨hqt, by rw [hqt, ← hs_rot, ← spinConj_embed36, embed36_canonicalGeodesic36]⟩

/-! ### 3. $M/SO(3)$ Invariants, Orbit Separation, and Moduli Curve Formulas -/

/-- The three $SO(3)$-invariants `(x ⬝ᵥ x, -(z ⬝ᵥ z), -(x ⬝ᵥ z))` on
$M \cong \mathbb{R}^3 \times \mathbb{R}^3$. -/
def invariants36 (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ × ℝ × ℝ :=
  (q.1 ⬝ᵥ q.1, -(q.2 ⬝ᵥ q.2), -(q.1 ⬝ᵥ q.2))
/-- Definitional unfolding of `invariants36`. -/
theorem invariants36_def (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    invariants36 q = (q.1 ⬝ᵥ q.1, -(q.2 ⬝ᵥ q.2), -(q.1 ⬝ᵥ q.2)) := by rfl
/-- First component of `invariants36 q` is `q.1 ⬝ᵥ q.1`. -/
@[simp] theorem invariants36_fst (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (invariants36 q).1 = q.1 ⬝ᵥ q.1 := by rfl
/-- Second component of `invariants36 q` is `-(q.2 ⬝ᵥ q.2)`. -/
@[simp] theorem invariants36_snd_fst (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (invariants36 q).2.1 = -(q.2 ⬝ᵥ q.2) := by rfl
/-- Third component of `invariants36 q` is `-(q.1 ⬝ᵥ q.2)`. -/
@[simp] theorem invariants36_snd_snd (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (invariants36 q).2.2 = -(q.1 ⬝ᵥ q.2) := by rfl

private theorem pseudoscalar_three_mul_eVec (i : Fin 3) :
    pseudoscalar 3 * eVec 3 i = eVec 3 i * pseudoscalar 3 := by
  have hp : pseudoscalar 3 = eVec 3 0 * eVec 3 1 * eVec 3 2 := by
    simp [pseudoscalar_def, List.finRange_succ, mul_assoc]
  have h10 : eVec 3 1 * eVec 3 0 = -(eVec 3 0 * eVec 3 1) := eVec_mul_eVec_of_ne (by decide)
  have h20 : eVec 3 2 * eVec 3 0 = -(eVec 3 0 * eVec 3 2) := eVec_mul_eVec_of_ne (by decide)
  have h21 : eVec 3 2 * eVec 3 1 = -(eVec 3 1 * eVec 3 2) := eVec_mul_eVec_of_ne (by decide)
  rw [hp]; fin_cases i
  · calc eVec 3 0 * eVec 3 1 * eVec 3 2 * eVec 3 0
        = eVec 3 0 * eVec 3 1 * (eVec 3 2 * eVec 3 0) := by noncomm_ring
      _ = -(eVec 3 0 * (eVec 3 1 * eVec 3 0) * eVec 3 2) := by rw [h20]; noncomm_ring
      _ = eVec 3 0 * (eVec 3 0 * eVec 3 1 * eVec 3 2) := by rw [h10]; noncomm_ring
  · calc eVec 3 0 * eVec 3 1 * eVec 3 2 * eVec 3 1
        = eVec 3 0 * eVec 3 1 * (eVec 3 2 * eVec 3 1) := by noncomm_ring
      _ = -(eVec 3 0 * (eVec 3 1 * eVec 3 1) * eVec 3 2) := by rw [h21]; noncomm_ring
      _ = -(eVec 3 0 * eVec 3 1) * eVec 3 1 * eVec 3 2 := by noncomm_ring
      _ = eVec 3 1 * (eVec 3 0 * eVec 3 1 * eVec 3 2) := by rw [← h10]; noncomm_ring
  · calc eVec 3 0 * eVec 3 1 * eVec 3 2 * eVec 3 2
        = eVec 3 0 * -(eVec 3 2 * eVec 3 1) * eVec 3 2 := by rw [h21]; noncomm_ring
      _ = -(eVec 3 0 * eVec 3 2) * eVec 3 1 * eVec 3 2 := by noncomm_ring
      _ = eVec 3 2 * (eVec 3 0 * eVec 3 1 * eVec 3 2) := by rw [← h20]; noncomm_ring

private theorem pseudoscalar_three_mul_ι (v : Fin 3 → ℝ) :
    pseudoscalar 3 * ι (euclideanForm 3) v = ι (euclideanForm 3) v * pseudoscalar 3 := by
  have hv : ι (euclideanForm 3) v = v 0 • eVec 3 0 + v 1 • eVec 3 1 + v 2 • eVec 3 2 :=
    embed36Vec_eq_sum v
  rw [hv]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, pseudoscalar_three_mul_eVec]

/-- In $\mathbb{G}_3$, squaring the vector part produces the scalar invariant `x ⬝ᵥ x`. -/
theorem embed36Vec_mul_self (x : Fin 3 → ℝ) :
    embed36Vec x * embed36Vec x = algebraMap ℝ (GeometricAlgebra 3) (x ⬝ᵥ x) := by
  rw [embed36Vec_def, ι_sq_scalar, dotProduct_self_eq_euclideanForm]

/-- In $\mathbb{G}_3$, squaring the bivector part produces the scalar invariant `-(z ⬝ᵥ z)`. -/
theorem embed36Bivec_mul_self (z : Fin 3 → ℝ) :
    embed36Bivec z * embed36Bivec z = algebraMap ℝ (GeometricAlgebra 3) (-(z ⬝ᵥ z)) := by
  rw [embed36Bivec_def, pseudoscalarDual_def, mul_assoc,
    ← mul_assoc (pseudoscalar 3) (ι (euclideanForm 3) z), pseudoscalar_three_mul_ι,
    mul_assoc (ι (euclideanForm 3) z) (pseudoscalar 3), ← mul_assoc (ι (euclideanForm 3) z),
    ι_sq_scalar, dotProduct_self_eq_euclideanForm, pseudoscalar_mul_self, ← map_mul]
  congr 1; norm_num

/-- Left contraction of `x` with the dual of `embed36Bivec z` yields `-(x ⬝ᵥ z)`. -/
theorem leftContract_pseudoscalarDual_embed36Bivec (x z : Fin 3 → ℝ) :
    leftContract x (pseudoscalarDual (embed36Bivec z)) =
      algebraMap ℝ (GeometricAlgebra 3) (-(x ⬝ᵥ z)) := by
  rw [embed36Bivec_def, pseudoscalarDual_pseudoscalarDual, leftContract_smul, leftContract_ι,
    Algebra.smul_def, ← map_mul]
  congr 1; norm_num

/-- In $\mathbb{G}_3$, the dualized exterior product `(x ∧ z_GA)*` equals `-(x ⬝ᵥ z)`. -/
theorem extMul_embed36Bivec_dual (x z : Fin 3 → ℝ) :
    (equivExterior (euclideanForm 3)).symm
        (ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm 3) (embed36Bivec z)) *
        pseudoscalar 3 =
      algebraMap ℝ (GeometricAlgebra 3) (-(x ⬝ᵥ z)) := by
  rw [equivExterior_symm_ι_mul_mul_pseudoscalar, leftContract_pseudoscalarDual_embed36Bivec]

/-- Equivalent form of `(x ∧ z_GA)* = -(x ⬝ᵥ z)` expressed via `pseudoscalarDual` and `extMul`. -/
theorem pseudoscalarDual_extMul_embed36 (x z : Fin 3 → ℝ) :
    pseudoscalarDual (extMul (embed36Vec x) (embed36Bivec z)) =
      algebraMap ℝ (GeometricAlgebra 3) (-(x ⬝ᵥ z)) := by
  rw [pseudoscalarDual_def, extMul_def, embed36Vec_def, equivExterior_ι]
  exact extMul_embed36Bivec_dual x z

private theorem so3_dotProduct' (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
  have hTR : R.1ᵀ * R.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
  rw [← Matrix.vecMul_transpose R.1 u, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hTR,
    Matrix.one_mulVec]

/-- `invariants36` is invariant under the diagonal $SO(3)$ action `so3Action36`. -/
@[simp] theorem invariants36_so3Action36 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    invariants36 (so3Action36 R q) = invariants36 q := by
  simp only [invariants36_def, so3Action36_def, so3_dotProduct']

private theorem exists_ortho_unit3 (u : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  by_cases h01 : u 0 ^ 2 + u 1 ^ 2 = 0
  · have h0 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
    refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h0]
  · let r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hrne : r ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h01))).ne'
    have hrsq : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨r⁻¹ • ![-u 1, u 0, 0], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [hrne]; nlinarith [hrsq]
    · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring

private theorem frame_transfer_so3 {u₁ v₁ u₂ v₂ : Fin 3 → ℝ}
    (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hv₁ : v₁ ⬝ᵥ v₁ = 1) (huv₁ : u₁ ⬝ᵥ v₁ = 0)
    (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hv₂ : v₂ ⬝ᵥ v₂ = 1) (huv₂ : u₂ ⬝ᵥ v₂ = 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.1 *ᵥ u₁ = u₂ ∧ R.1 *ᵥ v₁ = v₂ := by
  let A₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame u₁ v₁, ofFrame_mem_iff.mpr ⟨hu₁, hv₁, huv₁⟩⟩
  let A₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame u₂ v₂, ofFrame_mem_iff.mpr ⟨hu₂, hv₂, huv₂⟩⟩
  have hinv : A₁⁻¹.1 * A₁.1 = 1 := congrArg Subtype.val (inv_mul_cancel A₁)
  have hact (w : Fin 3 → ℝ) :
      ((A₂ * A₁⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix _ _ ℝ) *ᵥ (A₁.1 *ᵥ w) =
        A₂.1 *ᵥ w := by
    change (A₂.1 * A₁⁻¹.1) *ᵥ (A₁.1 *ᵥ w) = A₂.1 *ᵥ w
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.mul_one]
  refine ⟨A₂ * A₁⁻¹, ?_, ?_⟩
  · simpa [A₁, A₂, ofFrame_mulVec_vec3] using hact ![1, 0, 0]
  · simpa [A₁, A₂, ofFrame_mulVec_vec3] using hact ![0, 1, 0]

private theorem vec3_dot_self_eq_zero_iff (v : Fin 3 → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct_self_eq_euclideanForm, euclideanForm_eq_zero_iff]

private theorem normK_eq_of_dot_eq {u v : Fin 3 → ℝ} (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    normK u = normK v := by
  have hsq (w : Fin 3 → ℝ) : ∑ i : Fin 3, (w i) ^ 2 = w ⬝ᵥ w := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ sq _
  rw [normK_def, normK_def, hsq u, hsq v, h]

private theorem unitize_normK_dot {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((normK v)⁻¹ • v) ⬝ᵥ ((normK v)⁻¹ • v) = 1 := by
  have hne : normK v ≠ 0 := normK_ne_zero_iff.mpr hv
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← normK_sq]; field_simp [hne]

/-- Orbit-separating completeness of `invariants36` on $M/SO(3)$: two points lie in the same
$SO(3)$ orbit if and only if they have the same three invariants. -/
theorem exists_so3Action36_eq_iff_invariants36_eq (q₁ q₂ : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, so3Action36 R q₁ = q₂) ↔
      invariants36 q₁ = invariants36 q₂ := by
  constructor
  · rintro ⟨R, rfl⟩; exact (invariants36_so3Action36 R q₁).symm
  · intro hinv
    rcases q₁ with ⟨x₁, z₁⟩; rcases q₂ with ⟨x₂, z₂⟩
    have hx : x₁ ⬝ᵥ x₁ = x₂ ⬝ᵥ x₂ := congrArg Prod.fst hinv
    have hz : z₁ ⬝ᵥ z₁ = z₂ ⬝ᵥ z₂ := neg_injective (congrArg (fun p ↦ p.2.1) hinv)
    have hxz : x₁ ⬝ᵥ z₁ = x₂ ⬝ᵥ z₂ := neg_injective (congrArg (fun p ↦ p.2.2) hinv)
    by_cases hx1 : x₁ = 0
    · have hx2 : x₂ = 0 := (vec3_dot_self_eq_zero_iff x₂).mp (by simpa [hx1] using hx.symm)
      by_cases hz1 : z₁ = 0
      · have hz2 : z₂ = 0 := (vec3_dot_self_eq_zero_iff z₂).mp (by simpa [hz1] using hz.symm)
        exact ⟨1, by simp [so3Action36_def, hx1, hx2, hz1, hz2]⟩
      · have hz2 : z₂ ≠ 0 := fun h ↦ hz1 ((vec3_dot_self_eq_zero_iff z₁).mp (by simp [hz, h]))
        have hnr := normK_eq_of_dot_eq hz
        have hu₁ := unitize_normK_dot hz1; have hu₂ := unitize_normK_dot hz2
        obtain ⟨v₁, hv₁, huv₁⟩ := exists_ortho_unit3 ((normK z₁)⁻¹ • z₁)
        obtain ⟨v₂, hv₂, huv₂⟩ := exists_ortho_unit3 ((normK z₂)⁻¹ • z₂)
        obtain ⟨R, hRu, _⟩ := frame_transfer_so3 hu₁ hv₁ huv₁ hu₂ hv₂ huv₂
        refine ⟨R, Prod.ext (by simp [so3Action36_fst, hx1, hx2]) ?_⟩
        rw [so3Action36_snd, show z₁ = normK z₁ • ((normK z₁)⁻¹ • z₁) from by
            simp [smul_smul, mul_inv_cancel₀ (normK_ne_zero_iff.mpr hz1)],
          Matrix.mulVec_smul, hRu, hnr, smul_smul,
          mul_inv_cancel₀ (normK_ne_zero_iff.mpr hz2), one_smul]
    · have hx2 : x₂ ≠ 0 := fun h ↦ hx1 ((vec3_dot_self_eq_zero_iff x₁).mp (by simp [hx, h]))
      have hrx := normK_eq_of_dot_eq hx
      let u₁ := (normK x₁)⁻¹ • x₁; let u₂ := (normK x₂)⁻¹ • x₂
      have hu₁ : u₁ ⬝ᵥ u₁ = 1 := unitize_normK_dot hx1
      have hu₂ : u₂ ⬝ᵥ u₂ = 1 := unitize_normK_dot hx2
      have hx1_eq : x₁ = normK x₁ • u₁ := by
        simp [u₁, smul_smul, mul_inv_cancel₀ (normK_ne_zero_iff.mpr hx1)]
      have hx2_eq : x₂ = normK x₂ • u₂ := by
        simp [u₂, smul_smul, mul_inv_cancel₀ (normK_ne_zero_iff.mpr hx2)]
      let c := u₁ ⬝ᵥ z₁
      have hc2 : u₂ ⬝ᵥ z₂ = c := by simp only [c, u₁, u₂, smul_dotProduct, smul_eq_mul, hrx, hxz]
      let w₁ := z₁ - c • u₁; let w₂ := z₂ - c • u₂
      have huw₁ : u₁ ⬝ᵥ w₁ = 0 := by simp [w₁, dotProduct_sub, dotProduct_smul, hu₁, c]
      have huw₂ : u₂ ⬝ᵥ w₂ = 0 := by simp [w₂, dotProduct_sub, dotProduct_smul, hu₂, hc2]
      have hw_dot : w₁ ⬝ᵥ w₁ = w₂ ⬝ᵥ w₂ := by
        simp only [w₁, w₂, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hu₁, hu₂, hz, dotProduct_comm z₁ u₁, dotProduct_comm z₂ u₂, hc2, c]
      by_cases hw1 : w₁ = 0
      · have hw2 : w₂ = 0 :=
          (vec3_dot_self_eq_zero_iff w₂).mp (by simpa [hw1] using hw_dot.symm)
        obtain ⟨v₁, hv₁, huv₁⟩ := exists_ortho_unit3 u₁
        obtain ⟨v₂, hv₂, huv₂⟩ := exists_ortho_unit3 u₂
        obtain ⟨R, hRu, _⟩ := frame_transfer_so3 hu₁ hv₁ huv₁ hu₂ hv₂ huv₂
        refine ⟨R, Prod.ext ?_ ?_⟩
        · rw [so3Action36_fst, hx1_eq, hx2_eq, Matrix.mulVec_smul, hRu, hrx]
        · rw [so3Action36_snd, sub_eq_zero.mp hw1, sub_eq_zero.mp hw2, Matrix.mulVec_smul, hRu]
      · have hw2 : w₂ ≠ 0 :=
          fun h ↦ hw1 ((vec3_dot_self_eq_zero_iff w₁).mp (by simp [hw_dot, h]))
        have hsw := normK_eq_of_dot_eq hw_dot
        let v₁ := (normK w₁)⁻¹ • w₁; let v₂ := (normK w₂)⁻¹ • w₂
        have hv₁ : v₁ ⬝ᵥ v₁ = 1 := unitize_normK_dot hw1
        have hv₂ : v₂ ⬝ᵥ v₂ = 1 := unitize_normK_dot hw2
        have huv₁ : u₁ ⬝ᵥ v₁ = 0 := by simp [v₁, dotProduct_smul, huw₁]
        have huv₂ : u₂ ⬝ᵥ v₂ = 0 := by simp [v₂, dotProduct_smul, huw₂]
        obtain ⟨R, hRu, hRv⟩ := frame_transfer_so3 hu₁ hv₁ huv₁ hu₂ hv₂ huv₂
        refine ⟨R, Prod.ext ?_ ?_⟩
        · rw [so3Action36_fst, hx1_eq, hx2_eq, Matrix.mulVec_smul, hRu, hrx]
        · have hz1_eq : z₁ = c • u₁ + normK w₁ • v₁ := by
            simp [v₁, w₁, smul_smul, mul_inv_cancel₀ (normK_ne_zero_iff.mpr hw1)]
          have hz2_eq : z₂ = c • u₂ + normK w₂ • v₂ := by
            simp [v₂, w₂, smul_smul, mul_inv_cancel₀ (normK_ne_zero_iff.mpr hw2)]
          rw [so3Action36_snd]; dsimp only
          rw [hz1_eq, hz2_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hRu, Matrix.mulVec_smul,
            hRv, hsw]

/-- Explicit formulas for the three $M/SO(3)$ invariants along `canonicalGeodesic36 K D C₃ t`
for any `K ≠ 0`. -/
theorem invariants36_canonicalGeodesic36 {K : ℝ} (hK : K ≠ 0) (D C₃ t : ℝ) :
    invariants36 (canonicalGeodesic36 K D C₃ t) =
      (-(2 * D ^ 2 / K ^ 2) * (Real.cos (K * t) - 1) + C₃ ^ 2 * t ^ 2,
       -(D ^ 2 / (4 * K ^ 4)) *
         (-D ^ 2 * Real.cos (K * t) ^ 2 +
           (2 * K ^ 2 * t ^ 2 - 8) * C₃ ^ 2 * Real.cos (K * t) -
           2 * K * t * (4 * C₃ ^ 2 + D ^ 2) * Real.sin (K * t) +
           (2 * K ^ 2 * t ^ 2 + 8) * C₃ ^ 2 +
           D ^ 2 * (K ^ 2 * t ^ 2 + 1)),
       (D ^ 2 * C₃ / (2 * K ^ 3)) *
         (K ^ 2 * t ^ 2 + K * t * Real.sin (K * t) - 4 + 4 * Real.cos (K * t))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [invariants36_fst, canonicalGeodesic36_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hK]; ring_nf; simp only [Real.sin_sq]; ring
  · simp only [invariants36_snd_fst, canonicalGeodesic36_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hK]; ring_nf; simp only [Real.sin_sq]; ring
  · simp only [invariants36_snd_snd, canonicalGeodesic36_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hK]; ring_nf; simp only [Real.sin_sq]; ring

/-! ### 4. Five-Step Geodesic Steering and Explicit Target Example -/

/-- Three-vector flag basis `(x, z, x ⨯₃ z)` associated with `q = (x, z) ∈ ℝ³ × ℝ³`. -/
def flagBasis36 (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  ![q.1, q.2, q.1 ⨯₃ q.2]
/-- Definitional unfolding of `flagBasis36`. -/
theorem flagBasis36_def (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    flagBasis36 q = ![q.1, q.2, q.1 ⨯₃ q.2] := by rfl
/-- First vector of `flagBasis36 q` is `q.1`. -/
@[simp] theorem flagBasis36_zero (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : flagBasis36 q 0 = q.1 := by rfl
/-- Second vector of `flagBasis36 q` is `q.2`. -/
@[simp] theorem flagBasis36_one (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : flagBasis36 q 1 = q.2 := by rfl
/-- Third vector of `flagBasis36 q` is `q.1 ⨯₃ q.2`. -/
@[simp] theorem flagBasis36_two (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    flagBasis36 q 2 = q.1 ⨯₃ q.2 := by rfl

private theorem ext_ι_anticomm (a b : Fin 3 → ℝ) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
      -(ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a) := by
  have h : (ExteriorAlgebra.ι ℝ a + ExteriorAlgebra.ι ℝ b) *
      (ExteriorAlgebra.ι ℝ a + ExteriorAlgebra.ι ℝ b) = 0 := by
    rw [← map_add]; exact ExteriorAlgebra.ι_sq_zero (a + b)
  rw [mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- In $\mathbb{G}_3$, the 3-blade `wedgeVecs ![u, v, w]` equals the scalar triple product times
the pseudoscalar $I_3$. -/
theorem wedgeVecs_fin_three (u v w : Fin 3 → ℝ) :
    wedgeVecs ![u, v, w] = (w ⬝ᵥ (u ⨯₃ v)) • pseudoscalar 3 := by
  have hw2 : wedgeVecs ![u, v, w] = extMul (ι (euclideanForm 3) w) (wedge2 u v) := by
    apply (equivExterior (euclideanForm 3)).injective
    rw [equivExterior_wedgeVecs, equivExterior_extMul, equivExterior_ι, ← wedgeVecs_fin_two,
      equivExterior_wedgeVecs]
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      Matrix.cons_val_zero, Matrix.vecTail]
    calc ExteriorAlgebra.ι ℝ u * (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w)
        = -(ExteriorAlgebra.ι ℝ u * (ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ v)) := by
          rw [ext_ι_anticomm v w]; noncomm_ring
      _ = -(-(ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ u) * ExteriorAlgebra.ι ℝ v) := by
          rw [← mul_assoc, ext_ι_anticomm u w]
      _ = ExteriorAlgebra.ι ℝ w * (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) := by
          noncomm_ring
  have hmul : extMul (ι (euclideanForm 3) w) (wedge2 u v) * pseudoscalar 3 =
      algebraMap ℝ (GeometricAlgebra 3) (-(w ⬝ᵥ (u ⨯₃ v))) := by
    rw [extMul_def, equivExterior_ι, equivExterior_symm_ι_mul_mul_pseudoscalar]
    have hd : pseudoscalarDual (wedge2 u v) = (-1 : ℝ) • ι (euclideanForm 3) (u ⨯₃ v) := by
      rw [crossProduct_eq_neg_dual_wedge2, neg_one_smul, neg_neg]
    rw [hd, leftContract_smul, leftContract_ι, Algebra.smul_def, ← map_mul]
    congr 1; ring
  have hcancel := congrArg (· * pseudoscalar 3) hmul
  rw [mul_assoc, pseudoscalar_mul_self] at hcancel
  have hI2 : algebraMap ℝ (GeometricAlgebra 3) ((-1 : ℝ) ^ (3 : ℕ).choose 2) = -1 := by norm_num
  rw [hI2, mul_neg_one, ← Algebra.smul_def, neg_smul] at hcancel
  rw [hw2]; exact neg_injective hcancel

/-- Whenever `q.1 ⨯₃ q.2 ≠ 0`, the flag basis `flagBasis36 q` is linearly independent. -/
theorem linearIndependent_flagBasis36 {q : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hcr : q.1 ⨯₃ q.2 ≠ 0) : LinearIndependent ℝ (flagBasis36 q) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • q.1 + g 1 • q.2 + g 2 • (q.1 ⨯₃ q.2) = 0 := by
    simpa [flagBasis36_def, Fin.sum_univ_three] using hg
  have hcr_pos : (q.1 ⨯₃ q.2) ⬝ᵥ (q.1 ⨯₃ q.2) ≠ 0 := mt (vec3_dot_self_eq_zero_iff _).mp hcr
  have hg2 : g 2 = 0 := by
    have hd := congrArg (fun v ↦ v ⬝ᵥ (q.1 ⨯₃ q.2)) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, dot_self_cross,
      dot_cross_self, mul_zero, add_zero, zero_add] at hd
    exact (mul_eq_zero.mp hd).resolve_right hcr_pos
  have hsum01 : g 0 • q.1 + g 1 • q.2 = 0 := by simpa [hg2] using hsum
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun v ↦ q.1 ⨯₃ v) hsum01
    simp only [map_add, map_smul, cross_self, smul_zero, zero_add, map_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hcr
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun v ↦ v ⨯₃ q.2) hsum01
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, add_zero, map_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hcr
  intro i; fin_cases i <;> assumption

/-- Explicit constructive rotor `algorRotor (flagBasis36 q_o) (flagBasis36 q_t)` aligning two
non-degenerate $(3,6)$ states in the same $SO(3)$ orbit. -/
noncomputable def steeringRotor36 (q_o q_t : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    spinGroup (euclideanForm 3) :=
  algorRotor (flagBasis36 q_o) (flagBasis36 q_t)

/-- Definitional unfolding of `steeringRotor36`. -/
theorem steeringRotor36_def (q_o q_t : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    steeringRotor36 q_o q_t = algorRotor (flagBasis36 q_o) (flagBasis36 q_t) := by rfl

/-- When two points share `invariants36` and `q_t.1 ⨯₃ q_t.2 ≠ 0`, `steeringRotor36 q_o q_t`
maps `q_o` onto `q_t` both under `so3Action36` and under $\mathrm{Spin}(3)$ conjugation. -/
theorem so3Action36_steeringRotor36 {q_o q_t : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hinv : invariants36 q_o = invariants36 q_t) (hcr : q_t.1 ⨯₃ q_t.2 ≠ 0) :
    so3Action36 (spinToMatrixSO 3 (steeringRotor36 q_o q_t)) q_o = q_t ∧
      spinConj (steeringRotor36 q_o q_t) (embed36 q_o) = embed36 q_t := by
  have hx : q_o.1 ⬝ᵥ q_o.1 = q_t.1 ⬝ᵥ q_t.1 := congrArg Prod.fst hinv
  have hz : q_o.2 ⬝ᵥ q_o.2 = q_t.2 ⬝ᵥ q_t.2 := neg_injective (congrArg (fun p ↦ p.2.1) hinv)
  have hxz : q_o.1 ⬝ᵥ q_o.2 = q_t.1 ⬝ᵥ q_t.2 := neg_injective (congrArg (fun p ↦ p.2.2) hinv)
  have hcr_dot : (q_o.1 ⨯₃ q_o.2) ⬝ᵥ (q_o.1 ⨯₃ q_o.2) =
      (q_t.1 ⨯₃ q_t.2) ⬝ᵥ (q_t.1 ⨯₃ q_t.2) := by
    rw [cross_dot_cross, cross_dot_cross, hx, hz, dotProduct_comm q_o.2 q_o.1,
      dotProduct_comm q_t.2 q_t.1, hxz]
  have hcr_o : q_o.1 ⨯₃ q_o.2 ≠ 0 := fun h ↦
    hcr ((vec3_dot_self_eq_zero_iff _).mp (by simpa [h] using hcr_dot.symm))
  have hdot : ∀ i j, flagBasis36 q_o i ⬝ᵥ flagBasis36 q_o j =
      flagBasis36 q_t i ⬝ᵥ flagBasis36 q_t j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [hx, hz, hxz, hcr_dot, dotProduct_comm q_o.2 q_o.1, dotProduct_comm q_t.2 q_t.1,
        dot_self_cross, dot_cross_self, dotProduct_comm (q_o.1 ⨯₃ q_o.2),
        dotProduct_comm (q_t.1 ⨯₃ q_t.2)]
  have hw : wedgeVecs (flagBasis36 q_o) = wedgeVecs (flagBasis36 q_t) := by
    rw [flagBasis36_def, flagBasis36_def, wedgeVecs_fin_three, wedgeVecs_fin_three, hcr_dot]
  have hact := spinVectorAction_algorRotor_eq
    (linearIndependent_flagBasis36 hcr_o) (linearIndependent_flagBasis36 hcr) hdot hw
  have hq : so3Action36 (spinToMatrixSO 3 (steeringRotor36 q_o q_t)) q_o = q_t :=
    Prod.ext (by rw [so3Action36_fst, spinToMatrixSO_mulVec, steeringRotor36_def]; exact hact 0)
      (by rw [so3Action36_snd, spinToMatrixSO_mulVec, steeringRotor36_def]; exact hact 1)
  exact ⟨hq, by rw [spinConj_embed36, hq]⟩

/-- General five-step $(3,6)$ geodesic steering theorem: given `K > 0`, `D² + C₃² = 1`, and time
`T` matching the $M/SO(3)$ invariants of `q_t`, there exist `R ∈ SO(3)` and a lifted rotor
`s ∈ Spin(3)` whose rotated canonical geodesic is a unit-speed normal sub-Riemannian extremal
from `0` at `t = 0` to `q_t` at `t = T`. -/
theorem exists_geodesic36_steering {K D C₃ T : ℝ} {q_t : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hK : 0 < K) (hlevel : D ^ 2 + C₃ ^ 2 = 1)
    (hinv : invariants36 (canonicalGeodesic36 K D C₃ T) = invariants36 q_t) :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (s : spinGroup (euclideanForm 3)),
      spinToMatrixSO 3 s = R ∧
      let q_steer := fun t ↦ so3Action36 R (canonicalGeodesic36 K D C₃ t)
      let p_steer := fun t ↦ (canonicalCovector36 K D C₃ t).comp (so3CLM36 R⁻¹)
      TauCeti.IsNormalSubRiemannianExtremalOn frame36 q_steer p_steer Set.univ ∧
        (∀ t, TauCeti.subRiemannianHamiltonian frame36 (q_steer t) (p_steer t) = 1 / 2) ∧
        q_steer 0 = 0 ∧ q_steer T = q_t ∧
        (∀ t, embed36 (q_steer t) = spinConj s (canonicalGeodesic36GA K D C₃ t)) := by
  obtain ⟨R, hR⟩ := (exists_so3Action36_eq_iff_invariants36_eq _ _).mpr hinv
  obtain ⟨s, hs⟩ := spinToMatrixSO_surjective 3 R
  obtain ⟨hext, hham, hq0⟩ := isNormalExtremal_canonicalGeodesic36 hK hlevel
  obtain ⟨hext', hham', hq0'⟩ := isNormalExtremal_so3Action36 R hext
  refine ⟨R, s, hs, hext', fun t ↦ (hham' t).trans (hham t), hq0' hq0, hR, fun t ↦ ?_⟩
  rw [← hs, ← spinConj_embed36, embed36_canonicalGeodesic36]

/-- Constructive five-step $(3,6)$ geodesic steering theorem via `algorRotor`: when
`q_t.1 ⨯₃ q_t.2 ≠ 0`, the explicit rotor `s := steeringRotor36 (canonicalGeodesic36 K D C₃ T) q_t`
and its matrix `R := spinToMatrixSO 3 s` steer the canonical geodesic from `0` at `t = 0` to `q_t`
at `t = T` as a unit-speed normal sub-Riemannian extremal. -/
theorem geodesic36_steering_constructive {K D C₃ T : ℝ} {q_t : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hK : 0 < K) (hlevel : D ^ 2 + C₃ ^ 2 = 1)
    (hinv : invariants36 (canonicalGeodesic36 K D C₃ T) = invariants36 q_t)
    (hcr : q_t.1 ⨯₃ q_t.2 ≠ 0) :
    let s := steeringRotor36 (canonicalGeodesic36 K D C₃ T) q_t
    let R := spinToMatrixSO 3 s
    let q_steer := fun t ↦ so3Action36 R (canonicalGeodesic36 K D C₃ t)
    let p_steer := fun t ↦ (canonicalCovector36 K D C₃ t).comp (so3CLM36 R⁻¹)
    TauCeti.IsNormalSubRiemannianExtremalOn frame36 q_steer p_steer Set.univ ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame36 (q_steer t) (p_steer t) = 1 / 2) ∧
      q_steer 0 = 0 ∧ q_steer T = q_t ∧
      (∀ t, embed36 (q_steer t) = spinConj s (canonicalGeodesic36GA K D C₃ t)) := by
  intro s R q_steer p_steer
  obtain ⟨hext, hham, hq0⟩ := isNormalExtremal_canonicalGeodesic36 hK hlevel
  obtain ⟨hext', hham', hq0'⟩ := isNormalExtremal_so3Action36 R hext
  obtain ⟨hR, _⟩ := so3Action36_steeringRotor36 hinv hcr
  refine ⟨hext', fun t ↦ (hham' t).trans (hham t), hq0' hq0, hR, fun t ↦ ?_⟩
  rw [show q_steer t = so3Action36 (spinToMatrixSO 3 s) (canonicalGeodesic36 K D C₃ t) from rfl,
    ← spinConj_embed36, embed36_canonicalGeodesic36]

/-- The concrete $(3,6)$ target point `(![2, -1, 3], ![-2, 2, 1])`. -/
def example51Target : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![2, -1, 3], ![-2, 2, 1])

/-- Definitional unfolding of `example51Target`. -/
theorem example51Target_def : example51Target = (![2, -1, 3], ![-2, 2, 1]) := by rfl

/-- $\mathbb{G}_3$ multivector expansion of `example51Target` as
$2 e_1 - e_2 + 3 e_3 + e_1 \wedge e_2 - 2 e_1 \wedge e_3 - 2 e_2 \wedge e_3$. -/
theorem embed36_example51Target :
    embed36 example51Target =
      (2 : ℝ) • eVec 3 0 - eVec 3 1 + (3 : ℝ) • eVec 3 2 +
        wedge2 (stdVec 3 0) (stdVec 3 1) -
        (2 : ℝ) • wedge2 (stdVec 3 0) (stdVec 3 2) -
        (2 : ℝ) • wedge2 (stdVec 3 1) (stdVec 3 2) := by
  rw [embed36_def, embed36Vec_eq_sum, embed36Bivec_eq_sum, example51Target_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_smul, neg_smul, wedge2_swap (stdVec 3 2) (stdVec 3 0), smul_neg,
    sub_eq_add_neg]
  abel

/-- The three $M/SO(3)$ invariants of `example51Target` equal `(14, -9, 3)`. -/
theorem invariants36_example51Target : invariants36 example51Target = (14, -9, 3) := by
  simp only [invariants36_def, example51Target_def, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- The vector and bivector-dual components of `example51Target` have nonzero cross product. -/
theorem example51Target_cross_ne_zero : example51Target.1 ⨯₃ example51Target.2 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [example51Target_def, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0
  norm_num at h0

/-- The flag basis `flagBasis36 example51Target` is linearly independent over `ℝ`. -/
theorem linearIndependent_flagBasis36_example51Target :
    LinearIndependent ℝ (flagBasis36 example51Target) :=
  linearIndependent_flagBasis36 example51Target_cross_ne_zero

end Papers.arxiv_2111_11088
