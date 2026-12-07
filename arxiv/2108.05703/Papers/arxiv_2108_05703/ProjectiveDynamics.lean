module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukund Madhav Mishra, Rachna Aggarwal,
   "Group of isometries of the Hilbert ball equipped with the Caratheodory metric",
   arXiv:2108.05703, https://arxiv.org/abs/2108.05703. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2108_05703.CaratheodoryAut
public import Papers.arxiv_2108_05703.PontryaginGroup

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Projective Action `G → Aut(B)`, Hayden–Suffridge Theorem, and Dynamical Types

This module formalizes the fractional-linear homomorphism $\phi : G \to \mathrm{Aut}(B)$ and the
induced isomorphism $\widetilde{\phi} : G / Z(G) \xrightarrow{\sim} \mathrm{Aut}(B)$, the continuous
extension of Hilbert-ball automorphisms to the closed unit ball $\overline{B}$ together with the
projective eigenvector characterization of fixed points, the Hayden–Suffridge boundary fixed-point
theorem, and the elliptic / hyperbolic / parabolic dynamical classification (including normal and
involutory elements of $G$), following Sections 2 and 3 of Mukund Madhav Mishra and Rachna Aggarwal,
*"Group of isometries of Hilbert ball equipped with the Carathéodory metric"*, `arXiv:2108.05703v2`.

## Main declarations

* `Papers.arxiv_2108_05703.kreinMoebiusDenom`, `Papers.arxiv_2108_05703.kreinMoebiusMap`:
  denominator and fractional-linear Möbius action $\widetilde{T}(x)$ of $T \in G$ on $H$,
  satisfying the fundamental Krein–ball identity on `Metric.closedBall (0 : H) 1`.
* `Papers.arxiv_2108_05703.kreinToBallAut`, `Papers.arxiv_2108_05703.kreinToBallAut_surjective`,
  `Papers.arxiv_2108_05703.kreinToBallAut_ker_eq_center`,
  `Papers.arxiv_2108_05703.kreinQuotientCenterEquiv`: surjective group homomorphism
  $\phi : G \to \mathrm{Aut}(B)$ with kernel $Z(G)$ and quotient isomorphism
  $G / Z(G) \simeq_* \mathrm{Aut}(B)$.
* `Papers.arxiv_2108_05703.HilbertBallAut.closedBallExtend`,
  `Papers.arxiv_2108_05703.closedBallExtend_kreinCanonical_zero_eq_self_iff`: unique continuous
  extension of $g \in \mathrm{Aut}(B)$ to $\overline{B}$ and equivalence between fixed points
  $x \in \overline{B}$ and eigenvectors $(x, 1)$ in $H \oplus \mathbb{C}$.
* `Papers.arxiv_2108_05703.HilbertBallAut.closedBallFixedPoints_nonempty`,
  `Papers.arxiv_2108_05703.HilbertBallAut.hayden_suffridge`: every $g \in \mathrm{Aut}(B)$ has a
  fixed point in $\overline{B}$, and if $g$ has no fixed point in $B$, its fixed-point set in
  $\overline{B}$ consists of one or two points on $\partial B$.
* `Papers.arxiv_2108_05703.HilbertBallAut.IsElliptic`,
  `Papers.arxiv_2108_05703.HilbertBallAut.IsHyperbolic`,
  `Papers.arxiv_2108_05703.HilbertBallAut.IsParabolic`,
  `Papers.arxiv_2108_05703.IsEllipticKrein`, `Papers.arxiv_2108_05703.IsHyperbolicKrein`,
  `Papers.arxiv_2108_05703.IsParabolicKrein`,
  `Papers.arxiv_2108_05703.HilbertBallAut.trichotomy`,
  `Papers.arxiv_2108_05703.isHyperbolicKrein_of_isStarNormal`,
  `Papers.arxiv_2108_05703.isEllipticKrein_of_mul_self_eq_one`,
  `Papers.arxiv_2108_05703.exists_elliptic_hyperbolic_parabolic_l2`: exclusive dynamical
  trichotomy, hyperbolicity of normal elements with $\xi \neq 0$, ellipticity of involutory
  elements, and concrete witnesses of all three types on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`):
* Section 2, Theorem 2.1 and Remark 1 (lines 79–99): `kreinMoebiusMap`, `kreinToBallAut`,
  `kreinToBallAut_surjective`, `kreinToBallAut_ker_eq_center`, `kreinQuotientCenterEquiv`.
* Section 3, Theorem 3.2 and dynamical definitions/observation (lines 154–166):
  `HilbertBallAut.closedBallExtend`, `closedBallExtend_kreinCanonical_zero_eq_self_iff`,
  `HilbertBallAut.hayden_suffridge`, `HilbertBallAut.IsElliptic`, `HilbertBallAut.IsHyperbolic`,
  `HilbertBallAut.IsParabolic`, `IsEllipticKrein`, `IsHyperbolicKrein`, `IsParabolicKrein`,
  `HilbertBallAut.trichotomy`, `kreinIsometryGroup_trichotomy`.
* Section 3, Theorem 3.6(4) (line 281) and Proposition 3.8(4) (line 330):
  `isHyperbolicKrein_of_isStarNormal`, `isEllipticKrein_of_mul_self_eq_one`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Metric Set
open scoped ComplexConjugate NNReal Topology

namespace Papers.arxiv_2108_05703

open InnerProductSpace

/-! ### Part 1: Projective Möbius action `G → Aut(B)` and `G / Z(G) ≃* Aut(B)` -/

section BoostNormHelpers
variable {H : Type*} [NormedAddCommGroup H]
/-- Strict norm inequality `‖ξ‖ < boostScalar ξ` for all `ξ : H`. -/
theorem norm_lt_boostScalar (ξ : H) : ‖ξ‖ < boostScalar ξ := by
  rw [← sq_lt_sq₀ (norm_nonneg ξ) (boostScalar_pos ξ).le, boostScalar_sq]; linarith
private lemma closedBall_zero_one_eq_ball_union_sphere :
    Metric.closedBall (0 : H) 1 = Metric.ball (0 : H) 1 ∪ Metric.sphere (0 : H) 1 :=
  (ball_union_sphere (x := (0 : H)) (ε := 1)).symm
end BoostNormHelpers

section InnerBoostHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- For every `ξ : H` and `x ∈ Metric.closedBall (0 : H) 1`, `inner ℂ ξ x + boostScalar ξ ≠ 0`. -/
theorem inner_add_boostScalar_ne_zero (ξ : H) {x : H} (hx : x ∈ Metric.closedBall (0 : H) 1) :
    inner ℂ ξ x + (boostScalar ξ : ℂ) ≠ 0 := by
  rw [mem_closedBall_zero_iff] at hx
  intro h0
  have heq : inner ℂ ξ x = -(boostScalar ξ : ℂ) := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖inner ℂ ξ x‖ = boostScalar ξ := by
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (boostScalar_pos ξ).le]
  have hcs : ‖inner ℂ ξ x‖ ≤ ‖ξ‖ :=
    (norm_inner_le_norm ξ x).trans (mul_le_of_le_one_right (norm_nonneg ξ) hx)
  linarith [norm_lt_boostScalar ξ]
end InnerBoostHelpers

section ProjectiveDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Scalar denominator `(T(x, 1))_2` of the fractional-linear action of `T : kreinIsometryGroup H`
at `x : H`. -/
def kreinMoebiusDenom (T : kreinIsometryGroup H) (x : H) : ℂ :=
  (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).2
/-- Definitional unfolding of `InnerProductSpace.kreinMoebiusDenom`. -/
theorem kreinMoebiusDenom_def (T : kreinIsometryGroup H) (x : H) :
    kreinMoebiusDenom T x = (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).2 := by rfl
/-- Fractional-linear Möbius map `T̃(x) = ((T(x, 1))_2)⁻¹ • (T(x, 1))_1` associated with
`T : kreinIsometryGroup H`. -/
def kreinMoebiusMap (T : kreinIsometryGroup H) (x : H) : H :=
  (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).2⁻¹ •
    (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).1
/-- Definitional unfolding of `InnerProductSpace.kreinMoebiusMap`. -/
theorem kreinMoebiusMap_def (T : kreinIsometryGroup H) (x : H) :
    kreinMoebiusMap T x =
      (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).2⁻¹ •
        (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (x, 1)))).1 := by rfl
@[simp, grind =] theorem kreinMoebiusDenom_one (x : H) :
    kreinMoebiusDenom (1 : kreinIsometryGroup H) x = 1 := by
  simp [kreinMoebiusDenom_def]
@[simp, grind =] theorem kreinMoebiusMap_one (x : H) :
    kreinMoebiusMap (1 : kreinIsometryGroup H) x = x := by
  simp [kreinMoebiusMap_def]
/-- Block formula for `kreinMoebiusDenom T` when `kreinOp T = kreinBlockCLM A ξ η a`. -/
theorem kreinMoebiusDenom_of_kreinBlockCLM {T : kreinIsometryGroup H}
    {A : H →L[ℂ] H} {ξ η : H} {a : ℂ} (hT : kreinOp T = kreinBlockCLM A ξ η a) (x : H) :
    kreinMoebiusDenom T x = inner ℂ η x + a := by
  simp [kreinMoebiusDenom_def, hT]
/-- Projective lift identity `kreinOp T (x, 1) = kreinMoebiusDenom T x • (kreinMoebiusMap T x, 1)`
whenever `kreinMoebiusDenom T x ≠ 0`. -/
theorem kreinOp_toLp_one_eq_smul {T : kreinIsometryGroup H} {x : H}
    (hd : kreinMoebiusDenom T x ≠ 0) :
    kreinOp T (WithLp.toLp 2 (x, 1)) =
      kreinMoebiusDenom T x • WithLp.toLp 2 (kreinMoebiusMap T x, 1) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_fst, kreinMoebiusMap_def,
      ← kreinMoebiusDenom_def, smul_inv_smul₀ hd]
  · simp [kreinMoebiusDenom_def]
/-- `kreinMoebiusMap T` is complex differentiable on `{x : H | kreinMoebiusDenom T x ≠ 0}`. -/
theorem differentiableOn_kreinMoebiusMap_of_ne_zero (T : kreinIsometryGroup H) :
    DifferentiableOn ℂ (kreinMoebiusMap T) {x : H | kreinMoebiusDenom T x ≠ 0} := by
  let emb : H → WithLp 2 (H × ℂ) := fun x ↦
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm (x, 1)
  have hemb : Differentiable ℂ emb :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.differentiable.comp
      (differentiable_id.prodMk (differentiable_const (1 : ℂ)))
  let vec : H → WithLp 2 (H × ℂ) := fun x ↦ kreinOp T (emb x)
  have hvec : Differentiable ℂ vec := (kreinOp T).differentiable.comp hemb
  have hnum : Differentiable ℂ (fun x ↦ WithLp.fstL 2 ℂ H ℂ (vec x)) :=
    (WithLp.fstL 2 ℂ H ℂ).differentiable.comp hvec
  have hden : Differentiable ℂ (fun x ↦ WithLp.sndL 2 ℂ H ℂ (vec x)) :=
    (WithLp.sndL 2 ℂ H ℂ).differentiable.comp hvec
  have heq : kreinMoebiusMap T = fun x ↦ (WithLp.sndL 2 ℂ H ℂ (vec x))⁻¹ •
      WithLp.fstL 2 ℂ H ℂ (vec x) := by ext x; rfl
  rw [heq]
  exact (hden.differentiableOn.inv fun _ hx ↦ hx).smul hnum.differentiableOn
end ProjectiveDefs

section ProjectiveHomomorphism
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Explicit block formula `(inner ℂ (a⁻¹ • (star A) ξ) x + a)⁻¹ • (A x + ξ)` for
`kreinMoebiusMap T` when `kreinOp T = kreinBlockCLM A ξ (a⁻¹ • (star A) ξ) a`. -/
theorem kreinMoebiusMap_of_kreinBlockCLM {T : kreinIsometryGroup H}
    {A : H →L[ℂ] H} {ξ : H} {a : ℂ}
    (hT : kreinOp T = kreinBlockCLM A ξ (a⁻¹ • (star A) ξ) a) (x : H) :
    kreinMoebiusMap T x = (inner ℂ (a⁻¹ • (star A) ξ) x + a)⁻¹ • (A x + ξ) := by
  simp [kreinMoebiusMap_def, hT]
/-- Explicit denominator formula for `kreinCanonical θ U ξ`. -/
@[simp, grind =] theorem kreinMoebiusDenom_kreinCanonical (θ : ℝ) (U : unitary (H →L[ℂ] H))
    (ξ x : H) :
    kreinMoebiusDenom (kreinCanonical θ U ξ) x =
      Complex.exp ((θ : ℂ) * Complex.I) * (inner ℂ ξ x + (boostScalar ξ : ℂ)) := by
  simp [kreinMoebiusDenom_def, kreinOp_kreinCanonical, inner_smul_left, mul_add]
/-- Explicit phase-independent Möbius formula for `kreinCanonical θ U ξ`. -/
@[simp, grind =] theorem kreinMoebiusMap_kreinCanonical (θ : ℝ) (U : unitary (H →L[ℂ] H))
    (ξ x : H) :
    kreinMoebiusMap (kreinCanonical θ U ξ) x =
      (inner ℂ ξ x + (boostScalar ξ : ℂ))⁻¹ •
        ((U : H →L[ℂ] H) (boostPosOp ξ x) + (U : H →L[ℂ] H) ξ) := by
  rw [kreinMoebiusMap_def, kreinOp_kreinCanonical]
  set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  simp only [smul_apply, kreinBlockCLM_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    mul_apply_eq_comp, one_smul, mul_one, smul_eq_mul, mul_inv, smul_smul]
  rw [mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ hc, mul_one]
/-- Left multiplication by a scalar phase `kreinPhase θ` leaves `kreinMoebiusMap` unchanged
everywhere on `H`. -/
@[simp] theorem kreinMoebiusMap_kreinPhase_mul (θ : ℝ) (T : kreinIsometryGroup H) (x : H) :
    kreinMoebiusMap (kreinPhase θ * T) x = kreinMoebiusMap T x := by
  rw [kreinMoebiusMap_def, kreinMoebiusMap_def, kreinOp_mul, kreinOp_kreinPhase]
  set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, WithLp.ofLp_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_inv, smul_smul]
  rw [mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ hc, mul_one]
/-- Nonvanishing of `kreinMoebiusDenom T x` on `Metric.closedBall (0 : H) 1`. -/
theorem kreinMoebiusDenom_ne_zero_of_mem_closedBall (T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    kreinMoebiusDenom T x ≠ 0 := by
  obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
  rw [kreinMoebiusDenom_kreinCanonical]
  exact mul_ne_zero (Complex.exp_ne_zero _) (inner_add_boostScalar_ne_zero ξ hx)
/-- Nonvanishing of `kreinMoebiusDenom T x` on the open unit ball `Metric.ball (0 : H) 1`. -/
theorem kreinMoebiusDenom_ne_zero_of_mem_ball (T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.ball (0 : H) 1) :
    kreinMoebiusDenom T x ≠ 0 :=
  kreinMoebiusDenom_ne_zero_of_mem_closedBall T (ball_subset_closedBall hx)
/-- **Fundamental Krein–ball sesquilinear identity**: for `T : kreinIsometryGroup H` and
`x, y ∈ Metric.closedBall (0 : H) 1`,
`1 - ⟪T̃ y, T̃ x⟫_ℂ = (1 - ⟪y, x⟫_ℂ) / (kreinMoebiusDenom T x * conj (kreinMoebiusDenom T y))`. -/
theorem one_sub_inner_kreinMoebiusMap (T : kreinIsometryGroup H) {x y : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) (hy : y ∈ Metric.closedBall (0 : H) 1) :
    1 - inner ℂ (kreinMoebiusMap T y) (kreinMoebiusMap T x) =
      (1 - inner ℂ y x) / (kreinMoebiusDenom T x * starRingEnd ℂ (kreinMoebiusDenom T y)) := by
  have hdx : kreinMoebiusDenom T x ≠ 0 := kreinMoebiusDenom_ne_zero_of_mem_closedBall T hx
  have hdy : kreinMoebiusDenom T y ≠ 0 := kreinMoebiusDenom_ne_zero_of_mem_closedBall T hy
  have hdy_conj : starRingEnd ℂ (kreinMoebiusDenom T y) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hdy
  have hform := kreinForm_kreinOp T (WithLp.toLp 2 (x, 1)) (WithLp.toLp 2 (y, 1))
  rw [kreinOp_toLp_one_eq_smul hdx, kreinOp_toLp_one_eq_smul hdy, kreinForm_smul_left,
    kreinForm_smul_right, kreinForm_toLp, kreinForm_toLp, map_one, mul_one] at hform
  rw [eq_div_iff (mul_ne_zero hdx hdy_conj)]
  linear_combination -hform
/-- **Diagonal Krein–ball norm identity**: for `T : kreinIsometryGroup H` and
`x ∈ Metric.closedBall (0 : H) 1`,
`1 - ‖kreinMoebiusMap T x‖ ^ 2 = (1 - ‖x‖ ^ 2) / ‖kreinMoebiusDenom T x‖ ^ 2`. -/
theorem one_sub_norm_kreinMoebiusMap_sq (T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    1 - ‖kreinMoebiusMap T x‖ ^ 2 = (1 - ‖x‖ ^ 2) / ‖kreinMoebiusDenom T x‖ ^ 2 := by
  have h := one_sub_inner_kreinMoebiusMap T hx hx
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact Complex.ofReal_injective (by push_cast; simpa only [← Complex.ofReal_pow] using h)
/-- `kreinMoebiusMap T` maps `Metric.ball (0 : H) 1` into itself. -/
theorem mapsTo_kreinMoebiusMap_ball (T : kreinIsometryGroup H) :
    MapsTo (kreinMoebiusMap T) (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) := fun x hx ↦ by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hd : 0 < ‖kreinMoebiusDenom T x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (kreinMoebiusDenom_ne_zero_of_mem_ball T hx))
  have hpos : 0 < 1 - ‖kreinMoebiusMap T x‖ ^ 2 := by
    rw [one_sub_norm_kreinMoebiusMap_sq T (ball_subset_closedBall hx)]
    exact div_pos (by nlinarith [norm_nonneg x]) hd
  rw [mem_ball_zero_iff]; by_contra hge; push Not at hge; nlinarith
/-- `kreinMoebiusMap T` maps `Metric.closedBall (0 : H) 1` into itself. -/
theorem mapsTo_kreinMoebiusMap_closedBall (T : kreinIsometryGroup H) :
    MapsTo (kreinMoebiusMap T) (Metric.closedBall (0 : H) 1) (Metric.closedBall (0 : H) 1) :=
  fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hnn : 0 ≤ 1 - ‖kreinMoebiusMap T x‖ ^ 2 := by
      rw [one_sub_norm_kreinMoebiusMap_sq T hx]
      exact div_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _)
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; nlinarith
/-- `kreinMoebiusMap T` maps the unit sphere `Metric.sphere (0 : H) 1` into itself. -/
theorem mapsTo_kreinMoebiusMap_sphere (T : kreinIsometryGroup H) :
    MapsTo (kreinMoebiusMap T) (Metric.sphere (0 : H) 1) (Metric.sphere (0 : H) 1) := fun x hx ↦ by
  have hxc : x ∈ Metric.closedBall (0 : H) 1 := sphere_subset_closedBall hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hsq : 1 - ‖kreinMoebiusMap T x‖ ^ 2 = 0 := by
    rw [one_sub_norm_kreinMoebiusMap_sq T hxc, hx1, one_pow, sub_self, zero_div]
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (kreinMoebiusMap T x)]
/-- Cocycle law for `kreinMoebiusDenom` on `Metric.closedBall (0 : H) 1`. -/
theorem kreinMoebiusDenom_mul (S T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    kreinMoebiusDenom (S * T) x =
      kreinMoebiusDenom T x * kreinMoebiusDenom S (kreinMoebiusMap T x) := by
  have hdx : kreinMoebiusDenom T x ≠ 0 := kreinMoebiusDenom_ne_zero_of_mem_closedBall T hx
  rw [kreinMoebiusDenom_def, kreinOp_mul, mul_apply_eq_comp,
    kreinOp_toLp_one_eq_smul hdx, map_smul, WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul,
    ← kreinMoebiusDenom_def]
/-- Composition law `kreinMoebiusMap (S * T) x = kreinMoebiusMap S (kreinMoebiusMap T x)` on
`Metric.closedBall (0 : H) 1`. -/
theorem kreinMoebiusMap_mul (S T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    kreinMoebiusMap (S * T) x = kreinMoebiusMap S (kreinMoebiusMap T x) := by
  have hdx : kreinMoebiusDenom T x ≠ 0 := kreinMoebiusDenom_ne_zero_of_mem_closedBall T hx
  have hdS : kreinMoebiusDenom S (kreinMoebiusMap T x) ≠ 0 :=
    kreinMoebiusDenom_ne_zero_of_mem_closedBall S (mapsTo_kreinMoebiusMap_closedBall T hx)
  have hdST : kreinMoebiusDenom (S * T) x ≠ 0 := by
    rw [kreinMoebiusDenom_mul S T hx]; exact mul_ne_zero hdx hdS
  have hlhs := kreinOp_toLp_one_eq_smul hdST
  rw [kreinOp_mul, mul_apply_eq_comp, kreinOp_toLp_one_eq_smul hdx, map_smul,
    kreinOp_toLp_one_eq_smul hdS, smul_smul, ← kreinMoebiusDenom_mul S T hx] at hlhs
  have hinj := smul_right_injective (WithLp 2 (H × ℂ)) hdST hlhs
  exact (Prod.mk.inj (WithLp.toLp_injective 2 hinj)).1.symm
/-- `kreinMoebiusMap T` is complex differentiable on `Metric.closedBall (0 : H) 1`. -/
theorem differentiableOn_kreinMoebiusMap_closedBall (T : kreinIsometryGroup H) :
    DifferentiableOn ℂ (kreinMoebiusMap T) (Metric.closedBall (0 : H) 1) :=
  (differentiableOn_kreinMoebiusMap_of_ne_zero T).mono
    fun _ hx ↦ kreinMoebiusDenom_ne_zero_of_mem_closedBall T hx
/-- `kreinMoebiusMap T` is complex differentiable on `Metric.ball (0 : H) 1`. -/
theorem differentiableOn_kreinMoebiusMap_ball (T : kreinIsometryGroup H) :
    DifferentiableOn ℂ (kreinMoebiusMap T) (Metric.ball (0 : H) 1) :=
  (differentiableOn_kreinMoebiusMap_closedBall T).mono ball_subset_closedBall
/-- `kreinMoebiusMap T` is continuous on `Metric.closedBall (0 : H) 1`. -/
theorem continuousOn_kreinMoebiusMap_closedBall (T : kreinIsometryGroup H) :
    ContinuousOn (kreinMoebiusMap T) (Metric.closedBall (0 : H) 1) :=
  (differentiableOn_kreinMoebiusMap_closedBall T).continuousOn
private def kreinToBallAutFun (T : kreinIsometryGroup H) : HilbertBallAut H :=
  HilbertBallAut.ofBiholomorphicOn
    (differentiableOn_kreinMoebiusMap_ball T)
    (differentiableOn_kreinMoebiusMap_ball T⁻¹)
    (mapsTo_kreinMoebiusMap_ball T)
    (mapsTo_kreinMoebiusMap_ball T⁻¹)
    (fun x hx ↦ by
      rw [← kreinMoebiusMap_mul T⁻¹ T (ball_subset_closedBall hx), inv_mul_cancel,
        kreinMoebiusMap_one])
    (fun x hx ↦ by
      rw [← kreinMoebiusMap_mul T T⁻¹ (ball_subset_closedBall hx), mul_inv_cancel,
        kreinMoebiusMap_one])
private lemma kreinToBallAutFun_coe_apply (T : kreinIsometryGroup H)
    (x : Metric.ball (0 : H) 1) :
    (kreinToBallAutFun T x : H) = kreinMoebiusMap T x :=
  HilbertBallAut.ofBiholomorphicOn_coe_apply _ _ _ _ _ _ x
/-- **Projective homomorphism `ϕ : G → Aut(B)`**: group homomorphism sending each
`T : kreinIsometryGroup H` to its fractional-linear automorphism of `Metric.ball (0 : H) 1`. -/
def kreinToBallAut : kreinIsometryGroup H →* HilbertBallAut H where
  toFun := kreinToBallAutFun
  map_one' := by
    ext x; rw [kreinToBallAutFun_coe_apply, kreinMoebiusMap_one, HilbertBallAut.one_apply]
  map_mul' S T := by
    ext x
    change (kreinToBallAutFun (S * T) x : H) =
      ((kreinToBallAutFun S * kreinToBallAutFun T) x : H)
    rw [HilbertBallAut.mul_apply, kreinToBallAutFun_coe_apply, kreinToBallAutFun_coe_apply,
      kreinToBallAutFun_coe_apply]
    exact kreinMoebiusMap_mul S T (ball_subset_closedBall x.2)
@[simp, grind =] theorem kreinToBallAut_coe_apply (T : kreinIsometryGroup H)
    (x : Metric.ball (0 : H) 1) :
    (kreinToBallAut T x : H) = kreinMoebiusMap T x :=
  kreinToBallAutFun_coe_apply T x
/-- `kreinToBallAut` maps `kreinUnitaryLift U` to `hilbertBallUnitaryAut U`. -/
@[simp] theorem kreinToBallAut_kreinUnitaryLift (U : unitary (H →L[ℂ] H)) :
    kreinToBallAut (kreinUnitaryLift U) = hilbertBallUnitaryAut U := by
  ext x; simp [kreinUnitaryLift_def]
/-- Explicit boost preimage formula: for `x₀ ∈ Metric.ball (0 : H) 1` and
`ξ = -((√(1 - ‖x₀‖ ^ 2))⁻¹ : ℝ) • x₀`, `kreinMoebiusMap (kreinBoost ξ)` agrees with
`hilbertBallMoebius x₀` everywhere on `H`. -/
theorem kreinMoebiusMap_kreinBoost_eq_hilbertBallMoebius {x₀ : H}
    (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) (x : H) :
    kreinMoebiusMap (kreinBoost (-((Real.sqrt (1 - ‖x₀‖ ^ 2))⁻¹ : ℝ) • x₀)) x =
      hilbertBallMoebius x₀ x := by
  rw [mem_ball_zero_iff] at hx₀
  have hs_sq_pos : 0 < 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
  set s : ℝ := Real.sqrt (1 - ‖x₀‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
  have hs_sq : s ^ 2 = 1 - ‖x₀‖ ^ 2 := Real.sq_sqrt hs_sq_pos.le
  set ξ : H := -(s⁻¹ : ℝ) • x₀
  have hξ_norm : ‖ξ‖ ^ 2 = s⁻¹ ^ 2 * ‖x₀‖ ^ 2 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow]
  have ha_eq : boostScalar ξ = s⁻¹ := by
    rw [boostScalar_def, hξ_norm]
    have hsum : 1 + s⁻¹ ^ 2 * ‖x₀‖ ^ 2 = s⁻¹ ^ 2 := by
      field_simp [hs_pos.ne']; linarith
    rw [hsum, Real.sqrt_sq (inv_nonneg.mpr hs_pos.le)]
  have hξ_smul : ξ = ((-s⁻¹ : ℝ) : ℂ) • x₀ := (Complex.coe_smul (-s⁻¹) x₀).symm
  rw [kreinBoost_def, kreinMoebiusMap_kreinCanonical, OneMemClass.coe_one, one_apply_eq_self,
    one_apply_eq_self, ha_eq]
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + s).ne'
  have h1s_inv_ne : ((s⁻¹ : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < s⁻¹ + 1).ne'
  have hden : inner ℂ ξ x + ((s⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) * (1 - inner ℂ x₀ x) := by
    rw [hξ_smul, inner_smul_left, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]; ring
  have hnum : ((s : ℂ) • (boostPosOp ξ x + ξ)) = hilbertBallLinOp x₀ (x - x₀) := by
    rw [boostPosOp_apply, ha_eq, map_sub, hilbertBallLinOp_self hx₀.le, hilbertBallLinOp_apply]
    have hinner_smul : inner ℂ ξ x • ξ = (((s⁻¹ : ℂ) ^ 2) * inner ℂ x₀ x) • x₀ := by
      rw [hξ_smul, inner_smul_left, smul_smul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal,
        Complex.ofReal_inv]
      congr 1; ring
    rw [hinner_smul, hξ_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hsc1 : (s : ℂ) * (s⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hsC_ne
    have hcoef : (s : ℂ) * (((s⁻¹ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℂ) ^ 2 * inner ℂ x₀ x) =
        inner ℂ x₀ x / (1 + (s : ℂ)) := by
      push_cast; rw [eq_div_iff h1s_ne]
      calc (s : ℂ) * ((s : ℂ)⁻¹ + 1)⁻¹ * ((s : ℂ)⁻¹ ^ 2 * inner ℂ x₀ x) * (1 + (s : ℂ))
          = ((s : ℂ)⁻¹ + 1)⁻¹ * (((s : ℂ) * (s : ℂ)⁻¹) * ((s : ℂ)⁻¹ * (1 + (s : ℂ)))) *
              inner ℂ x₀ x := by ring
        _ = ((s : ℂ)⁻¹ + 1)⁻¹ * ((s : ℂ)⁻¹ + 1) * inner ℂ x₀ x := by
            rw [mul_add (s : ℂ)⁻¹, mul_one, mul_comm (s : ℂ)⁻¹ (s : ℂ), hsc1, one_mul]
        _ = inner ℂ x₀ x := by rw [inv_mul_cancel₀ h1s_inv_ne, one_mul]
    have hlast : (s : ℂ) * ((-s⁻¹ : ℝ) : ℂ) = -1 := by
      rw [Complex.ofReal_neg, Complex.ofReal_inv, mul_neg, hsc1]
    rw [hcoef, hlast, neg_one_smul]; abel
  rw [hden, Complex.ofReal_inv, mul_inv, mul_comm (s : ℂ)⁻¹⁻¹, inv_inv, ← smul_smul, hnum,
    ← hilbertBallMoebius_apply]
/-- `kreinToBallAut` maps the boost at `ξ = -((√(1 - ‖x₀‖ ^ 2))⁻¹ : ℝ) • x₀` to
`hilbertBallMoebiusAut hx₀`. -/
theorem kreinToBallAut_kreinBoost_eq_hilbertBallMoebiusAut {x₀ : H}
    (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    kreinToBallAut (kreinBoost (-((Real.sqrt (1 - ‖x₀‖ ^ 2))⁻¹ : ℝ) • x₀)) =
      hilbertBallMoebiusAut hx₀ := by
  ext x
  rw [kreinToBallAut_coe_apply, hilbertBallMoebiusAut_coe_apply]
  exact kreinMoebiusMap_kreinBoost_eq_hilbertBallMoebius hx₀ x.1
/-- **Franzoni–Vesentini surjectivity theorem**: the homomorphism
`kreinToBallAut : kreinIsometryGroup H →* HilbertBallAut H` is surjective. -/
theorem kreinToBallAut_surjective :
    Function.Surjective (kreinToBallAut (H := H)) := fun F ↦ by
  obtain ⟨x₀, hx₀, U, rfl⟩ := F.exists_unitary_mul_moebius
  refine ⟨kreinUnitaryLift U * kreinBoost (-((Real.sqrt (1 - ‖x₀‖ ^ 2))⁻¹ : ℝ) • x₀), ?_⟩
  rw [map_mul, kreinToBallAut_kreinUnitaryLift, kreinToBallAut_kreinBoost_eq_hilbertBallMoebiusAut]
@[simp] theorem kreinToBallAut_kreinPhase (θ : ℝ) :
    kreinToBallAut (kreinPhase (H := H) θ) = 1 := by
  ext x; simp [kreinPhase_def]
/-- The kernel of `kreinToBallAut` equals the center `Subgroup.center (kreinIsometryGroup H)`. -/
theorem kreinToBallAut_ker_eq_center :
    (kreinToBallAut (H := H)).ker = Subgroup.center (kreinIsometryGroup H) := by
  ext T
  rw [MonoidHom.mem_ker, mem_center_kreinIsometryGroup_iff_exists_kreinPhase]
  refine ⟨fun hT ↦ ?_, fun ⟨θ, hθ⟩ ↦ by rw [hθ, kreinToBallAut_kreinPhase]⟩
  obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
  have h0 : (kreinToBallAut (kreinCanonical θ U ξ) ⟨0, mem_ball_self zero_lt_one⟩ : H) = 0 := by
    rw [hT, HilbertBallAut.one_apply]
  simp only [kreinToBallAut_coe_apply, kreinMoebiusMap_kreinCanonical, map_zero, inner_zero_right,
    zero_add] at h0
  have ha_ne : ((boostScalar ξ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast boostScalar_ne_zero ξ)
  have hUξ : (U : H →L[ℂ] H) ξ = 0 := (smul_eq_zero.mp h0).resolve_left ha_ne
  have hξ : ξ = 0 := by
    have hmul : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
      change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
      rw [Unitary.coe_star_mul_self]; rfl
    rw [hUξ, map_zero] at hmul; exact hmul.symm
  subst hξ
  have hU_aut : hilbertBallUnitaryAut U = 1 := by
    rw [kreinCanonical_eq_mul, kreinBoost_zero, mul_one, map_mul, kreinToBallAut_kreinPhase,
      one_mul, kreinToBallAut_kreinUnitaryLift] at hT
    exact hT
  have hU : U = 1 := hilbertBallUnitaryAut_injective (hU_aut.trans hilbertBallUnitaryAut_one.symm)
  subst hU
  exact ⟨θ, (kreinPhase_def θ).symm⟩
/-- **Projective isomorphism `G / Z(G) ≃* Aut(B)`**: quotienting `kreinIsometryGroup H` by its
center `Z(G)` yields a group isomorphism onto `HilbertBallAut H`. -/
def kreinQuotientCenterEquiv :
    (kreinIsometryGroup H ⧸ Subgroup.center (kreinIsometryGroup H)) ≃* HilbertBallAut H :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (Subgroup.center (kreinIsometryGroup H)) kreinToBallAut
      fun _ h ↦ (kreinToBallAut_ker_eq_center (H := H)).symm ▸ h)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨T₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨T₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq]
      rw [← kreinToBallAut_ker_eq_center, MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.mpr hq,
     fun F ↦ by
      obtain ⟨T, hT⟩ := kreinToBallAut_surjective F
      exact ⟨QuotientGroup.mk T, hT⟩⟩
@[simp, grind =] theorem kreinQuotientCenterEquiv_mk (T : kreinIsometryGroup H) :
    kreinQuotientCenterEquiv (QuotientGroup.mk T) = kreinToBallAut T := by rfl

end ProjectiveHomomorphism

/-! ### Part 2: Canonical continuous extension to `B̄` and eigenvector characterization -/

section ClosedBallExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Canonical extension of `g : HilbertBallAut H` to `H → H` via any lift in `kreinIsometryGroup H`,
which is continuous on `Metric.closedBall (0 : H) 1` and independent of the chosen lift. -/
def HilbertBallAut.closedBallExtend (g : HilbertBallAut H) (x : H) : H :=
  kreinMoebiusMap (Classical.choose (kreinToBallAut_surjective g)) x
/-- Definitional unfolding of `HilbertBallAut.closedBallExtend`. -/
theorem HilbertBallAut.closedBallExtend_def (g : HilbertBallAut H) (x : H) :
    g.closedBallExtend x =
      kreinMoebiusMap (Classical.choose (kreinToBallAut_surjective g)) x := by rfl
/-- For every `T : kreinIsometryGroup H`, `(kreinToBallAut T).closedBallExtend` equals
`kreinMoebiusMap T` everywhere on `H`. -/
@[simp, grind =] theorem closedBallExtend_kreinToBallAut (T : kreinIsometryGroup H) (x : H) :
    (kreinToBallAut T).closedBallExtend x = kreinMoebiusMap T x := by
  rw [HilbertBallAut.closedBallExtend_def]
  set S : kreinIsometryGroup H := Classical.choose (kreinToBallAut_surjective (kreinToBallAut T))
  have hST : kreinToBallAut S = kreinToBallAut T :=
    Classical.choose_spec (kreinToBallAut_surjective (kreinToBallAut T))
  have hker : S * T⁻¹ ∈ (kreinToBallAut (H := H)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hST, mul_inv_cancel]
  rw [kreinToBallAut_ker_eq_center, mem_center_kreinIsometryGroup_iff_exists_kreinPhase] at hker
  obtain ⟨θ, hθ⟩ := hker
  have hS : S = kreinPhase θ * T := eq_mul_of_div_eq hθ
  rw [hS, kreinMoebiusMap_kreinPhase_mul]
@[simp, grind =] theorem HilbertBallAut.closedBallExtend_coe (g : HilbertBallAut H)
    (x : Metric.ball (0 : H) 1) :
    g.closedBallExtend x = (g x : H) := by
  obtain ⟨T, rfl⟩ := kreinToBallAut_surjective g
  rw [closedBallExtend_kreinToBallAut, kreinToBallAut_coe_apply]
/-- On `Metric.ball (0 : H) 1`, `g.closedBallExtend` agrees with `g`. -/
theorem HilbertBallAut.closedBallExtend_of_mem_ball (g : HilbertBallAut H) {x : H}
    (hx : x ∈ Metric.ball (0 : H) 1) :
    g.closedBallExtend x = (g ⟨x, hx⟩ : H) :=
  g.closedBallExtend_coe ⟨x, hx⟩
@[simp] theorem HilbertBallAut.closedBallExtend_one (x : H) :
    (1 : HilbertBallAut H).closedBallExtend x = x := by
  rw [← map_one kreinToBallAut, closedBallExtend_kreinToBallAut, kreinMoebiusMap_one]
/-- Composition law for `HilbertBallAut.closedBallExtend` on `Metric.closedBall (0 : H) 1`. -/
theorem HilbertBallAut.closedBallExtend_mul (g₁ g₂ : HilbertBallAut H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    (g₁ * g₂).closedBallExtend x = g₁.closedBallExtend (g₂.closedBallExtend x) := by
  obtain ⟨T₁, rfl⟩ := kreinToBallAut_surjective g₁
  obtain ⟨T₂, rfl⟩ := kreinToBallAut_surjective g₂
  rw [← map_mul, closedBallExtend_kreinToBallAut, closedBallExtend_kreinToBallAut,
    closedBallExtend_kreinToBallAut, kreinMoebiusMap_mul T₁ T₂ hx]
/-- `g.closedBallExtend` is continuous on `Metric.closedBall (0 : H) 1`. -/
theorem HilbertBallAut.continuousOn_closedBallExtend (g : HilbertBallAut H) :
    ContinuousOn g.closedBallExtend (Metric.closedBall (0 : H) 1) := by
  obtain ⟨T, rfl⟩ := kreinToBallAut_surjective g
  rw [funext (closedBallExtend_kreinToBallAut T)]
  exact continuousOn_kreinMoebiusMap_closedBall T
/-- `g.closedBallExtend` maps `Metric.closedBall (0 : H) 1` into itself. -/
theorem HilbertBallAut.mapsTo_closedBallExtend_closedBall (g : HilbertBallAut H) :
    MapsTo g.closedBallExtend (Metric.closedBall (0 : H) 1) (Metric.closedBall (0 : H) 1) := by
  obtain ⟨T, rfl⟩ := kreinToBallAut_surjective g
  intro x hx; rw [closedBallExtend_kreinToBallAut]; exact mapsTo_kreinMoebiusMap_closedBall T hx
/-- `g.closedBallExtend` maps `Metric.sphere (0 : H) 1` into itself. -/
theorem HilbertBallAut.mapsTo_closedBallExtend_sphere (g : HilbertBallAut H) :
    MapsTo g.closedBallExtend (Metric.sphere (0 : H) 1) (Metric.sphere (0 : H) 1) := by
  obtain ⟨T, rfl⟩ := kreinToBallAut_surjective g
  intro x hx; rw [closedBallExtend_kreinToBallAut]; exact mapsTo_kreinMoebiusMap_sphere T hx
/-- **Uniqueness of the continuous extension to `Metric.closedBall (0 : H) 1`**: any map `f : H → H`
continuous on `Metric.closedBall (0 : H) 1` that agrees with `g` on `Metric.ball (0 : H) 1` equals
`g.closedBallExtend` on `Metric.closedBall (0 : H) 1`. -/
theorem HilbertBallAut.eqOn_closedBallExtend_of_continuousOn (g : HilbertBallAut H) {f : H → H}
    (hf : ContinuousOn f (Metric.closedBall (0 : H) 1))
    (hball : ∀ x : Metric.ball (0 : H) 1, f x.1 = (g x : H)) :
    EqOn f g.closedBallExtend (Metric.closedBall (0 : H) 1) := fun x hx ↦ by
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hr_pos : ∀ n, 0 ≤ r n := fun n ↦ by
    dsimp only [r]
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
    linarith
  have hr_lt : ∀ n, r n < 1 := fun n ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have hrx_ball : ∀ n, r n • x ∈ Metric.ball (0 : H) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos n)]
    calc r n * ‖x‖ ≤ r n * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (hr_pos n)
      _ < 1 := by linarith [hr_lt n]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp htop)
  have hx_tendsto : Tendsto (fun n : ℕ ↦ r n • x) atTop (𝓝 x) := by
    simpa using hr_tendsto.smul_const x
  have hnhds : Tendsto (fun n : ℕ ↦ r n • x) atTop (𝓝[Metric.closedBall (0 : H) 1] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
      (Eventually.of_forall fun n ↦ ball_subset_closedBall (hrx_ball n))
  have ht1 : Tendsto (fun n : ℕ ↦ f (r n • x)) atTop (𝓝 (f x)) :=
    (hf x hx).tendsto.comp hnhds
  have ht2 : Tendsto (fun n : ℕ ↦ g.closedBallExtend (r n • x)) atTop (𝓝 (g.closedBallExtend x)) :=
    (g.continuousOn_closedBallExtend x hx).tendsto.comp hnhds
  have heq : (fun n : ℕ ↦ f (r n • x)) = fun n : ℕ ↦ g.closedBallExtend (r n • x) := by
    ext n
    rw [hball ⟨r n • x, hrx_ball n⟩, g.closedBallExtend_of_mem_ball (hrx_ball n)]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2
/-- **Fixed-point / eigenvector characterization (general `T`)**: for `T : kreinIsometryGroup H` and
`x ∈ Metric.closedBall (0 : H) 1`, `x` is fixed by `(kreinToBallAut T).closedBallExtend` if and only
if `(x, 1)` is an eigenvector of `kreinOp T` with eigenvalue `kreinMoebiusDenom T x`. -/
theorem closedBallExtend_kreinToBallAut_eq_self_iff (T : kreinIsometryGroup H) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    (kreinToBallAut T).closedBallExtend x = x ↔
      kreinOp T (WithLp.toLp 2 (x, 1)) = kreinMoebiusDenom T x • WithLp.toLp 2 (x, 1) := by
  have hd : kreinMoebiusDenom T x ≠ 0 := kreinMoebiusDenom_ne_zero_of_mem_closedBall T hx
  rw [closedBallExtend_kreinToBallAut, kreinOp_toLp_one_eq_smul hd,
    (smul_right_injective (WithLp 2 (H × ℂ)) hd).eq_iff]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  exact (Prod.mk.inj (WithLp.toLp_injective 2 h)).1
/-- **Fixed-point / eigenvector characterization for `kreinCanonical θ U ξ`**: for
`x ∈ Metric.closedBall (0 : H) 1`, `x` is fixed by
`(kreinToBallAut (kreinCanonical θ U ξ)).closedBallExtend` if and only if `(x, 1)` is an eigenvector
of `kreinOp (kreinCanonical θ U ξ)` with eigenvalue `e^{iθ} * (⟪ξ, x⟫_ℂ + boostScalar ξ)`. -/
theorem closedBallExtend_kreinCanonical_eq_self_iff (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H)
    {x : H} (hx : x ∈ Metric.closedBall (0 : H) 1) :
    (kreinToBallAut (kreinCanonical θ U ξ)).closedBallExtend x = x ↔
      kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (x, 1)) =
        (Complex.exp ((θ : ℂ) * Complex.I) * (inner ℂ ξ x + (boostScalar ξ : ℂ))) •
          WithLp.toLp 2 (x, 1) := by
  rw [closedBallExtend_kreinToBallAut_eq_self_iff _ hx, kreinMoebiusDenom_kreinCanonical]
/-- **Fixed-point / eigenvector characterization (`θ = 0`)**: for `x ∈ Metric.closedBall (0 : H) 1`,
`x` is fixed by `(kreinToBallAut (kreinCanonical 0 U ξ)).closedBallExtend` if and only if `(x, 1)`
is an eigenvector of `kreinOp (kreinCanonical 0 U ξ)` with eigenvalue `⟪ξ, x⟫_ℂ + boostScalar ξ`. -/
theorem closedBallExtend_kreinCanonical_zero_eq_self_iff (U : unitary (H →L[ℂ] H)) (ξ : H)
    {x : H} (hx : x ∈ Metric.closedBall (0 : H) 1) :
    (kreinToBallAut (kreinCanonical 0 U ξ)).closedBallExtend x = x ↔
      kreinOp (kreinCanonical 0 U ξ) (WithLp.toLp 2 (x, 1)) =
        (inner ℂ ξ x + (boostScalar ξ : ℂ)) • WithLp.toLp 2 (x, 1) := by
  simpa using closedBallExtend_kreinCanonical_eq_self_iff 0 U ξ hx

end ClosedBallExtension

/-! ### Part 3: Hayden–Suffridge fixed-point theorem -/

section BallFixedPointsDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Interior fixed-point set of `g` in the open unit ball `Metric.ball (0 : H) 1`. -/
def HilbertBallAut.ballFixedPoints (g : HilbertBallAut H) : Set H :=
  {x : H | ∃ hx : x ∈ Metric.ball (0 : H) 1, (g ⟨x, hx⟩ : H) = x}
/-- Definitional unfolding of `HilbertBallAut.ballFixedPoints`. -/
theorem HilbertBallAut.ballFixedPoints_def (g : HilbertBallAut H) :
    g.ballFixedPoints = {x : H | ∃ hx : x ∈ Metric.ball (0 : H) 1, (g ⟨x, hx⟩ : H) = x} := by rfl
@[simp, grind =] theorem HilbertBallAut.mem_ballFixedPoints_iff {g : HilbertBallAut H} {x : H} :
    x ∈ g.ballFixedPoints ↔ ∃ hx : x ∈ Metric.ball (0 : H) 1, (g ⟨x, hx⟩ : H) = x := by rfl
/-- An automorphism `g : HilbertBallAut H` is **elliptic** if it fixes at least one point of the
open unit ball `Metric.ball (0 : H) 1`. -/
def HilbertBallAut.IsElliptic (g : HilbertBallAut H) : Prop :=
  g.ballFixedPoints.Nonempty
/-- Definitional unfolding of `HilbertBallAut.IsElliptic`. -/
theorem HilbertBallAut.isElliptic_def (g : HilbertBallAut H) :
    g.IsElliptic = g.ballFixedPoints.Nonempty := by rfl
@[simp, grind =] theorem HilbertBallAut.isElliptic_iff {g : HilbertBallAut H} :
    g.IsElliptic ↔ ∃ x : Metric.ball (0 : H) 1, g x = x := by
  rw [isElliptic_def, Set.Nonempty]
  refine ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hgx⟩,
    fun ⟨x, hgx⟩ ↦ ⟨x.1, x.2, congrArg Subtype.val hgx⟩⟩
end BallFixedPointsDefs

section HaydenSuffridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Fixed-point set of `g.closedBallExtend` in `Metric.closedBall (0 : H) 1`. -/
def HilbertBallAut.closedBallFixedPoints (g : HilbertBallAut H) : Set H :=
  {x ∈ Metric.closedBall (0 : H) 1 | g.closedBallExtend x = x}
/-- Definitional unfolding of `HilbertBallAut.closedBallFixedPoints`. -/
theorem HilbertBallAut.closedBallFixedPoints_def (g : HilbertBallAut H) :
    g.closedBallFixedPoints = {x ∈ Metric.closedBall (0 : H) 1 | g.closedBallExtend x = x} := by rfl
@[simp, grind =] theorem HilbertBallAut.mem_closedBallFixedPoints_iff {g : HilbertBallAut H}
    {x : H} :
    x ∈ g.closedBallFixedPoints ↔ x ∈ Metric.closedBall (0 : H) 1 ∧ g.closedBallExtend x = x := by
  rfl
/-- Boundary fixed-point set of `g.closedBallExtend` on `Metric.sphere (0 : H) 1`. -/
def HilbertBallAut.sphereFixedPoints (g : HilbertBallAut H) : Set H :=
  {x ∈ Metric.sphere (0 : H) 1 | g.closedBallExtend x = x}
/-- Definitional unfolding of `HilbertBallAut.sphereFixedPoints`. -/
theorem HilbertBallAut.sphereFixedPoints_def (g : HilbertBallAut H) :
    g.sphereFixedPoints = {x ∈ Metric.sphere (0 : H) 1 | g.closedBallExtend x = x} := by rfl
@[simp, grind =] theorem HilbertBallAut.mem_sphereFixedPoints_iff {g : HilbertBallAut H} {x : H} :
    x ∈ g.sphereFixedPoints ↔ x ∈ Metric.sphere (0 : H) 1 ∧ g.closedBallExtend x = x := by rfl
/-- Decomposition `g.closedBallFixedPoints = g.ballFixedPoints ∪ g.sphereFixedPoints`. -/
theorem HilbertBallAut.closedBallFixedPoints_eq_union (g : HilbertBallAut H) :
    g.closedBallFixedPoints = g.ballFixedPoints ∪ g.sphereFixedPoints := by
  ext x
  simp only [mem_closedBallFixedPoints_iff, mem_union, mem_ballFixedPoints_iff,
    mem_sphereFixedPoints_iff, closedBall_zero_one_eq_ball_union_sphere]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx | hx, hfix⟩
    · exact Or.inl ⟨hx, by rwa [← g.closedBallExtend_of_mem_ball hx]⟩
    · exact Or.inr ⟨hx, hfix⟩
  · rintro (⟨hx, hfix⟩ | ⟨hx, hfix⟩)
    · exact ⟨Or.inl hx, by rwa [g.closedBallExtend_of_mem_ball hx]⟩
    · exact ⟨Or.inr hx, hfix⟩
/-- When `g.ballFixedPoints = ∅`, `g.closedBallFixedPoints = g.sphereFixedPoints`. -/
theorem HilbertBallAut.closedBallFixedPoints_eq_sphereFixedPoints_of_ballFixedPoints_eq_empty
    {g : HilbertBallAut H} (h : g.ballFixedPoints = ∅) :
    g.closedBallFixedPoints = g.sphereFixedPoints := by
  rw [g.closedBallFixedPoints_eq_union, h, empty_union]
/-- Radial contraction fixed-point lemma: for every `g : HilbertBallAut H` and `0 ≤ r < 1`, there
exists `x ∈ Metric.ball (0 : H) 1` with `‖x‖ ≤ r` and `r • (g ⟨x, hx⟩ : H) = x`. -/
theorem HilbertBallAut.exists_smul_apply_eq_self (g : HilbertBallAut H) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (x : H) (hx : x ∈ Metric.ball (0 : H) 1), ‖x‖ ≤ r ∧ r • (g ⟨x, hx⟩ : H) = x := by
  let _ : CompleteSpace {z : CaratheodoryBall H // ‖(z : H)‖ ≤ r} :=
    CaratheodoryBall.completeSpace_subball hr0 hr1
  let _ : Nonempty {z : CaratheodoryBall H // ‖(z : H)‖ ≤ r} := ⟨⟨0, by simpa using hr0⟩⟩
  have hnorm_le : ∀ z : CaratheodoryBall H, ‖r • (g ⟨z.1, z.2⟩ : H)‖ ≤ r := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp (g ⟨z.1, z.2⟩).2).le
  let Φ : {z : CaratheodoryBall H // ‖(z : H)‖ ≤ r} →
      {z : CaratheodoryBall H // ‖(z : H)‖ ≤ r} := fun z ↦
    ⟨⟨r • (g ⟨z.1.1, z.1.2⟩ : H), mem_ball_zero_iff.mpr ((hnorm_le z.1).trans_lt hr1)⟩,
      hnorm_le z.1⟩
  have hΦ_contract : ContractingWith ⟨r, hr0⟩ Φ := by
    refine ⟨hr1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [Subtype.dist_eq, CaratheodoryBall.dist_eq, Subtype.dist_eq, CaratheodoryBall.dist_eq]
    change poincareCaratheodoryDist (Metric.ball (0 : H) 1)
        (r • (g ⟨z₁.1.1, z₁.1.2⟩ : H)) (r • (g ⟨z₂.1.1, z₂.1.2⟩ : H)) ≤
      r * poincareCaratheodoryDist (Metric.ball (0 : H) 1) z₁.1.1 z₂.1.1
    exact (poincareCaratheodoryDist_smul_le hr0 hr1
      (g ⟨z₁.1.1, z₁.1.2⟩).2 (g ⟨z₂.1.1, z₂.1.2⟩).2).trans_eq
      (congrArg (r * ·) (g.poincareCaratheodoryDist_eq ⟨z₁.1.1, z₁.1.2⟩ ⟨z₂.1.1, z₂.1.2⟩))
  let z₀ := ContractingWith.fixedPoint Φ hΦ_contract
  have hfix : Φ z₀ = z₀ := ContractingWith.fixedPoint_isFixedPt hΦ_contract
  refine ⟨(z₀.1 : H), z₀.1.2, z₀.2, ?_⟩
  exact congrArg (fun u : {z : CaratheodoryBall H // ‖(z : H)‖ ≤ r} ↦ (u.1 : H)) hfix
/-- **Existence of a fixed point in `Metric.closedBall (0 : H) 1`**: every biholomorphic
automorphism `g : HilbertBallAut H` of a complex Hilbert ball fixes at least one point of
`Metric.closedBall (0 : H) 1`. -/
theorem HilbertBallAut.closedBallFixedPoints_nonempty (g : HilbertBallAut H) :
    g.closedBallFixedPoints.Nonempty := by
  obtain ⟨T₀, rfl⟩ := kreinToBallAut_surjective g
  obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T₀
  have hphase_eq :
      kreinToBallAut (kreinCanonical θ U ξ) = kreinToBallAut (kreinCanonical 0 U ξ) := by
    simp [kreinCanonical_eq_mul]
  rw [hphase_eq]
  set g₀ : HilbertBallAut H := kreinToBallAut (kreinCanonical 0 U ξ)
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ by
    dsimp only [r]
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
    linarith
  have hr1 : ∀ n, r n < 1 := fun n ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  choose x hx_ball hx_le hfix_r using fun n ↦ g₀.exists_smul_apply_eq_self (hr0 n) (hr1 n)
  let ι : H → WeakDual ℂ H := fun z ↦ StrongDual.toWeakDual (toDual ℂ H z)
  let π : WeakDual ℂ H → H := fun φ ↦ (toDual ℂ H).symm (WeakDual.toStrongDual φ)
  have hπ_ι : ∀ z : H, π (ι z) = z := fun z ↦ (toDual ℂ H).symm_apply_apply z
  have hι_π : ∀ φ : WeakDual ℂ H, ι (π φ) = φ := fun φ ↦ by
    change StrongDual.toWeakDual (toDual ℂ H ((toDual ℂ H).symm (WeakDual.toStrongDual φ))) = φ
    rw [(toDual ℂ H).apply_symm_apply]; rfl
  have hpair : ∀ (φ : WeakDual ℂ H) (w : H), starRingEnd ℂ (φ w) = inner ℂ w (π φ) := fun φ w ↦ by
    have happ : φ w = (toDual ℂ H (π φ)) w := by
      change (WeakDual.toStrongDual φ) w = (toDual ℂ H (π φ)) w
      rw [(toDual ℂ H).apply_symm_apply]
    rw [happ, toDual_apply_apply, inner_conj_symm]
  let K : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) 1
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let φseq : ℕ → WeakDual ℂ H := fun n ↦ ι (x n)
  have hφ_mem : ∀ n : ℕ, φseq n ∈ K := fun n ↦ by
    change toDual ℂ H (x n) ∈ Metric.closedBall (0 : StrongDual ℂ H) 1
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact (mem_ball_zero_iff.mp (hx_ball n)).le
  have hmap_neBot : (Filter.map φseq atTop).NeBot := Filter.map_neBot
  have hK_in : Filter.map φseq atTop ≤ 𝓟 K :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hφ_mem))
  obtain ⟨φ₀, hφ₀_K, hcl⟩ := hK_cpt.exists_clusterPt (f := Filter.map φseq atTop) hK_in
  let z : H := π φ₀
  have hz_cb : z ∈ Metric.closedBall (0 : H) 1 := by
    rw [mem_closedBall_zero_iff]
    change ‖(toDual ℂ H).symm (WeakDual.toStrongDual φ₀)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hφ₀_K
  refine ⟨z, hz_cb, ext_inner_left ℂ fun w ↦ ?_⟩
  let A : H →L[ℂ] H := (U : H →L[ℂ] H) * boostPosOp ξ
  let η : H := (U : H →L[ℂ] H) ξ
  let a : ℂ := (boostScalar ξ : ℂ)
  let Ψ : WeakDual ℂ H → ℂ := fun φ ↦
    (starRingEnd ℂ (φ ξ) + a)⁻¹ * (starRingEnd ℂ (φ ((star A) w)) + inner ℂ w η)
  have hΨ_eval : ∀ y : H, Ψ (ι y) = inner ℂ w (g₀.closedBallExtend y) := fun y ↦ by
    dsimp only [Ψ, g₀, A, η, a]
    rw [closedBallExtend_kreinToBallAut, kreinMoebiusMap_kreinCanonical, hpair (ι y) ξ,
      hpair (ι y) ((star A) w), hπ_ι, inner_smul_right, inner_add_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp]
  have hden_φ₀ : starRingEnd ℂ (φ₀ ξ) + a ≠ 0 := by
    rw [hpair φ₀ ξ]; exact inner_add_boostScalar_ne_zero ξ hz_cb
  have hΨ_cont : ContinuousAt Ψ φ₀ := by
    have hc1 : Continuous (fun φ : WeakDual ℂ H ↦ starRingEnd ℂ (φ ξ) + a) :=
      (continuous_star.comp (WeakDual.eval_continuous ξ)).add continuous_const
    have hc2 : Continuous (fun φ : WeakDual ℂ H ↦ starRingEnd ℂ (φ ((star A) w)) + inner ℂ w η) :=
      (continuous_star.comp (WeakDual.eval_continuous ((star A) w))).add continuous_const
    exact (hc1.continuousAt.inv₀ hden_φ₀).mul hc2.continuousAt
  have hev_cont : ContinuousAt (fun φ : WeakDual ℂ H ↦ starRingEnd ℂ (φ w)) φ₀ :=
    (continuous_star.comp (WeakDual.eval_continuous w)).continuousAt
  have hlhs_eq : Ψ φ₀ = inner ℂ w (g₀.closedBallExtend z) := by
    dsimp only [z]; rw [← hΨ_eval (π φ₀), hι_π]
  rw [← hlhs_eq, ← hpair φ₀ w]
  by_contra hne
  let ε : ℝ := ‖Ψ φ₀ - starRingEnd ℂ (φ₀ w)‖ / 3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hV_nhds : ∀ᶠ φ in 𝓝 φ₀,
      ‖Ψ φ - Ψ φ₀‖ < ε ∧ ‖starRingEnd ℂ (φ w) - starRingEnd ℂ (φ₀ w)‖ < ε :=
    ((Metric.continuousAt_iff'.mp hΨ_cont ε hε).and
      (Metric.continuousAt_iff'.mp hev_cont ε hε)).mono fun _ h ↦ by
        simpa only [dist_eq_norm] using h
  have hfreq : ∃ᶠ n in atTop,
      ‖Ψ (φseq n) - Ψ φ₀‖ < ε ∧ ‖starRingEnd ℂ (φseq n w) - starRingEnd ℂ (φ₀ w)‖ < ε :=
    hcl.frequently hV_nhds
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖Ψ φ₀‖ + ε) / ε)
  have hN_bound : ((N : ℝ) + 2)⁻¹ * (‖Ψ φ₀‖ + ε) < ε := by
    have hpos_N2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    rw [inv_mul_lt_iff₀ hpos_N2]
    linarith [(div_lt_iff₀ hε).mp hN]
  obtain ⟨n, hn_ge, hn_Ψ, hn_ev⟩ := (Filter.frequently_atTop.mp hfreq) N
  have hrel_n : starRingEnd ℂ (φseq n w) = (r n : ℂ) * Ψ (φseq n) := by
    rw [hpair (φseq n) w, hπ_ι, hΨ_eval (x n), ← inner_smul_right, Complex.coe_smul,
      g₀.closedBallExtend_of_mem_ball (hx_ball n), hfix_r n]
  have hΨn_norm : ‖Ψ (φseq n)‖ ≤ ‖Ψ φ₀‖ + ε := by
    linarith [norm_sub_norm_le (Ψ (φseq n)) (Ψ φ₀)]
  have hmid : ‖Ψ (φseq n) - (r n : ℂ) * Ψ (φseq n)‖ < ε := by
    have h1r : (1 : ℂ) - (r n : ℂ) = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      dsimp only [r]; push_cast; ring
    have heq_sub : Ψ (φseq n) - (r n : ℂ) * Ψ (φseq n) = ((1 : ℂ) - (r n : ℂ)) * Ψ (φseq n) := by
      ring
    rw [heq_sub, h1r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ ((N : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_ge 2)
    exact (mul_le_mul hinv_le hΨn_norm (norm_nonneg _) (by positivity)).trans_lt hN_bound
  have htri : ‖Ψ φ₀ - starRingEnd ℂ (φ₀ w)‖ < 3 * ε := by
    have hsplit : Ψ φ₀ - starRingEnd ℂ (φ₀ w) =
        (Ψ φ₀ - Ψ (φseq n)) + (Ψ (φseq n) - starRingEnd ℂ (φseq n w)) +
          (starRingEnd ℂ (φseq n w) - starRingEnd ℂ (φ₀ w)) := by abel
    rw [hsplit]
    have h1 : ‖Ψ φ₀ - Ψ (φseq n)‖ < ε := by rwa [norm_sub_rev]
    have h2 : ‖Ψ (φseq n) - starRingEnd ℂ (φseq n w)‖ < ε := by rwa [hrel_n]
    linarith [norm_add_le (Ψ φ₀ - Ψ (φseq n) + (Ψ (φseq n) - starRingEnd ℂ (φseq n w)))
      (starRingEnd ℂ (φseq n w) - starRingEnd ℂ (φ₀ w)),
      norm_add_le (Ψ φ₀ - Ψ (φseq n)) (Ψ (φseq n) - starRingEnd ℂ (φseq n w))]
  dsimp only [ε] at htri; linarith
private lemma kreinMoebiusDenom_mul_conj_eq_one_of_sphere_fixed {T : kreinIsometryGroup H}
    {u₁ u₂ : H} (hu₁ : u₁ ∈ (kreinToBallAut T).sphereFixedPoints)
    (hu₂ : u₂ ∈ (kreinToBallAut T).sphereFixedPoints) (hne : u₁ ≠ u₂) :
    kreinMoebiusDenom T u₁ * starRingEnd ℂ (kreinMoebiusDenom T u₂) = 1 := by
  obtain ⟨hs₁, hfix₁⟩ := hu₁
  obtain ⟨hs₂, hfix₂⟩ := hu₂
  rw [closedBallExtend_kreinToBallAut] at hfix₁ hfix₂
  have hc₁ : u₁ ∈ Metric.closedBall (0 : H) 1 := sphere_subset_closedBall hs₁
  have hc₂ : u₂ ∈ Metric.closedBall (0 : H) 1 := sphere_subset_closedBall hs₂
  have hid := one_sub_inner_kreinMoebiusMap T hc₁ hc₂
  rw [hfix₁, hfix₂] at hid
  have h1_sub_ne : 1 - inner ℂ u₂ u₁ ≠ 0 := by
    intro h0
    have hin : inner ℂ u₂ u₁ = 1 := (sub_eq_zero.mp h0).symm
    have hsq : ‖u₂ - u₁‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ, mem_sphere_zero_iff_norm.mp hs₁, mem_sphere_zero_iff_norm.mp hs₂, hin]
      simp; ring
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  have hd_ne : kreinMoebiusDenom T u₁ * starRingEnd ℂ (kreinMoebiusDenom T u₂) ≠ 0 :=
    mul_ne_zero (kreinMoebiusDenom_ne_zero_of_mem_closedBall T hc₁)
      ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr
        (kreinMoebiusDenom_ne_zero_of_mem_closedBall T hc₂))
  have hmul := (eq_div_iff hd_ne).mp hid
  exact mul_left_cancel₀ h1_sub_ne (hmul.trans (mul_one _).symm)
private lemma not_three_distinct_sphere_fixed_of_ballFixedPoints_eq_empty {g : HilbertBallAut H}
    (hno : g.ballFixedPoints = ∅) {u₁ u₂ u₃ : H}
    (hu₁ : u₁ ∈ g.sphereFixedPoints) (hu₂ : u₂ ∈ g.sphereFixedPoints)
    (hu₃ : u₃ ∈ g.sphereFixedPoints) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    False := by
  obtain ⟨T, rfl⟩ := kreinToBallAut_surjective g
  have e12 := kreinMoebiusDenom_mul_conj_eq_one_of_sphere_fixed hu₁ hu₂ h12
  have e13 := kreinMoebiusDenom_mul_conj_eq_one_of_sphere_fixed hu₁ hu₃ h13
  have e23 := kreinMoebiusDenom_mul_conj_eq_one_of_sphere_fixed hu₂ hu₃ h23
  have hd₃_conj_ne : starRingEnd ℂ (kreinMoebiusDenom T u₃) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr
      (kreinMoebiusDenom_ne_zero_of_mem_closedBall T (sphere_subset_closedBall hu₃.1))
  have hd12 : kreinMoebiusDenom T u₁ = kreinMoebiusDenom T u₂ :=
    mul_right_cancel₀ hd₃_conj_ne (e13.trans e23.symm)
  set lam : ℂ := kreinMoebiusDenom T u₁
  have heig₁ : kreinOp T (WithLp.toLp 2 (u₁, 1)) = lam • WithLp.toLp 2 (u₁, 1) :=
    (closedBallExtend_kreinToBallAut_eq_self_iff T (sphere_subset_closedBall hu₁.1)).mp hu₁.2
  have heig₂ : kreinOp T (WithLp.toLp 2 (u₂, 1)) = lam • WithLp.toLp 2 (u₂, 1) := by
    rw [show lam = kreinMoebiusDenom T u₂ from hd12]
    exact (closedBallExtend_kreinToBallAut_eq_self_iff T (sphere_subset_closedBall hu₂.1)).mp hu₂.2
  let m : H := (2 : ℂ)⁻¹ • (u₁ + u₂)
  have hm_ball : m ∈ Metric.ball (0 : H) 1 := by
    rw [mem_ball_zero_iff]
    have hpara := parallelogram_law_with_norm ℂ u₁ u₂
    rw [mem_sphere_zero_iff_norm.mp hu₁.1, mem_sphere_zero_iff_norm.mp hu₂.1] at hpara
    have hsub_pos : 0 < ‖u₁ - u₂‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12))
    have hadd_lt : ‖u₁ + u₂‖ ^ 2 < 4 := by nlinarith
    have hm_sq : ‖m‖ ^ 2 < 1 := by
      dsimp only [m]
      rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
      nlinarith
    by_contra hge; push Not at hge; nlinarith [norm_nonneg m]
  have hm_lp : WithLp.toLp 2 (m, (1 : ℂ)) =
      (2 : ℂ)⁻¹ • (WithLp.toLp 2 (u₁, 1) + WithLp.toLp 2 (u₂, 1)) := by
    refine WithLp.ofLp_injective 2 <| Prod.ext rfl ?_
    simp; norm_num
  have hm_eig : kreinOp T (WithLp.toLp 2 (m, 1)) = lam • WithLp.toLp 2 (m, 1) := by
    rw [hm_lp, map_smul, map_add, heig₁, heig₂, ← smul_add, smul_comm]
  have hm_den : kreinMoebiusDenom T m = lam := by
    rw [kreinMoebiusDenom_def, hm_eig]; simp
  have hm_fix : (kreinToBallAut T).closedBallExtend m = m :=
    (closedBallExtend_kreinToBallAut_eq_self_iff T (ball_subset_closedBall hm_ball)).mpr
      (hm_den ▸ hm_eig)
  rw [(kreinToBallAut T).closedBallExtend_of_mem_ball hm_ball] at hm_fix
  have hm_in : m ∈ (kreinToBallAut T).ballFixedPoints := ⟨hm_ball, hm_fix⟩
  rw [hno] at hm_in; exact hm_in
/-- Explicit 1-or-2-point boundary fixed-point decomposition for any fixed-point-free automorphism
`g : HilbertBallAut H` on `Metric.ball (0 : H) 1`. -/
theorem HilbertBallAut.exists_eq_singleton_or_pair_of_forall_ne {g : HilbertBallAut H}
    (hno : ∀ x : Metric.ball (0 : H) 1, g x ≠ x) :
    ∃ u₁ ∈ Metric.sphere (0 : H) 1,
      g.closedBallFixedPoints = {u₁} ∨
        ∃ u₂ ∈ Metric.sphere (0 : H) 1, u₁ ≠ u₂ ∧ g.closedBallFixedPoints = {u₁, u₂} := by
  have hempty : g.ballFixedPoints = ∅ := by
    ext x; simp only [mem_ballFixedPoints_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx, hgx⟩; exact hno ⟨x, hx⟩ (Subtype.ext hgx)
  have hcs := g.closedBallFixedPoints_eq_sphereFixedPoints_of_ballFixedPoints_eq_empty hempty
  obtain ⟨u₁, hu₁_cb⟩ := g.closedBallFixedPoints_nonempty
  have hu₁_sp : u₁ ∈ g.sphereFixedPoints := hcs ▸ hu₁_cb
  refine ⟨u₁, hu₁_sp.1, ?_⟩
  by_cases hsingle : g.closedBallFixedPoints = {u₁}
  · exact Or.inl hsingle
  · refine Or.inr ?_
    have hex₂ : ∃ u₂ ∈ g.closedBallFixedPoints, u₂ ≠ u₁ := by
      by_contra hall; push Not at hall
      exact hsingle (Set.Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
        (singleton_subset_iff.mpr hu₁_cb))
    obtain ⟨u₂, hu₂_cb, hu₂_ne⟩ := hex₂
    have hu₂_sp : u₂ ∈ g.sphereFixedPoints := hcs ▸ hu₂_cb
    refine ⟨u₂, hu₂_sp.1, hu₂_ne.symm, ?_⟩
    refine Set.Subset.antisymm (fun u₃ hu₃_cb ↦ ?_) (insert_subset hu₁_cb (singleton_subset_iff.mpr
      hu₂_cb))
    rw [mem_insert_iff, mem_singleton_iff]
    by_contra hnot; push Not at hnot
    exact not_three_distinct_sphere_fixed_of_ballFixedPoints_eq_empty hempty
      hu₁_sp hu₂_sp (hcs ▸ hu₃_cb) hu₂_ne.symm (Ne.symm hnot.1) (Ne.symm hnot.2)
/-- **Hayden–Suffridge Theorem**: if `g : HilbertBallAut H` has no fixed point in
`Metric.ball (0 : H) 1`, then its fixed-point set in `Metric.closedBall (0 : H) 1` consists of one
or two points (all lying on `Metric.sphere (0 : H) 1`). -/
theorem HilbertBallAut.hayden_suffridge {g : HilbertBallAut H}
    (hno : ∀ x : Metric.ball (0 : H) 1, g x ≠ x) :
    g.closedBallFixedPoints.ncard = 1 ∨ g.closedBallFixedPoints.ncard = 2 := by
  obtain ⟨u₁, -, h1 | ⟨u₂, -, hne, h2⟩⟩ := g.exists_eq_singleton_or_pair_of_forall_ne hno
  · left; rw [h1, Set.ncard_singleton]
  · right; rw [h2, Set.ncard_pair hne]

end HaydenSuffridge

/-! ### Part 4: Dynamical classification, normal & involutory elements, and `ℓ²` witnesses -/

section DynamicalClassification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- An automorphism `g : HilbertBallAut H` is **hyperbolic** if it is not elliptic and has exactly
two fixed points on `Metric.sphere (0 : H) 1`. -/
def HilbertBallAut.IsHyperbolic (g : HilbertBallAut H) : Prop :=
  ¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 2
/-- Definitional unfolding of `HilbertBallAut.IsHyperbolic`. -/
theorem HilbertBallAut.isHyperbolic_def (g : HilbertBallAut H) :
    g.IsHyperbolic = (¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 2) := by rfl
@[simp, grind =] theorem HilbertBallAut.isHyperbolic_iff {g : HilbertBallAut H} :
    g.IsHyperbolic ↔ ¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 2 := by rfl
/-- An automorphism `g : HilbertBallAut H` is **parabolic** if it is not elliptic and has a unique
fixed point on `Metric.sphere (0 : H) 1`. -/
def HilbertBallAut.IsParabolic (g : HilbertBallAut H) : Prop :=
  ¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 1
/-- Definitional unfolding of `HilbertBallAut.IsParabolic`. -/
theorem HilbertBallAut.isParabolic_def (g : HilbertBallAut H) :
    g.IsParabolic = (¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 1) := by rfl
@[simp, grind =] theorem HilbertBallAut.isParabolic_iff {g : HilbertBallAut H} :
    g.IsParabolic ↔ ¬ g.IsElliptic ∧ g.sphereFixedPoints.ncard = 1 := by rfl
/-- Pairwise disjointness of elliptic, hyperbolic, and parabolic types on `HilbertBallAut H`. -/
theorem HilbertBallAut.dynamical_disjoint (g : HilbertBallAut H) :
    ¬ (g.IsElliptic ∧ g.IsHyperbolic) ∧
      ¬ (g.IsElliptic ∧ g.IsParabolic) ∧
      ¬ (g.IsHyperbolic ∧ g.IsParabolic) :=
  ⟨fun ⟨he, hh⟩ ↦ hh.1 he, fun ⟨he, hp⟩ ↦ hp.1 he,
    fun ⟨⟨_, h2⟩, ⟨_, h1⟩⟩ ↦ by omega⟩
/-- **Dynamical trichotomy on `HilbertBallAut H`**: every `g : HilbertBallAut H` is elliptic,
hyperbolic, or parabolic. -/
theorem HilbertBallAut.trichotomy (g : HilbertBallAut H) :
    g.IsElliptic ∨ g.IsHyperbolic ∨ g.IsParabolic := by
  by_cases he : g.IsElliptic
  · exact Or.inl he
  · have hno : ∀ x : Metric.ball (0 : H) 1, g x ≠ x := fun x hx ↦ he (isElliptic_iff.mpr ⟨x, hx⟩)
    have hempty : g.ballFixedPoints = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hcs := g.closedBallFixedPoints_eq_sphereFixedPoints_of_ballFixedPoints_eq_empty hempty
    rcases g.hayden_suffridge hno with h1 | h2
    · rw [hcs] at h1; exact Or.inr (Or.inr ⟨he, h1⟩)
    · rw [hcs] at h2; exact Or.inr (Or.inl ⟨he, h2⟩)
/-- An element `T : kreinIsometryGroup H` is **elliptic** if `kreinToBallAut T` is elliptic. -/
def IsEllipticKrein (T : kreinIsometryGroup H) : Prop :=
  (kreinToBallAut T).IsElliptic
/-- Definitional unfolding of `InnerProductSpace.IsEllipticKrein`. -/
theorem isEllipticKrein_def (T : kreinIsometryGroup H) :
    IsEllipticKrein T = (kreinToBallAut T).IsElliptic := by rfl
@[simp, grind =] theorem isEllipticKrein_iff {T : kreinIsometryGroup H} :
    IsEllipticKrein T ↔ (kreinToBallAut T).IsElliptic := by rfl
/-- An element `T : kreinIsometryGroup H` is **hyperbolic** if `kreinToBallAut T` is hyperbolic. -/
def IsHyperbolicKrein (T : kreinIsometryGroup H) : Prop :=
  (kreinToBallAut T).IsHyperbolic
/-- Definitional unfolding of `InnerProductSpace.IsHyperbolicKrein`. -/
theorem isHyperbolicKrein_def (T : kreinIsometryGroup H) :
    IsHyperbolicKrein T = (kreinToBallAut T).IsHyperbolic := by rfl
@[simp, grind =] theorem isHyperbolicKrein_iff {T : kreinIsometryGroup H} :
    IsHyperbolicKrein T ↔ (kreinToBallAut T).IsHyperbolic := by rfl
/-- An element `T : kreinIsometryGroup H` is **parabolic** if `kreinToBallAut T` is parabolic. -/
def IsParabolicKrein (T : kreinIsometryGroup H) : Prop :=
  (kreinToBallAut T).IsParabolic
/-- Definitional unfolding of `InnerProductSpace.IsParabolicKrein`. -/
theorem isParabolicKrein_def (T : kreinIsometryGroup H) :
    IsParabolicKrein T = (kreinToBallAut T).IsParabolic := by rfl
@[simp, grind =] theorem isParabolicKrein_iff {T : kreinIsometryGroup H} :
    IsParabolicKrein T ↔ (kreinToBallAut T).IsParabolic := by rfl
/-- Exclusive dynamical trichotomy on `kreinIsometryGroup H`. -/
theorem kreinIsometryGroup_trichotomy (T : kreinIsometryGroup H) :
    (IsEllipticKrein T ∨ IsHyperbolicKrein T ∨ IsParabolicKrein T) ∧
      ¬ (IsEllipticKrein T ∧ IsHyperbolicKrein T) ∧
      ¬ (IsEllipticKrein T ∧ IsParabolicKrein T) ∧
      ¬ (IsHyperbolicKrein T ∧ IsParabolicKrein T) :=
  ⟨(kreinToBallAut T).trichotomy, (kreinToBallAut T).dynamical_disjoint⟩
private lemma apply_eq_self_of_isStarNormal_kreinCanonical {θ : ℝ} {U : unitary (H →L[ℂ] H)}
    {ξ : H} (hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ))) :
    (U : H →L[ℂ] H) ξ = ξ := by
  have hcomm := hnorm.star_comm_self
  have hsmul_mul : ∀ (c d : ℂ) (M N : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)),
      (c • M) * (d • N) = (c * d) • (M * N) := fun c d M N ↦ by
    ext u; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
  rw [Commute, SemiconjBy, star_kreinOp_kreinCanonical, kreinOp_kreinCanonical,
    hsmul_mul, hsmul_mul, ← Complex.exp_add, ← Complex.exp_add] at hcomm
  have hexp1 : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
  have hexp2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
  rw [hexp1, hexp2, Complex.exp_zero, one_smul, one_smul, kreinBlockCLM_mul, kreinBlockCLM_mul,
    kreinBlockCLM_eq_iff] at hcomm
  have h12 := hcomm.2.1
  have hleft : (star ((U : H →L[ℂ] H) * boostPosOp ξ)) ((U : H →L[ℂ] H) ξ) +
      (boostScalar ξ : ℂ) • ξ = (2 * (boostScalar ξ : ℂ)) • ξ := by
    have hm : (star ((U : H →L[ℂ] H) * boostPosOp ξ)) ((U : H →L[ℂ] H) ξ) =
        boostPosOp ξ (((star (U : H →L[ℂ] H)) * (U : H →L[ℂ] H)) ξ) := by
      simp only [star_mul, star_boostPosOp, mul_apply_eq_comp]
    rw [hm, Unitary.coe_star_mul_self, one_apply_eq_self, boostPosOp_apply_self, ← add_smul]
    ring_nf
  have hright : ((U : H →L[ℂ] H) * boostPosOp ξ) ξ +
      (boostScalar ξ : ℂ) • (U : H →L[ℂ] H) ξ = (2 * (boostScalar ξ : ℂ)) • (U : H →L[ℂ] H) ξ := by
    change (U : H →L[ℂ] H) (boostPosOp ξ ξ) + (boostScalar ξ : ℂ) • (U : H →L[ℂ] H) ξ = _
    rw [boostPosOp_apply_self, map_smul, ← add_smul]; ring_nf
  rw [hleft, hright] at h12
  have h2a_ne : (2 * (boostScalar ξ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast boostScalar_ne_zero ξ)
  exact (smul_right_injective H h2a_ne h12).symm
/-- Exact boundary fixed-point set of `kreinCanonical θ U ξ` when `U ξ = ξ` and `ξ ≠ 0`. -/
theorem closedBallFixedPoints_kreinCanonical_of_unitary_fix {θ : ℝ} {U : unitary (H →L[ℂ] H)}
    {ξ : H} (hξ : ξ ≠ 0) (hU : (U : H →L[ℂ] H) ξ = ξ) :
    (kreinToBallAut (kreinCanonical θ U ξ)).closedBallFixedPoints =
      {((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, -(((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ)} := by
  have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hn_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hn2_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hn_pos.ne')
  set u₁ : H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_cancel₀ hn_pos.ne']
  have hfix_sign : ∀ s : ℂ, s ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 → ‖s • ξ‖ = 1 →
      s • ξ ∈ (kreinToBallAut (kreinCanonical θ U ξ)).closedBallFixedPoints := fun s hs hsn ↦ by
    refine ⟨mem_closedBall_zero_iff.mpr hsn.le, ?_⟩
    rw [closedBallExtend_kreinToBallAut, kreinMoebiusMap_kreinCanonical]
    have hden_ne := inner_add_boostScalar_ne_zero ξ (mem_closedBall_zero_iff.mpr hsn.le)
    have hnum : (U : H →L[ℂ] H) (boostPosOp ξ (s • ξ)) + (U : H →L[ℂ] H) ξ =
        (inner ℂ ξ (s • ξ) + (boostScalar ξ : ℂ)) • (s • ξ) := by
      rw [map_smul, boostPosOp_apply_self, map_smul, map_smul, hU, inner_smul_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        smul_smul, smul_smul]
      have hadd : (s * (boostScalar ξ : ℂ)) • ξ + ξ = (s * (boostScalar ξ : ℂ) + 1) • ξ := by
        rw [add_smul, one_smul]
      rw [hadd]
      congr 1; linear_combination -hs
    rw [hnum, inv_smul_smul₀ hden_ne]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨hx_cb, hx_fix⟩ := hx
    rw [closedBallExtend_kreinToBallAut, kreinMoebiusMap_kreinCanonical] at hx_fix
    have hden_ne := inner_add_boostScalar_ne_zero ξ hx_cb
    have heq := (inv_smul_eq_iff₀ hden_ne).mp hx_fix
    set k : ℂ := inner ℂ ξ x / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    set y : H := x - k • ξ
    have hy_orth : inner ℂ ξ y = 0 := by
      dsimp only [y, k]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, div_mul_cancel₀ _ hn2_ne, sub_self]
    have hUstar_ξ : (star (U : H →L[ℂ] H)) ξ = ξ := by
      calc (star (U : H →L[ℂ] H)) ξ = (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) := by rw [hU]
        _ = ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) := rfl
        _ = ξ := by rw [Unitary.coe_star_mul_self]; rfl
    have hUy_orth : inner ℂ ξ ((U : H →L[ℂ] H) y) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hUstar_ξ,
        hy_orth]
    have hx_decomp : x = k • ξ + y := by dsimp only [y]; abel
    have hboost_x : boostPosOp ξ x = (k * (boostScalar ξ : ℂ)) • ξ + y := by
      rw [hx_decomp, map_add, map_smul, boostPosOp_apply_self, smul_smul,
        boostPosOp_apply_of_mem_orthogonal
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy_orth)]
    have hlhs_in : inner ℂ ξ ((U : H →L[ℂ] H) (boostPosOp ξ x) + (U : H →L[ℂ] H) ξ) =
        (k * (boostScalar ξ : ℂ) + 1) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hboost_x, map_add, map_smul, hU, inner_add_right, inner_add_right, inner_smul_right,
        hUy_orth, add_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
      ring
    have hk_inner : inner ℂ ξ x = k * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [k]; rw [div_mul_cancel₀ _ hn2_ne]
    have hrhs_in : inner ℂ ξ ((inner ℂ ξ x + (boostScalar ξ : ℂ)) • x) =
        (k * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + (boostScalar ξ : ℂ)) * (k * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [inner_smul_right, hk_inner]
    have hquad : k ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hin := congrArg (inner ℂ ξ) heq
      rw [hlhs_in, hrhs_in] at hin
      have hsub : (1 - k ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by
        linear_combination hin
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hn2_ne)).symm
    have hk_norm_sq : ‖k‖ ^ 2 * ‖ξ‖ ^ 2 = 1 := by
      have hn := congrArg norm hquad
      simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_pos hn_pos] using hn
    have hy_zero : y = 0 := by
      have hpyth : ‖x‖ ^ 2 = ‖k • ξ‖ ^ 2 + ‖y‖ ^ 2 := by
        conv_lhs => rw [hx_decomp, @norm_add_sq ℂ]
        rw [inner_smul_left, hy_orth, mul_zero]; simp
      rw [norm_smul, mul_pow, hk_norm_sq] at hpyth
      have hx_le1 : ‖x‖ ^ 2 ≤ 1 := by
        have h1 := mem_closedBall_zero_iff.mp hx_cb; nlinarith [norm_nonneg x]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖y‖]))
    have hprod_sq : (k * (‖ξ‖ : ℂ)) ^ 2 = 1 := by
      calc (k * (‖ξ‖ : ℂ)) ^ 2 = k ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := hquad
    rcases sq_eq_one_iff.mp hprod_sq with hk1 | hk1
    · left
      have hk_val : k = ((‖ξ‖⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_left hk1
      rw [hx_decomp, hy_zero, add_zero, hk_val]
    · right
      have hk_val : k = -((‖ξ‖⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv]
        apply mul_right_cancel₀ hn_ne
        rw [hk1, neg_mul, inv_mul_cancel₀ hn_ne]
      rw [hx_decomp, hy_zero, add_zero, hk_val, neg_smul, mem_singleton_iff]
  · rcases hx with rfl | rfl
    · refine hfix_sign ((‖ξ‖⁻¹ : ℝ) : ℂ) ?_ hu₁_norm
      push_cast; field_simp [hn_ne]
    · rw [← neg_smul]
      refine hfix_sign (-((‖ξ‖⁻¹ : ℝ) : ℂ)) ?_ (by rwa [neg_smul, norm_neg])
      push_cast; field_simp [hn_ne]
/-- **Normal elements of `G` with `ξ ≠ 0` are hyperbolic**: if `S = kreinCanonical θ U ξ` has
`ξ ≠ 0` and `IsStarNormal (kreinOp S)`, then `IsHyperbolicKrein S`. -/
theorem isHyperbolicKrein_of_isStarNormal {θ : ℝ} {U : unitary (H →L[ℂ] H)} {ξ : H}
    (hξ : ξ ≠ 0) (hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ))) :
    IsHyperbolicKrein (kreinCanonical θ U ξ) := by
  have hU : (U : H →L[ℂ] H) ξ = ξ := apply_eq_self_of_isStarNormal_kreinCanonical hnorm
  have hcb := closedBallFixedPoints_kreinCanonical_of_unitary_fix (θ := θ) hξ hU
  have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set u₁ : H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_cancel₀ hn_pos.ne']
  have hu₁_ne : u₁ ≠ -u₁ := fun heq ↦ by
    have h2 : (2 : ℂ) • u₁ = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
    have hu0 : u₁ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hu0, norm_zero] at hu₁_norm; norm_num at hu₁_norm
  have hno_ell : ¬ (kreinToBallAut (kreinCanonical θ U ξ)).IsElliptic := by
    rw [HilbertBallAut.isElliptic_def, Set.not_nonempty_iff_eq_empty]
    ext x; simp only [HilbertBallAut.mem_ballFixedPoints_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx_ball, hgx⟩
    have hx_cb : x ∈ (kreinToBallAut (kreinCanonical θ U ξ)).closedBallFixedPoints :=
      ⟨ball_subset_closedBall hx_ball,
        by rwa [(kreinToBallAut (kreinCanonical θ U ξ)).closedBallExtend_of_mem_ball hx_ball]⟩
    rw [hcb] at hx_cb
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball
    rcases hx_cb with rfl | rfl
    · linarith
    · rw [norm_neg] at hx_lt; linarith
  rw [isHyperbolicKrein_iff, HilbertBallAut.isHyperbolic_iff]
  refine ⟨hno_ell, ?_⟩
  have hempty : (kreinToBallAut (kreinCanonical θ U ξ)).ballFixedPoints = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hno_ell
  rw [← (kreinToBallAut _).closedBallFixedPoints_eq_sphereFixedPoints_of_ballFixedPoints_eq_empty
    hempty, hcb, Set.ncard_pair hu₁_ne]
/-- **Involutory elements of `G` are elliptic**: every `T : kreinIsometryGroup H` satisfying
`T * T = 1` is elliptic (`IsEllipticKrein T`). -/
theorem isEllipticKrein_of_mul_self_eq_one {T : kreinIsometryGroup H} (hT : T * T = 1) :
    IsEllipticKrein T := by
  obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [isEllipticKrein_iff, HilbertBallAut.isElliptic_iff]
    refine ⟨⟨0, mem_ball_self zero_lt_one⟩, Subtype.ext ?_⟩; simp
  · have hinv : kreinCanonical θ U ξ = (kreinCanonical θ U ξ)⁻¹ :=
      (inv_eq_of_mul_eq_one_right hT).symm
    have hop := congrArg kreinOp hinv
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical_inv, kreinBlockCLM_smul, kreinBlockCLM_smul,
      kreinBlockCLM_eq_iff] at hop
    have ha_ne : (boostScalar ξ : ℂ) ≠ 0 := by exact_mod_cast boostScalar_ne_zero ξ
    have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) :=
      mul_right_cancel₀ ha_ne hop.2.2.2
    have h12 := hop.2.1
    rw [← hexp_eq] at h12
    have hUξ : (U : H →L[ℂ] H) ξ = -ξ :=
      smul_right_injective H (Complex.exp_ne_zero _) h12
    have ha_gt1 : 1 < boostScalar ξ := one_lt_boostScalar_iff.mpr hξ
    have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hn2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hn_pos
    have hnC_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    set a : ℝ := boostScalar ξ
    let k : ℝ := (-a + 1) / ‖ξ‖ ^ 2
    let x₀ : H := (k : ℂ) • ξ
    have ha_sub_sq : (a - 1) ^ 2 < ‖ξ‖ ^ 2 := by
      have hid := boostScalar_sub_one_mul_add_one ξ
      dsimp only [a] at *; nlinarith
    have hx₀_ball : x₀ ∈ Metric.ball (0 : H) 1 := by
      rw [mem_ball_zero_iff]
      dsimp only [x₀, k]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_neg (by linarith : -a + 1 < 0), abs_of_pos hn2_pos]
      have hsimp : -(-a + 1) / ‖ξ‖ ^ 2 * ‖ξ‖ = (a - 1) / ‖ξ‖ := by
        field_simp [hn_pos.ne']; ring
      rw [hsimp, div_lt_one hn_pos]
      exact (sq_lt_sq₀ (by linarith) hn_pos.le).mp ha_sub_sq
    rw [isEllipticKrein_iff, HilbertBallAut.isElliptic_iff]
    refine ⟨⟨x₀, hx₀_ball⟩, Subtype.ext ?_⟩
    rw [kreinToBallAut_coe_apply, kreinMoebiusMap_kreinCanonical]
    have hden_one : inner ℂ ξ x₀ + (a : ℂ) = 1 := by
      dsimp only [x₀, k]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      push_cast; field_simp [hnC_ne]; ring
    have hnum_eq : (U : H →L[ℂ] H) (boostPosOp ξ x₀) + (U : H →L[ℂ] H) ξ = x₀ := by
      dsimp only [x₀]
      rw [map_smul, boostPosOp_apply_self, map_smul, map_smul, hUξ, smul_neg, smul_neg,
        smul_smul, ← neg_smul, ← neg_one_smul ℂ ξ, ← add_smul]
      congr 1
      have hid := boostScalar_sub_one_mul_add_one ξ
      dsimp only [k, a] at *
      have hreal : -((-boostScalar ξ + 1) / ‖ξ‖ ^ 2 * boostScalar ξ) + (-1 : ℝ) =
          (-boostScalar ξ + 1) / ‖ξ‖ ^ 2 := by
        field_simp [hn2_pos.ne']; nlinarith [boostScalar_sq ξ]
      exact_mod_cast hreal
    change (inner ℂ ξ x₀ + (a : ℂ))⁻¹ •
      ((U : H →L[ℂ] H) (boostPosOp ξ x₀) + (U : H →L[ℂ] H) ξ) = x₀
    rw [hden_one, inv_one, one_smul, hnum_eq]
/-- **Parabolic criterion for `U = I • 1` and `‖ξ‖ = 1`**: for any unit vector `ξ : H`, taking the
unitary operator `Complex.I • 1` yields a parabolic element `kreinCanonical 0 U ξ` with unique
boundary fixed point `(((Complex.I - 1) / √2) : ℂ) • ξ`. -/
theorem isParabolicKrein_of_norm_eq_one {ξ : H} (hξ : ‖ξ‖ = 1) :
    ∃ U : unitary (H →L[ℂ] H),
      (U : H →L[ℂ] H) = Complex.I • 1 ∧ IsParabolicKrein (kreinCanonical 0 U ξ) := by
  have hU_mem : Complex.I • (1 : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, star_smul, star_one, RCLike.star_def, Complex.conj_I, smul_mul_smul_comm,
      mul_one, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_mul_smul_comm, mul_one, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
    exact ⟨rfl, rfl⟩
  let U : unitary (H →L[ℂ] H) := ⟨Complex.I • 1, hU_mem⟩
  refine ⟨U, rfl, ?_⟩
  set P : kreinIsometryGroup H := kreinCanonical 0 U ξ
  have ha : boostScalar ξ = Real.sqrt 2 := by
    rw [boostScalar_def, hξ, one_pow]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let k₀ : ℂ := (Complex.I - 1) / (Real.sqrt 2 : ℂ)
  have hk₀_quad : ∀ k : ℂ, k ^ 2 + (Real.sqrt 2 : ℂ) * (1 - Complex.I) * k - Complex.I =
      (k - k₀) ^ 2 := fun k ↦ by
    dsimp only [k₀]
    have hsq : ((Complex.I - 1) / (Real.sqrt 2 : ℂ)) ^ 2 = -Complex.I := by
      rw [div_pow, hsqrt2_sq]
      calc (Complex.I - 1) ^ 2 / 2 = (Complex.I ^ 2 - 2 * Complex.I + 1) / 2 := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    have hlin : -2 * ((Complex.I - 1) / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ) * (1 - Complex.I) := by
      rw [← hsqrt2_sq]; field_simp [hsqrt2_ne]; ring
    calc k ^ 2 + (Real.sqrt 2 : ℂ) * (1 - Complex.I) * k - Complex.I
        = k ^ 2 + (-2 * ((Complex.I - 1) / (Real.sqrt 2 : ℂ))) * k +
            ((Complex.I - 1) / (Real.sqrt 2 : ℂ)) ^ 2 := by rw [hlin, hsq]; ring
      _ = (k - (Complex.I - 1) / (Real.sqrt 2 : ℂ)) ^ 2 := by ring
  have hk₀_norm : ‖k₀‖ = 1 := by
    dsimp only [k₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le, div_eq_one_iff_eq
      hsqrt2_pos.ne']
    have hnsq : ‖Complex.I - 1‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hnsq]
  have hcb_eq : (kreinToBallAut P).closedBallFixedPoints = {k₀ • ξ} := by
    ext x
    refine ⟨fun ⟨hx_cb, hx_fix⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [mem_singleton_iff]
      rw [closedBallExtend_kreinToBallAut, kreinMoebiusMap_kreinCanonical, ha] at hx_fix
      have hden_ne : inner ℂ ξ x + (Real.sqrt 2 : ℂ) ≠ 0 := by
        rw [← ha]; exact inner_add_boostScalar_ne_zero ξ hx_cb
      have heq := (inv_smul_eq_iff₀ hden_ne).mp hx_fix
      set k : ℂ := inner ℂ ξ x
      set y : H := x - k • ξ
      have hy_orth : inner ℂ ξ y = 0 := by
        dsimp only [y, k]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]; simp
      have hx_decomp : x = k • ξ + y := by dsimp only [y]; abel
      have hboost_x : boostPosOp ξ x = (k * (Real.sqrt 2 : ℂ)) • ξ + y := by
        rw [hx_decomp, map_add, map_smul, boostPosOp_apply_self, ha, smul_smul,
          boostPosOp_apply_of_mem_orthogonal
            (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy_orth)]
      have hlhs_in : inner ℂ ξ ((U : H →L[ℂ] H) (boostPosOp ξ x) + (U : H →L[ℂ] H) ξ) =
          Complex.I * (k * (Real.sqrt 2 : ℂ) + 1) := by
        change inner ℂ ξ (Complex.I • boostPosOp ξ x + Complex.I • ξ) = _
        rw [hboost_x, smul_add, smul_smul, inner_add_right, inner_add_right, inner_smul_right,
          inner_smul_right, inner_smul_right, hy_orth, inner_self_eq_norm_sq_to_K, hξ]
        simp; ring
      have hrhs_in : inner ℂ ξ ((inner ℂ ξ x + (Real.sqrt 2 : ℂ)) • x) =
          (k + (Real.sqrt 2 : ℂ)) * k := by rw [inner_smul_right]
      have hk_eq : k = k₀ := by
        have hin := congrArg (inner ℂ ξ) heq
        rw [hlhs_in, hrhs_in] at hin
        have hzero : k ^ 2 + (Real.sqrt 2 : ℂ) * (1 - Complex.I) * k - Complex.I = 0 := by
          linear_combination -hin
        rw [hk₀_quad k] at hzero
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
      have hy_zero : y = 0 := by
        have hpyth : ‖x‖ ^ 2 = ‖k₀ • ξ‖ ^ 2 + ‖y‖ ^ 2 := by
          conv_lhs => rw [hx_decomp, hk_eq, @norm_add_sq ℂ]
          rw [inner_smul_left, hy_orth, mul_zero]; simp
        rw [norm_smul, hk₀_norm, hξ, one_mul, one_pow] at hpyth
        have hx_le1 : ‖x‖ ^ 2 ≤ 1 := by
          have h1 := mem_closedBall_zero_iff.mp hx_cb; nlinarith [norm_nonneg x]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖y‖]))
      rw [hx_decomp, hk_eq, hy_zero, add_zero]
    · rw [mem_singleton_iff.mp hx]
      have hx₀_norm : ‖k₀ • ξ‖ = 1 := by rw [norm_smul, hk₀_norm, hξ, one_mul]
      refine ⟨mem_closedBall_zero_iff.mpr hx₀_norm.le, ?_⟩
      rw [closedBallExtend_kreinToBallAut, kreinMoebiusMap_kreinCanonical, ha]
      have hden_ne : inner ℂ ξ (k₀ • ξ) + (Real.sqrt 2 : ℂ) ≠ 0 := by
        rw [← ha]; exact inner_add_boostScalar_ne_zero ξ (mem_closedBall_zero_iff.mpr hx₀_norm.le)
      have hroot : Complex.I * (k₀ * (Real.sqrt 2 : ℂ) + 1) = (k₀ + (Real.sqrt 2 : ℂ)) * k₀ := by
        have hz := hk₀_quad k₀
        rw [sub_self, zero_pow two_ne_zero] at hz
        linear_combination -hz
      have hnum : (U : H →L[ℂ] H) (boostPosOp ξ (k₀ • ξ)) + (U : H →L[ℂ] H) ξ =
          (inner ℂ ξ (k₀ • ξ) + (Real.sqrt 2 : ℂ)) • (k₀ • ξ) := by
        change Complex.I • boostPosOp ξ (k₀ • ξ) + Complex.I • ξ = _
        rw [map_smul, boostPosOp_apply_self, ha, smul_smul, smul_smul, ← add_smul,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
        simp only [one_pow, RCLike.ofReal_one, mul_one, smul_smul]
        congr 1; linear_combination hroot
      rw [hnum, inv_smul_smul₀ hden_ne]
  have hno_ell : ¬ (kreinToBallAut P).IsElliptic := by
    rw [HilbertBallAut.isElliptic_def, Set.not_nonempty_iff_eq_empty]
    ext x; simp only [HilbertBallAut.mem_ballFixedPoints_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx_ball, hgx⟩
    have hx_cb : x ∈ (kreinToBallAut P).closedBallFixedPoints :=
      ⟨ball_subset_closedBall hx_ball, by rwa [(kreinToBallAut P).closedBallExtend_of_mem_ball
        hx_ball]⟩
    rw [hcb_eq, mem_singleton_iff] at hx_cb
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball
    rw [hx_cb, norm_smul, hk₀_norm, hξ, one_mul] at hx_lt; linarith
  rw [isParabolicKrein_iff, HilbertBallAut.isParabolic_iff]
  have hempty : (kreinToBallAut P).ballFixedPoints = ∅ := Set.not_nonempty_iff_eq_empty.mp hno_ell
  rw [← (kreinToBallAut P).closedBallFixedPoints_eq_sphereFixedPoints_of_ballFixedPoints_eq_empty
    hempty, hcb_eq, Set.ncard_singleton]
  exact ⟨hno_ell, rfl⟩
/-- **Inhabitation of all three dynamical types on `ℓ²(ℕ, ℂ)`**: the group
`kreinIsometryGroup (lp (fun _ : ℕ ↦ ℂ) 2)` contains concrete elliptic, hyperbolic, and parabolic
isometries. -/
theorem exists_elliptic_hyperbolic_parabolic_l2 :
    (∃ T : kreinIsometryGroup (lp (fun _ : ℕ ↦ ℂ) 2), IsEllipticKrein T) ∧
      (∃ T : kreinIsometryGroup (lp (fun _ : ℕ ↦ ℂ) 2), IsHyperbolicKrein T) ∧
      (∃ T : kreinIsometryGroup (lp (fun _ : ℕ ↦ ℂ) 2), IsParabolicKrein T) := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  refine ⟨⟨1, isEllipticKrein_of_mul_self_eq_one (mul_one 1)⟩,
    ⟨kreinBoost e₀, ?_⟩, ?_⟩
  · have hself : IsSelfAdjoint (kreinOp (kreinBoost e₀)) := isSelfAdjoint_kreinOp_kreinBoost e₀
    have hnorm : IsStarNormal (kreinOp (kreinBoost e₀)) := ⟨by rw [hself.star_eq]⟩
    rw [kreinBoost_def] at hnorm ⊢
    exact isHyperbolicKrein_of_isStarNormal he₀_ne hnorm
  · obtain ⟨U, -, hP⟩ := isParabolicKrein_of_norm_eq_one he₀_norm
    exact ⟨kreinCanonical 0 U e₀, hP⟩

end DynamicalClassification
end Papers.arxiv_2108_05703
end
