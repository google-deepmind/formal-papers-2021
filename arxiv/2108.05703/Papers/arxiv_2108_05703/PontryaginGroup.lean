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

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Pontryagin Isometry Group of `H ⊕ ℂ`, Block Calculus, and Canonical Decomposition

Linear representation `G` (`Papers.arxiv_2108_05703.kreinIsometryGroup H`) of the automorphism
group of the complex Hilbert ball on the `L²` direct sum `WithLp 2 (H × ℂ)` equipped with the
indefinite sesquilinear form `𝒜((x, λ), (y, μ)) = ⟪y, x⟫_ℂ - λ * conj μ`.

Note on inner-product convention: the source paper takes `<x, y>` to be linear in the first
variable and conjugate-linear in the second variable, whereas Mathlib's `inner ℂ u v` is
conjugate-linear in `u` and linear in `v`; accordingly `<x, y>_paper = inner ℂ y x`.

## Main declarations

* `Papers.arxiv_2108_05703.kreinForm`, `Papers.arxiv_2108_05703.kreinSignature`: the indefinite
  sesquilinear form `𝒜` and self-adjoint involutive signature operator `A' = diag(I_H, -1)` on
  `WithLp 2 (H × ℂ)`.
* `Papers.arxiv_2108_05703.injective_of_kreinForm_eq`,
  `Papers.arxiv_2108_05703.exists_norm_bound_of_kreinForm_eq`,
  `Papers.arxiv_2108_05703.continuous_of_kreinForm_eq`: automatic injectivity, norm boundedness,
  and continuity of every algebraic linear map on `WithLp 2 (H × ℂ)` leaving `kreinForm` invariant.
* `Papers.arxiv_2108_05703.kreinIsometryGroup`, `Papers.arxiv_2108_05703.kreinAlgIsometryGroup`,
  `Papers.arxiv_2108_05703.kreinIsometryGroupEquivAlg`, `Papers.arxiv_2108_05703.kreinOp`:
  the group `G` of bounded invertible `𝒜`-isometries and its canonical isomorphism with the group of
  all bijective linear `𝒜`-isometries.
* `Papers.arxiv_2108_05703.kreinBlockCLM`,
  `Papers.arxiv_2108_05703.exists_kreinBlockCLM_of_kreinIsometryGroup`: `2 × 2` block operators
  on `WithLp 2 (H × ℂ)` and the general block characterization of `G`.
* `Papers.arxiv_2108_05703.boostScalar`, `Papers.arxiv_2108_05703.boostPosOp`,
  `Papers.arxiv_2108_05703.kreinCanonical`, `Papers.arxiv_2108_05703.kreinUnitaryLift`,
  `Papers.arxiv_2108_05703.kreinBoost`, `Papers.arxiv_2108_05703.kreinPhase`: the positive
  boost operator `A_ξ`, canonical parametrized elements of `G`, unitary lifts, hyperbolic boosts,
  and scalar phases.
* `Papers.arxiv_2108_05703.exists_kreinCanonical_eq`,
  `Papers.arxiv_2108_05703.exists_unitary_mul_isSelfAdjoint`,
  `Papers.arxiv_2108_05703.center_kreinIsometryGroup`: canonical
  `e^{iθ} [[U A_ξ, U ξ], [<·, ξ>, a]]` factorization of `G`, unitary-times-self-adjoint
  factorization, and center `Z(G) = {e^{iθ} I}`.

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`):
* Section 2, lines 58–74: `kreinForm`, `injective_of_kreinForm_eq`,
  `exists_norm_bound_of_kreinForm_eq`, `continuous_of_kreinForm_eq`, `kreinIsometryGroup`,
  `kreinIsometryGroupEquivAlg`, `kreinBlockCLM`, `exists_kreinBlockCLM_of_kreinIsometryGroup`,
  `center_kreinIsometryGroup`.
* Section 3, Proposition 3.1 and lines 106–149: `kreinSignature`,
  `kreinForm_eq_inner_kreinSignature`, `forall_kreinForm_map_eq_iff`, `boostScalar`, `boostPosOp`,
  `kreinCanonical`, `exists_kreinCanonical_eq`, `star_kreinOp_kreinCanonical`,
  `kreinOp_kreinCanonical_inv`, `kreinUnitaryLift`, `kreinBoost`,
  `exists_unitary_mul_isSelfAdjoint`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ComplexConjugate

namespace Papers.arxiv_2108_05703

open InnerProductSpace

private lemma complex_inner_eq (w z : ℂ) : inner ℂ w z = z * starRingEnd ℂ w := by
  calc
    inner ℂ w z = inner ℂ (w • (1 : ℂ)) (z • (1 : ℂ)) := by simp
    _ = starRingEnd ℂ w * (z * inner ℂ (1 : ℂ) (1 : ℂ)) := by
      rw [inner_smul_left, inner_smul_right]
    _ = z * starRingEnd ℂ w := by
      rw [inner_self_eq_norm_sq_to_K, norm_one]
      simp [mul_comm]

section KreinForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Indefinite Pontryagin sesquilinear form `𝒜((x, λ), (y, μ)) = ⟪y, x⟫_ℂ - λ * conj μ` on
`WithLp 2 (H × ℂ)`, linear in the first argument and conjugate-linear in the second argument. -/
def kreinForm (u v : WithLp 2 (H × ℂ)) : ℂ :=
  inner ℂ (WithLp.ofLp v).1 (WithLp.ofLp u).1 -
    (WithLp.ofLp u).2 * starRingEnd ℂ (WithLp.ofLp v).2

theorem kreinForm_def (u v : WithLp 2 (H × ℂ)) :
    kreinForm u v =
      inner ℂ (WithLp.ofLp v).1 (WithLp.ofLp u).1 -
        (WithLp.ofLp u).2 * starRingEnd ℂ (WithLp.ofLp v).2 := by
  rfl

@[simp, grind =]
theorem kreinForm_toLp (x y : H) (z w : ℂ) :
    kreinForm (WithLp.toLp 2 (x, z)) (WithLp.toLp 2 (y, w)) =
      inner ℂ y x - z * starRingEnd ℂ w := by rfl

@[simp, grind =]
theorem kreinForm_zero_left (v : WithLp 2 (H × ℂ)) : kreinForm 0 v = 0 := by simp [kreinForm_def]

@[simp, grind =]
theorem kreinForm_zero_right (u : WithLp 2 (H × ℂ)) : kreinForm u 0 = 0 := by simp [kreinForm_def]

/-- Linearity of `kreinForm` in its first argument with respect to addition. -/
theorem kreinForm_add_left (u₁ u₂ v : WithLp 2 (H × ℂ)) :
    kreinForm (u₁ + u₂) v = kreinForm u₁ v + kreinForm u₂ v := by
  simp only [kreinForm_def, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_right, add_mul]
  ring

/-- Additivity of `kreinForm` in its second argument. -/
theorem kreinForm_add_right (u v₁ v₂ : WithLp 2 (H × ℂ)) :
    kreinForm u (v₁ + v₂) = kreinForm u v₁ + kreinForm u v₂ := by
  simp only [kreinForm_def, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_left, map_add,
    mul_add]
  ring

/-- Complex-linearity of `kreinForm` in its first argument. -/
theorem kreinForm_smul_left (c : ℂ) (u v : WithLp 2 (H × ℂ)) :
    kreinForm (c • u) v = c * kreinForm u v := by
  simp only [kreinForm_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right,
    smul_eq_mul]
  ring

/-- Conjugate-linearity of `kreinForm` in its second argument. -/
theorem kreinForm_smul_right (c : ℂ) (u v : WithLp 2 (H × ℂ)) :
    kreinForm u (c • v) = starRingEnd ℂ c * kreinForm u v := by
  simp only [kreinForm_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
    smul_eq_mul, map_mul]
  ring

/-- Conjugate-symmetry `conj (kreinForm u v) = kreinForm v u` of `kreinForm`. -/
theorem kreinForm_conj_symm (u v : WithLp 2 (H × ℂ)) :
    starRingEnd ℂ (kreinForm u v) = kreinForm v u := by
  simp only [kreinForm_def, map_sub, map_mul, inner_conj_symm, RCLike.conj_conj]
  ring

/-- Quadratic evaluation `kreinForm u u = ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2` on the diagonal. -/
theorem kreinForm_self (u : WithLp 2 (H × ℂ)) :
    kreinForm u u = ((‖(WithLp.ofLp u).1‖ ^ 2 - ‖(WithLp.ofLp u).2‖ ^ 2 : ℝ) : ℂ) := by
  rw [kreinForm_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_pow]

/-- Signature operator `A'(x, λ) = (x, -λ)` on `WithLp 2 (H × ℂ)` representing `kreinForm` via the
`L²` inner product. -/
def kreinSignature : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℂ H ℂ).prod (-WithLp.sndL 2 ℂ H ℂ)

theorem kreinSignature_def :
    kreinSignature (H := H) =
      (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
        (WithLp.fstL 2 ℂ H ℂ).prod (-WithLp.sndL 2 ℂ H ℂ) := by
  rfl

@[simp, grind =]
theorem kreinSignature_apply (u : WithLp 2 (H × ℂ)) :
    kreinSignature u = WithLp.toLp 2 ((WithLp.ofLp u).1, -(WithLp.ofLp u).2) := by
  rfl

@[simp, grind =]
theorem kreinSignature_mul_self :
    (kreinSignature (H := H)) * kreinSignature = 1 := by
  ext u
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg _)

@[simp, grind =]
theorem kreinSignature_comp_self :
    (kreinSignature (H := H)).comp kreinSignature = .id ℂ (WithLp 2 (H × ℂ)) :=
  kreinSignature_mul_self

/-- Representation of `kreinForm` by `kreinSignature` in the Hilbert direct-sum inner product:
`kreinForm u v = ⟪v, kreinSignature u⟫_ℂ`. -/
theorem kreinForm_eq_inner_kreinSignature (u v : WithLp 2 (H × ℂ)) :
    kreinForm u v = inner ℂ v (kreinSignature u) := by
  rw [WithLp.prod_inner_apply, kreinSignature_apply, kreinForm_def, inner_neg_right,
    complex_inner_eq, sub_eq_add_neg]

end KreinForm

section KreinSignatureAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp, grind =]
theorem star_kreinSignature :
    star (kreinSignature (H := H)) = kreinSignature := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  simp only [WithLp.prod_inner_apply, kreinSignature_apply, inner_neg_left, inner_neg_right]

/-- The signature operator `kreinSignature` is self-adjoint on `WithLp 2 (H × ℂ)`. -/
theorem isSelfAdjoint_kreinSignature :
    IsSelfAdjoint (kreinSignature (H := H)) :=
  star_kreinSignature

/-- The signature operator `kreinSignature` is unitary on `WithLp 2 (H × ℂ)`. -/
theorem kreinSignature_mem_unitary :
    (kreinSignature (H := H)) ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) := by
  rw [Unitary.mem_iff, star_kreinSignature, kreinSignature_mul_self]
  exact ⟨rfl, rfl⟩

/-- A bounded linear operator `T` on `WithLp 2 (H × ℂ)` leaves `kreinForm` invariant if and only if
`star T * kreinSignature * T = kreinSignature`. -/
theorem forall_kreinForm_map_eq_iff (T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :
    (∀ u v, kreinForm (T u) (T v) = kreinForm u v) ↔
      star T * kreinSignature * T = kreinSignature := by
  constructor
  · intro h
    ext u
    refine ext_inner_left ℂ fun v ↦ ?_
    have hmul :
        ((star T * kreinSignature * T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) u) =
          (T.adjoint) (kreinSignature (T u)) := rfl
    rw [hmul, ContinuousLinearMap.adjoint_inner_right, ← kreinForm_eq_inner_kreinSignature,
      h u v, kreinForm_eq_inner_kreinSignature]
  · intro h u v
    have hmul :
        (T.adjoint) (kreinSignature (T u)) =
          ((star T * kreinSignature * T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) u) := rfl
    rw [kreinForm_eq_inner_kreinSignature, ← ContinuousLinearMap.adjoint_inner_right, hmul, h,
      ← kreinForm_eq_inner_kreinSignature]

end KreinSignatureAdjoint

section AutomaticBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every algebraic linear operator on `WithLp 2 (H × ℂ)` leaving `kreinForm` invariant is
injective. -/
theorem injective_of_kreinForm_eq {L : WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (H × ℂ)}
    (hL : ∀ u v, kreinForm (L u) (L v) = kreinForm u v) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have h0 : inner ℂ (kreinSignature u) (kreinSignature u) = 0 := by
    rw [← kreinForm_eq_inner_kreinSignature, ← hL u (kreinSignature u), hu, kreinForm_zero_left]
  have hsu : kreinSignature u = 0 := inner_self_eq_zero.mp h0
  have hu0 : u = kreinSignature (kreinSignature u) :=
    (DFunLike.congr_fun kreinSignature_mul_self u).symm
  rw [hu0, hsu, map_zero]

/-- Every algebraic linear operator on `WithLp 2 (H × ℂ)` leaving `kreinForm` invariant is
norm-bounded, with no continuity or surjectivity assumption on `L`. -/
theorem exists_norm_bound_of_kreinForm_eq {L : WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (H × ℂ)}
    (hL : ∀ u v, kreinForm (L u) (L v) = kreinForm u v) :
    ∃ C ≥ 0, ∀ u, ‖L u‖ ≤ C * ‖u‖ := by
  set e₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (0, 1)
  set ξ : H := (WithLp.ofLp (L e₀)).1
  set a : ℂ := (WithLp.ofLp (L e₀)).2
  have he₀ : ‖ξ‖ ^ 2 - ‖a‖ ^ 2 = -1 := by
    have h := hL e₀ e₀
    rw [kreinForm_self, kreinForm_self] at h
    have hre := Complex.ofReal_injective h
    simpa [e₀, ξ, a] using hre
  have ha_sq : ‖a‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by linarith
  have hvec (x : H) : ‖L (WithLp.toLp 2 (x, 0))‖ ^ 2 ≤ (1 + 2 * ‖ξ‖ ^ 2) * ‖x‖ ^ 2 := by
    set u₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (x, 0)
    set y : H := (WithLp.ofLp (L u₀)).1
    set φ : ℂ := (WithLp.ofLp (L u₀)).2
    have hxx : ‖y‖ ^ 2 - ‖φ‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := hL u₀ u₀
      rw [kreinForm_self, kreinForm_self] at h
      have hre := Complex.ofReal_injective h
      simpa [u₀, y, φ] using hre
    have hx0 : inner ℂ ξ y - φ * starRingEnd ℂ a = 0 := by
      have h := hL u₀ e₀
      have hrhs : kreinForm u₀ e₀ = 0 := by simp [u₀, e₀]
      rw [hrhs, kreinForm_def] at h
      exact h
    have hφa : ‖φ‖ * ‖a‖ ≤ ‖ξ‖ * ‖y‖ := by
      have heq : φ * starRingEnd ℂ a = inner ℂ ξ y := (sub_eq_zero.mp hx0).symm
      calc
        ‖φ‖ * ‖a‖ = ‖φ * starRingEnd ℂ a‖ := by rw [norm_mul, RCLike.norm_conj]
        _ = ‖inner ℂ ξ y‖ := by rw [heq]
        _ ≤ ‖ξ‖ * ‖y‖ := norm_inner_le_norm ξ y
    have hφ_sq : ‖φ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖x‖ ^ 2 := by
      have hsq : ‖φ‖ ^ 2 * ‖a‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖y‖ ^ 2 := by
        have h1 := mul_self_le_mul_self (by positivity) hφa
        nlinarith
      nlinarith [ha_sq, hxx]
    have hy_sq : ‖y‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) * ‖x‖ ^ 2 := by nlinarith [hxx, hφ_sq]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖ ^ 2 + ‖φ‖ ^ 2 ≤ (1 + 2 * ‖ξ‖ ^ 2) * ‖x‖ ^ 2
    linarith
  have he₀_norm : ‖L e₀‖ ^ 2 = 1 + 2 * ‖ξ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖ξ‖ ^ 2 + ‖a‖ ^ 2 = 1 + 2 * ‖ξ‖ ^ 2
    linarith
  refine ⟨Real.sqrt (2 * (1 + 2 * ‖ξ‖ ^ 2)), Real.sqrt_nonneg _, fun u ↦ ?_⟩
  have hdecomp : u = WithLp.toLp 2 ((WithLp.ofLp u).1, 0) + (WithLp.ofLp u).2 • e₀ := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [e₀]
  have htri :
      ‖L u‖ ≤ ‖L (WithLp.toLp 2 ((WithLp.ofLp u).1, 0))‖ + ‖(WithLp.ofLp u).2‖ * ‖L e₀‖ := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
  have hsq_bound : ‖L u‖ ^ 2 ≤ (2 * (1 + 2 * ‖ξ‖ ^ 2)) * ‖u‖ ^ 2 := by
    set p := ‖L (WithLp.toLp 2 ((WithLp.ofLp u).1, 0))‖
    set q := ‖(WithLp.ofLp u).2‖ * ‖L e₀‖
    have hpq : ‖L u‖ ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
      have h1 : ‖L u‖ ^ 2 ≤ (p + q) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (L u)]) htri
      nlinarith [sq_nonneg (p - q)]
    have hq2 : q ^ 2 = (1 + 2 * ‖ξ‖ ^ 2) * ‖(WithLp.ofLp u).2‖ ^ 2 := by
      dsimp only [q]
      rw [mul_pow, he₀_norm]
      ring
    have hu_norm : ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 u
    nlinarith [hvec (WithLp.ofLp u).1]
  rw [← Real.sqrt_sq (norm_nonneg (L u)), ← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsq_bound

/-- Every algebraic linear operator on `WithLp 2 (H × ℂ)` leaving `kreinForm` invariant is
automatically continuous. -/
theorem continuous_of_kreinForm_eq {L : WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (H × ℂ)}
    (hL : ∀ u v, kreinForm (L u) (L v) = kreinForm u v) :
    Continuous L := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_kreinForm_eq hL
  exact (L.mkContinuous C hC).continuous

end AutomaticBoundedness

section KreinIsometryGroup

/-- Subgroup of all algebraic linear automorphisms of `WithLp 2 (H × ℂ)` leaving `kreinForm`
invariant. -/
def kreinAlgIsometryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Subgroup (WithLp 2 (H × ℂ) ≃ₗ[ℂ] WithLp 2 (H × ℂ)) where
  carrier := {e | ∀ x y, kreinForm (e x) (e y) = kreinForm x y}
  one_mem' _ _ := rfl
  mul_mem' {e₁ e₂} he₁ he₂ x y := (he₁ (e₂ x) (e₂ y)).trans (he₂ x y)
  inv_mem' {e} he x y := by
    have hx : e (e⁻¹ x) = x := e.apply_symm_apply x
    have hy : e (e⁻¹ y) = y := e.apply_symm_apply y
    rw [← he (e⁻¹ x) (e⁻¹ y), hx, hy]

@[simp, grind =]
theorem mem_kreinAlgIsometryGroup_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : WithLp 2 (H × ℂ) ≃ₗ[ℂ] WithLp 2 (H × ℂ)} :
    e ∈ kreinAlgIsometryGroup H ↔ ∀ x y, kreinForm (e x) (e y) = kreinForm x y := by
  rfl

/-- The Pontryagin isometry group `G` of all invertible bounded linear operators on
`WithLp 2 (H × ℂ)` leaving `kreinForm` invariant. -/
def kreinIsometryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Subgroup ((WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))ˣ) where
  carrier := {u | ∀ x y,
    kreinForm ((u : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) x)
      ((u : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) y) = kreinForm x y}
  one_mem' _ _ := rfl
  mul_mem' {u₁ u₂} hu₁ hu₂ x y := (hu₁ (u₂.1 x) (u₂.1 y)).trans (hu₂ x y)
  inv_mem' {u} hu x y := by
    have hux : u.1 (u⁻¹.1 x) = x := DFunLike.congr_fun u.val_inv x
    have huy : u.1 (u⁻¹.1 y) = y := DFunLike.congr_fun u.val_inv y
    rw [← hu (u⁻¹.1 x) (u⁻¹.1 y), hux, huy]

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp, grind =]
theorem mem_kreinIsometryGroup_iff {u : (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))ˣ} :
    u ∈ kreinIsometryGroup H ↔
      ∀ x y, kreinForm ((u : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) x)
        ((u : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) y) = kreinForm x y := by
  rfl

/-- Underlying bounded linear operator on `WithLp 2 (H × ℂ)` of an element of
`kreinIsometryGroup H`. -/
def kreinOp (T : kreinIsometryGroup H) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  ((T : (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))ˣ) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))

theorem kreinOp_def (T : kreinIsometryGroup H) :
    kreinOp T = ((T : (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))ˣ) :
      WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) := by
  rfl

@[simp, grind =]
theorem kreinOp_one : kreinOp (1 : kreinIsometryGroup H) = 1 := by rfl

@[simp, grind =]
theorem kreinOp_mul (S T : kreinIsometryGroup H) : kreinOp (S * T) = kreinOp S * kreinOp T := by rfl

/-- The operator map `kreinOp` from `kreinIsometryGroup H` to bounded operators is injective. -/
theorem kreinOp_injective : Function.Injective (kreinOp (H := H)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

@[simp, grind =]
theorem kreinOp_inj {S T : kreinIsometryGroup H} : kreinOp S = kreinOp T ↔ S = T :=
  kreinOp_injective.eq_iff

/-- Right inverse identity `kreinOp T * kreinOp T⁻¹ = 1`. -/
theorem kreinOp_mul_inv (T : kreinIsometryGroup H) : kreinOp T * kreinOp T⁻¹ = 1 := T.1.val_inv

/-- Left inverse identity `kreinOp T⁻¹ * kreinOp T = 1`. -/
theorem kreinOp_inv_mul (T : kreinIsometryGroup H) : kreinOp T⁻¹ * kreinOp T = 1 := T.1.inv_val

/-- Every element of `kreinIsometryGroup H` has invertible underlying bounded operator. -/
theorem isUnit_kreinOp (T : kreinIsometryGroup H) :
    IsUnit (kreinOp T) :=
  T.1.isUnit

/-- Every element of `kreinIsometryGroup H` preserves `kreinForm`. -/
theorem kreinForm_kreinOp (T : kreinIsometryGroup H) (u v : WithLp 2 (H × ℂ)) :
    kreinForm (kreinOp T u) (kreinOp T v) = kreinForm u v :=
  T.2 u v

end Basic

section AdjointAndEquivAlg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical multiplicative isomorphism between `kreinIsometryGroup H` and the group
`kreinAlgIsometryGroup H` of all bijective algebraic linear operators on `WithLp 2 (H × ℂ)` leaving
`kreinForm` invariant, established via automatic continuity of `e` and `e.symm`. -/
def kreinIsometryGroupEquivAlg : kreinIsometryGroup H ≃* kreinAlgIsometryGroup H where
  toFun T :=
    ⟨LinearEquiv.ofLinearMap (kreinOp T).toLinearMap (kreinOp T⁻¹).toLinearMap
        (ContinuousLinearMap.coe_inj.mpr (kreinOp_mul_inv T))
        (ContinuousLinearMap.coe_inj.mpr (kreinOp_inv_mul T)),
      fun x y ↦ kreinForm_kreinOp T x y⟩
  invFun e :=
    ⟨{ val := ⟨e.1.toLinearMap, continuous_of_kreinForm_eq e.2⟩
       inv := ⟨e.1.symm.toLinearMap,
         continuous_of_kreinForm_eq ((kreinAlgIsometryGroup H).inv_mem e.2)⟩
       val_inv := by ext x; exact e.1.apply_symm_apply x
       inv_val := by ext x; exact e.1.symm_apply_apply x },
      e.2⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =]
theorem kreinIsometryGroupEquivAlg_apply_apply (T : kreinIsometryGroup H)
    (u : WithLp 2 (H × ℂ)) :
    (kreinIsometryGroupEquivAlg T : WithLp 2 (H × ℂ) ≃ₗ[ℂ] WithLp 2 (H × ℂ)) u = kreinOp T u := by
  rfl

@[simp, grind =]
theorem kreinOp_kreinIsometryGroupEquivAlg_symm_apply (e : kreinAlgIsometryGroup H)
    (u : WithLp 2 (H × ℂ)) :
    kreinOp (kreinIsometryGroupEquivAlg.symm e) u =
      (e : WithLp 2 (H × ℂ) ≃ₗ[ℂ] WithLp 2 (H × ℂ)) u := by
  rfl

end AdjointAndEquivAlg

section CompleteAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Algebraic `kreinSignature`-unitarity relation `star (kreinOp T) * A' * kreinOp T = A'`. -/
theorem star_kreinOp_mul_kreinSignature_mul_kreinOp (T : kreinIsometryGroup H) :
    star (kreinOp T) * kreinSignature * kreinOp T = kreinSignature :=
  (forall_kreinForm_map_eq_iff (kreinOp T)).mp (kreinForm_kreinOp T)

@[simp, grind =]
theorem kreinOp_inv (T : kreinIsometryGroup H) :
    kreinOp T⁻¹ = kreinSignature * star (kreinOp T) * kreinSignature := by
  have h1 :
      kreinSignature * (star (kreinOp T) * kreinSignature * kreinOp T) * kreinOp T⁻¹ =
        kreinSignature * kreinSignature * kreinOp T⁻¹ :=
    congrArg (fun M ↦ kreinSignature * M * kreinOp T⁻¹)
      (star_kreinOp_mul_kreinSignature_mul_kreinOp T)
  have hmul : kreinSignature * (star (kreinOp T) * kreinSignature * kreinOp T) * kreinOp T⁻¹ =
      (kreinSignature * star (kreinOp T) * kreinSignature) * (kreinOp T * kreinOp T⁻¹) := by
    simp only [mul_assoc]
  rw [hmul, kreinOp_mul_inv, mul_one, kreinSignature_mul_self, one_mul] at h1
  exact h1.symm

/-- Dual `kreinSignature`-unitarity relation `kreinOp T * A' * star (kreinOp T) = A'`. -/
theorem kreinOp_mul_kreinSignature_mul_star_kreinOp (T : kreinIsometryGroup H) :
    kreinOp T * kreinSignature * star (kreinOp T) = kreinSignature := by
  have h := star_kreinOp_mul_kreinSignature_mul_kreinOp T⁻¹
  rw [kreinOp_inv] at h
  simp only [star_mul, star_star, star_kreinSignature] at h
  have h2 :
      kreinSignature *
          (kreinSignature * kreinOp T * kreinSignature * kreinSignature *
            (kreinSignature * star (kreinOp T) * kreinSignature)) *
          kreinSignature =
        kreinSignature * kreinSignature * kreinSignature :=
    congrArg (fun M ↦ kreinSignature * M * kreinSignature) h
  have lhs_eq :
      kreinSignature *
          (kreinSignature * kreinOp T * kreinSignature * kreinSignature *
            (kreinSignature * star (kreinOp T) * kreinSignature)) *
          kreinSignature =
        kreinOp T * kreinSignature * star (kreinOp T) := by
    calc
      kreinSignature *
            (kreinSignature * kreinOp T * kreinSignature * kreinSignature *
              (kreinSignature * star (kreinOp T) * kreinSignature)) *
            kreinSignature
          = (kreinSignature * kreinSignature) * kreinOp T *
              (kreinSignature * kreinSignature) * kreinSignature * star (kreinOp T) *
              (kreinSignature * kreinSignature) := by simp only [mul_assoc]
      _ = kreinOp T * kreinSignature * star (kreinOp T) := by
        simp [kreinSignature_mul_self]
  rwa [lhs_eq, kreinSignature_mul_self, one_mul] at h2

end CompleteAdjoint

end KreinIsometryGroup

section BlockOperator

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded `2 × 2` block operator `[[A, ξ], [<·, η>_paper, a]]` on `WithLp 2 (H × ℂ)`, mapping
`(x, z)` to `(A x + z • ξ, inner ℂ η x + a * z)`. -/
def kreinBlockCLM (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
    (A ∘L WithLp.fstL 2 ℂ H ℂ + (WithLp.sndL 2 ℂ H ℂ).smulRight ξ).prod
      (innerSL ℂ η ∘L WithLp.fstL 2 ℂ H ℂ + a • WithLp.sndL 2 ℂ H ℂ)

theorem kreinBlockCLM_def (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    kreinBlockCLM A ξ η a =
      (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
        (A ∘L WithLp.fstL 2 ℂ H ℂ + (WithLp.sndL 2 ℂ H ℂ).smulRight ξ).prod
          (innerSL ℂ η ∘L WithLp.fstL 2 ℂ H ℂ + a • WithLp.sndL 2 ℂ H ℂ) := by
  rfl

@[simp, grind =]
theorem kreinBlockCLM_apply (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) (u : WithLp 2 (H × ℂ)) :
    kreinBlockCLM A ξ η a u =
      WithLp.toLp 2 (A (WithLp.ofLp u).1 + (WithLp.ofLp u).2 • ξ,
        inner ℂ η (WithLp.ofLp u).1 + a * (WithLp.ofLp u).2) := by
  rfl

@[simp, grind =]
theorem kreinBlockCLM_eq_iff {A₁ A₂ : H →L[ℂ] H} {ξ₁ ξ₂ η₁ η₂ : H} {a₁ a₂ : ℂ} :
    kreinBlockCLM A₁ ξ₁ η₁ a₁ = kreinBlockCLM A₂ ξ₂ η₂ a₂ ↔
      A₁ = A₂ ∧ ξ₁ = ξ₂ ∧ η₁ = η₂ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x
    have hx := congrArg (fun u ↦ (WithLp.ofLp u).1)
      (DFunLike.congr_fun h (WithLp.toLp 2 (x, 0)))
    simpa using hx
  · have h0 := congrArg (fun u ↦ (WithLp.ofLp u).1)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, 1)))
    simpa using h0
  · refine ext_inner_right ℂ fun x ↦ ?_
    have hx := congrArg (fun u ↦ (WithLp.ofLp u).2)
      (DFunLike.congr_fun h (WithLp.toLp 2 (x, 0)))
    simpa using hx
  · have h0 := congrArg (fun u ↦ (WithLp.ofLp u).2)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, 1)))
    simpa using h0
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem kreinBlockCLM_zero :
    kreinBlockCLM (0 : H →L[ℂ] H) 0 0 0 = 0 := by
  ext u
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =]
theorem kreinBlockCLM_one :
    kreinBlockCLM (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  ext u
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =]
theorem kreinBlockCLM_smul (c : ℂ) (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    c • kreinBlockCLM A ξ η a =
      kreinBlockCLM (c • A) (c • ξ) (starRingEnd ℂ c • η) (c * a) := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [smul_add, smul_comm c]
  · simp only [smul_apply, kreinBlockCLM_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_snd,
      smul_eq_mul, inner_smul_left, RCLike.conj_conj]
    ring

@[simp, grind =]
theorem kreinBlockCLM_neg (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    -kreinBlockCLM A ξ η a = kreinBlockCLM (-A) (-ξ) (-η) (-a) := by
  simpa using kreinBlockCLM_smul (-1 : ℂ) A ξ η a

@[simp, grind =]
theorem kreinBlockCLM_add (A₁ A₂ : H →L[ℂ] H) (ξ₁ ξ₂ η₁ η₂ : H) (a₁ a₂ : ℂ) :
    kreinBlockCLM A₁ ξ₁ η₁ a₁ + kreinBlockCLM A₂ ξ₂ η₂ a₂ =
      kreinBlockCLM (A₁ + A₂) (ξ₁ + ξ₂) (η₁ + η₂) (a₁ + a₂) := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [add_apply, kreinBlockCLM_apply, WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add,
      smul_add]
    abel
  · simp only [add_apply, kreinBlockCLM_apply, WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.snd_add,
      inner_add_left]
    ring

@[simp, grind =]
theorem kreinBlockCLM_sub (A₁ A₂ : H →L[ℂ] H) (ξ₁ ξ₂ η₁ η₂ : H) (a₁ a₂ : ℂ) :
    kreinBlockCLM A₁ ξ₁ η₁ a₁ - kreinBlockCLM A₂ ξ₂ η₂ a₂ =
      kreinBlockCLM (A₁ - A₂) (ξ₁ - ξ₂) (η₁ - η₂) (a₁ - a₂) := by
  simp only [sub_eq_add_neg, kreinBlockCLM_neg, kreinBlockCLM_add]

/-- The signature operator `kreinSignature` equals `kreinBlockCLM 1 0 0 (-1)`. -/
theorem kreinSignature_eq_kreinBlockCLM :
    kreinSignature (H := H) = kreinBlockCLM 1 0 0 (-1) := by
  ext u
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

end General

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp, grind =]
theorem kreinBlockCLM_mul (A₁ A₂ : H →L[ℂ] H) (ξ₁ ξ₂ η₁ η₂ : H) (a₁ a₂ : ℂ) :
    kreinBlockCLM A₁ ξ₁ η₁ a₁ * kreinBlockCLM A₂ ξ₂ η₂ a₂ =
      kreinBlockCLM (A₁ * A₂ + (innerSL ℂ η₂).smulRight ξ₁)
        (A₁ ξ₂ + a₂ • ξ₁)
        ((star A₂) η₁ + starRingEnd ℂ a₁ • η₂)
        (inner ℂ η₁ ξ₂ + a₁ * a₂) := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [mul_apply_eq_comp, kreinBlockCLM_apply, WithLp.ofLp_toLp, map_add, map_smul,
      add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, add_smul, smul_add,
      smul_smul, mul_comm a₂]
    abel
  · simp only [mul_apply_eq_comp, kreinBlockCLM_apply, WithLp.ofLp_toLp, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_conj,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    ring

@[simp, grind =]
theorem star_kreinBlockCLM (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    star (kreinBlockCLM A ξ η a) = kreinBlockCLM (star A) η ξ (starRingEnd ℂ a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  simp only [WithLp.prod_inner_apply, kreinBlockCLM_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, complex_inner_eq, map_mul, RCLike.conj_conj,
    inner_conj_symm]
  ring

/-- Every bounded operator on `WithLp 2 (H × ℂ)` admits a unique `2 × 2` block decomposition
`kreinBlockCLM A ξ η a`. -/
theorem exists_eq_kreinBlockCLM (M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :
    ∃ (A : H →L[ℂ] H) (ξ η : H) (a : ℂ), M = kreinBlockCLM A ξ η a := by
  let inlH : H →L[ℂ] WithLp 2 (H × ℂ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℂ H).prod 0
  let A : H →L[ℂ] H := WithLp.fstL 2 ℂ H ℂ ∘L M ∘L inlH
  let φ : StrongDual ℂ H := WithLp.sndL 2 ℂ H ℂ ∘L M ∘L inlH
  let η : H := (toDual ℂ H).symm φ
  let e₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (0, 1)
  refine ⟨A, (WithLp.ofLp (M e₀)).1, η, (WithLp.ofLp (M e₀)).2, ?_⟩
  ext u
  have hu : u = inlH (WithLp.ofLp u).1 + (WithLp.ofLp u).2 • e₀ := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [inlH, e₀]
  have hη (x : H) : inner ℂ η x = φ x := toDual_symm_apply
  conv_lhs => rw [hu]
  rw [map_add, map_smul]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [A]
  · simp [hη, φ, mul_comm]

/-- Entrywise characterization of `kreinForm`-invariance of `kreinBlockCLM A ξ η a`. -/
theorem forall_kreinForm_kreinBlockCLM_eq_iff (A : H →L[ℂ] H) (ξ η : H) (a : ℂ) :
    (∀ u v, kreinForm (kreinBlockCLM A ξ η a u) (kreinBlockCLM A ξ η a v) = kreinForm u v) ↔
      star A * A = 1 + (innerSL ℂ η).smulRight η ∧
        (star A) ξ = a • η ∧
        ‖a‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  rw [forall_kreinForm_map_eq_iff, kreinSignature_eq_kreinBlockCLM, star_kreinBlockCLM,
    kreinBlockCLM_mul, kreinBlockCLM_mul]
  have hsmul : (innerSL ℂ η).smulRight (-η) = -(innerSL ℂ η).smulRight η := by
    ext x
    simp
  simp only [mul_one, star_one, map_zero, map_neg, one_smul, zero_add, add_zero,
    ContinuousLinearMap.zero_smulRight, smul_zero, inner_zero_right, mul_neg, one_apply_eq_self,
    RCLike.conj_conj, kreinBlockCLM_eq_iff, hsmul, smul_neg, neg_smul, neg_mul]
  simp_rw [← sub_eq_add_neg]
  refine ⟨fun ⟨hAA, hAξ, _, ha⟩ ↦ ⟨eq_add_of_sub_eq hAA, sub_eq_zero.mp hAξ, ?_⟩,
    fun ⟨hAA, hAξ, ha⟩ ↦ ⟨sub_eq_of_eq_add hAA, sub_eq_zero.mpr hAξ, sub_eq_zero.mpr hAξ, ?_⟩⟩
  · have hre := congrArg Complex.re ha
    rw [inner_self_eq_norm_sq_to_K, mul_comm (starRingEnd ℂ a) a, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at hre
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.sub_re,
      Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith
  · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      mul_comm (starRingEnd ℂ a) a, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    push_cast
    ring

/-- General `2 × 2` block characterization of `kreinIsometryGroup H`: every `T` in `G` has the
form `kreinBlockCLM A ξ (a⁻¹ • (star A) ξ) a` with `a ≠ 0`, `‖a‖ ^ 2 = 1 + ‖ξ‖ ^ 2`, and
`star A * A = 1 + (‖a‖ ^ 2)⁻¹ • (innerSL ℂ ((star A) ξ)).smulRight ((star A) ξ)`. -/
theorem exists_kreinBlockCLM_of_kreinIsometryGroup (T : kreinIsometryGroup H) :
    ∃ (A : H →L[ℂ] H) (ξ : H) (a : ℂ),
      a ≠ 0 ∧
      ‖a‖ ^ 2 = 1 + ‖ξ‖ ^ 2 ∧
      star A * A =
        1 + ((‖a‖ ^ 2 : ℝ)⁻¹ : ℂ) • (innerSL ℂ ((star A) ξ)).smulRight ((star A) ξ) ∧
      kreinOp T = kreinBlockCLM A ξ (a⁻¹ • (star A) ξ) a := by
  obtain ⟨A, ξ, η, a, hT⟩ := exists_eq_kreinBlockCLM (kreinOp T)
  have hinv := kreinForm_kreinOp T
  rw [hT, forall_kreinForm_kreinBlockCLM_eq_iff] at hinv
  obtain ⟨hAA, hAξ, ha_sq⟩ := hinv
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, norm_zero, zero_pow two_ne_zero] at ha_sq
    linarith [sq_nonneg ‖ξ‖]
  have hη : η = a⁻¹ • (star A) ξ := by
    rw [hAξ, inv_smul_smul₀ ha_ne]
  have hrank :
      (innerSL ℂ (a⁻¹ • (star A) ξ)).smulRight (a⁻¹ • (star A) ξ) =
        ((‖a‖ ^ 2 : ℝ)⁻¹ : ℂ) • (innerSL ℂ ((star A) ξ)).smulRight ((star A) ξ) := by
    ext x
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      inner_smul_left, smul_smul, map_inv₀]
    congr 1
    have hmul : (starRingEnd ℂ a)⁻¹ * a⁻¹ = ((‖a‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
      rw [← mul_inv, Complex.conj_mul', ← Complex.ofReal_pow]
    calc
      (starRingEnd ℂ a)⁻¹ * inner ℂ ((star A) ξ) x * a⁻¹
          = ((starRingEnd ℂ a)⁻¹ * a⁻¹) * inner ℂ ((star A) ξ) x := by ring
      _ = ((‖a‖ ^ 2 : ℝ)⁻¹ : ℂ) * inner ℂ ((star A) ξ) x := by rw [hmul]
  refine ⟨A, ξ, a, ha_ne, ha_sq, ?_, ?_⟩
  · rwa [hη, hrank] at hAA
  · rwa [hη] at hT

end Complete

end BlockOperator

section BoostScalar

variable {H : Type*} [NormedAddCommGroup H]

/-- Hyperbolic boost scalar `a = √(1 + ‖ξ‖ ^ 2)` associated with `ξ : H`. -/
def boostScalar (ξ : H) : ℝ :=
  Real.sqrt (1 + ‖ξ‖ ^ 2)

theorem boostScalar_def (ξ : H) : boostScalar ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := by rfl

@[simp, grind =]
theorem boostScalar_zero : boostScalar (0 : H) = 1 := by simp [boostScalar_def]

@[simp, grind =]
theorem boostScalar_neg (ξ : H) : boostScalar (-ξ) = boostScalar ξ := by simp [boostScalar_def]

/-- Squared hyperbolic boost identity `boostScalar ξ ^ 2 = 1 + ‖ξ‖ ^ 2`. -/
theorem boostScalar_sq (ξ : H) : boostScalar ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Every hyperbolic boost scalar satisfies `1 ≤ boostScalar ξ`. -/
theorem one_le_boostScalar (ξ : H) : 1 ≤ boostScalar ξ :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖ξ‖])

/-- Strict positivity `0 < boostScalar ξ` for all `ξ : H`. -/
theorem boostScalar_pos (ξ : H) : 0 < boostScalar ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_boostScalar ξ)

/-- Nonvanishing `boostScalar ξ ≠ 0` for all `ξ : H`. -/
theorem boostScalar_ne_zero (ξ : H) : boostScalar ξ ≠ 0 :=
  (boostScalar_pos ξ).ne'

/-- Strict positivity `0 < boostScalar ξ + 1` for all `ξ : H`. -/
theorem boostScalar_add_one_pos (ξ : H) : 0 < boostScalar ξ + 1 := by
  linarith [boostScalar_pos ξ]

/-- Difference-of-squares identity `(boostScalar ξ - 1) * (boostScalar ξ + 1) = ‖ξ‖ ^ 2`. -/
theorem boostScalar_sub_one_mul_add_one (ξ : H) :
    (boostScalar ξ - 1) * (boostScalar ξ + 1) = ‖ξ‖ ^ 2 := by
  nlinarith [boostScalar_sq ξ]

@[simp, grind =]
theorem boostScalar_eq_one_iff {ξ : H} : boostScalar ξ = 1 ↔ ξ = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp ?_, fun h ↦ h ▸ boostScalar_zero⟩
  nlinarith [boostScalar_sq ξ, norm_nonneg ξ]

theorem one_lt_boostScalar_iff {ξ : H} : 1 < boostScalar ξ ↔ ξ ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (one_le_boostScalar ξ), ne_comm, Ne, boostScalar_eq_one_iff]

end BoostScalar

section BoostPosOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical positive boost operator `A_ξ = I + (boostScalar ξ + 1)⁻¹ • <·, ξ>_paper ξ` on `H`,
which equals `boostScalar ξ • I` on `ℂ ∙ ξ` and `I` on `(ℂ ∙ ξ)ᗮ`. -/
def boostPosOp (ξ : H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H +
    (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (innerSL ℂ ξ).smulRight ξ

theorem boostPosOp_def (ξ : H) :
    boostPosOp ξ =
      ContinuousLinearMap.id ℂ H +
        (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (innerSL ℂ ξ).smulRight ξ := by
  rfl

@[simp, grind =]
theorem boostPosOp_apply (ξ x : H) :
    boostPosOp ξ x = x + (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (inner ℂ ξ x • ξ) := by
  rfl

@[simp, grind =]
theorem boostPosOp_zero : boostPosOp (0 : H) = 1 := by
  ext x
  simp

@[simp, grind =]
theorem boostPosOp_neg (ξ : H) : boostPosOp (-ξ) = boostPosOp ξ := by
  ext x
  simp

/-- The boost operator `boostPosOp ξ` is positive on `H`. -/
theorem isPositive_boostPosOp (ξ : H) : (boostPosOp ξ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  have hc_pos : 0 ≤ (boostScalar ξ + 1 : ℝ)⁻¹ := inv_nonneg.mpr (boostScalar_add_one_pos ξ).le
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, boostPosOp_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_conj_symm]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf]
    simp only [boostPosOp_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, map_add,
      RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have hx_re : 0 ≤ (inner ℂ x x).re := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      positivity
    positivity

/-- On the boost vector `ξ`, `boostPosOp ξ` scales `ξ` by `boostScalar ξ`. -/
@[grind =]
theorem boostPosOp_apply_self (ξ : H) :
    boostPosOp ξ ξ = (boostScalar ξ : ℂ) • ξ := by
  rw [boostPosOp_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, smul_smul]
  have h1 : (boostScalar ξ + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (boostScalar_add_one_pos ξ).ne'
  have h2 : (1 : ℂ) + (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
      (boostScalar ξ : ℂ) := by
    push_cast [← boostScalar_sub_one_mul_add_one ξ]
    field_simp [h1]
    ring
  calc
    ξ + ((((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ
        = ((1 : ℂ) + (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ := by
          rw [add_smul, one_smul]
    _ = (boostScalar ξ : ℂ) • ξ := by rw [h2]

/-- On the orthogonal complement `(ℂ ∙ ξ)ᗮ`, `boostPosOp ξ` acts as the identity. -/
theorem boostPosOp_apply_of_mem_orthogonal {ξ y : H} (hy : y ∈ (Submodule.span ℂ {ξ})ᗮ) :
    boostPosOp ξ y = y := by
  have horth : inner ℂ ξ y = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy
  simp [horth]

/-- Uniqueness of `boostPosOp ξ`: any bounded linear operator acting as `boostScalar ξ • I` on `ξ`
and as the identity on `(ℂ ∙ ξ)ᗮ` equals `boostPosOp ξ`. -/
theorem eq_boostPosOp_of_apply_eq {A : H →L[ℂ] H} {ξ : H}
    (hξ : A ξ = (boostScalar ξ : ℂ) • ξ)
    (horth : ∀ y ∈ (Submodule.span ℂ {ξ})ᗮ, A y = y) :
    A = boostPosOp ξ := by
  ext x
  by_cases h0 : ξ = 0
  · subst h0
    have hx : x ∈ (Submodule.span ℂ {(0 : H)})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_zero_left]
    rw [horth x hx, boostPosOp_zero, one_apply_eq_self]
  · set k : ℂ := inner ℂ ξ x / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    set y : H := x - k • ξ
    have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
    have hy_mem : y ∈ (Submodule.span ℂ {ξ})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [y, k, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      rw [div_mul_cancel₀ _ hnorm_ne, sub_self]
    have hx_eq : x = k • ξ + y := by simp [y]
    rw [hx_eq, map_add, map_smul, map_add, map_smul, hξ, boostPosOp_apply_self,
      horth y hy_mem, boostPosOp_apply_of_mem_orthogonal hy_mem]

/-- Subspace characterization of `boostPosOp ξ`. -/
theorem eq_boostPosOp_iff {A : H →L[ℂ] H} {ξ : H} :
    A = boostPosOp ξ ↔
      A ξ = (boostScalar ξ : ℂ) • ξ ∧ ∀ y ∈ (Submodule.span ℂ {ξ})ᗮ, A y = y :=
  ⟨fun h ↦ h ▸ ⟨boostPosOp_apply_self ξ, fun _ hy ↦ boostPosOp_apply_of_mem_orthogonal hy⟩,
    fun ⟨hξ, horth⟩ ↦ eq_boostPosOp_of_apply_eq hξ horth⟩

private lemma boostLinearComb_mul (ξ : H) (c d : ℂ) (x : H) :
    ((ContinuousLinearMap.id ℂ H + c • (innerSL ℂ ξ).smulRight ξ) *
        (ContinuousLinearMap.id ℂ H + d • (innerSL ℂ ξ).smulRight ξ)) x =
      x + (c + d + c * d * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • (inner ℂ ξ x • ξ) := by
  simp only [mul_apply_eq_comp, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_add, map_smul,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, smul_smul]
  module

@[simp, grind =]
theorem boostPosOp_mul_self (ξ : H) :
    boostPosOp ξ * boostPosOp ξ = 1 + (innerSL ℂ ξ).smulRight ξ := by
  ext x
  have h := boostLinearComb_mul ξ (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ)
    (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) x
  rw [← boostPosOp_def] at h
  have h1 : (boostScalar ξ + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (boostScalar_add_one_pos ξ).ne'
  have hcoeff :
      (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) + (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) +
        (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast [← boostScalar_sub_one_mul_add_one ξ]
    field_simp [h1]
    ring
  rw [h, hcoeff, one_smul]
  rfl

/-- The positive boost operator `boostPosOp ξ` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_boostPosOp (ξ : H) : IsUnit (boostPosOp ξ) := by
  let c : ℂ := -(((boostScalar ξ * (boostScalar ξ + 1) : ℝ)⁻¹ : ℝ) : ℂ)
  let B : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + c • (innerSL ℂ ξ).smulRight ξ
  have ha_ne : (boostScalar ξ : ℂ) ≠ 0 := by exact_mod_cast boostScalar_ne_zero ξ
  have ha1_ne : (boostScalar ξ + 1 : ℂ) ≠ 0 := by exact_mod_cast (boostScalar_add_one_pos ξ).ne'
  have hcoeff :
      (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) + c +
        (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * c * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    dsimp only [c]
    push_cast [← boostScalar_sub_one_mul_add_one ξ]
    field_simp [ha_ne, ha1_ne]
    ring
  have hcoeff' :
      c + (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) +
        c * (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    linear_combination hcoeff
  refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩
  · ext x
    have h := boostLinearComb_mul ξ (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) c x
    rw [← boostPosOp_def] at h
    rw [h, hcoeff, zero_smul, add_zero]
    rfl
  · ext x
    have h := boostLinearComb_mul ξ c (((boostScalar ξ + 1 : ℝ)⁻¹ : ℝ) : ℂ) x
    rw [← boostPosOp_def] at h
    rw [h, hcoeff', zero_smul, add_zero]
    rfl

end BoostPosOp

section KreinCanonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The boost operator `boostPosOp ξ` is self-adjoint on `H`. -/
theorem isSelfAdjoint_boostPosOp (ξ : H) : IsSelfAdjoint (boostPosOp ξ) :=
  (isPositive_boostPosOp ξ).isSelfAdjoint

@[simp, grind =]
theorem star_boostPosOp (ξ : H) : star (boostPosOp ξ) = boostPosOp ξ :=
  isSelfAdjoint_boostPosOp ξ

/-- Any unitary operator `U` scaling `ξ` by a scalar `r` commutes with `boostPosOp ξ`. -/
theorem commute_unitary_boostPosOp {U : unitary (H →L[ℂ] H)} {ξ : H} {r : ℂ}
    (hU : (U : H →L[ℂ] H) ξ = r • ξ) :
    Commute (U : H →L[ℂ] H) (boostPosOp ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [boostPosOp_zero]
    exact Commute.one_right _
  · have hr1 : starRingEnd ℂ r * r = 1 := by
      have hnorm : inner ℂ ((U : H →L[ℂ] H) ξ) ((U : H →L[ℂ] H) ξ) = inner ℂ ξ ξ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        have hmul : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) =
            ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) := rfl
        rw [hmul, Unitary.coe_star_mul_self]
        rfl
      rw [hU, inner_smul_left, inner_smul_right, ← mul_assoc] at hnorm
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hξ) (hnorm.trans (one_mul _).symm)
    have hUstar : (star (U : H →L[ℂ] H)) ξ = starRingEnd ℂ r • ξ := by
      have h1 : (star (U : H →L[ℂ] H)) ((starRingEnd ℂ r * r) • ξ) =
          (star (U : H →L[ℂ] H)) ξ := by rw [hr1, one_smul]
      rw [mul_smul, map_smul, ← hU] at h1
      have h2 : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
        change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
        rw [Unitary.coe_star_mul_self]
        rfl
      rw [h2] at h1
      exact h1.symm
    rw [Commute, SemiconjBy]
    ext x
    simp only [mul_apply_eq_comp, boostPosOp_apply, map_add, map_smul, hU]
    congr 2
    have hinner : inner ℂ ξ ((U : H →L[ℂ] H) x) = r * inner ℂ ξ x := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hUstar, inner_smul_left, RCLike.conj_conj]
    rw [hinner, smul_smul, mul_comm]

private lemma exp_mul_I_conj (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

private lemma exp_neg_mul_exp_mul_I (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  simp

private lemma exp_mul_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  simp

private lemma kreinCanonical_op_preserve (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    let M := Complex.exp ((θ : ℂ) * Complex.I) •
      kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ (boostScalar ξ : ℂ)
    ∀ u v, kreinForm (M u) (M v) = kreinForm u v := by
  intro M
  have h0 : ∀ u v,
      kreinForm
        (kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ
          (boostScalar ξ : ℂ) u)
        (kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ
          (boostScalar ξ : ℂ) v) = kreinForm u v := by
    rw [forall_kreinForm_kreinBlockCLM_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · calc
        star ((U : H →L[ℂ] H) * boostPosOp ξ) * ((U : H →L[ℂ] H) * boostPosOp ξ)
            = boostPosOp ξ * (star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) * boostPosOp ξ := by
              simp only [star_mul, star_boostPosOp, mul_assoc]
        _ = boostPosOp ξ * boostPosOp ξ := by rw [Unitary.coe_star_mul_self, mul_one]
        _ = 1 + (innerSL ℂ ξ).smulRight ξ := boostPosOp_mul_self ξ
    · have hmul :
          (star ((U : H →L[ℂ] H) * boostPosOp ξ)) ((U : H →L[ℂ] H) ξ) =
            boostPosOp ξ ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) := by
        simp only [star_mul, star_boostPosOp, mul_apply_eq_comp]
      rw [hmul, Unitary.coe_star_mul_self, one_apply_eq_self, boostPosOp_apply_self]
    · have hnormU : ‖(U : H →L[ℂ] H) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        have hmul : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) =
            ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) := rfl
        rw [hmul, Unitary.coe_star_mul_self]
        rfl
      rw [Complex.norm_real, Real.norm_of_nonneg (boostScalar_pos ξ).le, boostScalar_sq, hnormU]
  intro u v
  dsimp only [M]
  rw [smul_apply, smul_apply, kreinForm_smul_left, kreinForm_smul_right, ← mul_assoc,
    mul_comm (Complex.exp _) _, exp_mul_I_conj, exp_neg_mul_exp_mul_I, one_mul, h0]

private lemma kreinCanonical_op_mul_inv (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    let M := Complex.exp ((θ : ℂ) * Complex.I) •
      kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ (boostScalar ξ : ℂ)
    let N := Complex.exp (-(θ : ℂ) * Complex.I) •
      kreinBlockCLM (star ((U : H →L[ℂ] H) * boostPosOp ξ)) (-ξ) (-(U : H →L[ℂ] H) ξ)
        (boostScalar ξ : ℂ)
    M * N = 1 ∧ N * M = 1 := by
  intro M N
  have hN_eq : N = kreinSignature * star M * kreinSignature := by
    dsimp only [M, N]
    rw [kreinSignature_eq_kreinBlockCLM, star_smul, star_kreinBlockCLM]
    simp [RCLike.star_def, exp_mul_I_conj]
  have hNM : N * M = 1 := by
    have h := (forall_kreinForm_map_eq_iff M).mp (kreinCanonical_op_preserve θ U ξ)
    calc
      N * M = kreinSignature * (star M * kreinSignature * M) := by
        rw [hN_eq]; simp only [mul_assoc]
      _ = kreinSignature * kreinSignature := by rw [h]
      _ = 1 := kreinSignature_mul_self
  refine ⟨?_, hNM⟩
  dsimp only [M, N]
  rw [smul_mul_smul_comm, exp_mul_exp_neg_mul_I, one_smul, kreinBlockCLM_mul]
  have hrank :
      (innerSL ℂ (-(U : H →L[ℂ] H) ξ)).smulRight ((U : H →L[ℂ] H) ξ) =
        -((U : H →L[ℂ] H) * (innerSL ℂ ξ).smulRight ξ * star (U : H →L[ℂ] H)) := by
    ext x
    simp only [ContinuousLinearMap.smulRight_apply, neg_apply, mul_apply_eq_comp,
      innerSL_apply_apply, inner_neg_left, neg_smul, map_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h11 :
      (U : H →L[ℂ] H) * boostPosOp ξ * star ((U : H →L[ℂ] H) * boostPosOp ξ) +
          (innerSL ℂ (-(U : H →L[ℂ] H) ξ)).smulRight ((U : H →L[ℂ] H) ξ) = 1 := by
    rw [star_mul, star_boostPosOp, hrank, ← sub_eq_add_neg]
    calc
      (U : H →L[ℂ] H) * boostPosOp ξ * (boostPosOp ξ * star (U : H →L[ℂ] H)) -
            (U : H →L[ℂ] H) * (innerSL ℂ ξ).smulRight ξ * star (U : H →L[ℂ] H)
          = (U : H →L[ℂ] H) *
              (boostPosOp ξ * boostPosOp ξ - (innerSL ℂ ξ).smulRight ξ) *
              star (U : H →L[ℂ] H) := by
            simp only [mul_sub, sub_mul, mul_assoc]
      _ = (U : H →L[ℂ] H) * star (U : H →L[ℂ] H) := by simp [boostPosOp_mul_self]
      _ = 1 := Unitary.coe_mul_star_self U
  have h12 :
      ((U : H →L[ℂ] H) * boostPosOp ξ) (-ξ) + (boostScalar ξ : ℂ) • (U : H →L[ℂ] H) ξ = 0 := by
    change (U : H →L[ℂ] H) (boostPosOp ξ (-ξ)) + (boostScalar ξ : ℂ) • (U : H →L[ℂ] H) ξ = 0
    rw [map_neg, boostPosOp_apply_self, map_neg, map_smul, neg_add_cancel]
  have h21 :
      (star (star ((U : H →L[ℂ] H) * boostPosOp ξ))) ξ +
          starRingEnd ℂ (boostScalar ξ : ℂ) • (-(U : H →L[ℂ] H) ξ) = 0 := by
    rw [star_star, Complex.conj_ofReal, smul_neg]
    change (U : H →L[ℂ] H) (boostPosOp ξ ξ) + -((boostScalar ξ : ℂ) • (U : H →L[ℂ] H) ξ) = 0
    rw [boostPosOp_apply_self, map_smul, add_neg_cancel]
  have h22 : inner ℂ ξ (-ξ) + (boostScalar ξ : ℂ) * (boostScalar ξ : ℂ) = 1 := by
    rw [inner_neg_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
    norm_cast
    linarith [boostScalar_sq ξ]
  rw [h11, h12, h21, h22, kreinBlockCLM_one]

/-- Canonical element `e^{iθ} [[U A_ξ, U ξ], [<·, ξ>_paper, boostScalar ξ]]` of
`kreinIsometryGroup H` parametrized by `θ : ℝ`, `U : unitary (H →L[ℂ] H)`, and `ξ : H`. -/
def kreinCanonical (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) : kreinIsometryGroup H :=
  ⟨⟨Complex.exp ((θ : ℂ) * Complex.I) •
      kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ (boostScalar ξ : ℂ),
    Complex.exp (-(θ : ℂ) * Complex.I) •
      kreinBlockCLM (star ((U : H →L[ℂ] H) * boostPosOp ξ)) (-ξ) (-(U : H →L[ℂ] H) ξ)
        (boostScalar ξ : ℂ),
    (kreinCanonical_op_mul_inv θ U ξ).1,
    (kreinCanonical_op_mul_inv θ U ξ).2⟩,
    kreinCanonical_op_preserve θ U ξ⟩

/-- Explicit `2 × 2` block formula for `kreinOp (kreinCanonical θ U ξ)`. -/
theorem kreinOp_kreinCanonical (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    kreinOp (kreinCanonical θ U ξ) =
      Complex.exp ((θ : ℂ) * Complex.I) •
        kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ
          (boostScalar ξ : ℂ) := by
  rfl

/-- Explicit `2 × 2` block formula for the adjoint `star (kreinOp (kreinCanonical θ U ξ))`. -/
theorem star_kreinOp_kreinCanonical (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    star (kreinOp (kreinCanonical θ U ξ)) =
      Complex.exp (-(θ : ℂ) * Complex.I) •
        kreinBlockCLM (star ((U : H →L[ℂ] H) * boostPosOp ξ)) ξ ((U : H →L[ℂ] H) ξ)
          (boostScalar ξ : ℂ) := by
  rw [kreinOp_kreinCanonical, star_smul, star_kreinBlockCLM, RCLike.star_def, exp_mul_I_conj,
    Complex.conj_ofReal]

/-- Explicit `2 × 2` block formula for the inverse `kreinOp (kreinCanonical θ U ξ)⁻¹`. -/
theorem kreinOp_kreinCanonical_inv (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    kreinOp (kreinCanonical θ U ξ)⁻¹ =
      Complex.exp (-(θ : ℂ) * Complex.I) •
        kreinBlockCLM (star ((U : H →L[ℂ] H) * boostPosOp ξ)) (-ξ) (-(U : H →L[ℂ] H) ξ)
          (boostScalar ξ : ℂ) := by
  rfl

/-- Uniqueness of canonical parameters: two canonical elements agree if and only if their unit
phases `e^{iθ}`, unitary parts `U`, and boost vectors `ξ` agree. -/
theorem kreinCanonical_eq_iff {θ₁ θ₂ : ℝ} {U₁ U₂ : unitary (H →L[ℂ] H)} {ξ₁ ξ₂ : H} :
    kreinCanonical θ₁ U₁ ξ₁ = kreinCanonical θ₂ U₂ ξ₂ ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) ∧
        U₁ = U₂ ∧ ξ₁ = ξ₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hop := congrArg kreinOp h
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical, kreinBlockCLM_smul, kreinBlockCLM_smul,
      kreinBlockCLM_eq_iff] at hop
    obtain ⟨h11, _, h21, h22⟩ := hop
    have ha_eq : boostScalar ξ₁ = boostScalar ξ₂ := by
      have hn := congrArg norm h22
      simpa [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg (boostScalar_pos _).le] using hn
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [ha_eq] at h22
      exact mul_right_cancel₀ (by exact_mod_cast boostScalar_ne_zero ξ₂) h22
    have hconj_ne : starRingEnd ℂ (Complex.exp ((θ₂ : ℂ) * Complex.I)) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (Complex.exp_ne_zero _)
    rw [hexp] at h21 h11
    have hξ : ξ₁ = ξ₂ := smul_right_injective H hconj_ne h21
    subst hξ
    have hUA : (U₁ : H →L[ℂ] H) * boostPosOp ξ₁ = (U₂ : H →L[ℂ] H) * boostPosOp ξ₁ :=
      smul_right_injective (H →L[ℂ] H) (Complex.exp_ne_zero _) h11
    have hU : U₁ = U₂ := Subtype.ext ((isUnit_boostPosOp ξ₁).mul_left_inj.mp hUA)
    exact ⟨hexp, hU, rfl⟩
  · rintro ⟨hexp, rfl, rfl⟩
    apply kreinOp_injective
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical, hexp]

/-- Block-diagonal unitary lift `[[U, 0], [0, 1]]` in `kreinIsometryGroup H`. -/
def kreinUnitaryLift (U : unitary (H →L[ℂ] H)) : kreinIsometryGroup H :=
  kreinCanonical 0 U 0

theorem kreinUnitaryLift_def (U : unitary (H →L[ℂ] H)) :
    kreinUnitaryLift U = kreinCanonical 0 U 0 := by
  rfl

@[simp, grind =]
theorem kreinOp_kreinUnitaryLift (U : unitary (H →L[ℂ] H)) :
    kreinOp (kreinUnitaryLift U) = kreinBlockCLM (U : H →L[ℂ] H) 0 0 1 := by
  simp [kreinUnitaryLift_def, kreinOp_kreinCanonical]

@[simp, grind =]
theorem kreinUnitaryLift_one : kreinUnitaryLift (1 : unitary (H →L[ℂ] H)) = 1 := by
  apply kreinOp_injective
  simp

@[simp, grind =]
theorem kreinUnitaryLift_mul (U V : unitary (H →L[ℂ] H)) :
    kreinUnitaryLift (U * V) = kreinUnitaryLift U * kreinUnitaryLift V := by
  apply kreinOp_injective
  simp

@[simp, grind =]
theorem kreinUnitaryLift_inv (U : unitary (H →L[ℂ] H)) :
    (kreinUnitaryLift U)⁻¹ = kreinUnitaryLift U⁻¹ := by
  apply mul_left_cancel (a := kreinUnitaryLift U)
  rw [mul_inv_cancel, ← kreinUnitaryLift_mul, mul_inv_cancel, kreinUnitaryLift_one]

/-- Every `kreinUnitaryLift U` acts as a unitary operator on `WithLp 2 (H × ℂ)`. -/
theorem kreinOp_kreinUnitaryLift_mem_unitary (U : unitary (H →L[ℂ] H)) :
    kreinOp (kreinUnitaryLift U) ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) := by
  rw [Unitary.mem_iff, kreinOp_kreinUnitaryLift, star_kreinBlockCLM]
  simp

/-- Self-adjoint hyperbolic boost `[[boostPosOp ξ, ξ], [<·, ξ>_paper, boostScalar ξ]]` in
`kreinIsometryGroup H`. -/
def kreinBoost (ξ : H) : kreinIsometryGroup H :=
  kreinCanonical 0 1 ξ

theorem kreinBoost_def (ξ : H) : kreinBoost ξ = kreinCanonical 0 1 ξ := by
  rfl

@[simp, grind =]
theorem kreinOp_kreinBoost (ξ : H) :
    kreinOp (kreinBoost ξ) = kreinBlockCLM (boostPosOp ξ) ξ ξ (boostScalar ξ : ℂ) := by
  simp [kreinBoost_def, kreinOp_kreinCanonical]

@[simp, grind =]
theorem kreinBoost_zero : kreinBoost (0 : H) = 1 := by
  apply kreinOp_injective
  simp

@[simp, grind =]
theorem kreinBoost_inv (ξ : H) : (kreinBoost ξ)⁻¹ = kreinBoost (-ξ) := by
  apply kreinOp_injective
  rw [kreinBoost_def, kreinOp_kreinCanonical_inv, kreinOp_kreinBoost]
  simp

/-- The boost `kreinBoost ξ` is self-adjoint on `WithLp 2 (H × ℂ)`. -/
theorem isSelfAdjoint_kreinOp_kreinBoost (ξ : H) :
    IsSelfAdjoint (kreinOp (kreinBoost ξ)) := by
  rw [IsSelfAdjoint, kreinOp_kreinBoost, star_kreinBlockCLM, star_boostPosOp, Complex.conj_ofReal]

/-- Scalar phase element `e^{iθ} I` in `kreinIsometryGroup H`. -/
def kreinPhase (θ : ℝ) : kreinIsometryGroup H :=
  kreinCanonical θ 1 0

theorem kreinPhase_def (θ : ℝ) : kreinPhase (H := H) θ = kreinCanonical θ 1 0 := by
  rfl

@[simp, grind =]
theorem kreinOp_kreinPhase (θ : ℝ) :
    kreinOp (kreinPhase (H := H) θ) = Complex.exp ((θ : ℂ) * Complex.I) • 1 := by
  rw [kreinPhase_def, kreinOp_kreinCanonical]
  simp

@[simp, grind =]
theorem kreinPhase_zero : kreinPhase (H := H) 0 = 1 := by
  apply kreinOp_injective
  simp

/-- Addition of angles corresponds to multiplication of `kreinPhase` elements. -/
theorem kreinPhase_add (θ₁ θ₂ : ℝ) :
    kreinPhase (H := H) (θ₁ + θ₂) = kreinPhase θ₁ * kreinPhase θ₂ := by
  apply kreinOp_injective
  rw [kreinOp_kreinPhase, kreinOp_mul, kreinOp_kreinPhase, kreinOp_kreinPhase,
    smul_mul_smul_comm, mul_one, ← Complex.exp_add]
  push_cast
  ring_nf

@[simp, grind =]
theorem kreinPhase_neg (θ : ℝ) :
    kreinPhase (H := H) (-θ) = (kreinPhase θ)⁻¹ := by
  apply mul_left_cancel (a := kreinPhase (H := H) θ)
  rw [← kreinPhase_add, add_neg_cancel, kreinPhase_zero, mul_inv_cancel]

/-- Every scalar phase `kreinPhase θ` acts as a unitary operator on `WithLp 2 (H × ℂ)`. -/
theorem kreinOp_kreinPhase_mem_unitary (θ : ℝ) :
    kreinOp (kreinPhase (H := H) θ) ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) := by
  rw [Unitary.mem_iff, kreinOp_kreinPhase, star_smul, star_one, RCLike.star_def, exp_mul_I_conj,
    smul_mul_smul_comm, mul_one, exp_neg_mul_exp_mul_I, one_smul,
    smul_mul_smul_comm, mul_one, exp_mul_exp_neg_mul_I, one_smul]
  exact ⟨rfl, rfl⟩

/-- Factorization of `kreinCanonical θ U ξ` into scalar phase, unitary lift, and boost:
`kreinCanonical θ U ξ = kreinPhase θ * kreinUnitaryLift U * kreinBoost ξ`. -/
theorem kreinCanonical_eq_mul (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    kreinCanonical θ U ξ = kreinPhase θ * kreinUnitaryLift U * kreinBoost ξ := by
  apply kreinOp_injective
  rw [kreinOp_mul, kreinOp_mul, kreinOp_kreinPhase, kreinOp_kreinUnitaryLift, kreinOp_kreinBoost,
    kreinOp_kreinCanonical]
  simp

/-- Canonical parametrization of `kreinIsometryGroup H`: every element `T` of `G` has the form
`kreinCanonical θ U ξ` for some `θ : ℝ`, `U : unitary (H →L[ℂ] H)`, and `ξ : H`. -/
theorem exists_kreinCanonical_eq (T : kreinIsometryGroup H) :
    ∃ (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H), T = kreinCanonical θ U ξ := by
  obtain ⟨B, ζ, b, _, _, _, hT_block⟩ := exists_kreinBlockCLM_of_kreinIsometryGroup T
  let θ : ℝ := Complex.arg b
  let T₀ : kreinIsometryGroup H := kreinPhase (-θ) * T
  obtain ⟨B₀, ζ₀, ξ, a₀, hT₀⟩ := exists_eq_kreinBlockCLM (kreinOp T₀)
  have ha₀_eq : a₀ = (‖b‖ : ℂ) := by
    have hcmp : kreinOp T₀ = Complex.exp (-(θ : ℂ) * Complex.I) • kreinOp T := by
      dsimp only [T₀]
      rw [kreinOp_mul, kreinOp_kreinPhase, Complex.ofReal_neg, smul_mul_assoc, one_mul]
    rw [hT₀, hT_block, kreinBlockCLM_smul, kreinBlockCLM_eq_iff] at hcmp
    have hb_polar : (‖b‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = b :=
      Complex.norm_mul_exp_arg_mul_I b
    calc
      a₀ = Complex.exp (-(θ : ℂ) * Complex.I) * b := hcmp.2.2.2
      _ = Complex.exp (-(θ : ℂ) * Complex.I) *
            ((‖b‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hb_polar]
      _ = (‖b‖ : ℂ) *
            (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = (‖b‖ : ℂ) := by rw [exp_neg_mul_exp_mul_I, mul_one]
  have hdual := kreinOp_mul_kreinSignature_mul_star_kreinOp T₀
  have hdual_form :
      ∀ u v, kreinForm ((star (kreinOp T₀)) u) ((star (kreinOp T₀)) v) = kreinForm u v := by
    rw [forall_kreinForm_map_eq_iff, star_star]
    exact hdual
  rw [hT₀, star_kreinBlockCLM, forall_kreinForm_kreinBlockCLM_eq_iff] at hdual_form
  obtain ⟨_, hB₀ξ, ha₀_sq⟩ := hdual_form
  rw [star_star] at hB₀ξ
  have ha₀_real : a₀ = (boostScalar ξ : ℂ) := by
    rw [ha₀_eq, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b)] at ha₀_sq
    have hb_eq : ‖b‖ = boostScalar ξ := by
      rw [boostScalar_def, ← ha₀_sq, Real.sqrt_sq (norm_nonneg b)]
    rw [ha₀_eq, hb_eq]
  rw [ha₀_real, Complex.conj_ofReal] at hB₀ξ
  rw [ha₀_real] at hT₀
  let W : kreinIsometryGroup H := T₀ * (kreinBoost ξ)⁻¹
  have hW_op :
      kreinOp W =
        kreinBlockCLM (B₀ * boostPosOp ξ + (innerSL ℂ (-ξ)).smulRight ζ₀) 0 0 1 := by
    have hmul : kreinOp W = kreinOp T₀ * kreinOp (kreinBoost (-ξ)) := by
      simp [W]
    rw [hmul, hT₀, kreinOp_kreinBoost, boostPosOp_neg, boostScalar_neg, kreinBlockCLM_mul]
    congr 1
    · rw [map_neg, hB₀ξ, neg_add_cancel]
    · rw [star_boostPosOp, boostPosOp_apply_self, Complex.conj_ofReal, smul_neg, add_neg_cancel]
    · rw [inner_neg_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
      norm_cast
      linarith [boostScalar_sq ξ]
  set U₁ : H →L[ℂ] H := B₀ * boostPosOp ξ + (innerSL ℂ (-ξ)).smulRight ζ₀
  have hU₁ : U₁ ∈ unitary (H →L[ℂ] H) := by
    have h1 := kreinForm_kreinOp W
    rw [hW_op, forall_kreinForm_kreinBlockCLM_eq_iff] at h1
    have h2 : ∀ u v, kreinForm ((star (kreinOp W)) u) ((star (kreinOp W)) v) = kreinForm u v := by
      rw [forall_kreinForm_map_eq_iff, star_star]
      exact kreinOp_mul_kreinSignature_mul_star_kreinOp W
    rw [hW_op, star_kreinBlockCLM, forall_kreinForm_kreinBlockCLM_eq_iff] at h2
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · simpa using h1.1
    · simpa using h2.1
  have hW_eq : W = kreinUnitaryLift ⟨U₁, hU₁⟩ := by
    apply kreinOp_injective
    rw [hW_op, kreinOp_kreinUnitaryLift]
  refine ⟨θ, ⟨U₁, hU₁⟩, ξ, ?_⟩
  calc
    T = kreinPhase θ * T₀ := by
      dsimp only [T₀]
      rw [← mul_assoc, ← kreinPhase_add, add_neg_cancel, kreinPhase_zero, one_mul]
    _ = kreinPhase θ * (W * kreinBoost ξ) := by
      dsimp only [W]
      rw [inv_mul_cancel_right]
    _ = kreinPhase θ * kreinUnitaryLift ⟨U₁, hU₁⟩ * kreinBoost ξ := by
      rw [hW_eq, mul_assoc]
    _ = kreinCanonical θ ⟨U₁, hU₁⟩ ξ := (kreinCanonical_eq_mul θ ⟨U₁, hU₁⟩ ξ).symm

/-- Polar-type factorization in `kreinIsometryGroup H`: every element `T` of `G` is the product of
a unitary element of `G` and a self-adjoint element of `G`. -/
theorem exists_unitary_mul_isSelfAdjoint (T : kreinIsometryGroup H) :
    ∃ W S : kreinIsometryGroup H,
      kreinOp W ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ∧
      IsSelfAdjoint (kreinOp S) ∧
      T = W * S := by
  obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
  refine ⟨kreinPhase θ * kreinUnitaryLift U, kreinBoost ξ, ?_,
    isSelfAdjoint_kreinOp_kreinBoost ξ, kreinCanonical_eq_mul θ U ξ⟩
  rw [kreinOp_mul]
  exact Submonoid.mul_mem _ (kreinOp_kreinPhase_mem_unitary θ)
    (kreinOp_kreinUnitaryLift_mem_unitary U)

/-- Membership in the center `Subgroup.center (kreinIsometryGroup H)` holds if and only if the
underlying operator is a unimodular scalar multiple `e^{iθ} • 1` of the identity. -/
theorem mem_center_kreinIsometryGroup_iff {T : kreinIsometryGroup H} :
    T ∈ Subgroup.center (kreinIsometryGroup H) ↔
      ∃ θ : ℝ, kreinOp T = Complex.exp ((θ : ℂ) * Complex.I) • 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcenter
    obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
    have hneg :
        kreinUnitaryLift (-1 : unitary (H →L[ℂ] H)) * kreinCanonical θ U ξ =
          kreinCanonical θ U ξ * kreinUnitaryLift (-1 : unitary (H →L[ℂ] H)) :=
      hcenter (kreinUnitaryLift (-1 : unitary (H →L[ℂ] H)))
    have hξ0 : ξ = 0 := by
      have hop := congrArg kreinOp hneg
      rw [kreinOp_mul, kreinOp_mul, kreinOp_kreinUnitaryLift, kreinOp_kreinCanonical] at hop
      simp only [Unitary.coe_neg, OneMemClass.coe_one, kreinBlockCLM_smul, kreinBlockCLM_mul,
        kreinBlockCLM_eq_iff] at hop
      have h12 := hop.2.1
      simp only [neg_apply, one_apply_eq_self, map_zero, smul_zero, zero_add, add_zero,
        one_smul] at h12
      have hsum : (2 : ℂ) • (Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H) ξ) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h12.symm
      have hUξ : (U : H →L[ℂ] H) ξ = 0 := by
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H) ξ = 0 :=
          (smul_eq_zero.mp hsum).resolve_left two_ne_zero
        exact (smul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
      have hmul : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
        change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
        rw [Unitary.coe_star_mul_self]
        rfl
      rw [hUξ, map_zero] at hmul
      exact hmul.symm
    subst hξ0
    have hU1 : (U : H →L[ℂ] H) = 1 := by
      ext ζ
      have hboost :
          kreinBoost ζ * kreinCanonical θ U 0 = kreinCanonical θ U 0 * kreinBoost ζ :=
        hcenter (kreinBoost ζ)
      have hop := congrArg kreinOp hboost
      rw [kreinOp_mul, kreinOp_mul, kreinOp_kreinBoost, kreinOp_kreinCanonical] at hop
      simp only [boostPosOp_zero, mul_one, map_zero, boostScalar_zero, Complex.ofReal_one,
        kreinBlockCLM_smul, kreinBlockCLM_mul, kreinBlockCLM_eq_iff] at hop
      have h12 := hop.2.1
      simp only [map_zero, smul_zero, zero_add, add_zero, smul_apply] at h12
      have hsub : Complex.exp ((θ : ℂ) * Complex.I) • (ζ - (U : H →L[ℂ] H) ζ) = 0 := by
        rw [smul_sub, sub_eq_zero]
        exact h12
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (Complex.exp_ne_zero _))).symm
    have hU_eq : U = 1 := Subtype.ext hU1
    subst hU_eq
    refine ⟨θ, ?_⟩
    simpa [kreinPhase_def] using kreinOp_kreinPhase (H := H) θ
  · rintro ⟨θ, hθ⟩ S
    apply kreinOp_injective
    rw [kreinOp_mul, kreinOp_mul, hθ, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Membership in `Subgroup.center (kreinIsometryGroup H)` in terms of `kreinPhase`. -/
theorem mem_center_kreinIsometryGroup_iff_exists_kreinPhase {T : kreinIsometryGroup H} :
    T ∈ Subgroup.center (kreinIsometryGroup H) ↔ ∃ θ : ℝ, T = kreinPhase θ := by
  rw [mem_center_kreinIsometryGroup_iff]
  refine exists_congr fun θ ↦ ?_
  rw [← kreinOp_kreinPhase, kreinOp_inj]

/-- The center `Z(G)` of `kreinIsometryGroup H` consists of all unimodular scalar multiples
`e^{iθ} I` (`θ ∈ ℝ`) of the identity. -/
theorem center_kreinIsometryGroup :
    (Subgroup.center (kreinIsometryGroup H) : Set (kreinIsometryGroup H)) =
      {T | ∃ θ : ℝ, kreinOp T = Complex.exp ((θ : ℂ) * Complex.I) • 1} := by
  ext T
  exact mem_center_kreinIsometryGroup_iff

end KreinCanonical

end Papers.arxiv_2108_05703

end
