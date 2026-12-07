module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.TopologicalAddGroup
public import Papers.arxiv_2108_07604.CubicPencil
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Projectivization
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
import TauCeti.Topology.Algebra.Projectivization

/-!
# Real Weierstrass Curve `W_λ(ℝ)`, Conjugation Fixed Points, and Component Swap

Formalizes the real elliptic curve `W_λ(ℝ) : Y^2 = X^3 + (λ^2 + 8) X^2 - 64 λ^2`
(`λ ∈ ℝ \ {0, ±2}`), its closed embedding into `W_λ(ℂ)` as complex conjugation fixed points,
the real shift point `Q_λ` and `2`-torsion point `T₀ = (-8, 0)`, and the clopen two-component
decomposition `W_λ(ℝ) = W_λ^0 ⊔ W_λ^1` swapped by translation by `T₀`.

## Main declarations

* `Papers.arxiv_2108_07604.octaWeierstrassReal`, `octaWeierstrassReal_isElliptic`:
  the real Weierstrass curve `W_λ(ℝ)`.
* `Papers.arxiv_2108_07604.realToComplexPoint`, `conjPoint`, `mem_range_realToComplexPoint_iff`:
  closed embedding `W_λ(ℝ) →+ W_λ(ℂ)` and characterization as `conjPoint Q = Q`.
* `Papers.arxiv_2108_07604.IsIdentityComponentPoint`, `IsBoundedOvalPoint`,
  `octaRealTZero`, `add_octaRealTZero_mem_iff`: clopen components `W_λ^0` and `W_λ^1`, swapped
  by `T₀ = (-8, 0)`.

## Source correspondence

* `2back.tex` lines 97–115, 160–184 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Complex WeierstrassCurve
open scoped LinearAlgebra.Projectivization Topology

/-! ### 1. Real Weierstrass Model `W_λ(ℝ)` and Complex Conjugation Embedding -/

/-- Real Weierstrass model `W_λ(ℝ) : Y^2 = X^3 + (λ^2 + 8) X^2 - 64 λ^2`. -/
@[expose] noncomputable def octaWeierstrassReal (lam : ℝ) : WeierstrassCurve ℝ :=
  ⟨0, lam ^ 2 + 8, 0, 0, -64 * lam ^ 2⟩

theorem octaWeierstrassReal_def (lam : ℝ) :
    octaWeierstrassReal lam = ⟨0, lam ^ 2 + 8, 0, 0, -64 * lam ^ 2⟩ := rfl

@[simp] theorem octaWeierstrassReal_a₁ (lam : ℝ) : (octaWeierstrassReal lam).a₁ = 0 := rfl
@[simp] theorem octaWeierstrassReal_a₂ (lam : ℝ) :
    (octaWeierstrassReal lam).a₂ = lam ^ 2 + 8 := rfl
@[simp] theorem octaWeierstrassReal_a₃ (lam : ℝ) : (octaWeierstrassReal lam).a₃ = 0 := rfl
@[simp] theorem octaWeierstrassReal_a₄ (lam : ℝ) : (octaWeierstrassReal lam).a₄ = 0 := rfl
@[simp] theorem octaWeierstrassReal_a₆ (lam : ℝ) :
    (octaWeierstrassReal lam).a₆ = -64 * lam ^ 2 := rfl

theorem octaWeierstrassReal_affine_equation_iff (lam X Y : ℝ) :
    (octaWeierstrassReal lam).toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + (lam ^ 2 + 8) * X ^ 2 - 64 * lam ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [octaWeierstrassReal, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

theorem octaWeierstrassReal_projective_equation_iff (lam : ℝ) (v : Fin 3 → ℝ) :
    (octaWeierstrassReal lam).toProjective.Equation v ↔
      v 1 ^ 2 * v 2 = v 0 ^ 3 + (lam ^ 2 + 8) * v 0 ^ 2 * v 2 - 64 * lam ^ 2 * v 2 ^ 3 := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [octaWeierstrassReal, WeierstrassCurve.toProjective, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

theorem octaWeierstrassReal_negY (lam X Y : ℝ) :
    (octaWeierstrassReal lam).toAffine.negY X Y = -Y := by
  simp [octaWeierstrassReal, WeierstrassCurve.Affine.negY]

/-- Discriminant of `octaWeierstrassReal lam`. -/
theorem octaWeierstrassReal_Δ (lam : ℝ) :
    (octaWeierstrassReal lam).Δ =
      4096 * lam ^ 2 * (lam ^ 2 - 4) ^ 2 * (lam ^ 2 + 32) := by
  simp only [octaWeierstrassReal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `octaWeierstrassReal lam` is elliptic whenever `lam ∈ ℝ \ {0, ±2}`. -/
theorem octaWeierstrassReal_isElliptic {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : (octaWeierstrassReal lam).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, octaWeierstrassReal_Δ]
  have h4 : lam ^ 2 - 4 ≠ 0 := by
    have hfac : lam ^ 2 - 4 = (lam - 2) * (lam + 2) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h2) (fun h ↦ hm2 (add_eq_zero_iff_eq_neg.mp h))
  have h32 : lam ^ 2 + 32 ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))
    (pow_ne_zero 2 h4)) h32

lemma octaWeierstrass_real_isElliptic {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrass (lam : ℂ)).IsElliptic :=
  octaWeierstrass_isElliptic (Complex.ofReal_ne_zero.mpr h0)
    (by exact_mod_cast h2) (by exact_mod_cast hm2)
    (fun h ↦ by
      have hr : (lam ^ 2 : ℝ) = -32 := by exact_mod_cast h
      nlinarith [sq_nonneg lam])

theorem octaWeierstrassReal_baseChange (lam : ℝ) :
    (octaWeierstrassReal lam).baseChange ℂ = octaWeierstrass (lam : ℂ) := by
  have hW : octaWeierstrass (lam : ℂ) = ⟨0, (lam : ℂ) ^ 2 + 8, 0, 0, -64 * (lam : ℂ) ^ 2⟩ := rfl
  rw [hW]
  ext <;> simp [octaWeierstrassReal]

private noncomputable def ofRealVec : (Fin 3 → ℝ) →ₛₗ[Complex.ofRealHom] (Fin 3 → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp

private lemma ofRealVec_injective : Function.Injective ofRealVec := by
  intro u v h
  ext i
  exact Complex.ofReal_injective (congr_fun h i)

private lemma continuous_ofRealVec : Continuous ofRealVec :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

private noncomputable def ofRealProj : ℙ ℝ (Fin 3 → ℝ) → ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.map ofRealVec ofRealVec_injective

private lemma continuous_ofRealProj : Continuous ofRealProj := by
  rw [(Projectivization.isOpenQuotientMap_mk'
    (K := ℝ) (V := Fin 3 → ℝ)).isQuotientMap.continuous_iff]
  have hcomp : ofRealProj ∘ Projectivization.mk' ℝ =
      fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦ Projectivization.mk ℂ (ofRealVec v.1)
        (fun h ↦ v.2 (ofRealVec_injective (by simpa using h))) := by
    ext v
    exact Projectivization.map_mk ofRealVec ofRealVec_injective v.1 v.2
  rw [hcomp]
  exact Projectivization.continuous_mk (continuous_ofRealVec.comp continuous_subtype_val) _

private lemma ofRealProj_injective : Function.Injective ofRealProj := by
  intro p q hpq
  induction p using Projectivization.ind with
  | h u hu =>
    induction q using Projectivization.ind with
    | h v hv =>
      simp only [ofRealProj, Projectivization.map_mk] at hpq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hpq
      have hc0 : (c : ℂ).im * v 0 = 0 ∧ (c : ℂ).im * v 1 = 0 ∧ (c : ℂ).im * v 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [ofRealVec, Units.smul_def] using congr_arg Complex.im (congr_fun hc 0)
        · simpa [ofRealVec, Units.smul_def] using congr_arg Complex.im (congr_fun hc 1)
        · simpa [ofRealVec, Units.smul_def] using congr_arg Complex.im (congr_fun hc 2)
      have hcim : (c : ℂ).im = 0 := by
        by_contra him
        apply hv; ext i; fin_cases i
        · exact (mul_eq_zero.mp hc0.1).resolve_left him
        · exact (mul_eq_zero.mp hc0.2.1).resolve_left him
        · exact (mul_eq_zero.mp hc0.2.2).resolve_left him
      have hcre : (c : ℂ).re ≠ 0 := by
        intro hre
        apply Units.ne_zero c
        apply Complex.ext <;> simp [hre, hcim]
      refine (Projectivization.mk_eq_mk_iff ℝ u v hu hv).mpr ⟨Units.mk0 (c : ℂ).re hcre, ?_⟩
      ext i
      have hi := congr_arg Complex.re (congr_fun hc i)
      simpa [ofRealVec, Units.smul_def, hcim] using hi

theorem isClosedEmbedding_toProjectivization_real (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    Topology.IsClosedEmbedding
      (WeierstrassCurve.Projective.Point.toProjectivization :
        W.toProjective.Point → ℙ ℝ (Fin 3 → ℝ)) := by
  refine ⟨WeierstrassCurve.Projective.Point.isEmbedding_toProjectivization, ?_⟩
  rw [← (Projectivization.isOpenQuotientMap_mk'
    (K := ℝ) (V := Fin 3 → ℝ)).isQuotientMap.isClosed_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹' Set.range
      (WeierstrassCurve.Projective.Point.toProjectivization :
        W.toProjective.Point → ℙ ℝ (Fin 3 → ℝ)) =
      {v : {v : Fin 3 → ℝ // v ≠ 0} | W.toProjective.Equation v.1} := by
    ext v
    simp only [Set.mem_preimage, Projectivization.mk'_eq_mk, Set.mem_range,
      WeierstrassCurve.Projective.Point.exists_toProjectivization_eq_mk_iff,
      Set.mem_ofPred_eq]
    exact (WeierstrassCurve.Projective.equation_iff_nonsingular_of_ne_zero (W := W.toProjective)
      v.2).symm
  rw [hpre]
  have hcont : Continuous (fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦
      MvPolynomial.eval v.1 W.toProjective.polynomial) :=
    (MvPolynomial.continuous_eval W.toProjective.polynomial).comp continuous_subtype_val
  have heq : {v : {v : Fin 3 → ℝ // v ≠ 0} | W.toProjective.Equation v.1} =
      {v : {v : Fin 3 → ℝ // v ≠ 0} |
        MvPolynomial.eval v.1 W.toProjective.polynomial = 0} := rfl
  rw [heq]
  exact isClosed_eq hcont continuous_const

theorem compactSpace_of_real_elliptic (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    CompactSpace W.toProjective.Point :=
  (isClosedEmbedding_toProjectivization_real W).compactSpace

private lemma realToComplexPoint_cast_eq {lam : ℝ} :
    ((octaWeierstrassReal lam).toAffine.baseChange ℂ).toAffine =
      (octaWeierstrass (lam : ℂ)).toAffine := by
  have hW : octaWeierstrass (lam : ℂ) = ⟨0, (lam : ℂ) ^ 2 + 8, 0, 0, -64 * (lam : ℂ) ^ 2⟩ := rfl
  rw [hW]
  ext <;> simp [octaWeierstrassReal]

private lemma cast_affine_some {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ : WeierstrassCurve.Affine F} (heq : V₁ = V₂) {x y : F} (h : V₁.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve.Affine F ↦ V.Point) heq (.some x y h) =
      .some x y (heq ▸ h) := by
  subst heq; rfl

private lemma cast_symm_affine_some {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ : WeierstrassCurve.Affine F} (heq : V₁ = V₂) {x y : F} (h : V₂.Nonsingular x y) :
    (AddEquiv.cast (M := fun V : WeierstrassCurve.Affine F ↦ V.Point) heq).symm (.some x y h) =
      .some x y (heq.symm ▸ h) := by
  subst heq; rfl

theorem toAffineLift_fromAffine_eq {F : Type*} [Field F]
    (W : WeierstrassCurve F) (A : W.toAffine.Point) :
    (WeierstrassCurve.Projective.Point.fromAffine A).toAffineLift = A := by
  classical
  exact (WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective).apply_symm_apply A

theorem toAffineLift_toAffineAddEquiv_symm {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Projective F) (A : W.toAffine.Point) :
    ((WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm A).toAffineLift = A :=
  (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).apply_symm_apply A

theorem fromAffine_toAffineLift_eq {F : Type*} [Field F]
    (W : WeierstrassCurve F) (P : W.toProjective.Point) :
    WeierstrassCurve.Projective.Point.fromAffine P.toAffineLift = P := by
  classical
  exact (WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective).symm_apply_apply P

/-- Canonical real-to-complex group homomorphism `W_λ(ℝ) →+ W_λ(ℂ)`. -/
noncomputable def realToComplexPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point →+
      (octaWeierstrass (lam : ℂ)).toProjective.Point :=
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass (lam : ℂ)).toProjective).symm.toAddMonoidHom.comp
    ((AddEquiv.cast (M := fun V : WeierstrassCurve.Affine ℂ ↦ V.Point)
      realToComplexPoint_cast_eq).toAddMonoidHom.comp
      (((WeierstrassCurve.Affine.Point.map
          (W' := (octaWeierstrassReal lam).toAffine) (Algebra.ofId ℝ ℂ)).comp
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (octaWeierstrassReal lam).toAffine).toAddMonoidHom).comp
        (WeierstrassCurve.Projective.Point.toAffineAddEquiv
          (octaWeierstrassReal lam).toProjective).toAddMonoidHom))

theorem realToComplexPoint_injective {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    Function.Injective (realToComplexPoint h0 h2 hm2) := by
  intro P Q hPQ
  simp only [realToComplexPoint, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply] at hPQ
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  apply (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).injective
  apply WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId ℝ ℂ)
  have h1 := (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).symm.injective hPQ
  exact (AddEquiv.cast (M := fun V : WeierstrassCurve.Affine ℂ ↦ V.Point)
    realToComplexPoint_cast_eq).injective h1

theorem realToComplexPoint_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    realToComplexPoint h0 h2 hm2 0 = 0 :=
  map_zero _

theorem realToComplexPoint_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y)
    (hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (X : ℂ) (Y : ℂ)) :
    realToComplexPoint h0 h2 hm2 (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) =
      WeierstrassCurve.Projective.Point.fromAffine (.some (X : ℂ) (Y : ℂ) hXYC) := by
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  simp only [realToComplexPoint, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply, WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
  rw [toAffineLift_toAffineAddEquiv_symm, toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
    WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some,
    WeierstrassCurve.Affine.Point.map_some, cast_affine_some]
  simp

private lemma realToComplexPoint_toProjectivization {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (P : (octaWeierstrassReal lam).toProjective.Point) :
    (realToComplexPoint h0 h2 hm2 P).toProjectivization = ofRealProj P.toProjectivization := by
  set A := P.toAffineLift
  have hPA : P = WeierstrassCurve.Projective.Point.fromAffine A :=
    (fromAffine_toAffineLift_eq (octaWeierstrassReal lam) P).symm
  rw [hPA]
  cases A with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Projective.Point.fromAffine_zero, map_zero,
      WeierstrassCurve.Projective.Point.toProjectivization_zero,
      WeierstrassCurve.Projective.Point.toProjectivization_zero]
    simp only [ofRealProj, Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> simp [ofRealVec]
  | some X Y hXY =>
    have hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (X : ℂ) (Y : ℂ) := by
      rw [← realToComplexPoint_cast_eq]
      exact ((octaWeierstrassReal lam).toAffine.map_nonsingular
        (algebraMap ℝ ℂ).injective X Y).mpr hXY
    rw [realToComplexPoint_fromAffine_some h0 h2 hm2 hXY hXYC,
      WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some,
      WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some]
    simp only [ofRealProj, Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> simp [ofRealVec]

theorem isClosedEmbedding_realToComplexPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    Topology.IsClosedEmbedding (realToComplexPoint h0 h2 hm2) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have _ : CompactSpace (octaWeierstrassReal lam).toProjective.Point :=
    compactSpace_of_real_elliptic (octaWeierstrassReal lam)
  have hcont : Continuous (realToComplexPoint h0 h2 hm2) := by
    rw [WeierstrassCurve.Projective.Point.continuous_iff_continuous_toProjectivization_comp]
    have hcomp : WeierstrassCurve.Projective.Point.toProjectivization ∘
        realToComplexPoint h0 h2 hm2 =
        ofRealProj ∘ WeierstrassCurve.Projective.Point.toProjectivization := by
      ext P
      exact realToComplexPoint_toProjectivization h0 h2 hm2 P
    rw [hcomp]
    exact continuous_ofRealProj.comp
      WeierstrassCurve.Projective.Point.continuous_toProjectivization
  exact hcont.isClosedEmbedding (realToComplexPoint_injective h0 h2 hm2)

/-- Complex conjugation automorphism on `W_λ(ℂ)` for real `λ`. -/
noncomputable def conjPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrass (lam : ℂ)).toProjective.Point ≃+
      (octaWeierstrass (lam : ℂ)).toProjective.Point :=
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  let σ : ℂ →ₐ[ℝ] ℂ := Complex.conjAe.toAlgHom
  let c : ((octaWeierstrassReal lam).toAffine.baseChange ℂ).toAffine.Point →+
      ((octaWeierstrassReal lam).toAffine.baseChange ℂ).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := (octaWeierstrassReal lam).toAffine) σ
  let e1 : (octaWeierstrass (lam : ℂ)).toAffine.Point ≃+
      ((octaWeierstrassReal lam).toAffine.baseChange ℂ).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve.Affine ℂ ↦ V.Point)
      realToComplexPoint_cast_eq.symm
  let cProj : (octaWeierstrass (lam : ℂ)).toAffine.Point →+
      (octaWeierstrass (lam : ℂ)).toAffine.Point :=
    e1.symm.toAddMonoidHom.comp (c.comp e1.toAddMonoidHom)
  have hinv : ∀ Q, cProj (cProj Q) = Q := by
    intro Q
    have hc2 : ∀ A, c (c A) = A := by
      intro A
      rw [WeierstrassCurve.Affine.Point.map_map]
      have hid : σ.comp σ = AlgHom.id ℝ ℂ := by ext; simp [σ]
      change WeierstrassCurve.Affine.Point.map (σ.comp σ) A = A
      rw [hid]
      cases A with
      | zero => rfl
      | some x y h => rw [WeierstrassCurve.Affine.Point.map_some]; rfl
    simp only [cProj, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    rw [e1.apply_symm_apply, hc2, e1.symm_apply_apply]
  have eAff : (octaWeierstrass (lam : ℂ)).toAffine.Point ≃+
      (octaWeierstrass (lam : ℂ)).toAffine.Point :=
    { toFun := cProj
      invFun := cProj
      left_inv := hinv
      right_inv := hinv
      map_add' := cProj.map_add }
  (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).trans
    (eAff.trans (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).symm)

theorem mem_range_realToComplexPoint_iff {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (Q : (octaWeierstrass (lam : ℂ)).toProjective.Point) :
    Q ∈ Set.range (realToComplexPoint h0 h2 hm2) ↔ conjPoint h0 h2 hm2 Q = Q := by
  constructor
  · rintro ⟨P, rfl⟩
    set A := P.toAffineLift
    have hPA : P = WeierstrassCurve.Projective.Point.fromAffine A :=
      (fromAffine_toAffineLift_eq (octaWeierstrassReal lam) P).symm
    rw [hPA]
    cases A with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Projective.Point.fromAffine_zero, map_zero, map_zero]
    | some X Y hXY =>
      have hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (X : ℂ) (Y : ℂ) := by
        rw [← realToComplexPoint_cast_eq]
        exact ((octaWeierstrassReal lam).toAffine.map_nonsingular
          (algebraMap ℝ ℂ).injective X Y).mpr hXY
      rw [realToComplexPoint_fromAffine_some h0 h2 hm2 hXY hXYC]
      apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
      simp only [conjPoint, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
      rw [toAffineLift_toAffineAddEquiv_symm, toAffineLift_fromAffine_eq, cast_affine_some,
        WeierstrassCurve.Affine.Point.map_some, cast_symm_affine_some]
      simp
  · intro hQ
    set B := Q.toAffineLift
    have hQB : Q = WeierstrassCurve.Projective.Point.fromAffine B :=
      (fromAffine_toAffineLift_eq (octaWeierstrass (lam : ℂ)) Q).symm
    cases hB : B with
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero, hQB, hB, ← WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Projective.Point.fromAffine_zero]
    | some X Y hXY =>
      have hconj_aff := congr_arg
        (WeierstrassCurve.Projective.Point.toAffineAddEquiv
          (octaWeierstrass (lam : ℂ)).toProjective)
        hQ
      simp only [conjPoint, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply] at hconj_aff
      rw [toAffineLift_toAffineAddEquiv_symm] at hconj_aff
      change (AddEquiv.cast realToComplexPoint_cast_eq.symm).symm
        (WeierstrassCurve.Affine.Point.map Complex.conjAe.toAlgHom
          (AddEquiv.cast realToComplexPoint_cast_eq.symm B)) = B at hconj_aff
      rw [hB, cast_affine_some, WeierstrassCurve.Affine.Point.map_some, cast_symm_affine_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hconj_aff
      have hX_re : (X.re : ℂ) = X := Complex.ext (by simp) (by
        simp only [Complex.ofReal_im]
        have := congr_arg Complex.im hconj_aff.1; simp at this; linarith)
      have hY_re : (Y.re : ℂ) = Y := Complex.ext (by simp) (by
        simp only [Complex.ofReal_im]
        have := congr_arg Complex.im hconj_aff.2; simp at this; linarith)
      have hns_real : (octaWeierstrassReal lam).toAffine.Nonsingular X.re Y.re := by
        rw [← (octaWeierstrassReal lam).toAffine.map_nonsingular
          (algebraMap ℝ ℂ).injective X.re Y.re]
        change ((octaWeierstrassReal lam).toAffine.baseChange ℂ).toAffine.Nonsingular
          (X.re : ℂ) (Y.re : ℂ)
        rw [realToComplexPoint_cast_eq]
        simpa [hX_re, hY_re] using hXY
      refine ⟨WeierstrassCurve.Projective.Point.fromAffine (.some X.re Y.re hns_real), ?_⟩
      rw [realToComplexPoint_fromAffine_some h0 h2 hm2 hns_real
        (by simpa [hX_re, hY_re] using hXY)]
      simp only [hX_re, hY_re]
      rw [hQB, hB]

theorem octaWeierstrass_real_nonsingular_ofReal {lam X Y : ℝ}
    (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) :
    (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (X : ℂ) (Y : ℂ) := by
  rw [← realToComplexPoint_cast_eq]
  exact ((octaWeierstrassReal lam).toAffine.map_nonsingular
    (algebraMap ℝ ℂ).injective X Y).mpr hXY

theorem octaWeierstrass_real_nonsingular_star {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {X Y : ℂ}
    (hXY : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular X Y) :
    (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (star X) (star Y) := by
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  refine (octaWeierstrass (lam : ℂ)).toAffine.equation_iff_nonsingular.mp ?_
  have hEq := (WeierstrassCurve.Affine.equation_iff' ..).mp hXY.1
  have hW : octaWeierstrass (lam : ℂ) = ⟨0, (lam : ℂ) ^ 2 + 8, 0, 0, -64 * (lam : ℂ) ^ 2⟩ := rfl
  rw [hW] at hEq
  simp only [zero_mul, add_zero] at hEq
  rw [WeierstrassCurve.Affine.equation_iff', hW]
  simp only [zero_mul, add_zero]
  have hstar := congr_arg star hEq
  simpa [star_pow, Complex.conj_ofReal] using hstar

theorem conjPoint_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {X Y : ℂ} (hXY : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular X Y)
    (hXY' : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular (star X) (star Y)) :
    conjPoint h0 h2 hm2 (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) =
      WeierstrassCurve.Projective.Point.fromAffine (.some (star X) (star Y) hXY') := by
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  simp only [conjPoint, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
  rw [toAffineLift_toAffineAddEquiv_symm, toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
    cast_affine_some, WeierstrassCurve.Affine.Point.map_some, cast_symm_affine_some]
  simp

theorem conjPoint_conjPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (Q : (octaWeierstrass (lam : ℂ)).toProjective.Point) :
    conjPoint h0 h2 hm2 (conjPoint h0 h2 hm2 Q) = Q := by
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  set A := Q.toAffineLift
  have hQA : Q = WeierstrassCurve.Projective.Point.fromAffine A :=
    (fromAffine_toAffineLift_eq (octaWeierstrass (lam : ℂ)) Q).symm
  rw [hQA]
  cases A with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Projective.Point.fromAffine_zero, map_zero, map_zero]
  | some X Y hXY =>
    have hXY' := octaWeierstrass_real_nonsingular_star h0 h2 hm2 hXY
    have hXY'' : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular
        (star (star X)) (star (star Y)) := by
      simpa only [star_star] using hXY
    rw [conjPoint_fromAffine_some h0 h2 hm2 hXY hXY',
      conjPoint_fromAffine_some h0 h2 hm2 hXY' hXY'']
    simp only [star_star]

/-- The `2`-torsion point `T₀ = (-8, 0)` on `W_λ(ℝ)` (`2back.tex` / component swap). -/
noncomputable def octaRealTZero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point :=
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  WeierstrassCurve.Projective.Point.fromAffine
    (.some (-8) 0 ((octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp (by
      rw [WeierstrassCurve.Affine.equation_iff']
      simp only [octaWeierstrassReal, zero_mul, add_zero]
      ring)))

theorem octaRealTZero_nonsingular {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toAffine.Nonsingular (-8) 0 :=
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  (octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp (by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [octaWeierstrassReal, zero_mul, add_zero]
    ring)

theorem octaRealTZero_eq_fromAffine {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular (-8) 0) :
    octaRealTZero h0 h2 hm2 = WeierstrassCurve.Projective.Point.fromAffine (.some (-8) 0 hXY) := by
  unfold octaRealTZero; rfl

@[simp]
theorem toAffineLift_octaRealTZero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaRealTZero h0 h2 hm2).toAffineLift =
      .some (-8) 0 (octaRealTZero_nonsingular h0 h2 hm2) := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  rw [octaRealTZero_eq_fromAffine h0 h2 hm2 (octaRealTZero_nonsingular h0 h2 hm2)]
  exact toAffineLift_fromAffine_eq _ _

theorem realToComplexPoint_octaRealTZero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular ((-8 : ℝ) : ℂ) ((0 : ℝ) : ℂ)) :
    realToComplexPoint h0 h2 hm2 (octaRealTZero h0 h2 hm2) =
      WeierstrassCurve.Projective.Point.fromAffine (.some ((-8 : ℝ) : ℂ) ((0 : ℝ) : ℂ) hXYC) := by
  rw [octaRealTZero_eq_fromAffine h0 h2 hm2 (octaRealTZero_nonsingular h0 h2 hm2)]
  exact realToComplexPoint_fromAffine_some h0 h2 hm2 (octaRealTZero_nonsingular h0 h2 hm2) hXYC

theorem octaRealTZero_add_self {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    octaRealTZero h0 h2 hm2 + octaRealTZero h0 h2 hm2 = 0 := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  rw [map_add, map_zero]
  simp only [octaRealTZero]
  erw [(WeierstrassCurve.Projective.Point.toAffineAddEquiv _).apply_symm_apply]
  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [octaWeierstrassReal,
    WeierstrassCurve.Affine.negY])]

/-- The real shift point `Q_λ = (-(λ^2 + 4), 2λ^2 - 8)` on `W_λ(ℝ)`. -/
noncomputable def octaRealShiftPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point :=
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  WeierstrassCurve.Projective.Point.fromAffine
    (.some (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8)
      ((octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp (by
        rw [WeierstrassCurve.Affine.equation_iff']
        simp only [octaWeierstrassReal, zero_mul, add_zero]
        ring)))

theorem octaRealShiftPoint_nonsingular {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toAffine.Nonsingular (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8) :=
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  (octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp (by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [octaWeierstrassReal, zero_mul, add_zero]
    ring)

theorem octaRealShiftPoint_eq_fromAffine {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8)) :
    octaRealShiftPoint h0 h2 hm2 =
      WeierstrassCurve.Projective.Point.fromAffine
        (.some (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8) hXY) := by
  unfold octaRealShiftPoint; rfl

@[simp]
theorem toAffineLift_octaRealShiftPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaRealShiftPoint h0 h2 hm2).toAffineLift =
      .some (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8) (octaRealShiftPoint_nonsingular h0 h2 hm2) := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  rw [octaRealShiftPoint_eq_fromAffine h0 h2 hm2 (octaRealShiftPoint_nonsingular h0 h2 hm2)]
  exact toAffineLift_fromAffine_eq _ _

theorem realToComplexPoint_octaRealShiftPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (hEll : (octaWeierstrass (lam : ℂ)).IsElliptic) :
    realToComplexPoint h0 h2 hm2 (octaRealShiftPoint h0 h2 hm2) = octaShiftPoint hEll := by
  let _ := hEll
  have hW : octaWeierstrass (lam : ℂ) = ⟨0, (lam : ℂ) ^ 2 + 8, 0, 0, -64 * (lam : ℂ) ^ 2⟩ := rfl
  have hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular
      ((-(lam ^ 2 + 4) : ℝ) : ℂ) ((2 * lam ^ 2 - 8 : ℝ) : ℂ) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      WeierstrassCurve.Affine.equation_iff', hW]
    simp only [zero_mul, add_zero]
    push_cast
    ring
  rw [octaRealShiftPoint, realToComplexPoint_fromAffine_some h0 h2 hm2 _ hXYC]
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  have hXYC' : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular
      (-((lam : ℂ) ^ 2 + 4)) (2 * (lam : ℂ) ^ 2 - 8) := by
    push_cast at hXYC; exact hXYC
  have hS : octaShiftPoint hEll = WeierstrassCurve.Projective.Point.fromAffine
      (.some (-((lam : ℂ) ^ 2 + 4)) (2 * (lam : ℂ) ^ 2 - 8) hXYC') := rfl
  rw [hS, WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
    WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply, toAffineLift_fromAffine_eq,
    toAffineLift_fromAffine_eq, WeierstrassCurve.Affine.Point.some.injEq]
  push_cast
  exact ⟨rfl, rfl⟩

theorem octaRealShiftPoint_add_self_ne_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2 ≠ 0 := by
  have hEll : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  intro hsum
  apply octaShiftPoint_add_octaShiftPoint_ne_zero hEll (by exact_mod_cast h2)
    (by exact_mod_cast hm2)
  rw [← realToComplexPoint_octaRealShiftPoint h0 h2 hm2 hEll, ← map_add, hsum, map_zero]

/-! ### 2. Connected Components `W_λ^0`, `W_λ^1`, and `T₀` Component Swap -/

/-- The identity component `W_λ^0 = {0} ∪ {X > 0}` of `W_λ(ℝ)`. -/
def IsIdentityComponentPoint (lam : ℝ)
    (P : (octaWeierstrassReal lam).toProjective.Point) : Prop :=
  match WeierstrassCurve.Projective.Point.toAffineLift P with
  | 0 => True
  | .some X _ _ => 0 < X

/-- The compact bounded oval component `W_λ^1 = {X < 0}` of `W_λ(ℝ)`. -/
def IsBoundedOvalPoint (lam : ℝ)
    (P : (octaWeierstrassReal lam).toProjective.Point) : Prop :=
  match WeierstrassCurve.Projective.Point.toAffineLift P with
  | 0 => False
  | .some X _ _ => X < 0

theorem octaReal_X_ne_zero {lam : ℝ} (h0 : lam ≠ 0) {X Y : ℝ}
    (hEq : (octaWeierstrassReal lam).toAffine.Equation X Y) : X ≠ 0 := by
  intro hX
  rw [WeierstrassCurve.Affine.equation_iff'] at hEq
  simp only [octaWeierstrassReal, hX, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, zero_add] at hEq
  nlinarith [sq_nonneg Y, sq_pos_of_ne_zero h0]

theorem isIdentityComponentPoint_iff_not_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    IsIdentityComponentPoint lam P ↔ ¬ IsBoundedOvalPoint lam P := by
  unfold IsIdentityComponentPoint IsBoundedOvalPoint
  cases hA : WeierstrassCurve.Projective.Point.toAffineLift P with
  | zero => simp
  | some X Y hXY =>
    have hX := octaReal_X_ne_zero h0 hXY.1
    simp only [not_lt]
    exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h hX.symm⟩

@[simp]
theorem isIdentityComponentPoint_zero (lam : ℝ) :
    IsIdentityComponentPoint lam (0 : (octaWeierstrassReal lam).toProjective.Point) := by
  simp [IsIdentityComponentPoint, WeierstrassCurve.Projective.Point.toAffineLift_zero]

@[simp]
theorem isIdentityComponentPoint_neg_iff (lam : ℝ)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    IsIdentityComponentPoint lam (-P) ↔ IsIdentityComponentPoint lam P := by
  unfold IsIdentityComponentPoint
  rw [WeierstrassCurve.Projective.Point.toAffineLift_neg]
  cases WeierstrassCurve.Projective.Point.toAffineLift P with
  | zero => change True ↔ True; rfl
  | some X Y hXY => simp [WeierstrassCurve.Affine.Point.neg_some]

@[simp]
theorem isBoundedOvalPoint_neg_iff (lam : ℝ)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    IsBoundedOvalPoint lam (-P) ↔ IsBoundedOvalPoint lam P := by
  unfold IsBoundedOvalPoint
  rw [WeierstrassCurve.Projective.Point.toAffineLift_neg]
  cases WeierstrassCurve.Projective.Point.toAffineLift P with
  | zero => change False ↔ False; rfl
  | some X Y hXY => simp [WeierstrassCurve.Affine.Point.neg_some]

@[simp]
theorem isIdentityComponentPoint_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) :
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    IsIdentityComponentPoint lam (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) ↔
      0 < X := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  simp [IsIdentityComponentPoint, toAffineLift_fromAffine_eq]

@[simp]
theorem isBoundedOvalPoint_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) :
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    IsBoundedOvalPoint lam (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) ↔
      X < 0 := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  simp [IsBoundedOvalPoint, toAffineLift_fromAffine_eq]

theorem isIdentityComponentPoint_iff_of_toAffineLift_some {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point} {X Y : ℝ}
    {hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y}
    (hA : P.toAffineLift = .some X Y hXY) :
    IsIdentityComponentPoint lam P ↔ 0 < X := by
  unfold IsIdentityComponentPoint
  rw [hA]

theorem isBoundedOvalPoint_iff_of_toAffineLift_some {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point} {X Y : ℝ}
    {hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y}
    (hA : P.toAffineLift = .some X Y hXY) :
    IsBoundedOvalPoint lam P ↔ X < 0 := by
  unfold IsBoundedOvalPoint
  rw [hA]

theorem eq_zero_or_exists_of_isIdentityComponentPoint {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsIdentityComponentPoint lam P) :
    P.toAffineLift = 0 ∨
      ∃ (X Y : ℝ) (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y),
        P.toAffineLift = .some X Y hXY ∧ 0 < X := by
  unfold IsIdentityComponentPoint at hP
  cases hA : P.toAffineLift with
  | zero => exact Or.inl rfl
  | some X Y hXY =>
    rw [hA] at hP
    exact Or.inr ⟨X, Y, hXY, rfl, hP⟩

theorem exists_of_isBoundedOvalPoint {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsBoundedOvalPoint lam P) :
    ∃ (X Y : ℝ) (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y),
      P.toAffineLift = .some X Y hXY ∧ X < 0 := by
  unfold IsBoundedOvalPoint at hP
  cases hA : P.toAffineLift with
  | zero =>
    rw [hA] at hP
    exact False.elim hP
  | some X Y hXY =>
    rw [hA] at hP
    exact ⟨X, Y, hXY, rfl, hP⟩

theorem octaRealTZero_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    IsBoundedOvalPoint lam (octaRealTZero h0 h2 hm2) := by
  unfold IsBoundedOvalPoint octaRealTZero
  rw [toAffineLift_fromAffine_eq]
  norm_num

theorem octaRealShiftPoint_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    IsBoundedOvalPoint lam (octaRealShiftPoint h0 h2 hm2) := by
  unfold IsBoundedOvalPoint octaRealShiftPoint
  rw [toAffineLift_fromAffine_eq]
  nlinarith [sq_nonneg lam]

theorem toAffineLift_eq_zero_iff {lam : ℝ}
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    WeierstrassCurve.Projective.Point.toAffineLift P = 0 ↔ P = 0 :=
  ⟨fun h ↦ (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective (by
    simpa [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
      WeierstrassCurve.Projective.Point.toAffineLift_zero] using h),
   fun h ↦ by subst h; exact WeierstrassCurve.Projective.Point.toAffineLift_zero⟩

theorem toAffineLift_eq_some_iff {lam : ℝ}
    (P : (octaWeierstrassReal lam).toProjective.Point) {X Y : ℝ}
    (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) :
    WeierstrassCurve.Projective.Point.toAffineLift P = .some X Y hXY ↔
      P = WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY) := by
  constructor
  · intro h
    apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
    simpa only [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
      toAffineLift_fromAffine_eq] using h
  · rintro rfl
    exact toAffineLift_fromAffine_eq (octaWeierstrassReal lam) _

private lemma isOpen_isBoundedOvalPoint {lam : ℝ} :
    IsOpen {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} := by
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {q | q.rep 0 * q.rep 2 < 0}
  have hS_open : IsOpen S := by
    rw [← (Projectivization.isOpenQuotientMap_mk'
      (K := ℝ) (V := Fin 3 → ℝ)).isQuotientMap.isOpen_preimage]
    have hpre : Projectivization.mk' ℝ ⁻¹' S =
        {v : {v : Fin 3 → ℝ // v ≠ 0} | v.1 0 * v.1 2 < 0} := by
      ext v
      simp only [Set.mem_preimage, Projectivization.mk'_eq_mk, S, Set.mem_ofPred_eq]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v.1 v.2
      have h0' : (Projectivization.mk ℝ v.1 v.2).rep 0 = (c : ℝ) * v.1 0 :=
        (congr_fun hc 0).symm
      have h2' : (Projectivization.mk ℝ v.1 v.2).rep 2 = (c : ℝ) * v.1 2 :=
        (congr_fun hc 2).symm
      rw [h0', h2']
      have hmul : (c : ℝ) * v.1 0 * ((c : ℝ) * v.1 2) = (c : ℝ) ^ 2 * (v.1 0 * v.1 2) := by ring
      rw [hmul]
      have hc2 : 0 < (c : ℝ) ^ 2 := sq_pos_of_ne_zero (Units.ne_zero c)
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2 h⟩
    rw [hpre]
    have hcont : Continuous fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦ v.1 0 * v.1 2 :=
      ((continuous_apply 0).comp continuous_subtype_val).mul
        ((continuous_apply 2).comp continuous_subtype_val)
    exact isOpen_lt hcont continuous_const
  have hEq : {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} =
      WeierstrassCurve.Projective.Point.toProjectivization ⁻¹' S := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    unfold IsBoundedOvalPoint
    cases hA : WeierstrassCurve.Projective.Point.toAffineLift P with
    | zero =>
      have hP0 : P = 0 := (toAffineLift_eq_zero_iff P).mp hA
      subst hP0
      rw [WeierstrassCurve.Projective.Point.toProjectivization_zero]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp)
      have h0' : (Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp)).rep 0 = 0 := by
        simpa using (congr_fun hc 0).symm
      simp [h0']
    | some X Y hXY =>
      have hP := (toAffineLift_eq_some_iff P hXY).mp hA
      subst hP
      rw [WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (![X, Y, 1] : Fin 3 → ℝ) (by simp)
      have h0' : (Projectivization.mk ℝ (![X, Y, 1] : Fin 3 → ℝ) (by simp)).rep 0 =
          (c : ℝ) * X := by
        simpa [Units.smul_def, smul_eq_mul] using (congr_fun hc 0).symm
      have h2' : (Projectivization.mk ℝ (![X, Y, 1] : Fin 3 → ℝ) (by simp)).rep 2 =
          (c : ℝ) * 1 := by
        simpa [Units.smul_def, smul_eq_mul] using (congr_fun hc 2).symm
      rw [h0', h2']
      have hmul : (c : ℝ) * X * ((c : ℝ) * 1) = (c : ℝ) ^ 2 * X := by ring
      rw [hmul]
      have hc2 : 0 < (c : ℝ) ^ 2 := sq_pos_of_ne_zero (Units.ne_zero c)
      exact ⟨fun h ↦ mul_neg_of_pos_of_neg hc2 h, fun h ↦ by nlinarith⟩
  rw [hEq]
  exact hS_open.preimage WeierstrassCurve.Projective.Point.continuous_toProjectivization

private lemma isCompact_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    IsCompact {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  set R : ℝ := lam ^ 2 + 8
  set B : ℝ := R ^ 2
  let K : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-R) 0 ∧ p.2 ∈ Set.Icc (-B) B ∧
      (octaWeierstrassReal lam).toAffine.Equation p.1 p.2}
  have hK_closed : IsClosed K := by
    have hEq : K = (Set.Icc (-R) 0 ×ˢ Set.Icc (-B) B) ∩
        {p : ℝ × ℝ | p.2 ^ 2 = p.1 ^ 3 + R * p.1 ^ 2 - 64 * lam ^ 2} := by
      ext ⟨X, Y⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
        WeierstrassCurve.Affine.equation_iff', octaWeierstrassReal, zero_mul, add_zero, R]
      exact ⟨fun ⟨h1, h2', h3⟩ ↦ ⟨⟨h1, h2'⟩, by linarith⟩,
        fun ⟨⟨h1, h2'⟩, h3⟩ ↦ ⟨h1, h2', by linarith⟩⟩
    rw [hEq]
    refine (isClosed_Icc.prod isClosed_Icc).inter (isClosed_eq ?_ ?_) <;> fun_prop
  have hK_compact : IsCompact K :=
    ((isCompact_Icc (a := -R) (b := 0)).prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
      hK_closed fun ⟨_, _⟩ h ↦ ⟨h.1, h.2.1⟩
  let f : K → (octaWeierstrassReal lam).toProjective.Point := fun p ↦
    WeierstrassCurve.Projective.Point.fromAffine
      (.some p.1.1 p.1.2 ((octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp p.2.2.2))
  have hf_cont : Continuous f := by
    rw [WeierstrassCurve.Projective.Point.continuous_iff_continuous_toProjectivization_comp]
    have hcomp : WeierstrassCurve.Projective.Point.toProjectivization ∘ f =
        fun p : K ↦ Projectivization.mk ℝ ![p.1.1, p.1.2, 1]
          (by intro h; have := congr_fun h 2; simp at this) := by
      ext p
      dsimp [f]
      rw [WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some]
    rw [hcomp]
    refine Projectivization.continuous_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_const
  have hrange : {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} =
      Set.range f := by
    ext P
    constructor
    · intro hP
      simp only [Set.mem_ofPred_eq, IsBoundedOvalPoint] at hP
      cases hA : WeierstrassCurve.Projective.Point.toAffineLift P with
      | zero => rw [hA] at hP; exact hP.elim
      | some X Y hXY =>
        have hX_neg : X < 0 := by simpa [hA] using hP
        have hEqXY := hXY.1
        have hEq_alg : Y ^ 2 = X ^ 3 + R * X ^ 2 - 64 * lam ^ 2 := by
          rw [WeierstrassCurve.Affine.equation_iff'] at hEqXY
          simp only [octaWeierstrassReal, zero_mul, add_zero] at hEqXY
          dsimp [R]; linarith
        have hR_ge : 8 ≤ R := by dsimp [R]; linarith [sq_nonneg lam]
        have hX_lb : -R ≤ X := by
          by_contra hlt
          push Not at hlt
          have h1 : X + R < 0 := by linarith
          have h2 : X ^ 2 * (X + R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg X) h1.le
          have hlam2 : 0 < 64 * lam ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h0)
          nlinarith [sq_nonneg Y]
        have hX_sq : X ^ 2 ≤ R ^ 2 := by nlinarith
        have hY_sq : Y ^ 2 ≤ B ^ 2 := by
          have h1 : Y ^ 2 ≤ R * X ^ 2 := by nlinarith [sq_pos_of_ne_zero h0]
          have h2 : R * X ^ 2 ≤ R ^ 3 := by nlinarith
          have h3 : R ^ 3 ≤ R ^ 4 := by nlinarith
          have hB2 : B ^ 2 = R ^ 4 := by dsimp [B]; ring
          linarith
        have hY_mem : Y ∈ Set.Icc (-B) B := abs_le_of_sq_le_sq' hY_sq (by positivity)
        refine ⟨⟨(X, Y), ⟨⟨hX_lb, hX_neg.le⟩, hY_mem, hEqXY⟩⟩, ?_⟩
        exact ((toAffineLift_eq_some_iff P _).mp hA).symm
    · rintro ⟨⟨⟨X, Y⟩, hX_mem, _, hEqXY⟩, rfl⟩
      have hX_ne : X ≠ 0 := octaReal_X_ne_zero h0 hEqXY
      have hX_neg : X < 0 := lt_of_le_of_ne hX_mem.2 hX_ne
      change match (f _).toAffineLift with | 0 => False | .some X _ _ => X < 0
      dsimp [f]
      rw [toAffineLift_fromAffine_eq]
      exact hX_neg
  rw [hrange, ← Set.image_univ]
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  exact isCompact_univ.image hf_cont

theorem isClopen_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    IsClopen {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} :=
  ⟨(isCompact_isBoundedOvalPoint h0 h2 hm2).isClosed, isOpen_isBoundedOvalPoint⟩

theorem isClopen_isIdentityComponentPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    IsClopen
      {P : (octaWeierstrassReal lam).toProjective.Point | IsIdentityComponentPoint lam P} := by
  have heq : {P : (octaWeierstrassReal lam).toProjective.Point | IsIdentityComponentPoint lam P} =
      {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P}ᶜ := by
    ext P
    exact isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P
  rw [heq]
  exact (isClopen_isBoundedOvalPoint h0 h2 hm2).compl

private lemma oval_shift_sign {lam X : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (hX_neg : X < 0) (hX8 : X + 8 ≠ 0)
    (hnonneg : 0 ≤ (X + 8) * (X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2)) :
    (X + 8) * (X + 2 * lam ^ 2) < 0 := by
  have h4 : lam ^ 2 ≠ 4 := by
    intro h0'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : lam ^ 2 = 2 ^ 2) with rfl | rfl
    · exact h2 rfl
    · exact hm2 (by norm_num)
  rcases lt_or_gt_of_ne h4 with hlam_lt | hlam_gt
  · have h8_pos : 0 < X + 8 := by
      by_contra hle
      push Not at hle
      have h8_neg : X + 8 < 0 := lt_of_le_of_ne hle hX8
      have hq_pos : 0 < X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 := by
        have hid : X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 =
            (X + 8) * (X - 8 + lam ^ 2) + 16 * (4 - lam ^ 2) := by ring
        rw [hid]
        have hfac : X - 8 + lam ^ 2 < 0 := by linarith
        nlinarith [mul_pos_of_neg_of_neg h8_neg hfac]
      nlinarith
    have hq_nonneg : 0 ≤ X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hid : X * (X + 2 * lam ^ 2) = (X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2) + lam ^ 2 * (X + 8) := by
      ring
    have hpos : 0 < X * (X + 2 * lam ^ 2) := by
      rw [hid]; exact add_pos_of_nonneg_of_pos hq_nonneg (mul_pos (sq_pos_of_ne_zero h0) h8_pos)
    have h2l_neg : X + 2 * lam ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg h8_pos h2l_neg
  · have h8_neg : X + 8 < 0 := by
      by_contra hge
      push Not at hge
      have h8_pos : 0 < X + 8 := lt_of_le_of_ne hge (Ne.symm hX8)
      have hq_neg : X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 < 0 := by
        have hid : X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 =
            (X + 8) * (X - 4) + (lam ^ 2 - 4) * (X - 8) := by ring
        rw [hid]
        nlinarith [mul_neg_of_pos_of_neg h8_pos (by linarith : X - 4 < 0),
          mul_neg_of_pos_of_neg (by linarith : 0 < lam ^ 2 - 4) (by linarith : X - 8 < 0)]
      nlinarith
    have hq_nonpos : X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      nlinarith
    have hid : X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 =
        (X + 2 * lam ^ 2) * (X - lam ^ 2) + 2 * lam ^ 2 * (lam ^ 2 - 4) := by ring
    have h2l_pos : 0 < X + 2 * lam ^ 2 := by
      by_contra hle
      push Not at hle
      have hxl : X - lam ^ 2 < 0 := by linarith [sq_pos_of_ne_zero h0]
      have h1 : 0 ≤ (X + 2 * lam ^ 2) * (X - lam ^ 2) := mul_nonneg_of_nonpos_of_nonpos hle hxl.le
      have h2' : 0 < 2 * lam ^ 2 * (lam ^ 2 - 4) :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero h0)) (by linarith)
      linarith
    exact mul_neg_of_neg_of_pos h8_neg h2l_pos

theorem add_octaRealTZero_coords {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) (hX8 : X ≠ -8) :
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    let X' := -8 * (X + 2 * lam ^ 2) / (X + 8)
    let Y' := 16 * Y * (lam ^ 2 - 4) / (X + 8) ^ 2
    ∃ h' : (octaWeierstrassReal lam).toAffine.Nonsingular X' Y',
      WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY) + octaRealTZero h0 h2 hm2 =
        WeierstrassCurve.Projective.Point.fromAffine (.some X' Y' h') := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have h8 : X + 8 ≠ 0 := fun h0' ↦ hX8 (by linarith)
  have hEq : (octaWeierstrassReal lam).toAffine.Equation X Y := hXY.1
  rw [WeierstrassCurve.Affine.equation_iff'] at hEq
  simp only [octaWeierstrassReal, zero_mul, add_zero] at hEq
  have hEq' : (octaWeierstrassReal lam).toAffine.Equation
      (-8 * (X + 2 * lam ^ 2) / (X + 8)) (16 * Y * (lam ^ 2 - 4) / (X + 8) ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [octaWeierstrassReal, zero_mul, add_zero]
    field_simp [h8]
    linear_combination 256 * (lam ^ 2 - 4) ^ 2 * hEq
  refine ⟨(octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp hEq', ?_⟩
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  rw [map_add]
  simp only [octaRealTZero, WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
  rw [toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
    WeierstrassCurve.Affine.Point.add_of_X_ne (by exact hX8),
    WeierstrassCurve.Affine.Point.some.injEq]
  simp only [octaWeierstrassReal, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.slope_of_X_ne hX8, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, zero_mul, sub_zero]
  have hX' : (Y / (X - -8)) ^ 2 + 0 - (lam ^ 2 + 8) - X - -8 =
      -8 * (X + 2 * lam ^ 2) / (X + 8) := by
    have h8' : X - -8 = X + 8 := by ring
    rw [h8']
    field_simp [h8]
    linear_combination hEq
  constructor
  · exact hX'
  · rw [hX']
    have h8' : X - -8 = X + 8 := by ring
    rw [h8']
    field_simp [h8]
    ring

theorem add_octaRealTZero_mem_iff {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    (IsIdentityComponentPoint lam P ↔ IsBoundedOvalPoint lam (P + octaRealTZero h0 h2 hm2)) ∧
    (IsBoundedOvalPoint lam P ↔ IsIdentityComponentPoint lam (P + octaRealTZero h0 h2 hm2)) := by
  have hswap : ∀ Q : (octaWeierstrassReal lam).toProjective.Point,
      IsIdentityComponentPoint lam Q → IsBoundedOvalPoint lam (Q + octaRealTZero h0 h2 hm2) := by
    intro Q hQ
    unfold IsIdentityComponentPoint at hQ
    cases hA : WeierstrassCurve.Projective.Point.toAffineLift Q with
    | zero =>
      have hQ0 : Q = 0 := (toAffineLift_eq_zero_iff Q).mp hA
      rw [hQ0, zero_add]
      exact octaRealTZero_isBoundedOvalPoint h0 h2 hm2
    | some X Y hXY =>
      have hX_pos : 0 < X := by simpa [hA] using hQ
      have hQeq := (toAffineLift_eq_some_iff Q hXY).mp hA
      obtain ⟨h', hadd⟩ := add_octaRealTZero_coords h0 h2 hm2 hXY (by linarith)
      rw [hQeq, hadd]
      unfold IsBoundedOvalPoint
      rw [toAffineLift_fromAffine_eq]
      have hnum : 0 < X + 2 * lam ^ 2 := by positivity
      have hden : 0 < X + 8 := by linarith
      exact div_neg_of_neg_of_pos (by linarith) hden
  have hswap2 : ∀ Q : (octaWeierstrassReal lam).toProjective.Point,
      IsBoundedOvalPoint lam Q → IsIdentityComponentPoint lam (Q + octaRealTZero h0 h2 hm2) := by
    intro Q hQ
    unfold IsBoundedOvalPoint at hQ
    cases hA : WeierstrassCurve.Projective.Point.toAffineLift Q with
    | zero => rw [hA] at hQ; exact hQ.elim
    | some X Y hXY =>
      have hX_neg : X < 0 := by simpa [hA] using hQ
      have hQeq := (toAffineLift_eq_some_iff Q hXY).mp hA
      by_cases hX8 : X = -8
      · subst hX8
        have hY : Y = 0 := by
          have hEq := hXY.1
          rw [WeierstrassCurve.Affine.equation_iff'] at hEq
          simp only [octaWeierstrassReal, zero_mul, add_zero] at hEq
          nlinarith
        have hQT : Q = octaRealTZero h0 h2 hm2 := by
          rw [hQeq, octaRealTZero]
          refine congrArg WeierstrassCurve.Projective.Point.fromAffine ?_
          simp [hY]
        rw [hQT, octaRealTZero_add_self]
        exact isIdentityComponentPoint_zero lam
      · have hEq := hXY.1
        rw [WeierstrassCurve.Affine.equation_iff'] at hEq
        simp only [octaWeierstrassReal, zero_mul, add_zero] at hEq
        have hnonneg : 0 ≤ (X + 8) * (X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2) := by
          have hfac : (X + 8) * (X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2) = Y ^ 2 := by
            linear_combination -hEq
          rw [hfac]; exact sq_nonneg Y
        have hneg_prod := oval_shift_sign h0 h2 hm2 hX_neg (fun h ↦ hX8 (by linarith)) hnonneg
        obtain ⟨h', hadd⟩ := add_octaRealTZero_coords h0 h2 hm2 hXY hX8
        rw [hQeq, hadd]
        unfold IsIdentityComponentPoint
        rw [toAffineLift_fromAffine_eq]
        change 0 < -8 * (X + 2 * lam ^ 2) / (X + 8)
        have h8_ne : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
        have hdiv : -8 * (X + 2 * lam ^ 2) / (X + 8) =
            -8 * ((X + 8) * (X + 2 * lam ^ 2)) / (X + 8) ^ 2 := by
          field_simp [h8_ne]
        rw [hdiv]
        exact div_pos (by linarith) (sq_pos_of_ne_zero h8_ne)
  have hT_twice : (P + octaRealTZero h0 h2 hm2) + octaRealTZero h0 h2 hm2 = P := by
    rw [add_assoc, octaRealTZero_add_self, add_zero]
  refine ⟨⟨hswap P, fun h ↦ ?_⟩, ⟨hswap2 P, fun h ↦ ?_⟩⟩
  · simpa only [hT_twice] using hswap2 (P + octaRealTZero h0 h2 hm2) h
  · simpa only [hT_twice] using hswap (P + octaRealTZero h0 h2 hm2) h

end Papers.arxiv_2108_07604
