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
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2108_07604.RealCubicEmbedding
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2108_07604.RealCubicConnected
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.Algebra.Projectivization

/-!
# Real Projective Cubic `E_λ ∩ ℝℙ²`, Homeomorphism `W_λ(ℝ) ≃ₜ E_λ(ℝ)`, and Two-Loop Decomposition

Formalizes the real projective cubic `E_λ ∩ ℝℙ²` (`2back.tex:94-114, 160-184`), the reflection
`ρ([x : y : z]) = [-y : -x : z]` across `L = {x + y = 0}`, the explicit 3-chart birational
homeomorphism `wToEHomeo : W_λ(ℝ) ≃ₜ E_λ ∩ ℝℙ²` for `λ ∈ ℝ \ {0, ±2}`, and the full
**Second Statement** (`2back.tex:107-111, 160-184`): `E_λ ∩ ℝℙ²` is the disjoint union of two
`ρ`-invariant smooth projective loops `C₀` (bounded, intersecting `L` twice) and `C₁` (unbounded
through `[1 : 1 : 0]`, intersecting `L` once).

## Main declarations

* `Papers.arxiv_2108_07604.cubicVReal`, `realCubicSet`, `antiDiagLine`, `rhoProj`:
  real cubic curve `E_λ ∩ ℝℙ²`, anti-diagonal line `L = {x + y = 0}`, and projective reflection `ρ`.
* `Papers.arxiv_2108_07604.IsSmoothProjectiveLoop`, `isEmbeddedSubmanifold_realCubicSet`:
  `1`-dimensional `C^∞` embedded submanifold structure on `E_λ ∩ ℝℙ²` and smooth projective loops.
* `Papers.arxiv_2108_07604.weierstrassToAffineReal`, `wToEPoint`, `eToWPoint`, `wToEHomeo`:
  3-chart rational equivalence and homeomorphism `W_λ(ℝ) ≃ₜ realCubicSet λ`.
* `Papers.arxiv_2108_07604.boundedOvalHomeoUnitAddCircle`:
  explicit homeomorphism `UnitAddCircle ≃ₜ {P | IsBoundedOvalPoint lam P}`.
* `Papers.arxiv_2108_07604.realCubicComp0`, `realCubicComp1`,
  `isSmoothProjectiveLoop_realCubicComp0`, `isSmoothProjectiveLoop_realCubicComp1`,
  `second_statement_real_cubic`:
  two-loop `ρ`-invariant smooth projective loop decomposition and `L`-intersections (`2`, `1`).

## Source correspondence

* `2back.tex` lines 93–115, 160–184 (``).
* `3proof.tex` lines 216–222, 318–329.
-/

public section

namespace Papers.arxiv_2108_07604

open WeierstrassCurve
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

/-! ### 1. Real Cubic `E_λ ∩ ℝℙ²`, Reflection `ρ`, and Anti-Diagonal `L` (`2back.tex:93-114`) -/

/-- Real homogeneous cubic polynomial `V(x, y, z)` defining `E_λ ∩ ℝℙ²` (`2back.tex:94`). -/
@[expose] def cubicVReal (lam x y z : ℝ) : ℝ :=
  x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 - lam * x * y * z

theorem cubicVReal_def (lam x y z : ℝ) :
    cubicVReal lam x y z =
      x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 - lam * x * y * z := rfl

theorem cubicVReal_homog (t lam x y z : ℝ) :
    cubicVReal lam (t * x) (t * y) (t * z) = t ^ 3 * cubicVReal lam x y z := by
  simp only [cubicVReal_def]
  ring

theorem cubicVReal_eq_zero_iff_cubicV (lam x y z : ℝ) :
    cubicVReal lam x y z = 0 ↔ cubicV (lam : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) = 0 := by
  rw [cubicVReal_def, cubicV_def]
  constructor
  · intro h
    have h1 : ((x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 -
        lam * x * y * z : ℝ) : ℂ) = 0 := by exact_mod_cast h
    push_cast at h1
    exact h1
  · intro h
    have h1 : (((x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 -
        lam * x * y * z : ℝ) : ℂ)) = 0 := by
      push_cast
      exact h
    exact Complex.ofReal_eq_zero.mp h1

/-- Real locus `E_λ ∩ ℝℙ²` (`2back.tex:97, 108`). -/
def realCubicSet (lam : ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p →
    cubicVReal lam (v 0) (v 1) (v 2) = 0}

@[simp]
theorem mem_realCubicSet_mk {lam : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ realCubicSet lam ↔ cubicVReal lam (v 0) (v 1) (v 2) = 0 := by
  constructor
  · intro h; exact h v hv rfl
  · intro h w hw heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ w v hw hv).mp heq
    have h0 : (c : ℝ) * v 0 = w 0 := by simpa [Units.smul_def, smul_eq_mul] using congr_fun hc 0
    have h1 : (c : ℝ) * v 1 = w 1 := by simpa [Units.smul_def, smul_eq_mul] using congr_fun hc 1
    have h2 : (c : ℝ) * v 2 = w 2 := by simpa [Units.smul_def, smul_eq_mul] using congr_fun hc 2
    rw [← h0, ← h1, ← h2, cubicVReal_homog, h, mul_zero]

@[simp]
theorem mem_realCubicSet_affineToRP2XY {lam x y : ℝ} :
    affineToRP2XY x y ∈ realCubicSet lam ↔ cubicVReal lam x y 1 = 0 := by
  rw [affineToRP2XY_def, mem_realCubicSet_mk]
  rfl

theorem realCubicSet_at_infinity_iff (lam x y : ℝ) (h : ![x, y, 0] ≠ 0) :
    Projectivization.mk ℝ ![x, y, 0] h ∈ realCubicSet lam ↔ x = y := by
  rw [mem_realCubicSet_mk]
  change cubicVReal lam x y 0 = 0 ↔ x = y
  have hfac : cubicVReal lam x y 0 = (x - y) * (x ^ 2 + y ^ 2) := by
    simp only [cubicVReal_def]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero]
  refine ⟨fun ho ↦ ho.elim id fun hsq ↦ ?_, fun heq ↦ Or.inl heq⟩
  exfalso
  have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  apply h
  ext i
  fin_cases i <;> simp [hx0, hy0]

theorem isClosed_realCubicSet (lam : ℝ) : IsClosed (realCubicSet lam) := by
  rw [← (Projectivization.isOpenQuotientMap_mk'
    (K := ℝ) (V := Fin 3 → ℝ)).isQuotientMap.isClosed_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹' realCubicSet lam =
      {v : {v : Fin 3 → ℝ // v ≠ 0} | cubicVReal lam (v.1 0) (v.1 1) (v.1 2) = 0} := by
    ext v
    simp only [Set.mem_preimage, Projectivization.mk'_eq_mk, mem_realCubicSet_mk,
      Set.mem_ofPred_eq]
  rw [hpre]
  have hcont_vec : Continuous fun v : Fin 3 → ℝ ↦ cubicVReal lam (v 0) (v 1) (v 2) := by
    simp only [cubicVReal_def]
    fun_prop
  exact isClosed_eq (hcont_vec.comp continuous_subtype_val) continuous_const

/-- The projective line `L = {x + y = 0}` in `ℝℙ²` (`2back.tex:99, 176`). -/
def antiDiagLine : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p → v 0 + v 1 = 0}

@[simp]
theorem mem_antiDiagLine_mk {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ antiDiagLine ↔ v 0 + v 1 = 0 := by
  constructor
  · intro h; exact h v hv rfl
  · intro h w hw heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ w v hw hv).mp heq
    have h0 : (c : ℝ) * v 0 = w 0 := by simpa [Units.smul_def, smul_eq_mul] using congr_fun hc 0
    have h1 : (c : ℝ) * v 1 = w 1 := by simpa [Units.smul_def, smul_eq_mul] using congr_fun hc 1
    rw [← h0, ← h1, ← mul_add, h, mul_zero]

@[simp]
theorem mem_antiDiagLine_affineToRP2XY (x y : ℝ) :
    affineToRP2XY x y ∈ antiDiagLine ↔ x + y = 0 := by
  rw [affineToRP2XY_def, mem_antiDiagLine_mk]
  rfl

/-- Projective reflection `ρ([x : y : z]) = [-y : -x : z]` across `L = {x + y = 0}`
(`2back.tex:98`). -/
noncomputable def rhoGL3 : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  similarityToGL3 (mkSimilarity2D 0 (-1) 0 0 false (by norm_num))

@[simp]
theorem coe_rhoGL3 :
    (rhoGL3 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]] := by
  simp [rhoGL3, coe_similarityToGL3_mkSimilarity2D_neg]

/-- Homeomorphism `ρ : ℝℙ² ≃ₜ ℝℙ²` induced by reflection across `L = {x + y = 0}`. -/
noncomputable def rhoProj : ℙ ℝ (Fin 3 → ℝ) ≃ₜ ℙ ℝ (Fin 3 → ℝ) :=
  let f : ℙ ℝ (Fin 3 → ℝ) → ℙ ℝ (Fin 3 → ℝ) := projTransform rhoGL3
  have hinv : ∀ p, f (f p) = p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [f, projTransform_mk]
      refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcont : Continuous f := by
    rw [(Projectivization.isOpenQuotientMap_mk'
      (K := ℝ) (V := Fin 3 → ℝ)).isQuotientMap.continuous_iff]
    have hcomp : f ∘ Projectivization.mk' ℝ =
        fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦ Projectivization.mk ℝ
          ((rhoGL3 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v.1)
          (fun h ↦ v.2 (Matrix.mulVec_injective_of_isUnit rhoGL3.isUnit (by simpa using h))) := by
      ext v
      exact projTransform_mk rhoGL3 v.1 v.2
    rw [hcomp]
    refine Projectivization.continuous_mk ?_ _
    have hvec : Continuous fun v : Fin 3 → ℝ ↦ (rhoGL3 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fun_prop
    exact hvec.comp continuous_subtype_val
  { toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    continuous_toFun := hcont
    continuous_invFun := hcont }

theorem rhoProj_mk {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    rhoProj (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ ![-v 1, -v 0, v 2]
        (fun h ↦ hv (by
          ext i; fin_cases i
          · simpa using congr_fun h 1
          · simpa using congr_fun h 0
          · simpa using congr_fun h 2)) := by
  change projTransform rhoGL3 (Projectivization.mk ℝ v hv) = _
  rw [projTransform_mk]
  refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨1, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem rhoProj_affineToRP2XY (x y : ℝ) :
    rhoProj (affineToRP2XY x y) = affineToRP2XY (-y) (-x) := by
  rw [affineToRP2XY_def, rhoProj_mk]
  rfl

@[simp]
theorem rhoProj_rhoProj (p : ℙ ℝ (Fin 3 → ℝ)) : rhoProj (rhoProj p) = p :=
  rhoProj.left_inv p

theorem rhoProj_mem_realCubicSet_iff {lam : ℝ} {p : ℙ ℝ (Fin 3 → ℝ)} :
    rhoProj p ∈ realCubicSet lam ↔ p ∈ realCubicSet lam := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [rhoProj_mk hv, mem_realCubicSet_mk, mem_realCubicSet_mk]
    change cubicVReal lam (-v 1) (-v 0) (v 2) = 0 ↔ cubicVReal lam (v 0) (v 1) (v 2) = 0
    simp only [cubicVReal_def]
    constructor <;> intro h <;> linear_combination h

/-- A subset `S ⊆ ℝℙ²` is a *smooth projective loop* if it is a `1`-dimensional `C^∞` embedded
submanifold of `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)` and is homeomorphic to `UnitAddCircle` (`ℝ ⧸ ℤ`,
equivalently `S¹`). -/
def IsSmoothProjectiveLoop (S : Set (ℙ ℝ (Fin 3 → ℝ))) : Prop :=
  Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin 2 → ℝ) ∞ 1 S ∧ Nonempty (S ≃ₜ UnitAddCircle)

theorem IsSmoothProjectiveLoop.isEmbeddedSubmanifold {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin 2 → ℝ) ∞ 1 S := h.1

theorem IsSmoothProjectiveLoop.nonempty_homeomorph_unitAddCircle {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) : Nonempty (S ≃ₜ UnitAddCircle) := h.2

theorem IsSmoothProjectiveLoop.nonempty_homeomorph_circle {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) : Nonempty (S ≃ₜ Circle) :=
  let ⟨e⟩ := h.2; ⟨e.trans (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)⟩

theorem IsSmoothProjectiveLoop.isConnected {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) : IsConnected S :=
  let ⟨e⟩ := h.2; isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)

theorem IsSmoothProjectiveLoop.isCompact {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) : IsCompact S :=
  let ⟨e⟩ := h.2; isCompact_iff_compactSpace.mpr e.symm.compactSpace

theorem IsSmoothProjectiveLoop.isClosed {S : Set (ℙ ℝ (Fin 3 → ℝ))}
    (h : IsSmoothProjectiveLoop S) : IsClosed S := h.isCompact.isClosed

theorem IsSmoothProjectiveLoop.exists_inducedManifold_smoothEmbedding
    {S : Set (ℙ ℝ (Fin 3 → ℝ))} (h : IsSmoothProjectiveLoop S) :
    ∃ C : ChartedSpace (Fin 1 → ℝ) S,
      let _ := C
      IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ S ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (Subtype.val : S → ℙ ℝ (Fin 3 → ℝ)) :=
  h.isEmbeddedSubmanifold.exists_inducedManifold_smoothEmbedding

private noncomputable def cubicGradReal (lam : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-lam * v 1 * v 2 + 3 * v 0 ^ 2 - 2 * v 0 * v 1 + v 1 ^ 2 - v 2 ^ 2,
    -lam * v 0 * v 2 - v 0 ^ 2 + 2 * v 0 * v 1 - 3 * v 1 ^ 2 + v 2 ^ 2,
    2 * v 2 * (v 1 - v 0) - lam * v 0 * v 1]

private lemma cubicGradReal_euler (lam : ℝ) (v : Fin 3 → ℝ) :
    v 0 * cubicGradReal lam v 0 + v 1 * cubicGradReal lam v 1 + v 2 * cubicGradReal lam v 2 =
      3 * cubicVReal lam (v 0) (v 1) (v 2) := by
  simp only [cubicGradReal, cubicVReal_def, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma hasFDerivAt_cubicVReal_vec (lam : ℝ) (v : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ cubicVReal lam (x 0) (x 1) (x 2))
      (cubicGradReal lam v 0 • ContinuousLinearMap.proj (R := ℝ) 0 +
        cubicGradReal lam v 1 • ContinuousLinearMap.proj (R := ℝ) 1 +
        cubicGradReal lam v 2 • ContinuousLinearMap.proj (R := ℝ) 2) v := by
  let p := fun j : Fin 3 ↦ (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℝ) →L[ℝ] ℝ)
  have d := fun j : Fin 3 ↦ (p j).hasFDerivAt (x := v)
  refine (((((((((d 0).pow 3).sub ((d 1).pow 3)).sub (((d 0).pow 2).mul (d 1))).add
    ((d 0).mul ((d 1).pow 2))).sub ((d 0).mul ((d 2).pow 2))).add
    ((d 1).mul ((d 2).pow 2))).sub ((((d 0).const_mul lam).mul (d 1)).mul (d 2)))).congr_fderiv ?_
  ext h; simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, nsmul_eq_mul, cubicGradReal, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, p]; ring

private lemma cubicGradReal_ne_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) (hV : cubicVReal lam (v 0) (v 1) (v 2) = 0) :
    cubicGradReal lam v ≠ 0 := by
  intro hG; set x := v 0; set y := v 1; set z := v 2
  have hg0 : -lam * y * z + 3 * x ^ 2 - 2 * x * y + y ^ 2 - z ^ 2 = 0 := congr_fun hG 0
  have hg1 : -lam * x * z - x ^ 2 + 2 * x * y - 3 * y ^ 2 + z ^ 2 = 0 := congr_fun hG 1
  have hg2 : 2 * z * (y - x) - lam * x * y = 0 := congr_fun hG 2
  rw [cubicVReal_def] at hV
  by_cases hz : z = 0
  · rcases mul_eq_zero.mp ((mul_eq_zero.mp (by rw [hz] at hg2; linear_combination hg2 :
        -lam * (x * y) = 0)).resolve_left (neg_ne_zero.mpr h0)) with h | h
    · have hy0 : y = 0 := by rw [hz, h] at hg1; nlinarith
      exact hv (funext fun j ↦ by fin_cases j <;> simp [x, y, z, h, hy0, hz])
    · have hx0 : x = 0 := by rw [hz, h] at hg0; nlinarith
      exact hv (funext fun j ↦ by fin_cases j <;> simp [x, y, z, hx0, h, hz])
  · rcases mul_eq_zero.mp (by linear_combination hg0 + hg1 :
        (x + y) * (2 * (x - y) - lam * z) = 0) with hxy | hline
    · have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
      have hx_ne : x ≠ 0 := fun hx0 ↦ hz (eq_zero_of_pow_eq_zero (neg_eq_zero.mp
        (by rw [hy, hx0] at hg0; linear_combination hg0 : -z ^ 2 = 0)))
      have hlamx := (mul_eq_zero.mp (by rw [hy] at hg2; linear_combination hg2 :
        x * (lam * x - 4 * z) = 0)).resolve_left hx_ne
      have hV' : x ^ 3 * (lam ^ 2 + 32) = 0 := by
        rw [hy] at hV; linear_combination 8 * hV + x * (lam * x - 4 * z) * hlamx
      exact hx_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hV').resolve_right (by positivity)))
    · have hV' : lam * (lam ^ 2 - 4) * z ^ 3 = 0 := by
        linear_combination 8 * hV -
          (4 * (x ^ 2 + y ^ 2 - z ^ 2) + lam * z * (2 * (x - y) + lam * z)) * hline
      rcases mul_eq_zero.mp hV' with h1 | hz3
      · exact (mul_eq_zero.mp h1).elim h0 fun h4 ↦ (mul_eq_zero.mp (by linear_combination h4 :
          (lam - 2) * (lam + 2) = 0)).elim (fun h ↦ h2 (sub_eq_zero.mp h))
          (fun h ↦ hm2 (add_eq_zero_iff_eq_neg.mp h))
      · exact hz (eq_zero_of_pow_eq_zero hz3)

private lemma exists_cubicGradReal_succAbove_ne_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (i : Fin 3) {z₀ : Fin 2 → ℝ}
    (hV : cubicVReal lam (Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀ 0)
      (Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀ 1)
      (Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀ 2) = 0) :
    ∃ k : Fin 2,
      cubicGradReal lam (Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀) (i.succAbove k) ≠ 0 := by
  set v := Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀
  by_contra hnone; push Not at hnone
  have hother : ∀ m ≠ i, cubicGradReal lam v m = 0 := fun m hm ↦ by
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨k, rfl⟩
    · exact absurd rfl hm
    · exact hnone k
  have heul := cubicGradReal_euler lam v; rw [hV, mul_zero] at heul
  have hvi : v i = 1 := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 1 z₀
  have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hvi0 : cubicGradReal lam v i = 0 := by
    rcases h012 with rfl | rfl | rfl
    · linear_combination heul - cubicGradReal lam v 0 * hvi -
        v 1 * hother 1 (by decide) - v 2 * hother 2 (by decide)
    · linear_combination heul - cubicGradReal lam v 1 * hvi -
        v 0 * hother 0 (by decide) - v 2 * hother 2 (by decide)
    · linear_combination heul - cubicGradReal lam v 2 * hvi -
        v 0 * hother 0 (by decide) - v 1 * hother 1 (by decide)
  refine cubicGradReal_ne_zero h0 h2 hm2 (Fin.insertNth_one_ne_zero i z₀) hV (funext fun m ↦ ?_)
  by_cases hm : m = i
  · rw [hm]; exact hvi0
  · exact hother m hm

/-- `E_λ ∩ ℝℙ²` is a `1`-dimensional `C^∞` embedded submanifold of `ℝℙ²` for `λ ∈ ℝ \ {0, ±2}`. -/
theorem isEmbeddedSubmanifold_realCubicSet {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin 2 → ℝ) ∞ 1 (realCubicSet lam) := by
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion
    (hr := by simp) (hd := by simp) fun y hy ↦ ?_
  obtain ⟨i, hyU⟩ := Projectivization.exists_mem_affineOpen y
  let U : Set (ℙ ℝ (Fin 3 → ℝ)) := Projectivization.affineOpen i
  let g₀ : ℙ ℝ (Fin 3 → ℝ) → ℝ := fun p ↦ cubicVReal lam
    (Fin.insertNth (α := fun _ ↦ ℝ) i 1 (Projectivization.affineChart i p) 0)
    (Fin.insertNth (α := fun _ ↦ ℝ) i 1 (Projectivization.affineChart i p) 1)
    (Fin.insertNth (α := fun _ ↦ ℝ) i 1 (Projectivization.affineChart i p) 2)
  let c : ℝ →L[ℝ] (Fin (Module.finrank ℝ (Fin 2 → ℝ) - 1) → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let g := c ∘ g₀
  have hg₀_cd : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ g₀ U :=
    ((by simp only [cubicVReal_def]; fun_prop : ContDiff ℝ ∞ fun x : Fin 3 → ℝ ↦
      cubicVReal lam (x 0) (x 1) (x 2)).contMDiff).comp_contMDiffOn
      (Projectivization.contMDiffOn_insertNth_affineChart i ∞)
  have hg_cd := c.contDiff.contMDiff.comp_contMDiffOn hg₀_cd
  have hz_eq : ∀ z ∈ U, Projectivization.mk ℝ
      (Fin.insertNth (α := fun _ ↦ ℝ) i 1 (Projectivization.affineChart i z))
      (Fin.insertNth_one_ne_zero i _) = z := fun z hzU ↦ by
    rw [← Projectivization.affineChart_symm_apply]
    exact (Projectivization.affineChart i).left_inv (by simpa using hzU)
  have hZU : realCubicSet lam ∩ U = {z ∈ U | g z = 0} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, g, Function.comp_apply]
    refine ⟨fun ⟨hzZ, hzU⟩ ↦ ⟨hzU, funext fun _ ↦ ?_⟩, fun ⟨hzU, hgz⟩ ↦ ⟨?_, hzU⟩⟩
    · exact (mem_realCubicSet_mk _).mp (hz_eq z hzU ▸ hzZ)
    · rw [← hz_eq z hzU, mem_realCubicSet_mk]; exact congr_fun hgz ⟨0, by simp⟩
  let z₀ := Projectivization.affineChart i y
  let v := Fin.insertNth (α := fun _ ↦ ℝ) i 1 z₀
  have hV : cubicVReal lam (v 0) (v 1) (v 2) = 0 := (mem_realCubicSet_mk _).mp (hz_eq y hyU ▸ hy)
  obtain ⟨k, hk_ne⟩ := exists_cubicGradReal_succAbove_ne_zero h0 h2 hm2 i hV
  let ins0 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := Fin.insertNth (α := fun _ ↦ ℝ) i 0
      map_add' := fun a b ↦ by
        ext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩ <;> simp
      map_smul' := fun r a ↦ by
        ext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩ <;> simp }
  have dins : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 1 w) ins0 z₀ :=
    (ins0.hasFDerivAt.const_add (Pi.single i (1 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        ext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩ <;>
          simp [ins0, Fin.succAbove_ne])
  let e : OpenPartialHomeomorph (ℙ ℝ (Fin 3 → ℝ)) (Fin 2 → ℝ) :=
    Projectivization.affineOpenPartialHomeomorph i
  have hcomp_eq : g₀ ∘ (e.extend 𝓘(ℝ, Fin 2 → ℝ)).symm =
      (fun x : Fin 3 → ℝ ↦ cubicVReal lam (x 0) (x 1) (x 2)) ∘
        (fun w : Fin 2 → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 1 w) := funext fun w ↦ by
    have hsymm : (e.extend 𝓘(ℝ, Fin 2 → ℝ)).symm w = (Projectivization.affineChart i).symm w := by
      simp [e]
    simp only [Function.comp_apply, g₀,
      hsymm]; rw [(Projectivization.affineChart i).right_inv (by simp)]
  have hfderiv_ne :
      fderiv ℝ (g₀ ∘ (e.extend 𝓘(ℝ, Fin 2 → ℝ)).symm) (e.extend 𝓘(ℝ, Fin 2 → ℝ) y) ≠ 0 := by
    rw [hcomp_eq, Projectivization.affineOpenPartialHomeomorph_extend_apply i y,
      ((hasFDerivAt_cubicVReal_vec lam v).comp z₀ dins).fderiv]
    intro h0'; apply hk_ne
    have hval := congr_arg (fun f : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ f (Pi.single k (1 : ℝ))) h0'
    have hins : ins0 (Pi.single k (1 : ℝ)) = Pi.single (i.succAbove k) (1 : ℝ) := by
      ext j; rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨m, hjm⟩
      · rw [hji]; simp [ins0, (Fin.succAbove_ne i k).symm]
      · rw [hjm]; simp [ins0, Pi.single_apply, (i.succAbove_right_injective).eq_iff]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply, hins] at hval
    have hk012 : i.succAbove k = 0 ∨ i.succAbove k = 1 ∨ i.succAbove k = 2 := by
      fin_cases i <;> fin_cases k <;> decide
    rcases hk012 with h' | h' | h' <;> simpa [h'] using hval
  have hmvf_ne : mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g₀ y ≠ 0 := by
    rw [ne_eq, TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas i) (by simpa using hyU)]
    exact hfderiv_ne
  have hg₀_mdiff : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) g₀ y :=
    (hg₀_cd.contMDiffAt ((Projectivization.isOpen_affineOpen i).mem_nhds hyU)).mdifferentiableAt
      (by simp)
  refine ⟨U, g, Projectivization.isOpen_affineOpen i, hyU, hg_cd, hZU, fun w ↦ ?_⟩
  rw [(c.hasMFDerivAt.comp y hg₀_mdiff.hasMFDerivAt).mfderiv]
  obtain ⟨u, hu⟩ : ∃ u, mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g₀ y u ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hmvf_ne (by ext u; exact hnone u)
  have hsub1 : Subsingleton (Fin (Module.finrank ℝ (Fin 2 → ℝ) - 1)) := by
    rw [show Module.finrank ℝ (Fin 2 → ℝ) - 1 = 1 by simp]; infer_instance
  refine ⟨(w ⟨0, by simp⟩ / mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g₀ y u) • u, funext fun j ↦ ?_⟩
  rw [Subsingleton.elim j ⟨0, by simp⟩]
  change (c (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g₀ y
    ((w ⟨0, by simp⟩ / mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g₀ y u) • u))) ⟨0, by simp⟩ = w ⟨0, by simp⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]; rfl

/-! ### 2. 3-Chart Birational Homeomorphism `W_λ(ℝ) ≃ₜ E_λ ∩ ℝℙ²` (`2back.tex:107-184`) -/

/-- Real affine rational map `(X, Y) ↦ (x, y)` from `W_λ(ℝ)` (`X ≠ 0, -8`) to `E_λ ∩ ℝ²`. -/
@[expose] noncomputable def weierstrassToAffineReal (lam X Y : ℝ) : ℝ × ℝ :=
  ((-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8)),
    (-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8)))

theorem weierstrassToAffineReal_def (lam X Y : ℝ) :
    weierstrassToAffineReal lam X Y =
      ((-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8)),
        (-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8))) := rfl

private def wChart1 (lam : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 2 * (-2 * v 1 + 2 * lam * (v 0 + 8 * v 2)),
    v 2 * (-2 * v 1 - 2 * lam * (v 0 + 8 * v 2)),
    -v 0 * (v 0 + 8 * v 2)]

private def wChart2 (lam : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-2 * (v 0 ^ 2 + lam ^ 2 * v 0 * v 2 - 8 * lam ^ 2 * v 2 ^ 2) + 2 * lam * v 1 * v 2,
    -2 * (v 0 ^ 2 + lam ^ 2 * v 0 * v 2 - 8 * lam ^ 2 * v 2 ^ 2) - 2 * lam * v 1 * v 2,
    -v 0 * v 1]

private def wChart3 (lam : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(v 0 + (lam ^ 2 + 8) * v 2) * (-2 * v 1 + 2 * lam * (v 0 + 8 * v 2)),
    (v 0 + (lam ^ 2 + 8) * v 2) * (-2 * v 1 - 2 * lam * (v 0 + 8 * v 2)),
    -(v 1 ^ 2 + 64 * lam ^ 2 * v 2 ^ 2 + 8 * v 0 * (v 0 + (lam ^ 2 + 8) * v 2))]

private lemma continuous_wChart1 (lam : ℝ) : Continuous (wChart1 lam) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp only [wChart1] <;> fun_prop

private lemma continuous_wChart2 (lam : ℝ) : Continuous (wChart2 lam) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp only [wChart2] <;> fun_prop

private lemma continuous_wChart3 (lam : ℝ) : Continuous (wChart3 lam) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp only [wChart3] <;> fun_prop

private lemma wChart1_chart2_eq (lam : ℝ) (v : Fin 3 → ℝ)
    (hEq : (octaWeierstrassReal lam).toProjective.Equation v) :
    (v 0 + 8 * v 2) • wChart2 lam v = v 1 • wChart1 lam v := by
  rw [octaWeierstrassReal_projective_equation_iff] at hEq
  ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart2, Fin.zero_eta,
      Matrix.cons_val_zero]
    linear_combination 2 * hEq
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart2, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    linear_combination 2 * hEq
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart2, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma wChart1_chart3_eq (lam : ℝ) (v : Fin 3 → ℝ)
    (hEq : (octaWeierstrassReal lam).toProjective.Equation v) :
    (v 0 + (lam ^ 2 + 8) * v 2) • wChart1 lam v = v 2 • wChart3 lam v := by
  rw [octaWeierstrassReal_projective_equation_iff] at hEq
  ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart3, Fin.zero_eta,
      Matrix.cons_val_zero]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart3, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, wChart1, wChart3, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination hEq

private lemma wCharts_cover {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (v : Fin 3 → ℝ) (hns : (octaWeierstrassReal lam).toProjective.Nonsingular v) :
    wChart1 lam v ≠ 0 ∨ wChart2 lam v ≠ 0 ∨ wChart3 lam v ≠ 0 := by
  have hEq : (octaWeierstrassReal lam).toProjective.Equation v := hns.1
  by_cases hz : v 2 = 0
  · right; right
    have hx : v 0 = 0 :=
      (octaWeierstrassReal lam).toProjective.X_eq_zero_of_Z_eq_zero hEq hz
    have hy : v 1 ≠ 0 :=
      (octaWeierstrassReal lam).toProjective.Y_ne_zero_of_Z_eq_zero hns hz
    intro h0'
    have h2' := congr_fun h0' 2
    simp only [wChart3, hz, hx, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_mul,
      Pi.zero_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2'
    exact hy (eq_zero_of_pow_eq_zero (neg_eq_zero.mp h2'))
  · by_cases hx8 : v 0 + 8 * v 2 = 0
    · right; left
      have hx' : v 0 = -8 * v 2 := by linarith
      have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp hEq
      have hy : v 1 = 0 := by
        rw [octaWeierstrassReal_affine_equation_iff] at hEq_aff
        have hx'' : v 0 / v 2 = -8 := by field_simp [hz]; linarith
        rw [hx''] at hEq_aff
        have hy' : v 1 / v 2 = 0 := by nlinarith
        exact (div_eq_zero_iff.mp hy').resolve_right hz
      have h4 : lam ^ 2 - 4 ≠ 0 := by
        have hfac : lam ^ 2 - 4 = (lam - 2) * (lam + 2) := by ring
        rw [hfac]
        exact mul_ne_zero (sub_ne_zero.mpr h2) (fun h ↦ hm2 (add_eq_zero_iff_eq_neg.mp h))
      intro h0'
      have hc0 := congr_fun h0' 0
      simp only [wChart2, hx', hy, mul_zero, zero_mul, add_zero, Pi.zero_apply,
        Matrix.cons_val_zero] at hc0
      have hmul : 32 * (lam ^ 2 - 4) * v 2 ^ 2 = 0 := by linear_combination hc0
      exact hz (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) h4)))
    · left
      have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp hEq
      have hx : v 0 ≠ 0 := fun hx0 ↦
        octaReal_X_ne_zero h0 hEq_aff (by rw [hx0, zero_div])
      intro h0'
      have h2' := congr_fun h0' 2
      dsimp [wChart1] at h2'
      rw [neg_mul, neg_eq_zero, mul_eq_zero] at h2'
      exact h2'.elim hx hx8

/-- Canonical birational map `W_λ(ℝ) → ℝℙ²` onto `E_λ ∩ ℝℙ²` (`2back.tex:107-184`). -/
noncomputable def wToEPoint {lam : ℝ} (_h0 : lam ≠ 0) (_h2 : lam ≠ 2) (_hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) : ℙ ℝ (Fin 3 → ℝ) :=
  match WeierstrassCurve.Projective.Point.toAffineLift P with
  | 0 => affineToRP2XY 0 0
  | .some X Y _ =>
    if X = -8 then Projectivization.mk ℝ ![1, 1, 0] (fun h ↦ one_ne_zero (congr_fun h 0))
    else
      let w := weierstrassToAffineReal lam X Y
      affineToRP2XY w.1 w.2

theorem wToEPoint_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    wToEPoint h0 h2 hm2 0 = affineToRP2XY 0 0 := by
  simp [wToEPoint, WeierstrassCurve.Projective.Point.toAffineLift_zero]

theorem wToEPoint_octaRealTZero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    wToEPoint h0 h2 hm2 (octaRealTZero h0 h2 hm2) =
      Projectivization.mk ℝ ![1, 1, 0] (fun h ↦ one_ne_zero (congr_fun h 0)) := by
  unfold wToEPoint
  rw [toAffineLift_octaRealTZero]
  simp

theorem wToEPoint_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) (hX8 : X ≠ -8) :
    wToEPoint h0 h2 hm2 (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) =
      affineToRP2XY (weierstrassToAffineReal lam X Y).1 (weierstrassToAffineReal lam X Y).2 := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  unfold wToEPoint
  rw [toAffineLift_fromAffine_eq]
  simp [hX8]

theorem wToEPoint_mem_realCubicSet {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    wToEPoint h0 h2 hm2 P ∈ realCubicSet lam := by
  unfold wToEPoint
  cases hA : P.toAffineLift with
  | zero =>
    rw [mem_realCubicSet_affineToRP2XY]
    simp [cubicVReal_def]
  | some X Y hXY =>
    by_cases hX8 : X = -8
    · simp only [hX8, ↓reduceIte]
      exact (realCubicSet_at_infinity_iff lam 1 1 _).mpr rfl
    · simp only [hX8, ↓reduceIte, mem_realCubicSet_affineToRP2XY]
      have hEq : (octaWeierstrassReal lam).toAffine.Equation X Y := hXY.1
      have hX : X ≠ 0 := octaReal_X_ne_zero h0 hEq
      have h8 : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
      rw [octaWeierstrassReal_affine_equation_iff] at hEq
      simp only [cubicVReal_def, weierstrassToAffineReal_def]
      field_simp [hX, h8]
      linear_combination -4 * lam * (X + 8) ^ 2 * hEq

theorem wToEPoint_neg {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    wToEPoint h0 h2 hm2 (-P) = rhoProj (wToEPoint h0 h2 hm2 P) := by
  unfold wToEPoint
  rw [WeierstrassCurve.Projective.Point.toAffineLift_neg]
  cases P.toAffineLift with
  | zero =>
    change affineToRP2XY 0 0 = rhoProj (affineToRP2XY 0 0)
    rw [rhoProj_affineToRP2XY, neg_zero]
  | some X Y hXY =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hX8 : X = -8
    · simp only [hX8, ↓reduceIte]
      rw [rhoProj_mk]
      refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨-1, ?_⟩
      ext i; fin_cases i <;> simp
    · simp only [hX8, ↓reduceIte, rhoProj_affineToRP2XY]
      have hnegY : (octaWeierstrassReal lam).toAffine.negY X Y = -Y :=
        octaWeierstrassReal_negY lam X Y
      rw [hnegY]
      congr 1 <;> simp [weierstrassToAffineReal_def] <;> ring

private lemma wToEPoint_mk_chart1 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (v : {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v})
    (hc : wChart1 lam v.1 ≠ 0) :
    wToEPoint h0 h2 hm2
        (WeierstrassCurve.Projective.Point.mk
          ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) =
      Projectivization.mk ℝ (wChart1 lam v.1) hc := by
  have hz : v.1 2 ≠ 0 := by
    intro hz0
    have hx : v.1 0 = 0 :=
      (octaWeierstrassReal lam).toProjective.X_eq_zero_of_Z_eq_zero v.2.1 hz0
    apply hc
    ext i; fin_cases i <;> simp [wChart1, hz0, hx]
  have hx8 : v.1 0 / v.1 2 ≠ -8 := by
    intro hx8'
    have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1
    have hy : v.1 1 / v.1 2 = 0 := by
      rw [octaWeierstrassReal_affine_equation_iff] at hEq_aff
      rw [hx8'] at hEq_aff
      nlinarith
    have hx0 : v.1 0 = -8 * v.1 2 := by rw [← hx8']; field_simp [hz]
    have hy0 : v.1 1 = 0 := (div_eq_zero_iff.mp hy).resolve_right hz
    apply hc
    ext i; fin_cases i <;> simp [wChart1, hx0, hy0]
  unfold wToEPoint
  rw [WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero hz]
  simp only [hx8, ↓reduceIte, affineToRP2XY_def, weierstrassToAffineReal_def]
  have hX : v.1 0 / v.1 2 ≠ 0 := by
    intro hx0
    exact octaReal_X_ne_zero h0
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1) hx0
  have h8 : v.1 0 / v.1 2 + 8 ≠ 0 := fun h ↦ hx8 (by linarith)
  have hden : -v.1 0 * (v.1 0 + 8 * v.1 2) ≠ 0 := by
    have hv0 : v.1 0 ≠ 0 := fun h ↦ hX (by simp [h])
    have hv8 : v.1 0 + 8 * v.1 2 ≠ 0 := fun h ↦ h8 (by field_simp [hz]; linarith)
    exact mul_ne_zero (neg_ne_zero.mpr hv0) hv8
  have hden_eq : -v.1 0 * (v.1 0 + 8 * v.1 2) =
      v.1 2 ^ 2 * (-(v.1 0 / v.1 2) * (v.1 0 / v.1 2 + 8)) := by
    field_simp [hz]
  have hden_aff : -(v.1 0 / v.1 2) * (v.1 0 / v.1 2 + 8) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hX) h8
  symm
  refine (Projectivization.mk_eq_mk_iff ℝ _ _ hc _).mpr
    ⟨Units.mk0 (-v.1 0 * (v.1 0 + 8 * v.1 2)) hden, ?_⟩
  ext i; fin_cases i <;>
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, wChart1, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [hden_eq, mul_assoc, mul_div_cancel₀ _ hden_aff]; field_simp [hz]
  · rw [hden_eq, mul_assoc, mul_div_cancel₀ _ hden_aff]; field_simp [hz]
  · ring

private lemma wToEPoint_mk_chart2 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (v : {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v})
    (hc : wChart2 lam v.1 ≠ 0) :
    wToEPoint h0 h2 hm2
        (WeierstrassCurve.Projective.Point.mk
          ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) =
      Projectivization.mk ℝ (wChart2 lam v.1) hc := by
  have hz : v.1 2 ≠ 0 := fun hz0 ↦ hc (funext fun i ↦ by
    have hx := (octaWeierstrassReal lam).toProjective.X_eq_zero_of_Z_eq_zero v.2.1 hz0
    fin_cases i <;> simp [wChart2, hz0, hx])
  by_cases hx8 : v.1 0 + 8 * v.1 2 = 0
  · have hx8' : v.1 0 / v.1 2 = -8 := by field_simp [hz]; linarith
    have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1
    have hy : v.1 1 / v.1 2 = 0 := by
      rw [octaWeierstrassReal_affine_equation_iff, hx8'] at hEq_aff; nlinarith
    have hx0 : v.1 0 = -8 * v.1 2 := by linarith
    have hy0 : v.1 1 = 0 := (div_eq_zero_iff.mp hy).resolve_right hz
    have h4 : lam ^ 2 - 4 ≠ 0 := by
      rw [show lam ^ 2 - 4 = (lam - 2) * (lam + 2) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h2) (fun h ↦ hm2 (add_eq_zero_iff_eq_neg.mp h))
    unfold wToEPoint; rw [WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero hz]
    simp only [hx8', ↓reduceIte]; symm
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ hc _).mpr
      ⟨Units.mk0 (32 * (lam ^ 2 - 4) * v.1 2 ^ 2)
        (mul_ne_zero (mul_ne_zero (by norm_num) h4) (pow_ne_zero 2 hz)), ?_⟩
    ext i; fin_cases i <;>
      simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, wChart2, hx0, hy0,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    all_goals ring
  · have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1
    have hx : v.1 0 ≠ 0 := fun hx0 ↦ octaReal_X_ne_zero h0 hEq_aff (by rw [hx0, zero_div])
    have hc1 : wChart1 lam v.1 ≠ 0 := fun h0' ↦ by
      have h2' := congr_fun h0' 2; dsimp [wChart1] at h2'
      rw [neg_mul, neg_eq_zero, mul_eq_zero] at h2'; exact h2'.elim hx hx8
    have hid := wChart1_chart2_eq lam v.1 v.2.1
    have hy : v.1 1 ≠ 0 := fun hy0 ↦ by rw [hy0, zero_smul] at hid; exact smul_ne_zero hx8 hc hid
    rw [wToEPoint_mk_chart1 h0 h2 hm2 v hc1]
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ hc1 hc).mpr
      ⟨Units.mk0 ((v.1 0 + 8 * v.1 2) / v.1 1) (div_ne_zero hx8 hy), funext fun i ↦ ?_⟩
    have hi := congr_fun hid i
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hy]; exact hi

private lemma wToEPoint_mk_chart3 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (v : {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v})
    (hc : wChart3 lam v.1 ≠ 0) :
    wToEPoint h0 h2 hm2
        (WeierstrassCurve.Projective.Point.mk
          ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) =
      Projectivization.mk ℝ (wChart3 lam v.1) hc := by
  by_cases hz : v.1 2 = 0
  · have hx := (octaWeierstrassReal lam).toProjective.X_eq_zero_of_Z_eq_zero v.2.1 hz
    have hy := (octaWeierstrassReal lam).toProjective.Y_ne_zero_of_Z_eq_zero v.2 hz
    unfold wToEPoint; rw [WeierstrassCurve.Projective.Point.toAffineLift_of_Z_eq_zero _ hz]
    simp only [affineToRP2XY_def]; symm
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ hc _).mpr
      ⟨Units.mk0 (-(v.1 1 ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hy)), ?_⟩
    ext i; fin_cases i <;>
      simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, wChart3, hx, hz,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    all_goals ring
  · have hx8 : v.1 0 + 8 * v.1 2 ≠ 0 := by
      intro hx8'
      have hx0 : v.1 0 = -8 * v.1 2 := by linarith
      have hx8d : v.1 0 / v.1 2 = -8 := by field_simp [hz]; linarith
      have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1
      have hy : v.1 1 / v.1 2 = 0 := by
        rw [octaWeierstrassReal_affine_equation_iff] at hEq_aff
        rw [hx8d] at hEq_aff
        nlinarith
      have hy0 : v.1 1 = 0 := (div_eq_zero_iff.mp hy).resolve_right hz
      apply hc
      ext i; fin_cases i <;> simp [wChart3, hx0, hy0]; ring
    have hEq_aff := (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp v.2.1
    have hx : v.1 0 ≠ 0 := fun hx0 ↦ octaReal_X_ne_zero h0 hEq_aff (by rw [hx0, zero_div])
    have hc1 : wChart1 lam v.1 ≠ 0 := by
      intro h0'
      have h2' := congr_fun h0' 2
      dsimp [wChart1] at h2'
      rw [neg_mul, neg_eq_zero, mul_eq_zero] at h2'
      exact h2'.elim hx hx8
    have hid := wChart1_chart3_eq lam v.1 v.2.1
    have hlam8 : v.1 0 + (lam ^ 2 + 8) * v.1 2 ≠ 0 := by
      intro h0'
      rw [h0', zero_smul] at hid
      exact smul_ne_zero hz hc hid.symm
    rw [wToEPoint_mk_chart1 h0 h2 hm2 v hc1]
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ hc1 hc).mpr
      ⟨Units.mk0 (v.1 2 / (v.1 0 + (lam ^ 2 + 8) * v.1 2)) (div_ne_zero hz hlam8), ?_⟩
    ext i
    have hi := congr_fun hid i
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [div_mul_eq_mul_div, div_eq_iff hlam8, mul_comm (wChart1 lam v.1 i)]
    exact hi.symm

theorem continuous_wToEPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    Continuous (wToEPoint h0 h2 hm2) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  rw [(WeierstrassCurve.Projective.Point.isOpenQuotientMap_mk
    (W := octaWeierstrassReal lam)).isQuotientMap.continuous_iff]
  rw [continuous_iff_continuousAt]
  intro v₀
  have hcov := wCharts_cover h0 h2 hm2 v₀.1 v₀.2
  have check_chart : ∀ (ch : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      Continuous ch → ch v₀.1 ≠ 0 →
      (∀ (v : {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v})
        (hv : ch v.1 ≠ 0),
        wToEPoint h0 h2 hm2 (WeierstrassCurve.Projective.Point.mk
          ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) =
          Projectivization.mk ℝ (ch v.1) hv) →
      ContinuousAt (wToEPoint h0 h2 hm2 ∘ fun v :
        {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v} ↦
          WeierstrassCurve.Projective.Point.mk
            ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) v₀ := by
    intro ch hch hch0 heq
    let U : Set {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v} :=
      {v | ch v.1 ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage (hch.comp continuous_subtype_val)
    let g : U → ℙ ℝ (Fin 3 → ℝ) := fun u ↦ Projectivization.mk ℝ (ch u.1.1) u.2
    have hg : Continuous g :=
      Projectivization.continuous_mk
        (hch.comp (continuous_subtype_val.comp continuous_subtype_val)) _
    have hcontU : ContinuousOn (wToEPoint h0 h2 hm2 ∘ fun v :
        {v : Fin 3 → ℝ // (octaWeierstrassReal lam).toProjective.Nonsingular v} ↦
          WeierstrassCurve.Projective.Point.mk
            ((WeierstrassCurve.Projective.nonsingularLift_iff v.1).mpr v.2)) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg.congr fun u ↦ ?_
      exact (heq u.1 u.2).symm
    exact hcontU.continuousAt (hU_open.mem_nhds hch0)
  rcases hcov with hc1 | hc2 | hc3
  · exact check_chart (wChart1 lam) (continuous_wChart1 lam) hc1 (wToEPoint_mk_chart1 h0 h2 hm2)
  · exact check_chart (wChart2 lam) (continuous_wChart2 lam) hc2 (wToEPoint_mk_chart2 h0 h2 hm2)
  · exact check_chart (wChart3 lam) (continuous_wChart3 lam) hc3 (wToEPoint_mk_chart3 h0 h2 hm2)

/-- Explicit inverse map `E_λ ∩ ℝℙ² → W_λ(ℝ)` (`2back.tex`). -/
noncomputable def eToWPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (p : realCubicSet lam) : (octaWeierstrassReal lam).toProjective.Point :=
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  @dite _ (InStandardAffinePatch p.1) (Classical.propDecidable _) (fun hp ↦
    let q := rp2ToAffine p.1
    if hxy : q 0 = q 1 then 0
    else
      let X := -4 * lam / (q 0 - q 1)
      let Y := 2 * lam * (2 * lam - 4 * (q 0 - q 1)) * (q 0 + q 1) / (q 0 - q 1) ^ 2
      WeierstrassCurve.Projective.Point.fromAffine (.some X Y
        ((octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp (by
          have hV : cubicVReal lam (q 0) (q 1) 1 = 0 := by
            rw [← mem_realCubicSet_affineToRP2XY]
            have hq : affineToRP2XY (q 0) (q 1) = p.1 := by
              rw [← affineToRP2_apply_pair]
              exact affineToRP2_rp2ToAffine hp
            rw [hq]
            exact p.2
          have hd : q 0 - q 1 ≠ 0 := sub_ne_zero.mpr hxy
          rw [cubicVReal_def] at hV
          rw [octaWeierstrassReal_affine_equation_iff]
          dsimp only [X, Y]
          field_simp [hd]
          linear_combination 64 * (2 * (q 0 - q 1) - lam) * hV))))
    (fun _ ↦ octaRealTZero h0 h2 hm2)

private lemma two_mul_sub_ne_lam_of_realCubic {lam x y : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (hV : cubicVReal lam x y 1 = 0) : 2 * (x - y) ≠ lam := by
  intro heq
  have hy : y = x - lam / 2 := by linarith
  rw [hy, cubicVReal_def] at hV
  have hfac : lam * (lam - 2) * (lam + 2) = 0 := by linear_combination 8 * hV
  rcases mul_eq_zero.mp hfac with h1 | hm2'
  · rcases mul_eq_zero.mp h1 with rfl | h2'
    · exact h0 rfl
    · exact h2 (sub_eq_zero.mp h2')
  · exact hm2 (add_eq_zero_iff_eq_neg.mp hm2')

private lemma wToEPoint_eToWPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (p : realCubicSet lam) : wToEPoint h0 h2 hm2 (eToWPoint h0 h2 hm2 p) = p.1 := by
  classical
  unfold eToWPoint
  by_cases hp : InStandardAffinePatch p.1
  · rw [dite_eq_left_of_eq_true (eq_true hp)]
    set q := rp2ToAffine p.1
    have hq_eq : affineToRP2XY (q 0) (q 1) = p.1 := by
      rw [← affineToRP2_apply_pair]
      exact affineToRP2_rp2ToAffine hp
    have hV : cubicVReal lam (q 0) (q 1) 1 = 0 := by
      rw [← mem_realCubicSet_affineToRP2XY, hq_eq]
      exact p.2
    by_cases hxy : q 0 = q 1
    · rw [dite_eq_left_of_eq_true (eq_true hxy), wToEPoint_zero]
      have hx0 : q 0 = 0 := by
        rw [hxy, cubicVReal_def] at hV
        have hfac : -lam * q 1 ^ 2 = 0 := by linear_combination hV
        have hq1 : q 1 = 0 := eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr h0))
        linarith
      rw [← hq_eq, ← hxy, hx0]
    · rw [dite_eq_right_of_eq_false (eq_false hxy)]
      have hd : q 0 - q 1 ≠ 0 := sub_ne_zero.mpr hxy
      have h8 : 2 * (q 0 - q 1) ≠ lam := two_mul_sub_ne_lam_of_realCubic h0 h2 hm2 hV
      have hX8 : -4 * lam / (q 0 - q 1) ≠ -8 := by
        intro hEq; apply h8; rw [div_eq_iff hd] at hEq; linarith
      have hden : -(-4 * lam / (q 0 - q 1)) * (-4 * lam / (q 0 - q 1) + 8) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) h0) hd))
          (fun h ↦ hX8 (by linarith))
      have hw1 : (weierstrassToAffineReal lam (-4 * lam / (q 0 - q 1))
          (2 * lam * (2 * lam - 4 * (q 0 - q 1)) * (q 0 + q 1) / (q 0 - q 1) ^ 2)).1 = q 0 := by
        simp only [weierstrassToAffineReal_def]
        rw [div_eq_iff hden]
        field_simp [hd]
        ring
      have hw2 : (weierstrassToAffineReal lam (-4 * lam / (q 0 - q 1))
          (2 * lam * (2 * lam - 4 * (q 0 - q 1)) * (q 0 + q 1) / (q 0 - q 1) ^ 2)).2 = q 1 := by
        simp only [weierstrassToAffineReal_def]
        rw [div_eq_iff hden]
        field_simp [hd]
        ring
      rw [wToEPoint_fromAffine_some h0 h2 hm2 _ hX8]
      change affineToRP2XY (weierstrassToAffineReal lam (-4 * lam / (q 0 - q 1))
          (2 * lam * (2 * lam - 4 * (q 0 - q 1)) * (q 0 + q 1) / (q 0 - q 1) ^ 2)).1
        (weierstrassToAffineReal lam (-4 * lam / (q 0 - q 1))
          (2 * lam * (2 * lam - 4 * (q 0 - q 1)) * (q 0 + q 1) / (q 0 - q 1) ^ 2)).2 = p.1
      rw [hw1, hw2, hq_eq]
  · rw [dite_eq_right_of_eq_false (eq_false hp), wToEPoint_octaRealTZero]
    obtain ⟨v, hv, hp1⟩ : ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p.1 := by
      induction p.1 using Projectivization.ind with
      | h v hv => exact ⟨v, hv, rfl⟩
    have hv2 : v 2 = 0 := by
      by_contra hv2
      apply hp
      refine ⟨!₂[v 0 / v 2, v 1 / v 2], ?_⟩
      rw [affineToRP2_apply_pair, affineToRP2XY_def, ← hp1]
      refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ hv).mpr
        ⟨Units.mk0 (v 2)⁻¹ (inv_ne_zero hv2), ?_⟩
      ext i; fin_cases i <;>
        simp [Units.smul_def, smul_eq_mul] <;> field_simp [hv2]
    have hv01 : ![v 0, v 1, 0] ≠ 0 := fun h ↦ hv (funext fun i ↦ by
      fin_cases i
      · exact congr_fun h 0
      · exact congr_fun h 1
      · exact hv2)
    have hp_eq : Projectivization.mk ℝ ![v 0, v 1, 0] hv01 = p.1 := by
      rw [← hp1]; congr 1; ext i; fin_cases i <;> simp [hv2]
    have hxy := (realCubicSet_at_infinity_iff lam (v 0) (v 1) hv01).mp (hp_eq ▸ p.2)
    have hv0 : v 0 ≠ 0 := fun h0' ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0', ← hxy, hv2])
    rw [← hp1]
    refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ hv).mpr
      ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), funext fun i ↦ by
        fin_cases i <;> simp [Units.smul_def, smul_eq_mul, ← hxy, hv2, inv_mul_cancel₀ hv0]⟩

private lemma eToWPoint_wToEPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    eToWPoint h0 h2 hm2 ⟨wToEPoint h0 h2 hm2 P, wToEPoint_mem_realCubicSet h0 h2 hm2 P⟩ = P := by
  classical
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  set A := P.toAffineLift
  have hPA : P = WeierstrassCurve.Projective.Point.fromAffine A :=
    (fromAffine_toAffineLift_eq (octaWeierstrassReal lam) P).symm
  cases hA : A with
  | zero =>
    have hP0 : P = 0 := by
      rw [hPA, hA, ← WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Projective.Point.fromAffine_zero]
    subst hP0; have hpt0 := wToEPoint_zero h0 h2 hm2
    rw [show (⟨wToEPoint h0 h2 hm2 0, wToEPoint_mem_realCubicSet h0 h2 hm2 0⟩ : realCubicSet lam) =
      ⟨affineToRP2XY 0 0, hpt0 ▸ wToEPoint_mem_realCubicSet h0 h2 hm2 0⟩ from Subtype.ext hpt0]
    unfold eToWPoint
    rw [dite_eq_left_of_eq_true (eq_true ⟨!₂[0, 0], affineToRP2_apply_pair 0 0⟩)]
    simp only [← affineToRP2_apply_pair, rp2ToAffine_affineToRP2]
    exact dite_eq_left_of_eq_true (eq_true rfl)
  | some X Y hXY =>
    rw [show P = WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY) by rw [hPA, hA]]
    by_cases hX8 : X = -8
    · subst hX8
      have hY : Y = 0 := by
        have hEq := hXY.1; rw [octaWeierstrassReal_affine_equation_iff] at hEq; nlinarith
      have hPT : WeierstrassCurve.Projective.Point.fromAffine (.some (-8) Y hXY) =
          octaRealTZero h0 h2 hm2 := by
        rw [octaRealTZero_eq_fromAffine h0 h2 hm2 (by simpa [hY] using hXY)]; congr 1; simp [hY]
      rw [hPT]; have hpt := wToEPoint_octaRealTZero h0 h2 hm2
      rw [show (⟨wToEPoint h0 h2 hm2 (octaRealTZero h0 h2 hm2),
          wToEPoint_mem_realCubicSet h0 h2 hm2 _⟩ : realCubicSet lam) =
        ⟨Projectivization.mk ℝ ![1, 1, 0] (fun h ↦ one_ne_zero (congr_fun h 0)),
          hpt ▸ wToEPoint_mem_realCubicSet h0 h2 hm2 _⟩ from Subtype.ext hpt]
      unfold eToWPoint
      exact dite_eq_right_of_eq_false (eq_false fun ⟨q, hq⟩ ↦ by
        rw [affineToRP2_def] at hq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp hq
        simpa using congr_fun hc 2)
    · set w := weierstrassToAffineReal lam X Y
      have hpt := wToEPoint_fromAffine_some h0 h2 hm2 hXY hX8
      rw [show (⟨wToEPoint h0 h2 hm2
            (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)),
          wToEPoint_mem_realCubicSet h0 h2 hm2 _⟩ : realCubicSet lam) =
        ⟨affineToRP2XY w.1 w.2, hpt ▸ wToEPoint_mem_realCubicSet h0 h2 hm2 _⟩ from Subtype.ext hpt]
      unfold eToWPoint
      rw [dite_eq_left_of_eq_true (eq_true ⟨!₂[w.1, w.2], affineToRP2_apply_pair w.1 w.2⟩)]
      have hq : rp2ToAffine (affineToRP2XY w.1 w.2) = !₂[w.1, w.2] := by
        rw [← affineToRP2_apply_pair, rp2ToAffine_affineToRP2]
      have hEq := hXY.1
      have hX : X ≠ 0 := octaReal_X_ne_zero h0 hEq
      have h8 : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
      have hne : (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 0 ≠ !₂[w.1, w.2] 1 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          w, weierstrassToAffineReal_def]
        intro h0'
        have hdiff : ((-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8))) -
            ((-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8))) = 0 := sub_eq_zero.mpr h0'
        have hid : ((-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8))) -
            ((-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8))) = -4 * lam / X := by
          field_simp [hX, h8]; ring
        rw [hid, div_eq_zero_iff] at hdiff
        exact hdiff.elim (fun h ↦ h0 (by linarith)) hX
      simp only [hq, hne, ↓reduceDIte]
      refine congrArg WeierstrassCurve.Projective.Point.fromAffine ?_
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      have hdiff : w.1 - w.2 = -4 * lam / X := by
        simp only [w, weierstrassToAffineReal_def]; field_simp [hX, h8]; ring
      have hsum : w.1 + w.2 = 4 * Y / (X * (X + 8)) := by
        simp only [w, weierstrassToAffineReal_def]; field_simp [hX, h8]; ring
      change -4 * lam / (w.1 - w.2) = X ∧
        2 * lam * (2 * lam - 4 * (w.1 - w.2)) * (w.1 + w.2) / (w.1 - w.2) ^ 2 = Y
      rw [hdiff, hsum]
      exact ⟨by field_simp [h0, hX], by field_simp [h0, hX, h8]; ring⟩

private noncomputable def wToE_equiv {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point ≃ realCubicSet lam where
  toFun P := ⟨wToEPoint h0 h2 hm2 P, wToEPoint_mem_realCubicSet h0 h2 hm2 P⟩
  invFun := eToWPoint h0 h2 hm2
  left_inv := eToWPoint_wToEPoint h0 h2 hm2
  right_inv p := Subtype.ext (wToEPoint_eToWPoint h0 h2 hm2 p)

/-- Explicit homeomorphism `W_λ(ℝ) ≃ₜ E_λ ∩ ℝℙ²` (`2back.tex:107-184`). -/
noncomputable def wToEHomeo {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point ≃ₜ realCubicSet lam :=
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have _ : CompactSpace (octaWeierstrassReal lam).toProjective.Point :=
    compactSpace_of_real_elliptic (octaWeierstrassReal lam)
  ((continuous_wToEPoint h0 h2 hm2).subtype_mk _).homeoOfEquivCompactToT2
    (f := wToE_equiv h0 h2 hm2)

theorem coe_wToEHomeo_apply {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ)) = wToEPoint h0 h2 hm2 P := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have _ : CompactSpace (octaWeierstrassReal lam).toProjective.Point :=
    compactSpace_of_real_elliptic (octaWeierstrassReal lam)
  have hfn : wToEHomeo h0 h2 hm2 P = wToE_equiv h0 h2 hm2 P := by
    unfold wToEHomeo
    exact congrArg (fun q : (octaWeierstrassReal lam).toProjective.Point ≃ realCubicSet lam ↦ q P)
      (((continuous_wToEPoint h0 h2 hm2).subtype_mk _).toEquiv_homeoOfEquivCompactToT2
        (f := wToE_equiv h0 h2 hm2))
  exact congrArg Subtype.val hfn

theorem coe_wToEHomeo_neg {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (P : (octaWeierstrassReal lam).toProjective.Point) :
    (wToEHomeo h0 h2 hm2 (-P) : ℙ ℝ (Fin 3 → ℝ)) =
      rhoProj (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ)) := by
  rw [coe_wToEHomeo_apply, coe_wToEHomeo_apply, wToEPoint_neg]

/-! ### 3. Second Statement: Two `ρ`-Invariant Loops and `L`-Intersections (`2back.tex:107-184`)
-/

/-- Bounded loop `C₀ ⊆ E_λ ∩ ℝℙ²`, image of `W_λ^0 = {0} ∪ {X > 0}`. -/
noncomputable def realCubicComp0 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    Set (ℙ ℝ (Fin 3 → ℝ)) :=
  (fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) ''
    {P | IsIdentityComponentPoint lam P}

/-- Unbounded loop `C₁ ⊆ E_λ ∩ ℝℙ²`, image of `W_λ^1 = {X < 0}` (passing through `[1 : 1 : 0]`).
-/
noncomputable def realCubicComp1 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    Set (ℙ ℝ (Fin 3 → ℝ)) :=
  (fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) ''
    {P | IsBoundedOvalPoint lam P}

theorem mem_realCubicComp0_iff {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ realCubicComp0 h0 h2 hm2 ↔
      ∃ P, IsIdentityComponentPoint lam P ∧
        (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ)) = p := Iff.rfl

theorem mem_realCubicComp1_iff {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ realCubicComp1 h0 h2 hm2 ↔
      ∃ P, IsBoundedOvalPoint lam P ∧
        (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ)) = p := Iff.rfl

private noncomputable def ovalA (lam : ℝ) : ℝ := min (-8) (octaRootNeg lam)
private noncomputable def ovalB (lam : ℝ) : ℝ := max (-8) (octaRootNeg lam)

private lemma octaRootNeg_lt_zero {lam : ℝ} (h0 : lam ≠ 0) : octaRootNeg lam < 0 := by
  refine lt_of_le_of_ne (octaRootNeg_neg lam) fun h ↦ ?_
  have hE := octaWeierstrassReal_rhs_factor lam 0
  rw [h] at hE
  exact h0 (eq_zero_of_pow_eq_zero (by linear_combination (-1 / 64 : ℝ) * hE : lam ^ 2 = 0))

private lemma octaRootNeg_ne_neg_eight {lam : ℝ} (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    octaRootNeg lam ≠ -8 := by
  intro h
  have hE0 := octaWeierstrassReal_rhs_factor lam 0
  have hE1 := octaWeierstrassReal_rhs_factor lam 1
  rw [h] at hE0 hE1
  exact (mul_eq_zero.mp (by linear_combination (-9 / 128 : ℝ) * hE0 + (1 / 18 : ℝ) * hE1 :
    (lam - 2) * (lam + 2) = 0)).elim (fun h' ↦ h2 (sub_eq_zero.mp h'))
    (fun h' ↦ hm2 (add_eq_zero_iff_eq_neg.mp h'))

private lemma oval_bounds {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    ovalA lam < ovalB lam ∧ ovalB lam < 0 ∧ 0 < octaRootPos lam := by
  refine ⟨?_, max_lt (by norm_num) (octaRootNeg_lt_zero h0), octaRootPos_pos h0⟩
  rcases lt_or_gt_of_ne (Ne.symm (octaRootNeg_ne_neg_eight h2 hm2)) with h | h <;>
    simp [ovalA, ovalB, h.le, h]

private lemma oval_factor (lam X : ℝ) :
    (X + 8) * (X - octaRootNeg lam) = (X - ovalA lam) * (X - ovalB lam) := by
  dsimp only [ovalA, ovalB]
  rcases le_total (-8) (octaRootNeg lam) with h | h
  · simp [h]
  · simp [h]; ring

private noncomputable def ovalX (lam t : ℝ) : ℝ :=
  (ovalA lam + ovalB lam) / 2 + (ovalB lam - ovalA lam) / 2 * Real.cos (2 * Real.pi * t)

private noncomputable def ovalY (lam t : ℝ) : ℝ :=
  (ovalB lam - ovalA lam) / 2 * Real.sin (2 * Real.pi * t) *
    Real.sqrt (octaRootPos lam - ovalX lam t)

private lemma ovalX_lt_zero {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) (t : ℝ) :
    ovalX lam t < 0 := by
  obtain ⟨hab, hb0, _⟩ := oval_bounds h0 h2 hm2
  have := Real.cos_le_one (2 * Real.pi * t); dsimp only [ovalX]; nlinarith

private lemma ovalX_add_int (lam t : ℝ) (n : ℤ) : ovalX lam (t + n) = ovalX lam t := by
  dsimp only [ovalX]; rw [show 2 * Real.pi * (t + n) = 2 * Real.pi * t +
    (n : ℤ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

private lemma ovalY_add_int (lam t : ℝ) (n : ℤ) : ovalY lam (t + n) = ovalY lam t := by
  dsimp only [ovalY]; rw [ovalX_add_int, show 2 * Real.pi * (t + n) =
    2 * Real.pi * t + (n : ℤ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]

private lemma oval_nonsingular {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (t : ℝ) : (octaWeierstrassReal lam).toAffine.Nonsingular (ovalX lam t) (ovalY lam t) := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
    octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor, oval_factor]
  obtain ⟨_, _, hXp⟩ := oval_bounds h0 h2 hm2
  have hsq := Real.sq_sqrt
    (by linarith [ovalX_lt_zero h0 h2 hm2 t] : 0 ≤ octaRootPos lam - ovalX lam t)
  have hAB : (ovalX lam t - ovalA lam) * (ovalX lam t - ovalB lam) =
      -(((ovalB lam - ovalA lam) / 2 * Real.sin (2 * Real.pi * t)) ^ 2) := by
    dsimp only [ovalX]; linear_combination
      ((ovalB lam - ovalA lam) / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  dsimp only [ovalY]; rw [mul_pow, mul_pow, hsq, hAB]; ring

private noncomputable def boundedOvalCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    UnitAddCircle → {P : (octaWeierstrassReal lam).toProjective.Point |
      IsBoundedOvalPoint lam P} :=
  Quotient.lift (fun t : ℝ ↦ ⟨WeierstrassCurve.Projective.Point.fromAffine
      (.some (ovalX lam t) (ovalY lam t) (oval_nonsingular h0 h2 hm2 t)),
    (isBoundedOvalPoint_fromAffine_some h0 h2 hm2 _).mpr (ovalX_lt_zero h0 h2 hm2 t)⟩)
    fun t₁ t₂ hrel ↦ by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (by simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hrel)
      have ht₂ : t₂ = t₁ + n := by rw [zsmul_eq_mul, mul_one] at hn; linarith
      apply Subtype.ext; dsimp only; congr 1; simp only [ht₂, ovalX_add_int, ovalY_add_int]

private lemma continuous_boundedOvalCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Continuous (boundedOvalCircleMap h0 h2 hm2) := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  refine Continuous.subtype_mk ?_ _
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  change Continuous fun t : ℝ ↦ WeierstrassCurve.Projective.Point.fromAffine
    (.some (ovalX lam t) (ovalY lam t) (oval_nonsingular h0 h2 hm2 t))
  rw [WeierstrassCurve.Projective.Point.continuous_iff_continuous_toProjectivization_comp,
    show (WeierstrassCurve.Projective.Point.toProjectivization ∘ fun t : ℝ ↦
      WeierstrassCurve.Projective.Point.fromAffine
        (.some (ovalX lam t) (ovalY lam t) (oval_nonsingular h0 h2 hm2 t))) =
      fun t : ℝ ↦ Projectivization.mk ℝ ![ovalX lam t, ovalY lam t, 1]
        (fun h ↦ one_ne_zero (congr_fun h 2)) from
      funext fun _ ↦ WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some _]
  refine Projectivization.continuous_mk (continuous_pi fun i ↦ ?_) _
  fin_cases i
  · change Continuous fun t ↦ ovalX lam t; dsimp only [ovalX]; fun_prop
  · change Continuous fun t ↦ ovalY lam t; dsimp only [ovalY, ovalX]; fun_prop
  · exact continuous_const

private lemma injective_boundedOvalCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Function.Injective (boundedOvalCircleMap h0 h2 hm2) := by
  intro u₁ u₂ hu
  obtain ⟨t₁, ht₁, rfl⟩ := AddCircle.eq_coe_Ico u₁; obtain ⟨t₂, ht₂, rfl⟩ := AddCircle.eq_coe_Ico u₂
  have hv := congrArg (WeierstrassCurve.Projective.Point.toAffineLift ∘ Subtype.val) hu
  change (WeierstrassCurve.Projective.Point.fromAffine
      (.some (ovalX lam t₁) (ovalY lam t₁) (oval_nonsingular h0 h2 hm2 t₁))).toAffineLift =
    (WeierstrassCurve.Projective.Point.fromAffine
      (.some (ovalX lam t₂) (ovalY lam t₂) (oval_nonsingular h0 h2 hm2 t₂))).toAffineLift at hv
  rw [toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
    WeierstrassCurve.Affine.Point.some.injEq] at hv
  obtain ⟨hab, _, _⟩ := oval_bounds h0 h2 hm2
  have hba : (ovalB lam - ovalA lam) / 2 ≠ 0 := by linarith
  have hcos : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) := by
    have h1 := hv.1; dsimp only [ovalX] at h1; exact mul_left_cancel₀ hba (by linarith)
  have hrad : Real.sqrt (octaRootPos lam - ovalX lam t₁) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [ovalX_lt_zero h0 h2 hm2 t₁])).ne'
  have hsin : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) := by
    have h2' := hv.2; dsimp only [ovalY] at h2'; rw [← hv.1] at h2'
    exact mul_left_cancel₀ hba (mul_right_cancel₀ hrad h2')
  have hsin_half : Real.sin (Real.pi * (t₂ - t₁)) = 0 := by
    have hcd : Real.cos (2 * Real.pi * (t₂ - t₁)) = 1 := by
      rw [show 2 * Real.pi * (t₂ - t₁) = 2 * Real.pi * t₂ - 2 * Real.pi * t₁ by ring,
        Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [show 2 * Real.pi * (t₂ - t₁) = 2 * (Real.pi * (t₂ - t₁)) by ring, Real.cos_two_mul'] at hcd
    exact eq_zero_of_pow_eq_zero (by linarith [Real.sin_sq_add_cos_sq (Real.pi * (t₂ - t₁))] :
      Real.sin (Real.pi * (t₂ - t₁)) ^ 2 = 0)
  have hzero : Real.pi * (t₂ - t₁) = 0 := by
    rcases lt_trichotomy (Real.pi * (t₂ - t₁)) 0 with hlt | heq | hgt
    · exfalso
      have hsp := Real.sin_pos_of_mem_Ioo (⟨neg_pos.mpr hlt,
        by nlinarith [Real.pi_pos, ht₁.2, ht₂.1]⟩ : -(Real.pi * (t₂ - t₁)) ∈ Set.Ioo 0 Real.pi)
      rw [Real.sin_neg] at hsp; linarith
    · exact heq
    · exfalso
      exact (Real.sin_pos_of_mem_Ioo ⟨hgt, by nlinarith [Real.pi_pos, ht₁.1, ht₂.2]⟩).ne' hsin_half
  have ht_eq : t₁ = t₂ := by
    have := (mul_eq_zero.mp hzero).resolve_left Real.pi_ne_zero; linarith
  subst ht_eq; rfl

private lemma surjective_boundedOvalCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Function.Surjective (boundedOvalCircleMap h0 h2 hm2) := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  rintro ⟨P, hP⟩
  obtain ⟨X, Y, hXY, hA, hX⟩ := exists_of_isBoundedOvalPoint hP
  have hPeq := (toAffineLift_eq_some_iff P hXY).mp hA
  obtain ⟨hab, _, hXp⟩ := oval_bounds h0 h2 hm2
  have hEq := hXY.1
  rw [octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor, oval_factor] at hEq
  have hbounds : ovalA lam ≤ X ∧ X ≤ ovalB lam := by
    constructor <;> by_contra h <;> push Not at h
    · nlinarith [sq_nonneg Y, mul_pos_of_neg_of_neg (by linarith : X - ovalA lam < 0)
        (by linarith : X - ovalB lam < 0)]
    · nlinarith [sq_nonneg Y, mul_pos (by linarith : 0 < X - ovalA lam)
        (by linarith : 0 < X - ovalB lam)]
  have ⟨t, htX, htY⟩ : ∃ t : ℝ, ovalX lam t = X ∧ ovalY lam t = Y := by
    rcases eq_or_lt_of_le hbounds.1 with rfl | haX_lt
    · refine ⟨1 / 2, ?_, ?_⟩
      · simp only [ovalX, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
      · rw [sub_self, zero_mul, zero_mul] at hEq
        rw [ovalY, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, mul_zero,
          zero_mul, eq_zero_of_pow_eq_zero hEq]
    · set s := Y / ((X - ovalA lam) * Real.sqrt (octaRootPos lam - X))
      set t := Real.arctan s / Real.pi
      have hXa : 0 < X - ovalA lam := sub_pos.mpr haX_lt
      have hXpX : 0 < octaRootPos lam - X := by linarith
      have hrad : 0 < Real.sqrt (octaRootPos lam - X) := Real.sqrt_pos.mpr hXpX
      have hs_sq : 1 + s ^ 2 = (ovalB lam - ovalA lam) / (X - ovalA lam) := by
        dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt hXpX.le, hEq]
        field_simp [hXa.ne', hXpX.ne']; ring
      have h2pt : 2 * Real.pi * t = 2 * Real.arctan s := by
        dsimp only [t]; field_simp [Real.pi_ne_zero]
      have hX_eq : ovalX lam t = X := by
        have hcos : Real.cos (2 * Real.pi * t) =
            (2 * X - ovalA lam - ovalB lam) / (ovalB lam - ovalA lam) := by
          rw [h2pt, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
            Real.sq_sqrt (by positivity), hs_sq]
          field_simp [(sub_pos.mpr hab).ne', hXa.ne']; ring
        dsimp only [ovalX]; rw [hcos]; field_simp [(sub_pos.mpr hab).ne']; ring
      have hsin : Real.sin (2 * Real.pi * t) =
          2 * s * (X - ovalA lam) / (ovalB lam - ovalA lam) := by
        rw [h2pt, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
          show 2 * (s / Real.sqrt (1 + s ^ 2)) * (1 / Real.sqrt (1 + s ^ 2)) =
            2 * s / Real.sqrt (1 + s ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity), hs_sq]
        field_simp [(sub_pos.mpr hab).ne', hXa.ne']
      refine ⟨t, hX_eq, ?_⟩
      dsimp only [ovalY]; rw [hX_eq, hsin]; dsimp only [s]
      field_simp [(sub_pos.mpr hab).ne', hXa.ne', hrad.ne']
  refine ⟨(t : UnitAddCircle), Subtype.ext ?_⟩
  change WeierstrassCurve.Projective.Point.fromAffine
      (.some (ovalX lam t) (ovalY lam t) (oval_nonsingular h0 h2 hm2 t)) = P
  rw [hPeq]; congr 1; simp [htX, htY]

/-- Explicit topological homeomorphism `UnitAddCircle ≃ₜ W_λ^1` onto the bounded oval component
`{P | IsBoundedOvalPoint lam P}` for `λ ∈ ℝ \ {0, ±2}`. -/
noncomputable def boundedOvalHomeoUnitAddCircle {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    UnitAddCircle ≃ₜ
      {P : (octaWeierstrassReal lam).toProjective.Point | IsBoundedOvalPoint lam P} :=
  (continuous_boundedOvalCircleMap h0 h2 hm2).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (boundedOvalCircleMap h0 h2 hm2)
      ⟨injective_boundedOvalCircleMap h0 h2 hm2, surjective_boundedOvalCircleMap h0 h2 hm2⟩)

private lemma isSmoothProjectiveLoop_image_wToEHomeo {lam : ℝ}
    (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {S : Set (octaWeierstrassReal lam).toProjective.Point} (hS : IsOpen S)
    (e : UnitAddCircle ≃ₜ S) :
    IsSmoothProjectiveLoop ((fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) '' S) := by
  have hopen : IsOpen ((wToEHomeo h0 h2 hm2) '' S) := (wToEHomeo h0 h2 hm2).isOpen_image.mpr hS
  rw [isOpen_induced_iff] at hopen; obtain ⟨U, hU_open, hU_eq⟩ := hopen
  have heq : (fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) '' S = realCubicSet lam ∩ U := by
    ext p; constructor
    · rintro ⟨P, hP, rfl⟩
      refine ⟨(wToEHomeo h0 h2 hm2 P).2, ?_⟩
      have hmem : wToEHomeo h0 h2 hm2 P ∈ (wToEHomeo h0 h2 hm2) '' S := ⟨P, hP, rfl⟩
      rwa [← hU_eq] at hmem
    · rintro ⟨hp, hpU⟩
      have hmem : (⟨p, hp⟩ : realCubicSet lam) ∈ Subtype.val ⁻¹' U := hpU
      rw [hU_eq] at hmem; obtain ⟨P, hP, hPe⟩ := hmem; exact ⟨P, hP, congrArg Subtype.val hPe⟩
  refine ⟨?_, ⟨?_⟩⟩
  · rw [heq]
    exact Manifold.isEmbeddedSubmanifold_inter_isOpen
      (isEmbeddedSubmanifold_realCubicSet h0 h2 hm2) hU_open
  · let φ : UnitAddCircle → ((fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) '' S) :=
      fun u ↦ ⟨(wToEHomeo h0 h2 hm2 (e u).1 : ℙ ℝ (Fin 3 → ℝ)), ⟨(e u).1, (e u).2, rfl⟩⟩
    have hcont : Continuous φ := Continuous.subtype_mk (continuous_subtype_val.comp
      ((wToEHomeo h0 h2 hm2).continuous.comp (continuous_subtype_val.comp e.continuous))) _
    have hinj : Function.Injective φ := fun u₁ u₂ h ↦ by
      have hv : (φ u₁).1 = (φ u₂).1 := congrArg Subtype.val h
      exact e.injective (Subtype.ext ((wToEHomeo h0 h2 hm2).injective (Subtype.ext hv)))
    have hsurj : Function.Surjective φ := by
      rintro ⟨_, P, hP, rfl⟩; refine ⟨e.symm ⟨P, hP⟩, Subtype.ext ?_⟩; simp [φ]
    exact (hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm

theorem isSmoothProjectiveLoop_realCubicComp0 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : IsSmoothProjectiveLoop (realCubicComp0 h0 h2 hm2) :=
  isSmoothProjectiveLoop_image_wToEHomeo h0 h2 hm2
    (isClopen_isIdentityComponentPoint h0 h2 hm2).isOpen (idCompHomeoUnitAddCircle h0 h2 hm2)

theorem isSmoothProjectiveLoop_realCubicComp1 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : IsSmoothProjectiveLoop (realCubicComp1 h0 h2 hm2) :=
  isSmoothProjectiveLoop_image_wToEHomeo h0 h2 hm2
    (isClopen_isBoundedOvalPoint h0 h2 hm2).isOpen (boundedOvalHomeoUnitAddCircle h0 h2 hm2)

private lemma rhoProj_image_wToEHomeo_of_neg {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {S : Set (octaWeierstrassReal lam).toProjective.Point}
    (hneg : ∀ P, -P ∈ S ↔ P ∈ S) :
    rhoProj '' ((fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) '' S) =
      (fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))) '' S := by
  ext p; constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨-P, (hneg P).mpr hP, coe_wToEHomeo_neg h0 h2 hm2 P⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨(wToEHomeo h0 h2 hm2 (-P) : ℙ ℝ (Fin 3 → ℝ)), ⟨-P, (hneg P).mpr hP, rfl⟩, ?_⟩
    rw [coe_wToEHomeo_neg, rhoProj_rhoProj]

/-- **Second Statement (`2back.tex:107-111, 160-184`)**: for `λ ∈ ℝ \ {-2, 0, 2}`,
`E_λ ∩ ℝℙ²` decomposes into two disjoint `ρ`-invariant smooth projective loops `C₀` and `C₁`,
where `C₀` is bounded in `ℝ²` and meets `L = {x + y = 0}` in `2` points, while `C₁` is unbounded
(containing `[1 : 1 : 0]`) and meets `L` in `1` point. -/
theorem second_statement_real_cubic {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    let C₀ := realCubicComp0 h0 h2 hm2
    let C₁ := realCubicComp1 h0 h2 hm2
    realCubicSet lam = C₀ ∪ C₁ ∧ Disjoint C₀ C₁ ∧
      IsSmoothProjectiveLoop C₀ ∧ IsSmoothProjectiveLoop C₁ ∧
      IsClosed C₀ ∧ IsClosed C₁ ∧
      rhoProj '' C₀ = C₀ ∧ rhoProj '' C₁ = C₁ ∧
      (∀ p ∈ C₀, InStandardAffinePatch p) ∧
      (¬ ∀ p ∈ C₁, InStandardAffinePatch p) ∧
      (C₀ ∩ antiDiagLine).ncard = 2 ∧
      (C₁ ∩ antiDiagLine).ncard = 1 := by
  intro C₀ C₁
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let emb : (octaWeierstrassReal lam).toProjective.Point → ℙ ℝ (Fin 3 → ℝ) :=
    fun P ↦ (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))
  have hemb_inj : Function.Injective emb :=
    fun P Q h ↦ (wToEHomeo h0 h2 hm2).injective (Subtype.ext h)
  have hpart : realCubicSet lam = C₀ ∪ C₁ := by
    ext p; refine ⟨fun hp ↦ ?_, by rintro (⟨P, _, rfl⟩ | ⟨P, _, rfl⟩) <;>
      exact (wToEHomeo h0 h2 hm2 P).2⟩
    let P := (wToEHomeo h0 h2 hm2).symm ⟨p, hp⟩
    have hP : emb P = p := congrArg Subtype.val ((wToEHomeo h0 h2 hm2).apply_symm_apply ⟨p, hp⟩)
    by_cases h1 : IsBoundedOvalPoint lam P
    · exact Or.inr ⟨P, h1, hP⟩
    · exact Or.inl ⟨P, (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mpr h1, hP⟩
  have hdisj : Disjoint C₀ C₁ := Set.disjoint_left.mpr fun _ ⟨P, hP0, hP⟩ ⟨Q, hQ1, hQ⟩ ↦
    (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mp hP0
      (hemb_inj (hP.trans hQ.symm) ▸ hQ1)
  have hC0_loop := isSmoothProjectiveLoop_realCubicComp0 h0 h2 hm2
  have hC1_loop := isSmoothProjectiveLoop_realCubicComp1 h0 h2 hm2
  have hC0_bdd : ∀ p ∈ C₀, InStandardAffinePatch p := by
    rintro _ ⟨P, hP, rfl⟩; change InStandardAffinePatch (wToEHomeo h0 h2 hm2 P : ℙ ℝ (Fin 3 → ℝ))
    rw [coe_wToEHomeo_apply]; unfold wToEPoint
    cases hA : P.toAffineLift with
    | zero => exact ⟨!₂[0, 0], affineToRP2_apply_pair 0 0⟩
    | some X Y hXY =>
      have hX_pos : 0 < X := (isIdentityComponentPoint_iff_of_toAffineLift_some hA).mp hP
      simp only [(by linarith : X ≠ -8), ↓reduceIte]
      exact ⟨!₂[(weierstrassToAffineReal lam X Y).1, (weierstrassToAffineReal lam X Y).2],
        affineToRP2_apply_pair _ _⟩
  have hC1_unbdd : ¬ ∀ p ∈ C₁, InStandardAffinePatch p := fun hall ↦ by
    have hinf := hall (emb (octaRealTZero h0 h2 hm2))
      ⟨octaRealTZero h0 h2 hm2, octaRealTZero_isBoundedOvalPoint h0 h2 hm2, rfl⟩
    change InStandardAffinePatch
      (wToEHomeo h0 h2 hm2 (octaRealTZero h0 h2 hm2) : ℙ ℝ (Fin 3 → ℝ)) at hinf
    rw [coe_wToEHomeo_apply, wToEPoint_octaRealTZero] at hinf
    obtain ⟨q, hq⟩ := hinf; rw [affineToRP2_def] at hq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp hq
    simpa using congr_fun hc 2
  set Xp := octaRootPos lam; set Xm := octaRootNeg lam
  have hXp_pos := octaRootPos_pos h0; have hXm_neg := octaRootNeg_lt_zero h0
  have hXm8 := octaRootNeg_ne_neg_eight h2 hm2
  have hXp_ns : (octaWeierstrassReal lam).toAffine.Nonsingular Xp 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor]; simp [Xp]
  have hXm_ns : (octaWeierstrassReal lam).toAffine.Nonsingular Xm 0 := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor]; simp [Xm]
  let P_p := WeierstrassCurve.Projective.Point.fromAffine (.some Xp 0 hXp_ns)
  let P_m := WeierstrassCurve.Projective.Point.fromAffine (.some Xm 0 hXm_ns)
  have hPp_comp0 : IsIdentityComponentPoint lam P_p :=
    (isIdentityComponentPoint_iff_of_toAffineLift_some
    (toAffineLift_fromAffine_eq (octaWeierstrassReal lam) (.some Xp 0 hXp_ns))).mpr hXp_pos
  have hPm_comp1 : IsBoundedOvalPoint lam P_m := (isBoundedOvalPoint_iff_of_toAffineLift_some
    (toAffineLift_fromAffine_eq (octaWeierstrassReal lam) (.some Xm 0 hXm_ns))).mpr hXm_neg
  have h_anti_iff : ∀ P : (octaWeierstrassReal lam).toProjective.Point,
      emb P ∈ antiDiagLine ↔ P = 0 ∨ P = P_p ∨ P = P_m := by
    intro P; rw [show emb P = wToEPoint h0 h2 hm2 P from coe_wToEHomeo_apply h0 h2 hm2 P]
    constructor
    · intro hL; unfold wToEPoint at hL
      cases hA : P.toAffineLift with
      | zero => exact Or.inl ((toAffineLift_eq_zero_iff P).mp hA)
      | some X Y hXY =>
        rw [hA] at hL; dsimp only at hL
        by_cases hX8 : X = -8
        · exfalso; simp only [hX8, ↓reduceIte, mem_antiDiagLine_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hL; norm_num at hL
        · simp only [hX8, ↓reduceIte, mem_antiDiagLine_affineToRP2XY,
          weierstrassToAffineReal_def] at hL
          have hX := octaReal_X_ne_zero h0 hXY.1; have h8 : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
          rw [show (-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8)) +
              (-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8)) = 4 * Y / (X * (X + 8)) by
            field_simp [hX, h8]; ring] at hL
          have hY : Y = 0 := by linarith [(div_eq_zero_iff.mp hL).resolve_right (mul_ne_zero hX h8)]
          have hEq := hXY.1
          rw [octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor, hY,
            zero_pow (by norm_num : 2 ≠ 0)] at hEq
          have hP_from := (toAffineLift_eq_some_iff P hXY).mp hA
          rcases mul_eq_zero.mp hEq.symm with h1 | h2'
          · right; right; rw [hP_from]; congr 1
            simp [hY, show X = Xm from sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h8)]
          · right; left; rw [hP_from]; congr 1; simp [hY, show X = Xp from sub_eq_zero.mp h2']
    · rintro (rfl | rfl | rfl)
      · rw [wToEPoint_zero, mem_antiDiagLine_affineToRP2XY]; norm_num
      · rw [wToEPoint_fromAffine_some h0 h2 hm2 hXp_ns (by linarith),
        mem_antiDiagLine_affineToRP2XY]
        dsimp [weierstrassToAffineReal]; field_simp [hXp_pos.ne']; ring
      · rw [wToEPoint_fromAffine_some h0 h2 hm2 hXm_ns hXm8, mem_antiDiagLine_affineToRP2XY]
        dsimp [weierstrassToAffineReal]
        field_simp [hXm_neg.ne', show Xm + 8 ≠ 0 from fun h ↦ hXm8 (by linarith)]; ring
  have hP0_ne_Pp : (0 : (octaWeierstrassReal lam).toProjective.Point) ≠ P_p :=
    (WeierstrassCurve.Projective.Point.fromAffine_some_ne_zero hXp_ns).symm
  have hC0_inter : C₀ ∩ antiDiagLine = {emb 0, emb P_p} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨P, hP, rfl⟩, hL⟩
      rcases (h_anti_iff P).mp hL with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hPm_comp1 ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P_m).mp hP)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, isIdentityComponentPoint_zero lam, rfl⟩, (h_anti_iff 0).mpr (Or.inl rfl)⟩
      · exact ⟨⟨P_p, hPp_comp0, rfl⟩, (h_anti_iff P_p).mpr (Or.inr (Or.inl rfl))⟩
  have hC1_inter : C₁ ∩ antiDiagLine = {emb P_m} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸
      ⟨⟨P_m, hPm_comp1, rfl⟩, (h_anti_iff P_m).mpr (Or.inr (Or.inr rfl))⟩⟩
    rintro ⟨⟨P, hP, rfl⟩, hL⟩
    rcases (h_anti_iff P).mp hL with rfl | rfl | rfl
    · exact absurd hP ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 0).mp
        (isIdentityComponentPoint_zero lam))
    · exact absurd hP ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P_p).mp hPp_comp0)
    · rfl
  refine ⟨hpart, hdisj, hC0_loop, hC1_loop, hC0_loop.isClosed, hC1_loop.isClosed,
    rhoProj_image_wToEHomeo_of_neg h0 h2 hm2 (isIdentityComponentPoint_neg_iff lam),
    rhoProj_image_wToEHomeo_of_neg h0 h2 hm2 (isBoundedOvalPoint_neg_iff lam),
    hC0_bdd, hC1_unbdd, ?_, ?_⟩
  · rw [hC0_inter, Set.ncard_pair (fun h ↦ hP0_ne_Pp (hemb_inj h))]
  · rw [hC1_inter, Set.ncard_singleton]

end Papers.arxiv_2108_07604
