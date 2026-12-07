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
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Topology
public import Papers.arxiv_2108_07604.PentagramDynamics
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Cubic Pencil `E_λ`, Weierstrass Model `W_λ`, and Complex Uniformization

Formalizes the invariant cubic pencil `E_λ` (`\S 2.2`, `2back.tex:76-210`), its nonsingularity
criterion (`First Statement`), its explicit birational equivalence with the Weierstrass elliptic
curve `W_λ : Y^2 = X^3 + (λ^2 + 8) X^2 - 64 λ^2`, the translation action of `T_3` on `W_λ`,
and complex uniformization via `TauCeti`.

## Main declarations

* `Papers.arxiv_2108_07604.cubicV`, `cubicGrad`, `CubicCurveNonsingular`,
  `cubicCurveNonsingular_of_ne`, `cubicV_real_of_psi_eq`: cubic pencil and nonsingularity.
* `Papers.arxiv_2108_07604.octaWeierstrass`, `octaWeierstrass_Δ`, `octaWeierstrass_isElliptic`:
  Weierstrass model `W_λ` and its discriminant.
* `Papers.arxiv_2108_07604.affineToWeierstrass`, `weierstrassToAffine`, `octaShiftPoint`,
  `affineToWeierstrass_t3MapComplex`: explicit algebraic correspondence and translation law.
* `Papers.arxiv_2108_07604.exists_octaWeierstrass_uniformization`: complex uniformization
  `ℂ ⧸ Λ ≃ₜ+ W_λ(ℂ)` and `UnitAddTorus (Fin 2) ≃ₜ+ W_λ(ℂ)`.

## Source correspondence

* `2back.tex` lines 76–210 (``, ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Complex WeierstrassCurve
open scoped Topology

/-! ### 1. Cubic Family `E_λ` and Nonsingularity (`2back.tex:93-157`) -/

/-- Homogeneous cubic polynomial `V(x, y, z)` defining `E_λ` (`2back.tex:94`). -/
@[expose] def cubicV (lam x y z : ℂ) : ℂ :=
  x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 - lam * x * y * z

theorem cubicV_def (lam x y z : ℂ) :
    cubicV lam x y z =
      x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * z ^ 2 + y * z ^ 2 - lam * x * y * z := rfl

/-- Formal gradient `\nabla V(x, y, z)` (`2back.tex:121-125`). -/
@[expose] def cubicGrad (lam x y z : ℂ) : Fin 3 → ℂ :=
  ![-lam * y * z + 3 * x ^ 2 - 2 * x * y + y ^ 2 - z ^ 2,
    -lam * x * z - x ^ 2 + 2 * x * y - 3 * y ^ 2 + z ^ 2,
    2 * z * (y - x) - lam * x * y]

theorem cubicGrad_def (lam x y z : ℂ) :
    cubicGrad lam x y z =
      ![-lam * y * z + 3 * x ^ 2 - 2 * x * y + y ^ 2 - z ^ 2,
        -lam * x * z - x ^ 2 + 2 * x * y - 3 * y ^ 2 + z ^ 2,
        2 * z * (y - x) - lam * x * y] := rfl

/-- Nonsingularity of `E_λ` in `\mathbb{C}\mathbb{P}^2` (`2back.tex:69-71`). -/
def CubicCurveNonsingular (lam : ℂ) : Prop :=
  ∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → cubicV lam x y z = 0 → cubicGrad lam x y z ≠ 0

/-- **First Statement (`2back.tex:104-157`)**: `E_λ` is nonsingular for
`\lambda \notin \{0, \pm 2, \pm 4i\sqrt{2}\}`. -/
theorem cubicCurveNonsingular_of_ne {lam : ℂ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (h32 : lam ^ 2 ≠ -32) : CubicCurveNonsingular lam := by
  intro x y z hne hV hG
  have hg0 : -lam * y * z + 3 * x ^ 2 - 2 * x * y + y ^ 2 - z ^ 2 = 0 := congr_fun hG 0
  have hg1 : -lam * x * z - x ^ 2 + 2 * x * y - 3 * y ^ 2 + z ^ 2 = 0 := congr_fun hG 1
  have hg2 : 2 * z * (y - x) - lam * x * y = 0 := congr_fun hG 2
  rw [cubicV_def] at hV
  by_cases hz : z = 0
  · subst hz
    have hV0 : (x - y) * (x ^ 2 + y ^ 2) = 0 := by linear_combination hV
    have hxy0 : x * y = 0 := by
      have hid : -lam * (x * y) = 0 := by linear_combination hg2
      exact (mul_eq_zero.mp hid).resolve_left (neg_ne_zero.mpr h0)
    rcases mul_eq_zero.mp hxy0 with rfl | rfl
    · simp only [zero_sub, zero_pow (by decide : 2 ≠ 0), zero_add, neg_mul, neg_eq_zero,
        mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hV0
      rcases hV0 with rfl | rfl <;> simp at hne
    · simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_eq_zero, pow_eq_zero_iff] at hV0
      rcases hV0 with rfl | rfl <;> simp at hne
  · have hsum : (x + y) * (2 * (x - y) - lam * z) = 0 := by linear_combination hg0 + hg1
    rcases mul_eq_zero.mp hsum with hxy | hline
    · have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
      subst hy
      have hx_ne : x ≠ 0 := by
        intro hx0; subst hx0
        have : -z ^ 2 = 0 := by linear_combination hg0
        exact hz (eq_zero_of_pow_eq_zero (neg_eq_zero.mp this))
      have hlamx : lam * x = 4 * z := by
        have hid : x * (lam * x - 4 * z) = 0 := by linear_combination hg2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hx_ne)
      have hV' : x ^ 3 * (lam ^ 2 + 32) = 0 := by
        linear_combination 8 * hV + x * (2 * lam * x - 4 * z - lam * x) * hlamx
      rcases mul_eq_zero.mp hV' with hx3 | h32'
      · exact hx_ne (eq_zero_of_pow_eq_zero hx3)
      · exact h32 (add_eq_zero_iff_eq_neg.mp h32')
    · have hV' : lam * (lam ^ 2 - 4) * z ^ 3 = 0 := by
        linear_combination 8 * hV -
          (4 * (x ^ 2 + y ^ 2 - z ^ 2) + lam * z * (2 * (x - y) + lam * z)) * hline
      rcases mul_eq_zero.mp hV' with h1 | hz3
      · rcases mul_eq_zero.mp h1 with hlam0 | h4
        · exact h0 hlam0
        · have hfac : (lam - 2) * (lam + 2) = 0 := by linear_combination h4
          rcases mul_eq_zero.mp hfac with h2' | hm2'
          · exact h2 (sub_eq_zero.mp h2')
          · exact hm2 (add_eq_zero_iff_eq_neg.mp hm2')
      · exact hz (eq_zero_of_pow_eq_zero hz3)

/-- Any real solution `(x, y)` (`x * y ≠ 0`) of `\Psi(x, y) = \lambda` lies on
`V_\lambda(x, y, 1) = 0` (`2back.tex:82-95`). -/
theorem cubicV_real_of_psi_eq {x y lam : ℝ} (hxy : x * y ≠ 0) (hpsi : psi x y = lam) :
    cubicV (lam : ℂ) (x : ℂ) (y : ℂ) 1 = 0 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy : y ≠ 0 := right_ne_zero_of_mul hxy
  have hreal : (x - y) * (x ^ 2 + y ^ 2 - 1) - lam * x * y = 0 := by
    rw [← hpsi, psi_def]; field_simp [hx, hy]; ring
  have hcast : (((x - y) * (x ^ 2 + y ^ 2 - 1) - lam * x * y : ℝ) : ℂ) = 0 := by
    exact_mod_cast hreal
  push_cast at hcast
  simp only [cubicV_def]
  linear_combination hcast

/-- The points at infinity `{z = 0}` on `E_λ` in `\mathbb{C}\mathbb{P}^2` are precisely
`[1 : 1 : 0]`, `[i : 1 : 0]`, and `[-i : 1 : 0]` (`2back.tex:127-129`). -/
theorem cubicV_at_infinity_iff (lam x y : ℂ) :
    cubicV lam x y 0 = 0 ↔ x = y ∨ x = Complex.I * y ∨ x = -Complex.I * y := by
  have hfac : cubicV lam x y 0 = (x - y) * (x - Complex.I * y) * (x + Complex.I * y) := by
    simp only [cubicV_def]
    calc x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x * 0 ^ 2 + y * 0 ^ 2 - lam * x * y * 0
        = (x - y) * (x ^ 2 + y ^ 2) := by ring
      _ = (x - y) * (x ^ 2 - Complex.I ^ 2 * y ^ 2) := by rw [Complex.I_sq]; ring
      _ = (x - y) * (x - Complex.I * y) * (x + Complex.I * y) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  simp [or_assoc]

/-! ### 2. Weierstrass Model `W_λ` and Algebraic Correspondence (`2back.tex:71-73, 186-210`) -/

/-- Weierstrass model `W_λ : Y^2 = X^3 + (λ^2 + 8) X^2 - 64 λ^2` for `E_λ`. -/
@[expose] noncomputable def octaWeierstrass (lam : ℂ) : WeierstrassCurve ℂ :=
  ⟨0, lam ^ 2 + 8, 0, 0, -64 * lam ^ 2⟩

/-- Discriminant `\Delta(W_\lambda) = 4096 \lambda^2 (\lambda^2 - 4)^2 (\lambda^2 + 32)`. -/
theorem octaWeierstrass_Δ (lam : ℂ) :
    (octaWeierstrass lam).Δ = 4096 * lam ^ 2 * (lam ^ 2 - 4) ^ 2 * (lam ^ 2 + 32) := by
  simp only [octaWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `W_λ` is an elliptic curve whenever `\lambda \notin \{0, \pm 2, \pm 4i\sqrt{2}\}`. -/
theorem octaWeierstrass_isElliptic {lam : ℂ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (h32 : lam ^ 2 ≠ -32) : (octaWeierstrass lam).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, octaWeierstrass_Δ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4096 : ℂ) ≠ 0)
    (pow_ne_zero 2 h0)) ?_) ?_
  · have hfac : lam ^ 2 - 4 = (lam - 2) * (lam + 2) := by ring
    rw [hfac]
    exact pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr h2)
      (fun h ↦ hm2 (add_eq_zero_iff_eq_neg.mp h)))
  · exact fun h ↦ h32 (add_eq_zero_iff_eq_neg.mp h)

/-- Rational affine chart `(X, Y)` on `W_λ` from `(x, y)` on `E_λ` (`x ≠ y`). -/
@[expose] noncomputable def affineToWeierstrassCoords (lam x y : ℂ) : ℂ × ℂ :=
  (-4 * lam / (x - y), 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2)

/-- `(affineToWeierstrassCoords lam x y)` lies on `W_λ` whenever `cubicV lam x y 1 = 0`
(`x ≠ y`). -/
theorem octaWeierstrass_equation_affineToWeierstrassCoords {lam x y : ℂ}
    (hV : cubicV lam x y 1 = 0) (hxy : x ≠ y) :
    (octaWeierstrass lam).toAffine.Equation
      (affineToWeierstrassCoords lam x y).1 (affineToWeierstrassCoords lam x y).2 := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [cubicV_def] at hV
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [octaWeierstrass, affineToWeierstrassCoords, zero_mul, add_zero]
  field_simp [hd]
  linear_combination 64 * lam ^ 2 * (2 * (x - y) - lam) * hV

/-- Projective point on `W_λ` corresponding to `(x, y)` on `E_λ` (`x ≠ y`). -/
@[expose] noncomputable def affineToWeierstrass {lam x y : ℂ}
    (hEll : (octaWeierstrass lam).IsElliptic) (hV : cubicV lam x y 1 = 0) (hxy : x ≠ y) :
    (octaWeierstrass lam).toProjective.Point :=
  let _ := hEll
  WeierstrassCurve.Projective.Point.fromAffine
    (.some _ _ ((octaWeierstrass lam).toAffine.equation_iff_nonsingular.mp
      (octaWeierstrass_equation_affineToWeierstrassCoords hV hxy)))

/-- Inverse rational map `(X, Y) \mapsto (x, y)` from `W_λ` to the affine patch of `E_λ`. -/
@[expose] noncomputable def weierstrassToAffine (lam X Y : ℂ) : ℂ × ℂ :=
  let w := 2 * lam * (X + 8)
  let u := -2 * Y
  let z := -X * (X + 8)
  ((u + w) / z, (u - w) / z)

/-- Left inverse of `affineToWeierstrassCoords` for `lam ≠ 0`, `x ≠ y`, `2 * (x - y) ≠ lam`. -/
theorem weierstrassToAffine_affineToWeierstrassCoords {lam x y : ℂ} (hlam : lam ≠ 0)
    (hxy : x ≠ y) (h8 : 2 * (x - y) ≠ lam) :
    weierstrassToAffine lam
      (affineToWeierstrassCoords lam x y).1 (affineToWeierstrassCoords lam x y).2 = (x, y) := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h8' : 2 * (x - y) - lam ≠ 0 := sub_ne_zero.mpr h8
  set X := -4 * lam / (x - y)
  set Y := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2
  have hz_eq : -X * (X + 8) = 16 * lam * (2 * (x - y) - lam) / (x - y) ^ 2 := by
    simp only [X]; field_simp [hd]; ring
  have hz : -X * (X + 8) ≠ 0 := by
    rw [hz_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) h8') (pow_ne_zero 2 hd)
  change ((-2 * Y + 2 * lam * (X + 8)) / (-X * (X + 8)),
      (-2 * Y - 2 * lam * (X + 8)) / (-X * (X + 8))) = (x, y)
  rw [hz_eq, Prod.mk.injEq]
  simp only [X, Y]
  constructor <;> · field_simp [hlam, hd, h8']; ring

/-- `weierstrassToAffine` maps points of `W_λ` (`X ≠ 0`, `X + 8 ≠ 0`) onto
`cubicV lam x y 1 = 0`. -/
theorem cubicV_weierstrassToAffine {lam X Y : ℂ}
    (hEq : (octaWeierstrass lam).toAffine.Equation X Y) (hX : X ≠ 0) (hX8 : X + 8 ≠ 0) :
    cubicV lam (weierstrassToAffine lam X Y).1 (weierstrassToAffine lam X Y).2 1 = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff'] at hEq
  simp only [octaWeierstrass, zero_mul, add_zero] at hEq
  simp only [cubicV_def, weierstrassToAffine]
  field_simp [hX, hX8]
  linear_combination -4 * lam * (X + 8) ^ 2 * hEq

/-- Reflection `\rho(x, y) = (-y, -x)` across `{y = -x}` (`2back.tex:98-99`, `3proof.tex:324`). -/
@[expose] def rhoMap (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, -p.1)

theorem rhoMap_def (p : ℝ × ℝ) : rhoMap p = (-p.2, -p.1) := rfl

/-- Reflection `(x, y) \mapsto (-y, -x)` corresponds to negation `P \mapsto -P` on `W_λ`. -/
theorem affineToWeierstrass_neg_swap {lam x y : ℂ} (hEll : (octaWeierstrass lam).IsElliptic)
    (hV : cubicV lam x y 1 = 0) (hV' : cubicV lam (-y) (-x) 1 = 0)
    (hxy : x ≠ y) (hxy' : -y ≠ -x) :
    affineToWeierstrass hEll hV' hxy' = -affineToWeierstrass hEll hV hxy := by
  let _ := hEll
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass lam).toProjective).injective
  rw [map_neg]
  simp only [affineToWeierstrass]
  erw [(WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass lam).toProjective).apply_symm_apply,
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv
      (octaWeierstrass lam).toProjective).apply_symm_apply,
    WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  simp only [octaWeierstrass, WeierstrassCurve.Affine.negY, affineToWeierstrassCoords,
    zero_mul, sub_zero]
  constructor <;> ring

/-- Complexified `t3Denom` for algebraic identities on `E_λ`. -/
@[expose] noncomputable def t3DenomComplex (x y : ℂ) : ℂ :=
  (1 + x + y) * ((x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2)

/-- Complexified `T_3` map on `E_λ`. -/
@[expose] noncomputable def t3MapComplex (p : ℂ × ℂ) : ℂ × ℂ :=
  let A := (p.1 + p.2 + p.1 ^ 2 + p.2 ^ 2) / t3DenomComplex p.1 p.2
  let B := (p.1 - p.2) * (1 + 2 * p.1 + 2 * p.2 + p.1 ^ 2 + p.2 ^ 2)
  (-A * p.1 * (B - 2 * p.1 * p.2), A * p.2 * (B + 2 * p.1 * p.2))

/-- The shift point `Q_\lambda = (-(\lambda^2 + 4), 2\lambda^2 - 8)` on `W_λ`. -/
@[expose] noncomputable def octaShiftPoint {lam : ℂ} (hEll : (octaWeierstrass lam).IsElliptic) :
    (octaWeierstrass lam).toProjective.Point :=
  let _ := hEll
  WeierstrassCurve.Projective.Point.fromAffine
    (.some (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8)
      ((octaWeierstrass lam).toAffine.equation_iff_nonsingular.mp (by
        rw [WeierstrassCurve.Affine.equation_iff']
        simp only [octaWeierstrass, zero_mul, add_zero]
        ring)))

/-- `2 Q_\lambda \neq 0` on `W_λ` whenever `\lambda \neq \pm 2`. -/
theorem octaShiftPoint_add_octaShiftPoint_ne_zero {lam : ℂ}
    (hEll : (octaWeierstrass lam).IsElliptic) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    octaShiftPoint hEll + octaShiftPoint hEll ≠ 0 := by
  let _ := hEll
  intro hsum
  have hneg : octaShiftPoint hEll = -octaShiftPoint hEll := eq_neg_of_add_eq_zero_left hsum
  have haff := congr_arg
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv (octaWeierstrass lam).toProjective) hneg
  rw [map_neg] at haff
  simp only [octaShiftPoint] at haff
  erw [(WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass lam).toProjective).apply_symm_apply,
    WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at haff
  simp only [octaWeierstrass, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at haff
  have hfac : (lam - 2) * (lam + 2) = 0 := by linear_combination (1 / 4 : ℂ) * haff.2
  rcases mul_eq_zero.mp hfac with h2' | hm2'
  · exact h2 (sub_eq_zero.mp h2')
  · exact hm2 (add_eq_zero_iff_eq_neg.mp hm2')

private lemma hX_poly_ident {lam x y : ℂ}
    (hV : x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x + y - lam * x * y = 0) :
    let D := (1 + x + y) * ((x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2)
    let N := x + y + x ^ 2 + y ^ 2
    let K := (x + y) * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2) - 2 * x * y
    let den := -4 * lam + (lam ^ 2 + 4) * (x - y)
    let numY := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) - (2 * lam ^ 2 - 8) * (x - y) ^ 2
    4 * lam * D * ((x - y) * den ^ 2) =
      (numY ^ 2 - 4 * (x - y) ^ 2 * den ^ 2 + 4 * lam * (x - y) * den ^ 2) * (N * K) := by
  intro D N K den numY
  have hid : 4 * lam * D * ((x - y) * den ^ 2) -
      (numY ^ 2 - 4 * (x - y) ^ 2 * den ^ 2 + 4 * lam * (x - y) * den ^ 2) * (N * K) =
      (-16 * lam * (x + y + 1) * (-lam ^ 3 * x ^ 4 + 2 * lam ^ 3 * x ^ 3 * y -
        lam ^ 3 * x ^ 3 + 3 * lam ^ 3 * x ^ 2 * y - 2 * lam ^ 3 * x * y ^ 3 -
        3 * lam ^ 3 * x * y ^ 2 + lam ^ 3 * y ^ 4 + lam ^ 3 * y ^ 3 + 2 * lam ^ 2 * x ^ 5 -
        2 * lam ^ 2 * x ^ 4 * y + 2 * lam ^ 2 * x ^ 4 - 12 * lam ^ 2 * x ^ 3 * y +
        4 * lam ^ 2 * x ^ 2 * y ^ 2 - 16 * lam ^ 2 * x ^ 2 * y - 2 * lam ^ 2 * x * y ^ 4 -
        12 * lam ^ 2 * x * y ^ 3 - 16 * lam ^ 2 * x * y ^ 2 - 16 * lam ^ 2 * x * y +
        2 * lam ^ 2 * y ^ 5 + 2 * lam ^ 2 * y ^ 4 + 16 * lam * x ^ 4 * y + 4 * lam * x ^ 4 -
        16 * lam * x ^ 3 * y ^ 2 + 24 * lam * x ^ 3 * y + 4 * lam * x ^ 3 +
        16 * lam * x ^ 2 * y ^ 3 + 36 * lam * x ^ 2 * y - 16 * lam * x * y ^ 4 -
        24 * lam * x * y ^ 3 - 36 * lam * x * y ^ 2 - 4 * lam * y ^ 4 - 4 * lam * y ^ 3 -
        8 * x ^ 5 + 8 * x ^ 4 * y - 8 * x ^ 4 - 16 * x ^ 3 * y + 48 * x ^ 2 * y ^ 2 +
        8 * x * y ^ 4 - 16 * x * y ^ 3 - 8 * y ^ 5 - 8 * y ^ 4)) *
        (x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x + y - lam * x * y) := by
    dsimp only [D, N, K, den, numY]; ring
  rw [← sub_eq_zero, hid, hV, mul_zero]

private lemma hY_poly_ident {lam x y : ℂ}
    (hV : x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x + y - lam * x * y = 0) :
    let D := (1 + x + y) * ((x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2);
    let N := x + y + x ^ 2 + y ^ 2;
    let K := (x + y) * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2) - 2 * x * y;
    let M := (x - y) ^ 2 * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2) - 2 * x * y * (x + y);
    let den := -4 * lam + (lam ^ 2 + 4) * (x - y);
    let numY := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) - (2 * lam ^ 2 - 8) * (x - y) ^ 2;
    -2 * lam * (2 * lam * D + 4 * N * (x - y) * K) * M * ((x - y) * den) =
      -(numY * (4 * lam * D + (lam ^ 2 + 4) * N * (x - y) * K) +
        N * (x - y) * K * ((x - y) * den) * (2 * lam ^ 2 - 8)) * (K * (x - y)) := by
  intro D N K M den numY
  have hid : -2 * lam * (2 * lam * D + 4 * N * (x - y) * K) * M * ((x - y) * den) -
      (-(numY * (4 * lam * D + (lam ^ 2 + 4) * N * (x - y) * K) +
        N * (x - y) * K * ((x - y) * den) * (2 * lam ^ 2 - 8)) * (K * (x - y))) =
      (-16 * lam * (x - y) * (x + y + 1) *
        (x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 * y ^ 2 + x ^ 2 + y ^ 4 + 2 * y ^ 3 + y ^ 2) *
        (lam ^ 2 * x ^ 3 - lam ^ 2 * x ^ 2 * y + 3 * lam ^ 2 * x ^ 2 + lam ^ 2 * x * y ^ 2 +
          2 * lam ^ 2 * x - lam ^ 2 * y ^ 3 - 3 * lam ^ 2 * y ^ 2 - 2 * lam ^ 2 * y +
          8 * lam * x * y + 4 * x ^ 3 - 4 * x ^ 2 * y + 4 * x ^ 2 + 4 * x * y ^ 2 -
          4 * y ^ 3 - 4 * y ^ 2)) *
        (x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x + y - lam * x * y) := by
    dsimp only [D, N, K, M, den, numY]; ring
  rw [← sub_eq_zero, hid, hV, mul_zero]

private lemma secant_y_recenter {X1 Y1 X2 Y2 X3 sl : ℂ} (hX : X1 - X2 ≠ 0)
    (hsl : sl = (Y1 - Y2) / (X1 - X2)) :
    sl * (X3 - X1) + Y1 = sl * (X3 - X2) + Y2 := by
  rw [hsl]; field_simp [hX]; ring

private lemma addX_rat_reduce {D N K d lam den numY : ℂ} (hd : d ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0)
    (hden : den ≠ 0)
    (hpoly : 4 * lam * D * (d * den ^ 2) =
      (numY ^ 2 - 4 * d ^ 2 * den ^ 2 + 4 * lam * d * den ^ 2) * (N * K)) :
    4 * lam * D / (N * d * K) =
      (numY / (d * den)) ^ 2 + 0 - (lam ^ 2 + 8) - (-4 * lam / d) + (lam ^ 2 + 4) := by
  have hrhs : (numY / (d * den)) ^ 2 + 0 - (lam ^ 2 + 8) - (-4 * lam / d) + (lam ^ 2 + 4) =
      (numY ^ 2 - 4 * d ^ 2 * den ^ 2 + 4 * lam * d * den ^ 2) / (d ^ 2 * den ^ 2) := by
    field_simp [hd, hden]; ring
  rw [hrhs, div_eq_div_iff (mul_ne_zero (mul_ne_zero hN hd) hK)
    (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hden))]
  calc 4 * lam * D * (d ^ 2 * den ^ 2)
      = d * (4 * lam * D * (d * den ^ 2)) := by ring
    _ = d * ((numY ^ 2 - 4 * d ^ 2 * den ^ 2 + 4 * lam * d * den ^ 2) * (N * K)) := by
        rw [hpoly]
    _ = (numY ^ 2 - 4 * d ^ 2 * den ^ 2 + 4 * lam * d * den ^ 2) * (N * d * K) := by ring

private lemma addY_rat_reduce {D N K M d lam den numY : ℂ} (hd : d ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0)
    (hden : den ≠ 0)
    (hpoly : -2 * lam * (2 * lam * D + 4 * N * d * K) * M * (d * den) =
      -(numY * (4 * lam * D + (lam ^ 2 + 4) * N * d * K) +
        N * d * K * (d * den) * (2 * lam ^ 2 - 8)) * (K * d)) :
    -2 * lam * (2 * lam * D + 4 * N * d * K) * M / (N * d ^ 2 * K ^ 2) =
      -(numY / (d * den) * (4 * lam * D / (N * d * K) + (lam ^ 2 + 4)) +
        (2 * lam ^ 2 - 8)) := by
  have hdiff : 4 * lam * D / (N * d * K) + (lam ^ 2 + 4) =
      (4 * lam * D + (lam ^ 2 + 4) * N * d * K) / (N * d * K) := by
    field_simp [hd, hN, hK]
  have hrhs : -(numY / (d * den) * (4 * lam * D / (N * d * K) + (lam ^ 2 + 4)) +
        (2 * lam ^ 2 - 8)) =
      -(numY * (4 * lam * D + (lam ^ 2 + 4) * N * d * K) +
        N * d * K * (d * den) * (2 * lam ^ 2 - 8)) / (N * d * K * (d * den)) := by
    rw [hdiff]; field_simp [hd, hN, hK, hden]
  rw [hrhs, div_eq_div_iff (mul_ne_zero (mul_ne_zero hN (pow_ne_zero 2 hd)) (pow_ne_zero 2 hK))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hN hd) hK) (mul_ne_zero hd hden))]
  calc -2 * lam * (2 * lam * D + 4 * N * d * K) * M * (N * d * K * (d * den))
      = (N * d * K) * (-2 * lam * (2 * lam * D + 4 * N * d * K) * M * (d * den)) := by ring
    _ = (N * d * K) * (-(numY * (4 * lam * D + (lam ^ 2 + 4) * N * d * K) +
          N * d * K * (d * den) * (2 * lam ^ 2 - 8)) * (K * d)) := by rw [hpoly]
    _ = -(numY * (4 * lam * D + (lam ^ 2 + 4) * N * d * K) +
          N * d * K * (d * den) * (2 * lam ^ 2 - 8)) * (N * d ^ 2 * K ^ 2) := by ring

/-- `T_3` acts on `E_λ` as translation by `Q_\lambda = (-(\lambda^2 + 4), 2\lambda^2 - 8)` on
`W_λ`. -/
theorem affineToWeierstrass_t3MapComplex {lam x y : ℂ}
    (hEll : (octaWeierstrass lam).IsElliptic) (hlam : lam ≠ 0)
    (hV : cubicV lam x y 1 = 0) (hxy : x ≠ y) (hD : t3DenomComplex x y ≠ 0)
    (hV' : cubicV lam (t3MapComplex (x, y)).1 (t3MapComplex (x, y)).2 1 = 0)
    (hxy' : (t3MapComplex (x, y)).1 ≠ (t3MapComplex (x, y)).2) :
    affineToWeierstrass hEll hV' hxy' = affineToWeierstrass hEll hV hxy + octaShiftPoint hEll := by
  let _ := hEll
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hd' : (t3MapComplex (x, y)).1 - (t3MapComplex (x, y)).2 ≠ 0 := sub_ne_zero.mpr hxy'
  have hlam4 : lam ^ 2 - 4 ≠ 0 := by
    have hΔ := (octaWeierstrass lam).coe_Δ' ▸ (octaWeierstrass lam).Δ'.ne_zero
    rw [octaWeierstrass_Δ] at hΔ
    intro h0; apply hΔ; rw [h0]; ring
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass lam).toProjective).injective
  rw [map_add]
  simp only [affineToWeierstrass, octaShiftPoint]
  erw [(WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (octaWeierstrass lam).toProjective).apply_symm_apply,
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv
      (octaWeierstrass lam).toProjective).apply_symm_apply,
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv
      (octaWeierstrass lam).toProjective).apply_symm_apply]
  set P1 := affineToWeierstrassCoords lam x y
  set P2 := affineToWeierstrassCoords lam (t3MapComplex (x, y)).1 (t3MapComplex (x, y)).2
  by_cases hX : P1.1 = -(lam ^ 2 + 4)
  · have hlinX : 4 * lam = (lam ^ 2 + 4) * (x - y) := by
      simp only [P1, affineToWeierstrassCoords] at hX
      field_simp [hd] at hX; linear_combination -hX
    have hYsq : P1.2 ^ 2 = (2 * lam ^ 2 - 8) ^ 2 := by
      have h1 := (WeierstrassCurve.Affine.equation_iff ..).mp
        (octaWeierstrass_equation_affineToWeierstrassCoords hV hxy)
      simp only [octaWeierstrass, zero_mul, add_zero] at h1
      change P1.2 ^ 2 = P1.1 ^ 3 + (lam ^ 2 + 8) * P1.1 ^ 2 + -64 * lam ^ 2 at h1
      rw [h1, hX]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with hY | hY
    · have hlinY : (lam ^ 2 + 4) * (x + y) = 8 := by
        simp only [P1, affineToWeierstrassCoords] at hY
        have hsq : 16 * lam ^ 2 = (lam ^ 2 + 4) ^ 2 * (x - y) ^ 2 := by
          linear_combination (4 * lam + (lam ^ 2 + 4) * (x - y)) * hlinX
        have h1 : 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) =
            (2 * lam ^ 2 - 8) * (x - y) ^ 2 := by
          field_simp [hd] at hY; linear_combination hY
        have hfac : (4 * lam ^ 2) * ((lam ^ 2 - 4) * ((lam ^ 2 + 4) * (x + y) - 8)) = 0 := by
          linear_combination (lam ^ 2 + 4) ^ 2 * h1 - (2 * lam ^ 2 - 8) * hsq -
            8 * lam * (lam ^ 2 + 4) * (x + y) * hlinX
        have hfac' : (lam ^ 2 - 4) * ((lam ^ 2 + 4) * (x + y) - 8) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam))
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left hlam4)
      have hYne : 2 * lam ^ 2 - 8 ≠ (octaWeierstrass lam).toAffine.negY
          (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8) := by
        simp only [octaWeierstrass, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
        intro h0; apply hlam4; linear_combination (1 / 4 : ℂ) * h0
      have hpt : (WeierstrassCurve.Affine.Point.some P1.1 P1.2
          ((octaWeierstrass lam).toAffine.equation_iff_nonsingular.mp
            (octaWeierstrass_equation_affineToWeierstrassCoords hV hxy))) =
          WeierstrassCurve.Affine.Point.some (-(lam ^ 2 + 4)) (2 * lam ^ 2 - 8)
            ((octaWeierstrass lam).toAffine.equation_iff_nonsingular.mp (by
              rw [WeierstrassCurve.Affine.equation_iff']
              simp only [octaWeierstrass, zero_mul, add_zero]
              ring)) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hX, hY⟩
      rw [hpt, WeierstrassCurve.Affine.Point.add_of_Y_ne hYne]
      erw [WeierstrassCurve.Affine.Point.some.injEq]
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne]
      simp only [octaWeierstrass, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        zero_mul, sub_zero, sub_neg_eq_add]
      have hsl : (3 * (-(lam ^ 2 + 4)) ^ 2 + 2 * (lam ^ 2 + 8) * -(lam ^ 2 + 4) + 0) /
          (2 * lam ^ 2 - 8 + (2 * lam ^ 2 - 8)) = (lam ^ 2 + 4) / 4 := by
        have hden : 2 * lam ^ 2 - 8 + (2 * lam ^ 2 - 8) = 4 * (lam ^ 2 - 4) := by ring
        rw [hden]; field_simp [hlam4]; ring
      rw [hsl]
      have hlam4' : lam ^ 2 + 4 ≠ 0 := by
        intro h0; apply hlam; linear_combination (1 / 4 : ℂ) * (hlinX + (x - y) * h0)
      have hxy_sol : x = 2 * (2 + lam) / (lam ^ 2 + 4) ∧
          y = 2 * (2 - lam) / (lam ^ 2 + 4) := by
        constructor
        · field_simp [hlam4']; linear_combination (1 / 2 : ℂ) * (hlinY - hlinX)
        · field_simp [hlam4']; linear_combination (1 / 2 : ℂ) * (hlinY + hlinX)
      rw [hxy_sol.1, hxy_sol.2] at hD ⊢
      have hD_sol : t3DenomComplex (2 * (2 + lam) / (lam ^ 2 + 4))
          (2 * (2 - lam) / (lam ^ 2 + 4)) =
          16 * (lam ^ 2 + 12) * (lam ^ 4 + 24 * lam ^ 2 + 16) / (lam ^ 2 + 4) ^ 4 := by
        simp only [t3DenomComplex]; field_simp [hlam4']; ring
      rw [hD_sol] at hD
      have h12 : lam ^ 2 + 12 ≠ 0 := by intro h0; apply hD; rw [h0]; simp
      have h14 : lam ^ 4 + 24 * lam ^ 2 + 16 ≠ 0 := by intro h0; apply hD; rw [h0]; simp
      have htx_diff : (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4),
          2 * (2 - lam) / (lam ^ 2 + 4))).1 -
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4),
          2 * (2 - lam) / (lam ^ 2 + 4))).2 =
          -64 * lam / (lam ^ 4 + 24 * lam ^ 2 + 16) := by
        simp only [t3MapComplex, hD_sol]; field_simp [hlam4', h12, h14]; ring
      have htx_sum : (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4),
          2 * (2 - lam) / (lam ^ 2 + 4))).1 +
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4),
          2 * (2 - lam) / (lam ^ 2 + 4))).2 =
          -16 * (lam ^ 4 + 32 * lam ^ 2 - 16) /
            ((lam ^ 2 + 12) * (lam ^ 4 + 24 * lam ^ 2 + 16)) := by
        simp only [t3MapComplex, hD_sol]; field_simp [hlam4', h12, h14]; ring
      have hP2_X : (affineToWeierstrassCoords lam
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4), 2 * (2 - lam) / (lam ^ 2 + 4))).1
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4), 2 * (2 - lam) / (lam ^ 2 + 4))).2).1 =
          (lam ^ 4 + 24 * lam ^ 2 + 16) / 16 := by
        simp only [affineToWeierstrassCoords, htx_diff]
        field_simp [hlam, h14]; ring
      have hP2_Y : (affineToWeierstrassCoords lam
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4), 2 * (2 - lam) / (lam ^ 2 + 4))).1
          (t3MapComplex (2 * (2 + lam) / (lam ^ 2 + 4), 2 * (2 - lam) / (lam ^ 2 + 4))).2).2 =
          -(lam ^ 6 + 44 * lam ^ 4 + 368 * lam ^ 2 - 192) / 64 := by
        simp only [affineToWeierstrassCoords, htx_diff, htx_sum]
        set d1 := lam ^ 2 + 12
        set d2 := lam ^ 4 + 24 * lam ^ 2 + 16
        have hd1 : d1 ≠ 0 := h12
        have hd2 : d2 ≠ 0 := h14
        have h1 : 2 * lam - 4 * (-64 * lam / d2) = 2 * lam * d1 ^ 2 / d2 := by
          rw [eq_div_iff hd2]
          calc (2 * lam - 4 * (-64 * lam / d2)) * d2
              = 2 * lam * d2 + 256 * lam := by field_simp [hd2]; ring
            _ = 2 * lam * d1 ^ 2 := by dsimp only [d1, d2]; ring
        have h2 : (-64 * lam / d2) ^ 2 = 4096 * lam ^ 2 / d2 ^ 2 := by ring
        change 2 * lam * (2 * lam - 4 * (-64 * lam / d2)) *
            (-16 * (lam ^ 4 + 32 * lam ^ 2 - 16) / (d1 * d2)) / (-64 * lam / d2) ^ 2 =
            -(lam ^ 6 + 44 * lam ^ 4 + 368 * lam ^ 2 - 192) / 64
        rw [h1, h2]
        field_simp [hlam, hd1, hd2]
        dsimp only [d1]
        ring
      change _ = _ ∧ _ = _
      rw [hP2_X, hP2_Y]
      constructor
      · ring
      · ring
    · exfalso
      have hlinY : (lam ^ 2 + 4) * (x + y) = -8 := by
        simp only [P1, affineToWeierstrassCoords] at hY
        have hsq : 16 * lam ^ 2 = (lam ^ 2 + 4) ^ 2 * (x - y) ^ 2 := by
          linear_combination (4 * lam + (lam ^ 2 + 4) * (x - y)) * hlinX
        have h1 : 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) =
            -(2 * lam ^ 2 - 8) * (x - y) ^ 2 := by
          field_simp [hd] at hY; linear_combination hY
        have hfac : (4 * lam ^ 2) * ((lam ^ 2 - 4) * ((lam ^ 2 + 4) * (x + y) + 8)) = 0 := by
          linear_combination (lam ^ 2 + 4) ^ 2 * h1 + (2 * lam ^ 2 - 8) * hsq -
            8 * lam * (lam ^ 2 + 4) * (x + y) * hlinX
        have hfac' : (lam ^ 2 - 4) * ((lam ^ 2 + 4) * (x + y) + 8) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam))
        exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hfac').resolve_left hlam4)
      have hlam4' : lam ^ 2 + 4 ≠ 0 := by
        intro h0; apply hlam; linear_combination (1 / 4 : ℂ) * (hlinX + (x - y) * h0)
      have hnum : x + y + x ^ 2 + y ^ 2 = 0 := by
        have hx1 : x = (-4 + 2 * lam) / (lam ^ 2 + 4) := by
          field_simp [hlam4']; linear_combination (1 / 2 : ℂ) * (hlinY - hlinX)
        have hy1 : y = (-4 - 2 * lam) / (lam ^ 2 + 4) := by
          field_simp [hlam4']; linear_combination (1 / 2 : ℂ) * (hlinY + hlinX)
        rw [hx1, hy1]; field_simp [hlam4']; ring
      apply hxy'
      simp only [t3MapComplex, hnum, zero_div, zero_mul, neg_zero]
  · erw [WeierstrassCurve.Affine.Point.add_of_X_ne hX, WeierstrassCurve.Affine.Point.some.injEq]
    simp only [octaWeierstrass, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.slope_of_X_ne hX, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, zero_mul, sub_neg_eq_add]
    have hXsub : P1.1 + (lam ^ 2 + 4) ≠ 0 := by
      intro h0; apply hX; linear_combination h0
    rw [cubicV_def] at hV
    set D := t3DenomComplex x y
    set N := x + y + x ^ 2 + y ^ 2
    set K := (x + y) * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2) - 2 * x * y
    set M := (x - y) ^ 2 * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2) - 2 * x * y * (x + y)
    have hdx' : (t3MapComplex (x, y)).1 - (t3MapComplex (x, y)).2 =
        -(N * (x - y) * K) / D := by
      simp only [t3MapComplex, D, N, K]; ring
    have hsx' : (t3MapComplex (x, y)).1 + (t3MapComplex (x, y)).2 = -(N * M) / D := by
      simp only [t3MapComplex, D, N, M]; ring
    have hN : N ≠ 0 := by
      intro h0; apply hd'; rw [hdx', h0]; simp
    have hK : K ≠ 0 := by
      intro h0; apply hd'; rw [hdx', h0]; simp
    have hP2_1 : P2.1 = 4 * lam * D / (N * (x - y) * K) := by
      simp only [P2, affineToWeierstrassCoords, hdx']; field_simp [hD, hd, hN, hK]
    have hP2_2 : P2.2 =
        -2 * lam * (2 * lam * D + 4 * N * (x - y) * K) * M / (N * (x - y) ^ 2 * K ^ 2) := by
      simp only [P2, affineToWeierstrassCoords, hdx', hsx']; field_simp [hD, hd, hN, hK]; ring
    set den := -4 * lam + (lam ^ 2 + 4) * (x - y)
    have hden_ne : den ≠ 0 := by
      intro h0; apply hXsub
      simp only [P1, affineToWeierstrassCoords]
      field_simp [hd]; linear_combination h0
    set numY := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) - (2 * lam ^ 2 - 8) * (x - y) ^ 2
    have hsl_eq : (P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4)) =
        numY / ((x - y) * den) := by
      simp only [P1, affineToWeierstrassCoords, den, numY]
      field_simp [hd, hden_ne]
    have hP1_1 : P1.1 = -4 * lam / (x - y) := rfl
    have hV_sub : x ^ 3 - y ^ 3 - x ^ 2 * y + x * y ^ 2 - x + y - lam * x * y = 0 := by
      linear_combination hV
    have hX_poly := hX_poly_ident hV_sub
    have hY_poly := hY_poly_ident hV_sub
    have hX_goal : 4 * lam * D / (N * (x - y) * K) =
        (numY / ((x - y) * den)) ^ 2 + 0 - (lam ^ 2 + 8) - (-4 * lam / (x - y)) + (lam ^ 2 + 4) :=
      addX_rat_reduce hd hN hK hden_ne hX_poly
    have hY_goal : -2 * lam * (2 * lam * D + 4 * N * (x - y) * K) * M / (N * (x - y) ^ 2 * K ^ 2) =
        -(numY / ((x - y) * den) * (4 * lam * D / (N * (x - y) * K) + (lam ^ 2 + 4)) +
          (2 * lam ^ 2 - 8)) :=
      addY_rat_reduce hd hN hK hden_ne hY_poly
    change P2.1 = _ ∧ P2.2 = _
    constructor
    · rw [hsl_eq, hP1_1, hP2_1]; exact hX_goal
    · have hsecant : (P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4)) * (P2.1 - P1.1) +
          P1.2 = (P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4)) *
            (P2.1 + (lam ^ 2 + 4)) + (2 * lam ^ 2 - 8) := by
        simpa only [sub_neg_eq_add] using
          secant_y_recenter (X2 := -(lam ^ 2 + 4)) (Y2 := 2 * lam ^ 2 - 8) (X3 := P2.1)
            (by simpa only [sub_neg_eq_add] using hXsub) rfl
      have hX_rhs : ((P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4))) ^ 2 + 0 -
          (lam ^ 2 + 8) - P1.1 + (lam ^ 2 + 4) = P2.1 := by
        rw [hsl_eq, hP1_1, ← hX_goal, ← hP2_1]
      change P2.2 = -((P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4)) *
        ((((P1.2 - (2 * lam ^ 2 - 8)) / (P1.1 + (lam ^ 2 + 4))) ^ 2 + 0 -
          (lam ^ 2 + 8) - P1.1 + (lam ^ 2 + 4)) - P1.1) + P1.2) - 0 - 0
      rw [hX_rhs, hsecant, hsl_eq, hP2_1, hP2_2]
      simpa only [sub_zero] using hY_goal

/-! ### 3. Complex Uniformization (`2back.tex:199-210`) -/

/-- Complex uniformization `ℂ ⧸ Λ ≃ₜ+ W_λ(ℂ)` and `UnitAddTorus (Fin 2) ≃ₜ+ W_λ(ℂ)`
(`2back.tex:199-210`). -/
theorem exists_octaWeierstrass_uniformization {lam : ℂ}
    (hEll : (octaWeierstrass lam).IsElliptic) :
    ∃ L : PeriodPair,
      Nonempty ((ℂ ⧸ L.lattice.toAddSubgroup) ≃ₜ+ (octaWeierstrass lam).toProjective.Point) ∧
      Nonempty (UnitAddTorus (Fin 2) ≃ₜ+ (octaWeierstrass lam).toProjective.Point) := by
  let _ := hEll
  obtain ⟨L, C, _, hC⟩ := (octaWeierstrass lam).exists_periodPair_variableChange_smul_eq
  have he : (ℂ ⧸ L.lattice.toAddSubgroup) ≃ₜ+ (octaWeierstrass lam).toProjective.Point := by
    rw [← hC]
    exact L.weierstrassPointContinuousAddEquiv.trans
      (WeierstrassCurve.Projective.Point.continuousAddEquivVariableChange
        L.weierstrassCurve C).symm
  exact ⟨L, ⟨he⟩,
    ⟨L.latticeBasis.orbitRelQuotientLatticeEquiv.symm.trans
      (L.lattice.orbitRelQuotientContinuousAddEquiv.trans he)⟩⟩

end Papers.arxiv_2108_07604
