module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.Basic

import Mathlib.NumberTheory.SumFourSquares
import TauCeti.RingTheory.DedekindDomain.PseudoBasis

/-!
# Unary Hermitian Lattices `L_I^r`, Classification, `𝔖_d(1)`, and `g_d(1)`

Rank-one Hermitian lattice models, classification up to isometry over ideal class representatives,
characterization of unimodular lattices represented by `I_m`, and the definitions and general
characterization of `𝔖_d(1)` and `g_d(1)` from Section 1 and Section 2 of Jingbo Liu,
*g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms:

1. **Model unary lattices `L_I^r`**:
   - `Papers.arxiv_2111_10825.unarySpace`, `Papers.arxiv_2111_10825.unaryGen`,
     `Papers.arxiv_2111_10825.modelUnaryLattice`, and
     `Papers.arxiv_2111_10825.bundledModelUnaryLattice`.
   - `Papers.arxiv_2111_10825.isPosDefIntegralLattice_modelUnaryLattice`: positive-definiteness
     and integrality of `L_I^r = I v_I^r` with `h(v_I^r) = r / k` whenever
     `I * conjIdeal I = span {k}` and `r > 0`.
2. **Unimodularity, freeness, and representation of unimodular lattices by `I_m`**:
   - `Papers.arxiv_2111_10825.isUnimodular_modelUnaryLattice_one`: `L_I^1` is unimodular.
   - `Papers.arxiv_2111_10825.isFreeHermitianLattice_modelUnaryLattice_iff`: `L_I^r` is free iff
     `I` is principal.
   - `Papers.arxiv_2111_10825.isRepresentedBy_orthonormal_iff_isPrincipal_of_unimodular`: a
     positive-definite unimodular unary lattice `𝔘 v` (`h(v) = 1 / k`) is represented by some `I_m`
     if and only if `𝔘` is a principal ideal (Introduction, line 144).
3. **Classification of unary lattices up to isometry**:
   - `Papers.arxiv_2111_10825.exists_isIsometric_modelUnaryLattice`: given representatives `𝔘_j`
     of all ideal classes of `𝓞 E` with `𝔘_j * conjIdeal 𝔘_j = span {k_j}`, every
     positive-definite integral unary Hermitian lattice over `𝓞 E` is isometric to `L_{𝔘_j}^r` for
     some `j` and `r > 0` (Introduction, line 141; Section 2, line 197).
   - `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_one_iff` and
     `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_one_four`: `L_1^r → I_m` iff `r`
     is a sum of `m` norms in `𝓞 E` (Section 2, line 184), and `L_1^r → I_4` for every `r > 0` by
     Lagrange's four-square theorem (Section 2, line 199).
4. **The set `𝔖_d(1)` and the `g`-invariant `g_d(1)`**:
   - `Papers.arxiv_2111_10825.IsInUnaryRepSet` (`𝔖_d(1)`),
     `Papers.arxiv_2111_10825.IsUniformUnaryBound`,
     `Papers.arxiv_2111_10825.gInvariantUnary` (`g_d(1)`), and
     `Papers.arxiv_2111_10825.gInvariantUnary_eq_iff`.

## Main declarations

- `Papers.arxiv_2111_10825.unarySpace`, `Papers.arxiv_2111_10825.unaryGen`,
  `Papers.arxiv_2111_10825.modelUnaryLattice`,
  `Papers.arxiv_2111_10825.bundledModelUnaryLattice`
- `Papers.arxiv_2111_10825.isPosDefIntegralLattice_modelUnaryLattice`,
  `Papers.arxiv_2111_10825.isUnimodular_modelUnaryLattice_one`,
  `Papers.arxiv_2111_10825.isFreeHermitianLattice_modelUnaryLattice_iff`,
  `Papers.arxiv_2111_10825.isRepresentedBy_orthonormal_iff_isPrincipal_of_unimodular`
- `Papers.arxiv_2111_10825.exists_isIsometric_modelUnaryLattice`,
  `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_one_iff`,
  `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_one_four`
- `Papers.arxiv_2111_10825.IsInUnaryRepSet`, `Papers.arxiv_2111_10825.IsUniformUnaryBound`,
  `Papers.arxiv_2111_10825.gInvariantUnary`, `Papers.arxiv_2111_10825.gInvariantUnary_eq_iff`

## Source correspondence

- `main.tex` (Sections 1–2, lines 138–210).

## Formalization notes

None.
-/

public section
noncomputable section

open Module Submodule
open scoped NumberField nonZeroDivisors Pointwise Matrix

namespace Papers.arxiv_2111_10825

/-! ### 1. Rank-One Hermitian Space and Model Unary Lattices `L_I^r` -/

section ModelUnaryLattices

/-- Rank-`1` Hermitian space `(E, h_q)` with `h_q(x, y) = q * x * star y` for `q : ℚ`. -/
def unarySpace (d : ℕ) (q : ℚ) : HermitianSpace d (ImagQuadField d) where
  form :=
    { toFun x :=
        { toFun y := (q : ImagQuadField d) * x * star y
          map_add' y₁ y₂ := by simp [mul_add]
          map_smul' c y := by simp only [smul_eq_mul, star_mul', starRingEnd_apply]; ring }
      map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
        change (q : ImagQuadField d) * (x₁ + x₂) * star y =
          (q : ImagQuadField d) * x₁ * star y + (q : ImagQuadField d) * x₂ * star y
        ring
      map_smul' c x := LinearMap.ext fun y ↦ by
        change (q : ImagQuadField d) * (c * x) * star y =
          c * ((q : ImagQuadField d) * x * star y)
        ring }
  hermitian_symm x y := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hq : star (q : ImagQuadField d) = (q : ImagQuadField d) := by
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp
    rw [star_mul', star_mul', star_star, hq]
    ring

/-- Evaluation of `(unarySpace d q).form`. -/
@[simp, grind =]
theorem unarySpace_form_apply (d : ℕ) (q : ℚ) (x y : ImagQuadField d) :
    (unarySpace d q).form x y = (q : ImagQuadField d) * x * star y := by
  rw [unarySpace]
  rfl

/-- Diagonal evaluation `(unarySpace d q).diagRat x = q * N(x)`. -/
@[simp]
theorem unarySpace_diagRat_apply (d : ℕ) (q : ℚ) (x : ImagQuadField d) :
    (unarySpace d q).diagRat x = q * QuadraticAlgebra.norm x := by
  have h : algebraMap ℚ (ImagQuadField d) ((unarySpace d q).diagRat x) =
      algebraMap ℚ (ImagQuadField d) (q * QuadraticAlgebra.norm x) := by
    rw [HermitianSpace.algebraMap_diagRat, unarySpace_form_apply, mul_assoc,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul]
    have hq : algebraMap ℚ (ImagQuadField d) q = (q : ImagQuadField d) := by
      refine QuadraticAlgebra.ext ?_ ?_ <;>
        simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    rw [hq]
  have hre := congr_arg QuadraticAlgebra.re h
  simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre

/-- Canonical basis generator `v = 1 ∈ E` of `unarySpace d q`, satisfying `h_q(v) = q`. -/
def unaryGen (d : ℕ) : ImagQuadField d :=
  1

/-- The model unary `𝓞 E`-lattice `I · v ⊆ E` associated to an integral ideal
`I : Ideal (𝓞 (ImagQuadField d))`, realized as the `𝓞 E`-submodule `↑I` of `ImagQuadField d`. -/
def modelUnaryLattice {d : ℕ} [NeZero d] (I : Ideal (𝓞 (ImagQuadField d))) :
    Submodule (𝓞 (ImagQuadField d)) (ImagQuadField d) :=
  ((I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
    Submodule (𝓞 (ImagQuadField d)) (ImagQuadField d))

/-- Membership in `modelUnaryLattice I`: `x ∈ modelUnaryLattice I` iff `x` is the coercion of an
element of `I`. -/
@[simp, grind =]
theorem mem_modelUnaryLattice_iff {d : ℕ} [NeZero d] {I : Ideal (𝓞 (ImagQuadField d))}
    {x : ImagQuadField d} :
    x ∈ modelUnaryLattice I ↔ ∃ a ∈ I, (a : ImagQuadField d) = x := by
  simp [modelUnaryLattice, ← NumberField.RingOfIntegers.coe_eq_algebraMap]

/-- Pseudo-basis characterization of `modelUnaryLattice I` along `Basis.singleton (Fin 1) E`. -/
theorem isPseudoBasis_modelUnaryLattice {d : ℕ} [NeZero d] (I : Ideal (𝓞 (ImagQuadField d))) :
    Submodule.IsPseudoBasis (Basis.singleton (Fin 1) (ImagQuadField d))
      (fun _ ↦ ((I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
        Submodule (𝓞 (ImagQuadField d)) (ImagQuadField d)))
      (modelUnaryLattice I) := by
  intro x
  rw [modelUnaryLattice]
  simp only [Basis.singleton_repr, Unique.forall_iff]

private lemma rat_div_nat_isIntegral_imp_dvd {k n : ℕ} (hk : 0 < k)
    (hint : IsIntegral ℤ ((n : ℚ) / (k : ℚ))) : k ∣ n := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmQ : (m : ℚ) = (n : ℚ) / (k : ℚ) := by simpa using hm
  have hm0 : 0 ≤ m := by
    have hposQ : (0 : ℚ) ≤ (n : ℚ) / (k : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← hmQ] at hposQ
    exact_mod_cast hposQ
  refine ⟨m.toNat, ?_⟩
  have hmulQ : (n : ℚ) = (k : ℚ) * (m.toNat : ℚ) := by
    have htoNat : (m.toNat : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [htoNat, hmQ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  exact_mod_cast hmulQ

private lemma algebraMap_rat_eq_cast (d : ℕ) (q : ℚ) :
    algebraMap ℚ (ImagQuadField d) q = (q : ImagQuadField d) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
      smul_eq_mul, mul_one]; rfl
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
      smul_eq_mul, mul_zero]; rfl

private lemma isIntegral_rat_of_isIntegral_imagQuad {d : ℕ} [NeZero d] {q : ℚ}
    (hq : IsIntegral ℤ (q : ImagQuadField d)) : IsIntegral ℤ q := by
  rw [← algebraMap_rat_eq_cast d q] at hq
  exact isIntegral_algebraMap_iff.mp hq

/-- For a nonzero ideal `I` with `I * conjIdeal I = Ideal.span {k}` (`k > 0`) and any positive
integer `r > 0`, `modelUnaryLattice I` on `unarySpace d (r / k)` (`L_I^r = I v_I^r` with
`h(v_I^r) = r / k`, Section 1 line 141) is a positive-definite integral Hermitian lattice. -/
theorem isPosDefIntegralLattice_modelUnaryLattice {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    IsPosDefIntegralLattice (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I) where
  isLattice :=
    { toIsLattice := Submodule.IsLattice.of_fg (ImagQuadField d)
        ((FractionalIdeal.coeIdeal_fg (𝓞 (ImagQuadField d))⁰
          (IsFractionRing.injective (𝓞 (ImagQuadField d)) (ImagQuadField d)) I).mpr
            (IsNoetherian.noetherian I))
      span_eq_top := by
        obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        have hxE : (x : ImagQuadField d) ≠ 0 := by simpa using hx0
        rw [eq_top_iff]
        intro y _
        have hmem : (x : ImagQuadField d) ∈ modelUnaryLattice I :=
          mem_modelUnaryLattice_iff.mpr ⟨x, hxI, rfl⟩
        have hy : y = (y * (x : ImagQuadField d)⁻¹) • (x : ImagQuadField d) := by
          simp [smul_eq_mul, inv_mul_cancel_right₀ hxE]
        rw [hy]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hmem) }
  form_isIntegral := by
    intro v w hv hw
    obtain ⟨a, ha, rfl⟩ := mem_modelUnaryLattice_iff.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_modelUnaryLattice_iff.mp hw
    have hab : a * ringConj d b ∈ Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
      rw [← hprod]
      exact Ideal.mul_mem_mul ha (mem_conjIdeal_iff.mpr (by simpa using hb))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hab
    have hcE : (a : ImagQuadField d) * star (b : ImagQuadField d) =
        (k : ImagQuadField d) * (c : ImagQuadField d) := by
      have h1 := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hc
      simpa [← coe_ringConj] using h1
    have hkE : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
    have hval : (unarySpace d ((r : ℚ) / (k : ℚ))).form
        (a : ImagQuadField d) (b : ImagQuadField d) =
        (((r : 𝓞 (ImagQuadField d)) * c : 𝓞 (ImagQuadField d)) : ImagQuadField d) := by
      rw [unarySpace_form_apply, mul_assoc, hcE]
      push_cast
      calc
        ((r : ℚ) : ImagQuadField d) / ((k : ℚ) : ImagQuadField d) *
            (((k : ℚ) : ImagQuadField d) * (c : ImagQuadField d))
          = (((r : ℚ) : ImagQuadField d) / ((k : ℚ) : ImagQuadField d) *
              ((k : ℚ) : ImagQuadField d)) * (c : ImagQuadField d) := by ring
        _ = ((r : ℚ) : ImagQuadField d) * (c : ImagQuadField d) := by rw [div_mul_cancel₀ _ hkE]
        _ = _ := by push_cast; rfl
    rw [hval]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  diag_pos_int := by
    intro v hv hv0
    obtain ⟨a, ha, rfl⟩ := mem_modelUnaryLattice_iff.mp hv
    have hab : a * ringConj d a ∈ Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
      rw [← hprod]
      exact Ideal.mul_mem_mul ha (mem_conjIdeal_iff.mpr (by simpa using ha))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hab
    have hnorm_pos : 0 < QuadraticAlgebra.norm (a : ImagQuadField d) :=
      norm_imagQuad_pos_of_ne_zero hv0
    obtain ⟨n_norm, hn_norm⟩ := exists_nat_norm_eq_of_isIntegral a.isIntegral_coe
    have hc_eq : (n_norm : 𝓞 (ImagQuadField d)) = (k : 𝓞 (ImagQuadField d)) * c := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← hc, mul_ringConj_eq_norm, hn_norm]
      push_cast
      rfl
    have h_eqE : (c : ImagQuadField d) = (((n_norm : ℚ) / (k : ℚ) : ℚ) : ImagQuadField d) := by
      have hkE : (k : ImagQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      apply mul_left_cancel₀ hkE
      have hce := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hc_eq
      push_cast at hce ⊢
      rw [← hce, mul_div_cancel₀ _ hkE]
    have hc_int : IsIntegral ℤ (c : ImagQuadField d) := c.isIntegral_coe
    rw [h_eqE] at hc_int
    have hdvd : k ∣ n_norm :=
      rat_div_nat_isIntegral_imp_dvd hk (isIntegral_rat_of_isIntegral_imagQuad hc_int)
    obtain ⟨q_nat, hq_nat⟩ := hdvd
    have hq_pos : 0 < q_nat := by
      have hn_pos : 0 < n_norm := by rw [hn_norm] at hnorm_pos; exact_mod_cast hnorm_pos
      rcases Nat.eq_zero_or_pos q_nat with rfl | hpos
      · simp at hq_nat; omega
      · exact hpos
    refine ⟨r * q_nat, Nat.mul_pos hr hq_pos, ?_⟩
    rw [unarySpace_diagRat_apply, hn_norm, hq_nat]
    push_cast
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hkQ]

/-- Bundled unary lattice `L_I^r` for a nonzero ideal `I` with `I * conjIdeal I = Ideal.span {k}`
and `r > 0`. -/
def bundledModelUnaryLattice {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    BundledUnaryLattice d where
  space := ImagQuadField d
  hermitian := unarySpace d ((r : ℚ) / (k : ℚ))
  lattice := modelUnaryLattice I
  isPosDefIntegral := isPosDefIntegralLattice_modelUnaryLattice hI hk hr hprod
  finrank_eq_one := Module.finrank_self (ImagQuadField d)

/-- Definitional unfolding of `bundledModelUnaryLattice`. -/
theorem bundledModelUnaryLattice_def {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    bundledModelUnaryLattice hI hk hr hprod =
      { space := ImagQuadField d
        hermitian := unarySpace d ((r : ℚ) / (k : ℚ))
        lattice := modelUnaryLattice I
        isPosDefIntegral := isPosDefIntegralLattice_modelUnaryLattice hI hk hr hprod
        finrank_eq_one := Module.finrank_self (ImagQuadField d) } := by
  rfl

/-- Representation of `bundledModelUnaryLattice` by `I_m` reduces to representation of
`modelUnaryLattice I` on `unarySpace d (r / k)`. -/
theorem isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    IsRepresentedBy (bundledModelUnaryLattice hI hk hr hprod).hermitian
        (bundledModelUnaryLattice hI hk hr hprod).lattice
        (orthonormalSpace d m) (orthonormalLattice d m) ↔
      IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I)
        (orthonormalSpace d m) (orthonormalLattice d m) := by
  rfl

/-! ### 2. Unimodularity, Freeness, and Representations of Unimodular Lattices by `I_m` -/

/-- At `r = 1`, `L_I^1 = modelUnaryLattice I` on `unarySpace d (1 / k)` is unimodular (Section 1
line 140). -/
theorem isUnimodular_modelUnaryLattice_one {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k : ℕ} (hk : 0 < k)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I) := by
  have hlat := isPosDefIntegralLattice_modelUnaryLattice hI hk Nat.one_pos hprod
  rw [Nat.cast_one] at hlat
  rw [isUnimodular_iff]
  have hkE : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · rw [← FractionalIdeal.coeToSubmodule_inj, coe_scaleIdeal_of_fg _ hlat.isLattice.fg,
      FractionalIdeal.coeToSubmodule_one]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_one]
      exact ⟨⟨(unarySpace d (1 / (k : ℚ))).form v w, hlat.form_isIntegral hv hw⟩, rfl⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      let S := Submodule.span (𝓞 (ImagQuadField d))
        {x : ImagQuadField d | ∃ v ∈ modelUnaryLattice I, ∃ w ∈ modelUnaryLattice I,
          (unarySpace d (1 / (k : ℚ))).form v w = x}
      have hmul_mem : ∀ z ∈ I * conjIdeal I,
          ((z : ImagQuadField d) / (k : ImagQuadField d)) ∈ S := by
        intro z hz
        refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
        · have hb' : ringConj d b ∈ I := mem_conjIdeal_iff.mp hb
          refine Submodule.subset_span ⟨(a : ImagQuadField d),
            mem_modelUnaryLattice_iff.mpr ⟨a, ha, rfl⟩,
            (ringConj d b : ImagQuadField d),
            mem_modelUnaryLattice_iff.mpr ⟨ringConj d b, hb', rfl⟩, ?_⟩
          rw [unarySpace_form_apply, coe_ringConj, star_star]
          push_cast
          ring
        · push_cast
          rw [add_div]
          exact S.add_mem hx hy
      have hk_mem : (k : 𝓞 (ImagQuadField d)) ∈ I * conjIdeal I := by
        rw [hprod]; exact Ideal.mem_span_singleton_self _
      have h1 := hmul_mem (k : 𝓞 (ImagQuadField d)) hk_mem
      have hdiv1 :
          (((k : 𝓞 (ImagQuadField d)) : ImagQuadField d) / (k : ImagQuadField d)) = 1 := by
        push_cast
        exact div_self (Nat.cast_ne_zero.mpr hk.ne')
      rwa [hdiv1] at h1
  · let b := Basis.singleton (Fin 1) (ImagQuadField d)
    let 𝒜 : Fin 1 → FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) := fun _ ↦ ↑I
    rw [volumeIdeal_eq_prod_of_isPseudoBasis _ hlat.isLattice.fg b 𝒜
      (isPseudoBasis_modelUnaryLattice I)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, 𝒜,
      conjFractionalIdeal_coeIdeal]
    rw [← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_span_singleton]
    have hdet : (gramMatrix (unarySpace d (1 / (k : ℚ))) b).det =
        (1 / (k : ℚ) : ImagQuadField d) := by
      rw [Matrix.det_unique, gramMatrix_apply]
      simp [b, unarySpace_form_apply]
    rw [hdet, ← map_mul]
    have hmul1 : (((k : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
        (1 / (k : ℚ) : ImagQuadField d)) = 1 := by
      push_cast
      exact mul_one_div_cancel hkE
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hmul1, map_one]

/-- For a nonzero ideal `I`, `modelUnaryLattice I` is a free Hermitian lattice over `𝓞 E` if and
only if `I` is a principal ideal (Section 1 line 140; Section 2 line 183). -/
theorem isFreeHermitianLattice_modelUnaryLattice_iff {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) :
    IsFreeHermitianLattice (modelUnaryLattice I) ↔ I.IsPrincipal := by
  obtain ⟨k, ⟨hk, hprod⟩, -⟩ := exists_unique_pos_nat_mul_conjIdeal hI
  have hlat := (isPosDefIntegralLattice_modelUnaryLattice hI hk Nat.one_pos hprod).isLattice
  let b := Basis.singleton (Fin 1) (ImagQuadField d)
  have hdet : (modelUnaryLattice I).det b =
      (I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) := by
    rw [(isPseudoBasis_modelUnaryLattice I).det_eq_prod hlat.fg]
    simp
  rw [isFreeHermitianLattice_iff, Submodule.IsLattice.isFreeFullLattice_iff_isPrincipal_det hlat b,
    hdet]
  exact IsFractionRing.coeSubmodule_isPrincipal (R := 𝓞 (ImagQuadField d))
    (K := ImagQuadField d) (I := I)

/-- Introduction theorem (line 144): for a nonzero ideal `I` with
`I * conjIdeal I = Ideal.span {k}`, the positive-definite unimodular unary Hermitian lattice
`L_I^1 = modelUnaryLattice I` on `unarySpace d (1 / k)` is represented by `I_m` for some `m` if and
only if `I` is a principal ideal (in which case it is already represented by `I_1`). -/
theorem isRepresentedBy_orthonormal_iff_isPrincipal_of_unimodular {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k : ℕ} (hk : 0 < k)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    (∃ m : ℕ, IsRepresentedBy (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I)
      (orthonormalSpace d m) (orthonormalLattice d m)) ↔ I.IsPrincipal := by
  have hkE : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · rintro ⟨m, hrep⟩
    obtain ⟨σ⟩ := isRepresentedBy_iff _ _ _ _ |>.mp hrep
    have hk_in_prod : (k : 𝓞 (ImagQuadField d)) ∈ I * conjIdeal I := by
      rw [hprod]; exact Ideal.mem_span_singleton_self _
    have hk_in_I : (k : 𝓞 (ImagQuadField d)) ∈ I := by
      have hk_comm : (k : 𝓞 (ImagQuadField d)) ∈ conjIdeal I * I := by
        rwa [mul_comm]
      exact (@Ideal.mul_le_right _ _ (conjIdeal I) I) hk_comm
    let k_elem : 𝓞 (ImagQuadField d) := k
    have hk_elem_coe : (k_elem : ImagQuadField d) = (k : ImagQuadField d) := by
      simp [k_elem]
    have hk_lat : (k_elem : ImagQuadField d) ∈ modelUnaryLattice I :=
      mem_modelUnaryLattice_iff.mpr ⟨k_elem, hk_in_I, rfl⟩
    let y : Fin m → ImagQuadField d := (σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩).1
    have hy_mem : y ∈ orthonormalLattice d m :=
      (σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩).2
    choose c hc using fun i : Fin m ↦
      show ∃ c : 𝓞 (ImagQuadField d), (c : ImagQuadField d) = y i from
        ⟨⟨y i, mem_orthonormalLattice_iff.mp hy_mem i⟩, rfl⟩
    have hci_conj_mem : ∀ i : Fin m, ringConj d (c i) ∈ I := fun i ↦ by
      have hmul_int : ∀ a ∈ I, ∃ z : 𝓞 (ImagQuadField d),
          (a : ImagQuadField d) * (c i : ImagQuadField d) =
            (k_elem : ImagQuadField d) * (z : ImagQuadField d) := fun a ha ↦ by
        have ha_lat : (a : ImagQuadField d) ∈ modelUnaryLattice I :=
          mem_modelUnaryLattice_iff.mpr ⟨a, ha, rfl⟩
        have hlin : k_elem • σ.toLinearMap ⟨(a : ImagQuadField d), ha_lat⟩ =
            a • σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩ := by
          rw [← map_smul, ← map_smul]
          congr 1
          apply Subtype.ext
          change k_elem • (a : ImagQuadField d) = a • (k_elem : ImagQuadField d)
          rw [← algebraMap_smul (ImagQuadField d) k_elem,
            ← algebraMap_smul (ImagQuadField d) a, smul_eq_mul, smul_eq_mul, mul_comm]
        have hi := congr_fun (congr_arg Subtype.val hlin) i
        simp only [SetLike.val_smul, Pi.smul_apply] at hi
        rw [← algebraMap_smul (ImagQuadField d) k_elem,
          ← algebraMap_smul (ImagQuadField d) a, smul_eq_mul, smul_eq_mul,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap] at hi
        have hi' : (k_elem : ImagQuadField d) *
            (σ.toLinearMap ⟨(a : ImagQuadField d), ha_lat⟩).1 i =
            (a : ImagQuadField d) * y i := hi
        rw [← hc i] at hi'
        exact ⟨⟨(σ.toLinearMap ⟨(a : ImagQuadField d), ha_lat⟩).1 i,
          mem_orthonormalLattice_iff.mp (σ.toLinearMap _).2 i⟩, hi'.symm⟩
      have hmem_mul : ∀ x ∈ I * conjIdeal I,
          x * c i ∈ Ideal.span {k_elem} * conjIdeal I := fun x hx ↦ by
        refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
          (fun u v hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
        obtain ⟨z, hz⟩ := hmul_int a ha
        have hac : a * c i = k_elem * z :=
          NumberField.RingOfIntegers.coe_injective (by simpa using hz)
        rw [mul_right_comm a b (c i), hac, mul_assoc]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
          (Ideal.mul_mem_left _ z hb)
      have hkci := hmem_mul k_elem hk_in_prod
      obtain ⟨w, hw, hkw⟩ := Submodule.mem_span_singleton_mul.mp hkci
      have hk0 : k_elem ≠ 0 := by
        intro h0
        apply hkE
        have h1 := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) h0
        simpa [hk_elem_coe] using h1
      have hci_eq : c i = w := mul_left_cancel₀ hk0 hkw.symm
      rw [hci_eq] at *
      exact mem_conjIdeal_iff.mp hw
    choose n hn using fun i : Fin m ↦ exists_nat_norm_eq_of_isIntegral (c i).isIntegral_coe
    have hdvd_n : ∀ i : Fin m, k ∣ n i := fun i ↦ by
      have hprod_mem : ringConj d (c i) * ringConj d (ringConj d (c i)) ∈
          Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
        rw [← hprod]
        exact Ideal.mul_mem_mul (hci_conj_mem i)
          (mem_conjIdeal_iff.mpr (by simpa using hci_conj_mem i))
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hprod_mem
      have hnorm_ci : QuadraticAlgebra.norm ((ringConj d (c i) : 𝓞 (ImagQuadField d)) :
          ImagQuadField d) = (n i : ℚ) := by
        rw [coe_ringConj, QuadraticAlgebra.norm_star, hn i]
      have hqE : ((n i : ℚ) : ImagQuadField d) =
          ((k : ℚ) : ImagQuadField d) * (q : ImagQuadField d) := by
        have h1 := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hq
        rw [mul_ringConj_eq_norm, hnorm_ci] at h1
        simpa using h1
      have hq_rat : (q : ImagQuadField d) = (((n i : ℚ) / (k : ℚ) : ℚ) : ImagQuadField d) := by
        apply mul_left_cancel₀ hkE
        have hmul_div : ((k : ℚ) : ImagQuadField d) *
            (((n i : ℚ) / (k : ℚ) : ℚ) : ImagQuadField d) = ((n i : ℚ) : ImagQuadField d) := by
          rw [← algebraMap_rat_eq_cast d (k : ℚ), ← algebraMap_rat_eq_cast d ((n i : ℚ) / (k : ℚ)),
            ← algebraMap_rat_eq_cast d (n i : ℚ), ← map_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
        rw [hmul_div, hqE]
      have hq_int : IsIntegral ℤ (q : ImagQuadField d) := q.isIntegral_coe
      rw [hq_rat] at hq_int
      exact rat_div_nat_isIntegral_imp_dvd hk (isIntegral_rat_of_isIntegral_imagQuad hq_int)
    have hsum_n : ∑ i : Fin m, n i = k := by
      have hform := σ.map_form ⟨(k_elem : ImagQuadField d), hk_lat⟩
        ⟨(k_elem : ImagQuadField d), hk_lat⟩
      have hdiag_lhs : (unarySpace d (1 / (k : ℚ))).diagRat (k_elem : ImagQuadField d) =
          (k : ℚ) := by
        rw [hk_elem_coe, unarySpace_diagRat_apply]
        have hnorm_k : QuadraticAlgebra.norm (k : ImagQuadField d) = (k : ℚ) ^ 2 := by
          rw [QuadraticAlgebra.norm_def]; simp [pow_two]
        rw [hnorm_k]
        have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        field_simp [hkQ]
      have hdiag_rhs : (orthonormalSpace d m).diagRat y = ∑ i : Fin m, (n i : ℚ) := by
        rw [orthonormalSpace_diagRat_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hc i, hn i]
      have heqE : algebraMap ℚ (ImagQuadField d)
            ((unarySpace d (1 / (k : ℚ))).diagRat (k_elem : ImagQuadField d)) =
          algebraMap ℚ (ImagQuadField d) ((orthonormalSpace d m).diagRat y) := by
        rw [HermitianSpace.algebraMap_diagRat, HermitianSpace.algebraMap_diagRat]
        exact hform
      have heqQ : (unarySpace d (1 / (k : ℚ))).diagRat (k_elem : ImagQuadField d) =
          (orthonormalSpace d m).diagRat y := by
        have hre := congr_arg QuadraticAlgebra.re heqE
        simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre
      rw [hdiag_lhs, hdiag_rhs] at heqQ
      exact_mod_cast heqQ.symm
    choose q hq using hdvd_n
    have hsum_q : ∑ i : Fin m, q i = 1 := by
      have hmul : k * ∑ i : Fin m, q i = k * 1 := by
        rw [Finset.mul_sum, mul_one]
        conv_rhs => rw [← hsum_n]
        exact Finset.sum_congr rfl fun i _ ↦ (hq i).symm
      exact Nat.eq_of_mul_eq_mul_left hk hmul
    have hex_i : ∃ i₀ : Fin m, q i₀ = 1 := by
      by_contra! hall
      have h0 : ∀ i : Fin m, q i = 0 := fun i ↦ by
        have hle : q i ≤ 1 := by
          rw [← hsum_q]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hne : q i ≠ 1 := hall i
        omega
      simp [h0] at hsum_q
    obtain ⟨i₀, hi₀⟩ := hex_i
    let α : 𝓞 (ImagQuadField d) := ringConj d (c i₀)
    have hα_mem : α ∈ I := hci_conj_mem i₀
    have hnorm_α : α * ringConj d α = (k : 𝓞 (ImagQuadField d)) := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, mul_ringConj_eq_norm,
        show (α : ImagQuadField d) = star (c i₀ : ImagQuadField d) from coe_ringConj d (c i₀),
        QuadraticAlgebra.norm_star, hn i₀, hq i₀, hi₀, mul_one]
      push_cast
      rfl
    have hspan_le : Ideal.span {α} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
    have hconj_le : Ideal.span {ringConj d α} ≤ conjIdeal I := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_conjIdeal_iff,
        ringConj_apply_self]
      exact hα_mem
    have hprod_alpha : Ideal.span {α} * Ideal.span {ringConj d α} = I * conjIdeal I := by
      rw [Ideal.span_singleton_mul_span_singleton, hnorm_α, hprod]
    have hmid : Ideal.span {α} * conjIdeal I = I * conjIdeal I :=
      le_antisymm (Ideal.mul_mono_left hspan_le)
        (hprod_alpha ▸ Ideal.mul_mono_right hconj_le)
    have hconj_ne : conjIdeal I ≠ ⊥ := by
      intro hbot
      have : I * conjIdeal I = ⊥ := by simp [hbot]
      rw [hprod] at this
      have hk0 : (k : 𝓞 (ImagQuadField d)) = 0 :=
        Ideal.span_singleton_eq_bot.mp this
      exact hkE (by simpa using congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hk0)
    have hfrac_eq :
        ((Ideal.span {α} : Ideal (𝓞 (ImagQuadField d))) :
          FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) *
          (conjIdeal I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) =
        (I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) *
          (conjIdeal I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, hmid]
    have hI_eq : I = Ideal.span {α} :=
      (FractionalIdeal.coeIdeal_injective
        (mul_right_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hconj_ne) hfrac_eq)).symm
    exact ⟨⟨α, hI_eq⟩⟩
  · rintro ⟨⟨α, rfl⟩⟩
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hI (Ideal.span_singleton_eq_bot.mpr rfl)
    have hαE : (α : ImagQuadField d) ≠ 0 := by simpa using hα0
    have hconj_span : conjIdeal (Ideal.span {α}) = Ideal.span {ringConj d α} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (mem_conjIdeal_iff.mp hx)
        exact Ideal.mem_span_singleton.mpr ⟨ringConj d c, by
          have h := congr_arg (ringConj d) hc
          simpa [map_mul] using h⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_conjIdeal_iff,
          ringConj_apply_self]
        exact Ideal.mem_span_singleton_self α
    rw [hconj_span, Ideal.span_singleton_mul_span_singleton] at hprod
    obtain ⟨n_α, hn_α⟩ := exists_nat_norm_eq_of_isIntegral α.isIntegral_coe
    have hn_pos : 0 < n_α := by
      have hpos := norm_imagQuad_pos_of_ne_zero hαE
      rw [hn_α] at hpos
      exact_mod_cast hpos
    have hprod_n : Ideal.span {(n_α : 𝓞 (ImagQuadField d))} =
        Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
      rw [← hprod]
      congr 1
      ext z
      suffices α * ringConj d α = (n_α : 𝓞 (ImagQuadField d)) by simp [this]
      apply NumberField.RingOfIntegers.coe_injective
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, mul_ringConj_eq_norm, hn_α]
      push_cast; rfl
    have hfrac_span :
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((n_α : ℚ) : ImagQuadField d) =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((k : ℚ) : ImagQuadField d) := by
      have hcoe := congr_arg
        (fun J : Ideal (𝓞 (ImagQuadField d)) ↦
          (J : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d))) hprod_n
      simpa [FractionalIdeal.coeIdeal_span_singleton] using hcoe
    have hn_eq_k : (n_α : ℚ) = (k : ℚ) :=
      (spanSingleton_rat_eq_iff_of_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hk)).mp
        hfrac_span
    refine ⟨1, (isRepresentedBy_iff _ _ _ _).mpr ⟨?_⟩⟩
    let f : ImagQuadField d →ₗ[𝓞 (ImagQuadField d)] (Fin 1 → ImagQuadField d) :=
      { toFun x := fun _ ↦ x * (α : ImagQuadField d)⁻¹
        map_add' x y := funext fun _ ↦ add_mul _ _ _
        map_smul' c x := funext fun _ ↦ by
          simp [← algebraMap_smul (ImagQuadField d), smul_eq_mul, mul_assoc] }
    have hf_mem : ∀ x ∈ modelUnaryLattice (Ideal.span {α}), f x ∈ orthonormalLattice d 1 := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_modelUnaryLattice_iff.mp hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [mem_orthonormalLattice_iff]
      intro _
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hcancel : ((α * c : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
          (α : ImagQuadField d)⁻¹ = (c : ImagQuadField d) := by
        push_cast
        rw [mul_comm (α : ImagQuadField d), mul_assoc, mul_inv_cancel₀ hαE, mul_one]
      rw [hcancel]
      exact c.isIntegral_coe
    exact
      { toLinearMap := f.restrict hf_mem
        injective := fun x y hxy ↦ Subtype.ext <| by
          have h0 := congr_fun (congr_arg Subtype.val hxy) 0
          dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h0
          exact mul_right_cancel₀ (inv_ne_zero hαE) h0
        map_form := fun x y ↦ by
          rw [unarySpace_form_apply, orthonormalSpace_form_apply, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton]
          dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
          have hinv_norm : (α : ImagQuadField d)⁻¹ * star ((α : ImagQuadField d)⁻¹) =
              ((1 / (k : ℚ) : ℚ) : ImagQuadField d) := by
            have hmul : ((α : ImagQuadField d) * star (α : ImagQuadField d)) *
                ((α : ImagQuadField d)⁻¹ * star ((α : ImagQuadField d)⁻¹)) = 1 := by
              rw [star_inv₀]
              have hstar_ne : star (α : ImagQuadField d) ≠ 0 := by simpa using hαE
              calc
                (α : ImagQuadField d) * star (α : ImagQuadField d) *
                    ((α : ImagQuadField d)⁻¹ * (star (α : ImagQuadField d))⁻¹)
                  = ((α : ImagQuadField d) * (α : ImagQuadField d)⁻¹) *
                      (star (α : ImagQuadField d) * (star (α : ImagQuadField d))⁻¹) := by ring
                _ = 1 := by rw [mul_inv_cancel₀ hαE, mul_inv_cancel₀ hstar_ne, mul_one]
            have hnorm_k : (α : ImagQuadField d) * star (α : ImagQuadField d) =
                ((k : ℚ) : ImagQuadField d) := by
              rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hn_α, hn_eq_k]
              exact algebraMap_rat_eq_cast d (k : ℚ)
            rw [hnorm_k] at hmul
            have hk_one : ((k : ℚ) : ImagQuadField d) *
                ((1 / (k : ℚ) : ℚ) : ImagQuadField d) = 1 := by
              push_cast
              exact mul_one_div_cancel hkE
            exact mul_left_cancel₀ hkE (hmul.trans hk_one.symm)
          rw [star_mul']
          calc
            ((1 / (k : ℚ) : ℚ) : ImagQuadField d) * x.1 * star y.1
              = x.1 * star y.1 * ((α : ImagQuadField d)⁻¹ * star ((α : ImagQuadField d)⁻¹)) := by
                rw [hinv_norm]; ring
            _ = x.1 * (α : ImagQuadField d)⁻¹ * (star y.1 * star ((α : ImagQuadField d)⁻¹)) := by
                ring }

/-! ### 3. Classification of Unary Lattices up to Isometry -/

/-- Classification of positive-definite integral unary Hermitian lattices up to isometry (Section 1
line 141; Section 2 line 197): if `𝔘 : ι → Ideal (𝓞 E)` is a family of nonzero integral ideals
whose classes exhaust `ClassGroup (𝓞 E)` with `𝔘 j * conjIdeal (𝔘 j) = Ideal.span {k j}`
(`k j > 0`), then every positive-definite integral unary Hermitian lattice `Λ` over `𝓞 E` is
isometric to `L_{𝔘 j}^r = modelUnaryLattice (𝔘 j)` on `unarySpace d (r / k j)` for some `j : ι`
and `r > 0`. -/
theorem exists_isIsometric_modelUnaryLattice {d : ℕ} [NeZero d] {ι : Type*}
    (𝔘 : ι → Ideal (𝓞 (ImagQuadField d))) (h𝔘_ne : ∀ j, 𝔘 j ≠ ⊥)
    (k : ι → ℕ) (hk : ∀ j, 0 < k j)
    (hprod : ∀ j, 𝔘 j * conjIdeal (𝔘 j) = Ideal.span {(k j : 𝓞 (ImagQuadField d))})
    (hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : ι, ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c)
    (Λ : BundledUnaryLattice d) :
    ∃ (j : ι) (r : ℕ), 0 < r ∧
      IsIsometric Λ.hermitian Λ.lattice
        (unarySpace d ((r : ℚ) / (k j : ℚ))) (modelUnaryLattice (𝔘 j)) := by
  obtain ⟨b, J, hJ_ne, hP⟩ := Submodule.exists_pseudoBasis (ι := Fin 1) (K := ImagQuadField d)
    Λ.lattice Λ.isPosDefIntegral.isLattice.fg Λ.isPosDefIntegral.isLattice.span_eq_top
    (by simp [Λ.finrank_eq_one])
  let I₀ : Ideal (𝓞 (ImagQuadField d)) := J 0
  have hI₀_ne : I₀ ≠ ⊥ := hJ_ne 0
  let v₀ : Λ.space := b 0
  have hv₀_ne : v₀ ≠ 0 := b.ne_zero 0
  obtain ⟨j, hj_cls⟩ := hcover
    (ClassGroup.mk0 ⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr hI₀_ne⟩)
  obtain ⟨t, ht0, ht_eq⟩ :=
    (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring (K := ImagQuadField d)).mp hj_cls.symm
  let w : Λ.space := t⁻¹ • v₀
  have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero ht0) hv₀_ne
  have hmem_Λ : ∀ x : Λ.space, x ∈ Λ.lattice ↔ ∃ a ∈ 𝔘 j, (a : ImagQuadField d) • w = x := by
    intro x
    rw [hP x, Unique.forall_iff, Fin.default_eq_zero]
    constructor
    · intro hx
      obtain ⟨c, hc, hce⟩ := (IsLocalization.mem_coeSubmodule _ _).mp hx
      have hmem_u : t * (c : ImagQuadField d) ∈
          (𝔘 j : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) := by
        rw [← ht_eq]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ t)
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨c, hc, rfl⟩)
      obtain ⟨a, ha, hae⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem_u
      refine ⟨a, ha, ?_⟩
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hae hce
      have hsmul : (a : ImagQuadField d) • w = (b.repr x 0) • v₀ := by
        dsimp only [w]
        rw [smul_smul, hae, mul_right_comm t (c : ImagQuadField d) t⁻¹, mul_inv_cancel₀ ht0,
          one_mul, hce]
      have hrepr := b.sum_repr x
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrepr
      exact hsmul.trans hrepr
    · rintro ⟨a, ha, rfl⟩
      have ha_mem : (a : ImagQuadField d) ∈
          (𝔘 j : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :=
        (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩
      rw [← ht_eq] at ha_mem
      obtain ⟨y, hy, hty⟩ := FractionalIdeal.mem_singleton_mul.mp ha_mem
      obtain ⟨c, hc, hcy⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      have hrepr_w : b.repr ((a : ImagQuadField d) • w) 0 = (a : ImagQuadField d) * t⁻¹ := by
        dsimp only [w]
        rw [smul_smul, map_smul, Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same]
      rw [hrepr_w]
      have hay : (a : ImagQuadField d) * t⁻¹ = y := by
        apply mul_left_cancel₀ ht0
        rw [← hty, mul_left_comm, mul_inv_cancel₀ ht0, mul_one]
      rw [hay]
      exact (IsLocalization.mem_coeSubmodule _ _).mpr ⟨c, hc, hcy⟩
  have hhw_pos : 0 < Λ.hermitian.diagRat w :=
    Λ.isPosDefIntegral.diagRat_pos_of_ne_zero hw_ne
  have hkhw_int : IsIntegral ℤ (((k j : ℚ) * Λ.hermitian.diagRat w : ℚ) : ImagQuadField d) := by
    have hk_mem_prod : (k j : 𝓞 (ImagQuadField d)) ∈ 𝔘 j * conjIdeal (𝔘 j) := by
      rw [hprod j]; exact Ideal.mem_span_singleton_self _
    have hmul_int : ∀ z ∈ 𝔘 j * conjIdeal (𝔘 j),
        IsIntegral ℤ ((z : ImagQuadField d) * (Λ.hermitian.diagRat w : ImagQuadField d)) := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun a ha c hc ↦ ?_)
        (fun x y hx hy ↦ by push_cast; rw [add_mul]; exact hx.add hy)
      have hc' : ringConj d c ∈ 𝔘 j := mem_conjIdeal_iff.mp hc
      have haw : (a : ImagQuadField d) • w ∈ Λ.lattice := (hmem_Λ _).mpr ⟨a, ha, rfl⟩
      have hcw : (ringConj d c : ImagQuadField d) • w ∈ Λ.lattice :=
        (hmem_Λ _).mpr ⟨ringConj d c, hc', rfl⟩
      have hint := Λ.isPosDefIntegral.form_isIntegral haw hcw
      rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
        coe_ringConj, star_star, smul_eq_mul, smul_eq_mul, ← Λ.hermitian.coe_diagRat] at hint
      convert hint using 1
      push_cast
      ring
    simpa using hmul_int (k j : 𝓞 (ImagQuadField d)) hk_mem_prod
  obtain ⟨r_int, hr_int⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_rat_of_isIntegral_imagQuad hkhw_int)
  have hr_eq : (r_int : ℚ) = (k j : ℚ) * Λ.hermitian.diagRat w := by simpa using hr_int
  have hr_pos_Q : (0 : ℚ) < (r_int : ℚ) := by
    rw [hr_eq]
    exact mul_pos (Nat.cast_pos.mpr (hk j)) hhw_pos
  have hr_pos_Z : 0 < r_int := by exact_mod_cast hr_pos_Q
  let r : ℕ := r_int.toNat
  have hr_pos : 0 < r := Int.pos_iff_toNat_pos.mp hr_pos_Z
  have hr_rat : Λ.hermitian.diagRat w = (r : ℚ) / (k j : ℚ) := by
    have hkjQ : (k j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
    have htoNat : (r : ℚ) = (r_int : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hr_pos_Z.le
    rw [htoNat, hr_eq, mul_div_cancel_left₀ _ hkjQ]
  refine ⟨j, r, hr_pos, ?_⟩
  let g : ImagQuadField d →ₗ[𝓞 (ImagQuadField d)] Λ.space :=
    { toFun x := x • w
      map_add' x y := add_smul x y w
      map_smul' c x := smul_assoc c x w }
  have hg_mem : ∀ x ∈ modelUnaryLattice (𝔘 j), g x ∈ Λ.lattice := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_modelUnaryLattice_iff.mp hx
    exact (hmem_Λ _).mpr ⟨a, ha, rfl⟩
  let g_res : modelUnaryLattice (𝔘 j) →ₗ[𝓞 (ImagQuadField d)] Λ.lattice :=
    LinearMap.codRestrict Λ.lattice (g.domRestrict (modelUnaryLattice (𝔘 j)))
      fun x ↦ hg_mem x.1 x.2
  have hg_bij : Function.Bijective g_res := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · have hval : x.1 • w = y.1 • w := congr_arg Subtype.val hxy
      have hsub : (x.1 - y.1) • w = 0 := by rw [sub_smul, sub_eq_zero]; exact hval
      rcases smul_eq_zero.mp hsub with h0 | hw0
      · exact sub_eq_zero.mp h0
      · exact (hw_ne hw0).elim
    · obtain ⟨a, ha, haw⟩ := (hmem_Λ y.1).mp y.2
      exact ⟨⟨(a : ImagQuadField d), mem_modelUnaryLattice_iff.mpr ⟨a, ha, rfl⟩⟩,
        Subtype.ext haw⟩
  have hiso_rev : IsIsometric
      (unarySpace d ((r : ℚ) / (k j : ℚ))) (modelUnaryLattice (𝔘 j))
      Λ.hermitian Λ.lattice :=
    (isIsometric_iff _ _ _ _).mpr
      ⟨{ toLinearEquiv := LinearEquiv.ofBijective g_res hg_bij
         map_form := fun x y ↦ by
           change (unarySpace d ((r : ℚ) / (k j : ℚ))).form x.1 y.1 =
             Λ.hermitian.form (x.1 • w) (y.1 • w)
           rw [unarySpace_form_apply, LinearMap.map_smul, LinearMap.smul_apply,
             LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, smul_eq_mul,
             ← Λ.hermitian.coe_diagRat, hr_rat]
           ring }⟩
  exact hiso_rev.symm

/-- A free unary lattice `L_1^r = modelUnaryLattice 1` on `unarySpace d r` is represented by `I_m`
if and only if `r` is a sum of `m` norms of algebraic integers in `𝓞 E` (Section 1 line 134,
Section 2 line 184). -/
theorem isRepresentedBy_modelUnaryLattice_one_iff {d : ℕ} [NeZero d] {r m : ℕ} (hr : 0 < r) :
    IsRepresentedBy (unarySpace d (r : ℚ)) (modelUnaryLattice 1)
      (orthonormalSpace d m) (orthonormalLattice d m) ↔
      ∃ γ : Fin m → 𝓞 (ImagQuadField d),
        ∑ i : Fin m, QuadraticAlgebra.norm ((γ i : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
          (r : ℚ) := by
  have h1_mem : (1 : ImagQuadField d) ∈ modelUnaryLattice 1 :=
    mem_modelUnaryLattice_iff.mpr ⟨1, Submodule.mem_one.mpr ⟨1, rfl⟩, by simp⟩
  constructor
  · intro hrep
    obtain ⟨σ⟩ := (isRepresentedBy_iff _ _ _ _).mp hrep
    let y := (σ.toLinearMap ⟨1, h1_mem⟩).1
    have hy := mem_orthonormalLattice_iff.mp (σ.toLinearMap ⟨1, h1_mem⟩).2
    refine ⟨fun i ↦ ⟨y i, hy i⟩, ?_⟩
    have hform := σ.map_form ⟨1, h1_mem⟩ ⟨1, h1_mem⟩
    have hdiag_lhs : (unarySpace d (r : ℚ)).diagRat 1 = (r : ℚ) := by
      rw [unarySpace_diagRat_apply, map_one, mul_one]
    have hdiag_rhs : (orthonormalSpace d m).diagRat y =
        ∑ i : Fin m, QuadraticAlgebra.norm (y i) :=
      orthonormalSpace_diagRat_apply d m y
    have heqE : algebraMap ℚ (ImagQuadField d) ((unarySpace d (r : ℚ)).diagRat 1) =
        algebraMap ℚ (ImagQuadField d) ((orthonormalSpace d m).diagRat y) := by
      rw [HermitianSpace.algebraMap_diagRat, HermitianSpace.algebraMap_diagRat]
      exact hform
    have heqQ : (unarySpace d (r : ℚ)).diagRat 1 = (orthonormalSpace d m).diagRat y := by
      have hre := congr_arg QuadraticAlgebra.re heqE
      simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre
    rw [hdiag_lhs, hdiag_rhs] at heqQ
    exact heqQ.symm
  · rintro ⟨γ, hγ⟩
    let f : ImagQuadField d →ₗ[𝓞 (ImagQuadField d)] (Fin m → ImagQuadField d) :=
      { toFun x i := x * (γ i : ImagQuadField d)
        map_add' x y := funext fun i ↦ add_mul _ _ _
        map_smul' c x := funext fun i ↦ by
          simp [← algebraMap_smul (ImagQuadField d), smul_eq_mul, mul_assoc] }
    have hf_mem : ∀ x ∈ modelUnaryLattice (1 : Ideal (𝓞 (ImagQuadField d))),
        f x ∈ orthonormalLattice d m := fun x hx ↦ by
      obtain ⟨a, -, rfl⟩ := mem_modelUnaryLattice_iff.mp hx
      rw [mem_orthonormalLattice_iff]
      intro i
      change IsIntegral ℤ (((a * γ i : 𝓞 (ImagQuadField d)) : ImagQuadField d))
      exact (a * γ i).isIntegral_coe
    refine (isRepresentedBy_iff _ _ _ _).mpr ⟨{
      toLinearMap := f.restrict hf_mem
      injective := fun x y hxy ↦ Subtype.ext <| by
        have hdiff : ∀ i : Fin m, (x.1 - y.1) * (γ i : ImagQuadField d) = 0 := fun i ↦ by
          have hi := congr_fun (congr_arg Subtype.val hxy) i
          dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at hi
          linear_combination hi
        have hex_ne : ∃ i : Fin m, (γ i : ImagQuadField d) ≠ 0 := by
          by_contra! hall
          have h0 : (∑ i : Fin m,
              QuadraticAlgebra.norm ((γ i : 𝓞 (ImagQuadField d)) : ImagQuadField d)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hall i, QuadraticAlgebra.norm_zero]
          rw [hγ] at h0
          exact (Nat.cast_pos.mpr hr).ne' h0
        obtain ⟨i₀, hi₀⟩ := hex_ne
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiff i₀)).resolve_right hi₀)
      map_form := fun x y ↦ by
        rw [unarySpace_form_apply, orthonormalSpace_form_apply]
        dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : ∑ i : Fin m,
            (x.1 * (γ i : ImagQuadField d)) * star (y.1 * (γ i : ImagQuadField d)) =
            x.1 * star y.1 *
              ∑ i : Fin m, (γ i : ImagQuadField d) * star (γ i : ImagQuadField d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_mul']
          ring
        rw [hsum]
        have hnorm_sum : ∑ i : Fin m,
            (γ i : ImagQuadField d) * star (γ i : ImagQuadField d) =
              ((r : ℚ) : ImagQuadField d) := by
          calc
            ∑ i : Fin m, (γ i : ImagQuadField d) * star (γ i : ImagQuadField d)
              = ∑ i : Fin m,
                  algebraMap ℚ (ImagQuadField d)
                    (QuadraticAlgebra.norm (γ i : ImagQuadField d)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
            _ = algebraMap ℚ (ImagQuadField d)
                  (∑ i : Fin m, QuadraticAlgebra.norm (γ i : ImagQuadField d)) :=
                (map_sum (algebraMap ℚ (ImagQuadField d)) _ _).symm
            _ = algebraMap ℚ (ImagQuadField d) (r : ℚ) := by rw [hγ]
            _ = ((r : ℚ) : ImagQuadField d) := algebraMap_rat_eq_cast d (r : ℚ)
        rw [hnorm_sum]
        ring }⟩

/-- Lagrange's four-square theorem implies `L_1^r → I_4` for every positive integer `r` (Section 1
line 135; Section 2 line 199). -/
theorem isRepresentedBy_modelUnaryLattice_one_four {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r) :
    IsRepresentedBy (unarySpace d ((r : ℚ) / (1 : ℚ))) (modelUnaryLattice 1)
      (orthonormalSpace d 4) (orthonormalLattice d 4) := by
  rw [div_one]
  rw [isRepresentedBy_modelUnaryLattice_one_iff hr]
  obtain ⟨a, b, c, e, h4⟩ := Nat.sum_four_squares r
  let g : Fin 4 → ℕ := ![a, b, c, e]
  refine ⟨fun i ↦ (g i : 𝓞 (ImagQuadField d)), ?_⟩
  have hnorm_nat : ∀ n : ℕ,
      QuadraticAlgebra.norm (((n : 𝓞 (ImagQuadField d)) : ImagQuadField d)) = (n : ℚ) ^ 2 := by
    intro n
    have hnE : (((n : 𝓞 (ImagQuadField d)) : ImagQuadField d)) = (n : ImagQuadField d) := by simp
    rw [hnE, QuadraticAlgebra.norm_def]
    simp [pow_two]
  simp only [Fin.sum_univ_four, hnorm_nat, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact_mod_cast h4

end ModelUnaryLattices

/-! ### 4. The Representable Unary Set `𝔖_d(1)` and the Unary `g`-Invariant `g_d(1)` -/

section GInvariant

/-- Membership in `𝔖_d(1)` (Section 1 line 146): a positive-definite integral unary Hermitian
lattice `Λ` over `𝓞 E` belongs to `𝔖_d(1)` if `Λ` is represented by `I_m` for some positive
integer `m ≥ 1`. -/
def IsInUnaryRepSet (d : ℕ) [NeZero d] (Λ : BundledUnaryLattice d) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧
    IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m)

/-- Definitional unfolding of `IsInUnaryRepSet`. -/
theorem isInUnaryRepSet_def (d : ℕ) [NeZero d] (Λ : BundledUnaryLattice d) :
    IsInUnaryRepSet d Λ ↔
      ∃ m : ℕ, 1 ≤ m ∧
        IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m) := by
  rw [IsInUnaryRepSet]

/-- Isometry invariance of `IsInUnaryRepSet`: if `Λ` and `Λ'` are isometric unary lattices, then
`Λ ∈ 𝔖_d(1) ↔ Λ' ∈ 𝔖_d(1)`. -/
theorem IsIsometric.isInUnaryRepSet_iff {d : ℕ} [NeZero d] {Λ Λ' : BundledUnaryLattice d}
    (hiso : IsIsometric Λ.hermitian Λ.lattice Λ'.hermitian Λ'.lattice) :
    IsInUnaryRepSet d Λ ↔ IsInUnaryRepSet d Λ' :=
  exists_congr fun m ↦ and_congr_right fun _ ↦
    hiso.isRepresentedBy_iff_left (orthonormalSpace d m) (orthonormalLattice d m)

/-- Isometry from `Λ` to `(unarySpace d (r / k), modelUnaryLattice I)` transfers
`IsInUnaryRepSet` to `bundledModelUnaryLattice`. -/
theorem isInUnaryRepSet_bundledModelUnaryLattice_of_isIsometric {d : ℕ} [NeZero d]
    {Λ : BundledUnaryLattice d} {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hiso : IsIsometric Λ.hermitian Λ.lattice
      (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I))
    (hΛ : IsInUnaryRepSet d Λ) :
    IsInUnaryRepSet d (bundledModelUnaryLattice hI hk hr hprod) := by
  have hiso' : IsIsometric Λ.hermitian Λ.lattice
      (bundledModelUnaryLattice hI hk hr hprod).hermitian
      (bundledModelUnaryLattice hI hk hr hprod).lattice := by
    change IsIsometric Λ.hermitian Λ.lattice
      (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I)
    exact hiso
  exact (hiso'.isInUnaryRepSet_iff).mp hΛ

/-- Every free unary lattice `L_1^r` (`r > 0`) belongs to `𝔖_d(1)` (Section 2 line 199). -/
theorem isInUnaryRepSet_bundledModelUnaryLattice_one {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r)
    (hprod : (1 : Ideal (𝓞 (ImagQuadField d))) * conjIdeal 1 =
      Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d))}) :
    IsInUnaryRepSet d (bundledModelUnaryLattice (one_ne_zero (α := Ideal (𝓞 (ImagQuadField d))))
      Nat.one_pos hr hprod) :=
  ⟨4, by decide, isRepresentedBy_modelUnaryLattice_one_four hr⟩

/-- `m` is a uniform representation rank for `𝔖_d(1)` if `m ≥ 1` and every lattice in `𝔖_d(1)` is
represented by `I_m`. -/
def IsUniformUnaryBound (d : ℕ) [NeZero d] (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ →
    IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m)

/-- Definitional unfolding of `IsUniformUnaryBound`. -/
theorem isUniformUnaryBound_def (d : ℕ) [NeZero d] (m : ℕ) :
    IsUniformUnaryBound d m ↔
      1 ≤ m ∧ ∀ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ →
        IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m) := by
  rw [IsUniformUnaryBound]

/-- Upward closure of `IsUniformUnaryBound`: if `m` uniformly represents `𝔖_d(1)` and `m ≤ m'`,
then `m'` also uniformly represents `𝔖_d(1)`. -/
theorem IsUniformUnaryBound.mono {d : ℕ} [NeZero d] {m m' : ℕ}
    (hm : IsUniformUnaryBound d m) (hle : m ≤ m') :
    IsUniformUnaryBound d m' :=
  ⟨hm.1.trans hle, fun Λ hΛ ↦ (hm.2 Λ hΛ).trans (isRepresentedBy_orthonormalLattice_mono hle)⟩

/-- The unary `g`-invariant `g_d(1)` (Section 1 line 146): the smallest positive integer `m` such
that all lattices in `𝔖_d(1)` are uniformly represented by `I_m`. -/
def gInvariantUnary (d : ℕ) [NeZero d] : ℕ :=
  sInf {m : ℕ | IsUniformUnaryBound d m}

/-- Exact characterization of `g_d(1) = g`: if `g` is a uniform bound for `𝔖_d(1)` and for every
`1 ≤ m < g` there exists a lattice in `𝔖_d(1)` not represented by `I_m`, then
`gInvariantUnary d = g`. -/
theorem gInvariantUnary_eq_iff {d : ℕ} [NeZero d] {g : ℕ}
    (hbound : IsUniformUnaryBound d g)
    (hmin : ∀ m : ℕ, 1 ≤ m → m < g →
      ∃ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ ∧
        ¬ IsRepresentedBy Λ.hermitian Λ.lattice
          (orthonormalSpace d m) (orthonormalLattice d m)) :
    gInvariantUnary d = g := by
  rw [gInvariantUnary]
  apply le_antisymm
  · exact Nat.sInf_le hbound
  · refine le_csInf ⟨g, hbound⟩ fun m hm ↦ ?_
    by_contra! hlt
    obtain ⟨Λ, hΛ_in, hΛ_not⟩ := hmin m hm.1 hlt
    exact hΛ_not (hm.2 Λ hΛ_in)

end GInvariant

end Papers.arxiv_2111_10825
