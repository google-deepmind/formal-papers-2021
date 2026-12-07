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

public import PaperLib.RingTheory.DedekindDomain.Steinitz
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Papers.arxiv_2111_10825.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hermitian Spaces, Orthonormal Lattices `I_m`, Scale, Volume, Discriminant, and Modularity

Structural definitions and foundational theorems for Section 1 and Section 2 of Jingbo Liu,
*g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms:

1. **Hermitian spaces, positive-definite integral lattices, representations, and `I_m`**:
   - `Papers.arxiv_2111_10825.HermitianSpace`,
     `Papers.arxiv_2111_10825.IsPosDefIntegralLattice`,
     `Papers.arxiv_2111_10825.PosDefHermitianLattice`, and
     `Papers.arxiv_2111_10825.BundledUnaryLattice`.
   - `Papers.arxiv_2111_10825.Representation`,
     `Papers.arxiv_2111_10825.IsRepresentedBy` (`L → K`),
     `Papers.arxiv_2111_10825.IsometryEquiv`, `Papers.arxiv_2111_10825.IsIsometric`, and
     `Papers.arxiv_2111_10825.isometryClass` (`\mathrm{cls}(L)`).
   - `Papers.arxiv_2111_10825.orthonormalSpace` and
     `Papers.arxiv_2111_10825.orthonormalLattice` (`I_m`).
2. **Gram matrix, scale `𝔰 L`, volume `𝔳 L`, discriminant `δ_L`, and `ℐ`-modularity**:
   - `Papers.arxiv_2111_10825.gramMatrix`, `Papers.arxiv_2111_10825.IsFreeHermitianLattice`,
     `Papers.arxiv_2111_10825.scaleIdeal` (`𝔰 L`),
     `Papers.arxiv_2111_10825.volumeIdeal` (`𝔳 L`),
     `Papers.arxiv_2111_10825.exists_unique_discriminant`,
     `Papers.arxiv_2111_10825.discriminant` (`δ_L`),
     `Papers.arxiv_2111_10825.IsModular`, and `Papers.arxiv_2111_10825.IsUnimodular`.

## Main declarations

- `Papers.arxiv_2111_10825.HermitianSpace`,
  `Papers.arxiv_2111_10825.IsPosDefIntegralLattice`,
  `Papers.arxiv_2111_10825.PosDefHermitianLattice`,
  `Papers.arxiv_2111_10825.BundledUnaryLattice`
- `Papers.arxiv_2111_10825.Representation`, `Papers.arxiv_2111_10825.IsRepresentedBy`,
  `Papers.arxiv_2111_10825.IsometryEquiv`, `Papers.arxiv_2111_10825.IsIsometric`,
  `Papers.arxiv_2111_10825.isometryClass`
- `Papers.arxiv_2111_10825.orthonormalSpace`, `Papers.arxiv_2111_10825.orthonormalLattice`,
  `Papers.arxiv_2111_10825.orthonormalBasisVec`,
  `Papers.arxiv_2111_10825.bundledOrthonormalLattice`
- `Papers.arxiv_2111_10825.gramMatrix`, `Papers.arxiv_2111_10825.IsFreeHermitianLattice`,
  `Papers.arxiv_2111_10825.scaleIdeal`, `Papers.arxiv_2111_10825.volumeIdeal`,
  `Papers.arxiv_2111_10825.exists_unique_discriminant`, `Papers.arxiv_2111_10825.discriminant`,
  `Papers.arxiv_2111_10825.IsModular`, `Papers.arxiv_2111_10825.IsUnimodular`

## Source correspondence

- `main.tex` (Sections 1–2, lines 127–194).

## Formalization notes

None.
-/

public section
noncomputable section

open Module Submodule
open scoped NumberField nonZeroDivisors Pointwise Matrix

namespace Papers.arxiv_2111_10825

/-! ### 1. Hermitian Spaces, Positive-Definite Integral Lattices, and Representations -/

section HermitianSpaceBasic

/-- A Hermitian space `(V, h)` over `E = ℚ(√(-d))`: an `E`-vector space equipped with a map
`form : V →ₗ[E] V →ₗ⋆[E] E` that is `E`-linear in the first variable, conjugate-linear (`star`) in
the second variable, and Hermitian symmetric `form v w = star (form w v)` (Section 2, conditions
**(1)** and **(2)**). -/
@[ext]
structure HermitianSpace (d : ℕ) (V : Type*) [AddCommGroup V] [Module (ImagQuadField d) V] where
  /-- The sesquilinear Hermitian pairing `h : V × V → E`, `E`-linear in the first argument and
  `star`-semilinear in the second argument. -/
  form : V →ₗ[ImagQuadField d] V →ₗ⋆[ImagQuadField d] ImagQuadField d
  /-- Hermitian symmetry: `h(v, w) = star (h(w, v))`. -/
  hermitian_symm : ∀ v w : V, form v w = star (form w v)

namespace HermitianSpace

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
  (H : HermitianSpace d V)

/-- Diagonal evaluation `h(v) := h(v, v) ∈ E`. -/
def diag (v : V) : ImagQuadField d :=
  H.form v v

/-- Definitional unfolding of `H.diag v`. -/
@[simp, grind =]
theorem diag_apply (v : V) : H.diag v = H.form v v := by
  rw [diag]

/-- `h(v, v)` is invariant under `star`. -/
theorem star_diag (v : V) : star (H.diag v) = H.diag v :=
  (H.hermitian_symm v v).symm

/-- The imaginary coordinate of `h(v, v)` vanishes (`h(v) ∈ ℚ`, Section 2 line 171). -/
theorem im_diag (v : V) : (H.diag v).im = 0 := by
  have h := congr_arg QuadraticAlgebra.im (H.star_diag v)
  simp only [QuadraticAlgebra.im_star] at h
  linarith

/-- Rational diagonal value `h(v) ∈ ℚ` of a vector `v` in a Hermitian space. -/
def diagRat (v : V) : ℚ :=
  (H.diag v).re

/-- `algebraMap ℚ (ImagQuadField d) (H.diagRat v)` recovers `H.form v v`. -/
@[simp]
theorem algebraMap_diagRat (v : V) :
    algebraMap ℚ (ImagQuadField d) (H.diagRat v) = H.form v v := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
      smul_eq_mul, mul_one, diagRat, diag_apply]
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
      smul_eq_mul, mul_zero]
    exact (H.im_diag v).symm

/-- Coercing `H.diagRat v : ℚ` back to `ImagQuadField d` recovers `H.form v v`. -/
@[simp]
theorem coe_diagRat (v : V) : (H.diagRat v : ImagQuadField d) = H.form v v := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [diagRat]
  · simpa using (H.im_diag v).symm

/-- `H.diagRat 0 = 0`. -/
@[simp]
theorem diagRat_zero : H.diagRat 0 = 0 := by
  simp [diagRat]

/-- Quadratic scaling of `diagRat`: `h(α v) = N(α) h(v)`. -/
theorem diagRat_smul (α : ImagQuadField d) (v : V) :
    H.diagRat (α • v) = QuadraticAlgebra.norm α * H.diagRat v := by
  have h : algebraMap ℚ (ImagQuadField d) (H.diagRat (α • v)) =
      algebraMap ℚ (ImagQuadField d) (QuadraticAlgebra.norm α * H.diagRat v) := by
    rw [algebraMap_diagRat, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
      starRingEnd_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← H.algebraMap_diagRat v, map_mul]
  have hre := congr_arg QuadraticAlgebra.re h
  simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre

end HermitianSpace

end HermitianSpaceBasic

section HermitianLattices

variable {d : ℕ} [NeZero d]

/-- A positive-definite integral Hermitian lattice *on* `(V, H)` (Section 2, lines 174–175):
1. `L` is a full `𝓞 E`-lattice on `V` (`L.FG` and `Submodule.span E L = ⊤`);
2. `h(v, w) ∈ 𝓞 E` (i.e. `IsIntegral ℤ (H.form v w)`) for all `v, w ∈ L`;
3. `h(v, v) ∈ ℤ_{>0}` for every nonzero `v ∈ L`. -/
structure IsPosDefIntegralLattice {V : Type*} [AddCommGroup V]
    [Module (ImagQuadField d) V] [Module (𝓞 (ImagQuadField d)) V]
    [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) : Prop where
  /-- `L` is finitely generated over `𝓞 E` and spans `V` over `E` (`V = E L`). -/
  isLattice : Submodule.IsFullLattice (ImagQuadField d) L
  /-- Integral off-diagonal pairings: `h(v, w) ∈ 𝓞 E` for all `v, w ∈ L`. -/
  form_isIntegral : ∀ ⦃v w : V⦄, v ∈ L → w ∈ L → IsIntegral ℤ (H.form v w)
  /-- Positive-definite integral norms: `h(v) ∈ ℤ_{>0}` for all `v ∈ L` with `v ≠ 0`. -/
  diag_pos_int : ∀ ⦃v : V⦄, v ∈ L → v ≠ 0 → ∃ n : ℕ, 0 < n ∧ H.diagRat v = (n : ℚ)

/-- Every vector `x : V` in the `E`-span of a finitely generated `𝓞 E`-lattice `L` satisfies
`(m : 𝓞 E) • x ∈ L` for some positive integer `m` (clearing denominators). -/
theorem IsPosDefIntegralLattice.exists_pos_nat_smul_mem {V : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V] [Module (𝓞 (ImagQuadField d)) V]
    [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) (x : V) :
    ∃ m : ℕ, 0 < m ∧ ((m : ℚ) : ImagQuadField d) • x ∈ L := by
  have hx : x ∈ Submodule.span (ImagQuadField d) (L : Set V) := by
    rw [hL.isLattice.span_eq_top]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, Nat.one_pos, by simpa using hy⟩
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m₁, hm₁, hmy⟩ := hy
    obtain ⟨m₂, hm₂, hmz⟩ := hz
    refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
    have hy' : (((m₁ * m₂ : ℕ) : ℚ) : ImagQuadField d) • y =
        (m₂ : 𝓞 (ImagQuadField d)) • (((m₁ : ℚ) : ImagQuadField d) • y) := by
      rw [← algebraMap_smul (ImagQuadField d) (m₂ : 𝓞 (ImagQuadField d)), smul_smul]
      congr 1; push_cast; ring
    have hz' : (((m₁ * m₂ : ℕ) : ℚ) : ImagQuadField d) • z =
        (m₁ : 𝓞 (ImagQuadField d)) • (((m₂ : ℚ) : ImagQuadField d) • z) := by
      rw [← algebraMap_smul (ImagQuadField d) (m₁ : 𝓞 (ImagQuadField d)), smul_smul]
      congr 1; push_cast; ring
    rw [smul_add, hy', hz']
    exact L.add_mem (L.smul_mem _ hmy) (L.smul_mem _ hmz)
  | smul α y _ hy =>
    obtain ⟨m, hm, hmy⟩ := hy
    obtain ⟨a, s, ha⟩ := IsLocalization.exists_mk'_eq (𝓞 (ImagQuadField d))⁰ α
    have hs0 : ((s : 𝓞 (ImagQuadField d)) : ImagQuadField d) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    let ns_q : ℚ := QuadraticAlgebra.norm ((s : 𝓞 (ImagQuadField d)) : ImagQuadField d)
    have hns_pos : 0 < ns_q := norm_imagQuad_pos_of_ne_zero hs0
    have hns_eq : ((ns_q : ℚ) : ImagQuadField d) =
        ((s.1 * ringConj d s.1 : 𝓞 (ImagQuadField d)) : ImagQuadField d) :=
      (mul_ringConj_eq_norm s.1).symm
    obtain ⟨k, hk_eq'⟩ := exists_nat_norm_eq_of_isIntegral s.1.isIntegral_coe
    have hk_eq : (k : ℚ) = ns_q := hk_eq'.symm
    have hk_pos : 0 < k := by rw [← hk_eq] at hns_pos; exact_mod_cast hns_pos
    refine ⟨k * m, Nat.mul_pos hk_pos hm, ?_⟩
    have hα : ((k : ℚ) : ImagQuadField d) * α =
        ((a * ringConj d s.1 : 𝓞 (ImagQuadField d)) : ImagQuadField d) := by
      have hmk : ((s : 𝓞 (ImagQuadField d)) : ImagQuadField d) * α =
          (a : ImagQuadField d) := by
        rw [← ha, NumberField.RingOfIntegers.coe_eq_algebraMap, IsLocalization.mk'_spec']
      apply mul_left_cancel₀ hs0
      calc
        ((s : 𝓞 (ImagQuadField d)) : ImagQuadField d) * (((k : ℚ) : ImagQuadField d) * α)
          = ((k : ℚ) : ImagQuadField d) * (((s : 𝓞 (ImagQuadField d)) : ImagQuadField d) * α) := by
            ring
        _ = ((ns_q : ℚ) : ImagQuadField d) * (a : ImagQuadField d) := by rw [hk_eq, hmk]
        _ = ((s : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
              ((a * ringConj d s.1 : 𝓞 (ImagQuadField d)) : ImagQuadField d) := by
            rw [hns_eq]
            change ((s.1 : ImagQuadField d) * (ringConj d s.1 : ImagQuadField d)) *
                (a : ImagQuadField d) =
              (s.1 : ImagQuadField d) *
                ((a : ImagQuadField d) * (ringConj d s.1 : ImagQuadField d))
            ring
    have hvec : (((k * m : ℕ) : ℚ) : ImagQuadField d) • (α • y) =
        (a * ringConj d s.1) • (((m : ℚ) : ImagQuadField d) • y) := by
      rw [← algebraMap_smul (ImagQuadField d) (a * ringConj d s.1), smul_smul, smul_smul]
      congr 1
      calc
        (((k * m : ℕ) : ℚ) : ImagQuadField d) * α
          = (((k : ℚ) : ImagQuadField d) * α) * ((m : ℚ) : ImagQuadField d) := by push_cast; ring
        _ = algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d) (a * ringConj d s.1) *
              ((m : ℚ) : ImagQuadField d) := by
            rw [hα, NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [hvec]
    exact L.smul_mem _ hmy

/-- On the ambient space `V` of a positive-definite integral Hermitian lattice, `H.diagRat x > 0`
for every nonzero vector `x ∈ V`. -/
theorem IsPosDefIntegralLattice.diagRat_pos_of_ne_zero {V : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V] [Module (𝓞 (ImagQuadField d)) V]
    [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) {x : V} (hx : x ≠ 0) :
    0 < H.diagRat x := by
  obtain ⟨m, hm, hmx⟩ := hL.exists_pos_nat_smul_mem x
  have hmQ : ((m : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hm.ne'
  have hmx0 : ((m : ℚ) : ImagQuadField d) • x ≠ 0 := smul_ne_zero hmQ hx
  obtain ⟨n, hn, hdiag⟩ := hL.diag_pos_int hmx hmx0
  rw [H.diagRat_smul] at hdiag
  have hnorm_m : QuadraticAlgebra.norm ((m : ℚ) : ImagQuadField d) = (m : ℚ) ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; simp [pow_two]
  rw [hnorm_m] at hdiag
  have hm2 : (0 : ℚ) < (m : ℚ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  nlinarith

end HermitianLattices

section BundledLattices

/-- Bundled positive-definite integral Hermitian lattice over `𝓞 (ImagQuadField d)` inside a
universe-zero `E`-vector space, used to quantify uniformly over all lattices of rank `1` in
`𝔖_d(1)` and `g_d(1)`. -/
structure PosDefHermitianLattice (d : ℕ) [NeZero d] where
  /-- Ambient `E`-vector space `V`. -/
  space : Type
  /-- Additive group structure on `space`. -/
  [addCommGroup : AddCommGroup space]
  /-- `E`-vector space structure on `space`. -/
  [moduleField : Module (ImagQuadField d) space]
  /-- `𝓞 E`-module structure on `space`. -/
  [moduleInt : Module (𝓞 (ImagQuadField d)) space]
  /-- Scalar tower compatibility between `𝓞 E` and `E` on `space`. -/
  [isScalarTower : IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) space]
  /-- Hermitian pairing on `space`. -/
  hermitian : HermitianSpace d space
  /-- Underlying `𝓞 E`-submodule `L ⊆ V`. -/
  lattice : Submodule (𝓞 (ImagQuadField d)) space
  /-- Proof that `L` is a positive-definite integral full lattice on `(V, H)`. -/
  isPosDefIntegral : IsPosDefIntegralLattice hermitian lattice

attribute [instance]
  Papers.arxiv_2111_10825.PosDefHermitianLattice.addCommGroup
  Papers.arxiv_2111_10825.PosDefHermitianLattice.moduleField
  Papers.arxiv_2111_10825.PosDefHermitianLattice.moduleInt
  Papers.arxiv_2111_10825.PosDefHermitianLattice.isScalarTower

/-- Rank (`dim_E V`) of a bundled positive-definite integral Hermitian lattice. -/
def PosDefHermitianLattice.rank {d : ℕ} [NeZero d] (Λ : PosDefHermitianLattice d) : ℕ :=
  Module.finrank (ImagQuadField d) Λ.space

/-- Bundled positive-definite integral *unary* (rank `1`) Hermitian lattice over `𝓞 E`. -/
structure BundledUnaryLattice (d : ℕ) [NeZero d] extends PosDefHermitianLattice d where
  /-- The ambient Hermitian space has dimension `1` over `E`. -/
  finrank_eq_one : Module.finrank (ImagQuadField d) space = 1

end BundledLattices

section Representations

variable {d : ℕ} [NeZero d]

/-- A *representation* `σ : L → K` between Hermitian submodules `L ⊆ V` and `K ⊆ W` (Section 2,
lines 176–177): an injective `𝓞 E`-linear map preserving Hermitian pairings. -/
@[ext]
structure Representation
    {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {W : Type*} [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) where
  /-- Underlying `𝓞 E`-linear map `L →ₗ[𝓞 E] K`. -/
  toLinearMap : L →ₗ[𝓞 (ImagQuadField d)] K
  /-- Injectivity of `σ`. -/
  injective : Function.Injective toLinearMap
  /-- Preservation of Hermitian pairings: `h_L(v, w) = h_K(σ(v), σ(w))`. -/
  map_form : ∀ v w : L, HV.form v.1 w.1 = HW.form (toLinearMap v).1 (toLinearMap w).1

/-- `L` is represented by `K` (`L → K`, Section 2 line 176) if there exists a `Representation`
from `L` to `K`. -/
def IsRepresentedBy
    {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {W : Type*} [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) : Prop :=
  Nonempty (Representation HV L HW K)

/-- Unfolding characterization of `IsRepresentedBy`. -/
@[simp, grind =]
theorem isRepresentedBy_iff
    {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {W : Type*} [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) :
    IsRepresentedBy HV L HW K ↔ Nonempty (Representation HV L HW K) := by
  rw [IsRepresentedBy]

/-- Composition of Hermitian lattice representations. -/
def Representation.comp
    {U V W : Type*}
    [AddCommGroup U] [Module (ImagQuadField d) U]
    [Module (𝓞 (ImagQuadField d)) U] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) U]
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HU : HermitianSpace d U} {J : Submodule (𝓞 (ImagQuadField d)) U}
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (τ : Representation HV L HW K) (σ : Representation HU J HV L) :
    Representation HU J HW K where
  toLinearMap := τ.toLinearMap.comp σ.toLinearMap
  injective := τ.injective.comp σ.injective
  map_form v w := (σ.map_form v w).trans (τ.map_form (σ.toLinearMap v) (σ.toLinearMap w))

/-- Transitivity of `IsRepresentedBy`. -/
theorem IsRepresentedBy.trans
    {U V W : Type*}
    [AddCommGroup U] [Module (ImagQuadField d) U]
    [Module (𝓞 (ImagQuadField d)) U] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) U]
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HU : HermitianSpace d U} {J : Submodule (𝓞 (ImagQuadField d)) U}
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (hJL : IsRepresentedBy HU J HV L) (hLK : IsRepresentedBy HV L HW K) :
    IsRepresentedBy HU J HW K :=
  let ⟨σ⟩ := hJL; let ⟨τ⟩ := hLK; ⟨τ.comp σ⟩

/-- An *isometry* between Hermitian lattices `L` and `K` (Section 2, line 178): a bijective
representation `L ≃ₗ[𝓞 E] K` preserving Hermitian pairings. -/
@[ext]
structure IsometryEquiv
    {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    {W : Type*} [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) where
  /-- Underlying `𝓞 E`-linear equivalence `L ≃ₗ[𝓞 E] K`. -/
  toLinearEquiv : L ≃ₗ[𝓞 (ImagQuadField d)] K
  /-- Preservation of Hermitian pairings. -/
  map_form : ∀ v w : L, HV.form v.1 w.1 = HW.form (toLinearEquiv v).1 (toLinearEquiv w).1

/-- Every `IsometryEquiv` induces a `Representation`. -/
def IsometryEquiv.toRepresentation
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (e : IsometryEquiv HV L HW K) : Representation HV L HW K where
  toLinearMap := e.toLinearEquiv.toLinearMap
  injective := e.toLinearEquiv.injective
  map_form := e.map_form

/-- Inverse of an `IsometryEquiv`. -/
def IsometryEquiv.symm
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (e : IsometryEquiv HV L HW K) : IsometryEquiv HW K HV L where
  toLinearEquiv := e.toLinearEquiv.symm
  map_form x y := by
    have h := e.map_form (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
    simpa using h.symm

/-- Composition of `IsometryEquiv`s. -/
def IsometryEquiv.trans
    {U V W : Type*}
    [AddCommGroup U] [Module (ImagQuadField d) U]
    [Module (𝓞 (ImagQuadField d)) U] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) U]
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HU : HermitianSpace d U} {J : Submodule (𝓞 (ImagQuadField d)) U}
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (e₁ : IsometryEquiv HU J HV L) (e₂ : IsometryEquiv HV L HW K) :
    IsometryEquiv HU J HW K where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_form x y := (e₁.map_form x y).trans (e₂.map_form (e₁.toLinearEquiv x) (e₁.toLinearEquiv y))

/-- Predicate that two Hermitian lattices `L` and `K` are isometric (`L ≅ K`). -/
def IsIsometric
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) : Prop :=
  Nonempty (IsometryEquiv HV L HW K)

/-- Unfolding characterization of `IsIsometric`. -/
@[simp, grind =]
theorem isIsometric_iff
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W) :
    IsIsometric HV L HW K ↔ Nonempty (IsometryEquiv HV L HW K) := by
  rw [IsIsometric]

/-- Reflexivity of `IsIsometric`. -/
theorem IsIsometric.refl {V : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    (HV : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) :
    IsIsometric HV L HV L :=
  ⟨⟨LinearEquiv.refl _ _, fun _ _ ↦ rfl⟩⟩

/-- Symmetry of `IsIsometric`. -/
theorem IsIsometric.symm {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (h : IsIsometric HV L HW K) : IsIsometric HW K HV L :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `IsIsometric`. -/
theorem IsIsometric.trans {U V W : Type*}
    [AddCommGroup U] [Module (ImagQuadField d) U]
    [Module (𝓞 (ImagQuadField d)) U] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) U]
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HU : HermitianSpace d U} {J : Submodule (𝓞 (ImagQuadField d)) U}
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (h₁ : IsIsometric HU J HV L) (h₂ : IsIsometric HV L HW K) :
    IsIsometric HU J HW K :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Two isometric Hermitian lattices are represented by the exact same target lattices
(Section 2, line 197). -/
theorem IsIsometric.isRepresentedBy_iff_left
    {U V W : Type*}
    [AddCommGroup U] [Module (ImagQuadField d) U]
    [Module (𝓞 (ImagQuadField d)) U] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) U]
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HU : HermitianSpace d U} {J : Submodule (𝓞 (ImagQuadField d)) U}
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (HW : HermitianSpace d W) (K : Submodule (𝓞 (ImagQuadField d)) W)
    (hiso : IsIsometric HU J HV L) :
    IsRepresentedBy HU J HW K ↔ IsRepresentedBy HV L HW K :=
  let ⟨e⟩ := hiso
  ⟨fun h ↦ IsRepresentedBy.trans ⟨e.symm.toRepresentation⟩ h,
   fun h ↦ IsRepresentedBy.trans ⟨e.toRepresentation⟩ h⟩

/-- The isometry class `\mathrm{cls}(Λ)` of a bundled positive-definite integral Hermitian lattice
(Section 2, line 178). -/
def isometryClass (Λ : PosDefHermitianLattice d) : Set (PosDefHermitianLattice d) :=
  {Λ' | IsIsometric Λ.hermitian Λ.lattice Λ'.hermitian Λ'.lattice}

end Representations

/-! ### 2. Standard Orthonormal Hermitian Lattice `I_m` -/

section OrthonormalLattice

/-- Standard rank-`m` Hermitian space `E^m = Fin m → E` with pairing
`h(x, y) = ∑ i : Fin m, x i * star (y i)`. -/
def orthonormalSpace (d m : ℕ) : HermitianSpace d (Fin m → ImagQuadField d) where
  form :=
    { toFun x :=
        { toFun y := ∑ i : Fin m, x i * star (y i)
          map_add' y₁ y₂ := by simp [mul_add, Finset.sum_add_distrib]
          map_smul' c y := by
            simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring }
      map_add' x₁ x₂ :=
        LinearMap.ext fun y ↦ by
          change (∑ i : Fin m, (x₁ i + x₂ i) * star (y i)) =
            (∑ i : Fin m, x₁ i * star (y i)) + ∑ i : Fin m, x₂ i * star (y i)
          simp [add_mul, Finset.sum_add_distrib]
      map_smul' c x :=
        LinearMap.ext fun y ↦ by
          change (∑ i : Fin m, (c * x i) * star (y i)) =
            c * ∑ i : Fin m, x i * star (y i)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _ }
  hermitian_symm x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Evaluation formula for `orthonormalSpace d m`. -/
@[simp, grind =]
theorem orthonormalSpace_form_apply (d m : ℕ) (x y : Fin m → ImagQuadField d) :
    (orthonormalSpace d m).form x y = ∑ i : Fin m, x i * star (y i) := by
  rw [orthonormalSpace]
  rfl

/-- Diagonal formula `(orthonormalSpace d m).diagRat x = ∑ i, N(x i)`. -/
@[simp]
theorem orthonormalSpace_diagRat_apply (d m : ℕ) (x : Fin m → ImagQuadField d) :
    (orthonormalSpace d m).diagRat x = ∑ i : Fin m, QuadraticAlgebra.norm (x i) := by
  have h : algebraMap ℚ (ImagQuadField d) ((orthonormalSpace d m).diagRat x) =
      algebraMap ℚ (ImagQuadField d) (∑ i : Fin m, QuadraticAlgebra.norm (x i)) := by
    rw [HermitianSpace.algebraMap_diagRat, orthonormalSpace_form_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (QuadraticAlgebra.algebraMap_norm_eq_mul_star (x i)).symm
  have hre := congr_arg QuadraticAlgebra.re h
  simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre

/-- Standard `i`-th orthonormal basis vector `z_i` in `Fin m → ImagQuadField d`. -/
def orthonormalBasisVec (d m : ℕ) (i : Fin m) : Fin m → ImagQuadField d :=
  Pi.single i 1

/-- Standard rank-`m` free Hermitian lattice `I_m` over `𝓞 (ImagQuadField d)` inside
`Fin m → ImagQuadField d`, spanned by the orthonormal basis `z_1, ..., z_m` (Section 1 line 130,
Section 2 line 200). -/
def orthonormalLattice (d m : ℕ) [NeZero d] :
    Submodule (𝓞 (ImagQuadField d)) (Fin m → ImagQuadField d) :=
  Submodule.span (𝓞 (ImagQuadField d)) (Set.range (orthonormalBasisVec d m))

/-- A vector `x : Fin m → ImagQuadField d` belongs to `I_m` iff every coordinate `x i` is an
algebraic integer in `𝓞 (ImagQuadField d)`. -/
@[simp, grind =]
theorem mem_orthonormalLattice_iff {d m : ℕ} [NeZero d] {x : Fin m → ImagQuadField d} :
    x ∈ orthonormalLattice d m ↔ ∀ i : Fin m, IsIntegral ℤ (x i) := by
  let β := Pi.basisFun (ImagQuadField d) (Fin m)
  have hrange : Set.range (orthonormalBasisVec d m) = Set.range β := by
    ext v
    simp [orthonormalBasisVec, β, Pi.basisFun_apply]
  rw [orthonormalLattice, hrange]
  have hP := Submodule.isPseudoBasis_span_range_basis (R := 𝓞 (ImagQuadField d)) β
  rw [hP x]
  refine forall_congr' fun i ↦ ?_
  simp only [β, Pi.basisFun_repr, Submodule.mem_one]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isIntegral_coe, fun hi ↦ ⟨⟨x i, hi⟩, rfl⟩⟩

/-- Every `z_i` belongs to `orthonormalLattice d m`. -/
theorem orthonormalBasisVec_mem (d m : ℕ) [NeZero d] (i : Fin m) :
    orthonormalBasisVec d m i ∈ orthonormalLattice d m := by
  rw [orthonormalLattice]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- `I_m` embeds into `I_{m'}` whenever `m ≤ m'` via zero-padding of coordinates. -/
theorem isRepresentedBy_orthonormalLattice_mono {d m m' : ℕ} [NeZero d] (hle : m ≤ m') :
    IsRepresentedBy (orthonormalSpace d m) (orthonormalLattice d m)
      (orthonormalSpace d m') (orthonormalLattice d m') := by
  let emb : Fin m ↪ Fin m' := Fin.castLEEmb hle
  let f : (Fin m → ImagQuadField d) →ₗ[𝓞 (ImagQuadField d)] (Fin m' → ImagQuadField d) :=
    { toFun x j := if h : j.1 < m then x ⟨j.1, h⟩ else 0
      map_add' x y := funext fun j ↦ by
        simp only [Pi.add_apply]
        by_cases hj : j.1 < m <;> simp [hj]
      map_smul' c x := funext fun j ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]
        by_cases hj : j.1 < m <;> simp [hj] }
  have hf_mem : ∀ x ∈ orthonormalLattice d m, f x ∈ orthonormalLattice d m' := fun x hx ↦ by
    rw [mem_orthonormalLattice_iff] at hx ⊢
    intro j
    change IsIntegral ℤ (if h : j.1 < m then x ⟨j.1, h⟩ else 0)
    split_ifs with hj
    · exact hx ⟨j.1, hj⟩
    · exact isIntegral_zero
  refine ⟨{
    toLinearMap := f.restrict hf_mem
    injective := fun x y hxy ↦ Subtype.ext <| funext fun i ↦ by
      have hi := congr_fun (congr_arg Subtype.val hxy) (emb i)
      simpa [f, emb, i.isLt] using hi
    map_form := fun x y ↦ by
      rw [orthonormalSpace_form_apply, orthonormalSpace_form_apply]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [f, emb, i.isLt]
      · intro j _ hj
        have hnot : ¬ j.1 < m := fun hlt ↦ hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
        simp [f, hnot] }⟩

/-- `I_m` is a positive-definite integral Hermitian lattice on `E^m`. -/
theorem isPosDefIntegralLattice_orthonormalLattice (d m : ℕ) [NeZero d] :
    IsPosDefIntegralLattice (orthonormalSpace d m) (orthonormalLattice d m) where
  isLattice := by
    let β := Pi.basisFun (ImagQuadField d) (Fin m)
    have hrange : Set.range (orthonormalBasisVec d m) = Set.range β := by
      ext v; simp [orthonormalBasisVec, β, Pi.basisFun_apply]
    rw [orthonormalLattice, hrange]
    exact (Submodule.isFreeFullLattice_span_range_basis β).isLattice
  form_isIntegral v w hv hw := by
    rw [orthonormalSpace_form_apply]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    let vi : 𝓞 (ImagQuadField d) := ⟨v i, mem_orthonormalLattice_iff.mp hv i⟩
    let wi : 𝓞 (ImagQuadField d) := ⟨w i, mem_orthonormalLattice_iff.mp hw i⟩
    have hprod : v i * star (w i) =
        ((vi * ringConj d wi : 𝓞 (ImagQuadField d)) : ImagQuadField d) := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj]
      rfl
    rw [hprod]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  diag_pos_int v hv hv0 := by
    rw [orthonormalSpace_diagRat_apply]
    have hex : ∃ i : Fin m, v i ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    choose k hk using fun i : Fin m ↦
      exists_nat_norm_eq_of_isIntegral (mem_orthonormalLattice_iff.mp hv i)
    refine ⟨∑ i : Fin m, k i, ?_, ?_⟩
    · have hkpos : 0 < k i₀ := by
        have hpos := norm_imagQuad_pos_of_ne_zero hi₀
        rw [hk i₀] at hpos
        exact_mod_cast hpos
      exact Finset.sum_pos' (fun i _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, hkpos⟩
    · simp_rw [hk]
      push_cast
      rfl

/-- `I_m` packaged as a `PosDefHermitianLattice d`. -/
def bundledOrthonormalLattice (d m : ℕ) [NeZero d] : PosDefHermitianLattice d where
  space := Fin m → ImagQuadField d
  hermitian := orthonormalSpace d m
  lattice := orthonormalLattice d m
  isPosDefIntegral := isPosDefIntegralLattice_orthonormalLattice d m

end OrthonormalLattice

/-! ### 3. Gram Matrix, Scale `𝔰 L`, Volume `𝔳 L`, Discriminant `δ_L`, and Modularity -/

section GramMatrix

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]

/-- Gram matrix `M_L = (h(v_i, v_j))` of a family of vectors `v : ι → V` in `(V, H)` (Section 2,
line 183). -/
def gramMatrix {ι : Type*} (H : HermitianSpace d V) (v : ι → V) :
    Matrix ι ι (ImagQuadField d) :=
  Matrix.of fun i j ↦ H.form (v i) (v j)

/-- Entry evaluation of `gramMatrix H v`. -/
@[simp, grind =]
theorem gramMatrix_apply {ι : Type*} (H : HermitianSpace d V) (v : ι → V) (i j : ι) :
    gramMatrix H v i j = H.form (v i) (v j) := by
  rw [gramMatrix, Matrix.of_apply]

/-- `gramMatrix H v` is conjugate-transpose invariant: `((gramMatrix H v).map star).transpose =
gramMatrix H v`. -/
theorem conjTranspose_gramMatrix {ι : Type*} (H : HermitianSpace d V) (v : ι → V) :
    ((gramMatrix H v).map star).transpose = gramMatrix H v := by
  refine Matrix.ext fun i j ↦ ?_
  simp [gramMatrix_apply, H.hermitian_symm (v i) (v j)]

/-- The determinant of `gramMatrix H v` is fixed by `star`, hence lies in `ℚ`. -/
theorem star_det_gramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace d V) (v : ι → V) :
    star (gramMatrix H v).det = (gramMatrix H v).det := by
  have hmap : ((starRingEnd (ImagQuadField d)).mapMatrix (gramMatrix H v)) =
      (gramMatrix H v).map star := Matrix.ext fun _ _ ↦ rfl
  calc
    star (gramMatrix H v).det
      = (starRingEnd (ImagQuadField d)) (gramMatrix H v).det := rfl
    _ = ((starRingEnd (ImagQuadField d)).mapMatrix (gramMatrix H v)).det :=
        RingHom.map_det (starRingEnd (ImagQuadField d)) (gramMatrix H v)
    _ = ((gramMatrix H v).map star).det := by rw [hmap]
    _ = (((gramMatrix H v).map star).transpose).det := (Matrix.det_transpose _).symm
    _ = (gramMatrix H v).det := by rw [conjTranspose_gramMatrix]

/-- Change-of-basis identity for `gramMatrix`:
`det(gramMatrix H b') = (b.det b' * star (b.det b')) * det(gramMatrix H b)`. -/
theorem det_gramMatrix_changeBasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace d V) (b b' : Basis ι (ImagQuadField d) V) :
    (gramMatrix H b').det =
      (b.det b' * star (b.det b')) * (gramMatrix H b).det := by
  let M : Matrix ι ι (ImagQuadField d) := b.toMatrix b'
  have hgram : gramMatrix H b' = Mᵀ * gramMatrix H b * M.map star := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [gramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    have hsum1 : H.form (b' i) (b' j) =
        ∑ k : ι, H.form ((b.repr (b' i) k) • b k) (b' j) := by
      conv_lhs => rw [← b.sum_repr (b' i)]
      rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    rw [hsum1]
    have hswap :
        ∑ k : ι, (H.form ((b.repr (b' i) k) • b k)) (b' j) =
          ∑ k : ι, ∑ l : ι, M k i * H.form (b k) (b l) * star (M l j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [← b.sum_repr (b' j)]
      rw [LinearMap.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
      dsimp only [M, Basis.toMatrix_apply]
      ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
  have hmap : (starRingEnd (ImagQuadField d)).mapMatrix M = M.map star :=
    Matrix.ext fun _ _ ↦ rfl
  have hstar_det : (M.map star).det = star M.det := by
    rw [← hmap, ← RingHom.map_det (starRingEnd (ImagQuadField d)) M, starRingEnd_apply]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hstar_det]
  change M.det * (gramMatrix H b).det * star M.det =
    (b.det b' * star (b.det b')) * (gramMatrix H b).det
  rw [Basis.det_apply]
  ring

end GramMatrix

section Invariants

variable {d : ℕ} [NeZero d] {V : Type*} [AddCommGroup V] [Module (ImagQuadField d) V]
  [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]

/-- A Hermitian lattice `L` on `V` is *free* (Section 2, line 183) if `L = ∑ i, 𝓞 E · v_i` for some
`E`-basis `v` of `V` (equivalently `L.IsFreeFullLattice E`). -/
def IsFreeHermitianLattice (L : Submodule (𝓞 (ImagQuadField d)) V) : Prop :=
  L.IsFreeFullLattice (ImagQuadField d)

/-- Unfolding characterization of `IsFreeHermitianLattice`. -/
@[simp, grind =]
theorem isFreeHermitianLattice_iff (L : Submodule (𝓞 (ImagQuadField d)) V) :
    IsFreeHermitianLattice L ↔ L.IsFreeFullLattice (ImagQuadField d) := by
  rw [IsFreeHermitianLattice]

private lemma scaleSubmodule_fg (H : HermitianSpace d V)
    {L : Submodule (𝓞 (ImagQuadField d)) V} (hL : L.FG) :
    (Submodule.span (𝓞 (ImagQuadField d))
      {x : ImagQuadField d | ∃ v ∈ L, ∃ w ∈ L, H.form v w = x}).FG := by
  classical
  obtain ⟨s, hs⟩ := hL
  refine ⟨Finset.image₂ (fun v w ↦ H.form v w) s s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_image₂.mp (Finset.mem_coe.mp hx)
    exact Submodule.subset_span ⟨v, hs ▸ Submodule.subset_span hv,
      w, hs ▸ Submodule.subset_span hw, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [← hs] at hv hw
    induction hv using Submodule.span_induction with
    | mem x hx =>
      induction hw using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image₂_of_mem hx hy))
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c y _ hy =>
        have hsmul : H.form x (c • y) = (ringConj d c) • H.form x y := by
          rw [← algebraMap_smul (ImagQuadField d) c y, LinearMap.map_smulₛₗ, starRingEnd_apply]
          simp [Algebra.smul_def, mul_comm, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
        rw [hsmul]
        exact Submodule.smul_mem _ (ringConj d c) hy
    | zero => simp
    | add x₁ x₂ _ _ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
    | smul c x _ hx =>
      rw [← algebraMap_smul (ImagQuadField d) c x, LinearMap.map_smul, LinearMap.smul_apply,
        algebraMap_smul]
      exact Submodule.smul_mem _ c hx

/-- The *scale* `𝔰 L` of a Hermitian lattice `L` (Section 2, line 187): the fractional `𝓞 E`-ideal
generated by `{h(v, w) : v, w ∈ L}` (returning `0` if `L` is not finitely generated). -/
def scaleIdeal (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) :
    FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) := by
  classical
  exact if hL : L.FG then
    ⟨Submodule.span (𝓞 (ImagQuadField d))
      {x : ImagQuadField d | ∃ v ∈ L, ∃ w ∈ L, H.form v w = x},
     FractionalIdeal.isFractional_of_fg (scaleSubmodule_fg H hL)⟩
  else 0

/-- Underlying submodule of `scaleIdeal H L` when `L.FG`. -/
@[simp]
theorem coe_scaleIdeal_of_fg (H : HermitianSpace d V)
    {L : Submodule (𝓞 (ImagQuadField d)) V} (hL : L.FG) :
    (scaleIdeal H L : Submodule (𝓞 (ImagQuadField d)) (ImagQuadField d)) =
      Submodule.span (𝓞 (ImagQuadField d))
        {x : ImagQuadField d | ∃ v ∈ L, ∃ w ∈ L, H.form v w = x} := by
  classical simp only [scaleIdeal, hL, ↓reduceDIte]; rfl

/-- The *volume* `𝔳 L` of a Hermitian lattice `L` on a finite-dimensional Hermitian space `(V, H)`
(Section 2, line 187): `(L.det b) * conjFractionalIdeal (L.det b) *
spanSingleton (det (gramMatrix H b))`, which equals `(𝒜_1 𝒜̄_1) ⋯ (𝒜_n 𝒜̄_n) det(h(v_l, v_{l'}))`
for every pseudo-basis `L = ∑ i, 𝒜_i v_i`. -/
def volumeIdeal [FiniteDimensional (ImagQuadField d) V]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) :
    FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) :=
  let b := Module.finBasis (ImagQuadField d) V
  L.det b * conjFractionalIdeal (L.det b) *
    FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b).det

/-- Basis-independence of `volumeIdeal H L`. -/
theorem volumeIdeal_eq_of_basis [FiniteDimensional (ImagQuadField d) V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (b : Basis ι (ImagQuadField d) V) :
    volumeIdeal H L =
      L.det b * conjFractionalIdeal (L.det b) *
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b).det := by
  let b₀ := Module.finBasis (ImagQuadField d) V
  have e : ι ≃ Fin (Module.finrank (ImagQuadField d) V) :=
    Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b, Fintype.card_fin])
  let b₁ := b.reindex e
  have hdet_re : L.det b₁ = L.det b := Submodule.det_reindex b e L
  have hgram_re : (gramMatrix H b₁).det = (gramMatrix H b).det := by
    have hmat : gramMatrix H b₁ = Matrix.reindex e e (gramMatrix H b) :=
      Matrix.ext fun i j ↦ by simp [b₁, gramMatrix_apply]
    rw [hmat, Matrix.det_reindex_self]
  rw [volumeIdeal, ← hdet_re, ← hgram_re]
  change L.det b₀ * conjFractionalIdeal (L.det b₀) *
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b₀).det =
    L.det b₁ * conjFractionalIdeal (L.det b₁) *
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b₁).det
  rw [Submodule.det_changeBasis b₁ b₀ L, conjFractionalIdeal_mul,
    conjFractionalIdeal_spanSingleton, det_gramMatrix_changeBasis H b₀ b₁]
  calc
    (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (b₀.det b₁) * L.det b₁) *
        (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (star (b₀.det b₁)) *
          conjFractionalIdeal (L.det b₁)) *
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b₀).det
      = L.det b₁ * conjFractionalIdeal (L.det b₁) *
          (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (b₀.det b₁) *
            FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (star (b₀.det b₁)) *
            FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b₀).det) := by ring
    _ = L.det b₁ * conjFractionalIdeal (L.det b₁) *
          FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
            ((b₀.det b₁ * star (b₀.det b₁)) * (gramMatrix H b₀).det) := by
        rw [← map_mul, ← map_mul]

/-- Pseudo-basis formula for `volumeIdeal H L` (Section 2, line 187):
`𝔳 L = (∏ i, 𝒜_i 𝒜̄_i) * det(h(b_i, b_j))` whenever `L = ∑ i, 𝒜_i b_i`. -/
theorem volumeIdeal_eq_prod_of_isPseudoBasis [FiniteDimensional (ImagQuadField d) V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace d V) {L : Submodule (𝓞 (ImagQuadField d)) V} (hL : L.FG)
    (b : Basis ι (ImagQuadField d) V)
    (𝒜 : ι → FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d))
    (hP : Submodule.IsPseudoBasis b (fun i ↦ (𝒜 i : Submodule (𝓞 (ImagQuadField d)) _)) L) :
    volumeIdeal H L =
      (∏ i : ι, (𝒜 i * conjFractionalIdeal (𝒜 i))) *
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (gramMatrix H b).det := by
  rw [volumeIdeal_eq_of_basis H L b, hP.det_eq_prod hL, ← conjFractionalIdealHom_apply,
    map_prod (conjFractionalIdealHom d)]
  simp only [conjFractionalIdealHom_apply, Finset.prod_mul_distrib]

private lemma det_gramMatrix_pos_rat_fin (k : ℕ) :
    ∀ {W : Type*} [AddCommGroup W] [Module (ImagQuadField d) W]
      (HW : HermitianSpace d W), (∀ x : W, x ≠ 0 → 0 < HW.diagRat x) →
      ∀ (bk : Basis (Fin k) (ImagQuadField d) W),
      ∃ q : ℚ, 0 < q ∧ (gramMatrix HW bk).det = (q : ImagQuadField d) := by
  induction k with
  | zero =>
    intro W _ _ HW _ bk
    exact ⟨1, one_pos, by rw [Matrix.det_fin_zero]; simp⟩
  | succ k ih =>
    intro W _ _ HW hpos bk
    set N := gramMatrix HW bk
    let W' := Submodule.span (ImagQuadField d) (Set.range (bk ∘ Fin.succ))
    let HW' : HermitianSpace d W' :=
      { form :=
          { toFun x :=
              { toFun y := HW.form x.1 y.1
                map_add' y₁ y₂ := map_add (HW.form x.1) y₁.1 y₂.1
                map_smul' c y := LinearMap.map_smulₛₗ (HW.form x.1) c y.1 }
            map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
              change HW.form (x₁.1 + x₂.1) y.1 = HW.form x₁.1 y.1 + HW.form x₂.1 y.1
              rw [map_add, LinearMap.add_apply]
            map_smul' c x := LinearMap.ext fun y ↦ by
              change HW.form (c • x.1) y.1 = c * HW.form x.1 y.1
              rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] }
        hermitian_symm x y := HW.hermitian_symm x.1 y.1 }
    have hli' : LinearIndependent (ImagQuadField d) (bk ∘ Fin.succ) :=
      bk.linearIndependent.comp Fin.succ (Fin.succ_injective k)
    let bk' : Basis (Fin k) (ImagQuadField d) W' := Basis.span hli'
    have hgram_sub : gramMatrix HW' bk' = N.submatrix Fin.succ Fin.succ :=
      Matrix.ext fun i j ↦ by
        rw [gramMatrix_apply, Matrix.submatrix_apply]
        change HW.form (bk' i).1 (bk' j).1 = N (Fin.succ i) (Fin.succ j)
        have hi : (bk' i).1 = bk i.succ := Basis.coe_span_apply hli' i
        have hj : (bk' j).1 = bk j.succ := Basis.coe_span_apply hli' j
        rw [hi, hj]
        exact (gramMatrix_apply HW bk i.succ j.succ).symm
    obtain ⟨qM, hqM_pos, hM_det⟩ := ih HW'
      (fun x hx ↦ hpos x.1 (fun h0 ↦ hx (Subtype.ext h0))) bk'
    rw [hgram_sub] at hM_det
    set M := N.submatrix Fin.succ Fin.succ
    let c : Fin (k + 1) → ImagQuadField d := fun i ↦ star (N.adjugate i 0)
    have hc0 : N.adjugate 0 0 = M.det := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix (n := k) N 0 0]
      simp [M]
    have hc_ne : c ≠ 0 := by
      intro hc
      have h0 := congr_fun hc 0
      dsimp only [c] at h0
      rw [hc0, hM_det] at h0
      have hq0 : (qM : ImagQuadField d) = 0 := star_eq_zero.mp h0
      exact hqM_pos.ne' (by simpa using congr_arg QuadraticAlgebra.re hq0)
    let w : W := ∑ i : Fin (k + 1), c i • bk i
    have hw_ne : w ≠ 0 := by
      intro hw
      have hall := Fintype.linearIndependent_iff.mp bk.linearIndependent c hw
      exact hc_ne (funext hall)
    have hw_pos : 0 < HW.diagRat w := hpos w hw_ne
    have hform_w : HW.form w w = (qM : ImagQuadField d) * N.det := by
      have hexpand : HW.form w w =
          ∑ i : Fin (k + 1), c i * (∑ j : Fin (k + 1), N i j * star (c j)) := by
        have hsum1 : HW.form w w = ∑ i : Fin (k + 1), HW.form (c i • bk i) w := by
          have hmap := map_sum HW.form (fun i : Fin (k + 1) ↦ c i • bk i) Finset.univ
          exact (congr_arg (fun f : W →ₗ⋆[ImagQuadField d] ImagQuadField d ↦ f w) hmap).trans
            (by rw [LinearMap.coe_sum, Finset.sum_apply])
        rw [hsum1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => arg 2; dsimp only [w]
        rw [LinearMap.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
        have hNij : HW.form (bk i) (bk j) = N i j := (gramMatrix_apply HW bk i j).symm
        rw [hNij]
        ring
      have hadj : ∀ i : Fin (k + 1),
          (∑ j : Fin (k + 1), N i j * star (c j)) = if i = 0 then N.det else 0 := fun i ↦ by
        have hcol := congr_arg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ImagQuadField d) ↦
          A i 0) (Matrix.mul_adjugate N)
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_boole] at hcol
        simpa [c] using hcol
      rw [hexpand]
      simp only [hadj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [c]
      rw [hc0, hM_det]
      have hstar_qM : star (qM : ImagQuadField d) = (qM : ImagQuadField d) := by
        refine QuadraticAlgebra.ext ?_ ?_ <;> simp
      rw [hstar_qM]
    refine ⟨HW.diagRat w / qM, div_pos hw_pos hqM_pos, ?_⟩
    have hqM_ne : (qM : ImagQuadField d) ≠ 0 := by
      intro h0
      exact hqM_pos.ne' (by simpa using congr_arg QuadraticAlgebra.re h0)
    apply mul_left_cancel₀ hqM_ne
    rw [← hform_w, ← HW.coe_diagRat w]
    push_cast
    exact (mul_div_cancel₀ _ hqM_ne).symm

/-- Positivity of the Gram determinant of any basis on a positive-definite integral Hermitian
lattice space: `(gramMatrix H b).det = (q : E)` for a positive rational `q > 0`. -/
theorem det_gramMatrix_pos_rat
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) (b : Basis ι (ImagQuadField d) V) :
    ∃ q : ℚ, 0 < q ∧ (gramMatrix H b).det = (q : ImagQuadField d) := by
  let e := Fintype.equivFin ι
  obtain ⟨q, hq, hdet⟩ := det_gramMatrix_pos_rat_fin (Fintype.card ι) H
    (fun x hx ↦ hL.diagRat_pos_of_ne_zero hx) (b.reindex e)
  refine ⟨q, hq, ?_⟩
  have hmat : gramMatrix H (b.reindex e) = Matrix.reindex e e (gramMatrix H b) :=
    Matrix.ext fun i j ↦ by simp [gramMatrix_apply]
  rwa [hmat, Matrix.det_reindex_self] at hdet

/-- For every positive-definite integral Hermitian lattice `L` on `(V, H)`, there exists a unique
positive rational number `δ_L` such that `𝔳 L = δ_L 𝓞 E` (Section 2, line 191). -/
theorem exists_unique_discriminant [FiniteDimensional (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) :
    ∃! δ : ℚ, 0 < δ ∧
      volumeIdeal H L =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (δ : ImagQuadField d) := by
  let b := Module.finBasis (ImagQuadField d) V
  have hdet_ne : L.det b ≠ 0 := Submodule.IsLattice.det_ne_zero hL.isLattice b
  obtain ⟨q₁, ⟨hq₁_pos, hq₁_eq⟩, -⟩ := exists_unique_pos_rat_mul_conjFractionalIdeal hdet_ne
  obtain ⟨q₂, hq₂_pos, hq₂_eq⟩ := det_gramMatrix_pos_rat hL b
  let δ : ℚ := q₁ * q₂
  have hδ_pos : 0 < δ := mul_pos hq₁_pos hq₂_pos
  have hvol : volumeIdeal H L =
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (δ : ImagQuadField d) := by
    rw [volumeIdeal_eq_of_basis H L b, hq₁_eq, hq₂_eq, ← map_mul]
    congr 1
    dsimp only [δ]
    push_cast
    rfl
  refine ⟨δ, ⟨hδ_pos, hvol⟩, ?_⟩
  rintro δ' ⟨hδ'_pos, hδ'_eq⟩
  exact (spanSingleton_rat_eq_iff_of_pos hδ'_pos hδ_pos).mp (hδ'_eq.symm.trans hvol)

/-- The *discriminant* `δ_L : ℚ` of a positive-definite integral Hermitian lattice `L` on `(V, H)`
(Section 2, line 191), defined as the unique positive rational generator of `volumeIdeal H L`. -/
def discriminant [FiniteDimensional (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) : ℚ :=
  (exists_unique_discriminant hL).choose

/-- `discriminant hL` is strictly positive. -/
theorem discriminant_pos [FiniteDimensional (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) : 0 < discriminant hL := by
  rw [discriminant]
  exact (exists_unique_discriminant hL).choose_spec.1.1

/-- Defining equation `𝔳 L = δ_L 𝓞 E` for `discriminant hL`. -/
theorem volumeIdeal_eq_spanSingleton_discriminant [FiniteDimensional (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) :
    volumeIdeal H L =
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
        ((discriminant hL : ℚ) : ImagQuadField d) := by
  rw [discriminant]
  exact (exists_unique_discriminant hL).choose_spec.1.2

/-- Uniqueness characterization of `discriminant hL`: `discriminant hL = δ` iff `0 < δ` and
`volumeIdeal H L = spanSingleton δ`. -/
theorem discriminant_eq_iff [FiniteDimensional (ImagQuadField d) V]
    {H : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    (hL : IsPosDefIntegralLattice H L) {δ : ℚ} :
    discriminant hL = δ ↔
      0 < δ ∧
        volumeIdeal H L =
          FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (δ : ImagQuadField d) :=
  ⟨fun h ↦ h ▸ ⟨discriminant_pos hL, volumeIdeal_eq_spanSingleton_discriminant hL⟩,
   fun h ↦ by
     rw [discriminant]
     exact ((exists_unique_discriminant hL).choose_spec.2 δ h).symm⟩

/-- `L` is `ℐ`-*modular* (Section 2, line 193) for an `𝓞 E`-ideal `ℐ` if `𝔰 L = ℐ` and
`𝔳 L = ℐ ^ finrank E V`. -/
def IsModular [FiniteDimensional (ImagQuadField d) V]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V)
    (ℐ : Ideal (𝓞 (ImagQuadField d))) : Prop :=
  scaleIdeal H L = (ℐ : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) ∧
    volumeIdeal H L =
      (ℐ : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) ^
        Module.finrank (ImagQuadField d) V

/-- `L` is *unimodular* (Section 2, line 193) if `L` is `𝓞 E`-modular (`𝔰 L = 𝓞 E` and
`𝔳 L = 𝓞 E`). -/
def IsUnimodular [FiniteDimensional (ImagQuadField d) V]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) : Prop :=
  IsModular H L 1

/-- Unfolding characterization of `IsUnimodular`. -/
@[simp]
theorem isUnimodular_iff [FiniteDimensional (ImagQuadField d) V]
    (H : HermitianSpace d V) (L : Submodule (𝓞 (ImagQuadField d)) V) :
    IsUnimodular H L ↔ scaleIdeal H L = 1 ∧ volumeIdeal H L = 1 := by
  simp [IsUnimodular, IsModular]

end Invariants

end Papers.arxiv_2111_10825
