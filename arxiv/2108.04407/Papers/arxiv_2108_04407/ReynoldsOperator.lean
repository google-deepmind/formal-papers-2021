module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Reynolds $n$-Lie
   algebras and NS-$n$-Lie algebras", arXiv:2108.04407 (v2), https://arxiv.org/abs/2108.04407,
   DOI: https://doi.org/10.1080/00927872.2022.2113403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FilippovAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Reynolds Operators and Derivations on Filippov Algebras

Formalization of Section 2.1 (`main.tex`, lines 379–551) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Given an $n$-ary Filippov ($n$-Lie) algebra `L` over a commutative ring `K`, we formalize
Reynolds operators, Reynolds $n$-Lie algebras, homomorphisms of Reynolds operators, the induced
Filippov bracket `[-, …, -]_R` and its replicating Reynolds property, the correspondence between
invertible Reynolds operators and shifted derivations `D + (n - 1)⁻¹ • id`, the power-series and
locally nilpotent derivation constructions of Reynolds operators, and a concrete non-scalar
Reynolds operator on the 4-dimensional non-abelian determinant $3$-Lie algebra `DetFilippov ℝ 3`.

## Main declarations
- `Papers.arxiv_2108_04407.IsReynoldsOperator`, `Papers.arxiv_2108_04407.ReynoldsOperator`,
  `Papers.arxiv_2108_04407.ReynoldsFilippovAlgebra`
- `Papers.arxiv_2108_04407.IsReynoldsHom`, `Papers.arxiv_2108_04407.ReynoldsHom`
- `Papers.arxiv_2108_04407.reynoldsInducedBracket`,
  `Papers.arxiv_2108_04407.bracket_comp_eq_map_reynoldsInducedBracket`,
  `Papers.arxiv_2108_04407.reynoldsInducedBracket_filippov`,
  `Papers.arxiv_2108_04407.reynoldsInducedFilippovAlgebra`,
  `Papers.arxiv_2108_04407.ReynoldsInduced`,
  `Papers.arxiv_2108_04407.ReynoldsOperator.induced`,
  `Papers.arxiv_2108_04407.ReynoldsOperator.inducedReynoldsHom`
- `Papers.arxiv_2108_04407.isDerivation_symm_sub_smul_id`,
  `Papers.arxiv_2108_04407.isDerivation_symm_sub_inv_smul_id`
- `Papers.arxiv_2108_04407.isReynoldsOperator_symm_of_eq_add_smul_id`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_symm_of_eq_add_inv_smul_id`
- `Papers.arxiv_2108_04407.reynoldsOfHasSum`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_reynoldsOfHasSum`,
  `Papers.arxiv_2108_04407.reynoldsOfDerivationHasSum`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_reynoldsOfDerivationHasSum`,
  `Papers.arxiv_2108_04407.reynoldsOfSummableDerivation`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_reynoldsOfSummableDerivation`,
  `Papers.arxiv_2108_04407.reynoldsOfLocallyNilpotentDerivation`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_reynoldsOfLocallyNilpotentDerivation`
- `Papers.arxiv_2108_04407.det3ReynoldsOperator`,
  `Papers.arxiv_2108_04407.det3ReynoldsFilippovAlgebra`,
  `Papers.arxiv_2108_04407.det3ReynoldsOperator_ne_smul_id`

## Source correspondence
- Definition 2.4 (``, `main.tex` L437–444): `IsReynoldsOperator`,
  `ReynoldsOperator`, `ReynoldsFilippovAlgebra`.
- Definition 2.5 (``, `main.tex` L446–459): `IsReynoldsHom`, `ReynoldsHom`.
- Theorem 2.6 (``, ``, `main.tex` L461–501):
  `reynoldsInducedBracket`, `bracket_comp_eq_map_reynoldsInducedBracket` (Item (a)),
  `reynoldsInducedBracket_filippov`, `reynoldsInducedFilippovAlgebra`, `ReynoldsInduced`
  (Item (b)), `isReynoldsOperator_reynoldsInducedFilippovAlgebra`, `ReynoldsOperator.induced`
  (Item (c)), `ReynoldsOperator.inducedReynoldsHom` (Item (d)).
- Proposition 2.7 (`main.tex` L504–519): `isDerivation_symm_sub_smul_id`,
  `isDerivation_symm_sub_inv_smul_id`.
- Proposition 2.8 (`main.tex` L522–539): `isReynoldsOperator_symm_of_eq_add_smul_id`,
  `isReynoldsOperator_symm_of_eq_add_inv_smul_id`.
- Proposition 2.9 & locally nilpotent specialization (``, `main.tex`
  L542–550): `reynoldsOfHasSum`, `isReynoldsOperator_reynoldsOfHasSum`,
  `reynoldsOfDerivationHasSum`, `isReynoldsOperator_reynoldsOfDerivationHasSum`,
  `reynoldsOfSummableDerivation`, `isReynoldsOperator_reynoldsOfSummableDerivation`,
  `reynoldsOfLocallyNilpotentDerivation`,
  `isReynoldsOperator_reynoldsOfLocallyNilpotentDerivation`,
  `isReynoldsOperator_sum_of_pow_eq_zero`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_04407

open Algebra
open scoped Topology Matrix

/-! ### 1. Reynolds Operators and Reynolds $n$-Lie Algebras (``) -/

section ReynoldsDefs
variable (K : Type*) (n : ℕ) {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- A `K`-linear endomorphism `R : L →ₗ[K] L` on an `n`-ary Filippov algebra `L` is a Reynolds
operator if for every `n`-tuple `x : Fin n → L`,
`[R x₁, …, R xₙ] = ∑ i, (-1)^(n - 1 - i) • R [R x₁, …, x̂ᵢ, …, R xₙ, xᵢ] - R [R x₁, …, R xₙ]`. -/
def IsReynoldsOperator (R : L →ₗ[K] L) : Prop :=
  ∀ x : Fin n → L,
    FilippovAlgebra.bracket K (R ∘ x) =
      ∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
        R (FilippovAlgebra.bracket K (R ∘ x))

/-- Definitional unfolding of `IsReynoldsOperator`. -/
theorem isReynoldsOperator_def (R : L →ₗ[K] L) :
    IsReynoldsOperator K n R =
      ∀ x : Fin n → L,
        FilippovAlgebra.bracket K (R ∘ x) =
          ∑ i : Fin n,
            (-1 : K) ^ (n - 1 - i.val) •
              R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
            R (FilippovAlgebra.bracket K (R ∘ x)) := by rfl

@[simp, grind =]
theorem isReynoldsOperator_iff {R : L →ₗ[K] L} :
    IsReynoldsOperator K n R ↔
      ∀ x : Fin n → L,
        FilippovAlgebra.bracket K (R ∘ x) =
          ∑ i : Fin n,
            (-1 : K) ^ (n - 1 - i.val) •
              R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
            R (FilippovAlgebra.bracket K (R ∘ x)) := by rfl

variable {K n}

/-- Characterization of `IsReynoldsOperator` in slot-replacement (`Function.update`) form:
`[R x₁, …, R xₙ] = ∑ i, R [R x₁, …, xᵢ, …, R xₙ] - R [R x₁, …, R xₙ]`. -/
theorem isReynoldsOperator_iff_update {R : L →ₗ[K] L} :
    IsReynoldsOperator K n R ↔
      ∀ x : Fin n → L,
        FilippovAlgebra.bracket K (R ∘ x) =
          ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
            R (FilippovAlgebra.bracket K (R ∘ x)) := by
  rw [isReynoldsOperator_iff]
  refine forall_congr' fun x ↦ ?_
  have hsum : (∑ i : Fin n,
      (-1 : K) ^ (n - 1 - i.val) •
        R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)))) =
      ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, FilippovAlgebra.smul_bracket_snocRemoveNth]
  rw [hsum]

/-- Signed omitted-slot identity for a Reynolds operator `R` evaluated at `x`. -/
theorem IsReynoldsOperator.bracket_comp_eq {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) =
      ∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
        R (FilippovAlgebra.bracket K (R ∘ x)) :=
  hR x

/-- Slot-replacement identity for a Reynolds operator `R` evaluated at `x`. -/
theorem IsReynoldsOperator.bracket_comp_eq_update {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) =
      ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
        R (FilippovAlgebra.bracket K (R ∘ x)) :=
  isReynoldsOperator_iff_update.mp hR x

/-- For positive arity `1 ≤ n`, the zero linear map is a Reynolds operator on any `n`-ary
Filippov algebra. -/
theorem isReynoldsOperator_zero (hn : 1 ≤ n) : IsReynoldsOperator K n (0 : L →ₗ[K] L) := by
  rw [isReynoldsOperator_iff_update]
  intro x
  have hzero : FilippovAlgebra.bracket K ((0 : L →ₗ[K] L) ∘ x) = 0 :=
    (FilippovAlgebra.bracket K).map_coord_zero ⟨0, hn⟩ rfl
  simp [hzero]

/-- For positive arity `1 ≤ n`, scalar multiplication by `(n : K) - 1` is a Reynolds operator on
any `n`-ary Filippov algebra. -/
theorem isReynoldsOperator_sub_one_smul_id (hn : 1 ≤ n) :
    IsReynoldsOperator K n (((n : K) - 1) • (LinearMap.id : L →ₗ[K] L)) := by
  rw [isReynoldsOperator_iff_update]
  intro x
  set c : K := (n : K) - 1
  have hcomp : ⇑(c • (LinearMap.id : L →ₗ[K] L)) ∘ x = fun i ↦ c • x i := by
    ext i; simp
  have hall : FilippovAlgebra.bracket K (fun i ↦ c • x i) =
      c ^ n • FilippovAlgebra.bracket K x := by
    simpa [Finset.prod_const, Finset.card_fin] using
      (FilippovAlgebra.bracket K).map_smul_univ (fun _ : Fin n ↦ c) x
  have hupd (i : Fin n) :
      FilippovAlgebra.bracket K (Function.update (fun j ↦ c • x j) i (x i)) =
        c ^ (n - 1) • FilippovAlgebra.bracket K x := by
    have heq : Function.update (fun j ↦ c • x j) i (x i) =
        fun j ↦ (Function.update (fun _ : Fin n ↦ c) i 1 j) • x j := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [*]
    have hprod : (∏ j : Fin n, Function.update (fun _ : Fin n ↦ c) i 1 j) = c ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        one_mul]
      have herase : (∏ j ∈ Finset.univ.erase i, Function.update (fun _ : Fin n ↦ c) i 1 j) =
          ∏ _j ∈ Finset.univ.erase i, c :=
        Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
    rw [heq, (FilippovAlgebra.bracket K).map_smul_univ, hprod]
  rw [hcomp, hall]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, hupd, smul_smul, ← pow_succ',
    Nat.sub_add_cancel hn, Finset.sum_const, Finset.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, ← sub_smul]
  congr 1
  simp only [c]
  ring

/-- On any binary (`n = 2`) Filippov algebra, the identity map is a Reynolds operator. -/
theorem isReynoldsOperator_id {L₂ : Type*} [AddCommGroup L₂] [Module K L₂]
    [FilippovAlgebra K 2 L₂] : IsReynoldsOperator K 2 (LinearMap.id : L₂ →ₗ[K] L₂) := by
  have h := isReynoldsOperator_sub_one_smul_id (K := K) (L := L₂) (n := 2) (by omega)
  have h1 : (((2 : ℕ) : K) - 1) • (LinearMap.id : L₂ →ₗ[K] L₂) = LinearMap.id := by
    norm_num
  rwa [h1] at h

end ReynoldsDefs

/-- Bundled `K`-linear Reynolds operator on an `n`-ary Filippov algebra `L`. -/
structure ReynoldsOperator (K : Type*) (n : ℕ) (L : Type*) [CommRing K]
    [AddCommGroup L] [Module K L] [FilippovAlgebra K n L] extends L →ₗ[K] L where
  /-- The underlying linear map satisfies the Reynolds operator identity. -/
  isReynolds' : IsReynoldsOperator K n toLinearMap

namespace ReynoldsOperator
section Basic
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Coercion of a bundled `ReynoldsOperator` to a function `L → L`. -/
instance : FunLike (ReynoldsOperator K n L) L L where
  coe R := R.toFun
  coe_injective R₁ R₂ h := by
    cases R₁; cases R₂; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for bundled `ReynoldsOperator`s. -/
instance : LinearMapClass (ReynoldsOperator K n L) K L L where
  map_add R := R.map_add'
  map_smulₛₗ R := R.map_smul'

@[simp]
theorem coe_toLinearMap (R : ReynoldsOperator K n L) : ⇑R.toLinearMap = R := by rfl

@[simp, grind =]
theorem toLinearMap_apply (R : ReynoldsOperator K n L) (x : L) : R.toLinearMap x = R x := by rfl

@[simp]
theorem coe_mk (f : L →ₗ[K] L) (hf : IsReynoldsOperator K n f) : ⇑(mk f hf) = f := by rfl

@[ext]
theorem ext {R₁ R₂ : ReynoldsOperator K n L} (h : ∀ x, R₁ x = R₂ x) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h

/-- The underlying linear map of `R : ReynoldsOperator K n L` satisfies `IsReynoldsOperator`. -/
theorem isReynolds (R : ReynoldsOperator K n L) : IsReynoldsOperator K n R.toLinearMap :=
  R.isReynolds'

/-- Signed omitted-slot Reynolds identity for `R : ReynoldsOperator K n L`. -/
theorem bracket_comp_eq (R : ReynoldsOperator K n L) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) =
      ∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          R (FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
        R (FilippovAlgebra.bracket K (R ∘ x)) :=
  R.isReynolds.bracket_comp_eq x

/-- Slot-replacement Reynolds identity for `R : ReynoldsOperator K n L`. -/
theorem bracket_comp_eq_update (R : ReynoldsOperator K n L) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) =
      ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
        R (FilippovAlgebra.bracket K (R ∘ x)) :=
  R.isReynolds.bracket_comp_eq_update x

variable (K L) in
/-- Zero Reynolds operator on an `n`-ary Filippov algebra when `1 ≤ n`. -/
def zero (hn : 1 ≤ n) : ReynoldsOperator K n L where
  toLinearMap := 0
  isReynolds' := isReynoldsOperator_zero hn

@[simp, grind =]
theorem zero_apply (hn : 1 ≤ n) (x : L) : zero K L hn x = 0 := by rfl

end Basic
end ReynoldsOperator

/-- A Reynolds `n`-Lie algebra `(L, [-, …, -], R)` over `K` bundles an `n`-ary `FilippovAlgebra`
structure on `L` together with a `K`-linear Reynolds operator `reynolds : L →ₗ[K] L`. -/
structure ReynoldsFilippovAlgebra (K : Type*) (n : ℕ) (L : Type*)
    [CommRing K] [AddCommGroup L] [Module K L] extends FilippovAlgebra K n L where
  /-- Underlying `K`-linear Reynolds operator on `L`. -/
  reynolds : L →ₗ[K] L
  /-- Proof that `reynolds` satisfies the `n`-ary Reynolds identity with respect to `bracket`. -/
  isReynolds : @IsReynoldsOperator K n L _ _ _ toFilippovAlgebra reynolds

namespace ReynoldsFilippovAlgebra
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]

/-- Extract the bundled `ReynoldsOperator` from `A : ReynoldsFilippovAlgebra K n L`. -/
def toReynoldsOperator (A : ReynoldsFilippovAlgebra K n L) :
    @ReynoldsOperator K n L _ _ _ A.toFilippovAlgebra :=
  let _ : FilippovAlgebra K n L := A.toFilippovAlgebra
  { toLinearMap := A.reynolds, isReynolds' := A.isReynolds }

end ReynoldsFilippovAlgebra

/-! ### 2. Homomorphisms of Reynolds Operators (``) -/

section ReynoldsHomDefs
variable (K : Type*) (n : ℕ) {L₁ L₂ : Type*} [CommRing K]
  [AddCommGroup L₁] [Module K L₁] [FilippovAlgebra K n L₁]
  [AddCommGroup L₂] [Module K L₂] [FilippovAlgebra K n L₂]

/-- Predicate asserting that a pair `(φ, ψ)` of an `n`-ary Filippov algebra homomorphism
`φ : FilippovHom K n L₁ L₂` and a `K`-linear map `ψ : L₁ →ₗ[K] L₂` intertwines `R₁` and `R₂` via
`φ ∘ R₁ = R₂ ∘ ψ`. -/
def IsReynoldsHom (R₁ : L₁ →ₗ[K] L₁) (R₂ : L₂ →ₗ[K] L₂)
    (φ : FilippovHom K n L₁ L₂) (ψ : L₁ →ₗ[K] L₂) : Prop :=
  φ.toLinearMap ∘ₗ R₁ = R₂ ∘ₗ ψ

/-- Definitional unfolding of `IsReynoldsHom`. -/
theorem isReynoldsHom_def (R₁ : L₁ →ₗ[K] L₁) (R₂ : L₂ →ₗ[K] L₂)
    (φ : FilippovHom K n L₁ L₂) (ψ : L₁ →ₗ[K] L₂) :
    IsReynoldsHom K n R₁ R₂ φ ψ = (φ.toLinearMap ∘ₗ R₁ = R₂ ∘ₗ ψ) := by rfl

@[simp, grind =]
theorem isReynoldsHom_iff {R₁ : L₁ →ₗ[K] L₁} {R₂ : L₂ →ₗ[K] L₂}
    {φ : FilippovHom K n L₁ L₂} {ψ : L₁ →ₗ[K] L₂} :
    IsReynoldsHom K n R₁ R₂ φ ψ ↔ φ.toLinearMap ∘ₗ R₁ = R₂ ∘ₗ ψ := by rfl

/-- Pointwise characterization of `IsReynoldsHom`. -/
theorem isReynoldsHom_iff_apply {R₁ : L₁ →ₗ[K] L₁} {R₂ : L₂ →ₗ[K] L₂}
    {φ : FilippovHom K n L₁ L₂} {ψ : L₁ →ₗ[K] L₂} :
    IsReynoldsHom K n R₁ R₂ φ ψ ↔ ∀ x : L₁, φ (R₁ x) = R₂ (ψ x) :=
  LinearMap.ext_iff

/-- A homomorphism of Reynolds operators from `(L₁, R₁)` to `(L₂, R₂)` consists of a Filippov
algebra homomorphism `algebraHom : FilippovHom K n L₁ L₂` (`φ`) and a `K`-linear map
`linearMap : L₁ →ₗ[K] L₂` (`ψ`) making the square `φ ∘ R₁ = R₂ ∘ ψ` commute. -/
structure ReynoldsHom (R₁ : L₁ →ₗ[K] L₁) (R₂ : L₂ →ₗ[K] L₂) where
  /-- Underlying `n`-ary Filippov algebra homomorphism `φ`. -/
  algebraHom : FilippovHom K n L₁ L₂
  /-- Accompanying `K`-linear map `ψ`. -/
  linearMap : L₁ →ₗ[K] L₂
  /-- Commutative diagram condition `φ ∘ R₁ = R₂ ∘ ψ`. -/
  comm : algebraHom.toLinearMap ∘ₗ R₁ = R₂ ∘ₗ linearMap

end ReynoldsHomDefs

namespace ReynoldsHom
section Basic
variable {K : Type*} {n : ℕ} {L₁ L₂ L₃ L₄ : Type*} [CommRing K]
  [AddCommGroup L₁] [Module K L₁] [FilippovAlgebra K n L₁]
  [AddCommGroup L₂] [Module K L₂] [FilippovAlgebra K n L₂]
  [AddCommGroup L₃] [Module K L₃] [FilippovAlgebra K n L₃]
  [AddCommGroup L₄] [Module K L₄] [FilippovAlgebra K n L₄]
  {R₁ : L₁ →ₗ[K] L₁} {R₂ : L₂ →ₗ[K] L₂} {R₃ : L₃ →ₗ[K] L₃} {R₄ : L₄ →ₗ[K] L₄}

@[ext]
theorem ext {f g : ReynoldsHom K n R₁ R₂}
    (h₁ : f.algebraHom = g.algebraHom) (h₂ : f.linearMap = g.linearMap) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

@[simp, grind =]
theorem comm_apply (f : ReynoldsHom K n R₁ R₂) (x : L₁) :
    f.algebraHom (R₁ x) = R₂ (f.linearMap x) :=
  congr($f.comm x)

/-- Every `f : ReynoldsHom K n R₁ R₂` satisfies `IsReynoldsHom`. -/
theorem isReynoldsHom (f : ReynoldsHom K n R₁ R₂) :
    IsReynoldsHom K n R₁ R₂ f.algebraHom f.linearMap :=
  f.comm

variable (K n) in
/-- Identity homomorphism `(id, id)` of a Reynolds operator `R`. -/
protected def id (R : L₁ →ₗ[K] L₁) : ReynoldsHom K n R R where
  algebraHom := FilippovHom.id K n L₁
  linearMap := LinearMap.id
  comm := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem id_algebraHom (R : L₁ →ₗ[K] L₁) :
    (ReynoldsHom.id K n R).algebraHom = FilippovHom.id K n L₁ := by rfl

@[simp]
theorem id_linearMap (R : L₁ →ₗ[K] L₁) :
    (ReynoldsHom.id K n R).linearMap = LinearMap.id := by rfl

/-- Composition of homomorphisms of Reynolds operators. -/
def comp (g : ReynoldsHom K n R₂ R₃) (f : ReynoldsHom K n R₁ R₂) :
    ReynoldsHom K n R₁ R₃ where
  algebraHom := g.algebraHom.comp f.algebraHom
  linearMap := g.linearMap ∘ₗ f.linearMap
  comm := by
    ext x
    simp only [FilippovHom.toLinearMap_comp, LinearMap.comp_apply, FilippovHom.toLinearMap_apply,
      f.comm_apply, g.comm_apply]

@[simp]
theorem comp_algebraHom (g : ReynoldsHom K n R₂ R₃) (f : ReynoldsHom K n R₁ R₂) :
    (g.comp f).algebraHom = g.algebraHom.comp f.algebraHom := by rfl

@[simp]
theorem comp_linearMap (g : ReynoldsHom K n R₂ R₃) (f : ReynoldsHom K n R₁ R₂) :
    (g.comp f).linearMap = g.linearMap ∘ₗ f.linearMap := by rfl

@[simp]
theorem comp_id (f : ReynoldsHom K n R₁ R₂) : f.comp (ReynoldsHom.id K n R₁) = f := by rfl

@[simp]
theorem id_comp (f : ReynoldsHom K n R₁ R₂) : (ReynoldsHom.id K n R₂).comp f = f := by rfl

/-- Associativity of composition of `ReynoldsHom`s. -/
theorem comp_assoc (h : ReynoldsHom K n R₃ R₄) (g : ReynoldsHom K n R₂ R₃)
    (f : ReynoldsHom K n R₁ R₂) : (h.comp g).comp f = h.comp (g.comp f) := by rfl

end Basic
end ReynoldsHom

/-! ### 3. Induced Filippov Bracket and Replicating Property (``) -/

section InducedBracket
variable (K : Type*) {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

private theorem reynoldsInducedRaw_eq (R : L →ₗ[K] L) (x : Fin n → L) :
    (∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)) -
      FilippovAlgebra.bracket K (R ∘ x)) =
    ((∑ i : Fin n,
        (FilippovAlgebra.bracket K).toMultilinearMap.compLinearMap
          (fun m : Fin n ↦ if m = i then (LinearMap.id : L →ₗ[K] L) else R)) -
      ((FilippovAlgebra.bracket K).compLinearMap R).toMultilinearMap :
        (Fin n → L) →ₘₗ[K] L) x := by
  simp only [sub_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap,
    AlternatingMap.compLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun m : Fin n ↦ (if m = i then (LinearMap.id : L →ₗ[K] L) else R) (x m)) =
      Function.update (R ∘ x) i (x i) := by
    ext m; rcases eq_or_ne m i with rfl | hmi <;> simp [*]
  rw [hfun, ← FilippovAlgebra.smul_bracket_snocRemoveNth]

/-- The `n`-ary alternating `K`-multilinear bracket `[-, …, -]_R` induced on `L` by a `K`-linear
endomorphism `R : L →ₗ[K] L`:
`[x₁, …, xₙ]_R = ∑ i, (-1)^(n - 1 - i) • [R x₁, …, x̂ᵢ, …, R xₙ, xᵢ] - [R x₁, …, R xₙ]`. -/
def reynoldsInducedBracket (R : L →ₗ[K] L) : L [⋀^Fin n]→ₗ[K] L where
  toFun x :=
    ∑ i : Fin n,
      (-1 : K) ^ (n - 1 - i.val) •
        FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)) -
    FilippovAlgebra.bracket K (R ∘ x)
  map_update_add' x j u v := by
    simp only [reynoldsInducedRaw_eq K R]
    exact MultilinearMap.map_update_add _ x j u v
  map_update_smul' x j c u := by
    simp only [reynoldsInducedRaw_eq K R]
    exact MultilinearMap.map_update_smul _ x j c u
  map_eq_zero_of_eq' x a b hEq hab := by
    have hsum : (∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) =
        ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ FilippovAlgebra.smul_bracket_snocRemoveNth K i (R ∘ x) (x i)
    rw [hsum]
    have hRx : FilippovAlgebra.bracket K (R ∘ x) = 0 :=
      FilippovAlgebra.bracket_eq_zero_of_eq K (R ∘ x) (congrArg R hEq) hab
    rw [hRx, sub_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : (∑ i ∈ (Finset.univ.erase a).erase b,
        FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      refine FilippovAlgebra.bracket_eq_zero_of_eq K _ ?_ hab
      simp [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hEq]
    have hswap : Function.update (R ∘ x) b (x b) =
        Function.update (R ∘ x) a (x a) ∘ Equiv.swap a b := by
      ext k
      rcases eq_or_ne k a with rfl | hka
      · simp [Function.update_of_ne hab, Function.update_of_ne hab.symm, hEq]
      · rcases eq_or_ne k b with rfl | hkb
        · simp [hEq]
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
    rw [hrest, add_zero, hswap, FilippovAlgebra.bracket_swap K _ hab, add_neg_cancel]

/-- Unapplied coercion formula for `reynoldsInducedBracket`. -/
theorem reynoldsInducedBracket_def (R : L →ₗ[K] L) :
    ⇑(reynoldsInducedBracket K R) = fun x : Fin n → L ↦
      ∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)) -
        FilippovAlgebra.bracket K (R ∘ x) := by rfl

@[simp, grind =]
theorem reynoldsInducedBracket_apply (R : L →ₗ[K] L) (x : Fin n → L) :
    reynoldsInducedBracket K R x =
      ∑ i : Fin n,
        (-1 : K) ^ (n - 1 - i.val) •
          FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)) -
        FilippovAlgebra.bracket K (R ∘ x) := by rfl

/-- Slot-replacement formula for `reynoldsInducedBracket`:
`[x₁, …, xₙ]_R = ∑ i, [R x₁, …, xᵢ, …, R xₙ] - [R x₁, …, R xₙ]`. -/
theorem reynoldsInducedBracket_apply_update (R : L →ₗ[K] L) (x : Fin n → L) :
    reynoldsInducedBracket K R x =
      ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i)) -
        FilippovAlgebra.bracket K (R ∘ x) := by
  rw [reynoldsInducedBracket_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    FilippovAlgebra.smul_bracket_snocRemoveNth K i (R ∘ x) (x i)

variable {K}

/-- A `K`-linear map `R` is a Reynolds operator if and only if it intertwines the induced bracket
with the original Filippov bracket via `[R x₁, …, R xₙ] = R [x₁, …, xₙ]_R`. -/
theorem isReynoldsOperator_iff_reynoldsInducedBracket {R : L →ₗ[K] L} :
    IsReynoldsOperator K n R ↔
      ∀ x : Fin n → L, FilippovAlgebra.bracket K (R ∘ x) = R (reynoldsInducedBracket K R x) := by
  rw [isReynoldsOperator_iff_update]
  refine forall_congr' fun x ↦ ?_
  rw [reynoldsInducedBracket_apply_update, map_sub, map_sum]

/-- If `R` is a Reynolds operator on `L`, then `[R x₁, …, R xₙ] = R [x₁, …, xₙ]_R` for every
`x : Fin n → L`. -/
theorem bracket_comp_eq_map_reynoldsInducedBracket {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) = R (reynoldsInducedBracket K R x) :=
  isReynoldsOperator_iff_reynoldsInducedBracket.mp hR x

/-- Alias in the `IsReynoldsOperator` namespace for `[R x₁, …, R xₙ] = R [x₁, …, xₙ]_R`. -/
theorem IsReynoldsOperator.bracket_comp_eq_map_reynoldsInducedBracket {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) (x : Fin n → L) :
    FilippovAlgebra.bracket K (R ∘ x) = R (reynoldsInducedBracket K R x) :=
  Papers.arxiv_2108_04407.bracket_comp_eq_map_reynoldsInducedBracket hR x

/-- If `R` is a Reynolds operator on `L`, then the induced alternating `n`-ary bracket
`reynoldsInducedBracket K R` satisfies the fundamental `n`-ary Filippov identity in every slot
`k : Fin n`. -/
theorem reynoldsInducedBracket_filippov {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R)
    (x y : Fin n → L) (k : Fin n) :
    reynoldsInducedBracket K R (Function.update x k (reynoldsInducedBracket K R y)) =
      ∑ i : Fin n,
        reynoldsInducedBracket K R
          (Function.update y i (reynoldsInducedBracket K R (Function.update x k (y i)))) := by
  let B := FilippovAlgebra.bracket K (n := n) (L := L)
  let BR := reynoldsInducedBracket K (n := n) R
  have hRB (z : Fin n → L) : R (BR z) = B (R ∘ z) :=
    (bracket_comp_eq_map_reynoldsInducedBracket hR z).symm
  -- Step 1: Expand the LHS by splitting the index `j` at `k`.
  have hLHS : BR (Function.update x k (BR y)) =
      (∑ j : Fin n, B (Function.update (R ∘ x) k (B (Function.update (R ∘ y) j (y j))))) -
        2 • B (Function.update (R ∘ x) k (B (R ∘ y))) +
        ∑ m ∈ Finset.univ.erase k,
          B (Function.update (Function.update (R ∘ x) m (x m)) k (B (R ∘ y))) := by
    have hRz : R ∘ Function.update x k (BR y) = Function.update (R ∘ x) k (B (R ∘ y)) := by
      rw [Function.comp_update, hRB]
    rw [show BR (Function.update x k (BR y)) =
        ∑ j : Fin n, B (Function.update (R ∘ Function.update x k (BR y)) j
          (Function.update x k (BR y) j)) - B (R ∘ Function.update x k (BR y)) from
        reynoldsInducedBracket_apply_update K R _, hRz,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hjk : B (Function.update (Function.update (R ∘ x) k (B (R ∘ y))) k
        (Function.update x k (BR y) k)) =
        (∑ j : Fin n, B (Function.update (R ∘ x) k (B (Function.update (R ∘ y) j (y j))))) -
          B (Function.update (R ∘ x) k (B (R ∘ y))) := by
      rw [Function.update_self, Function.update_idem,
        show BR y = ∑ j : Fin n, B (Function.update (R ∘ y) j (y j)) - B (R ∘ y) from
          reynoldsInducedBracket_apply_update K R y,
        B.map_update_sub, B.map_update_sum]
    have hjne : (∑ m ∈ Finset.univ.erase k,
        B (Function.update (Function.update (R ∘ x) k (B (R ∘ y))) m
          (Function.update x k (BR y) m))) =
        ∑ m ∈ Finset.univ.erase k,
          B (Function.update (Function.update (R ∘ x) m (x m)) k (B (R ∘ y))) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      rw [Function.update_of_ne hmk, Function.update_comm hmk.symm]
    rw [hjk, hjne, two_smul]
    abel
  -- Step 2: Expand each summand `i` on the RHS by splitting at `j = i` and `m = k`.
  have hRHS_term (i : Fin n) :
      BR (Function.update y i (BR (Function.update x k (y i)))) =
        B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (y i)))) +
        (∑ m ∈ Finset.univ.erase k,
          B (Function.update (R ∘ y) i
            (B (Function.update (Function.update (R ∘ x) m (x m)) k (R (y i)))))) -
        2 • B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) +
        ∑ j ∈ Finset.univ.erase i,
          B (Function.update
            (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) j (y j)) := by
    set u := Function.update x k (y i)
    have hRu : R ∘ u = Function.update (R ∘ x) k (R (y i)) := Function.comp_update R x k (y i)
    have hRw : R ∘ Function.update y i (BR u) =
        Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i)))) := by
      rw [Function.comp_update, hRB, hRu]
    have hBRu : BR u = B (Function.update (R ∘ x) k (y i)) +
        (∑ m ∈ Finset.univ.erase k,
          B (Function.update (Function.update (R ∘ x) m (x m)) k (R (y i)))) -
        B (Function.update (R ∘ x) k (R (y i))) := by
      rw [show BR u = ∑ m : Fin n, B (Function.update (R ∘ u) m (u m)) - B (R ∘ u) from
          reynoldsInducedBracket_apply_update K R u, hRu,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hmk0 : B (Function.update (Function.update (R ∘ x) k (R (y i))) k (u k)) =
          B (Function.update (R ∘ x) k (y i)) := by
        simp [u]
      have hmk_ne : (∑ m ∈ Finset.univ.erase k,
          B (Function.update (Function.update (R ∘ x) k (R (y i))) m (u m))) =
          ∑ m ∈ Finset.univ.erase k,
            B (Function.update (Function.update (R ∘ x) m (x m)) k (R (y i))) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        rw [show u m = x m from Function.update_of_ne hmk _ _, Function.update_comm hmk.symm]
      rw [hmk0, hmk_ne]
    rw [show BR (Function.update y i (BR u)) =
        ∑ j : Fin n, B (Function.update (R ∘ Function.update y i (BR u)) j
          (Function.update y i (BR u) j)) - B (R ∘ Function.update y i (BR u)) from
        reynoldsInducedBracket_apply_update K R _, hRw,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hji0 : B (Function.update
        (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) i
          (Function.update y i (BR u) i)) =
        B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (y i)))) +
        (∑ m ∈ Finset.univ.erase k,
          B (Function.update (R ∘ y) i
            (B (Function.update (Function.update (R ∘ x) m (x m)) k (R (y i)))))) -
        B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) := by
      rw [Function.update_self, Function.update_idem, hBRu, B.map_update_sub, B.map_update_add,
        B.map_update_sum]
    have hji_ne : (∑ j ∈ Finset.univ.erase i,
        B (Function.update
          (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) j
          (Function.update y i (BR u) j))) =
        ∑ j ∈ Finset.univ.erase i,
          B (Function.update
            (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) j (y j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hji0, hji_ne, two_smul]
    abel
  -- Step 3: Match the three Filippov identities in `L`.
  have hF1 : B (Function.update (R ∘ x) k (B (R ∘ y))) =
      ∑ i : Fin n, B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) :=
    FilippovAlgebra.filippov K (R ∘ x) (R ∘ y) k
  have hF2 : (∑ m ∈ Finset.univ.erase k,
      B (Function.update (Function.update (R ∘ x) m (x m)) k (B (R ∘ y)))) =
      ∑ i : Fin n, ∑ m ∈ Finset.univ.erase k,
        B (Function.update (R ∘ y) i
          (B (Function.update (Function.update (R ∘ x) m (x m)) k (R (y i))))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact FilippovAlgebra.filippov K (Function.update (R ∘ x) m (x m)) (R ∘ y) k
  have hF3 : (∑ j : Fin n, B (Function.update (R ∘ x) k (B (Function.update (R ∘ y) j (y j))))) =
      (∑ i : Fin n, B (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (y i))))) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        B (Function.update
          (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i))))) j (y j)) := by
    have hsplit : (∑ j : Fin n,
        B (Function.update (R ∘ x) k (B (Function.update (R ∘ y) j (y j))))) =
        ∑ j : Fin n, (B (Function.update (R ∘ y) j (B (Function.update (R ∘ x) k (y j)))) +
          ∑ i ∈ Finset.univ.erase j,
            B (Function.update
              (Function.update (R ∘ y) i (B (Function.update (R ∘ x) k (R (y i)))))
                j (y j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [FilippovAlgebra.filippov K (R ∘ x) (Function.update (R ∘ y) j (y j)) k,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [B]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [Function.update_of_ne hij, Function.update_comm hij.symm]
        rfl
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]
  change BR (Function.update x k (BR y)) = ∑ i : Fin n, BR (Function.update y i (BR _))
  simp_rw [hRHS_term]
  rw [hLHS, hF3, hF1, hF2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

/-- Equip `L` directly with the induced `n`-ary `FilippovAlgebra` structure defined by a Reynolds
operator `R : L →ₗ[K] L`. -/
@[instance_reducible]
def reynoldsInducedFilippovAlgebra {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R) :
    FilippovAlgebra K n L where
  bracket := reynoldsInducedBracket K R
  filippov_top := reynoldsInducedBracket_filippov hR

/-- Bracket of `reynoldsInducedFilippovAlgebra hR` equals `reynoldsInducedBracket K R`. -/
theorem reynoldsInducedFilippovAlgebra_bracket {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R) :
    @FilippovAlgebra.bracket K n L _ _ _ (reynoldsInducedFilippovAlgebra hR) =
      reynoldsInducedBracket K R := by rfl

/-- Replicating property on `reynoldsInducedFilippovAlgebra hR`: `R` remains a Reynolds operator
with respect to the induced `n`-ary Filippov bracket `[-, …, -]_R`. -/
theorem isReynoldsOperator_reynoldsInducedFilippovAlgebra {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) :
    @IsReynoldsOperator K n L _ _ _ (reynoldsInducedFilippovAlgebra hR) R := by
  rw [@isReynoldsOperator_iff_update K n L _ _ _ (reynoldsInducedFilippovAlgebra hR) R]
  intro x
  change reynoldsInducedBracket K R (R ∘ x) =
    ∑ i : Fin n, R (reynoldsInducedBracket K R (Function.update (R ∘ x) i (x i))) -
      R (reynoldsInducedBracket K R (R ∘ x))
  nth_rw 1 [reynoldsInducedBracket_apply_update]
  rw [← bracket_comp_eq_map_reynoldsInducedBracket hR (R ∘ x)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← bracket_comp_eq_map_reynoldsInducedBracket hR (Function.update (R ∘ x) i (x i)),
    Function.comp_update]
  rfl

end InducedBracket

/-- Replicating construction on `ReynoldsFilippovAlgebra`: replacing the bracket of `(L, [-], R)`
by `[-]_R` yields a new `ReynoldsFilippovAlgebra` with the same operator `R`. -/
def ReynoldsFilippovAlgebra.induced {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] (A : ReynoldsFilippovAlgebra K n L) :
    ReynoldsFilippovAlgebra K n L :=
  let _ : FilippovAlgebra K n L := A.toFilippovAlgebra
  { toFilippovAlgebra := reynoldsInducedFilippovAlgebra A.isReynolds
    reynolds := A.reynolds
    isReynolds := isReynoldsOperator_reynoldsInducedFilippovAlgebra A.isReynolds }

/-- Type wrapper equipping `L` with the `n`-ary `FilippovAlgebra` structure `[-, …, -]_R` induced
by a bundled Reynolds operator `R : ReynoldsOperator K n L`. -/
structure ReynoldsInduced {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    (R : ReynoldsOperator K n L) where
  /-- Wrap an element of `L` in `ReynoldsInduced R`. -/
  ofOrig ::
  /-- Underlying element of `L`. -/
  val : L

namespace ReynoldsInduced
section Structure
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L] (R : ReynoldsOperator K n L)

@[ext]
theorem ext {a b : ReynoldsInduced R} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

@[simp]
theorem ofOrig_val (a : ReynoldsInduced R) : ofOrig a.val = a := by rfl

/-- Additive commutative group structure on `ReynoldsInduced R`. -/
instance : AddCommGroup (ReynoldsInduced R) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩
  zsmul k a := ⟨k • a.val⟩
  add_assoc _ _ _ := ext R (add_assoc _ _ _)
  zero_add _ := ext R (zero_add _)
  add_zero _ := ext R (add_zero _)
  nsmul_zero _ := ext R (zero_smul ℕ _)
  nsmul_succ _ _ := ext R (succ_nsmul _ _)
  zsmul_zero' _ := ext R (zero_smul ℤ _)
  zsmul_succ' _ _ := ext R (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext R (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext R (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext R (sub_eq_add_neg _ _)
  add_comm _ _ := ext R (add_comm _ _)

@[simp] theorem val_zero : (0 : ReynoldsInduced R).val = 0 := by rfl
@[simp] theorem val_add (a b : ReynoldsInduced R) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : ReynoldsInduced R) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : ReynoldsInduced R) : (a - b).val = a.val - b.val := by rfl

/-- `K`-module structure on `ReynoldsInduced R`. -/
instance : Module K (ReynoldsInduced R) where
  smul c a := ⟨c • a.val⟩
  one_smul _ := ext R (one_smul K _)
  mul_smul _ _ _ := ext R (mul_smul _ _ _)
  smul_zero _ := ext R (smul_zero _)
  smul_add _ _ _ := ext R (smul_add _ _ _)
  add_smul _ _ _ := ext R (add_smul _ _ _)
  zero_smul _ := ext R (zero_smul K _)

@[simp] theorem val_smul (c : K) (a : ReynoldsInduced R) : (c • a).val = c • a.val := by rfl

/-- Canonical `K`-linear equivalence identifying `L` with `ReynoldsInduced R`. -/
def linearEquiv : L ≃ₗ[K] ReynoldsInduced R where
  toFun := ofOrig
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearEquiv_apply (x : L) : linearEquiv R x = ⟨x⟩ := by rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (a : ReynoldsInduced R) : (linearEquiv R).symm a = a.val := by rfl

@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → ReynoldsInduced R) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (linearEquiv R).symm f s

/-- Canonical `FilippovAlgebra` instance on `ReynoldsInduced R` given by `[-, …, -]_R`. -/
instance instFilippovAlgebra : FilippovAlgebra K n (ReynoldsInduced R) :=
  @FilippovAlgebra.ofLinearEquiv K n L (ReynoldsInduced R) _ _ _
    (reynoldsInducedFilippovAlgebra R.isReynolds) _ _ (linearEquiv R)

@[simp, grind =]
theorem val_bracket (x : Fin n → ReynoldsInduced R) :
    (FilippovAlgebra.bracket K x).val =
      reynoldsInducedBracket K R.toLinearMap (val ∘ x) := by rfl

@[simp, grind =]
theorem bracket_ofOrig (x : Fin n → L) :
    FilippovAlgebra.bracket K (ofOrig (R := R) ∘ x) =
      ⟨reynoldsInducedBracket K R.toLinearMap x⟩ := by rfl

/-- `R` transported as a `K`-linear endomorphism of `ReynoldsInduced R`. -/
def reynoldsLinearMap : ReynoldsInduced R →ₗ[K] ReynoldsInduced R :=
  (linearEquiv R).toLinearMap ∘ₗ R.toLinearMap ∘ₗ (linearEquiv R).symm.toLinearMap

@[simp, grind =]
theorem val_reynoldsLinearMap (a : ReynoldsInduced R) :
    (reynoldsLinearMap R a).val = R a.val := by rfl

/-- `reynoldsLinearMap R` is a Reynolds operator on `ReynoldsInduced R`. -/
theorem isReynoldsOperator : IsReynoldsOperator K n (reynoldsLinearMap R) := by
  rw [isReynoldsOperator_iff_update]
  intro x
  ext
  have hval : val ∘ (reynoldsLinearMap R ∘ x) = R.toLinearMap ∘ (val ∘ x) := rfl
  have hupd (i : Fin n) :
      val ∘ Function.update (reynoldsLinearMap R ∘ x) i (x i) =
        Function.update (R.toLinearMap ∘ (val ∘ x)) i (x i).val := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  have hbase :=
    (@isReynoldsOperator_iff_update K n L _ _ _ (reynoldsInducedFilippovAlgebra R.isReynolds)
      R.toLinearMap).mp (isReynoldsOperator_reynoldsInducedFilippovAlgebra R.isReynolds) (val ∘ x)
  rw [val_sub, val_sum]
  simp_rw [val_reynoldsLinearMap, val_bracket, hval, hupd]
  exact hbase

end Structure
end ReynoldsInduced

namespace ReynoldsOperator
section Induced
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Bundled replicating Reynolds operator on `ReynoldsInduced R`. -/
def induced (R : ReynoldsOperator K n L) : ReynoldsOperator K n (ReynoldsInduced R) where
  toLinearMap := ReynoldsInduced.reynoldsLinearMap R
  isReynolds' := ReynoldsInduced.isReynoldsOperator R

@[simp, grind =]
theorem val_induced_apply (R : ReynoldsOperator K n L) (a : ReynoldsInduced R) :
    (R.induced a).val = R a.val := by rfl

/-- `R` viewed as a homomorphism of `n`-ary Filippov algebras from `ReynoldsInduced R` to `L`. -/
def toInducedFilippovHom (R : ReynoldsOperator K n L) :
    FilippovHom K n (ReynoldsInduced R) L where
  toLinearMap := R.toLinearMap ∘ₗ (ReynoldsInduced.linearEquiv R).symm.toLinearMap
  map_bracket' x :=
    (bracket_comp_eq_map_reynoldsInducedBracket R.isReynolds (ReynoldsInduced.val ∘ x)).symm

@[simp, grind =]
theorem toInducedFilippovHom_apply (R : ReynoldsOperator K n L) (a : ReynoldsInduced R) :
    R.toInducedFilippovHom a = R a.val := by rfl

/-- The pair `(R, R)` forms a `ReynoldsHom` from `(ReynoldsInduced R, R.induced)` to `(L, R)`. -/
def inducedReynoldsHom (R : ReynoldsOperator K n L) :
    ReynoldsHom K n R.induced.toLinearMap R.toLinearMap where
  algebraHom := R.toInducedFilippovHom
  linearMap := R.toLinearMap ∘ₗ (ReynoldsInduced.linearEquiv R).symm.toLinearMap
  comm := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem inducedReynoldsHom_algebraHom (R : ReynoldsOperator K n L) :
    R.inducedReynoldsHom.algebraHom = R.toInducedFilippovHom := by rfl

@[simp, grind =]
theorem inducedReynoldsHom_linearMap_apply (R : ReynoldsOperator K n L)
    (a : ReynoldsInduced R) : R.inducedReynoldsHom.linearMap a = R a.val := by rfl

end Induced
end ReynoldsOperator

/-! ### 4. Invertible Reynolds Operators Induce Derivations -/

section InvertibleReynolds
variable {K : Type*} {n : ℕ} {L : Type*}

/-- If `R : L ≃ₗ[K] L` is an invertible Reynolds operator, then for every `y : Fin n → L`,
`R⁻¹ [y₁, …, yₙ] = ∑ i, [y₁, …, R⁻¹ yᵢ, …, yₙ] - [y₁, …, yₙ]`. -/
theorem IsReynoldsOperator.symm_bracket_eq [CommRing K] [AddCommGroup L] [Module K L]
    [FilippovAlgebra K n L] (R : L ≃ₗ[K] L) (hR : IsReynoldsOperator K n R.toLinearMap)
    (y : Fin n → L) :
    R.symm (FilippovAlgebra.bracket K y) =
      ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update y i (R.symm (y i))) -
        FilippovAlgebra.bracket K y := by
  have hy : ⇑R.toLinearMap ∘ (R.symm ∘ y) = y := by
    ext i; exact R.apply_symm_apply (y i)
  have h := hR.bracket_comp_eq_update (R.symm ∘ y)
  rw [hy] at h
  have happly := congrArg R.symm h
  simp only [map_sub, map_sum, LinearEquiv.coe_coe, R.symm_apply_apply, Function.comp_apply]
    at happly
  exact happly

/-- Over any commutative ring `K` in which `(n : K) - 1` has multiplicative inverse `u`, if
`R : L ≃ₗ[K] L` is an invertible Reynolds operator, then `R⁻¹ - u • id` is a derivation of `L`. -/
theorem isDerivation_symm_sub_smul_id [CommRing K] [AddCommGroup L] [Module K L]
    [FilippovAlgebra K n L] (R : L ≃ₗ[K] L) (hR : IsReynoldsOperator K n R.toLinearMap)
    {u : K} (hu : u * ((n : K) - 1) = 1) :
    FilippovAlgebra.IsDerivation K n (R.symm.toLinearMap - u • LinearMap.id) := by
  rw [FilippovAlgebra.isDerivation_iff]
  intro y
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hR.symm_bracket_eq R y]
  have hsum : (∑ i : Fin n,
      FilippovAlgebra.bracket K (Function.update y i (R.symm (y i) - u • y i))) =
      (∑ i : Fin n, FilippovAlgebra.bracket K (Function.update y i (R.symm (y i)))) -
        ((n : K) * u) • FilippovAlgebra.bracket K y := by
    simp_rw [(FilippovAlgebra.bracket K).map_update_sub,
      (FilippovAlgebra.bracket K).map_update_smul, Function.update_eq_self,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
  rw [hsum, sub_sub]
  congr 1
  calc
    FilippovAlgebra.bracket K y + u • FilippovAlgebra.bracket K y =
        (1 + u) • FilippovAlgebra.bracket K y := by rw [add_smul, one_smul]
    _ = ((n : K) * u) • FilippovAlgebra.bracket K y := by
        congr 1
        linear_combination -hu

/-- Over a field `K` of characteristic zero with `2 ≤ n`, if `R : L ≃ₗ[K] L` is an invertible
Reynolds operator, then `R⁻¹ - ((n : K) - 1)⁻¹ • id` is a derivation of `L`. -/
theorem isDerivation_symm_sub_inv_smul_id [Field K] [CharZero K] [AddCommGroup L] [Module K L]
    [FilippovAlgebra K n L] (hn : 2 ≤ n) (R : L ≃ₗ[K] L)
    (hR : IsReynoldsOperator K n R.toLinearMap) :
    FilippovAlgebra.IsDerivation K n (R.symm.toLinearMap - ((n : K) - 1)⁻¹ • LinearMap.id) := by
  have hne : (n : K) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  exact isDerivation_symm_sub_smul_id R hR (inv_mul_cancel₀ hne)

end InvertibleReynolds

/-! ### 5. Shifted Invertible Derivations Induce Reynolds Operators -/

section ShiftedDerivation
variable {K : Type*} {n : ℕ} {L : Type*}

/-- Over any commutative ring `K` with `u * ((n : K) - 1) = 1`, if `D` is a derivation of `L` and
`P : L ≃ₗ[K] L` equals `D + u • id`, then `P⁻¹` is a Reynolds operator on `L`. -/
theorem isReynoldsOperator_symm_of_eq_add_smul_id [CommRing K] [AddCommGroup L] [Module K L]
    [FilippovAlgebra K n L] {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D)
    {u : K} (hu : u * ((n : K) - 1) = 1) (P : L ≃ₗ[K] L)
    (hP : P.toLinearMap = D + u • LinearMap.id) :
    IsReynoldsOperator K n P.symm.toLinearMap := by
  rw [isReynoldsOperator_iff_update]
  intro x
  set v : Fin n → L := P.symm ∘ x
  have hPv (i : Fin n) : P (v i) = x i := P.apply_symm_apply (x i)
  have hstep : P (FilippovAlgebra.bracket K v) =
      ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update v i (x i)) -
        FilippovAlgebra.bracket K v := by
    have hPapply (w : L) : P w = D w + u • w := by
      simpa only [LinearEquiv.coe_coe, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using congr($hP w)
    have hsum : (∑ i : Fin n, FilippovAlgebra.bracket K (Function.update v i (x i))) =
        (∑ i : Fin n, FilippovAlgebra.bracket K (Function.update v i (D (v i)))) +
          ((n : K) * u) • FilippovAlgebra.bracket K v := by
      simp_rw [← hPv, hPapply, (FilippovAlgebra.bracket K).map_update_add,
        (FilippovAlgebra.bracket K).map_update_smul, Function.update_eq_self,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul K,
        smul_smul]
    rw [hPapply, hD v, hsum, add_sub_assoc]
    congr 1
    calc
      u • FilippovAlgebra.bracket K v = ((n : K) * u - 1) • FilippovAlgebra.bracket K v := by
        congr 1
        linear_combination -hu
      _ = ((n : K) * u) • FilippovAlgebra.bracket K v - FilippovAlgebra.bracket K v := by
        rw [sub_smul, one_smul]
  have hsymm := congrArg P.symm hstep
  simp only [map_sub, map_sum, P.symm_apply_apply] at hsymm
  exact hsymm

/-- Over a field `K` of characteristic zero with `2 ≤ n`, if `D` is a derivation of `L` and
`P : L ≃ₗ[K] L` equals `D + ((n : K) - 1)⁻¹ • id`, then `P⁻¹` is a Reynolds operator on `L`. -/
theorem isReynoldsOperator_symm_of_eq_add_inv_smul_id [Field K] [CharZero K] [AddCommGroup L]
    [Module K L] [FilippovAlgebra K n L] (hn : 2 ≤ n) {D : L →ₗ[K] L}
    (hD : FilippovAlgebra.IsDerivation K n D) (P : L ≃ₗ[K] L)
    (hP : P.toLinearMap = D + ((n : K) - 1)⁻¹ • LinearMap.id) :
    IsReynoldsOperator K n P.symm.toLinearMap := by
  have hne : (n : K) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  exact isReynoldsOperator_symm_of_eq_add_smul_id hD (inv_mul_cancel₀ hne) P hP

end ShiftedDerivation

/-! ### 6. Power-Series and Locally Nilpotent Derivations (``) -/

section SeriesAndNilpotent

private def seriesTerm (K : Type*) (n : ℕ) {L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] (D : L →ₗ[K] L) (m : ℕ) (x : L) : L :=
  (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)

private theorem shifted_seriesTerm_eq {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] (D : L →ₗ[K] L) {u : K} (hu : u * ((n : K) - 1) = 1)
    (m : ℕ) (x : L) :
    (D + u • (LinearMap.id : L →ₗ[K] L)) (seriesTerm K n D m x) =
      u • (seriesTerm K n D m x - seriesTerm K n D (m + 1) x) := by
  have hpow : D ((D ^ m) x) = (D ^ (m + 1)) x := by
    rw [pow_succ', mul_apply_eq_comp]
  simp only [seriesTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    hpow, smul_add, smul_sub, smul_smul]
  have hc1 : (-1 : K) ^ m * ((n : K) - 1) ^ (m + 1) * u =
      u * ((-1 : K) ^ m * ((n : K) - 1) ^ (m + 1)) := by ring
  have hc2 : (-1 : K) ^ m * ((n : K) - 1) ^ (m + 1) =
      -(u * ((-1 : K) ^ (m + 1) * ((n : K) - 1) ^ (m + 1 + 1))) := by
    linear_combination -((-1 : K) ^ m * ((n : K) - 1) ^ (m + 1)) * hu
  rw [hc1, hc2, neg_smul, add_comm, ← sub_eq_add_neg]

private theorem seriesTerm_shifted_eq {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] (D : L →ₗ[K] L) {u : K} (hu : u * ((n : K) - 1) = 1)
    (m : ℕ) (x : L) :
    seriesTerm K n D m ((D + u • (LinearMap.id : L →ₗ[K] L)) x) =
      u • (seriesTerm K n D m x - seriesTerm K n D (m + 1) x) := by
  have hcomm : seriesTerm K n D m ((D + u • (LinearMap.id : L →ₗ[K] L)) x) =
      (D + u • (LinearMap.id : L →ₗ[K] L)) (seriesTerm K n D m x) := by
    simp only [seriesTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, smul_add]
    have hmul : D ^ m * D = D * D ^ m := by rw [← pow_succ, ← pow_succ']
    have hDcomm : (D ^ m) (D x) = D ((D ^ m) x) := by
      simpa only [mul_apply_eq_comp, Function.comp_apply] using congr($hmul x)
    have hsmul : (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • u • (D ^ m) x) =
        u • ((-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) := by
      simp only [smul_smul]
      congr 1
      ring
    rw [hDcomm, hsmul]
  rw [hcomm, shifted_seriesTerm_eq D hu m x]

private theorem shifted_sum_seriesTerm {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] (D : L →ₗ[K] L) {u : K} (hu : u * ((n : K) - 1) = 1)
    (N : ℕ) (x : L) :
    (D + u • (LinearMap.id : L →ₗ[K] L)) (∑ m ∈ Finset.range N, seriesTerm K n D m x) =
      x - u • seriesTerm K n D N x := by
  rw [map_sum]
  simp_rw [shifted_seriesTerm_eq D hu _ x, ← Finset.smul_sum,
    Finset.sum_range_sub' (fun m ↦ seriesTerm K n D m x) N, smul_sub]
  congr 1
  simp only [seriesTerm, pow_zero, zero_add, pow_one, one_apply_eq_self, smul_smul]
  rw [one_mul, hu, one_smul]

private theorem sum_seriesTerm_shifted {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] (D : L →ₗ[K] L) {u : K} (hu : u * ((n : K) - 1) = 1)
    (N : ℕ) (x : L) :
    (∑ m ∈ Finset.range N, seriesTerm K n D m ((D + u • (LinearMap.id : L →ₗ[K] L)) x)) =
      x - u • seriesTerm K n D N x := by
  simp_rw [seriesTerm_shifted_eq D hu _ x, ← Finset.smul_sum,
    Finset.sum_range_sub' (fun m ↦ seriesTerm K n D m x) N, smul_sub]
  congr 1
  simp only [seriesTerm, pow_zero, zero_add, pow_one, one_apply_eq_self, smul_smul]
  rw [one_mul, hu, one_smul]

private def shiftedEquivOfHasSum {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
    [ContinuousConstSMul K L] {D : L →ₗ[K] L} (hD_cont : Continuous D) {u : K}
    (hu : u * ((n : K) - 1) = 1) (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x)) :
    L ≃ₗ[K] L :=
  let P : L →ₗ[K] L := D + u • LinearMap.id
  have hP_cont : Continuous P := hD_cont.add (continuous_const_smul u)
  have hTermZero (x : L) :
      Filter.Tendsto (fun N : ℕ ↦ seriesTerm K n D N x) Filter.atTop (𝓝 0) := by
    have ht : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, seriesTerm K n D m x)
        Filter.atTop (𝓝 (R_fun x)) := (hSum x).tendsto_sum_nat
    have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), seriesTerm K n D m x)
        Filter.atTop (𝓝 (R_fun x)) := ht.comp (Filter.tendsto_add_atTop_nat 1)
    have hsub := ht1.sub ht
    rw [sub_self] at hsub
    simpa only [Finset.sum_range_succ_sub_sum] using hsub
  have hRHS (x : L) :
      Filter.Tendsto (fun N : ℕ ↦ x - u • seriesTerm K n D N x) Filter.atTop (𝓝 x) := by
    simpa only [smul_zero, sub_zero] using
      tendsto_const_nhds.sub ((hTermZero x).const_smul u)
  { P with
    invFun := R_fun
    left_inv := fun x ↦ by
      have h1 : Filter.Tendsto
          (fun N : ℕ ↦ ∑ m ∈ Finset.range N, seriesTerm K n D m (P x))
          Filter.atTop (𝓝 (R_fun (P x))) := (hSum (P x)).tendsto_sum_nat
      simp_rw [P, sum_seriesTerm_shifted D hu _ x] at h1
      exact tendsto_nhds_unique h1 (hRHS x)
    right_inv := fun x ↦ by
      have h1 : Filter.Tendsto
          (fun N : ℕ ↦ P (∑ m ∈ Finset.range N, seriesTerm K n D m x))
          Filter.atTop (𝓝 (P (R_fun x))) :=
        hP_cont.continuousAt.tendsto.comp (hSum x).tendsto_sum_nat
      simp_rw [P, shifted_sum_seriesTerm D hu _ x] at h1
      exact tendsto_nhds_unique h1 (hRHS x) }

/-- Over a commutative ring `K` with `u * ((n : K) - 1) = 1`, if `D` is a continuous `K`-linear
endomorphism of a Hausdorff topological `K`-module `L` and the series
`∑_{m ≥ 0} (-1)^m ((n : K) - 1)^(m + 1) (D^m x)` has sum `R_fun x` for every `x : L`, then `R_fun`
upgrades canonically to a `K`-linear endomorphism of `L` inverting `D + u • id`. -/
def reynoldsOfHasSum {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
    [ContinuousConstSMul K L] {D : L →ₗ[K] L} (hD_cont : Continuous D) {u : K}
    (hu : u * ((n : K) - 1) = 1) (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x)) :
    L →ₗ[K] L :=
  (shiftedEquivOfHasSum hD_cont hu R_fun hSum).symm.toLinearMap

@[simp, grind =]
theorem reynoldsOfHasSum_apply {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
    [ContinuousConstSMul K L] {D : L →ₗ[K] L} (hD_cont : Continuous D) {u : K}
    (hu : u * ((n : K) - 1) = 1) (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x))
    (x : L) :
    reynoldsOfHasSum hD_cont hu R_fun hSum x = R_fun x := by rfl

/-- Over any commutative ring `K` with `u * ((n : K) - 1) = 1`, if `D` is a continuous derivation
of an `n`-ary Filippov algebra `L` over `K` (equipped with a Hausdorff topological `K`-module
structure) and `∑_{m ≥ 0} (-1)^m ((n : K) - 1)^(m + 1) (D^m x)` converges to `R_fun x` for every
`x : L`, then `reynoldsOfHasSum` is a Reynolds operator on `L`. -/
theorem isReynoldsOperator_reynoldsOfHasSum {K : Type*} {n : ℕ} {L : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousConstSMul K L]
    {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D) (hD_cont : Continuous D)
    {u : K} (hu : u * ((n : K) - 1) = 1) (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x)) :
    IsReynoldsOperator K n (reynoldsOfHasSum hD_cont hu R_fun hSum) :=
  isReynoldsOperator_symm_of_eq_add_smul_id hD hu
    (shiftedEquivOfHasSum hD_cont hu R_fun hSum) rfl

/-- Over a characteristic-zero field `K` with `2 ≤ n`, upgrades `R_fun : L → L` witnessing the
pointwise series sum `∑_{m ≥ 0} (-1)^m ((n : K) - 1)^(m + 1) (D^m x)` of a continuous linear map
`D` to a `K`-linear map `L →ₗ[K] L`. -/
def reynoldsOfDerivationHasSum {K : Type*} {n : ℕ} {L : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Module K L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
    [ContinuousConstSMul K L] (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD_cont : Continuous D)
    (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x)) :
    L →ₗ[K] L :=
  have hne : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  reynoldsOfHasSum hD_cont (inv_mul_cancel₀ hne) R_fun hSum

@[simp, grind =]
theorem reynoldsOfDerivationHasSum_apply {K : Type*} {n : ℕ} {L : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Module K L] [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
    [ContinuousConstSMul K L] (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD_cont : Continuous D)
    (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x))
    (x : L) :
    reynoldsOfDerivationHasSum hn hD_cont R_fun hSum x = R_fun x := by rfl

/-- Over a characteristic-zero field `K` with `2 ≤ n`, if `D` is a continuous derivation of `L`
and `∑_{m ≥ 0} (-1)^m ((n : K) - 1)^(m + 1) (D^m x)` has sum `R_fun x` for all `x : L`, then
`reynoldsOfDerivationHasSum` is a Reynolds operator on `L`. -/
theorem isReynoldsOperator_reynoldsOfDerivationHasSum {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousConstSMul K L]
    (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D)
    (hD_cont : Continuous D) (R_fun : L → L)
    (hSum : ∀ x : L,
      HasSum (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) (R_fun x)) :
    IsReynoldsOperator K n (reynoldsOfDerivationHasSum hn hD_cont R_fun hSum) := by
  have hne : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  exact isReynoldsOperator_reynoldsOfHasSum hD hD_cont (inv_mul_cancel₀ hne) R_fun hSum

/-- Over a characteristic-zero field `K` with `2 ≤ n`, the `K`-linear operator
`x ↦ ∑' m : ℕ, (-1)^m • (((n : K) - 1)^(m + 1) • (D^m) x)` associated to a continuous linear map
`D` with pointwise summable power series. -/
noncomputable def reynoldsOfSummableDerivation {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousConstSMul K L]
    (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD_cont : Continuous D)
    (hSum : ∀ x : L,
      Summable (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x))) :
    L →ₗ[K] L :=
  reynoldsOfDerivationHasSum hn hD_cont
    (fun x ↦ ∑' m : ℕ, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x))
    (fun x ↦ (hSum x).hasSum)

@[simp, grind =]
theorem reynoldsOfSummableDerivation_apply {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousConstSMul K L]
    (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD_cont : Continuous D)
    (hSum : ∀ x : L,
      Summable (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x))) (x : L) :
    reynoldsOfSummableDerivation hn hD_cont hSum x =
      ∑' m : ℕ, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x) := by rfl

/-- Over a characteristic-zero field `K` with `2 ≤ n`, if `D` is a continuous derivation of `L`
such that `fun m : ℕ ↦ (-1)^m • (((n : K) - 1)^(m + 1) • (D^m) x)` is summable for every `x : L`,
then `x ↦ ∑' m : ℕ, (-1)^m • (((n : K) - 1)^(m + 1) • (D^m) x)` is a Reynolds operator on `L`. -/
theorem isReynoldsOperator_reynoldsOfSummableDerivation {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousConstSMul K L]
    (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D)
    (hD_cont : Continuous D)
    (hSum : ∀ x : L,
      Summable (fun m : ℕ ↦ (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x))) :
    IsReynoldsOperator K n (reynoldsOfSummableDerivation hn hD_cont hSum) :=
  isReynoldsOperator_reynoldsOfDerivationHasSum hn hD hD_cont _ (fun x ↦ (hSum x).hasSum)

private theorem finsum_seriesTerm_eq_sum_of_pow_eq_zero {K : Type*} {n : ℕ} {L : Type*}
    [CommRing K] [AddCommGroup L] [Module K L] {D : L →ₗ[K] L} {x : L} {M : ℕ}
    (hM : (D ^ M) x = 0) :
    (∑ᶠ m : ℕ, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)) =
      ∑ m ∈ Finset.range M, seriesTerm K n D m x := by
  refine finsum_eq_sum_of_support_subset _ (fun m hm ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  have hmM : M ≤ m := Nat.not_lt.mp hle
  have hzero : (D ^ m) x = 0 := by
    have happ : (D ^ (m - M) * D ^ M) x = (D ^ (m - M)) ((D ^ M) x) := by
      rw [mul_apply_eq_comp]
    rw [← Nat.sub_add_cancel hmM, pow_add, happ, hM, map_zero]
  exact hm (by simp [hzero])

private noncomputable def shiftedEquivOfLocallyNilpotent {K : Type*} {n : ℕ} {L : Type*}
    [CommRing K] [AddCommGroup L] [Module K L] {D : L →ₗ[K] L}
    (hNil : ∀ x : L, ∃ M : ℕ, (D ^ M) x = 0) {u : K} (hu : u * ((n : K) - 1) = 1) :
    L ≃ₗ[K] L :=
  let P : L →ₗ[K] L := D + u • LinearMap.id
  let R_nil : L → L := fun x ↦
    ∑ᶠ m : ℕ, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x)
  { P with
    invFun := R_nil
    left_inv := fun x ↦ by
      rcases hNil x with ⟨M, hM⟩
      have hMP : (D ^ M) (P x) = 0 := by
        have hmul : D ^ M * D = D * D ^ M := by rw [← pow_succ, ← pow_succ']
        have hDcomm : (D ^ M) (D x) = D ((D ^ M) x) := by
          simpa only [mul_apply_eq_comp, Function.comp_apply] using congr($hmul x)
        simp only [P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
          map_smul, hDcomm, hM, map_zero, smul_zero, add_zero]
      change R_nil (P x) = x
      rw [show R_nil (P x) = ∑ m ∈ Finset.range M, seriesTerm K n D m (P x) from
          finsum_seriesTerm_eq_sum_of_pow_eq_zero hMP,
        sum_seriesTerm_shifted D hu M x]
      simp [seriesTerm, hM]
    right_inv := fun x ↦ by
      rcases hNil x with ⟨M, hM⟩
      change P (R_nil x) = x
      rw [show R_nil x = ∑ m ∈ Finset.range M, seriesTerm K n D m x from
          finsum_seriesTerm_eq_sum_of_pow_eq_zero hM,
        shifted_sum_seriesTerm D hu M x]
      simp [seriesTerm, hM] }

/-- Purely algebraic Reynolds operator `x ↦ ∑ᶠ m : ℕ, (-1)^m • (((n : K) - 1)^(m + 1) • (D^m) x)`
associated to a locally nilpotent linear map `D` over a characteristic-zero field `K`
(`2 ≤ n`). -/
noncomputable def reynoldsOfLocallyNilpotentDerivation {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] (hn : 2 ≤ n) {D : L →ₗ[K] L}
    (hNil : ∀ x : L, ∃ M : ℕ, (D ^ M) x = 0) : L →ₗ[K] L :=
  have hne : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  (shiftedEquivOfLocallyNilpotent hNil (inv_mul_cancel₀ hne)).symm.toLinearMap

@[simp, grind =]
theorem reynoldsOfLocallyNilpotentDerivation_apply {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] (hn : 2 ≤ n) {D : L →ₗ[K] L}
    (hNil : ∀ x : L, ∃ M : ℕ, (D ^ M) x = 0) (x : L) :
    reynoldsOfLocallyNilpotentDerivation hn hNil x =
      ∑ᶠ m : ℕ, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x) := by rfl

/-- Finite-sum evaluation of `reynoldsOfLocallyNilpotentDerivation` whenever `(D ^ M) x = 0`. -/
theorem reynoldsOfLocallyNilpotentDerivation_apply_of_pow_eq_zero {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] (hn : 2 ≤ n) {D : L →ₗ[K] L}
    (hNil : ∀ x : L, ∃ M : ℕ, (D ^ M) x = 0) {x : L} {M : ℕ} (hM : (D ^ M) x = 0) :
    reynoldsOfLocallyNilpotentDerivation hn hNil x =
      ∑ m ∈ Finset.range M, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • (D ^ m) x) := by
  rw [reynoldsOfLocallyNilpotentDerivation_apply]
  exact finsum_seriesTerm_eq_sum_of_pow_eq_zero hM

/-- Purely algebraic locally nilpotent specialization: over a characteristic-zero field `K` with
`2 ≤ n`, if `D` is a locally nilpotent derivation (`∀ x, ∃ M, (D ^ M) x = 0`) of an `n`-ary
Filippov algebra `L`, then `reynoldsOfLocallyNilpotentDerivation hn hNil` is a Reynolds operator
on `L` with no topological assumptions on `K` or `L`. -/
theorem isReynoldsOperator_reynoldsOfLocallyNilpotentDerivation {K : Type*} {n : ℕ} {L : Type*}
    [Field K] [CharZero K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    (hn : 2 ≤ n) {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D)
    (hNil : ∀ x : L, ∃ M : ℕ, (D ^ M) x = 0) :
    IsReynoldsOperator K n (reynoldsOfLocallyNilpotentDerivation hn hNil) := by
  have hne : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  exact isReynoldsOperator_symm_of_eq_add_smul_id hD (inv_mul_cancel₀ hne)
    (shiftedEquivOfLocallyNilpotent hNil (inv_mul_cancel₀ hne)) rfl

/-- Nilpotent derivation specialization over any commutative ring `K` with
`u * ((n : K) - 1) = 1`: if `D` is a derivation satisfying `D ^ M = 0`, then the finite operator
sum `∑ m ∈ Finset.range M, (-1)^m • (((n : K) - 1)^(m + 1) • D^m)` is a Reynolds operator on
`L`. -/
theorem isReynoldsOperator_sum_of_pow_eq_zero {K : Type*} {n : ℕ} {L : Type*}
    [CommRing K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L]
    {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D)
    {u : K} (hu : u * ((n : K) - 1) = 1) {M : ℕ} (hM : D ^ M = 0) :
    IsReynoldsOperator K n
      (∑ m ∈ Finset.range M, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • D ^ m)) := by
  let P : L →ₗ[K] L := D + u • LinearMap.id
  let S : L →ₗ[K] L := ∑ m ∈ Finset.range M, (-1 : K) ^ m • (((n : K) - 1) ^ (m + 1) • D ^ m)
  have hS (x : L) : S x = ∑ m ∈ Finset.range M, seriesTerm K n D m x := by
    simp [S, seriesTerm, LinearMap.sum_apply]
  have htermM (x : L) : seriesTerm K n D M x = 0 := by
    simp [seriesTerm, hM]
  let P_equiv : L ≃ₗ[K] L :=
    LinearEquiv.ofLinearMap P S
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hS, shifted_sum_seriesTerm D hu M x, htermM, smul_zero, sub_zero])
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hS, sum_seriesTerm_shifted D hu M x, htermM, smul_zero, sub_zero])
  have hsymm : P_equiv.symm.toLinearMap = S := rfl
  change IsReynoldsOperator K n S
  rw [← hsymm]
  exact isReynoldsOperator_symm_of_eq_add_smul_id hD hu P_equiv rfl

end SeriesAndNilpotent

/-! ### 7. Concrete Non-Degenerate Witness on `DetFilippov ℝ 3` -/

section Det3Witness

private def det3SkewCoord : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 1, -v 0, v 3, -v 2]
  map_add' u v := by
    ext i; fin_cases i <;> simp [add_comm, neg_add_rev]
  map_smul' c v := by
    ext i; fin_cases i <;> simp [mul_neg]

/-- Non-zero skew-symmetric linear endomorphism `(v₁, -v₀, v₃, -v₂)` on the 4-dimensional
determinant `3`-Lie algebra `DetFilippov ℝ 3`. -/
def det3SkewDerivation : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 :=
  (DetFilippov.ofPi ℝ 3).toLinearMap ∘ₗ det3SkewCoord ∘ₗ (DetFilippov.toPi ℝ 3).toLinearMap

/-- `det3SkewDerivation` is a derivation of the non-abelian `3`-Lie algebra `DetFilippov ℝ 3`. -/
theorem isDerivation_det3SkewDerivation :
    FilippovAlgebra.IsDerivation ℝ 3 det3SkewDerivation := by
  rw [FilippovAlgebra.isDerivation_iff]
  intro x
  apply (DetFilippov.toPi ℝ 3).injective
  ext k
  simp only [det3SkewDerivation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DetFilippov.toPi_ofPi, DetFilippov.toPi_bracket, map_sum, Finset.sum_apply]
  fin_cases k <;>
    simp [FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.sum_univ_three,
      Fin.succAbove, det3SkewCoord] <;>
    ring

/-- Explicit `ℝ`-linear automorphism `det3SkewDerivation + ((3 : ℝ) - 1)⁻¹ • id` on
`DetFilippov ℝ 3` with inverse `(4 / 5) • ((1 / 2) • id - det3SkewDerivation)`. -/
noncomputable def det3ShiftedEquiv : DetFilippov ℝ 3 ≃ₗ[ℝ] DetFilippov ℝ 3 :=
  let P : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 :=
    det3SkewDerivation + ((3 : ℝ) - 1)⁻¹ • LinearMap.id
  let Q : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 :=
    (4 / 5 : ℝ) • ((1 / 2 : ℝ) • LinearMap.id - det3SkewDerivation)
  LinearEquiv.ofLinearMap P Q
    (by
      ext v : 1
      apply (DetFilippov.toPi ℝ 3).injective
      ext i
      fin_cases i <;>
        simp [P, Q, det3SkewDerivation, det3SkewCoord, Matrix.vecHead, Matrix.vecTail] <;>
        ring)
    (by
      ext v : 1
      apply (DetFilippov.toPi ℝ 3).injective
      ext i
      fin_cases i <;>
        simp [P, Q, det3SkewDerivation, det3SkewCoord, Matrix.vecHead, Matrix.vecTail] <;>
        ring)

/-- Non-scalar invertible Reynolds operator `(4 / 5) • ((1 / 2) • id - det3SkewDerivation)` on
the 4-dimensional non-abelian `3`-Lie algebra `DetFilippov ℝ 3`. -/
noncomputable def det3ReynoldsOperator : ReynoldsOperator ℝ 3 (DetFilippov ℝ 3) where
  toLinearMap := det3ShiftedEquiv.symm.toLinearMap
  isReynolds' :=
    isReynoldsOperator_symm_of_eq_add_inv_smul_id (by omega)
      isDerivation_det3SkewDerivation det3ShiftedEquiv rfl

/-- Non-degenerate intended-domain `ReynoldsFilippovAlgebra` witness on `DetFilippov ℝ 3`. -/
noncomputable def det3ReynoldsFilippovAlgebra :
    ReynoldsFilippovAlgebra ℝ 3 (DetFilippov ℝ 3) where
  reynolds := det3ReynoldsOperator.toLinearMap
  isReynolds := det3ReynoldsOperator.isReynolds

/-- `det3ReynoldsOperator` is genuinely non-scalar: it is distinct from `c • id` for every
`c : ℝ` (in particular, neither `0` nor `(3 - 1) • id`). -/
theorem det3ReynoldsOperator_ne_smul_id (c : ℝ) :
    det3ReynoldsOperator.toLinearMap ≠ c • LinearMap.id := by
  intro h
  have hv := congrArg (fun f : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 ↦
    DetFilippov.toPi ℝ 3 (f (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1) h
  have hL : DetFilippov.toPi ℝ 3
      (det3ReynoldsOperator.toLinearMap (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1 = 4 / 5 := by
    change DetFilippov.toPi ℝ 3
      (((4 / 5 : ℝ) • ((1 / 2 : ℝ) • (LinearMap.id : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3) -
        det3SkewDerivation)) (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1 = 4 / 5
    simp [det3SkewDerivation, det3SkewCoord]
  have hR : DetFilippov.toPi ℝ 3
      ((c • (LinearMap.id : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3))
        (DetFilippov.ofPi ℝ 3 ![1, 0, 0, 0])) 1 = 0 := by
    simp
  linarith

/-- Both `DetFilippov ℝ 3` and its induced `3`-Lie algebra `ReynoldsInduced det3ReynoldsOperator`
are non-abelian (have non-zero `3`-ary brackets). -/
theorem det3ReynoldsInduced_exists_bracket_ne_zero :
    ∃ x : Fin 3 → ReynoldsInduced det3ReynoldsOperator, FilippovAlgebra.bracket ℝ x ≠ 0 := by
  rcases DetFilippov.exists_bracket_ne_zero ℝ 3 with ⟨u, hu⟩
  refine ⟨fun i ↦ ⟨det3ShiftedEquiv (u i)⟩, fun h ↦ hu ?_⟩
  have hval : reynoldsInducedBracket ℝ det3ReynoldsOperator.toLinearMap
      (fun i ↦ det3ShiftedEquiv (u i)) = 0 := by
    simpa [ReynoldsInduced.val_bracket, Function.comp_def] using congrArg ReynoldsInduced.val h
  have hmap :=
    bracket_comp_eq_map_reynoldsInducedBracket det3ReynoldsOperator.isReynolds
      (fun i ↦ det3ShiftedEquiv (u i))
  have hcomp : (det3ReynoldsOperator.toLinearMap ∘ fun i ↦ det3ShiftedEquiv (u i)) = u := by
    ext i
    exact det3ShiftedEquiv.symm_apply_apply (u i)
  rw [hcomp, hval, map_zero] at hmap
  exact hmap

end Det3Witness

end Papers.arxiv_2108_04407
