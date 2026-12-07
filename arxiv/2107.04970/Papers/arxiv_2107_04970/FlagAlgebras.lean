module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Agore, G. Militaru, "Unified products
   for Jordan algebras. Applications", arXiv:2107.04970v4, https://arxiv.org/abs/2107.04970, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107268. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2107_04970.ExtendingStructures
public import Papers.arxiv_2107_04970.JordanQuotient

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Flag Jordan Algebras, Flag Data, and One-Dimensional Unified Products

Formalization of flag extending structures, flag Jordan algebras, flag data, and the bijection
with `1`-dimensional Jordan extending structures from Section 2 of A. L. Agore and G. Militaru,
*Unified products for Jordan algebras. Applications* (`arXiv:2107.04970v4`):

1. **Flag extending structures and flag Jordan algebras**: ascending subalgebra chains of step
   codimension one (`IsFlagChain`), flag extending subalgebras and embeddings
   (`IsFlagExtendingSubalgebra`, `IsFlagExtendingHom`), flag Jordan algebras
   (`IsFlagJordanAlgebra`), and dimension additivity (`IsFlagChain.finrank_eq`,
   `IsFlagChain.finrank_eq_of_bot`).
2. **Flag data and flag unified products**: `PreFlagDatum`, `PreFlagDatum.toExtendingDatum`,
   `IsFlagDatum`, `FlagDatum`, `FlagAlgebra`, explicit multiplication formulas.
3. **Bijection for `1`-dimensional complements**: `extendingDatumEquivPreFlagDatum`,
   `jordanExtendingStructEquivFlagDatum`, `jordanExtendingStructEquivFlagDatumOfBasis`, and
   `jordanExtendingStructEquivFlagDatumOfFinrankOne`.

## Main declarations

- `IsFlagChain`, `IsFlagExtendingSubalgebra`, `IsFlagExtendingHom`, `IsFlagJordanAlgebra`,
  `bot_toSubmodule_eq_bot`, `IsFlagChain.finite_of_finite`, `IsFlagChain.finrank_eq`,
  `IsFlagChain.finrank_eq_of_bot`
- `PreFlagDatum`, `IsFlagDatum`, `FlagDatum`, `FlagAlgebra`, `FlagAlgebra.iA`,
  `FlagAlgebra.quotientRangeEquiv`
- `extendingDatumEquivPreFlagDatum`, `jordanExtendingStructEquivFlagDatum`,
  `jordanExtendingStructEquivFlagDatum_spec`, `jordanUnifiedProdEquivFlagAlgebra`,
  `spanSingletonLinearEquiv`, `jordanExtendingStructEquivFlagDatumOfBasis`,
  `linearEquivOfFinrankOne`, `jordanExtendingStructEquivFlagDatumOfFinrankOne`

## Source correspondence

- `main.tex` (Section 2, ``):
  - ``, `` — `IsFlagChain`, `IsFlagExtendingSubalgebra`,
    `IsFlagExtendingHom`, `IsFlagJordanAlgebra`, `IsFlagChain.finrank_eq`
  - ``, ``, `` —
    `PreFlagDatum`, `IsFlagDatum`, `FlagDatum`, `FlagAlgebra`,
    `PreFlagDatum.unifiedProd_mul_mk_one`, `PreFlagDatum.unifiedProd_basis_mul`
  - ``, `` — `jordanExtendingStructEquivFlagDatum`,
    `jordanExtendingStructEquivFlagDatumOfBasis`,
    `jordanExtendingStructEquivFlagDatumOfFinrankOne`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Flag chains, flag extending structures, and flag Jordan algebras -/

section FlagChains

/-- The underlying submodule of `⊥ : NonUnitalSubalgebra k E` is `⊥ : Submodule k E`. -/
theorem bot_toSubmodule_eq_bot (k E : Type*) [Field k] [NonUnitalNonAssocCommRing E]
    [Module k E] [SMulCommClass k E E] [IsScalarTower k E E] :
    (⊥ : NonUnitalSubalgebra k E).toSubmodule = (⊥ : Submodule k E) := by
  refine le_antisymm ?_ bot_le
  let zeroSub : NonUnitalSubalgebra k E :=
    (⊥ : Submodule k E).toNonUnitalSubalgebra fun x _ hx _ ↦ by
      rw [(Submodule.mem_bot k).mp hx, zero_mul]; exact Submodule.zero_mem ⊥
  exact (bot_le : (⊥ : NonUnitalSubalgebra k E) ≤ zeroSub)

variable {k E : Type*} [Field k] [NonUnitalNonAssocCommRing E] [Module k E]
  [SMulCommClass k E E] [IsScalarTower k E E]

/-- An ascending chain `E_0 = A_0 ≤ E_1 ≤ ⋯ ≤ E_m = ⊤` of non-unital `k`-subalgebras of `E`
in which each `E_i` has codimension `1` in `E_{i+1}`. -/
def IsFlagChain (m : ℕ) (A₀ : NonUnitalSubalgebra k E)
    (chain : Fin (m + 1) → NonUnitalSubalgebra k E) : Prop :=
  chain 0 = A₀ ∧ chain (Fin.last m) = ⊤ ∧ (∀ i : Fin m, chain i.castSucc ≤ chain i.succ) ∧
    ∀ i : Fin m, Module.finrank k ((chain i.succ).toSubmodule ⧸
      (chain i.castSucc).toSubmodule.comap (chain i.succ).toSubmodule.subtype) = 1

@[simp, grind =] theorem isFlagChain_iff {m : ℕ} {A₀ : NonUnitalSubalgebra k E}
    {chain : Fin (m + 1) → NonUnitalSubalgebra k E} :
    IsFlagChain m A₀ chain ↔
      chain 0 = A₀ ∧ chain (Fin.last m) = ⊤ ∧ (∀ i : Fin m, chain i.castSucc ≤ chain i.succ) ∧
        ∀ i : Fin m, Module.finrank k ((chain i.succ).toSubmodule ⧸
          (chain i.castSucc).toSubmodule.comap (chain i.succ).toSubmodule.subtype) = 1 :=
  Iff.rfl

/-- A subalgebra `A₀ ≤ E` exhibits `E` as a *flag extending structure* of `A₀` if there exists a
finite flag chain from `A₀` to `⊤`. -/
def IsFlagExtendingSubalgebra (A₀ : NonUnitalSubalgebra k E) : Prop :=
  ∃ (m : ℕ) (chain : Fin (m + 1) → NonUnitalSubalgebra k E), IsFlagChain m A₀ chain

@[simp, grind =] theorem isFlagExtendingSubalgebra_iff {A₀ : NonUnitalSubalgebra k E} :
    IsFlagExtendingSubalgebra A₀ ↔
      ∃ (m : ℕ) (chain : Fin (m + 1) → NonUnitalSubalgebra k E), IsFlagChain m A₀ chain :=
  Iff.rfl

/-- An algebra morphism `ι : A →ₙₐ[k] E` exhibits `E` as a *flag extending structure* of `A` when
`ι` is injective and its image subalgebra `ι.range` is a flag extending subalgebra of `E`. -/
def IsFlagExtendingHom {A : Type*} [NonUnitalNonAssocCommRing A] [Module k A]
    (ι : A →ₙₐ[k] E) : Prop :=
  Function.Injective ι ∧ IsFlagExtendingSubalgebra ι.range

@[simp, grind =] theorem isFlagExtendingHom_iff {A : Type*} [NonUnitalNonAssocCommRing A]
    [Module k A] {ι : A →ₙₐ[k] E} :
    IsFlagExtendingHom ι ↔ Function.Injective ι ∧ IsFlagExtendingSubalgebra ι.range := Iff.rfl

variable (k E) in
/-- A commutative Jordan `k`-algebra `E` is *flag* if it is finite-dimensional over `k` and is a
flag extending structure of `{0}` (`⊥ : NonUnitalSubalgebra k E`). -/
def IsFlagJordanAlgebra : Prop :=
  IsCommJordan E ∧ Module.Finite k E ∧ IsFlagExtendingSubalgebra (⊥ : NonUnitalSubalgebra k E)

@[simp, grind =] theorem isFlagJordanAlgebra_iff :
    IsFlagJordanAlgebra k E ↔
      IsCommJordan E ∧ Module.Finite k E ∧
        IsFlagExtendingSubalgebra (⊥ : NonUnitalSubalgebra k E) :=
  Iff.rfl

private def comapInclusionEquiv {S T : Submodule k E} (h : S ≤ T) :
    S ≃ₗ[k] S.comap T.subtype :=
  { toFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- If `A₀` is finite-dimensional and admits a flag chain to `E`, then `E` is finite-dimensional. -/
theorem IsFlagChain.finite_of_finite {m : ℕ} {A₀ : NonUnitalSubalgebra k E}
    {chain : Fin (m + 1) → NonUnitalSubalgebra k E} (hc : IsFlagChain m A₀ chain)
    [Module.Finite k A₀] : Module.Finite k E := by
  rcases hc with ⟨h0, hlast, hle, hcodim⟩
  have hstep : ∀ j : Fin (m + 1), Module.Finite k (chain j).toSubmodule :=
    Fin.induction (by rw [h0]; exact Module.Finite.equiv A₀.toSubmoduleEquiv.symm) fun i hi ↦ by
      let N : Submodule k (chain i.succ).toSubmodule :=
        (chain i.castSucc).toSubmodule.comap (chain i.succ).toSubmodule.subtype
      have : Module.Finite k (chain i.castSucc).toSubmodule := hi
      have : Module.Finite k N := Module.Finite.equiv (comapInclusionEquiv (hle i))
      have : Module.Finite k ((chain i.succ).toSubmodule ⧸ N) :=
        Module.finite_of_finrank_pos ((hcodim i).symm ▸ Nat.one_pos)
      exact Module.Finite.of_submodule_quotient N
  have htop : Module.Finite k (⊤ : Submodule k E) := by
    change Module.Finite k (⊤ : NonUnitalSubalgebra k E).toSubmodule
    rw [← hlast]; exact hstep (Fin.last m)
  exact Module.Finite.equiv Submodule.topEquiv

/-- Along a flag chain of length `m` from `A₀` to `⊤` in a finite-dimensional space `E`,
`Module.finrank k E = Module.finrank k A₀ + m`. -/
theorem IsFlagChain.finrank_eq [Module.Finite k E] {m : ℕ} {A₀ : NonUnitalSubalgebra k E}
    {chain : Fin (m + 1) → NonUnitalSubalgebra k E} (hc : IsFlagChain m A₀ chain) :
    Module.finrank k E = Module.finrank k A₀ + m := by
  rcases hc with ⟨h0, hlast, hle, hcodim⟩
  have hstep : ∀ j : Fin (m + 1),
      Module.finrank k (chain j).toSubmodule = Module.finrank k A₀ + j.1 :=
    Fin.induction (by rw [h0, Fin.val_zero, add_zero]; exact A₀.toSubmoduleEquiv.finrank_eq)
      fun i hi ↦ by
        let N := (chain i.castSucc).toSubmodule.comap (chain i.succ).toSubmodule.subtype
        have hrn := Submodule.finrank_quotient_add_finrank N
        rw [hcodim i, (comapInclusionEquiv (hle i)).symm.finrank_eq, hi, Fin.val_castSucc] at hrn
        rw [Fin.val_succ]; omega
  have hlast_eq := hstep (Fin.last m)
  rw [hlast, Fin.val_last] at hlast_eq
  exact Submodule.topEquiv.symm.finrank_eq.trans hlast_eq

/-- Any flag chain of length `m` starting at `⊥` forces `E` to be finite-dimensional of dimension
`m`. -/
theorem IsFlagChain.finrank_eq_of_bot {m : ℕ} {chain : Fin (m + 1) → NonUnitalSubalgebra k E}
    (hc : IsFlagChain m (⊥ : NonUnitalSubalgebra k E) chain) :
    Module.Finite k E ∧ Module.finrank k E = m := by
  have : Subsingleton (⊥ : NonUnitalSubalgebra k E) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 ∈ (⊥ : Submodule k E) := bot_toSubmodule_eq_bot k E ▸ x.2
      have hy : y.1 ∈ (⊥ : Submodule k E) := bot_toSubmodule_eq_bot k E ▸ y.2
      rw [(Submodule.mem_bot k).mp hx, (Submodule.mem_bot k).mp hy]⟩
  have hfin : Module.Finite k E := hc.finite_of_finite
  have hdim := hc.finrank_eq
  have h0 : Module.finrank k (⊥ : NonUnitalSubalgebra k E) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [h0, zero_add] at hdim
  exact ⟨hfin, hdim⟩

end FlagChains

/-! ### 2. Flag data and flag unified products -/

section FlagDatumDefs

/-- An unverified *pre-flag datum* `(D, λ, a_0, α_0) ∈ End_k(A) × A^* × A × k` on a `k`-module
`A`. -/
@[ext]
structure PreFlagDatum (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] where
  /-- The `k`-linear endomorphism `D ∈ End_k(A)`. -/
  D : Module.End k A
  /-- The `k`-linear functional `λ ∈ A^*`. -/
  lam : Module.Dual k A
  /-- The cocycle element `a_0 ∈ A`. -/
  a0 : A
  /-- The scalar multiplication parameter `α_0 ∈ k`. -/
  alpha0 : k

namespace PreFlagDatum

section ModuleAPI

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Extending datum of `A` through `k` associated to `P = (D, λ, a_0, α_0)`:
`c ◁ a = c * λ(a)`, `c ▷ a = c • D(a)`, `f(c, d) = (c * d) • a_0`, and `c ·_k d = c * d * α_0`. -/
def toExtendingDatum (P : PreFlagDatum k A) : ExtendingDatum k A k where
  rightAct := LinearMap.mk₂ k (fun c a ↦ c * P.lam a)
    (fun _ _ _ ↦ add_mul _ _ _)
    (fun r c a ↦ by change (r * c) * P.lam a = r * (c * P.lam a); exact mul_assoc _ _ _)
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun r c a ↦ by rw [map_smul]; change c * (r * P.lam a) = r * (c * P.lam a); ring)
  leftAct := LinearMap.mk₂ k (fun c a ↦ c • P.D a)
    (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ mul_smul _ _ _)
    (fun _ _ _ ↦ by rw [map_add, smul_add])
    (fun r c a ↦ by rw [map_smul]; exact smul_comm c r (P.D a))
  cocycle := LinearMap.mk₂ k (fun c d ↦ (c * d) • P.a0)
    (fun _ _ _ ↦ by rw [add_mul, add_smul])
    (fun r c d ↦ by
      change ((r * c) * d) • P.a0 = r • ((c * d) • P.a0)
      rw [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by rw [mul_add, add_smul])
    (fun r c d ↦ by
      change (c * (r * d)) • P.a0 = r • ((c * d) • P.a0)
      rw [mul_left_comm, mul_smul])
  mulV := LinearMap.mk₂ k (fun c d ↦ c * d * P.alpha0)
    (fun _ _ _ ↦ by ring)
    (fun r c d ↦ by change (r * c) * d * P.alpha0 = r * (c * d * P.alpha0); ring)
    (fun _ _ _ ↦ by ring)
    (fun r c d ↦ by change c * (r * d) * P.alpha0 = r * (c * d * P.alpha0); ring)

@[simp, grind =] theorem toExtendingDatum_rightAct (P : PreFlagDatum k A) (c : k) (a : A) :
    P.toExtendingDatum.rightAct c a = c * P.lam a := rfl
@[simp, grind =] theorem toExtendingDatum_leftAct (P : PreFlagDatum k A) (c : k) (a : A) :
    P.toExtendingDatum.leftAct c a = c • P.D a := rfl
@[simp, grind =] theorem toExtendingDatum_cocycle (P : PreFlagDatum k A) (c d : k) :
    P.toExtendingDatum.cocycle c d = (c * d) • P.a0 := rfl
@[simp, grind =] theorem toExtendingDatum_mulV (P : PreFlagDatum k A) (c d : k) :
    P.toExtendingDatum.mulV c d = c * d * P.alpha0 := rfl

end ModuleAPI

section MultiplicationFormulas

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  (P : PreFlagDatum k A)

/-- General coordinate multiplication formula in `UnifiedProd P.toExtendingDatum`. -/
theorem unifiedProd_mul_mk (a b : A) (c d : k) :
    (⟨a, c⟩ : UnifiedProd P.toExtendingDatum) * ⟨b, d⟩ =
      ⟨a * b + c • P.D b + d • P.D a + (c * d) • P.a0,
        c * P.lam b + d * P.lam a + c * d * P.alpha0⟩ := rfl

/-- Evaluation of `(a, 1) * (b, 1)` in `UnifiedProd P.toExtendingDatum`:
`(a, 1) * (b, 1) = (a * b + D(a + b) + a_0, λ(a + b) + α_0)`. -/
theorem unifiedProd_mul_mk_one (a b : A) :
    (⟨a, 1⟩ : UnifiedProd P.toExtendingDatum) * ⟨b, 1⟩ =
      ⟨a * b + P.D (a + b) + P.a0, P.lam (a + b) + P.alpha0⟩ :=
  UnifiedProd.ext
    (by simp only [UnifiedProd.mul_fst, toExtendingDatum_leftAct, toExtendingDatum_cocycle,
          one_smul, mul_one, map_add]; abel)
    (by simp only [UnifiedProd.mul_snd, toExtendingDatum_rightAct, toExtendingDatum_mulV,
          one_mul, map_add]; abel)

/-- Basis multiplication relations in `UnifiedProd P.toExtendingDatum`:
`(a, 0) * (b, 0) = (a * b, 0)`, `(a, 0) * (0, 1) = (D a, λ a)`, `(0, 1) * (a, 0) = (D a, λ a)`,
and `(0, 1) * (0, 1) = (a_0, α_0)`. -/
theorem unifiedProd_basis_mul (a b : A) :
    ((⟨a, 0⟩ : UnifiedProd P.toExtendingDatum) * ⟨b, 0⟩ = ⟨a * b, 0⟩) ∧
      ((⟨a, 0⟩ : UnifiedProd P.toExtendingDatum) * ⟨0, 1⟩ = ⟨P.D a, P.lam a⟩) ∧
      ((⟨0, 1⟩ : UnifiedProd P.toExtendingDatum) * ⟨a, 0⟩ = ⟨P.D a, P.lam a⟩) ∧
      ((⟨0, 1⟩ : UnifiedProd P.toExtendingDatum) * ⟨0, 1⟩ = ⟨P.a0, P.alpha0⟩) :=
  ⟨UnifiedProd.ext (by simp) (by simp), UnifiedProd.ext (by simp) (by simp),
   UnifiedProd.ext (by simp) (by simp), UnifiedProd.ext (by simp) (by simp)⟩

end MultiplicationFormulas

end PreFlagDatum

/-- A pre-flag datum `P = (D, λ, a_0, α_0)` is a *flag datum* of `A` if
`UnifiedProd P.toExtendingDatum` is a commutative Jordan algebra. -/
def IsFlagDatum {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    (P : PreFlagDatum k A) : Prop :=
  IsJordanExtendingStruct P.toExtendingDatum

@[simp, grind =] theorem isFlagDatum_iff {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A]
    [Module k A] {P : PreFlagDatum k A} :
    IsFlagDatum P ↔ IsJordanExtendingStruct P.toExtendingDatum := Iff.rfl

/-- A bundled *flag datum* `(D, λ, a_0, α_0) ∈ ℱ(A)` of a commutative nonassociative `k`-algebra
`A`. -/
@[ext]
structure FlagDatum (k A : Type*) [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    extends PreFlagDatum k A where
  /-- Proof that `UnifiedProd toPreFlagDatum.toExtendingDatum` is a commutative Jordan algebra. -/
  isFlag : IsFlagDatum toPreFlagDatum

namespace FlagDatum

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]

theorem ext_toPreFlagDatum {P Q : FlagDatum k A} (h : P.toPreFlagDatum = Q.toPreFlagDatum) :
    P = Q := by cases P; cases Q; cases h; rfl

/-- Associated Jordan extending structure of `A` through `k` for `P : FlagDatum k A`. -/
def toJordanExtendingStruct (P : FlagDatum k A) : JordanExtendingStruct k A k :=
  ⟨P.toExtendingDatum, P.isFlag⟩

@[simp, grind =] theorem toJordanExtendingStruct_toDatum (P : FlagDatum k A) :
    P.toJordanExtendingStruct.toDatum = P.toExtendingDatum := rfl

/-- Trivial zero flag datum `(0, 0, 0, 0)` on a commutative Jordan algebra `A`. -/
def zero [IsCommJordan A] : FlagDatum k A where
  D := 0; lam := 0; a0 := 0; alpha0 := 0
  isFlag := by
    have hEq : (⟨0, 0, 0, 0⟩ : PreFlagDatum k A).toExtendingDatum =
        (JordanExtendingStruct.trivial (k := k) (A := A) (V := k)).toDatum := by
      ext <;> simp
    rw [IsFlagDatum, hEq]
    exact (JordanExtendingStruct.trivial (k := k) (A := A) (V := k)).isJordan

instance instInhabited [IsCommJordan A] : Inhabited (FlagDatum k A) := ⟨zero⟩

end FlagDatum

/-- Commutative Jordan algebra `A_{(D, λ, a_0, α_0)} = A ♮ k` attached to `P : FlagDatum k A`. -/
abbrev FlagAlgebra {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    (P : FlagDatum k A) : Type _ :=
  JordanUnifiedProd P.toJordanExtendingStruct

namespace FlagAlgebra

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  (P : FlagDatum k A)

/-- Canonical injective algebra morphism `i_A : A →ₙₐ[k] FlagAlgebra P` sending `a ↦ (a, 0)`. -/
def iA : A →ₙₐ[k] FlagAlgebra P := JordanUnifiedProd.iA P.toJordanExtendingStruct

@[simp, grind =] theorem iA_fst (a : A) : (iA P a).fst = a := rfl
@[simp, grind =] theorem iA_snd (a : A) : (iA P a).snd = 0 := rfl

/-- Injectivity of `FlagAlgebra.iA P`. -/
theorem iA_injective : Function.Injective (iA P) := JordanUnifiedProd.iA_injective

/-- Evaluation of `(a, 1) * (b, 1)` in `FlagAlgebra P`. -/
theorem mul_mk'_one (a b : A) :
    (JordanUnifiedProd.mk' (Ω := P.toJordanExtendingStruct) a 1) * (JordanUnifiedProd.mk' b 1) =
      JordanUnifiedProd.mk' (a * b + P.D (a + b) + P.a0) (P.lam (a + b) + P.alpha0) :=
  JordanUnifiedProd.ext (P.toPreFlagDatum.unifiedProd_mul_mk_one a b)

/-- Linear surjection `u ↦ u.snd` from `FlagAlgebra P` onto `k` with kernel `range (iA P)`. -/
def sndLinearMap : FlagAlgebra P →ₗ[k] k :=
  { toFun := fun u ↦ u.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem sndLinearMap_apply (u : FlagAlgebra P) : sndLinearMap P u = u.snd := rfl

/-- Canonical `k`-linear equivalence `(FlagAlgebra P ⧸ range (iA P)) ≃ₗ[k] k`. -/
noncomputable def quotientRangeEquiv :
    (FlagAlgebra P ⧸ LinearMap.range (iA P : A →ₗ[k] FlagAlgebra P)) ≃ₗ[k] k := by
  have hker : LinearMap.ker (sndLinearMap P) = LinearMap.range (iA P : A →ₗ[k] FlagAlgebra P) := by
    ext u; simp only [LinearMap.mem_ker, sndLinearMap_apply, LinearMap.mem_range]
    exact ⟨fun hu ↦ ⟨u.fst, JordanUnifiedProd.ext_fst_snd rfl hu.symm⟩, fun ⟨_, ha⟩ ↦ ha ▸ rfl⟩
  have hsurj : Function.Surjective (sndLinearMap P) := fun c ↦ ⟨JordanUnifiedProd.mk' 0 c, rfl⟩
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k (FlagAlgebra P))
    (by simpa using hker.symm)).trans (LinearMap.quotKerEquivOfSurjective (sndLinearMap P) hsurj)

end FlagAlgebra

end FlagDatumDefs

/-! ### 3. Bijection between 1-dimensional Jordan extending structures and flag data -/

section OneDimBijection

section OverCommRing

variable {k A V : Type*} [CommRing k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]

/-- Equivalence between `ExtendingDatum k A V` and `PreFlagDatum k A` induced by a `k`-linear
isomorphism `e : k ≃ₗ[k] V` (with basis vector `x = e 1`). -/
def extendingDatumEquivPreFlagDatum (e : k ≃ₗ[k] V) :
    ExtendingDatum k A V ≃ PreFlagDatum k A where
  toFun Ω :=
    { D := Ω.leftAct (e 1), lam := e.symm.toLinearMap.comp (Ω.rightAct (e 1)),
      a0 := Ω.cocycle (e 1) (e 1), alpha0 := e.symm (Ω.mulV (e 1) (e 1)) }
  invFun P := P.toExtendingDatum.mapEquiv e
  left_inv Ω := by
    have hv : ∀ v : V, (e.symm v) • e 1 = v := fun v ↦ by
      rw [← map_smul e, smul_eq_mul, mul_one, e.apply_symm_apply]
    ext v a
    · simp only [ExtendingDatum.mapEquiv_rightAct, PreFlagDatum.toExtendingDatum_rightAct,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [← smul_eq_mul, map_smul, e.apply_symm_apply, ← LinearMap.smul_apply,
        ← map_smul Ω.rightAct, hv]
    · simp only [ExtendingDatum.mapEquiv_leftAct, PreFlagDatum.toExtendingDatum_leftAct]
      rw [← LinearMap.smul_apply, ← map_smul Ω.leftAct, hv]
    · simp only [ExtendingDatum.mapEquiv_cocycle, PreFlagDatum.toExtendingDatum_cocycle]
      rw [mul_smul, ← map_smul (Ω.cocycle (e 1)), hv, ← LinearMap.smul_apply, ← map_smul Ω.cocycle,
        hv]
    · simp only [ExtendingDatum.mapEquiv_mulV, PreFlagDatum.toExtendingDatum_mulV]
      rw [← smul_eq_mul, map_smul, e.apply_symm_apply, mul_smul, ← map_smul (Ω.mulV (e 1)), hv,
        ← LinearMap.smul_apply, ← map_smul Ω.mulV, hv]
  right_inv P := by ext a <;> simp

@[simp, grind =] theorem extendingDatumEquivPreFlagDatum_D (e : k ≃ₗ[k] V)
    (Ω : ExtendingDatum k A V) : (extendingDatumEquivPreFlagDatum e Ω).D = Ω.leftAct (e 1) := rfl

@[simp, grind =] theorem extendingDatumEquivPreFlagDatum_lam (e : k ≃ₗ[k] V)
    (Ω : ExtendingDatum k A V) :
    (extendingDatumEquivPreFlagDatum e Ω).lam = e.symm.toLinearMap.comp (Ω.rightAct (e 1)) := rfl

@[simp, grind =] theorem extendingDatumEquivPreFlagDatum_a0 (e : k ≃ₗ[k] V)
    (Ω : ExtendingDatum k A V) :
    (extendingDatumEquivPreFlagDatum e Ω).a0 = Ω.cocycle (e 1) (e 1) := rfl

@[simp, grind =] theorem extendingDatumEquivPreFlagDatum_alpha0 (e : k ≃ₗ[k] V)
    (Ω : ExtendingDatum k A V) :
    (extendingDatumEquivPreFlagDatum e Ω).alpha0 = e.symm (Ω.mulV (e 1) (e 1)) := rfl

@[simp, grind =] theorem extendingDatumEquivPreFlagDatum_symm_apply (e : k ≃ₗ[k] V)
    (P : PreFlagDatum k A) :
    (extendingDatumEquivPreFlagDatum e).symm P = P.toExtendingDatum.mapEquiv e := rfl

end OverCommRing

section OverCommRingAlg

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Explicit bijection `JordanExtendingStruct k A V ≃ FlagDatum k A` determined by a `k`-linear
equivalence `e : k ≃ₗ[k] V`. -/
def jordanExtendingStructEquivFlagDatum (e : k ≃ₗ[k] V) :
    JordanExtendingStruct k A V ≃ FlagDatum k A where
  toFun Ω :=
    { toPreFlagDatum := extendingDatumEquivPreFlagDatum e Ω.toDatum
      isFlag := by
        have hEq : (extendingDatumEquivPreFlagDatum e Ω.toDatum).toExtendingDatum =
            Ω.toDatum.mapEquiv e.symm := by
          have hsymm :
              (extendingDatumEquivPreFlagDatum e Ω.toDatum).toExtendingDatum.mapEquiv e =
                Ω.toDatum := (extendingDatumEquivPreFlagDatum e).left_inv Ω.toDatum
          conv_rhs => rw [← hsymm]
          ext <;> simp
        rw [IsFlagDatum, hEq]
        exact (Ω.mapEquiv e.symm).isJordan }
  invFun P := P.toJordanExtendingStruct.mapEquiv e
  left_inv Ω := JordanExtendingStruct.ext ((extendingDatumEquivPreFlagDatum e).left_inv Ω.toDatum)
  right_inv P := FlagDatum.ext_toPreFlagDatum
    ((extendingDatumEquivPreFlagDatum e).right_inv P.toPreFlagDatum)

@[simp, grind =] theorem jordanExtendingStructEquivFlagDatum_toPreFlagDatum (e : k ≃ₗ[k] V)
    (Ω : JordanExtendingStruct k A V) :
    (jordanExtendingStructEquivFlagDatum e Ω).toPreFlagDatum =
      extendingDatumEquivPreFlagDatum e Ω.toDatum := rfl

@[simp, grind =] theorem jordanExtendingStructEquivFlagDatum_symm_apply (e : k ≃ₗ[k] V)
    (P : FlagDatum k A) :
    (jordanExtendingStructEquivFlagDatum (A := A) e).symm P =
      P.toJordanExtendingStruct.mapEquiv e := rfl

/-- Characteristic action and cocycle equations on the basis vector `e 1` for
`jordanExtendingStructEquivFlagDatum e`. -/
theorem jordanExtendingStructEquivFlagDatum_spec (e : k ≃ₗ[k] V)
    (Ω : JordanExtendingStruct k A V) (a : A) :
    let P := jordanExtendingStructEquivFlagDatum e Ω
    let x := e 1
    Ω.toDatum.rightAct x a = (P.lam a) • x ∧ Ω.toDatum.leftAct x a = P.D a ∧
      Ω.toDatum.cocycle x x = P.a0 ∧ Ω.toDatum.mulV x x = P.alpha0 • x := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · change Ω.toDatum.rightAct (e 1) a = (e.symm (Ω.toDatum.rightAct (e 1) a)) • e 1
    rw [← map_smul e, smul_eq_mul, mul_one, e.apply_symm_apply]
  · change Ω.toDatum.mulV (e 1) (e 1) = (e.symm (Ω.toDatum.mulV (e 1) (e 1))) • e 1
    rw [← map_smul e, smul_eq_mul, mul_one, e.apply_symm_apply]

/-- Canonical `A`-stabilizing isomorphism `JordanUnifiedProd Ω ≃ₙₐ[k] FlagAlgebra P` where
`P = jordanExtendingStructEquivFlagDatum e Ω`. -/
def jordanUnifiedProdEquivFlagAlgebra (e : k ≃ₗ[k] V) (Ω : JordanExtendingStruct k A V) :
    JordanUnifiedProd Ω ≃ₙₐ[k] FlagAlgebra (jordanExtendingStructEquivFlagDatum e Ω) where
  toFun u := JordanUnifiedProd.mk' u.fst (e.symm u.snd)
  invFun w := JordanUnifiedProd.mk' w.fst (e w.snd)
  left_inv u := JordanUnifiedProd.ext_fst_snd rfl (e.apply_symm_apply u.snd)
  right_inv w := JordanUnifiedProd.ext_fst_snd rfl (e.symm_apply_apply w.snd)
  map_mul' u v := by
    have hΩ : (extendingDatumEquivPreFlagDatum e Ω.toDatum).toExtendingDatum.mapEquiv e =
        Ω.toDatum := (extendingDatumEquivPreFlagDatum e).left_inv Ω.toDatum
    have hdat : (jordanExtendingStructEquivFlagDatum e Ω).toJordanExtendingStruct.toDatum =
        (extendingDatumEquivPreFlagDatum e Ω.toDatum).toExtendingDatum := rfl
    refine JordanUnifiedProd.ext_fst_snd ?_ ?_
    · simp only [JordanUnifiedProd.mk'_fst, JordanUnifiedProd.mk'_snd, JordanUnifiedProd.mul_fst,
        hdat]
      conv_lhs => rw [← hΩ]
      simp
    · simp only [JordanUnifiedProd.mk'_fst, JordanUnifiedProd.mk'_snd, JordanUnifiedProd.mul_snd,
        hdat]
      conv_lhs => rw [← hΩ]
      simp
  map_add' u v := JordanUnifiedProd.ext_fst_snd rfl (map_add e.symm u.snd v.snd)
  map_smul' r u := JordanUnifiedProd.ext_fst_snd rfl (map_smul e.symm r u.snd)

@[simp, grind =] theorem jordanUnifiedProdEquivFlagAlgebra_iA (e : k ≃ₗ[k] V)
    (Ω : JordanExtendingStruct k A V) (a : A) :
    jordanUnifiedProdEquivFlagAlgebra e Ω (JordanUnifiedProd.iA Ω a) =
      FlagAlgebra.iA (jordanExtendingStructEquivFlagDatum e Ω) a :=
  JordanUnifiedProd.ext_fst_snd rfl (map_zero e.symm)

end OverCommRingAlg

section OverField

variable {k A V : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- `k`-linear equivalence `k ≃ₗ[k] V` sending `c ↦ c • x` for a nonzero spanning vector `x ∈ V`. -/
noncomputable def spanSingletonLinearEquiv {x : V} (hx : x ≠ 0)
    (hspan : Submodule.span k ({x} : Set V) = ⊤) : k ≃ₗ[k] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k V x)
    ⟨fun c d hcd ↦ sub_eq_zero.mp <| (smul_eq_zero.mp <| by
        simpa [sub_smul, LinearMap.toSpanSingleton_apply] using
          sub_eq_zero.mpr hcd).resolve_right hx,
     fun v ↦ Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)⟩

@[simp, grind =] theorem spanSingletonLinearEquiv_apply {x : V} (hx : x ≠ 0)
    (hspan : Submodule.span k ({x} : Set V) = ⊤) (c : k) :
    spanSingletonLinearEquiv hx hspan c = c • x := rfl

/-- Bijection `JordanExtendingStruct k A V ≃ FlagDatum k A` parameterized by a basis `{x}` of a
`1`-dimensional vector space `V`. -/
noncomputable def jordanExtendingStructEquivFlagDatumOfBasis {x : V} (hx : x ≠ 0)
    (hspan : Submodule.span k ({x} : Set V) = ⊤) : JordanExtendingStruct k A V ≃ FlagDatum k A :=
  jordanExtendingStructEquivFlagDatum (spanSingletonLinearEquiv hx hspan)

/-- Explicit action and cocycle formulas on the basis vector `x` under
`jordanExtendingStructEquivFlagDatumOfBasis`. -/
theorem jordanExtendingStructEquivFlagDatumOfBasis_spec {x : V} (hx : x ≠ 0)
    (hspan : Submodule.span k ({x} : Set V) = ⊤) (Ω : JordanExtendingStruct k A V) (a : A) :
    let P := jordanExtendingStructEquivFlagDatumOfBasis hx hspan Ω
    Ω.toDatum.rightAct x a = (P.lam a) • x ∧ Ω.toDatum.leftAct x a = P.D a ∧
      Ω.toDatum.cocycle x x = P.a0 ∧ Ω.toDatum.mulV x x = P.alpha0 • x := by
  simpa [jordanExtendingStructEquivFlagDatumOfBasis, one_smul] using
    jordanExtendingStructEquivFlagDatum_spec (spanSingletonLinearEquiv hx hspan) Ω a

/-- Linear equivalence `k ≃ₗ[k] V` extracted from `Module.finrank k V = 1`. -/
noncomputable def linearEquivOfFinrankOne (hdim : Module.finrank k V = 1) : k ≃ₗ[k] V := by
  have : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank k V = 0 := Module.finrank_zero_of_subsingleton; omega
  have : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
  let x : V := Classical.choose (exists_ne (0 : V))
  have hx : x ≠ 0 := Classical.choose_spec (exists_ne (0 : V))
  exact spanSingletonLinearEquiv hx
    (Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hx).trans hdim.symm))

/-- Bijection `JordanExtendingStruct k A V ≃ FlagDatum k A` when `Module.finrank k V = 1`. -/
noncomputable def jordanExtendingStructEquivFlagDatumOfFinrankOne
    (hdim : Module.finrank k V = 1) : JordanExtendingStruct k A V ≃ FlagDatum k A :=
  jordanExtendingStructEquivFlagDatum (linearEquivOfFinrankOne hdim)

end OverField

end OneDimBijection

end Papers.arxiv_2107_04970
