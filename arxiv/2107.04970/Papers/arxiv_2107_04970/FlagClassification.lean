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

public import Papers.arxiv_2107_04970.FlagAlgebras

import Mathlib.Tactic.NormNum

/-!
# Classification of Codimension-One Extensions and Flag Jordan Algebras

Formalization of the compatibility conditions `(E1)`–`(E7)` for flag data, codimension-one
characterization, equivalence relation on flag data, classification `FlagClass k A ≃ Jext ι`, and
a strictly non-associative `2`-dimensional flag Jordan algebra witness from Section 2 of A. L.
Agore and G. Militaru, *Unified products for Jordan algebras. Applications* (`arXiv:2107.04970v4`):

1. **Compatibility equations and codimension-one reconstruction**:
   `preFlagDatum_satisfiesE1_to_E7_iff`, `codim_one_of_injective_iff_exists_flagAlgebra`,
   `exists_codim_one_hom_iff_exists_flagAlgebra_equiv`, and `IsFlagJordanAlgebra.flagAlgebra`.
2. **Equivalence of flag data and codimension-one classification**: `FlagDatum.Equiv`,
   `FlagDatum.equiv_iff_jordanExtendingStruct_equiv`, `FlagClass`, `flagClassEquivJClass`,
   `flagClassEquivJext`, and `flagClassEquivJext_eq_mk_iff`.
3. **Intended-domain witness**: `peirceHalfFlagDatum` and `isFlagJordanAlgebra_peirceHalf`.

## Main declarations

- `preFlagDatum_satisfiesE1_to_E7_iff`, `codim_one_of_injective_iff_exists_flagAlgebra`,
  `exists_codim_one_hom_iff_exists_flagAlgebra_equiv`, `IsFlagJordanAlgebra.flagAlgebra`
- `FlagDatum.Equiv`, `FlagDatum.equiv_def`, `FlagDatum.equiv_iff_jordanExtendingStruct_equiv`,
  `FlagDatum.equivalence_equiv`, `FlagDatum.setoid`, `FlagClass`, `flagClassEquivJClass`,
  `flagClassEquivJext`, `flagClassEquivJext_eq_mk_iff`
- `peirceHalfFlagDatum`, `isFlagJordanAlgebra_peirceHalf`

## Source correspondence

- `main.tex` (Section 2, ``):
  - `` — `preFlagDatum_satisfiesE1_to_E7_iff`
  - `` — `codim_one_of_injective_iff_exists_flagAlgebra`,
    `exists_codim_one_hom_iff_exists_flagAlgebra_equiv`
  - `` (step-by-step flag construction) — `IsFlagJordanAlgebra.flagAlgebra`
  - ``, ``, ``,
    ``, `` — `FlagDatum.Equiv`,
    `FlagDatum.equiv_iff_jordanExtendingStruct_equiv`, `FlagClass`, `flagClassEquivJClass`,
    `flagClassEquivJext`, `flagClassEquivJext_eq_mk_iff`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Compatibility conditions `(E1)`–`(E7)` and codimension-one characterization -/

section CompatibilityAndCodimOne

/-- For any commutative nonassociative `k`-algebra `A` and `P : PreFlagDatum k A`, the axioms
`(E1)`–`(E7)` on `P.toExtendingDatum` are equivalent to the five scalar-endomorphism compatibility
identities on `(D, λ, a_0, α_0)`. -/
theorem preFlagDatum_satisfiesE1_to_E7_iff {k A : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    (P : PreFlagDatum k A) :
    (P.toExtendingDatum.SatisfiesE1 ∧ P.toExtendingDatum.SatisfiesE2 ∧
      P.toExtendingDatum.SatisfiesE3 ∧ P.toExtendingDatum.SatisfiesE4 ∧
      P.toExtendingDatum.SatisfiesE5 ∧ P.toExtendingDatum.SatisfiesE6 ∧
      P.toExtendingDatum.SatisfiesE7) ↔
      (∀ a : A, a * P.D (a * a) + P.lam (a * a) • P.D a =
        (a * a) * P.D a + P.lam a • P.D (a * a)) ∧
      (∀ a : A, P.D (P.a0 * a) = P.a0 * P.D a + P.lam a • P.D P.a0) ∧
      (P.D (P.D P.a0) + P.lam P.a0 • P.a0 = P.a0 * P.a0 + P.alpha0 • P.D P.a0) ∧
      (∀ a : A, P.lam (P.a0 * a) = P.lam P.a0 * P.lam a) ∧
      P.lam (P.D P.a0) = 0 := by
  let Ω := P.toExtendingDatum
  have h1 : Ω.SatisfiesE1 :=
    ⟨fun c d ↦ by simp [Ω, mul_comm], fun c d ↦ by simp [Ω, mul_comm c d]⟩
  have h2 : Ω.SatisfiesE2 := fun c a ↦ by simp [Ω, mul_right_comm]
  have h3 : Ω.SatisfiesE3 ↔ ∀ a : A,
      a * P.D (a * a) + P.lam (a * a) • P.D a = (a * a) * P.D a + P.lam a • P.D (a * a) := by
    rw [ExtendingDatum.satisfiesE3_def]
    refine ⟨fun h a ↦ by simpa [Ω] using h a 1, fun h a c ↦ ?_⟩
    calc a * Ω.leftAct c (a * a) + Ω.leftAct (Ω.rightAct c (a * a)) a
        = c • (a * P.D (a * a) + P.lam (a * a) • P.D a) := by
          simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct,
            PreFlagDatum.toExtendingDatum_rightAct, mul_smul_comm, mul_smul, smul_add]
      _ = c • ((a * a) * P.D a + P.lam a • P.D (a * a)) := by rw [h a]
      _ = a * a * Ω.leftAct c a + Ω.leftAct (Ω.rightAct c a) (a * a) := by
          simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct,
            PreFlagDatum.toExtendingDatum_rightAct, mul_smul_comm, mul_smul, smul_add]
  have h4 : Ω.SatisfiesE4 ↔ ∀ a : A, P.D (P.a0 * a) = P.a0 * P.D a + P.lam a • P.D P.a0 := by
    rw [ExtendingDatum.satisfiesE4_def]
    have hdiff : ∀ (a : A) (c : k),
        (Ω.leftAct c (Ω.cocycle c c * a) + Ω.leftAct c (Ω.leftAct (Ω.mulV c c) a) +
          Ω.cocycle (Ω.rightAct (Ω.mulV c c) a) c) -
        (Ω.cocycle c c * Ω.leftAct c a + Ω.leftAct (Ω.mulV c c) (Ω.leftAct c a) +
          Ω.leftAct (Ω.rightAct c a) (Ω.cocycle c c) +
          Ω.cocycle (Ω.mulV c c) (Ω.rightAct c a)) =
        (c ^ 3) • (P.D (P.a0 * a) - (P.a0 * P.D a + P.lam a • P.D P.a0)) := by
      intro a c
      simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        smul_mul_assoc, mul_smul_comm, map_smul, smul_smul, smul_sub, smul_add]
      rw [congrArg (· • P.D (P.a0 * a)) (by ring : c * c * c = c ^ 3),
        congrArg (· • P.D (P.D a)) (by ring : c * (c * c * P.alpha0) = c * c * P.alpha0 * c),
        congrArg (· • P.a0) (by
          ring : c * c * P.alpha0 * P.lam a * c = c * c * P.alpha0 * (c * P.lam a)),
        congrArg (· • (P.a0 * P.D a)) (by ring : c * (c * c) = c ^ 3),
        congrArg (· • P.D P.a0) (by ring : c * c * (c * P.lam a) = c ^ 3 * P.lam a)]; abel
    exact ⟨fun h a ↦ sub_eq_zero.mp (by simpa [hdiff a 1] using sub_eq_zero.mpr (h a 1)),
      fun h a c ↦ sub_eq_zero.mp (by rw [hdiff a c, sub_eq_zero.mpr (h a), smul_zero])⟩
  have h5 : Ω.SatisfiesE5 ↔ ∀ a : A, P.lam (P.a0 * a) = P.lam P.a0 * P.lam a := by
    rw [ExtendingDatum.satisfiesE5_def]
    refine ⟨fun h a ↦ ?_, fun h a c ↦ ?_⟩
    · have hc := h a 1
      simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        one_mul, mul_one, one_smul, map_smul, smul_eq_mul] at hc
      exact eq_of_sub_eq_zero (by linear_combination hc)
    · simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        smul_mul_assoc, map_smul, smul_eq_mul, h a]; ring
  have h6 : Ω.SatisfiesE6 ↔
      P.D (P.D P.a0) + P.lam P.a0 • P.a0 = P.a0 * P.a0 + P.alpha0 • P.D P.a0 := by
    rw [ExtendingDatum.satisfiesE6_def]
    have hdiff : ∀ x y : k,
        (Ω.leftAct x (Ω.leftAct y (Ω.cocycle x x)) + Ω.leftAct x (Ω.cocycle (Ω.mulV x x) y) +
          Ω.cocycle (Ω.rightAct y (Ω.cocycle x x) + Ω.mulV (Ω.mulV x x) y) x) -
        (Ω.cocycle x x * Ω.cocycle x y + Ω.leftAct (Ω.mulV x x) (Ω.cocycle x y) +
          Ω.leftAct (Ω.mulV x y) (Ω.cocycle x x) + Ω.cocycle (Ω.mulV x x) (Ω.mulV x y)) =
        (x ^ 3 * y) •
          ((P.D (P.D P.a0) + P.lam P.a0 • P.a0) - (P.a0 * P.a0 + P.alpha0 • P.D P.a0)) := by
      intro x y
      simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, smul_smul, add_mul, add_smul,
        smul_sub, smul_add]
      rw [congrArg (· • P.D (P.D P.a0)) (by ring : x * x * y * x = x ^ 3 * y),
        congrArg (· • P.D P.a0) (by ring : x * x * P.alpha0 * y * x = x * y * (x * x * P.alpha0)),
        congrArg (· • P.a0) (by ring : x * x * (y * P.lam P.a0) * x = x ^ 3 * y * P.lam P.a0),
        congrArg (· • P.a0) (by
          ring : x * x * P.alpha0 * y * P.alpha0 * x = x * x * P.alpha0 * (x * y * P.alpha0)),
        congrArg (· • (P.a0 * P.a0)) (by ring : x * y * (x * x) = x ^ 3 * y),
        congrArg (· • P.D P.a0) (by ring : x * x * (x * y * P.alpha0) = x ^ 3 * y * P.alpha0)]
      abel
    exact ⟨fun h ↦ sub_eq_zero.mp (by
        have h0 := sub_eq_zero.mpr (h 1 1)
        rwa [hdiff 1 1, one_pow, mul_one, one_smul] at h0),
      fun h x y ↦ sub_eq_zero.mp (by rw [hdiff x y, sub_eq_zero.mpr h, smul_zero])⟩
  have h7 : Ω.SatisfiesE7 ↔ P.lam (P.D P.a0) = 0 := by
    rw [ExtendingDatum.satisfiesE7_def]
    refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
    · have hc := h 1 1
      simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        one_mul, mul_one, one_smul, map_smul, smul_eq_mul] at hc
      exact eq_of_sub_eq_zero (by linear_combination hc)
    · simp only [Ω, PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
        map_smul, smul_eq_mul, h, mul_zero]; ring
  rw [h3, h4, h5, h6, h7]
  exact ⟨fun ⟨_, _, c3, c4, c5, c6, c7⟩ ↦ ⟨c3, c4, c6, c5, c7⟩,
    fun ⟨c3, c4, c6, c5, c7⟩ ↦ ⟨h1, h2, c3, c4, c5, c6, c7⟩⟩

section CodimOne

variable {k A E : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
  [IsCommJordan E]

/-- An injective algebra homomorphism `ι : A →ₙₐ[k] E` has codimension `1` in `E` if and only if
there exist `P : FlagDatum k A` and an `A`-stabilizing isomorphism `FlagAlgebra P ≃ₙₐ[k] E`. -/
theorem codim_one_of_injective_iff_exists_flagAlgebra (ι : A →ₙₐ[k] E) (hι : Function.Injective ι) :
    Module.finrank k (E ⧸ LinearMap.range (ι : A →ₗ[k] E)) = 1 ↔
      ∃ (P : FlagDatum k A) (φ : FlagAlgebra P ≃ₙₐ[k] E),
        ∀ a : A, φ (FlagAlgebra.iA P a) = ι a := by
  constructor
  · intro hcodim
    obtain ⟨V, Ω, φ₀, hV, hφ₀⟩ := exists_unifiedProd_equiv_of_subalgebra ι hι
    have hdimV : Module.finrank k V = 1 := by
      have heq :=
        (Submodule.quotientEquivOfIsCompl (LinearMap.range (ι : A →ₗ[k] E)) V hV).finrank_eq
      omega
    let e := linearEquivOfFinrankOne hdimV
    let ψ := (jordanUnifiedProdEquivFlagAlgebra e Ω).symm
    refine ⟨jordanExtendingStructEquivFlagDatum e Ω, ψ.trans φ₀, fun a ↦ ?_⟩
    simp only [NonUnitalAlgEquiv.trans_apply]
    rw [← jordanUnifiedProdEquivFlagAlgebra_iA e Ω a,
      (jordanUnifiedProdEquivFlagAlgebra e Ω).symm_apply_apply, hφ₀]
  · rintro ⟨P, φ, hφ⟩
    have hrange : (LinearMap.range (FlagAlgebra.iA P : A →ₗ[k] FlagAlgebra P)).map
        φ.toLinearEquiv.toLinearMap = LinearMap.range (ι : A →ₗ[k] E) := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨_, ⟨a, ha⟩, hy⟩ ↦ ⟨a, by rw [← hy, ← ha]; exact (hφ a).symm⟩,
        fun ⟨a, ha⟩ ↦ ⟨FlagAlgebra.iA P a, ⟨a, rfl⟩, ha ▸ hφ a⟩⟩
    let qEquiv := Submodule.Quotient.equiv
      (LinearMap.range (FlagAlgebra.iA P : A →ₗ[k] FlagAlgebra P))
      (LinearMap.range (ι : A →ₗ[k] E)) φ.toLinearEquiv hrange
    rw [← qEquiv.finrank_eq, (FlagAlgebra.quotientRangeEquiv P).finrank_eq, Module.finrank_self]

/-- A commutative Jordan algebra `E` contains `A` as a subalgebra of codimension `1` if and only
if there exists `P : FlagDatum k A` such that `E` is isomorphic to `FlagAlgebra P`. -/
theorem exists_codim_one_hom_iff_exists_flagAlgebra_equiv :
    (∃ ι : A →ₙₐ[k] E,
        Function.Injective ι ∧ Module.finrank k (E ⧸ LinearMap.range (ι : A →ₗ[k] E)) = 1) ↔
      ∃ P : FlagDatum k A, Nonempty (E ≃ₙₐ[k] FlagAlgebra P) :=
  ⟨fun ⟨ι, hι, hcodim⟩ ↦
      let ⟨P, φ, _⟩ := (codim_one_of_injective_iff_exists_flagAlgebra ι hι).mp hcodim
      ⟨P, ⟨φ.symm⟩⟩,
   fun ⟨P, ⟨e⟩⟩ ↦
      let ι : A →ₙₐ[k] E := e.symm.toNonUnitalAlgHom.comp (FlagAlgebra.iA P)
      have hι : Function.Injective ι := e.symm.injective.comp (FlagAlgebra.iA_injective P)
      ⟨ι, hι, (codim_one_of_injective_iff_exists_flagAlgebra ι hι).mpr
        ⟨P, e.symm, fun _ ↦ rfl⟩⟩⟩

private lemma finrank_quotient_eq_of_eq {F : Type*} [NonUnitalNonAssocCommRing F] [Module k F]
    {S₁ T₁ S₂ T₂ : NonUnitalSubalgebra k F} (hS : S₁ = S₂) (hT : T₁ = T₂) :
    Module.finrank k (T₁.toSubmodule ⧸ S₁.toSubmodule.comap T₁.toSubmodule.subtype) =
      Module.finrank k (T₂.toSubmodule ⧸ S₂.toSubmodule.comap T₂.toSubmodule.subtype) := by
  subst hS; subst hT; rfl

/-- Extending a flag Jordan algebra `A` by any `P : FlagDatum k A` produces a flag Jordan algebra
`FlagAlgebra P`. -/
theorem IsFlagJordanAlgebra.flagAlgebra [SMulCommClass k A A] [IsScalarTower k A A]
    (hA : IsFlagJordanAlgebra k A) (P : FlagDatum k A) :
    IsFlagJordanAlgebra k (FlagAlgebra P) := by
  rcases hA with ⟨_, hfinA, m, chain, h0, hlast, hle, hcodim⟩
  have hlinEquiv : FlagAlgebra P ≃ₗ[k] A × k :=
    { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ JordanUnifiedProd.mk' p.1 p.2,
      left_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ι := FlagAlgebra.iA P
  have hι : Function.Injective ι := FlagAlgebra.iA_injective P
  let newChain : Fin (m + 1 + 1) → NonUnitalSubalgebra k (FlagAlgebra P) :=
    Fin.lastCases ⊤ fun j ↦ (chain j).map ι
  refine ⟨inferInstance, Module.Finite.equiv hlinEquiv.symm, m + 1, newChain, ?_,
    by simp [newChain], fun i ↦ ?_, fun i ↦ ?_⟩
  · have hz : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
    simp only [newChain, hz, Fin.lastCases_castSucc, h0]
    ext u; simp only [NonUnitalSubalgebra.mem_map]
    refine ⟨fun ⟨a, ha, hu⟩ ↦ ?_, fun hu ↦ ⟨0, zero_mem ⊥, by
      have hu0 : u ∈ (⊥ : Submodule k (FlagAlgebra P)) :=
        bot_toSubmodule_eq_bot k (FlagAlgebra P) ▸ hu
      rw [(Submodule.mem_bot k).mp hu0, map_zero]⟩⟩
    have ha0 : a ∈ (⊥ : Submodule k A) := bot_toSubmodule_eq_bot k A ▸ ha
    rw [← hu, (Submodule.mem_bot k).mp ha0, map_zero]; exact zero_mem ⊥
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [newChain, Fin.succ_last, Fin.lastCases_last]; exact le_top
    · simp only [newChain, Fin.succ_castSucc, Fin.lastCases_castSucc]
      exact NonUnitalSubalgebra.map_mono (hle j)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [finrank_quotient_eq_of_eq (k := k)
        (show newChain (Fin.last m).castSucc = (⊤ : NonUnitalSubalgebra k A).map ι by
          simp [newChain, hlast])
        (show newChain (Fin.last m).succ = ⊤ by simp [newChain])]
      have hmap_top : ((⊤ : NonUnitalSubalgebra k A).map ι).toSubmodule =
          LinearMap.range (ι : A →ₗ[k] FlagAlgebra P) := by
        ext u; exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, trivial, ha⟩⟩
      let eTop := Submodule.Quotient.equiv
        (((⊤ : NonUnitalSubalgebra k A).map ι).toSubmodule.comap
          (⊤ : NonUnitalSubalgebra k (FlagAlgebra P)).toSubmodule.subtype)
        (LinearMap.range (ι : A →ₗ[k] FlagAlgebra P)) Submodule.topEquiv
        (by ext u; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
              hmap_top]
            exact ⟨fun ⟨x, hx, hux⟩ ↦ hux ▸ hx, fun hu ↦ ⟨⟨u, trivial⟩, hu, rfl⟩⟩)
      rw [eTop.finrank_eq, (FlagAlgebra.quotientRangeEquiv P).finrank_eq, Module.finrank_self]
    · rw [finrank_quotient_eq_of_eq (k := k)
        (by
          change newChain j.castSucc.castSucc = (chain j.castSucc).map ι
          exact Fin.lastCases_castSucc _)
        (by
          change newChain j.castSucc.succ = (chain j.succ).map ι
          rw [Fin.succ_castSucc]
          exact Fin.lastCases_castSucc _)]
      let eStep : (chain j.succ).toSubmodule ≃ₗ[k] ((chain j.succ).map ι).toSubmodule :=
        { toFun := fun x ↦ ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
          left_inv := fun x ↦ Subtype.ext <| hι (Classical.choose_spec
            (⟨x.1, x.2, rfl⟩ : ∃ a ∈ chain j.succ, ι a = ι x.1)).2
          right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
          map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add ι x₁.1 x₂.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul ι r x.1) }
      let qStep := Submodule.Quotient.equiv
        ((chain j.castSucc).toSubmodule.comap (chain j.succ).toSubmodule.subtype)
        (((chain j.castSucc).map ι).toSubmodule.comap
          ((chain j.succ).map ι).toSubmodule.subtype) eStep
        (by ext y; simp only [Submodule.mem_map, Submodule.mem_comap,
              NonUnitalSubalgebra.mem_toSubmodule, Submodule.coe_subtype,
              NonUnitalSubalgebra.mem_map]
            refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, congrArg Subtype.val hxy⟩, ?_⟩
            rintro ⟨a, ha, hay⟩; rcases y.2 with ⟨b, hb, hby⟩
            exact ⟨⟨a, (hι (hay.trans hby.symm)) ▸ hb⟩, ha, Subtype.ext hay⟩)
      rw [← qStep.finrank_eq, hcodim j]

end CodimOne

end CompatibilityAndCodimOne

/-! ### 2. Equivalence of flag data and codimension-one classification -/

section EquivalenceAndClassification

namespace FlagDatum

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]

/-- Two flag data `P, P' : FlagDatum k A` are *equivalent* (`P ≡ P'`) if `P.lam = P'.lam` and
there exist `r ∈ A` and `u ∈ kˣ` relating `(D, α_0, a_0)` to `(D', α_0', a_0')`. -/
def Equiv (P P' : FlagDatum k A) : Prop :=
  P.lam = P'.lam ∧
    ∃ (r : A) (u : kˣ),
      (∀ a : A, P.D a = (u : k) • P'.D a + a * r - (P'.lam a) • r) ∧
      P.alpha0 = (u : k) * P'.alpha0 + (2 : k) * P'.lam r ∧
      P.a0 = ((u : k) ^ 2) • P'.a0 + r * r + (2 * (u : k)) • P'.D r -
        ((u : k) * P'.alpha0) • r - ((2 : k) * P'.lam r) • r

/-- Definitional unfolding of `FlagDatum.Equiv`. -/
theorem equiv_def (P P' : FlagDatum k A) :
    Equiv P P' =
      (P.lam = P'.lam ∧
        ∃ (r : A) (u : kˣ),
          (∀ a : A, P.D a = (u : k) • P'.D a + a * r - (P'.lam a) • r) ∧
          P.alpha0 = (u : k) * P'.alpha0 + (2 : k) * P'.lam r ∧
          P.a0 = ((u : k) ^ 2) • P'.a0 + r * r + (2 * (u : k)) • P'.D r -
            ((u : k) * P'.alpha0) • r - ((2 : k) * P'.lam r) • r) := rfl

variable [SMulCommClass k A A] [IsScalarTower k A A]

/-- Equivalence of flag data `P.Equiv P'` coincides with equivalence of their associated Jordan
extending structures `P.toJordanExtendingStruct.Equiv P'.toJordanExtendingStruct`. -/
theorem equiv_iff_jordanExtendingStruct_equiv (P P' : FlagDatum k A) :
    P.Equiv P' ↔ P.toJordanExtendingStruct.Equiv P'.toJordanExtendingStruct := by
  rw [JordanExtendingStruct.equiv_iff_exists_stabilizing_iso]
  constructor
  · rintro ⟨hlam, r, u, hD, halpha, ha0⟩
    let vEquiv : k ≃ₗ[k] k :=
      { toFun := fun c ↦ c * (u : k), invFun := fun c ↦ c * ((u⁻¹ : kˣ) : k),
        left_inv := fun c ↦ by simp [mul_assoc], right_inv := fun c ↦ by simp [mul_assoc],
        map_add' := fun _ _ ↦ add_mul _ _ _,
        map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
    let pair : StabilizingHomPair P.toJordanExtendingStruct P'.toJordanExtendingStruct :=
      { r := LinearMap.toSpanSingleton k A r
        v := vEquiv.toLinearMap
        m1 := fun a c ↦ by
          change (c * (u : k)) * P'.lam a = (c * P.lam a) * (u : k); rw [hlam]; ring
        m2 := fun a c ↦ by
          change (c * (u : k)) • P'.D a = (c * P.lam a) • r + c • P.D a - a * (c • r)
          rw [hlam, hD a, mul_smul_comm, smul_sub, smul_add, mul_smul, mul_smul]; abel
        m3 := fun c d ↦ by
          change (c * d * P.alpha0) * (u : k) =
            (c * (u : k)) * (d * (u : k)) * P'.alpha0 +
              (c * (u : k)) * P'.lam (d • r) + (d * (u : k)) * P'.lam (c • r)
          simp only [map_smul, smul_eq_mul, halpha]; ring
        m4 := fun c d ↦ by
          change (c * d * P.alpha0) • r =
            (c • r) * (d • r) + (c * (u : k)) • P'.D (d • r) + (d * (u : k)) • P'.D (c • r) +
              ((c * (u : k)) * (d * (u : k))) • P'.a0 - (c * d) • P.a0
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_smul, halpha, ha0,
            smul_sub, smul_add]
          have hd2 : (c * d * (2 * (u : k))) • P'.D r =
              (c * d * (u : k)) • P'.D r + (c * d * (u : k)) • P'.D r := by
            rw [← add_smul]; exact congrArg (· • P'.D r) (by ring)
          rw [mul_add, add_smul, hd2,
            congrArg (· • (r * r)) (mul_comm d c),
            congrArg (· • P'.D r) (by ring : c * (u : k) * d = c * d * (u : k)),
            congrArg (· • P'.D r) (by ring : d * (u : k) * c = c * d * (u : k)),
            congrArg (· • P'.a0) (by ring : c * (u : k) * (d * (u : k)) = c * d * (u : k) ^ 2)]
          abel }
    exact ⟨stabilizingEquiv pair vEquiv fun _ ↦ rfl, stabilizingHom_iA pair⟩
  · rintro ⟨ψ, hψ⟩
    let pair := stabilizingHomEquiv.symm ⟨ψ.toNonUnitalAlgHom, hψ⟩
    have hp_eq : stabilizingHom pair = ψ.toNonUnitalAlgHom :=
      congrArg Subtype.val (stabilizingHomEquiv.apply_symm_apply ⟨ψ.toNonUnitalAlgHom, hψ⟩)
    let vEquiv : k ≃ₗ[k] k :=
      LinearEquiv.ofBijective pair.v ((stabilizingHom_bijective_iff pair).mp (hp_eq ▸ ψ.bijective))
    let u : kˣ :=
      { val := vEquiv 1, inv := vEquiv.symm 1
        val_inv := by
          rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, vEquiv.apply_symm_apply]
        inv_val := by
          rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, vEquiv.apply_symm_apply] }
    have hv_apply : ∀ c : k, pair.v c = c * (u : k) := fun c ↦ by
      calc pair.v c = pair.v (c • 1) := by rw [smul_eq_mul, mul_one]
        _ = c * (u : k) := by rw [map_smul, smul_eq_mul]; rfl
    let r : A := pair.r 1
    have hr_apply : ∀ c : k, pair.r c = c • r := fun c ↦ by
      calc pair.r c = pair.r (c • 1) := by rw [smul_eq_mul, mul_one]
        _ = c • r := map_smul pair.r c 1
    have hlam : P.lam = P'.lam := by
      ext a; have hm1 := pair.m1 a 1
      simp only [toJordanExtendingStruct_toDatum, PreFlagDatum.toExtendingDatum_rightAct,
        one_mul, hv_apply] at hm1
      exact (Units.mul_left_inj u).mp (by linear_combination hm1.symm)
    have halpha : P.alpha0 = (u : k) * P'.alpha0 + (2 : k) * P'.lam r := by
      have hm3 := pair.m3 1 1
      simp only [toJordanExtendingStruct_toDatum, PreFlagDatum.toExtendingDatum_mulV,
        PreFlagDatum.toExtendingDatum_rightAct, one_mul, hv_apply, hr_apply, one_smul] at hm3
      exact (Units.mul_left_inj u).mp (by linear_combination hm3)
    refine ⟨hlam, r, u, fun a ↦ ?_, halpha, ?_⟩
    · have hm2 := pair.m2 a 1
      simp only [toJordanExtendingStruct_toDatum, PreFlagDatum.toExtendingDatum_leftAct,
        PreFlagDatum.toExtendingDatum_rightAct, one_mul, one_smul, hv_apply, hr_apply, hlam] at hm2
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hm2]; abel)
    · have hm4 := pair.m4 1 1
      simp only [toJordanExtendingStruct_toDatum, PreFlagDatum.toExtendingDatum_mulV,
        PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_cocycle,
        one_mul, one_smul, hv_apply, hr_apply, halpha] at hm4
      rw [add_smul] at hm4
      have hsub := sub_eq_zero.mpr hm4
      have e1 : (u : k) • P'.D r + (u : k) • P'.D r = (2 * (u : k)) • P'.D r := by
        rw [two_mul, add_smul]
      have e2 : ((u : k) * (u : k)) • P'.a0 = ((u : k) ^ 2) • P'.a0 := by rw [sq]
      exact eq_of_sub_eq_zero (by
        calc P.a0 - (((u : k) ^ 2) • P'.a0 + r * r + (2 * (u : k)) • P'.D r -
              ((u : k) * P'.alpha0) • r - ((2 : k) * P'.lam r) • r)
            = ((u : k) * P'.alpha0) • r + ((2 : k) * P'.lam r) • r -
              (r * r + ((u : k) • P'.D r + (u : k) • P'.D r) +
                ((u : k) * (u : k)) • P'.a0 - P.a0) := by rw [e1, e2]; abel
          _ = 0 := by rw [← add_assoc (r * r)]; exact hsub)

/-- `FlagDatum.Equiv` is an equivalence relation on `FlagDatum k A`. -/
theorem equivalence_equiv : Equivalence (Equiv (k := k) (A := A)) :=
  ⟨fun P ↦ (equiv_iff_jordanExtendingStruct_equiv P P).mpr
      (JordanExtendingStruct.equivalence_equiv.refl _),
   fun {P₁ P₂} h ↦ (equiv_iff_jordanExtendingStruct_equiv P₂ P₁).mpr
      (JordanExtendingStruct.equivalence_equiv.symm
        ((equiv_iff_jordanExtendingStruct_equiv P₁ P₂).mp h)),
   fun {P₁ P₂ P₃} h₁₂ h₂₃ ↦ (equiv_iff_jordanExtendingStruct_equiv P₁ P₃).mpr
      (JordanExtendingStruct.equivalence_equiv.trans
        ((equiv_iff_jordanExtendingStruct_equiv P₁ P₂).mp h₁₂)
        ((equiv_iff_jordanExtendingStruct_equiv P₂ P₃).mp h₂₃))⟩

variable (k A) in
/-- Setoid of equivalent flag data on `A`. -/
def setoid : Setoid (FlagDatum k A) := ⟨Equiv, equivalence_equiv⟩

end FlagDatum

/-- The quotient `ℱ(A) / ≡` of equivalence classes of flag data of `A`. -/
def FlagClass (k A : Type*) [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] : Type _ :=
  Quotient (FlagDatum.setoid k A)

section ClassificationBijections

variable {k A E V : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V]

/-- Canonical bijection `FlagClass k A ≃ JClass k A V` for any `1`-dimensional `k`-vector space `V`
(independent of the choice of nonzero basis vector in `V`). -/
noncomputable def flagClassEquivJClass (hdim : Module.finrank k V = 1) :
    FlagClass k A ≃ JClass k A V := by
  let e : k ≃ₗ[k] V := linearEquivOfFinrankOne hdim
  let eqv : FlagDatum k A ≃ JordanExtendingStruct k A V :=
    (jordanExtendingStructEquivFlagDatum (A := A) e).symm
  have hrel : ∀ P₁ P₂ : FlagDatum k A, P₁.Equiv P₂ ↔ (eqv P₁).Equiv (eqv P₂) := fun P₁ P₂ ↦ by
    rw [FlagDatum.equiv_iff_jordanExtendingStruct_equiv,
      JordanExtendingStruct.equiv_iff_exists_stabilizing_iso,
      JordanExtendingStruct.equiv_iff_exists_stabilizing_iso]
    have heqv : ∀ P : FlagDatum k A, eqv P = P.toJordanExtendingStruct.mapEquiv e := fun _ ↦ rfl
    rw [heqv P₁, heqv P₂]
    let m₁ := JordanUnifiedProd.mapEquiv P₁.toJordanExtendingStruct e
    let m₂ := JordanUnifiedProd.mapEquiv P₂.toJordanExtendingStruct e
    refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(m₁.symm.trans ψ).trans m₂, fun a ↦ ?_⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨(m₁.trans ψ).trans m₂.symm, fun a ↦ ?_⟩⟩
    · have hm₁ : m₁.symm (JordanUnifiedProd.iA _ a) = JordanUnifiedProd.iA _ a :=
        JordanUnifiedProd.ext_fst_snd rfl (map_zero e.symm)
      have hm₂ : m₂ (JordanUnifiedProd.iA _ a) = JordanUnifiedProd.iA _ a :=
        JordanUnifiedProd.ext_fst_snd rfl (map_zero e)
      simp only [NonUnitalAlgEquiv.trans_apply, hm₁, hψ, hm₂]
    · have hm₁ : m₁ (JordanUnifiedProd.iA _ a) = JordanUnifiedProd.iA _ a :=
        JordanUnifiedProd.ext_fst_snd rfl (map_zero e)
      have hm₂ : m₂.symm (JordanUnifiedProd.iA _ a) = JordanUnifiedProd.iA _ a :=
        JordanUnifiedProd.ext_fst_snd rfl (map_zero e.symm)
      simp only [NonUnitalAlgEquiv.trans_apply, hm₁, hψ, hm₂]
  exact
    { toFun := Quotient.lift
        (fun P ↦ Quotient.mk (JordanExtendingStruct.setoid k A V) (eqv P))
        fun P₁ P₂ h ↦ Quotient.sound ((hrel P₁ P₂).mp h)
      invFun := Quotient.lift
        (fun Ω ↦ Quotient.mk (FlagDatum.setoid k A) (eqv.symm Ω))
        fun Ω₁ Ω₂ (h : Ω₁.Equiv Ω₂) ↦
          Quotient.sound <| (hrel (eqv.symm Ω₁) (eqv.symm Ω₂)).mpr <| by
            simpa only [Equiv.apply_symm_apply] using h
      left_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (FlagDatum.setoid k A)) (eqv.symm_apply_apply P)
      right_inv := fun q ↦ Quotient.inductionOn q fun Ω ↦
        congrArg (Quotient.mk (JordanExtendingStruct.setoid k A V)) (eqv.apply_symm_apply Ω) }

/-- Classification bijection `FlagClass k A ≃ Jext ι` for an injective linear map `ι : A →ₗ[k] E`
of codimension `1` with complement `V` (`Module.finrank k V = 1`). -/
noncomputable def flagClassEquivJext (ι : A →ₗ[k] E) (hι : Function.Injective ι)
    {V : Submodule k E} (hV : IsCompl (LinearMap.range ι) V) (hdim : Module.finrank k V = 1) :
    FlagClass k A ≃ Jext ι :=
  (flagClassEquivJClass hdim).trans (jClassEquivJext ι hι hV)

/-- Explicit formula for `flagClassEquivJext`: the class of `P : FlagDatum k A` maps to `⟦s⟧` in
`Jext ι` if and only if `s.Alg` is isomorphic to `FlagAlgebra P` via an `A`-stabilizing
isomorphism. -/
theorem flagClassEquivJext_eq_mk_iff (ι : A →ₗ[k] E) (hι : Function.Injective ι)
    {V : Submodule k E} (hV : IsCompl (LinearMap.range ι) V) (hdim : Module.finrank k V = 1)
    (P : FlagDatum k A) (s : JordanStructOn ι) :
    flagClassEquivJext ι hι hV hdim (Quotient.mk (FlagDatum.setoid k A) P) =
        Quotient.mk (JordanStructOn.setoid ι) s ↔
      ∃ φ : s.Alg ≃ₙₐ[k] FlagAlgebra P, ∀ a : A, φ (s.incl a) = FlagAlgebra.iA P a := by
  let e : k ≃ₗ[k] V := linearEquivOfFinrankOne hdim
  let Ω : JordanExtendingStruct k A V := P.toJordanExtendingStruct.mapEquiv e
  let hι_eq : ∀ a : A,
      linearEquivJordanUnifiedProdOfCompl ι hι hV Ω (ι a) = JordanUnifiedProd.iA Ω a := fun a ↦ by
    rw [linearEquivJordanUnifiedProdOfCompl_apply]
    have hp := (retractionOfCompl ι hι hV).2.1 a
    exact JordanUnifiedProd.ext_fst_snd hp (Subtype.ext <| by simp [hp])
  let s₀ : JordanStructOn ι :=
    JordanStructOn.ofLinearEquiv (linearEquivJordanUnifiedProdOfCompl ι hι hV Ω)
      (JordanUnifiedProd.iA Ω) hι_eq
  have hs₀_mk : flagClassEquivJext ι hι hV hdim (Quotient.mk (FlagDatum.setoid k A) P) =
      Quotient.mk (JordanStructOn.setoid ι) s₀ := rfl
  let eAlg : s₀.Alg ≃ₙₐ[k] JordanUnifiedProd Ω :=
    JordanStructOn.ofLinearEquivAlgEquiv
      (linearEquivJordanUnifiedProdOfCompl ι hι hV Ω) (JordanUnifiedProd.iA Ω) hι_eq
  let φ₀ : s₀.Alg ≃ₙₐ[k] FlagAlgebra P :=
    eAlg.trans (JordanUnifiedProd.mapEquiv P.toJordanExtendingStruct e).symm
  have hφ₀ : ∀ a : A, φ₀ (s₀.incl a) = FlagAlgebra.iA P a := fun a ↦ by
    simp only [φ₀, NonUnitalAlgEquiv.trans_apply]
    have hincl : eAlg (s₀.incl a) = JordanUnifiedProd.iA Ω a :=
      JordanStructOn.ofLinearEquivAlgEquiv_incl _ _ _ a
    rw [hincl]
    exact JordanUnifiedProd.ext_fst_snd rfl (map_zero e.symm)
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ hs₀_mk.trans (Quotient.sound ?_)⟩
  · obtain ⟨ψ, hψ⟩ := (Quotient.exact (hs₀_mk.symm.trans h) : JordanStructOn.Equiv s₀ s)
    exact ⟨ψ.symm.trans φ₀, fun a ↦ by
      simp only [NonUnitalAlgEquiv.trans_apply]; rw [← hψ a, ψ.symm_apply_apply, hφ₀ a]⟩
  · exact ⟨φ₀.trans φ.symm, fun a ↦ by
      simp only [NonUnitalAlgEquiv.trans_apply, hφ₀]; rw [← hφ a, φ.symm_apply_apply]⟩

end ClassificationBijections

end EquivalenceAndClassification

/-! ### 3. Non-associative intended-domain flag Jordan algebra witness -/

section ConcreteWitness

/-- Non-degenerate Peirce-`1/2` flag datum on the `1`-dimensional abelian Jordan algebra
`OneDimJordan ℚ 0`: `D = (1/2) • id`, `λ = 0`, `a_0 = 0`, `α_0 = 1`. -/
def peirceHalfFlagDatum : FlagDatum ℚ (OneDimJordan ℚ 0) where
  D := (1 / 2 : ℚ) • LinearMap.id; lam := 0; a0 := 0; alpha0 := 1
  isFlag := by
    refine ⟨fun u v ↦ UnifiedProd.ext (OneDimJordan.ext ?_) ?_,
      fun u v ↦ UnifiedProd.ext (OneDimJordan.ext ?_) ?_⟩
    · simp only [UnifiedProd.mul_fst, PreFlagDatum.toExtendingDatum_leftAct,
        PreFlagDatum.toExtendingDatum_cocycle, LinearMap.smul_apply, LinearMap.id_apply,
        smul_zero, add_zero, OneDimJordan.val_add, OneDimJordan.val_mul,
        OneDimJordan.val_smul]; ring
    · simp only [UnifiedProd.mul_snd, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_mulV, LinearMap.zero_apply, mul_zero, zero_add]; ring
    · simp only [UnifiedProd.mul_fst, UnifiedProd.mul_snd, PreFlagDatum.toExtendingDatum_leftAct,
        PreFlagDatum.toExtendingDatum_rightAct, PreFlagDatum.toExtendingDatum_cocycle,
        PreFlagDatum.toExtendingDatum_mulV, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.zero_apply, smul_zero, add_zero, mul_zero, zero_add, mul_one,
        OneDimJordan.val_add, OneDimJordan.val_mul, OneDimJordan.val_smul]; ring
    · simp only [UnifiedProd.mul_snd, PreFlagDatum.toExtendingDatum_rightAct,
        PreFlagDatum.toExtendingDatum_mulV, LinearMap.zero_apply, mul_zero, zero_add, mul_one]
      ring

/-- `FlagAlgebra peirceHalfFlagDatum` is a `2`-dimensional flag Jordan algebra over `ℚ` that is
strictly non-associative. -/
theorem isFlagJordanAlgebra_peirceHalf :
    IsFlagJordanAlgebra ℚ (FlagAlgebra peirceHalfFlagDatum) ∧
      Module.finrank ℚ (FlagAlgebra peirceHalfFlagDatum) = 2 ∧
      ∃ x y z : FlagAlgebra peirceHalfFlagDatum, x * y * z ≠ x * (y * z) := by
  have hfin1 : Module.Finite ℚ (OneDimJordan ℚ 0) := Module.Finite.equiv (toOneDimJordan ℚ 0)
  have hOneDim : IsFlagJordanAlgebra ℚ (OneDimJordan ℚ 0) := by
    let chain1 : Fin 2 → NonUnitalSubalgebra ℚ (OneDimJordan ℚ 0) := ![⊥, ⊤]
    refine ⟨inferInstance, hfin1, 1, chain1, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact bot_le
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      let N := (⊥ : NonUnitalSubalgebra ℚ (OneDimJordan ℚ 0)).toSubmodule.comap
        (⊤ : NonUnitalSubalgebra ℚ (OneDimJordan ℚ 0)).toSubmodule.subtype
      have hN_bot : N = ⊥ := by
        ext x; simp only [N, Submodule.mem_comap, Submodule.coe_subtype,
          bot_toSubmodule_eq_bot ℚ (OneDimJordan ℚ 0), Submodule.mem_bot,
          ZeroMemClass.coe_eq_zero]
      have hrn := Submodule.finrank_quotient_add_finrank N
      have hN0 : Module.finrank ℚ N = 0 := by rw [hN_bot]; exact Module.finrank_zero_of_subsingleton
      have hTop1 :
          Module.finrank ℚ (⊤ : NonUnitalSubalgebra ℚ (OneDimJordan ℚ 0)).toSubmodule = 1 :=
        Submodule.topEquiv.finrank_eq.trans
          ((toOneDimJordan ℚ 0).symm.finrank_eq.trans (Module.finrank_self ℚ))
      change Module.finrank ℚ (_ ⧸ N) = 1; omega
  have hFlag : IsFlagJordanAlgebra ℚ (FlagAlgebra peirceHalfFlagDatum) :=
    hOneDim.flagAlgebra peirceHalfFlagDatum
  have hdim : Module.finrank ℚ (FlagAlgebra peirceHalfFlagDatum) = 2 := by
    let eLin : FlagAlgebra peirceHalfFlagDatum ≃ₗ[ℚ] OneDimJordan ℚ 0 × ℚ :=
      { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ JordanUnifiedProd.mk' p.1 p.2,
        left_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [eLin.finrank_eq, Module.finrank_prod, (toOneDimJordan ℚ 0).symm.finrank_eq,
      Module.finrank_self]
  refine ⟨hFlag, hdim, JordanUnifiedProd.mk' 0 1, JordanUnifiedProd.mk' 0 1,
    JordanUnifiedProd.mk' ⟨1⟩ 0, fun hEq ↦ ?_⟩
  have hval := congrArg (fun u ↦ u.fst.val) hEq
  norm_num [JordanUnifiedProd.mul_fst, JordanUnifiedProd.mul_snd, JordanUnifiedProd.mk'_fst,
    JordanUnifiedProd.mk'_snd, peirceHalfFlagDatum] at hval

end ConcreteWitness

end Papers.arxiv_2107_04970
