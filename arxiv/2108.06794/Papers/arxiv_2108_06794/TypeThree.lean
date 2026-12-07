module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06794.TypeOneGroup
public import Papers.arxiv_2108_06794.TypeTwo
public import Papers.arxiv_2108_06794.TypeThreeIdeals
public import PaperLib.GroupTheory.Semigroup.Subdirect

/-!
# Automorphism Groups of Cyclic Leibniz Algebras of Type (III)

This module formalizes Section 5 (`arXiv:2108.06794`, Theorem 5.1 / Theorem C,
`main.tex:697-707`):
1. `typeIIIVIdeal_invariant` and `typeIIIDerivedUIdeal_invariant`: invariance of `V` and `[U, U]`
   under `Aut_{[,]}(L)`, yielding quotient automorphism homomorphisms `quotientAutHom`.
2. `injective_prod_quotientAutHom`, `typeIIIProdHom_injective`, and
   `typeIIIProdHom_range_isSubdirectProduct`: Remak's theorem embedding `Aut_{[,]}(L)` as a
   subdirect product of the induced quotient automorphism subgroups `G₁ ≤ Aut_{[,]}(L / V)`
   (`G₁ ≅ G / C_G(L / V)`) and `G₂ ≤ Aut_{[,]}(L / [U, U])` (`G₂ ≅ G / C_G(L / [U, U])`).
3. `typeIIIQuotVBasis` / `typeIIIQuotV_isTypeI` and `typeIIIQuotUBasis` / `typeIIIQuotU_isTypeII`:
   explicit cyclic Leibniz bases showing that `L ⧸ V` is cyclic of type (I) (described by
   Theorem A) and `L ⧸ [U, U]` is cyclic of type (II) (described by Theorem B), together with
   `typeIIIQuotU_quotientAutHom_surjective` proving `G₂ = Aut_{[,]}(L / [U, U])`.
4. `theorem_C`: sharp statement of Theorem C (`main.tex:698-707`), followed by concrete
   3-dimensional intended-domain witnesses (`nonvacuity_typeI`, `nonvacuity_typeII`,
   `nonvacuity_typeIII`) and `theorem_C_literal_counterexample`.

## Main declarations

- `Papers.arxiv_2108_06794.quotientAut`, `Papers.arxiv_2108_06794.quotientAutHom`: induced
  automorphism homomorphism on `L ⧸ I` for an `Aut_{[,]}(L)`-invariant ideal `I`.
- `Papers.arxiv_2108_06794.injective_prod_quotientAutHom`,
  `Papers.arxiv_2108_06794.typeIIIProdHom`,
  `Papers.arxiv_2108_06794.typeIIIProdHom_range_isSubdirectProduct`: Remak's subdirect product
  embedding of `Aut_{[,]}(L)`.
- `Papers.arxiv_2108_06794.typeIIIQuotVBasis`, `Papers.arxiv_2108_06794.typeIIIQuotV_isTypeI`,
  `Papers.arxiv_2108_06794.typeIIIQuotUBasis`, `Papers.arxiv_2108_06794.typeIIIQuotU_isTypeII`,
  `Papers.arxiv_2108_06794.typeIIIQuotU_quotientAutHom_surjective`: cyclic Leibniz structure of
  `L ⧸ V` (type I) and `L ⧸ [U, U]` (type II), and surjectivity onto `Aut_{[,]}(L ⧸ [U, U])`.
- `Papers.arxiv_2108_06794.theorem_C`: sharp Theorem C (Theorem 5.1, `main.tex:698-707`).
- `Papers.arxiv_2108_06794.theorem_C_literal_counterexample`: 3-dimensional counterexample over `ℚ`
  to the source paper's literal claim that `G₁` is a full Theorem A automorphism group.

## Source correspondence

- `main.tex`, Section 5 (Theorem 5.1 / Theorem C, lines 697–707):
  `typeIIIVIdeal_invariant`, `typeIIIDerivedUIdeal_invariant`, `quotientAutHom`,
  `injective_prod_quotientAutHom`, `typeIIIProdHom_range_isSubdirectProduct`,
  `typeIIIQuotV_isTypeI`, `typeIIIQuotU_isTypeII`, `typeIIIQuotU_quotientAutHom_surjective`,
  `theorem_C`.

## Formalization Notes

- In `main.tex:698-707` (Theorem 5.1 / Theorem C), the source manuscript states that
  `Aut_{[,]}(L)` is a subdirect product of `G₁ = G / C_G(L / V)` and `G₂ = G / C_G(L / [U, U])`
  where `G₁` is a group described in Theorem A (`Aut_{[,]}(L / V)`) and `G₂` is a group
  described in Theorem B (`Aut_{[,]}(L / [U, U])`), inferring this from `L / V ≅ U` being of
  type (I) and `L / [U, U]` being of type (II) (`main.tex:704`). While the quotient homomorphism
  `G → Aut_{[,]}(L / [U, U])` is indeed always surjective (proved in
  `typeIIIQuotU_quotientAutHom_surjective`, so `G₂ = Aut_{[,]}(L / [U, U])` is a Theorem B
  group), the natural quotient homomorphism `G → Aut_{[,]}(L / V)` need not be surjective, so
  `G₁ ≤ Aut_{[,]}(L / V)` can be a proper subgroup. In particular,
  `theorem_C_literal_counterexample` proves on the 3-dimensional type-(III) algebra over `ℚ`
  (`α = ![0, 0, 1]`, `t = 2`) that `G₁` is a proper torsion-free subgroup of `Aut_{[,]}(L ⧸ V)`
  containing no element of order `2`, and hence is not isomorphic to `Aut_{[,]}(L')` for any
  finite-dimensional cyclic left Leibniz algebra `L'` of type (I) over `ℚ`. Accordingly,
  `theorem_C` formalizes the sharp true statement: `L ⧸ V` is of type (I), `L ⧸ [U, U]` is of
  type (II), `G → Aut_{[,]}(L ⧸ [U, U])` is surjective, and `Aut_{[,]}(L)` embeds as a
  subdirect product of `G₁ ≤ Aut_{[,]}(L ⧸ V)` and `G₂ = Aut_{[,]}(L ⧸ [U, U])`.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

section QuotientAut

variable {F : Type u} {L : Type v} [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- An automorphism `f : LeibnizEquiv F L L` preserving a two-sided ideal `I` induces an
automorphism of the quotient `L ⧸ I`. -/
@[expose] def quotientAut (I : LeftLeibnizIdeal F L)
    (hI : ∀ (f : LeibnizEquiv F L L) {x : L}, x ∈ I → f x ∈ I)
    (f : LeibnizEquiv F L L) : LeibnizEquiv F (L ⧸ I) (L ⧸ I) :=
  let fwd := I.mapQ I f.toLeibnizHom fun _ hx ↦ (LeftLeibnizIdeal.mem_comap _ _).mpr (hI f hx)
  let inv := I.mapQ I f.symm.toLeibnizHom fun _ hx ↦
    (LeftLeibnizIdeal.mem_comap _ _).mpr (hI f.symm hx)
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := inv
        left_inv := fun q ↦ by
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            change inv (fwd (I.mkQ x)) = I.mkQ x
            dsimp [fwd, inv]
            exact congrArg I.mkQ (f.symm_apply_apply x)
        right_inv := fun q ↦ by
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            change fwd (inv (I.mkQ x)) = I.mkQ x
            dsimp [fwd, inv]
            exact congrArg I.mkQ (f.apply_symm_apply x) }
    map_lie' := fwd.map_lie' }

@[simp] theorem quotientAut_mkQ (I : LeftLeibnizIdeal F L)
    (hI : ∀ (f : LeibnizEquiv F L L) {x : L}, x ∈ I → f x ∈ I)
    (f : LeibnizEquiv F L L) (x : L) :
    quotientAut I hI f (I.mkQ x) = I.mkQ (f x) := rfl

/-- The group homomorphism `Aut_{[,]}(L) →* Aut_{[,]}(L ⧸ I)` induced by an
`Aut_{[,]}(L)`-invariant ideal `I`, whose kernel is the centralizer `C_G(L / I)`. -/
def quotientAutHom (I : LeftLeibnizIdeal F L)
    (hI : ∀ (f : LeibnizEquiv F L L) {x : L}, x ∈ I → f x ∈ I) :
    LeibnizEquiv F L L →* LeibnizEquiv F (L ⧸ I) (L ⧸ I) where
  toFun := quotientAut I hI
  map_one' := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change quotientAut I hI 1 (I.mkQ x) = (1 : LeibnizEquiv F (L ⧸ I) (L ⧸ I)) (I.mkQ x)
      rw [quotientAut_mkQ]
      rfl
  map_mul' f g := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change quotientAut I hI (f * g) (I.mkQ x) =
        (quotientAut I hI f * quotientAut I hI g) (I.mkQ x)
      rw [quotientAut_mkQ]
      rfl

/-- The kernel of `quotientAutHom I hI` consists of automorphisms acting trivially on `L ⧸ I`,
i.e. `f x - x ∈ I` for all `x : L`. -/
theorem mem_ker_quotientAutHom_iff (I : LeftLeibnizIdeal F L)
    (hI : ∀ (f : LeibnizEquiv F L L) {x : L}, x ∈ I → f x ∈ I)
    (f : LeibnizEquiv F L L) :
    f ∈ (quotientAutHom I hI).ker ↔ ∀ x : L, f x - x ∈ I := by
  rw [MonoidHom.mem_ker, LeibnizEquiv.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h q ↦ ?_⟩
  · have hx := h (I.mkQ x)
    change quotientAut I hI f (I.mkQ x) = (1 : LeibnizEquiv F (L ⧸ I) (L ⧸ I)) (I.mkQ x) at hx
    rw [quotientAut_mkQ] at hx
    have hx0 : I.mkQ (f x) - I.mkQ x = 0 := sub_eq_zero.mpr hx
    rwa [← map_sub, LeftLeibnizIdeal.mkQ_eq_zero_iff] at hx0
  · induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change quotientAut I hI f (I.mkQ x) = I.mkQ x
      rw [quotientAut_mkQ, ← sub_eq_zero, ← map_sub, LeftLeibnizIdeal.mkQ_eq_zero_iff]
      exact h x

end QuotientAut

section TypeThreeMain

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-! ### Characteristic Invariance of `V` and `[U, U]` and Remak's Subdirect Embedding -/

/-- The ideal `V = span {d_t, …, d_{n-1}}` is invariant under every automorphism of `L`. -/
theorem typeIIIVIdeal_invariant (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0)
    (f : LeibnizEquiv F L L) {x : L} (hx : x ∈ typeIIIVIdeal h t ht h_zero) :
    f x ∈ typeIIIVIdeal h t ht h_zero := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule,
    typeIIIVIdeal_eq_lowerCentralSeries h t ht h_zero ht_ne] at hx ⊢
  rw [← aut_map_lowerCentralSeries f (((t : ℕ) + 1 : ℕ) : Ordinal.{v})]
  exact ⟨x, hx, rfl⟩

/-- The ideal `[U, U] = span {d_1, …, d_{t-1}}` is invariant under every automorphism of `L`. -/
theorem typeIIIDerivedUIdeal_invariant (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0)
    (f : LeibnizEquiv F L L) {x : L} (hx : x ∈ typeIIIDerivedUIdeal h t ht h_zero ht_ne) :
    f x ∈ typeIIIDerivedUIdeal h t ht h_zero ht_ne := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule,
    typeIIIDerivedUIdeal_eq_upperCentralSeries h t ht h_zero ht_ne] at hx ⊢
  rw [← aut_map_upperCentralSeries f (((t : ℕ) - 1 : ℕ) : Ordinal.{v}),
    LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizIdeal.mem_map_of_surjective f.surjective]
  exact ⟨x, hx, rfl⟩

/-- Remak's theorem (`C_G(L/V) ∩ C_G(L/[U, U]) = 1`, Section 5, line 706): the product
homomorphism `Aut_{[,]}(L) →* Aut_{[,]}(L ⧸ V) × Aut_{[,]}(L ⧸ [U, U])` is injective. -/
theorem injective_prod_quotientAutHom (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    Function.Injective
      ((quotientAutHom (typeIIIVIdeal h t ht h_zero)
          (typeIIIVIdeal_invariant h t ht h_zero ht_ne)).prod
        (quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
          (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne))) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  rw [MonoidHom.prod_apply, Prod.mk_eq_one] at hf
  have hfV : ∀ x : L, f x - x ∈ typeIIIVIdeal h t ht h_zero :=
    (mem_ker_quotientAutHom_iff _ _ f).mp hf.1
  have hfU : ∀ x : L, f x - x ∈ typeIIIDerivedUIdeal h t ht h_zero ht_ne :=
    (mem_ker_quotientAutHom_iff _ _ f).mp hf.2
  have hdisj := typeIIIVIdeal_disjoint_derivedU h t ht h_zero ht_ne
  ext x
  have hmem_inf : f x - x ∈
      typeIIIVIdeal h t ht h_zero ⊓ typeIIIDerivedUIdeal h t ht h_zero ht_ne := ⟨hfV x, hfU x⟩
  rw [hdisj.eq_bot, LeftLeibnizIdeal.mem_bot, sub_eq_zero] at hmem_inf
  exact hmem_inf

/-- The corestricted homomorphism from `Aut_{[,]}(L)` into the direct product `G₁ × G₂` of the
induced quotient automorphism subgroups `G₁ ≤ Aut_{[,]}(L ⧸ V)` (`G₁ ≅ G / C_G(L / V)`) and
`G₂ ≤ Aut_{[,]}(L ⧸ [U, U])` (`G₂ ≅ G / C_G(L / [U, U])`). -/
noncomputable def typeIIIProdHom (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    LeibnizEquiv F L L →*
      (quotientAutHom (typeIIIVIdeal h t ht h_zero)
        (typeIIIVIdeal_invariant h t ht h_zero ht_ne)).range ×
      (quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
        (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne)).range :=
  ((quotientAutHom (typeIIIVIdeal h t ht h_zero)
      (typeIIIVIdeal_invariant h t ht h_zero ht_ne)).rangeRestrict).prod
    ((quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
      (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne)).rangeRestrict)

/-- `typeIIIProdHom` is an injective group homomorphism into `G₁ × G₂`. -/
theorem typeIIIProdHom_injective (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    Function.Injective (typeIIIProdHom h t ht h_zero ht_ne) := by
  intro f g hfg
  apply injective_prod_quotientAutHom h t ht h_zero ht_ne
  exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hfg))
    (congrArg Subtype.val (congrArg Prod.snd hfg))

/-- The image of `Aut_{[,]}(L)` in `G₁ × G₂` is a subdirect product of the induced subgroups
`G₁ ≤ Aut_{[,]}(L ⧸ V)` and `G₂ ≤ Aut_{[,]}(L ⧸ [U, U])` (Section 5, Theorem 5.1 / Theorem C,
`main.tex:698-707`). -/
theorem typeIIIProdHom_range_isSubdirectProduct (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    (typeIIIProdHom h t ht h_zero ht_ne).range.toSubsemigroup.IsSubdirectProduct := by
  rw [Subsemigroup.isSubdirectProduct_iff_forall_exists]
  refine ⟨fun ⟨g₁, f, hf⟩ ↦ ?_, fun ⟨g₂, f, hf⟩ ↦ ?_⟩
  · refine ⟨⟨_, ⟨f, rfl⟩⟩, ⟨f, Prod.ext (Subtype.ext hf) rfl⟩⟩
  · refine ⟨⟨_, ⟨f, rfl⟩⟩, ⟨f, Prod.ext rfl (Subtype.ext hf)⟩⟩

/-! ### Quotient `L ⧸ V` is a Cyclic Leibniz Algebra of Type (I) -/

lemma repr_eq_zero_of_mem_typeIIIVIdeal (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) {x : L}
    (hx : x ∈ typeIIIVIdeal h t ht h_zero) {i : Fin n} (hit : (i : ℕ) < (t : ℕ)) :
    (typeIIIBasis b α t).repr x i = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule] at hx
  change x ∈ Submodule.span F {z : L | ∃ j : Fin n, (t : ℕ) ≤ (j : ℕ) ∧
    typeIIIBasis b α t j = z} at hx
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨j, hjt, rfl⟩ := hmem
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by omega))]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul r _ _ ha => simp [ha]

/-- The image vectors `d_i + V` (`0 ≤ i < t`) in `L ⧸ V`. -/
noncomputable def typeIIIQuotVVec (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0)
    (i : Fin (t : ℕ)) : L ⧸ typeIIIVIdeal h t ht h_zero :=
  (typeIIIVIdeal h t ht h_zero).mkQ (typeIIIBasis b α t ⟨i.1, lt_trans i.2 t.2⟩)

/-- The basis `{d_0 + V, …, d_{t-1} + V}` of the quotient `L ⧸ V`. -/
noncomputable def typeIIIQuotVBasis (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) :
    Module.Basis (Fin (t : ℕ)) F (L ⧸ typeIIIVIdeal h t ht h_zero) := by
  let V := typeIIIVIdeal h t ht h_zero
  let d := typeIIIBasis b α t
  refine Module.Basis.mk (v := typeIIIQuotVVec h t ht h_zero) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_mem : (∑ i : Fin (t : ℕ), c i • d ⟨i.1, lt_trans i.2 t.2⟩) ∈ V := by
      rw [← LeftLeibnizIdeal.mkQ_eq_zero_iff V, map_sum]
      simpa only [map_smul, typeIIIQuotVVec] using hc
    intro i
    let idx : Fin n := ⟨i.1, lt_trans i.2 t.2⟩
    have hcoord := repr_eq_zero_of_mem_typeIIIVIdeal h t ht h_zero hsum_mem (i := idx) i.2
    change (Finsupp.applyAddHom idx) (d.repr (∑ r : Fin (t : ℕ),
      c r • d ⟨r.1, lt_trans r.2 t.2⟩)) = 0 at hcoord
    rw [map_sum, map_sum] at hcoord
    simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa only [idx, Finsupp.single_eq_same, mul_one] using hcoord
    · intro r _ hr
      have hne : (⟨r.1, lt_trans r.2 t.2⟩ : Fin n) ≠ idx :=
        Fin.ne_of_val_ne (fun hv ↦ hr (Fin.ext hv))
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro q _
    obtain ⟨x, rfl⟩ := V.mkQ_surjective q
    rw [← d.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hjt : (j : ℕ) < (t : ℕ)
    · exact Submodule.subset_span ⟨⟨j.1, hjt⟩, rfl⟩
    · have hjV : d j ∈ V :=
        Submodule.subset_span ⟨j, Nat.not_lt.mp hjt, rfl⟩
      rw [(LeftLeibnizIdeal.mkQ_eq_zero_iff V).mpr hjV]
      exact Submodule.zero_mem _

@[simp] theorem typeIIIQuotVBasis_apply (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (i : Fin (t : ℕ)) :
    typeIIIQuotVBasis h t ht h_zero i =
      (typeIIIVIdeal h t ht h_zero).mkQ (typeIIIBasis b α t ⟨i.1, lt_trans i.2 t.2⟩) := by
  show typeIIIQuotVBasis h t ht h_zero i = _
  rw [typeIIIQuotVBasis, Module.Basis.mk_apply, typeIIIQuotVVec]

/-- `L ⧸ V` with basis `typeIIIQuotVBasis` is a cyclic left Leibniz algebra with zero structure
constants (type I). -/
theorem typeIIIQuotV_isCyclicBasis (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    IsCyclicLeibnizBasis (typeIIIQuotVBasis h t ht h_zero) (fun _ ↦ (0 : F)) where
  hn := by omega
  hα0 := rfl
  step i hi := by
    rw [typeIIIQuotVBasis_apply, typeIIIQuotVBasis_apply, typeIIIQuotVBasis_apply]
    change (LeftLeibnizIdeal.Quotient.mk
      ⁅typeIIIBasis b α t ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩,
        typeIIIBasis b α t ⟨i, lt_trans (Nat.lt_of_succ_lt hi) t.2⟩⁆ :
        L ⧸ typeIIIVIdeal h t ht h_zero) =
      (typeIIIVIdeal h t ht h_zero).mkQ (typeIIIBasis b α t ⟨i + 1, lt_trans hi t.2⟩)
    rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIVec_zero_lie_step_lt h t hi,
      typeIIIBasis_apply]
    rfl
  last := by
    rw [typeIIIQuotVBasis_apply, typeIIIQuotVBasis_apply]
    change (LeftLeibnizIdeal.Quotient.mk
      ⁅typeIIIBasis b α t ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩,
        typeIIIBasis b α t ⟨(t : ℕ) - 1, by omega⟩⁆ : L ⧸ typeIIIVIdeal h t ht h_zero) =
      ∑ j : Fin (t : ℕ), (0 : F) • typeIIIQuotVBasis h t ht h_zero j
    rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne,
      Finset.sum_eq_zero fun _ _ ↦ zero_smul _ _]
    rfl

/-- `L ⧸ V` is a cyclic left Leibniz algebra of type (I). -/
theorem typeIIIQuotV_isTypeI (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    IsTypeI (typeIIIQuotV_isCyclicBasis h t ht h_zero ht_ne) :=
  show IsTypeI (typeIIIQuotV_isCyclicBasis h t ht h_zero ht_ne) from fun _ ↦ rfl

/-! ### Quotient `L ⧸ [U, U]` is a Cyclic Leibniz Algebra of Type (II) -/

/-- Iterated left bracket `[d_0, [d_0, … [d_0, d_t] … ]]` (`k` applications of `[d_0, -]` to
`d_t`). -/
noncomputable def typeIIIShiftVec (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n) :
    ℕ → L
  | 0 => typeIIIBasis b α t t
  | k + 1 => ⁅typeIIIBasis b α t ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩,
      typeIIIShiftVec b α t k⁆

lemma typeIIIShiftVec_of_add_lt (h : IsCyclicLeibnizBasis b α) (t : Fin n) :
    ∀ (k : ℕ) (hk : (t : ℕ) + k < n),
      typeIIIShiftVec b α t k = typeIIIBasis b α t ⟨(t : ℕ) + k, hk⟩
  | 0, hk => by
    have ht_eq : (⟨(t : ℕ) + 0, hk⟩ : Fin n) = t := Fin.ext (by dsimp)
    rw [ht_eq]
    rfl
  | k + 1, hk => by
    rw [typeIIIShiftVec, typeIIIShiftVec_of_add_lt h t k (by omega)]
    have hstep := typeIIIVec_zero_lie_ge_step h t (j := (t : ℕ) + k) (by omega) (by omega)
    have hj_eq : (⟨(t : ℕ) + k + 1, by omega⟩ : Fin n) = ⟨(t : ℕ) + (k + 1), hk⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj_eq] at hstep
    simpa only [typeIIIBasis_apply] using hstep

lemma typeIIIShiftVec_sub (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) :
    typeIIIShiftVec b α t (n - (t : ℕ)) =
      ∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
        α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ •
          typeIIIBasis b α t ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ := by
  have hsub : n - (t : ℕ) = (n - 1 - (t : ℕ)) + 1 := by have := t.2; omega
  rw [hsub, typeIIIShiftVec, typeIIIShiftVec_of_add_lt h t (n - 1 - (t : ℕ))
    (by have := t.2; omega)]
  have hlast_fin : (⟨(t : ℕ) + (n - 1 - (t : ℕ)), by have := t.2; omega⟩ : Fin n) =
      ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ := Fin.ext (by dsimp; have := t.2; omega)
  rw [hlast_fin, typeIIIBasis_apply, typeIIIBasis_apply, typeIIIVec_zero_lie_last h t h_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [typeIIIBasis_apply]

lemma typeIIIShiftVec_sub_add_one (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) :
    typeIIIShiftVec b α t (n - (t : ℕ) + 1) =
      ∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
        α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ •
          typeIIIShiftVec b α t (r.1 - (t : ℕ) + 1) := by
  rw [typeIIIShiftVec, typeIIIShiftVec_sub h t h_zero, lie_finset_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LeftLeibnizAlgebra.lie_smul]
  congr 1
  rcases Finset.mem_Ico.mp r.2 with ⟨hr1, hr2⟩
  have hr_eq : (⟨r.1, hr2⟩ : Fin n) = ⟨(t : ℕ) + (r.1 - (t : ℕ)), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hshift_eq : r.1 - (t : ℕ) + 1 = (r.1 - (t : ℕ)) + 1 := rfl
  rw [hr_eq, hshift_eq, ← typeIIIShiftVec_of_add_lt h t (r.1 - (t : ℕ)) (by omega)]
  rfl

lemma repr_eq_zero_of_mem_typeIIIDerivedUIdeal (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) {x : L}
    (hx : x ∈ typeIIIDerivedUIdeal h t ht h_zero ht_ne) {i : Fin n}
    (hi : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ))) :
    (typeIIIBasis b α t).repr x i = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule] at hx
  change x ∈ Submodule.span F {z : L | ∃ j : Fin n, 1 ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ) ∧
    typeIIIBasis b α t j = z} at hx
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨j, hj1, hjt, rfl⟩ := hmem
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by
      intro hv; apply hi; exact ⟨hv ▸ hj1, hv ▸ hjt⟩))]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul r _ _ ha => simp [ha]

/-- The cyclic basis vectors of `L ⧸ [U, U]` of dimension `n - t + 1`:
`e_0 = (d_0 + d_t) + [U, U]` and `e_k = typeIIIShiftVec b α t k + [U, U]` for `1 ≤ k ≤ n - t`. -/
noncomputable def typeIIIQuotUVec (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0)
    (k : Fin (n - (t : ℕ) + 1)) : L ⧸ typeIIIDerivedUIdeal h t ht h_zero ht_ne :=
  (typeIIIDerivedUIdeal h t ht h_zero ht_ne).mkQ
    (if (k : ℕ) = 0 then typeIIIBasis b α t ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩ +
      typeIIIBasis b α t t else typeIIIShiftVec b α t k.1)

/-- The structure constants `(0, α_t, α_{t+1}, …, α_{n-1})` of `L ⧸ [U, U]` as a cyclic Leibniz
algebra of type (II). -/
@[expose] def typeIIIQuotUAlpha (α : Fin n → F) (t : Fin n) (k : Fin (n - (t : ℕ) + 1)) : F :=
  if hk0 : (k : ℕ) = 0 then 0 else α ⟨(t : ℕ) + ((k : ℕ) - 1), by have := k.2; have := t.2; omega⟩

/-- The basis of `L ⧸ [U, U]` exhibiting it as a cyclic left Leibniz algebra of type (II) of
dimension `n - t + 1`. -/
noncomputable def typeIIIQuotUBasis (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    Module.Basis (Fin (n - (t : ℕ) + 1)) F (L ⧸ typeIIIDerivedUIdeal h t ht h_zero ht_ne) := by
  let UU := typeIIIDerivedUIdeal h t ht h_zero ht_ne
  let d := typeIIIBasis b α t
  let m := n - (t : ℕ) + 1
  have hm2 : 2 ≤ m := by dsimp [m]; have := t.2; omega
  refine Module.Basis.mk (v := typeIIIQuotUVec h t ht h_zero ht_ne) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : L := ∑ k : Fin m, c k •
      (if (k : ℕ) = 0 then d ⟨0, h.hn⟩ + d t else typeIIIShiftVec b α t k.1)
    have hw_mem : w ∈ UU := by
      rw [← LeftLeibnizIdeal.mkQ_eq_zero_iff UU]
      dsimp [w]
      rw [map_sum]
      simpa only [map_smul, typeIIIQuotUVec] using hc
    have hw_decomp : w = c ⟨0, by omega⟩ • (d ⟨0, h.hn⟩ + d t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) < m - 1),
          c k • d ⟨min ((t : ℕ) + (k : ℕ)) (n - 1), by have := h.hn; omega⟩) +
        c ⟨m - 1, by omega⟩ •
          (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
            α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩) := by
      dsimp [w]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m)),
        ← Finset.add_sum_erase (Finset.univ.erase _) _
          (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
            Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)⟩)]
      simp only [↓reduceIte]
      have hlast_ne : m - 1 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlast_ne]
      have hshift_last : typeIIIShiftVec b α t (m - 1) =
          typeIIIShiftVec b α t (n - (t : ℕ)) :=
        congrArg (typeIIIShiftVec b α t) (Nat.add_sub_cancel (n - (t : ℕ)) 1)
      rw [hshift_last, typeIIIShiftVec_sub h t h_zero]
      have hmid_eq :
          (∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase (⟨m - 1, by omega⟩ : Fin m),
            c x • (if (x : ℕ) = 0 then d ⟨0, h.hn⟩ + d t else typeIIIShiftVec b α t x.1)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) < m - 1),
            c k • d ⟨min ((t : ℕ) + (k : ℕ)) (n - 1), by have := h.hn; omega⟩ := by
        refine Finset.sum_bij (fun x _ ↦ x) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have h0 : (x : ℕ) ≠ 0 := fun hv ↦ hx.2.1 (Fin.ext hv)
            omega
          · have hm1 : (x : ℕ) ≠ m - 1 := fun hv ↦ hx.1 (Fin.ext hv)
            have := x.2
            omega
        · intro _ _ _ _ hxy; exact hxy
        · intro k hk
          rw [Finset.mem_filter] at hk
          refine ⟨k, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩, rfl⟩
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          have h0 : (x : ℕ) ≠ 0 := fun hv ↦ hx.2.1 (Fin.ext hv)
          have hm1 : (x : ℕ) ≠ m - 1 := fun hv ↦ hx.1 (Fin.ext hv)
          simp only [h0, ↓reduceIte]
          have hlt : (t : ℕ) + (x : ℕ) < n := by have := x.2; dsimp [m] at *; omega
          rw [typeIIIShiftVec_of_add_lt h t (x : ℕ) hlt]
          congr 2
          exact Fin.ext (by dsimp; omega)
      rw [hmid_eq]
      dsimp [d]
      rw [← Fin.zero_eta]
      abel
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      have hcoord := repr_eq_zero_of_mem_typeIIIDerivedUIdeal h t ht h_zero ht_ne hw_mem
        (i := ⟨0, h.hn⟩) (by dsimp; omega)
      rw [hw_decomp] at hcoord
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord
      have hd00 : (d.repr (d ⟨0, h.hn⟩)) ⟨0, h.hn⟩ = 1 := by
        rw [Module.Basis.repr_self, Finsupp.single_eq_same]
      have hdt0 : (d.repr (d t)) ⟨0, h.hn⟩ = 0 := by
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have hmid0 : (d.repr (∑ k ∈ Finset.univ.filter
          (fun k : Fin m ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) < m - 1),
          c k • d ⟨min ((t : ℕ) + (k : ℕ)) (n - 1), by have := h.hn; omega⟩))
          ⟨0, h.hn⟩ = 0 := by
        change (Finsupp.applyAddHom ⟨0, h.hn⟩) (d.repr _) = 0
        rw [map_sum, map_sum]
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; have := t.2; omega)), mul_zero]
      have htail0 : (d.repr (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
          α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩))
          ⟨0, h.hn⟩ = 0 := by
        change (Finsupp.applyAddHom ⟨0, h.hn⟩) (d.repr _) = 0
        rw [map_sum, map_sum]
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rcases Finset.mem_Ico.mp r.2 with ⟨hr1, _⟩
        rw [Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
      rw [hd00, hdt0, add_zero, mul_one, hmid0, add_zero, htail0, mul_zero, add_zero] at hcoord
      exact hcoord
    have hclast : c ⟨m - 1, by omega⟩ = 0 := by
      have hcoord := repr_eq_zero_of_mem_typeIIIDerivedUIdeal h t ht h_zero ht_ne hw_mem
        (i := t) (by omega)
      rw [hw_decomp, hc0, zero_smul, zero_add] at hcoord
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord
      have hmid0 : (d.repr (∑ k ∈ Finset.univ.filter
          (fun k : Fin m ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) < m - 1),
          c k • d ⟨min ((t : ℕ) + (k : ℕ)) (n - 1), by have := h.hn; omega⟩))
          t = 0 := by
        change (Finsupp.applyAddHom t) (d.repr _) = 0
        rw [map_sum, map_sum]
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        refine mul_eq_zero.mpr (Or.inr (Finsupp.single_eq_of_ne (Fin.ne_of_val_ne ?_)))
        dsimp [m] at hk
        dsimp
        omega
      have htailt : (d.repr (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
          α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩)) t = α t := by
        change (Finsupp.applyAddHom t) (d.repr _) = α t
        rw [map_sum, map_sum]
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self]
        let ht_sub : {x // x ∈ Finset.Ico (t : ℕ) n} :=
          ⟨t.1, Finset.mem_Ico.mpr ⟨le_rfl, t.2⟩⟩
        rw [Finset.sum_eq_single ht_sub]
        · dsimp [ht_sub]
          rw [Finsupp.single_eq_same, mul_one]
        · intro r _ hr
          have hne_fin : (⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ : Fin n) ≠ t :=
            Fin.ne_of_val_ne fun hv ↦ hr (Subtype.ext hv)
          rw [Finsupp.single_eq_of_ne hne_fin.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_attach _ ht_sub) hmem
      rw [hmid0, zero_add, htailt] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right ht_ne
    intro k
    by_cases hk0 : (k : ℕ) = 0
    · exact (Fin.ext hk0 : k = ⟨0, by omega⟩) ▸ hc0
    · by_cases hklast : (k : ℕ) = m - 1
      · exact (Fin.ext hklast : k = ⟨m - 1, by omega⟩) ▸ hclast
      · have hk_mid : 1 ≤ (k : ℕ) ∧ (k : ℕ) < m - 1 := by have := k.2; omega
        let idx : Fin n := ⟨(t : ℕ) + (k : ℕ), by have := k.2; have := t.2; dsimp [m] at *; omega⟩
        have hcoord := repr_eq_zero_of_mem_typeIIIDerivedUIdeal h t ht h_zero ht_ne hw_mem
          (i := idx) (by dsimp [idx]; omega)
        rw [hw_decomp, hc0, hclast, zero_smul, zero_smul, zero_add, add_zero] at hcoord
        change (Finsupp.applyAddHom idx) (d.repr _) = 0 at hcoord
        rw [map_sum, map_sum] at hcoord
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self] at hcoord
        rw [Finset.sum_eq_single k] at hcoord
        · have hmin_eq : (⟨min ((t : ℕ) + (k : ℕ)) (n - 1), by have := h.hn; omega⟩ : Fin n) =
              idx := Fin.ext (by dsimp [idx, m] at *; omega)
          rw [hmin_eq, Finsupp.single_eq_same, mul_one] at hcoord
          exact hcoord
        · intro r hr hne
          rw [Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by
            rw [Finset.mem_filter] at hr
            dsimp [idx, m] at *
            intro hv
            apply hne
            exact Fin.ext (by omega))), mul_zero]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_mid⟩) hmem
  · intro q _
    obtain ⟨x, rfl⟩ := UU.mkQ_surjective q
    have hdt_mem : UU.mkQ (d t) ∈ Submodule.span F
        (Set.range (typeIIIQuotUVec h t ht h_zero ht_ne)) := by
      have hlast_eq : typeIIIQuotUVec h t ht h_zero ht_ne ⟨m - 1, by omega⟩ =
          UU.mkQ (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
            α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩) := by
        dsimp [typeIIIQuotUVec, UU]
        have hlast_ne : m - 1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlast_ne]
        have hshift_last : typeIIIShiftVec b α t (m - 1) =
            typeIIIShiftVec b α t (n - (t : ℕ)) :=
          congrArg (typeIIIShiftVec b α t) (Nat.add_sub_cancel (n - (t : ℕ)) 1)
        rw [hshift_last, typeIIIShiftVec_sub h t h_zero]
      let ht_sub : {x // x ∈ Finset.Ico (t : ℕ) n} :=
        ⟨t.1, Finset.mem_Ico.mpr ⟨le_rfl, t.2⟩⟩
      have hsplit : (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
          α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩) =
          α t • d t + ∑ r ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
            α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ • d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ht_sub)]
      have hdt_eq : UU.mkQ (d t) = (α t)⁻¹ •
          (typeIIIQuotUVec h t ht h_zero ht_ne ⟨m - 1, by omega⟩ -
            ∑ r ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
              α ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ •
                UU.mkQ (d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩)) := by
        rw [hlast_eq, hsplit, map_add]
        simp_rw [← map_smul]
        rw [← map_sum, add_sub_cancel_right, ← map_smul, smul_smul,
          inv_mul_cancel₀ ht_ne, one_smul]
      rw [hdt_eq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨⟨m - 1, by omega⟩, rfl⟩)
        (Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_))
      have hj_ne : r ≠ ht_sub := (Finset.mem_erase.mp hr).1
      rcases Finset.mem_Ico.mp r.2 with ⟨hr1, hr2⟩
      have hr_gt : (t : ℕ) < r.1 := by
        have hv : r.1 ≠ t.1 := fun h0 ↦ hj_ne (Subtype.ext h0)
        omega
      let k : Fin m := ⟨r.1 - (t : ℕ), by dsimp [m]; omega⟩
      have hk_eq : typeIIIQuotUVec h t ht h_zero ht_ne k =
          UU.mkQ (d ⟨r.1, hr2⟩) := by
        dsimp [typeIIIQuotUVec, UU, k]
        have hne0 : r.1 - (t : ℕ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0,
          typeIIIShiftVec_of_add_lt h t (r.1 - (t : ℕ)) (by omega)]
        congr 2
        exact Fin.ext (by dsimp; omega)
      rw [← hk_eq]
      exact Submodule.subset_span ⟨k, rfl⟩
    rw [← d.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : j = ⟨0, h.hn⟩ := Fin.ext hj0
      rw [hj_eq]
      have hd0_eq : UU.mkQ (d ⟨0, h.hn⟩) =
          typeIIIQuotUVec h t ht h_zero ht_ne ⟨0, by omega⟩ - UU.mkQ (d t) := by
        dsimp [typeIIIQuotUVec, UU]
        rw [map_add]
        abel
      rw [hd0_eq]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩) hdt_mem
    · by_cases hjt : (j : ℕ) < (t : ℕ)
      · have hjU : d j ∈ UU :=
          Submodule.subset_span ⟨j, Nat.pos_of_ne_zero hj0, hjt, rfl⟩
        rw [(LeftLeibnizIdeal.mkQ_eq_zero_iff UU).mpr hjU]
        exact Submodule.zero_mem _
      · have hj_ge : (t : ℕ) ≤ (j : ℕ) := Nat.not_lt.mp hjt
        by_cases hjt_eq : (j : ℕ) = (t : ℕ)
        · exact (Fin.ext hjt_eq : j = t) ▸ hdt_mem
        · let k : Fin m := ⟨(j : ℕ) - (t : ℕ), by dsimp [m]; have := j.2; omega⟩
          have hk_eq : typeIIIQuotUVec h t ht h_zero ht_ne k = UU.mkQ (d j) := by
            dsimp [typeIIIQuotUVec, UU, k]
            have hne0 : (j : ℕ) - (t : ℕ) ≠ 0 := by omega
            rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0,
              typeIIIShiftVec_of_add_lt h t ((j : ℕ) - (t : ℕ)) (by have := j.2; omega)]
            congr 2
            exact Fin.ext (by dsimp; omega)
          rw [← hk_eq]
          exact Submodule.subset_span ⟨k, rfl⟩

@[simp] theorem typeIIIQuotUBasis_apply (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0)
    (k : Fin (n - (t : ℕ) + 1)) :
    typeIIIQuotUBasis h t ht h_zero ht_ne k =
      (typeIIIDerivedUIdeal h t ht h_zero ht_ne).mkQ
        (if (k : ℕ) = 0 then typeIIIBasis b α t ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩ +
          typeIIIBasis b α t t else typeIIIShiftVec b α t k.1) := by
  show typeIIIQuotUBasis h t ht h_zero ht_ne k = _
  rw [typeIIIQuotUBasis, Module.Basis.mk_apply, typeIIIQuotUVec]

/-- `L ⧸ [U, U]` with basis `typeIIIQuotUBasis` is a cyclic left Leibniz algebra with structure
constants `(0, α_t, α_{t+1}, …, α_{n-1})`. -/
theorem typeIIIQuotU_isCyclicBasis (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    IsCyclicLeibnizBasis (typeIIIQuotUBasis h t ht h_zero ht_ne) (typeIIIQuotUAlpha α t) where
  hn := by omega
  hα0 := by simp [typeIIIQuotUAlpha]
  step i hi := by
    let UU := typeIIIDerivedUIdeal h t ht h_zero ht_ne
    let d := typeIIIBasis b α t
    have hi_ne_last : (i + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i
    rw [typeIIIQuotUBasis_apply, typeIIIQuotUBasis_apply, typeIIIQuotUBasis_apply]
    simp only [hi_ne_last, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, zero_add]
      have hd1_mem : d ⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩ ∈ UU :=
        Submodule.subset_span ⟨⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩,
          le_rfl, by dsimp; omega, rfl⟩
      have hd1_zero : UU.mkQ (d ⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩) = 0 :=
        (LeftLeibnizIdeal.mkQ_eq_zero_iff UU).mpr hd1_mem
      have hbrack : ⁅d ⟨0, h.hn⟩ + d t, d ⟨0, h.hn⟩ + d t⁆ =
          d ⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩ + typeIIIShiftVec b α t 1 := by
        rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add]
        have hdt0 : ⁅d t, d ⟨0, h.hn⟩⁆ = 0 := by
          dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
        have hdtt : ⁅d t, d t⁆ = 0 := by
          dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
        have hd00 : ⁅d ⟨0, h.hn⟩, d ⟨0, h.hn⟩⁆ =
            d ⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩ := by
          dsimp [d]; rw [typeIIIBasis_apply, typeIIIBasis_apply,
            typeIIIVec_zero_lie_step_lt h t (by omega)]
        rw [hdt0, hdtt, hd00, add_zero, add_zero]
        rfl
      change (LeftLeibnizIdeal.Quotient.mk ⁅d ⟨0, h.hn⟩ + d t, d ⟨0, h.hn⟩ + d t⁆ : L ⧸ UU) =
        UU.mkQ (typeIIIShiftVec b α t 1)
      rw [hbrack, ← UU.mkQ_apply, map_add, hd1_zero, zero_add]
    · simp only [hi0, ↓reduceIte]
      have hdt_zero : ⁅d t, typeIIIShiftVec b α t i⁆ = 0 := by
        dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
      change (LeftLeibnizIdeal.Quotient.mk ⁅d ⟨0, h.hn⟩ + d t, typeIIIShiftVec b α t i⁆ :
        L ⧸ UU) = UU.mkQ (typeIIIShiftVec b α t (i + 1))
      rw [LeftLeibnizRing.add_lie, hdt_zero, add_zero]
      rfl
  last := by
    let UU := typeIIIDerivedUIdeal h t ht h_zero ht_ne
    let d := typeIIIBasis b α t
    let m := n - (t : ℕ) + 1
    have hm1_ne0 : m - 1 ≠ 0 := by dsimp [m]; have := t.2; omega
    have hm1_eq : m - 1 = n - (t : ℕ) := Nat.add_sub_cancel (n - (t : ℕ)) 1
    rw [typeIIIQuotUBasis_apply, typeIIIQuotUBasis_apply]
    simp only [↓reduceIte]
    have hm1_if :
        (if (⟨m - 1, by omega⟩ : Fin m).1 = 0 then d ⟨0, h.hn⟩ + d t
          else typeIIIShiftVec b α t (m - 1)) =
        typeIIIShiftVec b α t (m - 1) := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm1_ne0
    rw [hm1_if]
    have hdt_zero : ⁅d t, typeIIIShiftVec b α t (m - 1)⁆ = 0 := by
      dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
    change (LeftLeibnizIdeal.Quotient.mk ⁅d ⟨0, h.hn⟩ + d t, typeIIIShiftVec b α t (m - 1)⁆ :
      L ⧸ UU) =
      ∑ j : Fin m, typeIIIQuotUAlpha α t j • typeIIIQuotUBasis h t ht h_zero ht_ne j
    rw [LeftLeibnizRing.add_lie, hdt_zero, add_zero, hm1_eq]
    have hsucc_eq : ⁅d ⟨0, h.hn⟩, typeIIIShiftVec b α t (n - (t : ℕ))⁆ =
        typeIIIShiftVec b α t (n - (t : ℕ) + 1) := rfl
    rw [hsucc_eq, typeIIIShiftVec_sub_add_one h t h_zero, ← UU.mkQ_apply, map_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    have h0_term : typeIIIQuotUAlpha α t ⟨0, by omega⟩ •
        typeIIIQuotUBasis h t ht h_zero ht_ne ⟨0, by omega⟩ = 0 := by
      simp [typeIIIQuotUAlpha]
    rw [h0_term, zero_add]
    refine Finset.sum_bij (fun r _ ↦ (⟨r.1 - (t : ℕ) + 1, by
      have hr := Finset.mem_Ico.mp r.2; dsimp [m]; omega⟩ : Fin m))
      ?_ ?_ ?_ ?_
    · intro r _
      have hr := Finset.mem_Ico.mp r.2
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ hrr
      rcases Finset.mem_Ico.mp r₁.2 with ⟨hr₁, _⟩
      rcases Finset.mem_Ico.mp r₂.2 with ⟨hr₂, _⟩
      have hv := congrArg Fin.val hrr
      dsimp at hv
      exact Subtype.ext (by omega)
    · intro j hj
      rw [Finset.mem_erase] at hj
      have hj0 : (j : ℕ) ≠ 0 := fun hv ↦ hj.1 (Fin.ext hv)
      have hj_mem : (t : ℕ) + ((j : ℕ) - 1) ∈ Finset.Ico (t : ℕ) n :=
        Finset.mem_Ico.mpr ⟨by omega, by have := j.2; dsimp [m] at *; omega⟩
      refine ⟨⟨(t : ℕ) + ((j : ℕ) - 1), hj_mem⟩, Finset.mem_attach _ _,
        Fin.ext (by dsimp; omega)⟩
    · intro r _
      rcases Finset.mem_Ico.mp r.2 with ⟨hr1, _⟩
      rw [map_smul, typeIIIQuotUBasis_apply]
      have hne0 : r.1 - (t : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [typeIIIQuotUAlpha, hne0, ↓reduceDIte, ↓reduceIte]
      congr 2
      exact Fin.ext (by dsimp; omega)

/-- `L ⧸ [U, U]` is a cyclic left Leibniz algebra of type (II) (with `α₂ 1 = α t ≠ 0`). -/
theorem typeIIIQuotU_isTypeII (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    IsTypeII (typeIIIQuotU_isCyclicBasis h t ht h_zero ht_ne) := by
  refine ⟨by have := t.2; omega, ?_⟩
  simp only [typeIIIQuotUAlpha, one_ne_zero, ↓reduceDIte, Nat.sub_self, add_zero]
  exact ht_ne

/-- The natural quotient homomorphism `Aut_{[,]}(L) →* Aut_{[,]}(L ⧸ [U, U])` is always
surjective in type (III), so `G₂ = G / C_G(L / [U, U]) ≅ Aut_{[,]}(L ⧸ [U, U])` is indeed
a group described by Theorem B (`main.tex:704-705`). -/
theorem typeIIIQuotU_quotientAutHom_surjective (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    Function.Surjective
      (quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
        (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne)) := by
  intro g
  let UU := typeIIIDerivedUIdeal h t ht h_zero ht_ne
  let V := typeIIIVIdeal h t ht h_zero
  let d := typeIIIBasis b α t
  let hU := typeIIIQuotU_isCyclicBasis h t ht h_zero ht_ne
  let hUII := typeIIIQuotU_isTypeII h t ht h_zero ht_ne
  let cU := typeIIElement hU hUII
  obtain ⟨lam, hlam, -⟩ := typeII_aut_scale_typeIIElement hU hUII g
  have hd0_rc : UU.mkQ (d ⟨0, h.hn⟩) ∈ rightCenter F (L ⧸ UU) := by
    rw [mem_rightCenter_iff]
    intro q
    obtain ⟨x, rfl⟩ := UU.mkQ_surjective q
    rw [← UU.mkQ.map_lie, LeftLeibnizIdeal.mkQ_eq_zero_iff, ← LeftLeibnizIdeal.mem_toSubmodule]
    rw [← d.sum_repr x, finset_sum_lie]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LeftLeibnizAlgebra.smul_lie]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq]
      have h00 : ⁅d ⟨0, h.hn⟩, d ⟨0, h.hn⟩⁆ =
          d ⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩ := by
        dsimp [d]
        rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIVec_zero_lie_step_lt h t (by omega)]
      rw [h00]
      exact Submodule.subset_span
        ⟨⟨1, lt_of_le_of_lt (by omega : 1 ≤ (t : ℕ)) t.2⟩, le_rfl, by dsimp; omega, rfl⟩
    · have hpos : ⁅d i, d ⟨0, h.hn⟩⁆ = 0 := by
        dsimp [d]
        rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (Nat.pos_of_ne_zero hi0)]
      rw [hpos]
      exact Submodule.zero_mem _
  have hd0_span : UU.mkQ (d ⟨0, h.hn⟩) ∈ Submodule.span F {cU} := by
    rw [← rightCenter_eq_span_typeIIElement hU hUII]
    exact hd0_rc
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd0_span
  have hgd0 : g (UU.mkQ (d ⟨0, h.hn⟩)) = (lam : F) • UU.mkQ (d ⟨0, h.hn⟩) := by
    rw [← hr, map_smul, hlam, smul_comm]
  have hV_der : ∀ v ∈ V, v ∈ derivedIdeal F L := by
    intro v hv
    rw [← LeftLeibnizIdeal.mem_toSubmodule] at hv ⊢
    change v ∈ Submodule.span F {z : L | ∃ j : Fin n, (t : ℕ) ≤ (j : ℕ) ∧ d j = z} at hv
    induction hv using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨j, hjt, rfl⟩ := hmem
      dsimp [d]
      rw [typeIIIBasis_apply]
      exact typeIIIVec_mem_derivedIdeal h t (by omega)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha
  have hmkQ_der : ∀ w ∈ derivedIdeal F L, UU.mkQ w ∈ derivedIdeal F (L ⧸ UU) := by
    intro w hw
    rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_def, bracketSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨a, _, c, _, rfl⟩ := hmem
      rw [UU.mkQ.map_lie]
      exact lie_mem_derivedIdeal _ _
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hder_quot_V : ∀ q ∈ derivedIdeal F (L ⧸ UU), ∃ v ∈ V, UU.mkQ v = q := by
    intro q hq
    rw [← LeftLeibnizIdeal.mem_toSubmodule, derivedIdeal_def, bracketSubmodule_def] at hq
    induction hq using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨q₁, _, q₂, _, rfl⟩ := hmem
      obtain ⟨x, rfl⟩ := UU.mkQ_surjective q₁
      obtain ⟨y, rfl⟩ := UU.mkQ_surjective q₂
      rw [← UU.mkQ.map_lie]
      have hw : ⁅x, y⁆ ∈ derivedIdeal F L := lie_mem_derivedIdeal x y
      set w := ⁅x, y⁆
      have hw0 : d.repr w ⟨0, h.hn⟩ = 0 := by
        have hrem : w - d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
          have hsum : w - d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
              ∑ i ∈ Finset.univ.erase ⟨0, h.hn⟩, d.repr w i • d i := by
            have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ d.repr w i • d i)
              (Finset.mem_univ ⟨0, h.hn⟩)
            rw [d.sum_repr w] at h1
            exact (eq_sub_of_add_eq' h1).symm
          rw [hsum, ← LeftLeibnizIdeal.mem_toSubmodule]
          refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
          have hi0 : 0 < (i : ℕ) :=
            Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          dsimp [d]
          rw [typeIIIBasis_apply]
          exact typeIIIVec_mem_derivedIdeal h t hi0
        have hmul0 : d.repr w ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
          have hsub : d ⟨0, h.hn⟩ - b ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
            dsimp [d]
            rw [typeIIIBasis_apply]
            exact typeIIIVec_sub_mem_derivedIdeal h t ⟨0, h.hn⟩
          have hd0_der : d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
            have heq : d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
                w - (w - d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩) := (sub_sub_cancel _ _).symm
            rw [heq]
            exact sub_mem hw hrem
          have heq : d.repr w ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ =
              d.repr w ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ -
                d.repr w ⟨0, h.hn⟩ • (d ⟨0, h.hn⟩ - b ⟨0, h.hn⟩) := by
            rw [smul_sub]; abel
          rw [heq]
          exact sub_mem hd0_der (Submodule.smul_mem _ _ hsub)
        rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hmul0
        exact hmul0
      let v : L := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (t : ℕ) ≤ (i : ℕ)),
        d.repr w i • d i
      refine ⟨v, ?_, ?_⟩
      · rw [← LeftLeibnizIdeal.mem_toSubmodule]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      · conv_rhs => rw [← d.sum_repr w]
        rw [map_sum, map_sum]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n ↦ (t : ℕ) ≤ (i : ℕ))]
        have hzero_part :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (t : ℕ) ≤ (i : ℕ)),
              UU.mkQ (d.repr w i • d i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hit : (i : ℕ) < (t : ℕ) := Nat.not_le.mp (Finset.mem_filter.mp hi).2
          by_cases hi0 : (i : ℕ) = 0
          · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
            rw [hi_eq, hw0, zero_smul, map_zero]
          · have hiU : d i ∈ UU :=
              Submodule.subset_span ⟨i, Nat.pos_of_ne_zero hi0, hit, rfl⟩
            rw [map_smul, (LeftLeibnizIdeal.mkQ_eq_zero_iff UU).mpr hiU, smul_zero]
        rw [hzero_part, add_zero]
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨v₁, hv₁, h₁⟩ := ha
      obtain ⟨v₂, hv₂, h₂⟩ := hb
      exact ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [map_add, h₁, h₂]⟩
    | smul c _ _ ha =>
      obtain ⟨v₁, hv₁, h₁⟩ := ha
      exact ⟨c • v₁, Submodule.smul_mem _ c hv₁, by rw [map_smul, h₁]⟩
  let eV : V.toSubmodule ≃ₗ[F] (derivedIdeal F (L ⧸ UU)).toSubmodule :=
    LinearEquiv.ofBijective
      { toFun := fun v ↦ ⟨UU.mkQ v.1, hmkQ_der v.1 (hV_der v.1 v.2)⟩
        map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add UU.mkQ v₁.1 v₂.1)
        map_smul' := fun c v ↦ Subtype.ext (map_smul UU.mkQ c v.1) }
      ⟨fun v₁ v₂ hv ↦ by
        have hsub : v₁.1 - v₂.1 ∈ V ⊓ UU := by
          change v₁.1 - v₂.1 ∈ V.toSubmodule ∧ v₁.1 - v₂.1 ∈ UU.toSubmodule
          refine ⟨sub_mem v₁.2 v₂.2, ?_⟩
          rw [LeftLeibnizIdeal.mem_toSubmodule, ← LeftLeibnizIdeal.mkQ_eq_zero_iff UU,
            map_sub, sub_eq_zero]
          exact congrArg Subtype.val hv
        rw [(typeIIIVIdeal_disjoint_derivedU h t ht h_zero ht_ne).eq_bot,
          LeftLeibnizIdeal.mem_bot, sub_eq_zero] at hsub
        exact Subtype.ext hsub,
       fun q ↦ by
        obtain ⟨v, hv, hqv⟩ := hder_quot_V q.1 q.2
        exact ⟨⟨v, hv⟩, Subtype.ext hqv⟩⟩
  let gDer : (derivedIdeal F (L ⧸ UU)).toSubmodule ≃ₗ[F]
      (derivedIdeal F (L ⧸ UU)).toSubmodule :=
    { toFun := fun q ↦ ⟨g q.1, (aut_mem_derivedIdeal_iff g).mpr q.2⟩
      invFun := fun q ↦ ⟨g.symm q.1, (aut_mem_derivedIdeal_iff g.symm).mpr q.2⟩
      left_inv := fun q ↦ Subtype.ext (g.symm_apply_apply q.1)
      right_inv := fun q ↦ Subtype.ext (g.apply_symm_apply q.1)
      map_add' := fun q₁ q₂ ↦ Subtype.ext (map_add g q₁.1 q₂.1)
      map_smul' := fun c q ↦ Subtype.ext (map_smul g c q.1) }
  let ψ : V.toSubmodule ≃ₗ[F] V.toSubmodule := (eV.trans gDer).trans eV.symm
  have hψ_mkQ : ∀ v : V.toSubmodule,
      UU.mkQ ((ψ v : V.toSubmodule) : L) = g (UU.mkQ (v : L)) := fun v ↦
    congrArg Subtype.val (eV.apply_symm_apply (gDer (eV v)))
  have hψ_lie : ∀ v : V.toSubmodule,
      ((ψ ⟨⁅d ⟨0, h.hn⟩, (v : L)⁆, V.lie_mem_right v.2⟩ : V.toSubmodule) : L) =
        (lam : F) • ⁅d ⟨0, h.hn⟩, ((ψ v : V.toSubmodule) : L)⁆ := by
    intro v
    have heq : eV (ψ ⟨⁅d ⟨0, h.hn⟩, (v : L)⁆, V.lie_mem_right v.2⟩) =
        eV ⟨(lam : F) • ⁅d ⟨0, h.hn⟩, ((ψ v : V.toSubmodule) : L)⁆,
          V.toSubmodule.smul_mem _ (V.lie_mem_right (ψ v).2)⟩ := by
      apply Subtype.ext
      change UU.mkQ ((ψ ⟨⁅d ⟨0, h.hn⟩, (v : L)⁆, V.lie_mem_right v.2⟩ : V.toSubmodule) : L) =
        UU.mkQ ((lam : F) • ⁅d ⟨0, h.hn⟩, ((ψ v : V.toSubmodule) : L)⁆)
      rw [hψ_mkQ, UU.mkQ.map_lie, g.map_lie, hgd0, ← hψ_mkQ v,
        map_smul, UU.mkQ.map_lie, LeftLeibnizAlgebra.smul_lie]
    exact congrArg Subtype.val (eV.injective heq)
  let mkMap (u : Fˣ) (φ : V.toSubmodule ≃ₗ[F] V.toSubmodule) : L →ₗ[F] L :=
    d.constr F fun i : Fin n ↦
      if hit : (i : ℕ) < (t : ℕ) then ((u : F) ^ ((i : ℕ) + 1)) • d i
      else ((φ ⟨d i, Submodule.subset_span ⟨i, Nat.not_lt.mp hit, rfl⟩⟩ : V.toSubmodule) : L)
  have hmkMap_V : ∀ (u : Fˣ) (φ : V.toSubmodule ≃ₗ[F] V.toSubmodule) (v : V.toSubmodule),
      mkMap u φ (v : L) = ((φ v : V.toSubmodule) : L) := by
    intro u φ ⟨v, hv⟩
    change v ∈ Submodule.span F {z : L | ∃ j : Fin n, (t : ℕ) ≤ (j : ℕ) ∧ d j = z} at hv
    induction hv using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨j, hjt, rfl⟩ := hmem
      have hj_not : ¬ (j : ℕ) < (t : ℕ) := Nat.not_lt.mpr hjt
      dsimp [mkMap]
      rw [Module.Basis.constr_basis]
      simp only [hj_not, ↓reduceDIte]
    | zero => exact (map_zero (mkMap u φ)).trans (congrArg Subtype.val (map_zero φ).symm)
    | add x y hx hy ihx ihy =>
      rw [map_add, ihx, ihy]
      exact (congrArg Subtype.val (map_add φ ⟨x, hx⟩ ⟨y, hy⟩)).symm
    | smul c x hx ihx =>
      rw [map_smul, ihx]
      exact (congrArg Subtype.val (map_smul φ c ⟨x, hx⟩)).symm
  have hmkMap_inv : ∀ (u : Fˣ) (φ : V.toSubmodule ≃ₗ[F] V.toSubmodule),
      (mkMap u φ).comp (mkMap u⁻¹ φ.symm) = LinearMap.id := by
    intro u φ
    refine d.ext fun i ↦ ?_
    change mkMap u φ (mkMap u⁻¹ φ.symm (d i)) = d i
    by_cases hit : (i : ℕ) < (t : ℕ)
    · dsimp [mkMap]
      rw [Module.Basis.constr_basis]
      simp only [hit, ↓reduceDIte, map_smul, Module.Basis.constr_basis]
      rw [smul_smul, ← mul_pow, ← Units.val_mul, inv_mul_cancel u, Units.val_one, one_pow,
        one_smul]
    · let vi : V.toSubmodule := ⟨d i, Submodule.subset_span ⟨i, Nat.not_lt.mp hit, rfl⟩⟩
      change mkMap u φ (mkMap u⁻¹ φ.symm (vi : L)) = d i
      rw [hmkMap_V u⁻¹ φ.symm vi, hmkMap_V u φ (φ.symm vi)]
      exact congrArg Subtype.val (φ.apply_symm_apply vi)
  let fMap : L →ₗ[F] L := mkMap lam ψ
  have hfMap_V := hmkMap_V lam ψ
  let fLin : L ≃ₗ[F] L :=
    LinearEquiv.ofLinearMap fMap (mkMap lam⁻¹ ψ.symm) (hmkMap_inv lam ψ)
      (by simpa only [inv_inv, LinearEquiv.symm_symm] using hmkMap_inv lam⁻¹ ψ.symm)
  let f : LeibnizEquiv F L L :=
    { toLinearEquiv := fLin
      map_lie' := fun {x y} ↦ by
        change fMap ⁅x, y⁆ = ⁅fMap x, fMap y⁆
        rw [← d.sum_repr x, ← d.sum_repr y, finset_sum_lie, map_sum, map_sum, finset_sum_lie]
        refine Finset.sum_congr (ι := Fin n) (M := L) rfl fun i _ ↦ ?_
        rw [LeftLeibnizAlgebra.smul_lie, map_smul, map_smul, LeftLeibnizAlgebra.smul_lie,
          lie_finset_sum, map_sum, map_sum, lie_finset_sum]
        refine congrArg (d.repr x i • ·)
          (Finset.sum_congr (ι := Fin n) (M := L) rfl fun k _ ↦ ?_)
        rw [LeftLeibnizAlgebra.lie_smul, map_smul, map_smul, LeftLeibnizAlgebra.lie_smul]
        refine congrArg (d.repr y k • ·) ?_
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
          rw [hi_eq]
          have hf0 : fMap (d ⟨0, h.hn⟩) = (lam : F) • d ⟨0, h.hn⟩ := by
            have h0t : (⟨0, h.hn⟩ : Fin n).1 < (t : ℕ) := by dsimp; omega
            dsimp [fMap, mkMap]
            rw [Module.Basis.constr_basis]
            simp [h0t]
          rw [hf0, LeftLeibnizAlgebra.smul_lie]
          by_cases hkt : (k : ℕ) < (t : ℕ)
          · have hfk : fMap (d k) = ((lam : F) ^ ((k : ℕ) + 1)) • d k := by
              dsimp [fMap, mkMap]
              rw [Module.Basis.constr_basis]
              simp only [hkt, ↓reduceDIte]
            rw [hfk, LeftLeibnizAlgebra.lie_smul]
            by_cases hk1 : (k : ℕ) + 1 < (t : ℕ)
            · have hlie_dk : ⁅d ⟨0, h.hn⟩, d k⁆ = d ⟨(k : ℕ) + 1, lt_trans hk1 t.2⟩ := by
                have hk_eq : k = ⟨(k : ℕ), lt_trans (Nat.lt_succ_self _) (lt_trans hk1 t.2)⟩ :=
                  Fin.ext rfl
                dsimp [d]
                simp only [typeIIIBasis_apply]
                conv_lhs => rw [hk_eq]
                exact typeIIIVec_zero_lie_step_lt h t hk1
              rw [hlie_dk]
              have hflie : fMap (d ⟨(k : ℕ) + 1, lt_trans hk1 t.2⟩) =
                  ((lam : F) ^ ((k : ℕ) + 2)) • d ⟨(k : ℕ) + 1, lt_trans hk1 t.2⟩ := by
                have hk1' : (⟨(k : ℕ) + 1, lt_trans hk1 t.2⟩ : Fin n).1 < (t : ℕ) := hk1
                dsimp [fMap, mkMap]
                rw [Module.Basis.constr_basis]
                simp only [hk1', ↓reduceDIte]
              rw [hflie, smul_smul, pow_succ']
            · have hk_pred : k = ⟨(t : ℕ) - 1, by have := t.2; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hk_pred]
              have hpred0 : ⁅d ⟨0, h.hn⟩, d ⟨(t : ℕ) - 1, by have := t.2; omega⟩⁆ = 0 := by
                dsimp [d]
                rw [typeIIIBasis_apply, typeIIIBasis_apply]
                exact typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne
              rw [hpred0, map_zero, smul_zero, smul_zero]
          · have hk_ge : (t : ℕ) ≤ (k : ℕ) := Nat.not_lt.mp hkt
            let vk : V.toSubmodule := ⟨d k, Submodule.subset_span ⟨k, hk_ge, rfl⟩⟩
            have hfk : fMap (d k) = ((ψ vk : V.toSubmodule) : L) := hfMap_V vk
            rw [hfk]
            exact (hfMap_V ⟨⁅d ⟨0, h.hn⟩, d k⁆, V.lie_mem_right vk.2⟩).trans (hψ_lie vk)
        · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
          have hdi0 : ⁅d i, d k⁆ = 0 := by
            dsimp [d]
            rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t hi_pos]
          rw [hdi0, map_zero]
          have hfdi_der : fMap (d i) ∈ derivedIdeal F L := by
            by_cases hit : (i : ℕ) < (t : ℕ)
            · dsimp [fMap, mkMap]
              rw [Module.Basis.constr_basis]
              simp only [hit, ↓reduceDIte]
              refine Submodule.smul_mem _ _ ?_
              dsimp [d]
              rw [typeIIIBasis_apply]
              exact typeIIIVec_mem_derivedIdeal h t hi_pos
            · have hi_ge : (t : ℕ) ≤ (i : ℕ) := Nat.not_lt.mp hit
              have hfiV : fMap (d i) ∈ V := by
                rw [hfMap_V ⟨d i, Submodule.subset_span ⟨i, hi_ge, rfl⟩⟩]
                exact (ψ _).2
              exact hV_der _ hfiV
          exact (IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hfdi_der _).symm }
  refine ⟨f, ?_⟩
  ext q
  obtain ⟨x, rfl⟩ := UU.mkQ_surjective q
  change quotientAut UU (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne) f (UU.mkQ x) =
    g (UU.mkQ x)
  rw [quotientAut_mkQ, ← d.sum_repr x]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (d.repr x i • ·) ?_
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
    rw [hi_eq]
    have hf0 : f (d ⟨0, h.hn⟩) = (lam : F) • d ⟨0, h.hn⟩ := by
      have h0t : (⟨0, h.hn⟩ : Fin n).1 < (t : ℕ) := by dsimp; omega
      change fMap (d ⟨0, h.hn⟩) = (lam : F) • d ⟨0, h.hn⟩
      dsimp [fMap, mkMap]
      rw [Module.Basis.constr_basis]
      simp [h0t]
    rw [hf0, map_smul, hgd0]
  · by_cases hit : (i : ℕ) < (t : ℕ)
    · have hiU : d i ∈ UU := Submodule.subset_span ⟨i, Nat.pos_of_ne_zero hi0, hit, rfl⟩
      have hfi : f (d i) = ((lam : F) ^ ((i : ℕ) + 1)) • d i := by
        change fMap (d i) = _
        dsimp [fMap, mkMap]
        rw [Module.Basis.constr_basis]
        simp only [hit, ↓reduceDIte]
      rw [hfi, map_smul, (LeftLeibnizIdeal.mkQ_eq_zero_iff UU).mpr hiU, smul_zero, map_zero]
    · have hi_ge : (t : ℕ) ≤ (i : ℕ) := Nat.not_lt.mp hit
      let vi : V.toSubmodule := ⟨d i, Submodule.subset_span ⟨i, hi_ge, rfl⟩⟩
      have hfi : f (d i) = ((ψ vi : V.toSubmodule) : L) := hfMap_V vi
      rw [hfi]
      exact hψ_mkQ vi

/-! ### Main Theorem C (Theorem 5.1, `main.tex:698-707`) -/

/-- **Theorem C** (Theorem 5.1, `main.tex:698-707`): Let `L` be a finite-dimensional cyclic left
Leibniz algebra of type (III) over a field `F`, with minimal nonzero structure constant index
`t ≥ 2` (1-based `t + 1 ≥ 3`). Then:
1. `L ⧸ V` is a cyclic left Leibniz algebra of type (I) (so `Aut_{[,]}(L ⧸ V)` is described by
   Theorem A), and `G₁ = im(G → Aut_{[,]}(L ⧸ V)) ≅ G / C_G(L / V)` is a subgroup of
   `Aut_{[,]}(L ⧸ V)` (which can be proper; see `theorem_C_literal_counterexample`).
2. `L ⧸ [U, U]` is a cyclic left Leibniz algebra of type (II) (so `Aut_{[,]}(L ⧸ [U, U])` is
   described by Theorem B), and the quotient homomorphism `G → Aut_{[,]}(L ⧸ [U, U])` is
   surjective (`typeIIIQuotU_quotientAutHom_surjective`), so
   `G₂ = G / C_G(L / [U, U]) ≅ Aut_{[,]}(L ⧸ [U, U])`.
3. By Remak's theorem (`C_G(L / V) ∩ C_G(L / [U, U]) = 1`), `Aut_{[,]}(L)` embeds into `G₁ × G₂`
   as a subdirect product of `G₁` and `G₂`. -/
theorem theorem_C (h : IsCyclicLeibnizBasis b α) (hIII : IsTypeIII h) :
    ∃ (t : Fin n) (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0)
      (ht_ne : α t ≠ 0),
      IsTypeI (typeIIIQuotV_isCyclicBasis h t ht h_zero ht_ne) ∧
      IsTypeII (typeIIIQuotU_isCyclicBasis h t ht h_zero ht_ne) ∧
      Function.Surjective
        (quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
          (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne)) ∧
      Function.Injective (typeIIIProdHom h t ht h_zero ht_ne) ∧
      (typeIIIProdHom h t ht h_zero ht_ne).range.toSubsemigroup.IsSubdirectProduct := by
  obtain ⟨t, ht, h_zero, ht_ne⟩ := hIII
  exact ⟨t, ht, h_zero, ht_ne,
    typeIIIQuotV_isTypeI h t ht h_zero ht_ne,
    typeIIIQuotU_isTypeII h t ht h_zero ht_ne,
    typeIIIQuotU_quotientAutHom_surjective h t ht h_zero ht_ne,
    typeIIIProdHom_injective h t ht h_zero ht_ne,
    typeIIIProdHom_range_isSubdirectProduct h t ht h_zero ht_ne⟩

end TypeThreeMain

/-! ### Non-Vacuity Witnesses on Concrete Cyclic Leibniz Algebras -/

section NonVacuity

private lemma exists_cyclicModel3 (α : Fin 3 → ℚ) (hα0 : α ⟨0, by omega⟩ = 0) :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L), IsCyclicLeibnizBasis b α := by
  have hn3 : 1 ≤ 3 := by omega
  let instR : LeftLeibnizRing (CyclicLeibnizModel ℚ 3 hn3 α) :=
    CyclicLeibnizModel.toLeftLeibnizRing hα0
  let instA : LeftLeibnizAlgebra ℚ (CyclicLeibnizModel ℚ 3 hn3 α) :=
    CyclicLeibnizModel.toLeftLeibnizAlgebra hα0
  let b : Module.Basis (Fin 3) ℚ (CyclicLeibnizModel ℚ 3 hn3 α) :=
    Pi.basisFun ℚ (Fin 3)
  exact ⟨CyclicLeibnizModel ℚ 3 hn3 α, instR, instA, b,
    CyclicLeibnizModel.standardBasis_isCyclicLeibnizBasis hα0⟩

/-- Concrete 3-dimensional cyclic left Leibniz algebra over `ℚ` of **type (I)** (`α = 0`),
establishing joint non-vacuity of `IsCyclicLeibnizBasis`, `IsTypeI`, and `theorem_A`. -/
theorem nonvacuity_typeI :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L) (α : Fin 3 → ℚ) (h : IsCyclicLeibnizBasis b α)
      (hI : IsTypeI h),
      Nonempty (LeibnizEquiv ℚ L L ≃*
        oneUnitSubgroup ℚ 3 h.hn ⋊[typeIActionHom h hI] ℚˣ) := by
  let α : Fin 3 → ℚ := fun _ ↦ 0
  obtain ⟨L, instR, instA, b, h⟩ := exists_cyclicModel3 α rfl
  have hI : IsTypeI h := fun _ ↦ rfl
  exact ⟨L, instR, instA, b, α, h, hI, theorem_A h hI⟩

/-- Concrete 3-dimensional cyclic left Leibniz algebra over `ℚ` of **type (II)** (`α = ![0, 1, 0]`),
establishing joint non-vacuity of `IsCyclicLeibnizBasis`, `IsTypeII`,
`theorem_B_normal_subgroup`, and `theorem_B_quotient`. -/
theorem nonvacuity_typeII :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L) (α : Fin 3 → ℚ) (h : IsCyclicLeibnizBasis b α)
      (hII : IsTypeII h),
      Nonempty (typeIICentralizerAut h hII ≃* (typeIIQuotRing ℚ hII.1 α)ˣ) := by
  let α : Fin 3 → ℚ := ![0, 1, 0]
  have hII_coeff : α ⟨1, by omega⟩ ≠ 0 := by dsimp [α]; norm_num
  obtain ⟨L, instR, instA, b, h⟩ := exists_cyclicModel3 α rfl
  have hII : IsTypeII h := ⟨by omega, hII_coeff⟩
  exact ⟨L, instR, instA, b, α, h, hII, theorem_B_normal_subgroup h hII⟩

private lemma exists_typeIII_model :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L) (α : Fin 3 → ℚ) (h : IsCyclicLeibnizBasis b α),
      IsTypeIII h := by
  let α : Fin 3 → ℚ := ![0, 0, 1]
  have hIII_zero : ∀ j : Fin 3, (j : ℕ) < 2 → α j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exfalso; exact Nat.lt_irrefl 2 hj
  have hIII_ne : α ⟨2, by omega⟩ ≠ 0 := by dsimp [α]; norm_num
  obtain ⟨L, instR, instA, b, h⟩ := exists_cyclicModel3 α rfl
  exact ⟨L, instR, instA, b, α, h, ⟨⟨2, by omega⟩, le_rfl, hIII_zero, hIII_ne⟩⟩

/-- Concrete 3-dimensional cyclic left Leibniz algebra over `ℚ` of **type (III)** (`α = ![0, 0, 1]`,
`t = 2`), establishing joint non-vacuity of `IsCyclicLeibnizBasis`, `IsTypeIII`, and
`theorem_C`. -/
theorem nonvacuity_typeIII :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L) (α : Fin 3 → ℚ) (h : IsCyclicLeibnizBasis b α)
      (_ : IsTypeIII h),
      ∃ (t : Fin 3) (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin 3, (j : ℕ) < t → α j = 0)
        (ht_ne : α t ≠ 0),
        IsTypeI (typeIIIQuotV_isCyclicBasis h t ht h_zero ht_ne) ∧
        IsTypeII (typeIIIQuotU_isCyclicBasis h t ht h_zero ht_ne) ∧
        Function.Surjective
          (quotientAutHom (typeIIIDerivedUIdeal h t ht h_zero ht_ne)
            (typeIIIDerivedUIdeal_invariant h t ht h_zero ht_ne)) ∧
        Function.Injective (typeIIIProdHom h t ht h_zero ht_ne) ∧
        (typeIIIProdHom h t ht h_zero ht_ne).range.toSubsemigroup.IsSubdirectProduct := by
  obtain ⟨L, instR, instA, b, α, h, hIII⟩ := exists_typeIII_model
  exact ⟨L, instR, instA, b, α, h, hIII, theorem_C h hIII⟩

/-- Counterexample to the literal claim in Theorem C (`main.tex:698-707`) that
`G₁ = G / C_G(L / V)` is a group described in Theorem A (`Aut_{[,]}(L')` for a cyclic Leibniz
algebra `L'` of type (I)). On the concrete 3-dimensional type-(III) algebra `L` over `ℚ` with
`α = ![0, 0, 1]` and `t = 2`, the induced quotient image `G₁ = (quotientAutHom V ...).range` is
a proper subgroup of `Aut_{[,]}(L ⧸ V)` containing no element of order `2`, whereas every
finite-dimensional cyclic left Leibniz algebra `L'` of type (I) over `ℚ` has an involution in
`Aut_{[,]}(L')`; thus `G₁` is not isomorphic to `Aut_{[,]}(L')` for any type-(I) algebra `L'`
over `ℚ`. -/
theorem theorem_C_literal_counterexample :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (b : Module.Basis (Fin 3) ℚ L) (α : Fin 3 → ℚ) (h : IsCyclicLeibnizBasis b α)
      (_ : IsTypeIII h)
      (t : Fin 3) (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin 3, (j : ℕ) < t → α j = 0)
      (ht_ne : α t ≠ 0),
      let qHom := quotientAutHom (typeIIIVIdeal h t ht h_zero)
        (typeIIIVIdeal_invariant h t ht h_zero ht_ne)
      qHom.range ≠ ⊤ ∧
      (∀ g : qHom.range, g ^ 2 = 1 → g = 1) ∧
      (∀ {L' : Type} [LeftLeibnizRing L'] [LeftLeibnizAlgebra ℚ L']
        {m : ℕ} {b' : Module.Basis (Fin m) ℚ L'} {α' : Fin m → ℚ}
        (h' : IsCyclicLeibnizBasis b' α'), IsTypeI h' →
          IsEmpty (qHom.range ≃* LeibnizEquiv ℚ L' L')) := by
  let α : Fin 3 → ℚ := ![0, 0, 1]
  have hIII_zero : ∀ j : Fin 3, (j : ℕ) < 2 → α j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exfalso; exact Nat.lt_irrefl 2 hj
  have hIII_ne : α ⟨2, by omega⟩ ≠ 0 := by dsimp [α]; norm_num
  obtain ⟨L, instR, instA, b, h⟩ := exists_cyclicModel3 α rfl
  let t : Fin 3 := ⟨2, by omega⟩
  have ht : 2 ≤ (t : ℕ) := le_rfl
  have hIII : IsTypeIII h := ⟨t, ht, hIII_zero, hIII_ne⟩
  let V := typeIIIVIdeal h t ht hIII_zero
  let qHom := quotientAutHom V (typeIIIVIdeal_invariant h t ht hIII_zero hIII_ne)
  let bV := typeIIIQuotVBasis h t ht hIII_zero
  let hV := typeIIIQuotV_isCyclicBasis h t ht hIII_zero hIII_ne
  let hVI := typeIIIQuotV_isTypeI h t ht hIII_zero hIII_ne
  have hlead_one : ∀ f : LeibnizEquiv ℚ L L, leadCoeffHom hV (qHom f) = 1 := by
    intro f
    let d := typeIIIBasis b α t
    have hdt_mem : d t ∈ V := Submodule.subset_span ⟨t, le_rfl, rfl⟩
    have hfdt_mem : f (d t) ∈ V :=
      typeIIIVIdeal_invariant h t ht hIII_zero hIII_ne f hdt_mem
    have hfdt0 : d.repr (f (d t)) ⟨0, by omega⟩ = 0 :=
      repr_eq_zero_of_mem_typeIIIVIdeal h t ht hIII_zero hfdt_mem (i := ⟨0, by omega⟩) (by decide)
    have hfdt1 : d.repr (f (d t)) ⟨1, by omega⟩ = 0 :=
      repr_eq_zero_of_mem_typeIIIVIdeal h t ht hIII_zero hfdt_mem (i := ⟨1, by omega⟩) (by decide)
    let γ : ℚ := d.repr (f (d t)) t
    have hfdt_eq : f (d t) = γ • d t := by
      conv_lhs => rw [← d.sum_repr (f (d t)), Fin.sum_univ_three]
      rw [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin 3) = ⟨1, by omega⟩ from rfl, hfdt0, hfdt1, zero_smul, zero_smul,
        zero_add, zero_add]
      rfl
    have hγ_ne : γ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hfdt_eq
      have hdt0 : d t = 0 := f.injective (hfdt_eq.trans (map_zero f).symm)
      exact d.ne_zero t hdt0
    have hd0t_lie : ⁅d ⟨0, h.hn⟩, d t⁆ = d t := by
      have hlast := typeIIIVec_zero_lie_last h t hIII_zero
      simp only [← typeIIIBasis_apply b α t] at hlast
      have ht_last : (⟨3 - 1, Nat.sub_lt h.hn Nat.one_pos⟩ : Fin 3) = t := rfl
      rw [ht_last] at hlast
      rw [hlast]
      let ht_mem : {x // x ∈ Finset.Ico (t : ℕ) 3} :=
        ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      rw [Finset.sum_eq_single ht_mem]
      · have hαt : α ⟨2, (Finset.mem_Ico.mp ht_mem.2).2⟩ = 1 := rfl
        rw [hαt, one_smul]
      · intro r _ hr
        have hr2 : r.1 = 2 := by
          have := Finset.mem_Ico.mp r.2
          omega
        exact absurd (Subtype.ext hr2) hr
      · intro hmem; exact absurd (Finset.mem_attach _ ht_mem) hmem
    let c₀ : ℚ := d.repr (f (d ⟨0, h.hn⟩)) ⟨0, h.hn⟩
    let c₁ : ℚ := d.repr (f (d ⟨0, h.hn⟩)) ⟨1, by omega⟩
    let c₂ : ℚ := d.repr (f (d ⟨0, h.hn⟩)) t
    have hfd0_eq : f (d ⟨0, h.hn⟩) = c₀ • d ⟨0, h.hn⟩ + c₁ • d ⟨1, by omega⟩ + c₂ • d t := by
      conv_lhs => rw [← d.sum_repr (f (d ⟨0, h.hn⟩)), Fin.sum_univ_three]
      rfl
    have hlie_lhs : f ⁅d ⟨0, h.hn⟩, d t⁆ = γ • d t := by
      rw [hd0t_lie, hfdt_eq]
    have hlie_rhs : ⁅f (d ⟨0, h.hn⟩), f (d t)⁆ = (c₀ * γ) • d t := by
      rw [hfd0_eq, hfdt_eq, LeftLeibnizRing.add_lie, LeftLeibnizRing.add_lie,
        LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.smul_lie,
        LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.lie_smul]
      have h1t : ⁅d ⟨1, by omega⟩, d t⁆ = 0 := by
        dsimp [d]
        rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (i := (1 : Fin 3)) (by decide)]
      have htt : ⁅d t, d t⁆ = 0 := by
        dsimp [d]
        rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (i := t) (by decide)]
      rw [h1t, htt, smul_zero, smul_zero, add_zero, smul_zero, add_zero, hd0t_lie, smul_smul,
        mul_comm c₀ γ]
    have hc0_mul : c₀ * γ = γ := by
      have heq : (c₀ * γ) • d t = γ • d t :=
        hlie_rhs.symm.trans ((f.map_lie (d ⟨0, h.hn⟩) (d t)).symm.trans hlie_lhs)
      have hcoord := congrArg (fun v : L ↦ d.repr v t) heq
      simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] using hcoord
    have hc0_one : c₀ = 1 := mul_right_cancel₀ hγ_ne (hc0_mul.trans (one_mul γ).symm)
    have hq0_eval : qHom f (bV ⟨0, hV.hn⟩) = V.mkQ (f (d ⟨0, h.hn⟩)) := by
      dsimp [qHom, bV]
      rw [typeIIIQuotVBasis_apply]
      rfl
    have hq0 : qHom f (bV ⟨0, hV.hn⟩) =
        (1 : ℚ) • bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩ := by
      rw [hq0_eval, hfd0_eq, map_add, map_add, map_smul, map_smul, map_smul,
        (LeftLeibnizIdeal.mkQ_eq_zero_iff V).mpr hdt_mem, smul_zero, add_zero, hc0_one]
      have hb0 : V.mkQ (d ⟨0, h.hn⟩) = bV ⟨0, hV.hn⟩ := by
        dsimp [bV]; rw [typeIIIQuotVBasis_apply]; rfl
      have hb1 : V.mkQ (d ⟨1, by omega⟩) = bV ⟨1, by decide⟩ := by
        dsimp [bV]; rw [typeIIIQuotVBasis_apply]; rfl
      rw [hb0, hb1]
    have hne01 : (⟨0, hV.hn⟩ : Fin (t : ℕ)) ≠ ⟨1, by decide⟩ :=
      Fin.ne_of_val_ne Nat.zero_ne_one
    ext
    rw [leadCoeffHom_apply_val, hq0, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne01, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero, Units.val_one]
  have hnot_top : qHom.range ≠ ⊤ := by
    intro htop
    let eNeg : LeibnizEquiv ℚ (L ⧸ V) (L ⧸ V) := typeIDiagInvAux hV hVI (-1 : ℚˣ)
    have heMem : eNeg ∈ qHom.range := htop.symm ▸ Subgroup.mem_top eNeg
    obtain ⟨f, hf⟩ := heMem
    have h1 : (leadCoeffHom hV eNeg : ℚ) = -1 := by
      rw [leadCoeffHom_apply_val, typeIDiag_inv_basis0 hV hVI (-1 : ℚˣ), map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rfl
    have h2 : (leadCoeffHom hV eNeg : ℚ) = 1 := by
      rw [← hf, hlead_one f, Units.val_one]
    have hneg : (-1 : ℚ) = 1 := h1.symm.trans h2
    norm_num at hneg
  have hno_inv : ∀ g : qHom.range, g ^ 2 = 1 → g = 1 := by
    rintro ⟨g, f, rfl⟩ hg2
    have hsq : qHom f ^ 2 = 1 := Subtype.ext_iff.mp hg2
    have hc0 : bV.repr (qHom f (bV ⟨0, hV.hn⟩)) ⟨0, hV.hn⟩ = 1 := by
      have := congrArg Units.val (hlead_one f)
      simpa only [leadCoeffHom_apply_val, Units.val_one] using this
    let c₁ : ℚ := bV.repr (qHom f (bV ⟨0, hV.hn⟩)) ⟨1, by decide⟩
    have hq0 : qHom f (bV ⟨0, hV.hn⟩) = bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩ := by
      conv_lhs => rw [← bV.sum_repr (qHom f (bV ⟨0, hV.hn⟩)), Fin.sum_univ_two]
      rw [show (0 : Fin 2) = ⟨0, hV.hn⟩ from rfl, hc0, one_smul]
      rfl
    have hq1 : qHom f (bV ⟨1, by decide⟩) = bV ⟨1, by decide⟩ := by
      have hstep0 : ⁅bV ⟨0, hV.hn⟩, bV ⟨0, hV.hn⟩⁆ = bV ⟨1, by decide⟩ := hV.step 0 (by decide)
      have hlast0 : ⁅bV ⟨0, hV.hn⟩, bV ⟨1, by decide⟩⁆ = 0 := by
        have h1_last : (⟨1, by decide⟩ : Fin (t : ℕ)) =
            ⟨(t : ℕ) - 1, Nat.sub_lt hV.hn Nat.one_pos⟩ := rfl
        rw [h1_last, hV.last]
        exact Finset.sum_eq_zero fun _ _ ↦ zero_smul ℚ _
      have hder1 : bV ⟨1, by decide⟩ ∈ derivedIdeal ℚ (L ⧸ V) :=
        hV.basis_mem_derivedIdeal (i := ⟨1, by decide⟩) (by decide)
      calc qHom f (bV ⟨1, by decide⟩)
          = qHom f ⁅bV ⟨0, hV.hn⟩, bV ⟨0, hV.hn⟩⁆ := congrArg (qHom f) hstep0.symm
        _ = ⁅qHom f (bV ⟨0, hV.hn⟩), qHom f (bV ⟨0, hV.hn⟩)⁆ := (qHom f).map_lie _ _
        _ = ⁅bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩,
              bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩⁆ := by rw [hq0]
        _ = ⁅bV ⟨0, hV.hn⟩, bV ⟨0, hV.hn⟩⁆ + c₁ • ⁅bV ⟨0, hV.hn⟩, bV ⟨1, by decide⟩⁆ := by
            rw [LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie,
              IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero hV hder1 _, smul_zero, add_zero,
              LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul]
        _ = bV ⟨1, by decide⟩ := by rw [hstep0, hlast0, smul_zero, add_zero]
    have hsq0 : (qHom f ^ 2) (bV ⟨0, hV.hn⟩) =
        bV ⟨0, hV.hn⟩ + (c₁ + c₁) • bV ⟨1, by decide⟩ := by
      calc (qHom f ^ 2) (bV ⟨0, hV.hn⟩)
          = qHom f (qHom f (bV ⟨0, hV.hn⟩)) := by rw [sq]; rfl
        _ = qHom f (bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩) := by rw [hq0]
        _ = qHom f (bV ⟨0, hV.hn⟩) + c₁ • qHom f (bV ⟨1, by decide⟩) := by
            rw [map_add, map_smul]
        _ = (bV ⟨0, hV.hn⟩ + c₁ • bV ⟨1, by decide⟩) + c₁ • bV ⟨1, by decide⟩ := by
            rw [hq0, hq1]
        _ = bV ⟨0, hV.hn⟩ + (c₁ + c₁) • bV ⟨1, by decide⟩ := by
            rw [add_assoc, ← add_smul]
    have hc1_sum : c₁ + c₁ = 0 := by
      have heval : (qHom f ^ 2) (bV ⟨0, hV.hn⟩) = bV ⟨0, hV.hn⟩ := by rw [hsq]; rfl
      rw [hsq0] at heval
      have hcoord := congrArg (fun v ↦ bV.repr v ⟨1, by decide⟩) heval
      have hne10 : (⟨1, by decide⟩ : Fin (t : ℕ)) ≠ ⟨0, hV.hn⟩ :=
        Fin.ne_of_val_ne Nat.one_ne_zero
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne10,
        smul_eq_mul, mul_one, zero_add] at hcoord
      exact hcoord
    have hc1 : c₁ = 0 := add_self_eq_zero.mp hc1_sum
    apply Subtype.ext
    ext x
    change qHom f x = x
    rw [← bV.sum_repr x, map_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_smul]
    rw [show (0 : Fin 2) = ⟨0, hV.hn⟩ from rfl, show (1 : Fin 2) = ⟨1, by decide⟩ from rfl,
      hq0, hc1, zero_smul, add_zero, hq1]
  refine ⟨L, instR, instA, b, α, h, hIII, t, ht, hIII_zero, hIII_ne, hnot_top, hno_inv, ?_⟩
  intro L' _ _ m b' α' h' hI'
  refine ⟨fun φ ↦ ?_⟩
  let e' : LeibnizEquiv ℚ L' L' := typeIDiagInvAux h' hI' (-1 : ℚˣ)
  have he'_mem : e' ∈ typeIDiagSubgroup h' hI' := ⟨-1, typeIDiag_inv_basis0 h' hI' (-1 : ℚˣ)⟩
  have he'_ne : e' ≠ 1 := by
    intro he1
    have h0 :=
      congrArg (fun f : LeibnizEquiv ℚ L' L' ↦ b'.repr (f (b' ⟨0, h'.hn⟩)) ⟨0, h'.hn⟩) he1
    rw [typeIDiag_inv_basis0 h' hI' (-1 : ℚˣ), leibnizEquiv_one_apply, map_smul,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h0
    norm_num at h0
  have he'_sq : e' ^ 2 = 1 := by
    let d' : typeIDiagSubgroup h' hI' := ⟨e', he'_mem⟩
    have hd'_val : typeIDiagEquivUnits h' hI' d' = (-1 : ℚˣ) := by
      ext
      change ((leadCoeffHom h' e' : ℚˣ) : ℚ) = ((-1 : ℚˣ) : ℚ)
      rw [leadCoeffHom_apply_val, typeIDiag_inv_basis0 h' hI' (-1 : ℚˣ), map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hsq_u : typeIDiagEquivUnits h' hI' (d' ^ 2) = 1 := by
      rw [map_pow, hd'_val, neg_one_sq]
    have hd'_sq : d' ^ 2 = 1 :=
      (typeIDiagEquivUnits h' hI').injective (hsq_u.trans (map_one _).symm)
    exact congrArg Subtype.val hd'_sq
  have hinv_sq : φ.symm e' ^ 2 = 1 := by
    rw [← map_pow, he'_sq, map_one]
  have hinv_one : φ.symm e' = 1 := hno_inv (φ.symm e') hinv_sq
  have he'_one : e' = 1 := by
    calc e' = φ (φ.symm e') := (φ.apply_symm_apply e').symm
      _ = φ 1 := congrArg φ hinv_one
      _ = 1 := map_one φ
  exact he'_ne he'_one

end NonVacuity

end Papers.arxiv_2108_06794

end
