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

public import Papers.arxiv_2108_06794.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Leibniz Algebras and Modules over Associative Rings (Section 3)

This module formalizes Section 3 of Kurdachenko, Pypka, and Subbotin (`arXiv:2108.06794`),
developing the two-way relationship between left Leibniz algebras and modules over associative
algebras:
1. Given a left Leibniz `R`-algebra `L` and an abelian two-sided ideal `A`, the left
   multiplication map `ϑ : L →ₗ[R] Module.End R A` (`u ↦ (a ↦ ⁅u, a⁆)`) is a Leibniz algebra
   homomorphism into the commutator Lie algebra of `Module.End R A`, whose associative envelope
   `SL(A) = Algebra.adjoin R (Set.range ϑ)` acts naturally on `A`.
2. For a cyclic Leibniz algebra `L` of type (II), `[L, L]` is an abelian ideal, the canonical
   right-center generator `c = α₂⁻¹(α₂ a₁ + ⋯ + αₙ aₙ₋₁ - aₙ)` satisfies `⁅c, c⁆ = 0`,
   `ζʳ(L) = F c`, and `L = [L, L] ⊕ F c`, and left multiplication `l_c` on `[L, L]` is an
   `F`-linear automorphism.
3. Conversely, given an `R`-module `A` and a Lie subalgebra `S ≤ Module.End R A`, the external
   semidirect sum `A × S` equipped with `⁅(a, f), (b, g)⁆ = (f b, ⁅f, g⁆)` is a left Leibniz
   `R`-algebra with `A × {0} ≤ ζˡ(A × S)` (and `{0} × S ≤ ζʳ(A × S)` when `S` is abelian).

## Main declarations

- `Papers.arxiv_2108_06794.IsAbelianIdeal`,
  `Papers.arxiv_2108_06794.abelianIdealLeftMul`,
  `Papers.arxiv_2108_06794.abelianIdealLeftMulHom`,
  `Papers.arxiv_2108_06794.abelianIdealLeftMulLieRange`,
  `Papers.arxiv_2108_06794.abelianIdealAssocEnv`: left multiplication representation of `L` on an
  abelian ideal `A` and its associative subalgebra envelope `SL(A)`.
- `Papers.arxiv_2108_06794.derivedIdeal_isAbelianIdeal`,
  `Papers.arxiv_2108_06794.typeIIElement`,
  `Papers.arxiv_2108_06794.typeIIElement_lie_self`,
  `Papers.arxiv_2108_06794.rightCenter_eq_span_typeIIElement`,
  `Papers.arxiv_2108_06794.isCompl_derivedIdeal_typeIIElement`,
  `Papers.arxiv_2108_06794.typeIILeftMulEquiv`: right-center generator `c` and linear
  automorphism `l_c` on `[L, L]` for cyclic Leibniz algebras of type (II).
- `Papers.arxiv_2108_06794.SemidirectLeibniz`,
  `Papers.arxiv_2108_06794.SemidirectLeibniz.fst_mem_leftCenter`,
  `Papers.arxiv_2108_06794.SemidirectLeibniz.snd_mem_rightCenter_of_abelian`: semidirect
  product left Leibniz algebra `A × S` from a Lie subalgebra `S ≤ Module.End R A`.

## Source correspondence

- `main.tex`, Section 3 (lines 461–473):
  `IsAbelianIdeal`, `abelianIdealLeftMul`, `abelianIdealLeftMulHom`,
  `abelianIdealLeftMulLieRange`, `abelianIdealAssocEnv`.
- `main.tex`, Section 3 (lines 474–491):
  `derivedIdeal_isAbelianIdeal`, `typeIIElement`, `typeIIElement_lie_self`,
  `rightCenter_eq_span_typeIIElement`, `isCompl_derivedIdeal_typeIIElement`,
  `typeIILeftMulEquiv`.
- `main.tex`, Section 3 (lines 493–533):
  `SemidirectLeibniz`, `SemidirectLeibniz.fst_mem_leftCenter`,
  `SemidirectLeibniz.snd_mem_rightCenter_of_abelian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

/-! ### Left Multiplication Representation on an Abelian Ideal -/

/-- A two-sided ideal `A` of a left Leibniz algebra `L` is *abelian* if `⁅x, y⁆ = 0` for all
`x, y ∈ A`. -/
def IsAbelianIdeal (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (A : LeftLeibnizIdeal R L) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ = 0

section AbelianIdealModule

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Left multiplication operator `l_u : A →ₗ[R] A` (`x ↦ ⁅u, x⁆`) on a two-sided ideal `A`. -/
@[expose] def abelianIdealLeftMul (A : LeftLeibnizIdeal R L) (u : L) : Module.End R A where
  toFun x := ⟨⁅u, x.1⁆, A.lie_mem_right x.2⟩
  map_add' x y := Subtype.ext (LeftLeibnizRing.lie_add u x.1 y.1)
  map_smul' r x := Subtype.ext (LeftLeibnizAlgebra.lie_smul r u x.1)

@[simp] theorem abelianIdealLeftMul_apply_coe (A : LeftLeibnizIdeal R L) (u : L) (x : A) :
    ((abelianIdealLeftMul A u x : A) : L) = ⁅u, (x : L)⁆ := rfl

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- When `A` is an abelian ideal of `L`, the map `ϑ : L → Module.End R A` sending `u` to `l_u`
is a left Leibniz algebra homomorphism into the commutator Lie algebra of `Module.End R A`. -/
def abelianIdealLeftMulHom (A : LeftLeibnizIdeal R L) (_hA : IsAbelianIdeal R L A) :
    LeibnizHom R L (Module.End R A) where
  toFun := abelianIdealLeftMul A
  map_add' u v := LinearMap.ext fun x ↦ Subtype.ext (LeftLeibnizRing.add_lie u v x.1)
  map_smul' r u := LinearMap.ext fun x ↦ Subtype.ext (LeftLeibnizAlgebra.smul_lie r u x.1)
  map_lie' u v := LinearMap.ext fun x ↦ Subtype.ext <| by
    change ⁅⁅u, v⁆, (x : L)⁆ = ⁅u, ⁅v, (x : L)⁆⁆ - ⁅v, ⁅u, (x : L)⁆⁆
    rw [leibniz_lie u v (x : L), add_sub_cancel_right]

/-- The image `Im(ϑ)` of `abelianIdealLeftMulHom` as a Lie subalgebra of `Module.End R A`. -/
def abelianIdealLeftMulLieRange (A : LeftLeibnizIdeal R L) (hA : IsAbelianIdeal R L A) :
    LieSubalgebra R (Module.End R A) where
  carrier := Set.range (abelianIdealLeftMulHom A hA)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, map_add _ u v⟩
  smul_mem' := by
    rintro r _ ⟨u, rfl⟩
    exact ⟨r • u, map_smul _ r u⟩
  lie_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨⁅u, v⁆, (abelianIdealLeftMulHom A hA).map_lie u v⟩

/-- The associative subalgebra `SL(A)` of `Module.End R A` generated by `Im(ϑ)`, making `A` a
module over `SL(A)`. -/
def abelianIdealAssocEnv (A : LeftLeibnizIdeal R L) (hA : IsAbelianIdeal R L A) :
    Subalgebra R (Module.End R A) :=
  Algebra.adjoin R (Set.range (abelianIdealLeftMulHom A hA))

end AbelianIdealModule

/-! ### Type (II) Companion Element `c` and Linear Automorphism `l_c` on `[L, L]` -/

section TypeIICompanion

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- The derived ideal `[L, L]` of any finite-dimensional cyclic Leibniz algebra is an abelian
ideal. -/
theorem derivedIdeal_isAbelianIdeal (h : IsCyclicLeibnizBasis b α) :
    IsAbelianIdeal F L (derivedIdeal F L) :=
  fun _ hx _ _ ↦ IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hx _

/-- The canonical right-center generator `c = α₂⁻¹(α₂ a₁ + ⋯ + αₙ aₙ₋₁ - aₙ)` of a cyclic
Leibniz algebra of type (II). -/
noncomputable def typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) : L :=
  (α ⟨1, hII.1⟩)⁻¹ •
    ((∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ • b ⟨k.1, by omega⟩) -
      b ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩)

/-- `typeIIElement h hII` differs from `b 0` by an element of `derivedIdeal F L`. -/
theorem typeIIElement_sub_fst_mem_derivedIdeal (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIIElement h hII - b ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
  rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, typeIIElement, map_sub, map_smul, map_sub,
    Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.sub_apply]
  have hsum : (b.repr (∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ • b ⟨k.1, by omega⟩)) ⟨0, h.hn⟩ =
      α ⟨1, hII.1⟩ := by
    have hn1 : 0 < n - 1 := by have := hII.1; omega
    change (Finsupp.applyAddHom ⟨0, h.hn⟩)
      (b.repr (∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ • b ⟨k.1, by omega⟩)) = α ⟨1, hII.1⟩
    rw [map_sum, map_sum, Finset.sum_eq_single ⟨0, hn1⟩]
    · simp [Module.Basis.repr_self]
    · intro k _ hk
      change (b.repr (α ⟨k.1 + 1, by omega⟩ • b ⟨k.1, by omega⟩)) ⟨0, h.hn⟩ = 0
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by intro h0; exact hk (Fin.ext h0.symm))),
        smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hlast : (b.repr (b ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩)) ⟨0, h.hn⟩ = 0 := by
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; have := hII.1; omega))
  rw [hsum, hlast, sub_zero, smul_eq_mul, inv_mul_cancel₀ hII.2, Module.Basis.repr_self,
    Finsupp.single_eq_same, sub_self]

/-- Left multiplication by `c` agrees with left multiplication by `b 0` on `derivedIdeal F L`. -/
theorem typeIIElement_lie_of_mem_derivedIdeal (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    {x : L} (_hx : x ∈ derivedIdeal F L) :
    ⁅typeIIElement h hII, x⁆ = ⁅b ⟨0, h.hn⟩, x⁆ := by
  have hsub : typeIIElement h hII = b ⟨0, h.hn⟩ + (typeIIElement h hII - b ⟨0, h.hn⟩) :=
    (add_sub_cancel _ _).symm
  rw [hsub, LeftLeibnizRing.add_lie,
    IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h
      (typeIIElement_sub_fst_mem_derivedIdeal h hII) x,
    add_zero]

/-- `⁅b 0, c⁆ = 0` in a cyclic Leibniz algebra of type (II). -/
theorem bracket_fst_typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    ⁅b ⟨0, h.hn⟩, typeIIElement h hII⁆ = 0 := by
  rw [typeIIElement, LeftLeibnizAlgebra.lie_smul, LeftLeibnizRing.lie_sub, lie_finset_sum]
  have hsum : (∑ k : Fin (n - 1), ⁅b ⟨0, h.hn⟩, α ⟨k.1 + 1, by omega⟩ • b ⟨k.1, by omega⟩⁆) =
      ∑ j : Fin n, α j • b j := by
    have hsplit : (∑ j : Fin n, α j • b j) =
        α ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ +
          ∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ • b ⟨k.1 + 1, by omega⟩ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
      exact Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦ α j • b j)
    rw [hsplit, h.hα0, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LeftLeibnizAlgebra.lie_smul, h.step k.1 (by omega)]
  rw [hsum, h.last, sub_self, smul_zero]

/-- `⁅c, c⁆ = 0` for the type (II) companion element `c`. -/
theorem typeIIElement_lie_self (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    ⁅typeIIElement h hII, typeIIElement h hII⁆ = 0 := by
  have hsub : typeIIElement h hII = b ⟨0, h.hn⟩ + (typeIIElement h hII - b ⟨0, h.hn⟩) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hsub]
  rw [LeftLeibnizRing.add_lie,
    IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h
      (typeIIElement_sub_fst_mem_derivedIdeal h hII) _,
    add_zero, ← hsub, bracket_fst_typeIIElement h hII]

/-- The right center `ζʳ(L)` of a cyclic Leibniz algebra of type (II) is spanned by `c`. -/
theorem rightCenter_eq_span_typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    (rightCenter F L).toSubmodule = Submodule.span F {typeIIElement h hII} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hx
    have hx0 : ⁅b ⟨0, h.hn⟩, x⁆ = 0 := hx (b ⟨0, h.hn⟩)
    rw [← b.sum_repr x, lie_finset_sum] at hx0
    have hsplit : (∑ j : Fin n, ⁅b ⟨0, h.hn⟩, b.repr x j • b j⁆) =
        (∑ k : Fin (n - 1), b.repr x ⟨k.1, by omega⟩ • b ⟨k.1 + 1, by omega⟩) +
          b.repr x ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ • (∑ j : Fin n, α j • b j) := by
      have h_last : (∑ j : Fin n, ⁅b ⟨0, h.hn⟩, b.repr x j • b j⁆) =
          (∑ k : Fin (n - 1), ⁅b ⟨0, h.hn⟩, b.repr x ⟨k.1, by omega⟩ • b ⟨k.1, by omega⟩⁆) +
            ⁅b ⟨0, h.hn⟩, b.repr x ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ •
              b ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩⁆ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
        exact Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) ↦ ⁅b ⟨0, h.hn⟩, b.repr x j • b j⁆)
      rw [h_last]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LeftLeibnizAlgebra.lie_smul, h.step k.1 (by omega)]
      · rw [LeftLeibnizAlgebra.lie_smul, h.last]
    rw [hsplit] at hx0
    set lam := b.repr x ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩
    have hα_coord : ∀ j : Fin n, (b.repr (∑ i : Fin n, α i • b i)) j = α j := by
      intro j
      change (Finsupp.applyAddHom j) (b.repr (∑ i : Fin n, α i • b i)) = α j
      rw [map_sum, map_sum, Finset.sum_eq_single j]
      · simp [Module.Basis.repr_self]
      · intro i _ hi
        change (b.repr (α i • b i)) j = 0
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hi.symm, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hcoord : ∀ k : Fin (n - 1),
        b.repr x ⟨k.1, by omega⟩ = -lam * α ⟨k.1 + 1, by omega⟩ := by
      intro k
      have hk_eq := congrArg (fun v : L ↦ (Finsupp.applyAddHom ⟨k.1 + 1, by omega⟩) (b.repr v)) hx0
      rw [map_zero, map_add, map_add, map_sum, map_sum] at hk_eq
      rw [Finset.sum_eq_single k] at hk_eq
      · change (b.repr (b.repr x ⟨k.1, by omega⟩ • b ⟨k.1 + 1, by omega⟩)) ⟨k.1 + 1, by omega⟩ +
          (b.repr (lam • ∑ j : Fin n, α j • b j)) ⟨k.1 + 1, by omega⟩ = 0 at hk_eq
        rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one, smul_eq_mul, hα_coord] at hk_eq
        have h1 := eq_neg_of_add_eq_zero_left hk_eq
        rw [h1]; ring
      · intro k' _ hk'
        change (b.repr (b.repr x ⟨k'.1, by omega⟩ • b ⟨k'.1 + 1, by omega⟩)) ⟨k.1 + 1, by omega⟩ = 0
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by
            intro heq; exact hk' (Fin.ext (Nat.succ.inj heq.symm)))), smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hx_eq : x = (-lam * α ⟨1, hII.1⟩) • typeIIElement h hII := by
      rw [← b.sum_repr x]
      have h_decomp : (∑ j : Fin n, b.repr x j • b j) =
          (∑ k : Fin (n - 1), b.repr x ⟨k.1, by omega⟩ • b ⟨k.1, by omega⟩) +
            lam • b ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
        exact Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) ↦ b.repr x j • b j)
      rw [h_decomp, typeIIElement, smul_smul,
        mul_inv_cancel_right₀ hII.2, smul_sub, Finset.smul_sum]
      simp [hcoord, neg_smul, smul_smul]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizSubalgebra.mem_toSubmodule,
      mem_rightCenter_iff]
    intro y
    rw [← b.sum_repr y, finset_sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LeftLeibnizAlgebra.smul_lie]
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq, bracket_fst_typeIIElement h hII, smul_zero]
    · rw [IsCyclicLeibnizBasis.basis_lie_eq_zero h (Nat.pos_of_ne_zero hi0), smul_zero]

/-- `L` decomposes as the direct sum `[L, L] ⊕ F c` for a cyclic Leibniz algebra of type (II). -/
theorem isCompl_derivedIdeal_typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    IsCompl (derivedIdeal F L).toSubmodule (Submodule.span F {typeIIElement h hII}) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LeftLeibnizIdeal.mem_toSubmodule,
      Submodule.mem_span_singleton] at hx
    obtain ⟨hx_der, r, rfl⟩ := hx
    have h0 : (b.repr (r • typeIIElement h hII)) ⟨0, h.hn⟩ = 0 :=
      (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp hx_der
    have hc0 : (b.repr (typeIIElement h hII)) ⟨0, h.hn⟩ = 1 := by
      have hsub := (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp
        (typeIIElement_sub_fst_mem_derivedIdeal h hII)
      rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        sub_eq_zero] at hsub
      exact hsub
    rw [map_smul, Finsupp.smul_apply, hc0, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨u, hu, hxu⟩ := IsCyclicLeibnizBasis.eq_smul_fst_add_derived h x
    set γ := b.repr x ⟨0, h.hn⟩
    have hrewrite : x = (u - γ • (typeIIElement h hII - b ⟨0, h.hn⟩)) +
        γ • typeIIElement h hII := by
      rw [hxu, smul_sub]
      abel
    rw [hrewrite]
    refine Submodule.add_mem_sup ?_ (Submodule.mem_span_singleton.mpr ⟨γ, rfl⟩)
    exact Submodule.sub_mem _ hu
      (Submodule.smul_mem _ γ (typeIIElement_sub_fst_mem_derivedIdeal h hII))

/-- Every element of `L` in type (II) can be written uniquely as `a + γ • c` with
`a ∈ derivedIdeal F L` and `γ ∈ F`. -/
theorem existsUnique_derivedIdeal_add_smul_typeIIElement
    (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) (x : L) :
    ∃! p : derivedIdeal F L × F, (p.1 : L) + p.2 • typeIIElement h hII = x := by
  have hc := isCompl_derivedIdeal_typeIIElement h hII
  have hmem : x ∈ (derivedIdeal F L).toSubmodule ⊔ Submodule.span F {typeIIElement h hII} := by
    rw [hc.codisjoint.eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨⟨⟨a, ha⟩, γ⟩, hay, ?_⟩
  rintro ⟨⟨a', ha'⟩, γ'⟩ hay'
  have hdiff : a - a' = (γ' - γ) • typeIIElement h hII := by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add]
    calc a + γ • typeIIElement h hII = x := hay
      _ = a' + γ' • typeIIElement h hII := hay'.symm
      _ = γ' • typeIIElement h hII + a' := add_comm _ _
  have h_in_inf : a - a' ∈ (derivedIdeal F L).toSubmodule ⊓
      Submodule.span F {typeIIElement h hII} :=
    ⟨Submodule.sub_mem _ ha ha', hdiff ▸ Submodule.mem_span_singleton.mpr ⟨γ' - γ, rfl⟩⟩
  rw [hc.disjoint.eq_bot, Submodule.mem_bot] at h_in_inf
  have ha_eq : a = a' := sub_eq_zero.mp h_in_inf
  subst ha_eq
  rw [sub_self] at hdiff
  have hc_ne : typeIIElement h hII ≠ 0 := by
    intro hc0
    have hsub := typeIIElement_sub_fst_mem_derivedIdeal h hII
    rw [hc0, zero_sub, neg_mem_iff, IsCyclicLeibnizBasis.mem_derivedIdeal_iff h,
      Module.Basis.repr_self, Finsupp.single_eq_same] at hsub
    exact one_ne_zero hsub
  have hγ_eq : γ = γ' :=
    (eq_of_sub_eq_zero ((smul_eq_zero.mp hdiff.symm).resolve_right hc_ne)).symm
  subst hγ_eq
  rfl

/-- Left multiplication `l_c : [L, L] →ₗ[F] [L, L]` by `c` is an `F`-linear automorphism of
`[L, L]` for a cyclic Leibniz algebra of type (II) (Section 3, lines 480–491). -/
noncomputable def typeIILeftMulEquiv (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    derivedIdeal F L ≃ₗ[F] derivedIdeal F L :=
  LinearEquiv.ofBijective (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII))
    ⟨by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have hx0 : ⁅typeIIElement h hII, x⁆ = 0 := congrArg Subtype.val h0
      rw [typeIIElement_lie_of_mem_derivedIdeal h hII hx] at hx0
      have hmem_rc : x ∈ rightCenter F L := by
        rw [mem_rightCenter_iff]
        intro y
        rw [← b.sum_repr y, finset_sum_lie]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [LeftLeibnizAlgebra.smul_lie]
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
          rw [hi_eq, hx0, smul_zero]
        · rw [IsCyclicLeibnizBasis.basis_lie_eq_zero h (Nat.pos_of_ne_zero hi0), smul_zero]
      have hinf : x ∈ (derivedIdeal F L).toSubmodule ⊓
          Submodule.span F {typeIIElement h hII} :=
        ⟨hx, by rw [← rightCenter_eq_span_typeIIElement h hII]; exact hmem_rc⟩
      rw [(isCompl_derivedIdeal_typeIIElement h hII).disjoint.eq_bot, Submodule.mem_bot] at hinf
      exact Subtype.ext hinf,
     by
      rintro ⟨y, hy⟩
      have hy_span : y ∈ Submodule.span F {x : L | ∃ i : Fin n, 0 < (i : ℕ) ∧ b i = x} := by
        rw [← IsCyclicLeibnizBasis.derivedIdeal_eq_span h]
        exact hy
      revert hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
      · rintro _ ⟨i, hi, rfl⟩ hy
        by_cases hi1 : (i : ℕ) = 1
        · have hi_eq : i = ⟨1, hII.1⟩ := Fin.ext hi1
          subst hi_eq
          let w : L := (α ⟨1, hII.1⟩)⁻¹ •
            (b ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ -
              ∑ k : Fin (n - 2), α ⟨k.1 + 2, by omega⟩ • b ⟨k.1 + 1, by omega⟩)
          have hw_mem : w ∈ derivedIdeal F L := by
            refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
            · exact IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; have := hII.1; omega)
            · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
              exact IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)
          refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
          change ⁅typeIIElement h hII, w⁆ = b ⟨1, hII.1⟩
          rw [typeIIElement_lie_of_mem_derivedIdeal h hII hw_mem]
          dsimp only [w]
          rw [LeftLeibnizAlgebra.lie_smul, LeftLeibnizRing.lie_sub, h.last, lie_finset_sum]
          have hsplit : (∑ j : Fin n, α j • b j) =
              α ⟨1, hII.1⟩ • b ⟨1, hII.1⟩ +
                ∑ k : Fin (n - 2), α ⟨k.1 + 2, by omega⟩ • b ⟨k.1 + 2, by omega⟩ := by
            have hn2 : 2 ≤ n := hII.1
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
            have h0 := Fin.sum_univ_succ (f := fun j : Fin (m + 2) ↦ α j • b j)
            have h1 := Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦ α j.succ • b j.succ)
            have h0_eq : (0 : Fin (m + 2)) = ⟨0, h.hn⟩ := rfl
            rw [h0, h0_eq, h.hα0, zero_smul, zero_add, h1]
            simp only [Fin.succ_zero_eq_one]
            rfl
          rw [hsplit]
          have hsum2 : (∑ k : Fin (n - 2),
              ⁅b ⟨0, h.hn⟩, α ⟨k.1 + 2, by omega⟩ • b ⟨k.1 + 1, by omega⟩⁆) =
              ∑ k : Fin (n - 2), α ⟨k.1 + 2, by omega⟩ • b ⟨k.1 + 2, by omega⟩ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [LeftLeibnizAlgebra.lie_smul, h.step (k.1 + 1) (by omega)]
          rw [hsum2, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hII.2, one_smul]
        · have hi_ge2 : 2 ≤ (i : ℕ) := by omega
          have hpred_pos : 0 < (i : ℕ) - 1 := by omega
          have hpred_lt : (i : ℕ) - 1 < n := by omega
          have hi_val : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
          generalize hp : (i : ℕ) - 1 = p at hpred_pos hpred_lt hi_val
          clear hp
          have heq : i = ⟨p + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          refine ⟨⟨b ⟨p, hpred_lt⟩,
            IsCyclicLeibnizBasis.basis_mem_derivedIdeal h hpred_pos⟩, Subtype.ext ?_⟩
          change ⁅typeIIElement h hII, b ⟨p, hpred_lt⟩⁆ = b i
          rw [typeIIElement_lie_of_mem_derivedIdeal h hII
            (IsCyclicLeibnizBasis.basis_mem_derivedIdeal h hpred_pos)]
          have hstep := h.step p (by omega)
          rwa [← heq] at hstep
      · intro hy0
        exact ⟨0, map_zero _⟩
      · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂ hy12
        have h₁ : x₁ ∈ derivedIdeal F L := by
          rw [← LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.derivedIdeal_eq_span h]
          exact hx₁
        have h₂ : x₂ ∈ derivedIdeal F L := by
          rw [← LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.derivedIdeal_eq_span h]
          exact hx₂
        obtain ⟨u, hu⟩ := ih₁ h₁
        obtain ⟨v, hv⟩ := ih₂ h₂
        exact ⟨u + v, by rw [map_add, hu, hv]; rfl⟩
      · intro r x₁ hx₁ ih₁ hyr
        have h₁ : x₁ ∈ derivedIdeal F L := by
          rw [← LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.derivedIdeal_eq_span h]
          exact hx₁
        obtain ⟨u, hu⟩ := ih₁ h₁
        exact ⟨r • u, by rw [map_smul, hu]; rfl⟩⟩

end TypeIICompanion

/-! ### Dual Construction: Semidirect Left Leibniz Algebra `A × S` -/

section SemidirectConstruction

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- External semidirect sum `A × S` of an `R`-module `A` and a Lie subalgebra
`S ≤ Module.End R A`, equipped with the left Leibniz bracket `⁅(a, f), (b, g)⁆ = (f b, ⁅f, g⁆)`
(Section 3, lines 493–533). -/
abbrev SemidirectLeibniz (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    (S : LieSubalgebra R (Module.End R A)) : Type _ :=
  A × S

namespace SemidirectLeibniz

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
variable {S : LieSubalgebra R (Module.End R A)}

/-- Bracket `⁅(a, f), (b, g)⁆ = ((f : A →ₗ[R] A) b, ⁅f, g⁆)` on `SemidirectLeibniz R A S`. -/
scoped instance instBracket : Bracket (SemidirectLeibniz R A S) (SemidirectLeibniz R A S) where
  bracket x y := ((x.2 : A →ₗ[R] A) y.1, ⁅x.2, y.2⁆)

@[simp] theorem bracket_fst (x y : SemidirectLeibniz R A S) :
    (⁅x, y⁆ : SemidirectLeibniz R A S).1 = (x.2 : A →ₗ[R] A) y.1 := rfl

@[simp] theorem bracket_snd (x y : SemidirectLeibniz R A S) :
    (⁅x, y⁆ : SemidirectLeibniz R A S).2 = ⁅x.2, y.2⁆ := rfl

/-- `SemidirectLeibniz R A S` is a left Leibniz ring (Section 3, lines 505–528). -/
scoped instance instLeftLeibnizRing : LeftLeibnizRing (SemidirectLeibniz R A S) where
  add_lie x y z := Prod.ext (by simp) (add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext (map_add (x.2 : A →ₗ[R] A) y.1 z.1) (lie_add x.2 y.2 z.2)
  leibniz_lie x y z := Prod.ext
    (by
      change (x.2 : A →ₗ[R] A) ((y.2 : A →ₗ[R] A) z.1) =
        (⁅x.2, y.2⁆ : A →ₗ[R] A) z.1 + (y.2 : A →ₗ[R] A) ((x.2 : A →ₗ[R] A) z.1)
      have hcomm : (⁅x.2, y.2⁆ : A →ₗ[R] A) z.1 =
          (x.2 : A →ₗ[R] A) ((y.2 : A →ₗ[R] A) z.1) - (y.2 : A →ₗ[R] A) ((x.2 : A →ₗ[R] A) z.1) :=
        rfl
      rw [hcomm, sub_add_cancel])
    (leibniz_lie x.2 y.2 z.2)

/-- `SemidirectLeibniz R A S` is a left Leibniz `R`-algebra. -/
scoped instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (SemidirectLeibniz R A S) where
  smul_lie r x y := Prod.ext (by simp) (smul_lie r x.2 y.2)
  lie_smul r x y := Prod.ext (map_smul (x.2 : A →ₗ[R] A) r y.1) (lie_smul r x.2 y.2)

/-- Every element `(a, 0)` belongs to the left center `ζˡ(A × S)` (Section 3, line 505). -/
theorem fst_mem_leftCenter (a : A) :
    ((a, (0 : S)) : SemidirectLeibniz R A S) ∈ leftCenter R (SemidirectLeibniz R A S) := by
  rw [mem_leftCenter_iff]
  intro y
  exact Prod.ext rfl (zero_lie y.2)

/-- When `S` is abelian (e.g. generated by a single automorphism `c`), every `(0, f)` belongs to
the right center `ζʳ(A × S)` (Section 3, lines 529–533). -/
theorem snd_mem_rightCenter_of_abelian [IsLieAbelian S] (f : S) :
    (((0 : A), f) : SemidirectLeibniz R A S) ∈ rightCenter R (SemidirectLeibniz R A S) := by
  rw [mem_rightCenter_iff]
  intro y
  exact Prod.ext (map_zero (y.2 : A →ₗ[R] A)) (trivial_lie_zero (↥S) (↥S) y.2 f)

end SemidirectLeibniz

end SemidirectConstruction

end Papers.arxiv_2108_06794
