module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06797.Fitting
public import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Abelian Subalgebras and Ideals of Codimension One in Right Leibniz Algebras

This module formalizes the structure of finite-dimensional right Leibniz algebras containing
abelian subalgebras of codimension one or maximal subalgebras that are abelian, under standard
Lean axioms:

1. Over any field of characteristic different from `2`, every finite-dimensional right Leibniz
   algebra possessing an abelian subalgebra of codimension `1` also possesses an abelian two-sided
   ideal of codimension `1`; hence `α(L) = n - 1` implies `β(L) = n - 1`.
2. In characteristic `2`, the 3-dimensional supersolvable right Leibniz algebra
   `CharTwoCounterexample F` with `[e₁, e₂] = [e₂, e₁] = e₁` and `[e₁, e₁] = e₃` satisfies
   `α(L) = 2` and `β(L) = 1`.
3. Over an algebraically closed field, an abelian subalgebra of a finite-dimensional right Leibniz
   algebra is a maximal subalgebra if and only if it has codimension `1`.
4. Over an arbitrary field, a finite-dimensional solvable right Leibniz algebra has a maximal
   subalgebra that is abelian if and only if either it has an abelian ideal of codimension `1`, or
   it splits over its derived ideal `L²` with one of two explicit chief-factor / Frattini-ideal
   configurations.

## Main declarations

- `Papers.arxiv_2105_06797.isCoatom_of_codim_one`, `beta_eq_of_alpha_codim_one`, `solvcodim1`,
  `Papers.arxiv_2105_06797.exists_isAbelian_ideal_codim_one_of_subalgebra`: replacement of
  codimension-one abelian subalgebras by codimension-one abelian ideals away from char. `2`.
- `Papers.arxiv_2105_06797.CharTwoCounterexample` (`finrank_eq_three`, `isSolvable`,
  `isSupersolvable`, `alpha_eq_two`, `beta_eq_one`): the characteristic-`2` counterexample of
  dimension `3`.
- `Papers.arxiv_2105_06797.isCoatom_iff_codim_one_of_isAbelian`,
  `exists_isCoatom_isAbelian_iff_codim_one`, `exists_isCoatom_isAbelian_iff_alpha_codim_one`:
  equivalence between maximality and codimension one for abelian subalgebras (`IsAlgClosed`).
- `Papers.arxiv_2105_06797.splitsOverDerived_of_isCoatom_of_isAbelian_of_not_ideal`,
  `splitsOverDerived_of_isCoatom_of_isAbelian`, `exists_isCoatom_isAbelian_iff_of_isSolvable`:
  characterization of solvable right Leibniz algebras admitting an abelian maximal subalgebra.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 1, line 77 and
  Section 2, lines 82--116 (``):
  `exists_isAbelian_ideal_codim_one_of_subalgebra`, `beta_eq_of_alpha_codim_one`, `solvcodim1`.
- `main.tex` (`arXiv:2105.06797v1`), Section 2, lines 121--122:
  `CharTwoCounterexample` and its dimension, solvability, supersolvability, `alpha`, and `beta`
  theorems.
- `main.tex` (`arXiv:2105.06797v1`), Section 2, lines 124--136:
  `isCoatom_iff_codim_one_of_isAbelian`, `exists_isCoatom_isAbelian_iff_codim_one`,
  `exists_isCoatom_isAbelian_iff_alpha_codim_one`.
- `main.tex` (`arXiv:2105.06797v1`), Section 2, lines 139--167
  (``): `splitsOverDerived_of_isCoatom_of_isAbelian_of_not_ideal`,
  `splitsOverDerived_of_isCoatom_of_isAbelian`, `exists_isCoatom_isAbelian_iff_of_isSolvable`.

## Formalization Notes

- Section 1, line 77 (`arXiv:2105.06797v1`, `main.tex`): states that `α(L) = n - 1` implies
  `β(L) = n - 1` for supersolvable Leibniz algebras over any field; in characteristic `2`,
  `CharTwoCounterexample F` is 3-dimensional and supersolvable
  (`CharTwoCounterexample.isSupersolvable`) with `α(L) = 2` and `β(L) = 1`, so `(2 : F) ≠ 0` is
  required (`beta_eq_of_alpha_codim_one`).
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

/-! ### 1. Shared dimension and derived-ideal helpers -/

section SharedHelpers

private theorem finrank_sup_span_singleton_of_notMem {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {W : Submodule F V} {x : V}
    (hx : x ∉ W) :
    Module.finrank F ↥(W ⊔ (F ∙ x)) = Module.finrank F ↥W + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ W.zero_mem)
  have hdisj : W ⊓ (F ∙ x) = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyW, hyx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hyW) hx
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (F ∙ x)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx0] at hdim
  exact hdim

private theorem derivedIdeal_le_of_sup_eq_top {R : Type u} {Q : Type v} [CommRing R]
    [RightLeibnizRing Q] [RightLeibnizAlgebra R Q] {M : Subalgebra R Q} (hM : M.IsAbelian)
    {J : Ideal R Q} (htop : M.toSubmodule ⊔ J.toSubmodule = ⊤) :
    derivedIdeal R Q ≤ J := by
  rw [← Ideal.toSubmodule_le_toSubmodule, derivedIdeal_toSubmodule,
    RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
    ← htop, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro x hx y hy
  obtain ⟨m₁, hm₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨m₂, hm₂, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add,
    Subalgebra.isAbelian_iff.mp hM m₁ hm₁ m₂ hm₂, zero_add]
  exact J.add_mem (J.lie_mem_right hj₂) (J.lie_mem_left hj₁)

end SharedHelpers

/-! ### 2. Codimension-one abelian subalgebras and ideals away from characteristic two -/

section CodimOneReplacement

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]
  [FiniteDimensional F L]

/-- Every subalgebra of codimension `1` in a finite-dimensional right Leibniz algebra over a field
is a maximal subalgebra. -/
theorem isCoatom_of_codim_one {A : Subalgebra F L}
    (hcodim : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F L) : IsCoatom A := by
  refine ⟨fun htop ↦ ?_, fun K hAK ↦ ?_⟩
  · rw [htop, Subalgebra.top_toSubmodule, finrank_top] at hcodim; omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (Subalgebra.toSubmodule_lt_toSubmodule.mpr hAK)
    have hle := Submodule.finrank_le K.toSubmodule
    exact Subalgebra.toSubmodule_inj.mp (Submodule.eq_top_of_finrank_eq (by omega))

private def mkAbelianIdealOfCentralSupSpan (K : Submodule F L) (w : L)
    (hK : ∀ v ∈ K, ∀ z : L, ⁅v, z⁆ = 0 ∧ ⁅z, v⁆ = 0) (hww : ⁅w, w⁆ = 0)
    (hw_left : ∀ z : L, ⁅w, z⁆ ∈ F ∙ w) (hw_right : ∀ z : L, ⁅z, w⁆ ∈ F ∙ w) :
    { B : Ideal F L // B.toSubmodule = K ⊔ (F ∙ w) ∧ B.IsAbelian } := by
  let B : Ideal F L :=
    { toSubmodule := K ⊔ (F ∙ w)
      lie_mem_left' := by
        intro x z hx
        obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie, (hK v hv z).1, zero_add]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ c (hw_left z))
      lie_mem_right' := by
        intro z x hx
        obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul, (hK v hv z).2, zero_add]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ c (hw_right z)) }
  refine ⟨B, rfl, Ideal.isAbelian_iff.mpr ?_⟩
  intro x hx y hy
  obtain ⟨v₁, hv₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v₂, hv₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  rw [RightLeibnizRing.add_lie, (hK v₁ hv₁ (v₂ + c₂ • w)).1, zero_add,
    RightLeibnizAlgebra.smul_lie, RightLeibnizRing.lie_add, (hK v₂ hv₂ w).2, zero_add,
    RightLeibnizAlgebra.lie_smul, hww, smul_zero, smul_zero]

/-- Over a field of characteristic different from `2`, if a finite-dimensional right Leibniz algebra
contains an abelian subalgebra of codimension `1`, then it also contains an abelian two-sided ideal
of codimension `1`. -/
theorem exists_isAbelian_ideal_codim_one_of_subalgebra (hchar : (2 : F) ≠ 0)
    {A : Subalgebra F L} (hA : A.IsAbelian)
    (hcodim : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F L) :
    ∃ B : Ideal F L, B.IsAbelian ∧
      Module.finrank F ↥B.toSubmodule + 1 = Module.finrank F L := by
  have hq : Module.finrank F (L ⧸ A.toSubmodule) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank A.toSubmodule; omega
  let bQ := Module.finBasisOfFinrankEq F (L ⧸ A.toSubmodule) hq
  obtain ⟨e₁, he₁q⟩ := A.toSubmodule.mkQ_surjective (bQ 0)
  let π : L →ₗ[F] F := (bQ.coord 0).comp A.toSubmodule.mkQ
  have hπ_e₁ : π e₁ = 1 := by
    change bQ.repr (A.toSubmodule.mkQ e₁) 0 = 1
    rw [he₁q, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hπ_zero : ∀ a ∈ A, π a = 0 := fun a ha ↦ by
    change bQ.coord 0 (Submodule.Quotient.mk a) = 0
    rw [(Submodule.Quotient.mk_eq_zero A.toSubmodule).mpr ha, map_zero]
  have hsub_mem : ∀ x : L, x - π x • e₁ ∈ A := fun x ↦ by
    rw [← Subalgebra.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero]
    change A.toSubmodule.mkQ (x - π x • e₁) = 0
    rw [map_sub, map_smul, he₁q]
    have hsum := bQ.sum_repr (A.toSubmodule.mkQ x)
    rw [Fin.sum_univ_one] at hsum
    exact sub_eq_zero.mpr hsum.symm
  have hmem_iff : ∀ x : L, x ∈ A ↔ π x = 0 := fun x ↦
    ⟨hπ_zero x, fun hx ↦ by simpa [hx] using hsub_mem x⟩
  let leftE₁ : L →ₗ[F] L :=
    { toFun := fun x ↦ ⁅e₁, x⁆
      map_add' := fun x y ↦ RightLeibnizRing.lie_add e₁ x y
      map_smul' := fun r x ↦ RightLeibnizAlgebra.lie_smul r e₁ x }
  let α : L →ₗ[F] F := π.comp leftE₁
  let β : L →ₗ[F] F := π.comp (RightLeibnizAlgebra.rightMul F L e₁)
  let γ₁ : F := π ⁅e₁, e₁⁆
  have h_left : ∀ a ∈ A, ∀ x : L, ⁅a, x⁆ = π x • ⁅a, e₁⁆ := fun a ha x ↦ by
    have h0 : ⁅a, x - π x • e₁⁆ = 0 := Subalgebra.isAbelian_iff.mp hA a ha _ (hsub_mem x)
    rw [RightLeibnizRing.lie_sub, RightLeibnizAlgebra.lie_smul] at h0
    exact sub_eq_zero.mp h0
  have h_right : ∀ a ∈ A, ∀ x : L, ⁅x, a⁆ = π x • ⁅e₁, a⁆ := fun a ha x ↦ by
    have h0 : ⁅x - π x • e₁, a⁆ = 0 := Subalgebra.isAbelian_iff.mp hA _ (hsub_mem x) a ha
    rw [RightLeibnizRing.sub_lie, RightLeibnizAlgebra.smul_lie] at h0
    exact sub_eq_zero.mp h0
  have eq1 : ∀ a ∈ A, γ₁ • ⁅a, e₁⁆ = 0 := fun a ha ↦ by
    have h := h_left a ha ⁅e₁, e₁⁆
    rw [RightLeibnizRing.lie_lie_self] at h; exact h.symm
  have eq2 : ∀ a ∈ A, ∀ b ∈ A, (α b + β b) • ⁅a, e₁⁆ = 0 := fun a ha b _ ↦ by
    have h := h_left a ha (⁅e₁, b⁆ + ⁅b, e₁⁆)
    rw [RightLeibnizRing.lie_lie_add_swap, map_add] at h; exact h.symm
  have eq3 : ∀ a ∈ A, ∀ b ∈ A, α a • ⁅e₁, b⁆ = α b • ⁅e₁, a⁆ := fun a ha b hb ↦ by
    have h := RightLeibnizRing.lie_leibniz e₁ a b
    rw [Subalgebra.isAbelian_iff.mp hA a ha b hb, RightLeibnizRing.lie_zero,
      h_right b hb ⁅e₁, a⁆, h_right a ha ⁅e₁, b⁆] at h
    exact sub_eq_zero.mp h.symm
  have eq4 : ∀ a ∈ A, ∀ b ∈ A, β a • ⁅e₁, b⁆ + β b • ⁅a, e₁⁆ = 0 := fun a ha b hb ↦ by
    have h := RightLeibnizRing.lie_right_leibniz a b e₁
    rw [Subalgebra.isAbelian_iff.mp hA a ha b hb, RightLeibnizRing.zero_lie,
      h_right b hb ⁅a, e₁⁆, h_left a ha ⁅b, e₁⁆] at h
    exact h.symm
  have ideal_of_alpha_beta_zero :
      (∀ a ∈ A, α a = 0) → (∀ a ∈ A, β a = 0) →
      ∃ B : Ideal F L, B.IsAbelian ∧
        Module.finrank F ↥B.toSubmodule + 1 = Module.finrank F L := by
    intro hα0 hβ0
    let B : Ideal F L :=
      { toSubmodule := A.toSubmodule
        lie_mem_left' := fun {a x} ha ↦ by
          rw [h_left a ha x]
          exact A.smul_mem (π x) ((hmem_iff ⁅a, e₁⁆).mpr (hβ0 a ha))
        lie_mem_right' := fun {x a} ha ↦ by
          rw [h_right a ha x]
          exact A.smul_mem (π x) ((hmem_iff ⁅e₁, a⁆).mpr (hα0 a ha)) }
    exact ⟨B, hA, hcodim⟩
  have codim_of_ker_sup_span :
      ∀ {e₂ w : L}, e₂ ∈ A → α e₂ = 1 → π w = 1 →
      Module.finrank F ↥((A.toSubmodule ⊓ LinearMap.ker α) ⊔ (F ∙ w)) + 1 =
        Module.finrank F L := by
    intro e₂ w he₂A hαe₂ hπw
    let K : Submodule F L := A.toSubmodule ⊓ LinearMap.ker α
    have he₂_notK : e₂ ∉ K := fun ⟨_, hk⟩ ↦ one_ne_zero (hαe₂.symm.trans (LinearMap.mem_ker.mp hk))
    have hw_notK : w ∉ K := fun ⟨hwA, _⟩ ↦ one_ne_zero (hπw.symm.trans (hπ_zero w hwA))
    have hKe₂_sup : K ⊔ (F ∙ e₂) = A.toSubmodule := by
      refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr he₂A))
        fun a ha ↦ ?_
      have hmemK : a - α a • e₂ ∈ K := ⟨A.sub_mem ha (A.smul_mem (α a) he₂A), by
        change α (a - α a • e₂) = 0
        rw [map_sub, map_smul, hαe₂, smul_eq_mul, mul_one, sub_self]⟩
      rw [(sub_add_cancel a (α a • e₂)).symm]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hmemK)
        (Submodule.mem_sup_right (Submodule.smul_mem _ (α a) (Submodule.mem_span_singleton_self _)))
    have hdimK : Module.finrank F ↥A.toSubmodule = Module.finrank F ↥K + 1 := by
      rw [← hKe₂_sup, finrank_sup_span_singleton_of_notMem he₂_notK]
    have hdimW := finrank_sup_span_singleton_of_notMem hw_notK
    change Module.finrank F ↥(K ⊔ (F ∙ w)) + 1 = Module.finrank F L
    omega
  by_cases hα0 : ∀ a ∈ A, α a = 0
  · refine ideal_of_alpha_beta_zero hα0 fun b hb ↦ ?_
    by_cases hCaseA : ∀ a ∈ A, ⁅a, e₁⁆ = 0
    · change π ⁅b, e₁⁆ = 0; rw [hCaseA b hb, map_zero]
    · push Not at hCaseA
      obtain ⟨a₀, ha₀A, ha₀ne⟩ := hCaseA
      have hsum : α b + β b = 0 := (smul_eq_zero.mp (eq2 a₀ ha₀A b hb)).resolve_right ha₀ne
      rw [hα0 b hb, zero_add] at hsum; exact hsum
  · push Not at hα0
    obtain ⟨a₁, ha₁A, hαa₁⟩ := hα0
    let e₂ : L := (α a₁)⁻¹ • a₁
    have he₂A : e₂ ∈ A := A.smul_mem _ ha₁A
    have hαe₂ : α e₂ = 1 := by simp [e₂, map_smul, inv_mul_cancel₀ hαa₁]
    let w : L := ⁅e₁, e₂⁆
    have hπw : π w = 1 := hαe₂
    have he₁_b : ∀ b ∈ A, ⁅e₁, b⁆ = α b • w := fun b hb ↦ by
      have h3 := eq3 e₂ he₂A b hb; rwa [hαe₂, one_smul] at h3
    let K : Submodule F L := A.toSubmodule ⊓ LinearMap.ker α
    have he₁_v : ∀ v ∈ K, ⁅e₁, v⁆ = 0 := fun v ⟨hvA, hvα⟩ ↦ by
      rw [he₁_b v hvA, LinearMap.mem_ker.mp hvα, zero_smul]
    have hw_a : ∀ a ∈ A, ⁅w, a⁆ ∈ F ∙ w := fun a ha ↦ by
      rw [h_right a ha w, hπw, one_smul, he₁_b a ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    by_cases hCaseA : ∀ a ∈ A, ⁅a, e₁⁆ = 0
    · have hw_ker : w ∈ leibnizKernel F L := by
        have hswap := lie_add_swap_mem_leibnizKernel (R := F) e₁ e₂
        rwa [hCaseA e₂ he₂A, add_zero] at hswap
      have hK_cent : ∀ v ∈ K, ∀ z : L, ⁅v, z⁆ = 0 ∧ ⁅z, v⁆ = 0 := fun v hv z ↦
        ⟨by rw [h_left v hv.1 z, hCaseA v hv.1, smul_zero],
          by rw [h_right v hv.1 z, he₁_v v hv, smul_zero]⟩
      have hw_right : ∀ z : L, ⁅z, w⁆ ∈ F ∙ w := fun z ↦ by
        rw [lie_eq_zero_of_mem_leibnizKernel hw_ker z]; exact Submodule.zero_mem _
      have hw_left : ∀ z : L, ⁅w, z⁆ ∈ F ∙ w := fun z ↦ by
        rw [(sub_add_cancel z (π z • e₁)).symm, RightLeibnizRing.lie_add,
          RightLeibnizAlgebra.lie_smul]
        refine Submodule.add_mem _ (hw_a _ (hsub_mem z)) (Submodule.smul_mem _ (π z) ?_)
        change ⁅⁅e₁, e₂⁆, e₁⁆ ∈ F ∙ w
        rw [RightLeibnizRing.lie_right_leibniz, hCaseA e₂ he₂A, RightLeibnizRing.lie_zero,
          add_zero, h_right e₂ he₂A ⁅e₁, e₁⁆]
        exact Submodule.smul_mem _ γ₁ (Submodule.mem_span_singleton_self w)
      obtain ⟨B, hBsub, hBab⟩ := mkAbelianIdealOfCentralSupSpan K w hK_cent
        (lie_eq_zero_of_mem_leibnizKernel hw_ker w) hw_left hw_right
      exact ⟨B, hBab, hBsub ▸ codim_of_ker_sup_span he₂A hαe₂ hπw⟩
    · push Not at hCaseA
      obtain ⟨a₀, ha₀A, ha₀ne⟩ := hCaseA
      have he₁e₁_A : ⁅e₁, e₁⁆ ∈ A :=
        (hmem_iff ⁅e₁, e₁⁆).mpr ((smul_eq_zero.mp (eq1 a₀ ha₀A)).resolve_right ha₀ne)
      have hβα : ∀ b ∈ A, β b = -α b := fun b hb ↦
        eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp (eq2 a₀ ha₀A b hb)).resolve_right ha₀ne)
      have hb_e₁ : ∀ b ∈ A, ⁅b, e₁⁆ = -⁅e₁, b⁆ := fun b hb ↦ by
        have h4 := eq4 b hb e₂ he₂A
        rw [hβα b hb, hβα e₂ he₂A, hαe₂, neg_smul, neg_one_smul, ← he₁_b b hb, ← neg_add,
          neg_eq_zero] at h4
        exact eq_neg_of_add_eq_zero_right h4
      let u₂ : L := w - e₁
      have hu₂A : u₂ ∈ A := by rw [hmem_iff, map_sub, hπw, hπ_e₁, sub_self]
      have hw_eq : w = e₁ + u₂ := by simp [u₂]
      have hlhs : ⁅e₁, w⁆ = ⁅e₁, e₁⁆ + ⁅e₁, u₂⁆ := by
        conv_lhs => rw [hw_eq]
        exact RightLeibnizRing.lie_add e₁ e₁ u₂
      have hrhs : ⁅e₁, w⁆ = -⁅e₁, e₁⁆ + ⁅e₁, u₂⁆ := by
        change ⁅e₁, ⁅e₁, e₂⁆⁆ = -⁅e₁, e₁⁆ + ⁅e₁, u₂⁆
        rw [RightLeibnizRing.lie_leibniz,
          Subalgebra.isAbelian_iff.mp hA ⁅e₁, e₁⁆ he₁e₁_A e₂ he₂A, zero_sub]
        change -⁅w, e₁⁆ = -⁅e₁, e₁⁆ + ⁅e₁, u₂⁆
        rw [hw_eq, RightLeibnizRing.add_lie, hb_e₁ u₂ hu₂A]; abel
      have he₁_sq : ⁅e₁, e₁⁆ = 0 :=
        (smul_eq_zero.mp (by
          rw [two_smul]
          exact add_eq_zero_iff_eq_neg.mpr
            (add_right_cancel (hlhs.symm.trans hrhs)) : (2 : F) • ⁅e₁, e₁⁆ = 0)).resolve_left hchar
      have hlie_self : ∀ z : L, ⁅z, z⁆ = 0 := fun z ↦ by
        let a := z - π z • e₁
        have ha : a ∈ A := hsub_mem z
        have hz : z = a + π z • e₁ := (sub_add_cancel z (π z • e₁)).symm
        rw [hz]
        simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add,
          RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul,
          Subalgebra.isAbelian_iff.mp hA a ha a ha, he₁_sq, hb_e₁ a ha, smul_zero, add_zero,
          zero_add, smul_neg, add_neg_cancel]
      have hskew : ∀ x y : L, ⁅x, y⁆ = -⁅y, x⁆ := fun x y ↦ by
        have h0 := hlie_self (x + y)
        rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
          hlie_self x, hlie_self y, zero_add, add_zero] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hK_cent : ∀ v ∈ K, ∀ z : L, ⁅v, z⁆ = 0 ∧ ⁅z, v⁆ = 0 := fun v hv z ↦ by
        have hzv : ⁅z, v⁆ = 0 := by rw [h_right v hv.1 z, he₁_v v hv, smul_zero]
        exact ⟨by rw [hskew v z, hzv, neg_zero], hzv⟩
      have hw_left : ∀ z : L, ⁅w, z⁆ ∈ F ∙ w := fun z ↦ by
        rw [(sub_add_cancel z (π z • e₁)).symm, RightLeibnizRing.lie_add,
          RightLeibnizAlgebra.lie_smul]
        refine Submodule.add_mem _ (hw_a _ (hsub_mem z)) (Submodule.smul_mem _ (π z) ?_)
        rw [hskew w e₁, hlhs, he₁_sq, zero_add, he₁_b u₂ hu₂A, ← neg_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
      have hw_right : ∀ z : L, ⁅z, w⁆ ∈ F ∙ w := fun z ↦ by
        rw [hskew z w]; exact Submodule.neg_mem _ (hw_left z)
      obtain ⟨B, hBsub, hBab⟩ := mkAbelianIdealOfCentralSupSpan K w hK_cent
        (hlie_self w) hw_left hw_right
      exact ⟨B, hBab, hBsub ▸ codim_of_ker_sup_span he₂A hαe₂ hπw⟩

/-- Over a field of characteristic different from `2`, if `α(L) + 1 = dim L`, then
`β(L) + 1 = dim L`. -/
theorem beta_eq_of_alpha_codim_one (hchar : (2 : F) ≠ 0)
    (halpha : alpha F L + 1 = Module.finrank F L) :
    beta F L + 1 = Module.finrank F L := by
  obtain ⟨A, hA, hAdim⟩ := exists_isAbelian_subalgebra_finrank_eq_alpha (F := F) (L := L)
  obtain ⟨B, hB, hBdim⟩ := exists_isAbelian_ideal_codim_one_of_subalgebra hchar hA
    (hAdim.symm ▸ halpha)
  have hle1 := finrank_le_beta_of_isAbelian hB
  have hle2 : beta F L ≤ alpha F L := beta_le_alpha
  omega

/-- Over a field of characteristic different from `2`, every `n`-dimensional right Leibniz algebra
satisfying `α(L) = n - 1` also satisfies `β(L) = n - 1`. -/
theorem solvcodim1 (hchar : (2 : F) ≠ 0)
    (halpha : alpha F L = Module.finrank F L - 1) :
    beta F L = Module.finrank F L - 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank F L) with h0 | hpos
  · have hle : beta F L ≤ Module.finrank F L := le_trans beta_le_alpha alpha_le_finrank
    omega
  · have hbeta := beta_eq_of_alpha_codim_one hchar (L := L) (by omega)
    omega

end CodimOneReplacement

/-! ### 3. Characteristic-two counterexample of dimension three -/

/-- Three-dimensional right Leibniz algebra over a characteristic-`2` ring with basis `e₁, e₂, e₃`
and nonzero brackets `[e₁, e₂] = [e₂, e₁] = e₁`, `[e₁, e₁] = e₃`, witnessing `α(L) = 2` and
`β(L) = 1`. -/
@[ext]
structure CharTwoCounterexample (F : Type u) where
  /-- Coordinate along `e₁`. -/
  x₁ : F
  /-- Coordinate along `e₂`. -/
  x₂ : F
  /-- Coordinate along `e₃`. -/
  x₃ : F

namespace CharTwoCounterexample

section Ring

variable {F : Type u} [CommRing F]

instance instZero : Zero (CharTwoCounterexample F) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (CharTwoCounterexample F) :=
  ⟨fun u v ↦ ⟨u.x₁ + v.x₁, u.x₂ + v.x₂, u.x₃ + v.x₃⟩⟩
instance instNeg : Neg (CharTwoCounterexample F) := ⟨fun u ↦ ⟨-u.x₁, -u.x₂, -u.x₃⟩⟩
instance instSub : Sub (CharTwoCounterexample F) :=
  ⟨fun u v ↦ ⟨u.x₁ - v.x₁, u.x₂ - v.x₂, u.x₃ - v.x₃⟩⟩
instance instSMul : SMul F (CharTwoCounterexample F) :=
  ⟨fun r u ↦ ⟨r * u.x₁, r * u.x₂, r * u.x₃⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : CharTwoCounterexample F).x₁ = 0 := rfl
@[simp, grind =] theorem zero_x₂ : (0 : CharTwoCounterexample F).x₂ = 0 := rfl
@[simp, grind =] theorem zero_x₃ : (0 : CharTwoCounterexample F).x₃ = 0 := rfl
@[simp, grind =] theorem add_x₁ (u v : CharTwoCounterexample F) : (u + v).x₁ = u.x₁ + v.x₁ := rfl
@[simp, grind =] theorem add_x₂ (u v : CharTwoCounterexample F) : (u + v).x₂ = u.x₂ + v.x₂ := rfl
@[simp, grind =] theorem add_x₃ (u v : CharTwoCounterexample F) : (u + v).x₃ = u.x₃ + v.x₃ := rfl
@[simp, grind =] theorem neg_x₁ (u : CharTwoCounterexample F) : (-u).x₁ = -u.x₁ := rfl
@[simp, grind =] theorem neg_x₂ (u : CharTwoCounterexample F) : (-u).x₂ = -u.x₂ := rfl
@[simp, grind =] theorem neg_x₃ (u : CharTwoCounterexample F) : (-u).x₃ = -u.x₃ := rfl
@[simp, grind =] theorem sub_x₁ (u v : CharTwoCounterexample F) : (u - v).x₁ = u.x₁ - v.x₁ := rfl
@[simp, grind =] theorem sub_x₂ (u v : CharTwoCounterexample F) : (u - v).x₂ = u.x₂ - v.x₂ := rfl
@[simp, grind =] theorem sub_x₃ (u v : CharTwoCounterexample F) : (u - v).x₃ = u.x₃ - v.x₃ := rfl
@[simp, grind =] theorem smul_x₁ (r : F) (u : CharTwoCounterexample F) : (r • u).x₁ = r * u.x₁ :=
  rfl
@[simp, grind =] theorem smul_x₂ (r : F) (u : CharTwoCounterexample F) : (r • u).x₂ = r * u.x₂ :=
  rfl
@[simp, grind =] theorem smul_x₃ (r : F) (u : CharTwoCounterexample F) : (r • u).x₃ = r * u.x₃ :=
  rfl

instance instAddCommGroup : AddCommGroup (CharTwoCounterexample F) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module F (CharTwoCounterexample F) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

instance instBracket : Bracket (CharTwoCounterexample F) (CharTwoCounterexample F) where
  bracket u v := ⟨u.x₁ * v.x₂ + u.x₂ * v.x₁, 0, u.x₁ * v.x₁⟩

@[simp, grind =] theorem bracket_x₁ (u v : CharTwoCounterexample F) :
    ⁅u, v⁆.x₁ = u.x₁ * v.x₂ + u.x₂ * v.x₁ := rfl
@[simp, grind =] theorem bracket_x₂ (u v : CharTwoCounterexample F) : ⁅u, v⁆.x₂ = 0 := rfl
@[simp, grind =] theorem bracket_x₃ (u v : CharTwoCounterexample F) : ⁅u, v⁆.x₃ = u.x₁ * v.x₁ := rfl

/-- First standard basis vector `e₁ = (1, 0, 0)`. -/
@[expose] def e₁ : CharTwoCounterexample F := ⟨1, 0, 0⟩
/-- Second standard basis vector `e₂ = (0, 1, 0)`. -/
@[expose] def e₂ : CharTwoCounterexample F := ⟨0, 1, 0⟩
/-- Third standard basis vector `e₃ = (0, 0, 1)`. -/
@[expose] def e₃ : CharTwoCounterexample F := ⟨0, 0, 1⟩

@[simp, grind =] theorem e₁_x₁ : (e₁ : CharTwoCounterexample F).x₁ = 1 := rfl
@[simp, grind =] theorem e₁_x₂ : (e₁ : CharTwoCounterexample F).x₂ = 0 := rfl
@[simp, grind =] theorem e₁_x₃ : (e₁ : CharTwoCounterexample F).x₃ = 0 := rfl
@[simp, grind =] theorem e₂_x₁ : (e₂ : CharTwoCounterexample F).x₁ = 0 := rfl
@[simp, grind =] theorem e₂_x₂ : (e₂ : CharTwoCounterexample F).x₂ = 1 := rfl
@[simp, grind =] theorem e₂_x₃ : (e₂ : CharTwoCounterexample F).x₃ = 0 := rfl
@[simp, grind =] theorem e₃_x₁ : (e₃ : CharTwoCounterexample F).x₁ = 0 := rfl
@[simp, grind =] theorem e₃_x₂ : (e₃ : CharTwoCounterexample F).x₂ = 0 := rfl
@[simp, grind =] theorem e₃_x₃ : (e₃ : CharTwoCounterexample F).x₃ = 1 := rfl
@[simp, grind =] theorem bracket_e₁_e₂ :
    ⁅(e₁ : CharTwoCounterexample F), (e₂ : CharTwoCounterexample F)⁆ = e₁ := by ext <;> simp
@[simp, grind =] theorem bracket_e₂_e₁ :
    ⁅(e₂ : CharTwoCounterexample F), (e₁ : CharTwoCounterexample F)⁆ = e₁ := by ext <;> simp
@[simp, grind =] theorem bracket_e₁_e₁ :
    ⁅(e₁ : CharTwoCounterexample F), (e₁ : CharTwoCounterexample F)⁆ = e₃ := by ext <;> simp

instance instNontrivial [Nontrivial F] : Nontrivial (CharTwoCounterexample F) :=
  ⟨⟨e₁, 0, fun h ↦ one_ne_zero (congrArg x₁ h)⟩⟩

/-- Coordinate linear equivalence between `CharTwoCounterexample F` and `Fin 3 → F`. -/
def equivFinThree : CharTwoCounterexample F ≃ₗ[F] (Fin 3 → F) where
  toFun u := ![u.x₁, u.x₂, u.x₃]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

instance instRightLeibnizRing [CharP F 2] : RightLeibnizRing (CharTwoCounterexample F) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_leibniz u v w := by
    have h2 : (2 : F) = 0 := CharP.ofNat_eq_zero F 2
    ext
    · simp only [bracket_x₁, bracket_x₂, sub_x₁]
      have h : (2 : F) * (u.x₂ * v.x₂ * w.x₁) = 0 := by rw [h2, zero_mul]
      linear_combination h
    · simp
    · simp only [bracket_x₃, bracket_x₁, sub_x₃]
      have h : (2 : F) * (u.x₁ * v.x₁ * w.x₂) = 0 := by rw [h2, zero_mul]
      linear_combination h

instance instRightLeibnizAlgebra [CharP F 2] :
    RightLeibnizAlgebra F (CharTwoCounterexample F) where
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

end Ring

section FieldDim

variable (F : Type u) [Field F]

instance instFiniteDimensional : FiniteDimensional F (CharTwoCounterexample F) :=
  Module.Finite.equiv (equivFinThree (F := F)).symm

/-- `CharTwoCounterexample F` has dimension `3`. -/
theorem finrank_eq_three : Module.finrank F (CharTwoCounterexample F) = 3 := by
  rw [LinearEquiv.finrank_eq (equivFinThree (F := F)), Module.finrank_fin_fun]

end FieldDim

section FieldCharTwo

variable (F : Type u) [Field F] [CharP F 2]

/-- `CharTwoCounterexample F` is solvable (with derived length `3`). -/
theorem isSolvable : IsSolvable F (CharTwoCounterexample F) := by
  let W₁ : Submodule F (CharTwoCounterexample F) :=
    { carrier := {u | u.x₂ = 0}, zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.x₂ = 0) (hb : b.x₂ = 0) ↦ by simp [ha, hb]
      smul_mem' := fun _ {u} (hu : u.x₂ = 0) ↦ by simp [hu] }
  let W₂ : Submodule F (CharTwoCounterexample F) :=
    { carrier := {u | u.x₁ = 0 ∧ u.x₂ = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} (ha : a.x₁ = 0 ∧ a.x₂ = 0) (hb : b.x₁ = 0 ∧ b.x₂ = 0) ↦
        ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun _ {u} (hu : u.x₁ = 0 ∧ u.x₂ = 0) ↦ ⟨by simp [hu.1], by simp [hu.2]⟩ }
  have hd1 : derivedSeries F (CharTwoCounterexample F) 1 ≤ W₁ :=
    RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun u _ v _ ↦ bracket_x₂ u v
  have hd2 : derivedSeries F (CharTwoCounterexample F) 2 ≤ W₂ :=
    le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hd1 hd1) <|
      RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun u (hu : u.x₂ = 0) v (hv : v.x₂ = 0) ↦
        ⟨by simp [hu, hv], rfl⟩
  refine ⟨3, le_bot_iff.mp <| le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hd2 hd2) ?_⟩
  exact RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun u hu v hv ↦
    (Submodule.mem_bot F).mpr (by ext <;> simp [hu.1, hu.2, hv.1])

/-- The derived ideal `L² = Fe₁ + Fe₃` of `CharTwoCounterexample F` is not abelian. -/
theorem not_isAbelian_derivedIdeal :
    ¬ (derivedIdeal F (CharTwoCounterexample F)).IsAbelian := fun hab ↦ by
  have he₁ : (e₁ : CharTwoCounterexample F) ∈ derivedIdeal F (CharTwoCounterexample F) := by
    rw [← bracket_e₁_e₂]
    exact lie_mem_derivedIdeal (e₁ : CharTwoCounterexample F) (e₂ : CharTwoCounterexample F)
  have h0 := Ideal.isAbelian_iff.mp hab e₁ he₁ e₁ he₁
  rw [bracket_e₁_e₁] at h0; exact one_ne_zero (congrArg x₃ h0)

/-- Every 2-dimensional ideal of `CharTwoCounterexample F` contains `derivedIdeal`. -/
theorem derivedIdeal_le_of_finrank_eq_two {J : Ideal F (CharTwoCounterexample F)}
    (hJ : Module.finrank F ↥J.toSubmodule = 2) :
    derivedIdeal F (CharTwoCounterexample F) ≤ J := by
  have hq : Module.finrank F (CharTwoCounterexample F ⧸ J.toSubmodule) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank J.toSubmodule
    rw [hJ, finrank_eq_three F] at hadd; omega
  let bQ := Module.finBasisOfFinrankEq F (CharTwoCounterexample F ⧸ J.toSubmodule) hq
  let c : F := bQ.repr ⁅bQ 0, bQ 0⁆ 0
  have hrep : ⁅bQ 0, bQ 0⁆ = c • bQ 0 := by
    have h := bQ.sum_repr ⁅bQ 0, bQ 0⁆; rw [Fin.sum_univ_one] at h; exact h.symm
  have hqq : ⁅bQ 0, bQ 0⁆ = 0 := by
    have h0 : ⁅bQ 0, c • bQ 0⁆ = 0 := hrep ▸ RightLeibnizRing.lie_lie_self (bQ 0) (bQ 0)
    rw [RightLeibnizAlgebra.lie_smul, hrep, smul_smul] at h0
    rw [hrep, mul_self_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (bQ.ne_zero 0)), zero_smul]
  rw [← Ideal.toSubmodule_le_toSubmodule, derivedIdeal_toSubmodule,
    RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u _ v _
  rw [Ideal.mem_toSubmodule, ← J.mkQ_eq_zero_iff, J.mkQ.map_lie]
  have hu := bQ.sum_repr (J.mkQ u); have hv := bQ.sum_repr (J.mkQ v)
  rw [Fin.sum_univ_one] at hu hv
  rw [← hu, ← hv, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, hqq,
    smul_zero, smul_zero]

/-- In `CharTwoCounterexample F`, the maximal dimension of an abelian subalgebra is `2`. -/
theorem alpha_eq_two : alpha F (CharTwoCounterexample F) = 2 := by
  let p₁ : CharTwoCounterexample F →ₗ[F] F :=
    { toFun := x₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let W₂₃ : Submodule F (CharTwoCounterexample F) := LinearMap.ker p₁
  have hlie : ∀ u ∈ W₂₃, ∀ v ∈ W₂₃, ⁅u, v⁆ = 0 :=
    fun u (hu : u.x₁ = 0) v (hv : v.x₁ = 0) ↦ by ext <;> simp [hu, hv]
  let A₂₃ := Subalgebra.ofSubmoduleOfLieZero W₂₃ hlie
  have hsurj : Function.Surjective p₁ := fun c ↦ ⟨c • e₁, by simp [p₁]⟩
  have hdimA : Module.finrank F ↥A₂₃.toSubmodule = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker p₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_eq_three F] at hrn
    change Module.finrank F ↥(LinearMap.ker p₁) = 2; omega
  refine le_antisymm (alpha_le_iff.mpr fun A hA ↦ ?_)
    (hdimA ▸ finrank_le_alpha_of_isAbelian (Subalgebra.isAbelian_ofSubmoduleOfLieZero W₂₃ hlie))
  have hle3 : Module.finrank F ↥A.toSubmodule ≤ 3 :=
    finrank_eq_three F ▸ Submodule.finrank_le A.toSubmodule
  by_contra hgt
  have htop : A.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((by omega : Module.finrank F ↥A.toSubmodule = 3).trans
      (finrank_eq_three F).symm)
  have he₁ : (e₁ : CharTwoCounterexample F) ∈ A :=
    (Subalgebra.mem_toSubmodule A).mp (htop ▸ Submodule.mem_top)
  have h0 := Subalgebra.isAbelian_iff.mp hA e₁ he₁ e₁ he₁
  rw [bracket_e₁_e₁] at h0; exact one_ne_zero (congrArg x₃ h0)

/-- In `CharTwoCounterexample F`, the maximal dimension of an abelian ideal is `1`. -/
theorem beta_eq_one : beta F (CharTwoCounterexample F) = 1 := by
  have he₃0 : (e₃ : CharTwoCounterexample F) ≠ 0 := fun h ↦ one_ne_zero (congrArg x₃ h)
  let J₃ : Ideal F (CharTwoCounterexample F) :=
    { toSubmodule := F ∙ e₃
      lie_mem_left' := fun {u v} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [show ⁅c • (e₃ : CharTwoCounterexample F), v⁆ = 0 by ext <;> simp]
        exact Submodule.zero_mem _
      lie_mem_right' := fun {v u} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [show ⁅v, c • (e₃ : CharTwoCounterexample F)⁆ = 0 by ext <;> simp]
        exact Submodule.zero_mem _ }
  have hJ₃ab : J₃.IsAbelian := Ideal.isAbelian_iff.mpr fun u hu v _ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; ext <;> simp
  have hJ₃dim : Module.finrank F ↥J₃.toSubmodule = 1 := finrank_span_singleton he₃0
  refine le_antisymm (beta_le_iff.mpr fun B hB ↦ ?_)
    (hJ₃dim ▸ finrank_le_beta_of_isAbelian hJ₃ab)
  have hx₁0 : ∀ u ∈ B, u.x₁ = 0 := fun u hu ↦ by
    by_contra hx₁
    have hue₂ : u.x₁ • (e₁ : CharTwoCounterexample F) ∈ B := by
      simpa [show ⁅u, (e₂ : CharTwoCounterexample F)⁆ = u.x₁ • e₁ by ext <;> simp] using
        B.lie_mem_left (y := e₂) hu
    have he₁B : (e₁ : CharTwoCounterexample F) ∈ B := by
      simpa [smul_smul, inv_mul_cancel₀ hx₁] using B.smul_mem (u.x₁)⁻¹ hue₂
    have h0 := Ideal.isAbelian_iff.mp hB e₁ he₁B e₁ he₁B
    rw [bracket_e₁_e₁] at h0; exact one_ne_zero (congrArg x₃ h0)
  have hx₂0 : ∀ u ∈ B, u.x₂ = 0 := fun u hu ↦ by
    simpa [hx₁0 u hu] using hx₁0 ⁅e₁, u⁆ (B.lie_mem_right hu)
  have hle : B.toSubmodule ≤ J₃.toSubmodule := fun u hu ↦
    Submodule.mem_span_singleton.mpr ⟨u.x₃, by ext <;> simp [hx₁0 u hu, hx₂0 u hu]⟩
  exact hJ₃dim ▸ Submodule.finrank_mono hle

/-- `CharTwoCounterexample F` is supersolvable, witnessing that in characteristic `2` even a
supersolvable right Leibniz algebra with `α(L) = dim L - 1` can fail `β(L) = dim L - 1`. -/
theorem isSupersolvable : IsSupersolvable F (CharTwoCounterexample F) := by
  have he₃0 : (e₃ : CharTwoCounterexample F) ≠ 0 := fun h ↦ one_ne_zero (congrArg x₃ h)
  let p₂ : CharTwoCounterexample F →ₗ[F] F :=
    { toFun := x₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let J₁ : Ideal F (CharTwoCounterexample F) :=
    { toSubmodule := F ∙ e₃
      lie_mem_left' := fun {u v} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [show ⁅c • (e₃ : CharTwoCounterexample F), v⁆ = 0 by ext <;> simp]
        exact Submodule.zero_mem _
      lie_mem_right' := fun {v u} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [show ⁅v, c • (e₃ : CharTwoCounterexample F)⁆ = 0 by ext <;> simp]
        exact Submodule.zero_mem _ }
  let J₂ : Ideal F (CharTwoCounterexample F) :=
    { toSubmodule := LinearMap.ker p₂
      lie_mem_left' := fun {u v} _ ↦ bracket_x₂ u v
      lie_mem_right' := fun {u v} _ ↦ bracket_x₂ u v }
  have hJ₁J₂ : J₁ ≤ J₂ :=
    Ideal.toSubmodule_le_toSubmodule.mp
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show p₂ e₃ = 0 from rfl))
  have hsurj₂ : Function.Surjective p₂ := fun c ↦ ⟨c • e₂, by simp [p₂]⟩
  have hd3 : Module.finrank F (CharTwoCounterexample F) = 3 := finrank_eq_three F
  have hdim₂ : Module.finrank F ↥J₂.toSubmodule = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker p₂
    rw [LinearMap.range_eq_top.mpr hsurj₂, finrank_top, Module.finrank_self, hd3] at hrn
    change Module.finrank F ↥(LinearMap.ker p₂) = 2; omega
  let flag : ℕ → Ideal F (CharTwoCounterexample F) := fun k ↦
    if k = 0 then ⊥ else if k = 1 then J₁ else if k = 2 then J₂ else ⊤
  have hflag_mono : Monotone flag := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | _ | n
    · exact bot_le
    · exact hJ₁J₂
    · exact le_top
  have hflag_dim : ∀ k : ℕ, k ≤ 3 → Module.finrank F ↥(flag k).toSubmodule = k := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact show Module.finrank F ↥(⊥ : Ideal F (CharTwoCounterexample F)).toSubmodule = 0 by simp
    · exact finrank_span_singleton (K := F) (v := (e₃ : CharTwoCounterexample F)) he₃0
    · exact hdim₂
    · exact show Module.finrank F ↥(⊤ : Ideal F (CharTwoCounterexample F)).toSubmodule = 3 by
        simpa using hd3
  refine ⟨inferInstance, fun i ↦ flag i.val, fun i j hij ↦ hflag_mono hij,
    fun i ↦ hflag_dim i.val (by have := i.isLt; omega)⟩

end FieldCharTwo

end CharTwoCounterexample

/-! ### 4. Abelian maximal subalgebras over algebraically closed fields -/

section AlgClosedCodimOne

variable {F : Type u} {L : Type v} [Field F] [IsAlgClosed F] [RightLeibnizRing L]
  [RightLeibnizAlgebra F L] [FiniteDimensional F L]

/-- Over an algebraically closed field, an abelian subalgebra of a finite-dimensional right Leibniz
algebra is a maximal subalgebra if and only if it has codimension `1`. -/
theorem isCoatom_iff_codim_one_of_isAbelian {A : Subalgebra F L} (hA : A.IsAbelian) :
    IsCoatom A ↔ Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F L := by
  refine ⟨fun hmax ↦ ?_, isCoatom_of_codim_one⟩
  by_cases hid_ex : ∃ J : Ideal F L, J.toSubalgebra = A
  · obtain ⟨J, hJA⟩ := hid_ex
    have hq := Ideal.finrank_quotient_eq_one_of_isCoatom (hJA.symm ▸ hmax)
    have hadd := Submodule.finrank_quotient_add_finrank J.toSubmodule
    have hJA_sub : J.toSubmodule = A.toSubmodule := congrArg Subalgebra.toSubmodule hJA
    rw [hq, hJA_sub] at hadd; omega
  · have hid : A.idealiser = A := Subalgebra.idealiser_eq_self_of_isCoatom hmax hid_ex
    obtain ⟨L₁, hcomp, hbr, hL2⟩ := fitting_decomposition_of_isAbelian_of_idealiser_eq_self hA hid
    have hL₁_ne : L₁ ≠ ⊥ := fun hbot ↦
      hmax.1 (Subalgebra.toSubmodule_inj.mp (by simpa [hbot] using hcomp.codisjoint.eq_top))
    have : Nontrivial ↥L₁ := Submodule.nontrivial_iff_ne_bot.mpr hL₁_ne
    have hinv : ∀ a ∈ A, ∀ x ∈ L₁, ⁅x, a⁆ ∈ L₁ := fun a ha x hx ↦
      hbr ▸ RightLeibnizAlgebra.lie_mem_bracketSubmodule hx ha
    let rEnd : ∀ a ∈ A, Module.End F ↥L₁ := fun a ha ↦
      (RightLeibnizAlgebra.rightMul F L a).restrict (hinv a ha)
    let S₁ : Set (Module.End F ↥L₁) := {rEnd a ha | (a) (ha : a ∈ A)}
    have hS₁comm : ∀ f ∈ S₁, ∀ g ∈ S₁, Commute f g := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; ext ⟨x, _⟩
      exact DFunLike.congr_fun (rightMul_commute_of_lie_eq_zero
        (Subalgebra.isAbelian_iff.mp hA a ha b hb)
        (Subalgebra.isAbelian_iff.mp hA b hb a ha)).eq x
    obtain ⟨⟨b, hbL₁⟩, μ, hb0', hb_eig⟩ := exists_common_eigenvector_of_commute S₁ hS₁comm
    have hb_notA : b ∉ A.toSubmodule := fun hbA ↦
      hb0' (Subtype.ext ((Submodule.mem_bot F).mp (hcomp.disjoint.le_bot ⟨hbA, hbL₁⟩)))
    have hb_right : ∀ a ∈ A, ⁅b, a⁆ ∈ F ∙ b := fun a ha ↦ by
      have h := congrArg Subtype.val (hb_eig (rEnd a ha) ⟨a, ha, rfl⟩)
      change ⁅b, a⁆ = μ (rEnd a ha) • b at h; rw [h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
    have hab_mem : (∀ a ∈ A, ⁅a, b⁆ ∈ A.toSubmodule ⊔ (F ∙ b)) ∧
        ⁅b, b⁆ ∈ A.toSubmodule ⊔ (F ∙ b) := by
      by_cases hIA : (leibnizKernel F L).toSubmodule ≤ A.toSubmodule
      · refine ⟨fun a ha ↦ ?_, Submodule.mem_sup_left (hIA (lie_self_mem_leibnizKernel b))⟩
        rw [show ⁅a, b⁆ = (⁅a, b⁆ + ⁅b, a⁆) - ⁅b, a⁆ by abel]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_left (hIA (lie_add_swap_mem_leibnizKernel a b)))
          (Submodule.mem_sup_right (hb_right a ha))
      · have hlt : A < A ⊔ (leibnizKernel F L).toSubalgebra :=
          lt_of_le_of_ne le_sup_left (fun heq ↦ hIA
            (Subalgebra.toSubmodule_le_toSubmodule.mpr (heq ▸ le_sup_right)))
        have htop : A.toSubmodule ⊔ (leibnizKernel F L).toSubmodule = ⊤ := by
          rw [← Subalgebra.sup_ideal_toSubmodule, hmax.2 _ hlt, Subalgebra.top_toSubmodule]
        have hbI : b ∈ leibnizKernel F L :=
          (derivedIdeal_le_of_sup_eq_top (R := F) hA htop) (hL2 hbL₁)
        exact ⟨fun a _ ↦ by
            rw [lie_eq_zero_of_mem_leibnizKernel hbI a]; exact Submodule.zero_mem _,
          by rw [lie_eq_zero_of_mem_leibnizKernel hbI b]; exact Submodule.zero_mem _⟩
    let B : Subalgebra F L :=
      { toSubmodule := A.toSubmodule ⊔ (F ∙ b)
        lie_mem' := fun {x y} hx hy ↦ by
          obtain ⟨a₁, ha₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨a₂, ha₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
          rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
            Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂, zero_add,
            RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.smul_lie,
            RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul]
          exact Submodule.add_mem _ (Submodule.smul_mem _ c₂ (hab_mem.1 a₁ ha₁))
            (Submodule.add_mem _
              (Submodule.smul_mem _ c₁ (Submodule.mem_sup_right (hb_right a₂ ha₂)))
              (Submodule.smul_mem _ c₁ (Submodule.smul_mem _ c₂ hab_mem.2))) }
    have hAB : A < B := lt_of_le_of_ne (Subalgebra.toSubmodule_le_toSubmodule.mp le_sup_left)
      (fun heq ↦ hb_notA (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))
    have hBtop : A.toSubmodule ⊔ (F ∙ b) = ⊤ := congrArg Subalgebra.toSubmodule (hmax.2 B hAB)
    have hdim := finrank_sup_span_singleton_of_notMem hb_notA
    rw [hBtop, finrank_top] at hdim; exact hdim.symm

/-- Over an algebraically closed field, a finite-dimensional right Leibniz algebra admits an abelian
maximal subalgebra if and only if it admits an abelian subalgebra of codimension `1`. -/
theorem exists_isCoatom_isAbelian_iff_codim_one :
    (∃ A : Subalgebra F L, IsCoatom A ∧ A.IsAbelian) ↔
      ∃ A : Subalgebra F L, A.IsAbelian ∧
        Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F L :=
  ⟨fun ⟨A, hmax, hA⟩ ↦ ⟨A, hA, (isCoatom_iff_codim_one_of_isAbelian hA).mp hmax⟩,
    fun ⟨A, hA, hcodim⟩ ↦ ⟨A, isCoatom_of_codim_one hcodim, hA⟩⟩

/-- Over an algebraically closed field, a non-abelian finite-dimensional right Leibniz algebra has
an abelian maximal subalgebra if and only if `α(L) + 1 = dim L`. -/
theorem exists_isCoatom_isAbelian_iff_alpha_codim_one
    (hnab : ¬ RightLeibnizAlgebra.IsAbelian F L) :
    (∃ A : Subalgebra F L, IsCoatom A ∧ A.IsAbelian) ↔ alpha F L + 1 = Module.finrank F L := by
  rw [exists_isCoatom_isAbelian_iff_codim_one]
  refine ⟨fun ⟨A, hA, hcodim⟩ ↦ ?_, fun halpha ↦ ?_⟩
  · have hle1 := finrank_le_alpha_of_isAbelian hA
    have hle2 : alpha F L ≤ Module.finrank F L := alpha_le_finrank
    have hne : alpha F L ≠ Module.finrank F L := fun heq ↦ by
      obtain ⟨A', hA', hA'dim⟩ := exists_isAbelian_subalgebra_finrank_eq_alpha (F := F) (L := L)
      have htop : A' = ⊤ :=
        Subalgebra.toSubmodule_inj.mp (Submodule.eq_top_of_finrank_eq (hA'dim.trans heq))
      rw [htop, Subalgebra.isAbelian_top_iff] at hA'; exact hnab hA'
    omega
  · obtain ⟨A, hA, hAdim⟩ := exists_isAbelian_subalgebra_finrank_eq_alpha (F := F) (L := L)
    exact ⟨A, hA, hAdim.symm ▸ halpha⟩

end AlgClosedCodimOne

/-! ### 5. Characterization of solvable Leibniz algebras with an abelian maximal subalgebra -/

section SolvableMaximalAbelian

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]
  [FiniteDimensional F L]

private theorem derived_isMinimal_and_frattini_eq_bot_of_isCompl {Q : Type v}
    [RightLeibnizRing Q] [RightLeibnizAlgebra F Q] [FiniteDimensional F Q]
    {M : Subalgebra F Q} (hmax : IsCoatom M) (hM : M.IsAbelian)
    (J₁ : Ideal F Q) (hcomp : IsCompl M.toSubmodule J₁.toSubmodule)
    (hJ₁_le : J₁ ≤ derivedIdeal F Q) :
    J₁ = derivedIdeal F Q ∧ (derivedIdeal F Q).IsMinimal ∧ frattiniIdeal F Q = ⊥ := by
  have hsup : M.toSubmodule ⊔ J₁.toSubmodule = ⊤ := hcomp.codisjoint.eq_top
  have hdisj : Disjoint M.toSubmodule J₁.toSubmodule := hcomp.disjoint
  have hJ₁_eq : J₁ = derivedIdeal F Q :=
    le_antisymm hJ₁_le (derivedIdeal_le_of_sup_eq_top (R := F) hM hsup)
  subst hJ₁_eq
  have hmin : (derivedIdeal F Q).IsMinimal := Ideal.isMinimal_iff.mpr
    ⟨fun hbot ↦ hmax.1 (Subalgebra.toSubmodule_inj.mp (by simpa [hbot] using hsup)), fun K hK ↦ by
      have hMK_ne_top : M ⊔ K.toSubalgebra ≠ ⊤ := fun htop ↦ hK.not_ge fun d hd ↦ by
        have htop_sub : M.toSubmodule ⊔ K.toSubmodule = ⊤ := by
          rw [← Subalgebra.sup_ideal_toSubmodule, htop, Subalgebra.top_toSubmodule]
        obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.mem_sup.mp (htop_sub ▸ Submodule.mem_top : d ∈ _)
        have hm_der : m ∈ derivedIdeal F Q := by
          rw [show m = (m + k) - k by abel]; exact (derivedIdeal F Q).sub_mem hd (hK.le hk)
        simpa [(Submodule.mem_bot F).mp (hdisj.le_bot ⟨hm, hm_der⟩)] using hk
      have hMK_eq : M ⊔ K.toSubalgebra = M := by
        by_contra hne; exact hMK_ne_top (hmax.2 _ (lt_of_le_of_ne le_sup_left (Ne.symm hne)))
      exact Ideal.toSubmodule_inj.mp (eq_bot_iff.mpr (le_trans
        (le_inf (Subalgebra.toSubmodule_le_toSubmodule.mpr (hMK_eq ▸ le_sup_right)) hK.le)
        hdisj.eq_bot.le))⟩
  have hfrat : frattiniIdeal F Q = ⊥ := by
    rw [← Ideal.toSubmodule_inj, Ideal.bot_toSubmodule, eq_bot_iff]
    intro x hx; by_contra hx0
    have hxM : x ∈ M := frattiniIdeal_le_of_isCoatom hmax hx
    let x₀ : ↥M.toSubmodule := ⟨x, hxM⟩
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
    obtain ⟨H₀, hH₀⟩ := (F ∙ x₀).exists_isCompl
    let W : Submodule F Q := H₀.map M.toSubmodule.subtype ⊔ (derivedIdeal F Q).toSubmodule
    let S : Subalgebra F Q := (Ideal.ofDerivedLe ⟨W, fun {u v} _ _ ↦
      Submodule.mem_sup_right (lie_mem_derivedIdeal u v)⟩ le_sup_right).toSubalgebra
    have hx_notW : x ∉ W := fun hxW ↦ by
      obtain ⟨_, ⟨m₀, hm₀H₀, rfl⟩, d, hd, hhd⟩ := Submodule.mem_sup.mp hxW
      have hd0 : d = 0 := (Submodule.mem_bot F).mp
        (hdisj.le_bot ⟨(eq_sub_of_add_eq' hhd) ▸ M.sub_mem hxM m₀.2, hd⟩)
      rw [hd0, add_zero] at hhd
      have hx₀_eq : m₀ = x₀ := Subtype.ext hhd
      exact hx₀_ne ((Submodule.mem_bot F).mp
        (hH₀.disjoint.le_bot ⟨Submodule.mem_span_singleton_self x₀, hx₀_eq ▸ hm₀H₀⟩))
    have hW_sup : W ⊔ (F ∙ x) = ⊤ := by
      have hM_eq : H₀.map M.toSubmodule.subtype ⊔ (F ∙ x) = M.toSubmodule := by
        have h1 : ((F ∙ x₀) ⊔ H₀).map M.toSubmodule.subtype = M.toSubmodule := by
          rw [hH₀.codisjoint.eq_top, Submodule.map_top, Submodule.range_subtype]
        have h2 : (F ∙ x₀).map M.toSubmodule.subtype = (F ∙ x) := by
          rw [Submodule.map_span, Set.image_singleton]; rfl
        rw [Submodule.map_sup, h2, sup_comm] at h1; exact h1
      rw [show W ⊔ (F ∙ x) = (H₀.map M.toSubmodule.subtype ⊔ (F ∙ x)) ⊔
          (derivedIdeal F Q).toSubmodule by
        simp only [W, sup_assoc, sup_comm (derivedIdeal F Q).toSubmodule (F ∙ x)], hM_eq, hsup]
    have hS_codim : Module.finrank F ↥S.toSubmodule + 1 = Module.finrank F Q := by
      have hdim := finrank_sup_span_singleton_of_notMem hx_notW
      rw [hW_sup, finrank_top] at hdim; exact hdim.symm
    exact hx_notW (frattiniIdeal_le_of_isCoatom (isCoatom_of_codim_one hS_codim) hx)
  exact ⟨rfl, hmin, hfrat⟩

omit [FiniteDimensional F L] in
private theorem isCoatom_sup_of_isCompl_derived {A : Subalgebra F L}
    (hcomp : IsCompl (RightLeibnizAlgebra.lowerCentralSeries F L 1) A.toSubmodule)
    {J : Ideal F L} (hJ_Z : J ≤ centerIdeal F L) (hd2_J : derivedSeries F L 2 ≤ J.toSubmodule)
    (hchief : IsChiefFactor (derivedIdeal F L) J) :
    IsCoatom (A ⊔ J.toSubalgebra) ∧ (A ⊔ J.toSubalgebra).IsAbelian := by
  have hA : A.IsAbelian := isAbelian_of_isCompl_derived hcomp
  have hLA_top : (derivedIdeal F L).toSubmodule ⊔ A.toSubmodule = ⊤ := hcomp.codisjoint.eq_top
  have hLA_disj : Disjoint (derivedIdeal F L).toSubmodule A.toSubmodule := hcomp.disjoint
  let M : Subalgebra F L := A ⊔ J.toSubalgebra
  have hM_ab : M.IsAbelian := Subalgebra.isAbelian_iff.mpr fun x hx y hy ↦ by
    rw [← Subalgebra.mem_toSubmodule, Subalgebra.sup_ideal_toSubmodule] at hx hy
    obtain ⟨a₁, ha₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a₂, ha₂, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add,
      Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂, zero_add,
      (mem_centerIdeal_iff.mp (hJ_Z hj₂)).2 a₁,
      (mem_centerIdeal_iff.mp (hJ_Z hj₁)).1 (a₂ + j₂), add_zero]
  refine ⟨⟨fun htop ↦ hchief.1.not_ge fun d hd ↦ ?_, fun K hMK ↦ ?_⟩, hM_ab⟩
  · have htop_sub : A.toSubmodule ⊔ J.toSubmodule = ⊤ :=
      (Subalgebra.sup_ideal_toSubmodule A J).symm.trans (congrArg Subalgebra.toSubmodule htop)
    obtain ⟨a, ha, j, hj, rfl⟩ := Submodule.mem_sup.mp (htop_sub ▸ Submodule.mem_top : d ∈ _)
    have ha_der : a ∈ derivedIdeal F L := by
      rw [show a = (a + j) - j by abel]; exact (derivedIdeal F L).sub_mem hd (hchief.1.le hj)
    have ha0 : a = 0 := (Submodule.mem_bot F).mp (hLA_disj.le_bot ⟨ha_der, ha⟩)
    simpa [ha0] using hj
  · have hAK : A ≤ K := le_trans le_sup_left hMK.le
    have hJK : J.toSubmodule ≤ K.toSubmodule :=
      Subalgebra.toSubmodule_le_toSubmodule.mpr (le_trans le_sup_right hMK.le)
    let W₁ : Submodule F L := K.toSubmodule ⊓ (derivedIdeal F L).toSubmodule
    have hJW₁ : J.toSubmodule ≤ W₁ := le_inf hJK hchief.1.le
    have hW₁_ne_J : W₁ ≠ J.toSubmodule := fun heq ↦ hMK.ne <| le_antisymm hMK.le fun k hk ↦ by
      obtain ⟨d, hd, a, ha, rfl⟩ := Submodule.mem_sup.mp (hLA_top ▸ Submodule.mem_top : k ∈ _)
      have hdK : d ∈ K := by rw [show d = (d + a) - a by abel]; exact K.sub_mem hk (hAK ha)
      have hmem : d + a ∈ A.toSubmodule ⊔ J.toSubmodule :=
        Submodule.add_mem _ (Submodule.mem_sup_right (heq ▸ ⟨hdK, hd⟩)) (Submodule.mem_sup_left ha)
      exact (Subalgebra.mem_toSubmodule M).mp ((Subalgebra.sup_ideal_toSubmodule A J).symm ▸ hmem)
    let J₁ : Ideal F L :=
      { toSubmodule := W₁
        lie_mem_left' := fun {w z} hw ↦ by
          obtain ⟨d, hd, a, ha, rfl⟩ := Submodule.mem_sup.mp (hLA_top ▸ Submodule.mem_top : z ∈ _)
          rw [RightLeibnizRing.lie_add]
          exact W₁.add_mem (hJW₁ (hd2_J (RightLeibnizAlgebra.lie_mem_bracketSubmodule hw.2 hd)))
            ⟨K.lie_mem hw.1 (hAK ha), lie_mem_derivedIdeal w a⟩
        lie_mem_right' := fun {z w} hw ↦ by
          obtain ⟨d, hd, a, ha, rfl⟩ := Submodule.mem_sup.mp (hLA_top ▸ Submodule.mem_top : z ∈ _)
          rw [RightLeibnizRing.add_lie]
          exact W₁.add_mem (hJW₁ (hd2_J (RightLeibnizAlgebra.lie_mem_bracketSubmodule hd hw.2)))
            ⟨K.lie_mem (hAK ha) hw.1, lie_mem_derivedIdeal a w⟩ }
    have hJ₁_eq : J₁ = derivedIdeal F L :=
      (hchief.2 J₁ (Ideal.toSubmodule_le_toSubmodule.mp hJW₁)
        (Ideal.toSubmodule_le_toSubmodule.mp inf_le_right)).resolve_left
        (fun h ↦ hW₁_ne_J (congrArg Ideal.toSubmodule h))
    exact Subalgebra.toSubmodule_inj.mp (eq_top_iff.mpr
      (hLA_top ▸ sup_le ((congrArg Ideal.toSubmodule hJ₁_eq) ▸ inf_le_left) hAK))

/-- If `M` is an abelian maximal subalgebra of a finite-dimensional solvable right Leibniz algebra
`L` that is not a two-sided ideal of `L`, then `L` splits over `L²` and satisfies case (ii)(a) or
case (ii)(b) of the solvable maximal-abelian classification. -/
theorem splitsOverDerived_of_isCoatom_of_isAbelian_of_not_ideal (hsolv : IsSolvable F L)
    {M : Subalgebra F L} (hmax : IsCoatom M) (hM : M.IsAbelian)
    (hnot : ¬ ∃ J : Ideal F L, J.toSubalgebra = M) :
    SplitsOverDerived F L ∧
      ((derivedIdeal F L = leibnizKernel F L ∧ derivedSeries F L 2 = ⊥ ∧
        frattiniIdeal F L = ⊥ ∧ centerIdeal F L ⊓ derivedIdeal F L = ⊥ ∧
        (derivedIdeal F L).IsMinimal) ∨
       (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L ∧
        frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L ∧
        IsChiefFactor (derivedIdeal F L) (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L))) := by
  have hid : M.idealiser = M := Subalgebra.idealiser_eq_self_of_isCoatom hmax hnot
  obtain ⟨n, hn⟩ := hsolv
  have h0_not : ¬ (derivedSeries F L 0 ≤ M.toSubmodule) := by
    rw [derivedSeries_zero, top_le_iff, ← Subalgebra.top_toSubmodule, Subalgebra.toSubmodule_inj]
    exact hmax.1
  have hex_k : ∀ m : ℕ, derivedSeries F L m ≤ M.toSubmodule →
      ∃ k : ℕ, ¬ (derivedSeries F L k ≤ M.toSubmodule) ∧
        derivedSeries F L (k + 1) ≤ M.toSubmodule := fun m hm ↦ by
    induction m with
    | zero => exact absurd hm h0_not
    | succ m ih =>
      by_cases hprev : derivedSeries F L m ≤ M.toSubmodule
      · exact ih hprev
      · exact ⟨m, hprev, hm⟩
  obtain ⟨k, hk_not, hk_le⟩ := hex_k n (hn ▸ bot_le)
  have hk_pos : 1 ≤ k := by
    rcases k with _ | _
    · rw [Nat.zero_add, derivedSeries_one_eq_lowerCentralSeries_one] at hk_le
      exact absurd ⟨Ideal.ofDerivedLe M hk_le, rfl⟩ hnot
    · omega
  have hMk_top : M.toSubmodule ⊔ (derivedSeriesIdeal F L k).toSubmodule = ⊤ := by
    have hlt : M < M ⊔ (derivedSeriesIdeal F L k).toSubalgebra :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ by
        have hle : (derivedSeriesIdeal F L k).toSubalgebra ≤ M := heq ▸ le_sup_right
        exact hk_not (derivedSeriesIdeal_toSubmodule (R := F) (L := L) k ▸
          Subalgebra.toSubmodule_le_toSubmodule.mpr hle))
    rw [← Subalgebra.sup_ideal_toSubmodule, hmax.2 _ hlt, Subalgebra.top_toSubmodule]
  have hL2_le_dk : derivedSeries F L 1 ≤ derivedSeries F L k := by
    rw [derivedSeries_one_eq_lowerCentralSeries_one, ← derivedIdeal_toSubmodule,
      ← derivedSeriesIdeal_toSubmodule]
    exact Ideal.toSubmodule_le_toSubmodule.mpr (derivedIdeal_le_of_sup_eq_top (R := F) hM hMk_top)
  have hd2_le_M : derivedSeries F L 2 ≤ M.toSubmodule :=
    le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hL2_le_dk hL2_le_dk) hk_le
  have hML2_top : M.toSubmodule ⊔ (derivedIdeal F L).toSubmodule = ⊤ := by
    rw [derivedSeriesIdeal_toSubmodule] at hMk_top
    exact eq_top_iff.mpr (hMk_top ▸ sup_le_sup_left (derivedSeries_antitone hk_pos) _)
  have hsplits : SplitsOverDerived F L := by
    let N₀ : Submodule F ↥M.toSubmodule :=
      (derivedIdeal F L).toSubmodule.comap M.toSubmodule.subtype
    obtain ⟨C₀, hC₀⟩ := N₀.exists_isCompl
    let W_C : Submodule F L := C₀.map M.toSubmodule.subtype
    have hWC_le : W_C ≤ M.toSubmodule := by rintro _ ⟨m, _, rfl⟩; exact m.2
    have hWC_lie : ∀ x ∈ W_C, ∀ y ∈ W_C, ⁅x, y⁆ = 0 := fun x hx y hy ↦
      Subalgebra.isAbelian_iff.mp hM x (hWC_le hx) y (hWC_le hy)
    refine ⟨Subalgebra.ofSubmoduleOfLieZero W_C hWC_lie, isCompl_iff.mpr ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxL2, ⟨m, hmC₀, rfl⟩⟩
      simp [(Submodule.mem_bot F).mp (hC₀.disjoint.le_bot ⟨hxL2, hmC₀⟩)]
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      obtain ⟨m, hm, d, hd, rfl⟩ := Submodule.mem_sup.mp (hML2_top ▸ Submodule.mem_top : z ∈ _)
      obtain ⟨n₀, hn₀, c₀, hc₀, hnc⟩ := Submodule.mem_sup.mp
        (hC₀.codisjoint.eq_top ▸ Submodule.mem_top : (⟨m, hm⟩ : ↥M.toSubmodule) ∈ N₀ ⊔ C₀)
      have hm_eq : m = n₀.1 + c₀.1 := congrArg Subtype.val hnc.symm
      rw [hm_eq, add_right_comm]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ((derivedIdeal F L).add_mem hn₀ hd))
        (Submodule.mem_sup_right ⟨c₀, hc₀, rfl⟩)
  refine ⟨hsplits, ?_⟩
  by_cases hIM : (leibnizKernel F L).toSubmodule ≤ M.toSubmodule
  · right
    let J : Ideal F L := derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L
    have hJM : J.toSubmodule ≤ M.toSubmodule := sup_le hd2_le_M hIM
    have hJ_le_der : J ≤ derivedIdeal F L :=
      sup_le (derivedIdeal F L).derived_le leibnizKernel_le_derivedIdeal
    let Q := L ⧸ J.toSubmodule
    let Mbar : Subalgebra F Q := M.map J.mkQ
    have hMbar_max : IsCoatom Mbar := (Subalgebra.isCoatom_map_mkQ_iff hJM).mpr hmax
    have hMbar_ab : Mbar.IsAbelian := hM.map J.mkQ
    have hMbar_id : Mbar.idealiser = Mbar :=
      Subalgebra.idealiser_map_mkQ_eq_self_of_isCoatom hJM hmax hnot
    obtain ⟨Q₁, hQcomp, hQbr, hQL2⟩ :=
      fitting_decomposition_of_isAbelian_of_idealiser_eq_self hMbar_ab hMbar_id
    have hkerQ : leibnizKernel F Q = ⊥ := leibnizKernel_quotient_eq_bot_of_le le_sup_right
    have hd2Q : derivedSeries F Q 2 = ⊥ := by
      rw [← map_derivedSeries_of_surjective J.mkQ_surjective 2, eq_bot_iff,
        Submodule.map_le_iff_le_comap]
      intro x hx
      exact (Submodule.mem_bot F).mpr
        (J.mkQ_eq_zero_iff.mpr ((le_sup_left : derivedSeries F L 2 ≤ J.toSubmodule) hx))
    have hderQ_ab : (derivedIdeal F Q).IsAbelian := by
      rw [← Ideal.derived_eq_bot_iff, ← Ideal.toSubmodule_inj, Ideal.derived_toSubmodule,
        derivedIdeal_toSubmodule, ← derivedSeries_one_eq_lowerCentralSeries_one,
        ← derivedSeries_succ, hd2Q, Ideal.bot_toSubmodule]
    have hQ₁_right : IsRightIdeal F Q Q₁ := fun x hx z ↦ by
      obtain ⟨m, hm, q, hq, rfl⟩ :=
        Submodule.mem_sup.mp (hQcomp.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
      rw [RightLeibnizRing.lie_add,
        Ideal.isAbelian_iff.mp hderQ_ab x (hQL2 hx) q (hQL2 hq), add_zero, ← hQbr]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hx hm
    let JQ₁ : Ideal F Q := Ideal.ofIsRightIdealOfLeibnizKernelEqBot hQ₁_right hkerQ
    obtain ⟨_, hderQ_min, hfratQ_bot⟩ :=
      derived_isMinimal_and_frattini_eq_bot_of_isCompl hMbar_max hMbar_ab JQ₁ hQcomp
        (Ideal.toSubmodule_le_toSubmodule.mp hQL2)
    have hmap_der : (derivedIdeal F L).map J.mkQ = derivedIdeal F Q := by
      rw [← Ideal.toSubmodule_inj, Ideal.map_toSubmodule_of_surjective J.mkQ_surjective,
        derivedIdeal_toSubmodule, derivedIdeal_toSubmodule]
      exact map_lowerCentralSeries_of_surjective J.mkQ_surjective 1
    have hchief : IsChiefFactor (derivedIdeal F L) J :=
      isChiefFactor_iff_map_mkQ_isMinimal.mpr ⟨hJ_le_der, hmap_der.symm ▸ hderQ_min⟩
    have hfrat_le_J : frattiniIdeal F L ≤ J :=
      frattiniIdeal_le_of_frattiniIdeal_quotient_eq_bot hfratQ_bot
    have hM_le_cent : M ≤ (centraliserIdeal J).toSubalgebra := fun m hm j hj ↦
      ⟨Subalgebra.isAbelian_iff.mp hM m hm j (hJM hj),
        Subalgebra.isAbelian_iff.mp hM j (hJM hj) m hm⟩
    have hcent_top : (centraliserIdeal J).toSubalgebra = ⊤ :=
      (eq_or_lt_of_le hM_le_cent).elim (fun heq ↦ absurd ⟨centraliserIdeal J, heq.symm⟩ hnot)
        (hmax.2 _)
    have hJ_le_Z : J ≤ centerIdeal F L := fun j hj ↦ by
      rw [mem_centerIdeal_iff]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        have hx : x ∈ (centraliserIdeal J).toSubalgebra := hcent_top.symm ▸ Subalgebra.mem_top x
      · exact (hx j hj).2
      · exact (hx j hj).1
    have hinf_eq_J : centerIdeal F L ⊓ derivedIdeal F L = J := by
      rcases hchief.2 _ (le_inf hJ_le_Z hJ_le_der) inf_le_right with h1 | h2
      · exact h1
      · have hder_le_Z : derivedIdeal F L ≤ centerIdeal F L := h2 ▸ inf_le_left
        have hnil : RightLeibnizAlgebra.IsNilpotent F L := ⟨2, le_bot_iff.mp <| by
          rw [RightLeibnizAlgebra.lowerCentralSeries_succ,
            RightLeibnizAlgebra.bracketSubmodule_le_iff]
          exact fun x hx y _ ↦
            (Submodule.mem_bot F).mpr ((mem_centerIdeal_iff.mp (hder_le_Z hx)).1 y)⟩
        exact absurd ⟨barnesIdealOfIsNilpotentOfIsCoatom hnil hmax, rfl⟩ hnot
    have hJ_eq_frat : J = frattiniIdeal F L :=
      le_antisymm (hinf_eq_J ▸ center_inf_derived_le_frattiniIdeal) hfrat_le_J
    exact ⟨hJ_eq_frat, hJ_eq_frat.symm.trans hinf_eq_J.symm, hchief⟩
  · left
    have hlt : M < M ⊔ (leibnizKernel F L).toSubalgebra :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hIM
        (Subalgebra.toSubmodule_le_toSubmodule.mpr (heq ▸ le_sup_right)))
    have hMI_top : M.toSubmodule ⊔ (leibnizKernel F L).toSubmodule = ⊤ := by
      rw [← Subalgebra.sup_ideal_toSubmodule, hmax.2 _ hlt, Subalgebra.top_toSubmodule]
    have hder_eq_I : derivedIdeal F L = leibnizKernel F L :=
      le_antisymm (derivedIdeal_le_of_sup_eq_top (R := F) hM hMI_top) leibnizKernel_le_derivedIdeal
    have hd2_bot : derivedSeries F L 2 = ⊥ := by
      rw [derivedSeries_succ, derivedSeries_one_eq_lowerCentralSeries_one,
        ← derivedIdeal_toSubmodule, ← Ideal.derived_toSubmodule, ← Ideal.bot_toSubmodule,
        Ideal.toSubmodule_inj, Ideal.derived_eq_bot_iff, hder_eq_I]
      exact isAbelian_leibnizKernel
    obtain ⟨L₁, hcomp, hbr, hL2⟩ := fitting_decomposition_of_isAbelian_of_idealiser_eq_self hM hid
    have hL₁_le_I : L₁ ≤ (leibnizKernel F L).toSubmodule :=
      (congrArg Ideal.toSubmodule hder_eq_I) ▸ hL2
    let J₁ : Ideal F L :=
      { toSubmodule := L₁
        lie_mem_left' := fun {x z} hx ↦ by
          obtain ⟨m, hm, i, hi, rfl⟩ :=
            Submodule.mem_sup.mp (hMI_top ▸ Submodule.mem_top : z ∈ _)
          rw [RightLeibnizRing.lie_add, lie_eq_zero_of_mem_leibnizKernel hi x, add_zero, ← hbr]
          exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hx hm
        lie_mem_right' := fun {z x} hx ↦ by
          rw [lie_eq_zero_of_mem_leibnizKernel (hL₁_le_I hx) z]; exact L₁.zero_mem }
    obtain ⟨_, hmin, hfrat⟩ :=
      derived_isMinimal_and_frattini_eq_bot_of_isCompl hmax hM J₁ hcomp
        (Ideal.toSubmodule_le_toSubmodule.mp hL2)
    exact ⟨hder_eq_I, hd2_bot, hfrat,
      le_bot_iff.mp (hfrat ▸ center_inf_derived_le_frattiniIdeal), hmin⟩

/-- If `M` is an abelian maximal subalgebra of a finite-dimensional solvable right Leibniz algebra
`L` and `L` has no abelian ideal of codimension `1`, then `L` splits over `L²` and satisfies case
(ii)(a) or case (ii)(b) of the solvable maximal-abelian classification. -/
theorem splitsOverDerived_of_isCoatom_of_isAbelian (hsolv : IsSolvable F L)
    {M : Subalgebra F L} (hmax : IsCoatom M) (hM : M.IsAbelian)
    (hno_ideal : ¬ ∃ B : Ideal F L, B.IsAbelian ∧
      Module.finrank F ↥B.toSubmodule + 1 = Module.finrank F L) :
    SplitsOverDerived F L ∧
      ((derivedIdeal F L = leibnizKernel F L ∧ derivedSeries F L 2 = ⊥ ∧
        frattiniIdeal F L = ⊥ ∧ centerIdeal F L ⊓ derivedIdeal F L = ⊥ ∧
        (derivedIdeal F L).IsMinimal) ∨
       (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L ∧
        frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L ∧
        IsChiefFactor (derivedIdeal F L) (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L))) := by
  refine splitsOverDerived_of_isCoatom_of_isAbelian_of_not_ideal hsolv hmax hM fun ⟨J, hJM⟩ ↦ ?_
  have hq : Module.finrank F (L ⧸ J.toSubmodule) = 1 :=
    Ideal.finrank_quotient_eq_one_of_isCoatom (hJM.symm ▸ hmax)
  have hadd := Submodule.finrank_quotient_add_finrank J.toSubmodule
  rw [hq] at hadd
  exact hno_ideal ⟨J, by rw [Ideal.isAbelian_def, hJM]; exact hM, by omega⟩

/-- Over any field, a finite-dimensional solvable right Leibniz algebra `L` has a maximal
subalgebra that is abelian if and only if either:
- (i) `L` has an abelian ideal of codimension `1`; or
- (ii) `L` splits over `L²` and either
  - (a) `L² = I`, `L⁽²⁾ = φ(L) = Z(L) ∩ L² = 0`, and `L²` is a minimal ideal of `L`; or
  - (b) `L⁽²⁾ + I = φ(L) = Z(L) ∩ L²` and `L² / (L⁽²⁾ + I)` is a chief factor of `L`. -/
theorem exists_isCoatom_isAbelian_iff_of_isSolvable (hsolv : IsSolvable F L) :
    (∃ M : Subalgebra F L, IsCoatom M ∧ M.IsAbelian) ↔
      (∃ B : Ideal F L, B.IsAbelian ∧
        Module.finrank F ↥B.toSubmodule + 1 = Module.finrank F L) ∨
      (SplitsOverDerived F L ∧
        ((derivedIdeal F L = leibnizKernel F L ∧ derivedSeries F L 2 = ⊥ ∧
          frattiniIdeal F L = ⊥ ∧ centerIdeal F L ⊓ derivedIdeal F L = ⊥ ∧
          (derivedIdeal F L).IsMinimal) ∨
         (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L ∧
          frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L ∧
          IsChiefFactor (derivedIdeal F L) (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L)))) := by
  refine ⟨fun ⟨M, hmax, hM⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hcodim1 : ∃ B : Ideal F L, B.IsAbelian ∧
        Module.finrank F ↥B.toSubmodule + 1 = Module.finrank F L
    · exact Or.inl hcodim1
    · exact Or.inr (splitsOverDerived_of_isCoatom_of_isAbelian hsolv hmax hM hcodim1)
  · rcases h with ⟨B, hB, hBcodim⟩ |
        ⟨⟨A, hcomp⟩, ⟨_, hd2_bot, _, _, hmin⟩ | ⟨hJ_frat, hfrat_Z, hchief⟩⟩
    · exact ⟨B.toSubalgebra, isCoatom_of_codim_one hBcodim, hB⟩
    · exact ⟨A ⊔ (⊥ : Ideal F L).toSubalgebra, isCoatom_sup_of_isCompl_derived hcomp bot_le
        hd2_bot.le ⟨bot_lt_iff_ne_bot.mpr hmin.1, fun _ _ hK ↦ hmin.eq_bot_or_eq hK⟩⟩
    · exact ⟨A ⊔ (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L).toSubalgebra,
        isCoatom_sup_of_isCompl_derived hcomp
          (le_trans (le_of_eq (hJ_frat.trans hfrat_Z)) inf_le_left) le_sup_left hchief⟩

end SolvableMaximalAbelian

end Papers.arxiv_2105_06797
