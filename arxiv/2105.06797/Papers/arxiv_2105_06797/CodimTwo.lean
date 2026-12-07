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

public import Papers.arxiv_2105_06797.NilpotentCodimTwo
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abelian Subalgebras and Ideals of Codimension Two in Solvable Leibniz Algebras

This module formalizes Theorem 3.5, Corollary 3.6, and the Proposition 3.7 branch-(ii) Lie
reduction of Ceballos and Towers (`arXiv:2105.06797v1`) for solvable and supersolvable
finite-dimensional right Leibniz algebras over fields of characteristic different from `2`, under
standard Lean axioms (companion concrete witnesses for all three regimes live in
`Papers.arxiv_2105_06797.CodimTwoExamples`):

1. For every finite-dimensional solvable right Leibniz algebra `L` over a field `F` with
   `(2 : F) ≠ 0` and `α(L) = dim L - 2`, one of three structural alternatives holds
   (`solvcodim2_codim_two`, `solvcodim2`):
   (i) `β(L) = dim L - 2`;
   (ii) `L = L₁ ⊕ A` with `A` an abelian maximal subalgebra and `L₁` a 2-dimensional non-abelian
   Fitting complement satisfying chief-factor and Frattini-ideal identities (and `L` is
   necessarily a Lie algebra: `lie_self_eq_zero_of_solvcodim2_branch_two`,
   `leibnizKernel_eq_bot_of_solvcodim2_branch_two`); or
   (iii) `A` has codimension `1` in the nilradical `N(L)`, which has codimension `1` in `L`, with
   `Z(N(L))` an abelian ideal of maximal dimension `dim L - 3` containing the Leibniz kernel.
2. For every finite-dimensional supersolvable right Leibniz algebra `L` over a field `F` with
   `(2 : F) ≠ 0`, `α(L) = dim L - 2` implies `β(L) = dim L - 2`
   (`beta_eq_of_isSupersolvable_of_alpha_codim_two`, `supsolvcodim2`).

## Main declarations

- `Papers.arxiv_2105_06797.solvcodim2_codim_two`,
  `Papers.arxiv_2105_06797.solvcodim2`: Theorem 3.5 (``).
- `Papers.arxiv_2105_06797.lie_self_eq_zero_of_solvcodim2_branch_two`,
  `Papers.arxiv_2105_06797.leibnizKernel_eq_bot_of_solvcodim2_branch_two`: Proposition 3.7
  applied directly to branch (ii) of `solvcodim2_codim_two`.
- `Papers.arxiv_2105_06797.beta_eq_of_isSupersolvable_of_alpha_codim_two`,
  `Papers.arxiv_2105_06797.supsolvcodim2`: Corollary 3.6 (``).

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 3:
  Theorem 3.5 (``, lines 249--304), Corollary 3.6 (``,
  lines 306--320), and Proposition 3.7 (lines 325--345).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

/-! ### Solvable and supersolvable codimension-two theorems -/

section SolvableCodimTwo

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

private theorem exists_abelian_ideal_codim_two_of_derived_dim_two [FiniteDimensional F L]
    {A : Subalgebra F L} (hA : A.IsAbelian)
    (hcomp : IsCompl A.toSubmodule (derivedIdeal F L).toSubmodule)
    (hder_ab : (derivedIdeal F L).IsAbelian)
    (hder_dim : Module.finrank F ↥(derivedIdeal F L).toSubmodule = 2)
    (hflip : ∀ a ∈ A, ∀ d ∈ derivedIdeal F L, ⁅d, a⁆ = 0 → ⁅a, d⁆ = 0) :
    ∃ C : Ideal F L, C.IsAbelian ∧
      Module.finrank F L ≤ Module.finrank F ↥C.toSubmodule + 2 := by
  let W : Submodule F L := (derivedIdeal F L).toSubmodule
  let C : Ideal F L := rightCentraliserIdeal (derivedIdeal F L).isRightIdeal (⊤ : Ideal F L)
  let θ : L →ₗ[F] Module.End F ↥W :=
    { toFun := fun z ↦ (RightLeibnizAlgebra.rightMul F L z).restrict
        (fun d hd ↦ (derivedIdeal F L).lie_mem_left hd)
      map_add' := fun z₁ z₂ ↦ by ext ⟨d, _⟩; exact RightLeibnizRing.lie_add d z₁ z₂
      map_smul' := fun r z ↦ by ext ⟨d, _⟩; exact RightLeibnizAlgebra.lie_smul r d z }
  have hker : LinearMap.ker θ = C.toSubmodule := by
    ext z; simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall]
    refine ⟨fun h ↦ ⟨trivial, fun d hd ↦ congrArg Subtype.val (h d hd)⟩,
      fun ⟨_, hz⟩ d hd ↦ Subtype.ext (hz d hd)⟩
  have hcomm : ∀ f ∈ LinearMap.range θ, ∀ g ∈ LinearMap.range θ, Commute f g := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩; ext ⟨u, hu⟩
    change ⁅⁅u, w⁆, z⁆ = ⁅⁅u, z⁆, w⁆
    have hleib := RightLeibnizRing.lie_leibniz u z w
    rw [Ideal.isAbelian_iff.mp hder_ab u hu ⁅z, w⁆ (lie_mem_derivedIdeal z w)] at hleib
    exact (sub_eq_zero.mp hleib.symm).symm
  have hrg_le : Module.finrank F (LinearMap.range θ) ≤ 2 :=
    finrank_le_two_of_commute_dim_two hder_dim (LinearMap.range θ) hcomm
  have hrn := LinearMap.finrank_range_add_finrank_ker θ
  rw [hker] at hrn
  have hWC : W ≤ C.toSubmodule := fun d hd ↦
    ⟨trivial, fun d' hd' ↦ Ideal.isAbelian_iff.mp hder_ab d' hd' d hd⟩
  have hCab : C.IsAbelian := by
    rw [Ideal.isAbelian_iff]
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ :=
      Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : c₁ ∈ _)
    obtain ⟨a₂, ha₂, d₂, hd₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : c₂ ∈ _)
    have ha₁C : a₁ ∈ C := by
      rw [show a₁ = (a₁ + d₁) - d₁ by abel]; exact C.sub_mem hc₁ (hWC hd₁)
    have ha₂C : a₂ ∈ C := by
      rw [show a₂ = (a₂ + d₂) - d₂ by abel]; exact C.sub_mem hc₂ (hWC hd₂)
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
      Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂,
      hflip a₁ ha₁ d₂ hd₂ (ha₁C.2 d₂ hd₂), ha₂C.2 d₁ hd₁,
      Ideal.isAbelian_iff.mp hder_ab d₁ hd₁ d₂ hd₂, add_zero, add_zero]
  exact ⟨C, hCab, by omega⟩

private theorem fittingNull_eq_top_of_codim_one_ideal_subalgebra [FiniteDimensional F L]
    (hchar : (2 : F) ≠ 0) (hα : alpha F L + 2 = Module.finrank F L)
    (hbeta : beta F L + 2 ≠ Module.finrank F L)
    {M : Subalgebra F L} (hM_codim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L)
    {A : Subalgebra F L} (hA : A.IsAbelian) (hAM : A.toSubmodule ≤ M.toSubmodule)
    (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hAdim : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule) :
    fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ : a ∈ A)} = ⊤ := by
  have no_ab_codim2 : ¬ ∃ C : Ideal F L, C.IsAbelian ∧
      Module.finrank F L ≤ Module.finrank F ↥C.toSubmodule + 2 := by
    rintro ⟨C, hCab, hCdim⟩
    have h1 := finrank_le_beta_of_isAbelian hCab
    have h2 : beta F L ≤ alpha F L := beta_le_alpha
    exact hbeta (by omega)
  let S : Set (Module.End F L) := {RightLeibnizAlgebra.rightMul F L a | (a) (_ : a ∈ A)}
  have hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact rightMul_commute_of_lie_eq_zero
      (Subalgebra.isAbelian_iff.mp hA a ha b hb) (Subalgebra.isAbelian_iff.mp hA b hb a ha)
  have hM_le_null : M.toSubmodule ≤ fittingNull F L S := fun m hm ↦ by
    rw [mem_fittingNull_iff]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨2, ?_⟩
    change ⁅⁅m, a⁆, a⁆ = 0
    exact Subalgebra.isAbelian_iff.mp hA ⁅m, a⁆ (hAidealM m hm a ha).1 a ha
  by_contra hne_top
  change ¬ fittingNull F L S = ⊤ at hne_top
  have hnull_eq : fittingNull F L S = M.toSubmodule := by
    by_contra hneM
    have hlt : M.toSubmodule < fittingNull F L S := lt_of_le_of_ne hM_le_null (Ne.symm hneM)
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := Submodule.finrank_le (fittingNull F L S)
    exact hne_top (Submodule.eq_top_of_finrank_eq (by omega))
  obtain ⟨L₁, hcomp, hinv, hmap⟩ := exists_fitting_isCompl_of_commute S hcomm
  rw [hnull_eq] at hcomp
  have hL₁_dim : Module.finrank F ↥L₁ = 1 := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule L₁
    rw [hcomp.codisjoint.eq_top, hcomp.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hd
    omega
  let bL₁ := Module.finBasisOfFinrankEq F ↥L₁ hL₁_dim
  let x : L := (bL₁ 0).1
  have hxL₁ : x ∈ L₁ := (bL₁ 0).2
  have hx0 : x ≠ 0 := fun h ↦ bL₁.ne_zero 0 (Subtype.ext h)
  have hL₁_span : L₁ = F ∙ x := by
    refine le_antisymm (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hxL₁)
    have hsum := bL₁.sum_repr ⟨u, hu⟩; rw [Fin.sum_univ_one] at hsum
    exact Submodule.mem_span_singleton.mpr ⟨bL₁.repr ⟨u, hu⟩ 0, congrArg Subtype.val hsum⟩
  have hxM_not : x ∉ M := fun hxM ↦
    hx0 ((Submodule.mem_bot F).mp (hcomp.disjoint.le_bot ⟨hxM, hxL₁⟩))
  have hx_rightA : ∀ b ∈ A, ⁅x, b⁆ ∈ F ∙ x := fun b hb ↦ by
    rw [← hL₁_span]
    exact hinv (RightLeibnizAlgebra.rightMul F L b) ⟨b, hb, rfl⟩ (Submodule.mem_map_of_mem hxL₁)
  have hex_a : ∃ a ∈ A, ⁅x, a⁆ = x := by
    by_contra hall; push Not at hall
    have hall0 : ∀ b ∈ A, ⁅x, b⁆ = 0 := fun b hb ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hx_rightA b hb)
      rcases eq_or_ne c 0 with rfl | hc0
      · simpa using hc.symm
      · exfalso
        have hxa : ⁅x, c⁻¹ • b⁆ = x := by
          rw [RightLeibnizAlgebra.lie_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        exact hall (c⁻¹ • b) (A.smul_mem c⁻¹ hb) hxa
    have hL₁_bot : L₁ = ⊥ := by
      rw [hmap, eq_bot_iff]
      refine iSup₂_le ?_
      rintro _ ⟨b, hb, rfl⟩ _ ⟨u, hu, rfl⟩
      rw [hL₁_span] at hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      change ⁅c • x, b⁆ ∈ (⊥ : Submodule F L)
      rw [RightLeibnizAlgebra.smul_lie, hall0 b hb, smul_zero]; exact Submodule.zero_mem _
    exact hx0 ((Submodule.mem_bot F).mp (hL₁_bot ▸ hxL₁))
  obtain ⟨a, haA, hxa⟩ := hex_a
  have hx_M : ∀ m ∈ M, ⁅x, m⁆ ∈ F ∙ x := fun m hm ↦ by
    obtain ⟨m₁, hm₁, u, hu, hm₁u⟩ :=
      Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : ⁅x, m⁆ ∈ _)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
      (hx_rightA ⁅m, a⁆ (hAidealM m hm a haA).1)
    have hleib := RightLeibnizRing.lie_right_leibniz x m a
    rw [hxa, ← hc₁, ← hm₁u, RightLeibnizRing.add_lie] at hleib
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hu)
    rw [RightLeibnizAlgebra.smul_lie, hxa] at hleib
    have heq : ⁅m₁, a⁆ - m₁ = c₁ • x := by
      have hsub : (⁅m₁, a⁆ - m₁) - c₁ • x = 0 := by
        have := sub_eq_zero.mpr hleib; abel_nf at this ⊢; exact this
      exact sub_eq_zero.mp hsub
    have hm₁_diff_M : ⁅m₁, a⁆ - m₁ ∈ M.toSubmodule :=
      M.sub_mem (hAM (hAidealM m₁ hm₁ a haA).1) hm₁
    have hc₁x_L₁ : c₁ • x ∈ L₁ := hL₁_span ▸ Submodule.smul_mem _ c₁
      (Submodule.mem_span_singleton_self x)
    have h0 : ⁅m₁, a⁆ - m₁ = 0 :=
      (Submodule.mem_bot F).mp (hcomp.disjoint.le_bot ⟨hm₁_diff_M, heq ▸ hc₁x_L₁⟩)
    have hm₁_eq : m₁ = ⁅m₁, a⁆ := (sub_eq_zero.mp h0).symm
    have hm₁0 : m₁ = 0 := by
      have h2 : ⁅⁅m₁, a⁆, a⁆ = 0 :=
        Subalgebra.isAbelian_iff.mp hA ⁅m₁, a⁆ (hAidealM m₁ hm₁ a haA).1 a haA
      rw [hm₁_eq, hm₁_eq, h2]
    rw [← hm₁u, hm₁0, zero_add]
    exact Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self x)
  have hxx_a : ⁅⁅x, x⁆, a⁆ = (2 : F) • ⁅x, x⁆ := by
    rw [RightLeibnizRing.lie_right_leibniz, hxa, two_smul]
  by_cases hxxA : ⁅x, x⁆ ∈ A
  · have hxx0 : ⁅x, x⁆ = 0 := by
      have h0 : (2 : F) • ⁅x, x⁆ = 0 :=
        hxx_a.symm.trans (Subalgebra.isAbelian_iff.mp hA ⁅x, x⁆ hxxA a haA)
      exact (smul_eq_zero.mp h0).resolve_left hchar
    have hFx_right : IsRightIdeal F L (F ∙ x) := fun u hu z ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨m, hm, v, hv, rfl⟩ :=
        Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hv)
      rw [RightLeibnizAlgebra.smul_lie, RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul,
        hxx0, smul_zero, add_zero]
      exact Submodule.smul_mem _ r (hx_M m hm)
    let B_sub : Submodule F L := A.toSubmodule ⊔ (F ∙ x)
    have hAx_B : ∀ b ∈ A, ⁅b, x⁆ ∈ B_sub := fun b hb ↦ by
      have h1 : ⁅b, x⁆ = ⁅⁅b, x⁆, a⁆ := by
        conv_lhs => rw [← hxa, RightLeibnizRing.lie_leibniz]
        rw [Subalgebra.isAbelian_iff.mp hA b hb a haA, RightLeibnizRing.zero_lie, sub_zero]
      obtain ⟨m₀, hm₀, v₀, hv₀, hm₀v₀⟩ :=
        Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : ⁅b, x⁆ ∈ _)
      obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hv₀)
      rw [h1, ← hm₀v₀, RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie, hxa]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m₀ hm₀ a haA).1)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c₀ (Submodule.mem_span_singleton_self x)))
    have hMx_B : ∀ m ∈ M, ⁅m, x⁆ ∈ B_sub := fun m hm ↦ by
      have h1 : ⁅m, x⁆ = ⁅⁅m, x⁆, a⁆ - ⁅⁅m, a⁆, x⁆ := by
        conv_lhs => rw [← hxa]
        exact RightLeibnizRing.lie_leibniz m x a
      obtain ⟨m₀, hm₀, v₀, hv₀, hm₀v₀⟩ :=
        Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : ⁅m, x⁆ ∈ _)
      obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hv₀)
      rw [h1, ← hm₀v₀, RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie, hxa]
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m₀ hm₀ a haA).1)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c₀ (Submodule.mem_span_singleton_self x))))
        (hAx_B ⁅m, a⁆ (hAidealM m hm a haA).1)
    let B : Ideal F L :=
      { toSubmodule := B_sub
        lie_mem_left' := fun {u z} hu ↦ by
          obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
          obtain ⟨m, hm, v, hv, rfl⟩ :=
            Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hv)
          rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul]
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m hm b hb).2)
              (Submodule.smul_mem _ c (hAx_B b hb)))
            (Submodule.mem_sup_right (hFx_right (r • x)
              (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self x)) (m + c • x)))
        lie_mem_right' := fun {z u} hu ↦ by
          obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
          obtain ⟨m, hm, v, hv, rfl⟩ :=
            Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_span ▸ hv)
          rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul,
            RightLeibnizRing.add_lie, RightLeibnizRing.add_lie,
            RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.smul_lie, hxx0, smul_zero, add_zero]
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m hm b hb).1)
              (Submodule.mem_sup_right (Submodule.smul_mem _ c (hx_rightA b hb))))
            (Submodule.smul_mem _ r (hMx_B m hm)) }
    have hBdim : Module.finrank F ↥B.toSubmodule = Module.finrank F ↥A.toSubmodule + 1 := by
      have hxA_not : x ∉ A := fun hxA ↦ hxM_not (hAM hxA)
      have hdisj : A.toSubmodule ⊓ (F ∙ x) = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvA, hvx⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvx
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using A.smul_mem r⁻¹ hvA) hxA_not
      have hd := Submodule.finrank_sup_add_finrank_inf_eq A.toSubmodule (F ∙ x)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx0] at hd
      exact hd
    let C : Ideal F L := rightCentraliserIdeal hFx_right B
    have hCdim := finrank_le_rightCentraliser_add_one hFx_right B.toSubmodule
      (finrank_span_singleton hx0)
    have hxC : x ∈ C :=
      ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), fun j hj ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hj
        rw [RightLeibnizAlgebra.smul_lie, hxx0, smul_zero]⟩
    have haC_left : ∀ a₁ ∈ A, a₁ ∈ C → ⁅a₁, x⁆ = 0 := fun a₁ ha₁ ha₁C ↦ by
      have hxa₁ : ⁅x, a₁⁆ = 0 := ha₁C.2 x (Submodule.mem_span_singleton_self x)
      obtain ⟨a₃, ha₃, u₃, hu₃, ha₃u₃⟩ := Submodule.mem_sup.mp (hAx_B a₁ ha₁)
      obtain ⟨nu, rfl⟩ := Submodule.mem_span_singleton.mp hu₃
      rcases eq_or_ne nu 0 with rfl | hnu
      · rw [zero_smul, add_zero] at ha₃u₃
        conv_lhs => rw [← hxa, RightLeibnizRing.lie_leibniz]
        rw [Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a haA, RightLeibnizRing.zero_lie, sub_zero,
          ← ha₃u₃, Subalgebra.isAbelian_iff.mp hA a₃ ha₃ a haA]
      · have h1 : ⁅a₁, ⁅a₁, x⁆⁆ = nu • ⁅a₁, x⁆ := by
          conv_lhs => rw [← ha₃u₃]
          rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul,
            Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₃ ha₃, zero_add]
        have h2 : ⁅a₁, ⁅a₁, x⁆⁆ = 0 := by
          rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₁ ha₁,
            RightLeibnizRing.zero_lie, zero_sub, ← ha₃u₃, RightLeibnizRing.add_lie,
            RightLeibnizAlgebra.smul_lie, Subalgebra.isAbelian_iff.mp hA a₃ ha₃ a₁ ha₁,
            hxa₁, smul_zero, add_zero, neg_zero]
        exact (smul_eq_zero.mp (h1.symm.trans h2)).resolve_left hnu
    have hCab : C.IsAbelian := by
      rw [Ideal.isAbelian_iff]
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨a₁, ha₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hc₁.1
      obtain ⟨a₂, ha₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hc₂.1
      obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have ha₁C : a₁ ∈ C := by
        rw [show a₁ = (a₁ + r₁ • x) - r₁ • x by abel]
        exact C.sub_mem hc₁ (C.smul_mem r₁ hxC)
      have ha₂C : a₂ ∈ C := by
        rw [show a₂ = (a₂ + r₂ • x) - r₂ • x by abel]
        exact C.sub_mem hc₂ (C.smul_mem r₂ hxC)
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
        Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂,
        RightLeibnizAlgebra.lie_smul, haC_left a₁ ha₁ ha₁C, smul_zero,
        RightLeibnizAlgebra.smul_lie, ha₂C.2 x (Submodule.mem_span_singleton_self x), smul_zero,
        RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, hxx0, smul_zero, smul_zero,
        add_zero, add_zero]
    exact no_ab_codim2 ⟨C, hCab, by
      change Module.finrank F ↥B.toSubmodule ≤ Module.finrank F ↥C.toSubmodule + 1 at hCdim
      omega⟩
  · by_cases hxxM : ⁅x, x⁆ ∈ M
    · have hmemA : (2 : F) • ⁅x, x⁆ ∈ A := hxx_a ▸ (hAidealM ⁅x, x⁆ hxxM a haA).1
      have hinv2 := A.smul_mem (2 : F)⁻¹ hmemA
      rw [smul_smul, inv_mul_cancel₀ hchar, one_smul] at hinv2
      exact hxxA hinv2
    · have hxx0 : ⁅x, x⁆ ≠ 0 := fun h0 ↦ hxxM (h0 ▸ zero_mem M)
      have hM_sup_xx : M.toSubmodule ⊔ (F ∙ ⁅x, x⁆) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hdisj : M.toSubmodule ⊓ (F ∙ ⁅x, x⁆) = ⊥ := by
          rw [eq_bot_iff]; intro v ⟨hvM, hvx⟩
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvx
          rcases eq_or_ne r 0 with rfl | hr
          · simp
          · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using M.smul_mem r⁻¹ hvM) hxxM
        have hd := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule (F ∙ ⁅x, x⁆)
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hxx0] at hd
        omega
      have hxx_M : ∀ m ∈ M, ⁅⁅x, x⁆, m⁆ ∈ F ∙ ⁅x, x⁆ := fun m hm ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hx_M m hm)
        rw [RightLeibnizRing.lie_right_leibniz, ← hc, RightLeibnizAlgebra.smul_lie,
          RightLeibnizAlgebra.lie_smul, ← add_smul]
        exact Submodule.smul_mem _ (c + c) (Submodule.mem_span_singleton_self ⁅x, x⁆)
      let J_xx : Ideal F L :=
        { toSubmodule := F ∙ ⁅x, x⁆
          lie_mem_left' := fun {u z} hu ↦ by
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            obtain ⟨m, hm, v, hv, rfl⟩ :=
              Submodule.mem_sup.mp (hM_sup_xx ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
            rw [RightLeibnizAlgebra.smul_lie, RightLeibnizRing.lie_add,
              RightLeibnizAlgebra.lie_smul, RightLeibnizRing.lie_lie_self, smul_zero, add_zero]
            exact Submodule.smul_mem _ r (hxx_M m hm)
          lie_mem_right' := fun {z u} hu ↦ by
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizAlgebra.lie_smul, RightLeibnizRing.lie_lie_self, smul_zero]
            exact Submodule.zero_mem _ }
      let B : Ideal F L :=
        { toSubmodule := A.toSubmodule ⊔ (F ∙ ⁅x, x⁆)
          lie_mem_left' := fun {u z} hu ↦ by
            obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
            obtain ⟨m, hm, v, hv, rfl⟩ :=
              Submodule.mem_sup.mp (hM_sup_xx ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
            rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul,
              RightLeibnizRing.lie_lie_self, smul_zero, add_zero]
            exact Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m hm b hb).2)
              (Submodule.mem_sup_right (J_xx.lie_mem_left hw))
          lie_mem_right' := fun {z u} hu ↦ by
            obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
            obtain ⟨m, hm, v, hv, rfl⟩ :=
              Submodule.mem_sup.mp (hM_sup_xx ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
            rw [RightLeibnizRing.lie_add, RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie]
            exact Submodule.add_mem _
              (Submodule.add_mem _ (Submodule.mem_sup_left (hAidealM m hm b hb).1)
                (Submodule.mem_sup_right (Submodule.smul_mem _ c (hxx_M b (hAM hb)))))
              (Submodule.mem_sup_right (J_xx.lie_mem_right hw)) }
      have hBdim : Module.finrank F ↥B.toSubmodule = Module.finrank F ↥A.toSubmodule + 1 := by
        have hdisj : A.toSubmodule ⊓ (F ∙ ⁅x, x⁆) = ⊥ := by
          rw [eq_bot_iff]; intro v ⟨hvA, hvx⟩
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvx
          rcases eq_or_ne r 0 with rfl | hr
          · simp
          · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using A.smul_mem r⁻¹ hvA) hxxA
        have hd := Submodule.finrank_sup_add_finrank_inf_eq A.toSubmodule (F ∙ ⁅x, x⁆)
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hxx0] at hd
        exact hd
      let C : Ideal F L := rightCentraliserIdeal J_xx.isRightIdeal B
      have hCdim := finrank_le_rightCentraliser_add_one J_xx.isRightIdeal B.toSubmodule
        (finrank_span_singleton hxx0)
      have hxxC : ⁅x, x⁆ ∈ C := ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self ⁅x, x⁆),
        fun j _ ↦ RightLeibnizRing.lie_lie_self j x⟩
      have hCab : C.IsAbelian := by
        rw [Ideal.isAbelian_iff]
        intro c₁ hc₁ c₂ hc₂
        obtain ⟨a₁, ha₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hc₁.1
        obtain ⟨a₂, ha₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hc₂.1
        obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
        have ha₂C : a₂ ∈ C := by
          rw [show a₂ = (a₂ + r₂ • ⁅x, x⁆) - r₂ • ⁅x, x⁆ by abel]
          exact C.sub_mem hc₂ (C.smul_mem r₂ hxxC)
        rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
          Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂,
          RightLeibnizAlgebra.lie_smul, RightLeibnizRing.lie_lie_self, smul_zero,
          RightLeibnizAlgebra.smul_lie, ha₂C.2 ⁅x, x⁆ (Submodule.mem_span_singleton_self ⁅x, x⁆),
          smul_zero, RightLeibnizAlgebra.lie_smul, RightLeibnizRing.lie_lie_self, smul_zero,
          add_zero, add_zero]
      exact no_ab_codim2 ⟨C, hCab, by
        change Module.finrank F ↥B.toSubmodule ≤ Module.finrank F ↥C.toSubmodule + 1 at hCdim
        omega⟩

private theorem exists_ideal_of_codim_one_of_fittingNull_eq_top [FiniteDimensional F L]
    (hsolv : IsSolvable F L) (hα : alpha F L + 2 = Module.finrank F L)
    (hbeta : beta F L + 2 ≠ Module.finrank F L)
    {M : Subalgebra F L} (hM_codim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L)
    {A : Subalgebra F L} (hA : A.IsAbelian) (hAM : A.toSubmodule ≤ M.toSubmodule)
    (hAdim : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule)
    (hnull : fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ : a ∈ A)} = ⊤) :
    ∃ J : Ideal F L, J.toSubalgebra = M := by
  have hx_A : ∀ x : L, ∀ a ∈ A, ⁅x, a⁆ ∈ M := fun x a ha ↦ by
    have hq : Module.finrank F (L ⧸ M.toSubmodule) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank M.toSubmodule; omega
    let bQ := Module.finBasisOfFinrankEq F (L ⧸ M.toSubmodule) hq
    have hMinv : M.toSubmodule ≤ M.toSubmodule.comap (RightLeibnizAlgebra.rightMul F L a) :=
      fun m hm ↦ M.lie_mem hm (hAM ha)
    let fQ : Module.End F (L ⧸ M.toSubmodule) :=
      Submodule.mapQ M.toSubmodule M.toSubmodule (RightLeibnizAlgebra.rightMul F L a) hMinv
    let c : F := bQ.repr (fQ (bQ 0)) 0
    have hfb : fQ (bQ 0) = c • bQ 0 := by
      have h := bQ.sum_repr (fQ (bQ 0)); rw [Fin.sum_univ_one] at h; exact h.symm
    have hpow : ∀ k : ℕ, (fQ ^ k) (bQ 0) = (c ^ k) • bQ 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hfb, smul_smul, ← pow_succ]
    obtain ⟨v₀, hv₀⟩ := Submodule.Quotient.mk_surjective M.toSubmodule (bQ 0)
    have hv₀_null : v₀ ∈ fittingNull F L
        {RightLeibnizAlgebra.rightMul F L b | (b) (_ : b ∈ A)} := hnull ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := mem_fittingNull_iff.mp hv₀_null (RightLeibnizAlgebra.rightMul F L a)
      ⟨a, ha, rfl⟩
    have hpow_mk : ∀ r : ℕ, (fQ ^ r) (Submodule.Quotient.mk v₀) =
        Submodule.Quotient.mk (((RightLeibnizAlgebra.rightMul F L a) ^ r) v₀) := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihr]; rfl
    have hc_pow : (c ^ k) • bQ 0 = 0 := by
      rw [← hpow k, ← hv₀, hpow_mk k, hk, Submodule.Quotient.mk_zero]
    have hc0 : c = 0 := by
      by_contra hcne
      exact pow_ne_zero k hcne ((smul_eq_zero.mp hc_pow).resolve_right (bQ.ne_zero 0))
    have hfQ0 : fQ (Submodule.Quotient.mk x) = 0 := by
      have hsum := bQ.sum_repr (Submodule.Quotient.mk x : L ⧸ M.toSubmodule)
      rw [Fin.sum_univ_one] at hsum
      rw [← hsum, map_smul, hfb, hc0, zero_smul, smul_zero]
    exact (Submodule.Quotient.mk_eq_zero M.toSubmodule).mp hfQ0
  by_contra hnot
  have hcore_dim := core_codim_one_of_codim_one_of_isSolvable hsolv hM_codim hnot
  have hcore_not_A : ¬ (M.core.toSubmodule ≤ A.toSubmodule) := fun hle ↦ by
    have heq : M.core.toSubmodule = A.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hcore_ab : M.core.IsAbelian := Ideal.isAbelian_iff.mpr fun u hu v hv ↦
      Subalgebra.isAbelian_iff.mp hA u (heq ▸ hu : u ∈ A.toSubmodule)
        v (heq ▸ hv : v ∈ A.toSubmodule)
    have h1 := finrank_le_beta_of_isAbelian hcore_ab
    have h2 : beta F L ≤ alpha F L := beta_le_alpha
    exact hbeta (by omega)
  have hM_eq_sup : A.toSubmodule ⊔ M.core.toSubmodule = M.toSubmodule := by
    have hle : A.toSubmodule ⊔ M.core.toSubmodule ≤ M.toSubmodule := sup_le hAM M.core_le
    have hlt : A.toSubmodule < A.toSubmodule ⊔ M.core.toSubmodule :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hcore_not_A (heq ▸ le_sup_right)
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hA_left : ∀ a ∈ A, ∀ x : L, ⁅a, x⁆ ∈ M := fun a ha x ↦ by
    by_cases hIM : (leibnizKernel F L).toSubmodule ≤ M.toSubmodule
    · rw [show ⁅a, x⁆ = (⁅a, x⁆ + ⁅x, a⁆) - ⁅x, a⁆ by abel]
      exact M.sub_mem (hIM (lie_add_swap_mem_leibnizKernel a x)) (hx_A x a ha)
    · have hlt : M.toSubmodule < M.toSubmodule ⊔ (leibnizKernel F L).toSubmodule :=
        lt_of_le_of_ne le_sup_left fun heq ↦ hIM (heq ▸ le_sup_right)
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      have hle := Submodule.finrank_le (M.toSubmodule ⊔ (leibnizKernel F L).toSubmodule)
      have htop : M.toSubmodule ⊔ (leibnizKernel F L).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by omega)
      obtain ⟨m, hm, i, hi, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
      rw [RightLeibnizRing.lie_add, lie_eq_zero_of_mem_leibnizKernel hi a, add_zero]
      exact M.lie_mem (hAM ha) hm
  let J : Ideal F L :=
    { toSubmodule := M.toSubmodule
      lie_mem_left' := fun {m x} hm ↦ by
        change m ∈ M.toSubmodule at hm
        rw [← hM_eq_sup, Submodule.mem_sup] at hm
        obtain ⟨a, ha, k, hk, rfl⟩ := hm
        rw [RightLeibnizRing.add_lie]
        exact M.add_mem (hA_left a ha x) (M.core_le (M.core.lie_mem_left hk))
      lie_mem_right' := fun {x m} hm ↦ by
        change m ∈ M.toSubmodule at hm
        rw [← hM_eq_sup, Submodule.mem_sup] at hm
        obtain ⟨a, ha, k, hk, rfl⟩ := hm
        rw [RightLeibnizRing.lie_add]
        exact M.add_mem (hx_A x a ha) (M.core_le (M.core.lie_mem_right hk)) }
  exact hnot ⟨J, rfl⟩

/-- If `N` is a nilpotent ideal of `L` and `A` is an abelian subalgebra acting nilpotently on `L`
by right multiplication, then the join subalgebra `A ⊔ N.toSubalgebra` is nilpotent. -/
private theorem isNilpotent_sup_ideal_of_fittingNull_eq_top [FiniteDimensional F L]
    {A : Subalgebra F L} (hA : A.IsAbelian)
    (hnull : fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ : a ∈ A)} = ⊤)
    {N : Ideal F L} (hN : N.IsNilpotent) :
    RightLeibnizAlgebra.IsNilpotent F ↥(A ⊔ N.toSubalgebra) := by
  classical
  let K : Subalgebra F L := A ⊔ N.toSubalgebra
  have hfdK : FiniteDimensional F ↥K := by
    change FiniteDimensional F ↥K.toSubmodule; infer_instance
  by_contra hnot_nil
  let D : Set ℕ := {d : ℕ | ∃ m : ℕ,
    Module.finrank F ↥(RightLeibnizAlgebra.lowerCentralSeries F ↥K m) = d}
  have hDne : D.Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨m₀, hm₀⟩ := Nat.sInf_mem hDne
  have hstab_K : RightLeibnizAlgebra.lowerCentralSeries F ↥K (m₀ + 1) =
      RightLeibnizAlgebra.lowerCentralSeries F ↥K m₀ := by
    have hle := RightLeibnizAlgebra.lowerCentralSeries_succ_le (R := F) (A := ↥K) m₀
    have hge : sInf D ≤ Module.finrank F ↥(RightLeibnizAlgebra.lowerCentralSeries F ↥K (m₀ + 1)) :=
      Nat.sInf_le ⟨m₀ + 1, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (hm₀ ▸ Submodule.finrank_mono hle)
      (hm₀ ▸ hge))
  let W : Submodule F L := (RightLeibnizAlgebra.lowerCentralSeries F ↥K m₀).map K.incl.toLinearMap
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hnot_nil ⟨m₀, le_bot_iff.mp fun u hu ↦ by
    have hmem : K.incl u ∈ W := Submodule.mem_map_of_mem hu
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot F).mpr (K.incl_injective hmem)⟩
  have htop_map : (⊤ : Submodule F ↥K).map K.incl.toLinearMap = K.toSubmodule := by
    ext y; exact ⟨fun ⟨u, _, huy⟩ ↦ huy ▸ u.2, fun hy ↦ ⟨⟨y, hy⟩, trivial, rfl⟩⟩
  have hWK : RightLeibnizAlgebra.bracketSubmodule F L W K.toSubmodule = W := by
    change RightLeibnizAlgebra.bracketSubmodule F L
      ((RightLeibnizAlgebra.lowerCentralSeries F ↥K m₀).map K.incl.toLinearMap) K.toSubmodule = W
    rw [← htop_map, ← map_bracketSubmodule, ← RightLeibnizAlgebra.lowerCentralSeries_succ, hstab_K]
  have hWK_sub : W ≤ K.toSubmodule := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hKK_N : RightLeibnizAlgebra.bracketSubmodule F L K.toSubmodule K.toSubmodule ≤
      N.toSubmodule := by
    rw [Subalgebra.sup_ideal_toSubmodule, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x hx y hy
    obtain ⟨a₁, ha₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a₂, ha₂, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add,
      Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂, zero_add]
    exact N.add_mem (N.lie_mem_right hn₂) (N.lie_mem_left hn₁)
  have hW_N0 : W ≤ (idealLowerCentralSeries N 0).toSubmodule := by
    rw [idealLowerCentralSeries_zero, ← hWK]
    exact le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hWK_sub le_rfl) hKK_N
  obtain ⟨t, ht⟩ := Ideal.isNilpotent_iff.mp hN
  have hnot_Wt : ¬ (W ≤ (idealLowerCentralSeries N t).toSubmodule) := by
    rw [ht, Ideal.bot_toSubmodule, le_bot_iff]; exact hW_ne
  have hex_j : ∀ r : ℕ, ¬ (W ≤ (idealLowerCentralSeries N r).toSubmodule) →
      ∃ j : ℕ, W ≤ (idealLowerCentralSeries N j).toSubmodule ∧
        ¬ (W ≤ (idealLowerCentralSeries N (j + 1)).toSubmodule) := fun r hr ↦ by
    induction r with
    | zero => exact absurd hW_N0 hr
    | succ r ih =>
      by_cases hprev : W ≤ (idealLowerCentralSeries N r).toSubmodule
      · exact ⟨r, hprev, hr⟩
      · exact ih hprev
  obtain ⟨j, hWj, hWj1_not⟩ := hex_j t hnot_Wt
  let J₁ : Ideal F L := idealLowerCentralSeries N (j + 1)
  let Q := L ⧸ J₁.toSubmodule
  let U : Submodule F Q := W.map J₁.mkQ.toLinearMap
  have hU_ne : U ≠ ⊥ := fun hbot ↦ hWj1_not fun w hw ↦ by
    have hmem : J₁.mkQ w ∈ U := Submodule.mem_map_of_mem hw
    rw [hbot, Submodule.mem_bot, J₁.mkQ_eq_zero_iff] at hmem; exact hmem
  have hWN_J₁ : RightLeibnizAlgebra.bracketSubmodule F L W N.toSubmodule ≤ J₁.toSubmodule := by
    change _ ≤ (idealLowerCentralSeries N (j + 1)).toSubmodule
    rw [idealLowerCentralSeries_succ_toSubmodule]
    exact RightLeibnizAlgebra.bracketSubmodule_mono hWj le_rfl
  have hUA_eq : RightLeibnizAlgebra.bracketSubmodule F Q U (A.toSubmodule.map J₁.mkQ.toLinearMap) =
      U := by
    have h1 : W = RightLeibnizAlgebra.bracketSubmodule F L W A.toSubmodule ⊔
        RightLeibnizAlgebra.bracketSubmodule F L W N.toSubmodule := by
      conv_lhs => rw [← hWK]
      change RightLeibnizAlgebra.bracketSubmodule F L W (A ⊔ N.toSubalgebra).toSubmodule = _
      rw [Subalgebra.sup_ideal_toSubmodule, RightLeibnizAlgebra.bracketSubmodule_sup_right]
    have hmapWN : (RightLeibnizAlgebra.bracketSubmodule F L W N.toSubmodule).map
        J₁.mkQ.toLinearMap = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
      intro x hx
      exact (Submodule.mem_bot F).mpr (J₁.mkQ_eq_zero_iff.mpr (hWN_J₁ hx))
    conv_rhs => rw [show U = W.map J₁.mkQ.toLinearMap from rfl, h1, Submodule.map_sup, hmapWN,
      sup_bot_eq, map_bracketSubmodule]
  have hU_inv : ∀ a ∈ A, ∀ u ∈ U, ⁅u, J₁.mkQ a⁆ ∈ U := fun a ha u hu ↦ by
    rw [← hUA_eq]
    exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hu (Submodule.mem_map_of_mem ha)
  let rEnd : ∀ a ∈ A, Module.End F ↥U := fun a ha ↦
    (RightLeibnizAlgebra.rightMul F Q (J₁.mkQ a)).restrict (hU_inv a ha)
  let dualT : Module.End F ↥U → Module.End F (Module.Dual F ↥U) := fun f ↦
    { toFun := fun φ ↦ φ.comp f
      map_add' := fun φ₁ φ₂ ↦ by ext v; rfl
      map_smul' := fun r φ ↦ by ext v; rfl }
  let T_dual : Set (Module.End F (Module.Dual F ↥U)) := {dualT (rEnd a ha) | (a) (ha : a ∈ A)}
  have hntU : Nontrivial ↥U := (Submodule.nontrivial_iff_ne_bot).mpr hU_ne
  have hntDual : Nontrivial (Module.Dual F ↥U) := by
    have hpos : 0 < Module.finrank F (Module.Dual F ↥U) := by
      rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos
    exact Module.nontrivial_of_finrank_pos hpos
  have hT_comm : ∀ f ∈ T_dual, ∀ g ∈ T_dual, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    ext φ ⟨u, _⟩
    change φ ⟨⁅⁅u, J₁.mkQ a⁆, J₁.mkQ b⁆, _⟩ = φ ⟨⁅⁅u, J₁.mkQ b⁆, J₁.mkQ a⁆, _⟩
    congr 2
    have hcommQ := rightMul_commute_of_lie_eq_zero (R := F)
      (by rw [← J₁.mkQ.map_lie, Subalgebra.isAbelian_iff.mp hA b hb a ha, map_zero])
      (by rw [← J₁.mkQ.map_lie, Subalgebra.isAbelian_iff.mp hA a ha b hb, map_zero])
    exact DFunLike.congr_fun hcommQ.eq u
  have hT_nil : ∀ f ∈ T_dual, ∀ φ : Module.Dual F ↥U, ∃ r : ℕ, (f ^ r) φ = 0 := by
    rintro _ ⟨a, ha, rfl⟩ φ
    have hpt : ∀ v : ↥U, ∃ r : ℕ, ((rEnd a ha) ^ r) v = 0 := by
      rintro ⟨v, w, hwW, hwv⟩
      have hw_null : w ∈ fittingNull F L
          {RightLeibnizAlgebra.rightMul F L b | (b) (_ : b ∈ A)} := hnull ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := mem_fittingNull_iff.mp hw_null (RightLeibnizAlgebra.rightMul F L a)
        ⟨a, ha, rfl⟩
      refine ⟨r, Subtype.ext ?_⟩
      have hpow : ∀ s : ℕ, (((rEnd a ha) ^ s) ⟨v, ⟨w, hwW, hwv⟩⟩).1 =
          J₁.mkQ (((RightLeibnizAlgebra.rightMul F L a) ^ s) w) := fun s ↦ by
        induction s with
        | zero => exact hwv.symm
        | succ s ihs =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change ⁅(((rEnd a ha) ^ s) ⟨v, ⟨w, hwW, hwv⟩⟩).1, J₁.mkQ a⁆ = _
          rw [ihs, ← J₁.mkQ.map_lie]; rfl
      rw [hpow r, hr, map_zero]; rfl
    let bU := Module.finBasis F ↥U
    let g_idx := fun i ↦ Classical.choose (hpt (bU i))
    let R : ℕ := Finset.univ.sup g_idx
    have hfR : (rEnd a ha) ^ R = 0 := by
      apply bU.ext; intro i
      have hr_i : ((rEnd a ha) ^ (g_idx i)) (bU i) = 0 := Classical.choose_spec (hpt (bU i))
      have hleR : g_idx i ≤ R := Finset.le_sup (f := g_idx) (Finset.mem_univ i)
      rw [← Nat.sub_add_cancel hleR, pow_add, mul_apply_eq_comp, hr_i, map_zero]; rfl
    have hdual_pow : ∀ s : ℕ, ((dualT (rEnd a ha)) ^ s) φ = φ.comp ((rEnd a ha) ^ s) := fun s ↦ by
      induction s with
      | zero => ext v; rfl
      | succ s ihs =>
        ext v; rw [pow_succ', pow_succ, mul_apply_eq_comp, ihs]; rfl
    refine ⟨R, ?_⟩
    rw [hdual_pow R, hfR, LinearMap.comp_zero]
  obtain ⟨φ, hφ0, hφT⟩ := exists_ne_zero_forall_apply_eq_zero_of_commute T_dual hT_comm hT_nil
  have hex_u : ∃ u₀ : ↥U, φ u₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ0 (LinearMap.ext hall)
  obtain ⟨u₀, hu₀⟩ := hex_u
  let K' : Submodule F Q := (LinearMap.ker φ).map U.subtype
  have hU_le_K' : U ≤ K' := by
    rw [← hUA_eq, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    rintro u hu _ ⟨a, ha, rfl⟩
    refine ⟨rEnd a ha ⟨u, hu⟩, ?_, rfl⟩
    have h0 := hφT (dualT (rEnd a ha)) ⟨a, ha, rfl⟩
    exact DFunLike.congr_fun h0 ⟨u, hu⟩
  obtain ⟨v₀, hv₀, hv₀eq⟩ := hU_le_K' u₀.2
  have hv₀_eq : v₀ = u₀ := Subtype.coe_injective hv₀eq
  exact hu₀ (LinearMap.mem_ker.mp (hv₀_eq ▸ hv₀))

/-- Structure theorem for finite-dimensional solvable right Leibniz algebras over a field `F` of
characteristic different from `2` with `α(L) + 2 = dim L`: either (i) `β(L) + 2 = dim L`; or
(ii) `L = L₁ ⊕ A` with `A` an abelian maximal subalgebra and `L₁` a 2-dimensional non-abelian
Fitting complement such that `L² = L₁ ⊕ F [x, y] + I`, `L⁽²⁾ + I = φ(L) = Z(L) ∩ L² = F [x, y] + I`
is covered by `L²` as a chief factor, and `β(L) + 3 ≤ dim L`; or (iii) the nilradical `N(L)` has
codimension `1` in `L`, contains a codimension-one abelian ideal `A` of `N(L)`, and has center
`Z(N(L))` of maximal abelian-ideal dimension `β(L) = dim L - 3` containing `leibnizKernel F L`. -/
theorem solvcodim2_codim_two [FiniteDimensional F L] (hsolv : IsSolvable F L)
    (hchar : (2 : F) ≠ 0) (hα : alpha F L + 2 = Module.finrank F L) :
    (beta F L + 2 = Module.finrank F L) ∨
    (∃ (A : Subalgebra F L) (L₁ : Submodule F L) (x y : L),
      IsCoatom A ∧ A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule + 2 = Module.finrank F L ∧
      IsCompl L₁ A.toSubmodule ∧ L₁ = (F ∙ x) ⊔ (F ∙ y) ∧ Module.finrank F ↥L₁ = 2 ∧
      (¬ ∃ S : Subalgebra F L, S.toSubmodule = L₁ ∧ S.IsAbelian) ∧
      RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁ ∧
      (derivedIdeal F L).toSubmodule = L₁ ⊔ (F ∙ ⁅x, y⁆) ⊔ (leibnizKernel F L).toSubmodule ∧
      derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L ∧
      frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L ∧
      (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L).toSubmodule =
        (F ∙ ⁅x, y⁆) ⊔ (leibnizKernel F L).toSubmodule ∧
      IsChiefFactor (derivedIdeal F L) (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L) ∧
      beta F L + 3 ≤ Module.finrank F L) ∨
    (∃ A : Subalgebra F L,
      A.IsAbelian ∧ A.toSubmodule ≤ (nilradical F L).toSubmodule ∧
      (∀ m ∈ nilradical F L, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A) ∧
      Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥(nilradical F L).toSubmodule ∧
      Module.finrank F ↥(nilradical F L).toSubmodule + 1 = Module.finrank F L ∧
      (∀ x : L, (nilradical F L).toSubmodule ⊔ (F ∙ x) = ⊤ →
        ∃ e₁ ∈ nilradical F L, ∃ e₂ ∈ A,
          A.toSubmodule ⊔ (F ∙ e₁) = (nilradical F L).toSubmodule ∧
          (e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆) ∧
          (nilradical F L).derived.toSubmodule ≤ (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ∧
          (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ≤ A.toSubmodule) ∧
      (idealCenter (nilradical F L)).IsAbelian ∧
      Module.finrank F ↥(idealCenter (nilradical F L)).toSubmodule = beta F L ∧
      beta F L + 3 = Module.finrank F L ∧
      leibnizKernel F L ≤ idealCenter (nilradical F L)) := by
  by_cases hbeta : beta F L + 2 = Module.finrank F L
  · exact Or.inl hbeta
  have hbeta_le : beta F L + 3 ≤ Module.finrank F L := by
    have hle : beta F L ≤ alpha F L := beta_le_alpha
    omega
  have no_ab_codim2 : ¬ ∃ C : Ideal F L, C.IsAbelian ∧
      Module.finrank F L ≤ Module.finrank F ↥C.toSubmodule + 2 := by
    rintro ⟨C, hCab, hCdim⟩
    have h1 := finrank_le_beta_of_isAbelian hCab
    omega
  obtain ⟨A₀, hA₀ab, hA₀dim⟩ := exists_isAbelian_subalgebra_finrank_eq_alpha (F := F) (L := L)
  have hA₀_codim : Module.finrank F ↥A₀.toSubmodule + 2 = Module.finrank F L := by omega
  by_cases hmax : IsCoatom A₀
  · have hnot : ¬ ∃ J : Ideal F L, J.toSubalgebra = A₀ := by
      rintro ⟨J, hJA⟩
      exact no_ab_codim2 ⟨J, by rw [Ideal.isAbelian_def, hJA]; exact hA₀ab,
        by change Module.finrank F L ≤ Module.finrank F ↥J.toSubalgebra.toSubmodule + 2;
           rw [hJA]; omega⟩
    have hid : A₀.idealiser = A₀ := Subalgebra.idealiser_eq_self_of_isCoatom hmax hnot
    obtain ⟨L₁, hcomp, hbr, hL2⟩ :=
      fitting_decomposition_of_isAbelian_of_idealiser_eq_self hA₀ab hid
    have hL₁_dim : Module.finrank F ↥L₁ = 2 := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq A₀.toSubmodule L₁
      rw [hcomp.codisjoint.eq_top, hcomp.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hd
      omega
    obtain ⟨_, hcases⟩ := splitsOverDerived_of_isCoatom_of_isAbelian_of_not_ideal hsolv hmax
      hA₀ab hnot
    rcases hcases with ⟨hder_eq_I, _, _, _, hmin⟩ | ⟨hJ_frat, hfrat_Z, hchief⟩
    · exfalso
      have hL₁_I : L₁ ≤ (leibnizKernel F L).toSubmodule :=
        (congrArg Ideal.toSubmodule hder_eq_I) ▸ hL2
      let J₁ : Ideal F L :=
        { toSubmodule := L₁
          lie_mem_left' := fun {u z} hu ↦ by
            obtain ⟨a, ha, l, hl, rfl⟩ :=
              Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
            rw [RightLeibnizRing.lie_add, lie_eq_zero_of_mem_leibnizKernel (hL₁_I hl) u, add_zero,
              ← hbr]
            exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hu ha
          lie_mem_right' := fun {z u} hu ↦ by
            rw [lie_eq_zero_of_mem_leibnizKernel (hL₁_I hu) z]; exact L₁.zero_mem }
      have hJ₁_ne : J₁ ≠ ⊥ := fun hbot ↦ by
        have h0 : L₁ = ⊥ := congrArg Ideal.toSubmodule hbot
        rw [h0, finrank_bot] at hL₁_dim; omega
      have hJ₁_eq : J₁ = derivedIdeal F L :=
        (hmin.eq_bot_or_eq (Ideal.toSubmodule_le_toSubmodule.mp hL2)).resolve_left hJ₁_ne
      have hder_dim : Module.finrank F ↥(derivedIdeal F L).toSubmodule = 2 :=
        (congrArg (fun K : Ideal F L ↦ Module.finrank F ↥K.toSubmodule) hJ₁_eq).symm.trans hL₁_dim
      have hder_ab : (derivedIdeal F L).IsAbelian := hder_eq_I ▸ isAbelian_leibnizKernel
      have hcomp' : IsCompl A₀.toSubmodule (derivedIdeal F L).toSubmodule :=
        (congrArg Ideal.toSubmodule hJ₁_eq) ▸ hcomp
      exact no_ab_codim2 (exists_abelian_ideal_codim_two_of_derived_dim_two hA₀ab hcomp' hder_ab
        hder_dim fun a _ d hd _ ↦ lie_eq_zero_of_mem_leibnizKernel (hder_eq_I ▸ hd) a)
    · refine Or.inr (Or.inl ?_)
      have hcenter : derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L ≤ centerIdeal F L :=
        le_trans (le_of_eq (hJ_frat.trans hfrat_Z)) inf_le_left
      have hself : ∀ z : L, ⁅z, z⁆ = 0 :=
        lie_self_eq_zero_of_type_two hchar hA₀ab hcomp.symm hbr hcenter
      have hker_bot : leibnizKernel F L = ⊥ :=
        leibnizKernel_eq_bot_of_type_two hchar hA₀ab hcomp.symm hbr hcenter
      have hskew : ∀ u v : L, ⁅u, v⁆ = -⁅v, u⁆ := fun u v ↦
        eq_neg_of_add_eq_zero_left
          (Ideal.mem_bot.mp (hker_bot ▸ lie_add_swap_mem_leibnizKernel u v))
      let b₁ := Module.finBasisOfFinrankEq F ↥L₁ hL₁_dim
      let x : L := (b₁ 0).1
      let y : L := (b₁ 1).1
      have hxL₁ : x ∈ L₁ := (b₁ 0).2
      have hyL₁ : y ∈ L₁ := (b₁ 1).2
      have hL₁_span : L₁ = (F ∙ x) ⊔ (F ∙ y) := by
        refine le_antisymm (fun u hu ↦ ?_)
          (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxL₁)
            ((Submodule.span_singleton_le_iff_mem _ _).mpr hyL₁))
        have hs := congrArg Subtype.val (b₁.sum_repr ⟨u, hu⟩)
        rw [Fin.sum_univ_two] at hs
        change (b₁.repr ⟨u, hu⟩) 0 • x + (b₁.repr ⟨u, hu⟩) 1 • y = u at hs
        rw [← hs]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)))
      have hL₁L₁ : RightLeibnizAlgebra.bracketSubmodule F L L₁ L₁ = F ∙ ⁅x, y⁆ := by
        refine le_antisymm (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun u hu v hv ↦ ?_)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr
            (RightLeibnizAlgebra.lie_mem_bracketSubmodule hxL₁ hyL₁))
        rw [hL₁_span, Submodule.mem_sup] at hu hv
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
        obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
        obtain ⟨s₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
        obtain ⟨s₂, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
        rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
          RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.smul_lie,
          RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.smul_lie,
          RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.lie_smul,
          RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.lie_smul,
          hself x, hself y, hskew y x, smul_zero, smul_zero, smul_zero, smul_zero,
          zero_add, add_zero, smul_neg, smul_neg]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.neg_mem _
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
      have hder_eq : (derivedIdeal F L).toSubmodule = L₁ ⊔ (F ∙ ⁅x, y⁆) := by
        refine le_antisymm ?_ (sup_le hL2 ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (lie_mem_derivedIdeal x y)))
        change RightLeibnizAlgebra.bracketSubmodule F L ⊤ ⊤ ≤ _
        rw [← hcomp.codisjoint.eq_top, RightLeibnizAlgebra.bracketSubmodule_sup_left,
          RightLeibnizAlgebra.bracketSubmodule_sup_right,
          RightLeibnizAlgebra.bracketSubmodule_sup_right]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
          intro a₁ ha₁ a₂ ha₂
          rw [Subalgebra.isAbelian_iff.mp hA₀ab a₁ ha₁ a₂ ha₂]; exact Submodule.zero_mem _
        · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
          intro a ha l hl
          rw [hskew a l]
          exact Submodule.mem_sup_left
            (L₁.neg_mem (hbr ▸ RightLeibnizAlgebra.lie_mem_bracketSubmodule hl ha))
        · rw [hbr]; exact le_sup_left
        · rw [hL₁L₁]; exact le_sup_right
      have hxy_d2 : ⁅x, y⁆ ∈ derivedSeries F L 2 := by
        rw [derivedSeries_succ, derivedSeries_one_eq_lowerCentralSeries_one,
          ← derivedIdeal_toSubmodule]
        exact RightLeibnizAlgebra.lie_mem_bracketSubmodule (hL2 hxL₁) (hL2 hyL₁)
      have hxy_Z : ⁅x, y⁆ ∈ centerIdeal F L :=
        hcenter ((le_sup_left : derivedSeriesIdeal F L 2 ≤ _) hxy_d2)
      have hd2_eq : derivedSeries F L 2 = F ∙ ⁅x, y⁆ := by
        refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hxy_d2)
        rw [derivedSeries_succ, derivedSeries_one_eq_lowerCentralSeries_one,
          ← derivedIdeal_toSubmodule, hder_eq, RightLeibnizAlgebra.bracketSubmodule_sup_left,
          RightLeibnizAlgebra.bracketSubmodule_sup_right,
          RightLeibnizAlgebra.bracketSubmodule_sup_right]
        refine sup_le (sup_le (le_of_eq hL₁L₁) ?_) (sup_le ?_ ?_)
        · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
          intro _ _ v hv; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
          rw [RightLeibnizAlgebra.lie_smul, (mem_centerIdeal_iff.mp hxy_Z).2, smul_zero]
          exact Submodule.zero_mem _
        · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
          intro u hu v _; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
          rw [RightLeibnizAlgebra.smul_lie, (mem_centerIdeal_iff.mp hxy_Z).1, smul_zero]
          exact Submodule.zero_mem _
        · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
          intro u hu v _; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
          rw [RightLeibnizAlgebra.smul_lie, (mem_centerIdeal_iff.mp hxy_Z).1, smul_zero]
          exact Submodule.zero_mem _
      have hnot_ab_L₁ : ¬ ∃ S : Subalgebra F L, S.toSubmodule = L₁ ∧ S.IsAbelian := by
        rintro ⟨S, hSL₁, hSab⟩
        have hxS : x ∈ S := by rw [← Subalgebra.mem_toSubmodule, hSL₁]; exact hxL₁
        have hyS : y ∈ S := by rw [← Subalgebra.mem_toSubmodule, hSL₁]; exact hyL₁
        have hxy0 : ⁅x, y⁆ = 0 := Subalgebra.isAbelian_iff.mp hSab x hxS y hyS
        have hder_L₁ : (derivedIdeal F L).toSubmodule = L₁ := by
          rw [hder_eq, hxy0, Submodule.span_zero_singleton, sup_bot_eq]
        have hder_ab : (derivedIdeal F L).IsAbelian := by
          rw [← Ideal.derived_eq_bot_iff, ← Ideal.toSubmodule_inj, Ideal.derived_toSubmodule,
            derivedIdeal_toSubmodule, ← derivedSeries_one_eq_lowerCentralSeries_one,
            ← derivedSeries_succ, hd2_eq, hxy0, Submodule.span_zero_singleton,
            Ideal.bot_toSubmodule]
        have hder_dim : Module.finrank F ↥(derivedIdeal F L).toSubmodule = 2 := by
          rw [hder_L₁]; exact hL₁_dim
        have hcomp' : IsCompl A₀.toSubmodule (derivedIdeal F L).toSubmodule := by
          rw [hder_L₁]; exact hcomp
        exact no_ab_codim2 (exists_abelian_ideal_codim_two_of_derived_dim_two hA₀ab hcomp' hder_ab
          hder_dim fun a _ d _ hda ↦ by rw [hskew a d, hda, neg_zero])
      refine ⟨A₀, L₁, x, y, hmax, hA₀ab, hA₀_codim, hcomp.symm, hL₁_span, hL₁_dim, hnot_ab_L₁,
        hbr, ?_, hJ_frat, hfrat_Z, ?_, hchief, hbeta_le⟩
      · rw [hker_bot, Ideal.bot_toSubmodule, sup_bot_eq, hder_eq]
      · rw [Ideal.sup_toSubmodule, derivedSeriesIdeal_toSubmodule, hd2_eq]
  · refine Or.inr (Or.inr ?_)
    have hA₀_ne_top : A₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, Subalgebra.top_toSubmodule, finrank_top] at hA₀_codim; omega
    have hex_M : ∃ M : Subalgebra F L, A₀ < M ∧ M ≠ ⊤ := by
      rw [IsCoatom, not_and_or] at hmax
      rcases hmax with hne | hhall
      · exact absurd hA₀_ne_top hne
      · push Not at hhall; exact hhall
    obtain ⟨M, hA₀M, hMne⟩ := hex_M
    have hM_codim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L := by
      have h1 := Submodule.finrank_lt_finrank_of_lt (Subalgebra.toSubmodule_lt_toSubmodule.mpr hA₀M)
      have hlt_top : M.toSubmodule < ⊤ :=
        lt_of_le_of_ne le_top fun htop ↦ hMne (Subalgebra.toSubmodule_inj.mp htop)
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt_top
      rw [finrank_top] at h2; omega
    obtain ⟨A₁, hA₁ab, hA₁M, hA₁idealM, hA₁dim⟩ :=
      exists_isAbelian_ideal_of_subalgebra_codim_one hchar hA₀ab hA₀M.le (by omega)
    have hnull₁ := fittingNull_eq_top_of_codim_one_ideal_subalgebra hchar hα hbeta hM_codim
      hA₁ab hA₁M hA₁idealM hA₁dim
    let N : Ideal F L := nilradical F L
    let K : Subalgebra F L := A₁ ⊔ N.toSubalgebra
    have hnilK : RightLeibnizAlgebra.IsNilpotent F ↥K :=
      isNilpotent_sup_ideal_of_fittingNull_eq_top hA₁ab hnull₁ isNilpotent_nilradical
    have hA₁_lt_K : A₁.toSubmodule < K.toSubmodule := by
      refine lt_of_le_of_ne (Subalgebra.toSubmodule_le_toSubmodule.mpr le_sup_left) fun heq ↦ ?_
      have hNA₁ : N.toSubmodule ≤ A₁.toSubmodule :=
        le_trans (Subalgebra.toSubmodule_le_toSubmodule.mpr
          (le_sup_right : N.toSubalgebra ≤ K)) heq.symm.le
      have hA₁_cent : A₁.toSubmodule ≤ centraliser F N.toSubmodule := fun a ha n₀ hn₀ ↦
        ⟨Subalgebra.isAbelian_iff.mp hA₁ab a ha n₀ (hNA₁ hn₀),
          Subalgebra.isAbelian_iff.mp hA₁ab n₀ (hNA₁ hn₀) a ha⟩
      have hN_eq : N.toSubmodule = A₁.toSubmodule :=
        le_antisymm hNA₁ (le_trans hA₁_cent (centraliser_nilradical_le hsolv))
      have hNab : N.IsAbelian := Ideal.isAbelian_iff.mpr fun u hu v hv ↦
        Subalgebra.isAbelian_iff.mp hA₁ab u (hN_eq ▸ hu : u ∈ A₁.toSubmodule)
          v (hN_eq ▸ hv : v ∈ A₁.toSubmodule)
      have hNdim : Module.finrank F ↥N.toSubmodule = Module.finrank F ↥A₁.toSubmodule :=
        congrArg (fun S : Submodule F L ↦ Module.finrank F ↥S) hN_eq
      exact no_ab_codim2 ⟨N, hNab, by omega⟩
    have hK_ne_top : K.toSubmodule ≠ ⊤ := fun htop ↦ by
      have hsurj : Function.Surjective K.incl := fun z ↦
        ⟨⟨z, by rw [← Subalgebra.mem_toSubmodule, htop]; exact Submodule.mem_top⟩, rfl⟩
      obtain ⟨m, hm⟩ := hnilK
      have hnilL : RightLeibnizAlgebra.IsNilpotent F L :=
        ⟨m, by rw [← map_lowerCentralSeries_of_surjective hsurj m, hm, Submodule.map_bot]⟩
      exact hbeta (beta_eq_of_isNilpotent_of_alpha_codim_two hnilL hchar hα)
    have hK_codim : Module.finrank F ↥K.toSubmodule + 1 = Module.finrank F L := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hA₁_lt_K
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hK_ne_top)
      rw [finrank_top] at h2; omega
    have hA₁K_dim : Module.finrank F ↥A₁.toSubmodule + 1 = Module.finrank F ↥K.toSubmodule := by
      omega
    obtain ⟨A₂, hA₂ab, hA₂K, hA₂idealK, hA₂dim⟩ :=
      exists_isAbelian_ideal_of_subalgebra_codim_one hchar hA₁ab (le_sup_left : A₁ ≤ K)
        (hA₁K_dim : Module.finrank F ↥A₁.toSubmodule + 1 =
          Module.finrank F ↥(A₁ ⊔ N.toSubalgebra).toSubmodule)
    have hA₂K' : A₂.toSubmodule ≤ K.toSubmodule := hA₂K
    have hA₂dim' : Module.finrank F ↥A₂.toSubmodule + 1 = Module.finrank F ↥K.toSubmodule :=
      hA₂dim
    have hnull₂ := fittingNull_eq_top_of_codim_one_ideal_subalgebra hchar hα hbeta hK_codim
      hA₂ab hA₂K' hA₂idealK hA₂dim'
    obtain ⟨J_K, hJK⟩ := exists_ideal_of_codim_one_of_fittingNull_eq_top hsolv hα hbeta hK_codim
      hA₂ab hA₂K' hA₂dim' hnull₂
    have hJK_nil : J_K.IsNilpotent := by
      have hJK_sub_eq : J_K.toSubmodule = K.toSubmodule := by
        rw [← Ideal.toSubalgebra_toSubmodule, hJK]
      have hmap_lcs : ∀ m : ℕ, (idealLowerCentralSeries J_K m).toSubmodule =
          (RightLeibnizAlgebra.lowerCentralSeries F ↥K m).map K.incl.toLinearMap := fun m ↦ by
        induction m with
        | zero =>
          rw [idealLowerCentralSeries_zero, RightLeibnizAlgebra.lowerCentralSeries_zero, hJK_sub_eq]
          ext y; exact ⟨fun hy ↦ ⟨⟨y, hy⟩, trivial, rfl⟩, fun ⟨u, _, huy⟩ ↦ huy ▸ u.2⟩
        | succ m ihm =>
          rw [idealLowerCentralSeries_succ_toSubmodule, ihm,
            RightLeibnizAlgebra.lowerCentralSeries_succ, map_bracketSubmodule, hJK_sub_eq]
          congr 1; ext y; exact ⟨fun hy ↦ ⟨⟨y, hy⟩, trivial, rfl⟩, fun ⟨u, _, huy⟩ ↦ huy ▸ u.2⟩
      obtain ⟨m, hm⟩ := hnilK
      refine Ideal.isNilpotent_iff.mpr ⟨m, Ideal.toSubmodule_inj.mp ?_⟩
      rw [hmap_lcs m, hm, Submodule.map_bot, Ideal.bot_toSubmodule]
    have hNK_eq : N = J_K := by
      refine le_antisymm ?_ (le_nilradical_of_isNilpotent hJK_nil)
      rw [← Ideal.toSubalgebra_le_toSubalgebra, hJK]
      exact (le_sup_right : N.toSubalgebra ≤ K)
    have hJK_sub : K.toSubmodule = N.toSubmodule := by
      rw [hNK_eq, ← Ideal.toSubalgebra_toSubmodule, hJK]
    have hA₂N : A₂.toSubmodule ≤ N.toSubmodule := hJK_sub ▸ hA₂K'
    have hA₂idealN : ∀ m ∈ N, ∀ a ∈ A₂, ⁅m, a⁆ ∈ A₂ ∧ ⁅a, m⁆ ∈ A₂ := fun m hm a ha ↦
      hA₂idealK m (hJK_sub.symm ▸ hm : m ∈ K.toSubmodule) a ha
    have hA₂_codimN : Module.finrank F ↥A₂.toSubmodule + 1 = Module.finrank F ↥N.toSubmodule := by
      rw [← hJK_sub]; exact hA₂dim'
    have hN_codim : Module.finrank F ↥N.toSubmodule + 1 = Module.finrank F L := by
      rw [← hJK_sub]; exact hK_codim
    have hN_not_ab : ¬ N.IsAbelian := fun hNab ↦ no_ab_codim2 ⟨N, hNab, by omega⟩
    obtain ⟨e₀, _, _, hN_sup⟩ := sup_span_eq_of_codim_one hA₂N hA₂_codimN
    have hnot_inv_of_top : ∀ x : L, N.toSubmodule ⊔ (F ∙ x) = ⊤ →
        ¬ ∀ a ∈ A₂, ⁅x, a⁆ ∈ A₂ ∧ ⁅a, x⁆ ∈ A₂ := fun x hLx hinv ↦ by
      let B : Ideal F L :=
        { toSubmodule := A₂.toSubmodule
          lie_mem_left' := fun {a z} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hLx ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul]
            exact A₂.add_mem (hA₂idealN m hm a ha).2 (A₂.smul_mem r (hinv a ha).2)
          lie_mem_right' := fun {z a} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hLx ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie]
            exact A₂.add_mem (hA₂idealN m hm a ha).1 (A₂.smul_mem r (hinv a ha).1) }
      exact no_ab_codim2 ⟨B, hA₂ab,
        by change Module.finrank F L ≤ Module.finrank F ↥A₂.toSubmodule + 2; omega⟩
    have hstruct : ∀ x : L, N.toSubmodule ⊔ (F ∙ x) = ⊤ →
        ∃ e₁ ∈ N, ∃ e₂ ∈ A₂,
          A₂.toSubmodule ⊔ (F ∙ e₁) = N.toSubmodule ∧
          (e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆) ∧
          N.derived.toSubmodule ≤ (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ∧
          (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ≤ A₂.toSubmodule := fun x hLx ↦ by
      obtain ⟨e₁, e₂, _, he₁N, he₂A, he₁eq, _, hN₁, _, _, hder_le, hle_A⟩ :=
        codim2_structure hA₂ab hA₂idealN hN_sup (hnot_inv_of_top x hLx)
      exact ⟨e₁, he₁N, e₂, he₂A, hN₁, he₁eq, hder_le, hle_A⟩
    obtain ⟨x₀, _, _, hLx₀⟩ := sup_span_eq_of_codim_one (le_top : N.toSubmodule ≤ ⊤)
      (by rw [finrank_top]; exact hN_codim)
    obtain ⟨_, _, _, _, hZN_dim3⟩ := codim2_finrank_of_not_isAbelian hA₂ab hA₂idealN hLx₀ hN_sup
      (hnot_inv_of_top x₀ hLx₀) hN_not_ab
    have hZN_ab : (idealCenter N).IsAbelian := isAbelian_idealCenter N
    have hZN_le_beta := finrank_le_beta_of_isAbelian hZN_ab
    have hZN_eq_beta : Module.finrank F ↥(idealCenter N).toSubmodule = beta F L := by omega
    have hbeta3 : beta F L + 3 = Module.finrank F L := by omega
    have hker_le_ZN : leibnizKernel F L ≤ idealCenter N := by
      by_contra hnot_IZ
      have hIN : leibnizKernel F L ≤ N := leibnizKernel_le_of_codim_one hN_codim
      let B : Ideal F L := leibnizKernel F L ⊔ idealCenter N
      have hBab : B.IsAbelian := isAbelian_sup_idealCenter_of_leibnizKernel_le hIN
      have hlt : (idealCenter N).toSubmodule < B.toSubmodule :=
        lt_of_le_of_ne le_sup_right fun heq ↦
          hnot_IZ (Ideal.toSubmodule_le_toSubmodule.mp (heq ▸ le_sup_left))
      have hgt : Module.finrank F ↥(idealCenter N).toSubmodule <
          Module.finrank F ↥B.toSubmodule := Submodule.finrank_lt_finrank_of_lt hlt
      have hBle := finrank_le_beta_of_isAbelian hBab
      omega
    exact ⟨A₂, hA₂ab, hA₂N, hA₂idealN, hA₂_codimN, hN_codim, hstruct, hZN_ab, hZN_eq_beta,
      hbeta3, hker_le_ZN⟩

/-- Subtraction spelling of `solvcodim2_codim_two`: if `2 ≤ dim L` and `α(L) = dim L - 2` for a
finite-dimensional solvable right Leibniz algebra `L` over a field `F` with `(2 : F) ≠ 0`, then
`3 ≤ dim L` and one of the three structural alternatives holds with `β(L) = dim L - 2` in (i),
`β(L) ≤ dim L - 3` in (ii), and `β(L) = dim L - 3` in (iii). -/
theorem solvcodim2 [FiniteDimensional F L] (hsolv : IsSolvable F L)
    (hchar : (2 : F) ≠ 0) (hn : 2 ≤ Module.finrank F L)
    (hα : alpha F L = Module.finrank F L - 2) :
    3 ≤ Module.finrank F L ∧
    ((beta F L = Module.finrank F L - 2 ∧ beta F L + 2 = Module.finrank F L) ∨
     (∃ (A : Subalgebra F L) (L₁ : Submodule F L) (x y : L),
       IsCoatom A ∧ A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = Module.finrank F L - 2 ∧
       IsCompl L₁ A.toSubmodule ∧ L₁ = (F ∙ x) ⊔ (F ∙ y) ∧ Module.finrank F ↥L₁ = 2 ∧
       (¬ ∃ S : Subalgebra F L, S.toSubmodule = L₁ ∧ S.IsAbelian) ∧
       RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁ ∧
       (derivedIdeal F L).toSubmodule = L₁ ⊔ (F ∙ ⁅x, y⁆) ⊔ (leibnizKernel F L).toSubmodule ∧
       derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L ∧
       frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L ∧
       (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L).toSubmodule =
         (F ∙ ⁅x, y⁆) ⊔ (leibnizKernel F L).toSubmodule ∧
       IsChiefFactor (derivedIdeal F L) (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L) ∧
       beta F L ≤ Module.finrank F L - 3 ∧ beta F L + 3 ≤ Module.finrank F L) ∨
     (∃ A : Subalgebra F L,
       A.IsAbelian ∧ A.toSubmodule ≤ (nilradical F L).toSubmodule ∧
       (∀ m ∈ nilradical F L, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A) ∧
       Module.finrank F ↥A.toSubmodule = Module.finrank F L - 2 ∧
       Module.finrank F ↥(nilradical F L).toSubmodule = Module.finrank F L - 1 ∧
       (∀ x : L, (nilradical F L).toSubmodule ⊔ (F ∙ x) = ⊤ →
         ∃ e₁ ∈ nilradical F L, ∃ e₂ ∈ A,
           A.toSubmodule ⊔ (F ∙ e₁) = (nilradical F L).toSubmodule ∧
           (e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆) ∧
           (nilradical F L).derived.toSubmodule ≤ (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ∧
           (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ≤ A.toSubmodule) ∧
       (idealCenter (nilradical F L)).IsAbelian ∧
       Module.finrank F ↥(idealCenter (nilradical F L)).toSubmodule = beta F L ∧
       beta F L = Module.finrank F L - 3 ∧ beta F L + 3 = Module.finrank F L ∧
       leibnizKernel F L ≤ idealCenter (nilradical F L))) := by
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have h1 : 1 ≤ alpha F L := one_le_alpha_of_nontrivial
  have hn3 : 3 ≤ Module.finrank F L := by omega
  refine ⟨hn3, ?_⟩
  rcases solvcodim2_codim_two hsolv hchar (by omega) with h1' | h2' | h3'
  · exact Or.inl ⟨by omega, h1'⟩
  · obtain ⟨A, L₁, x, y, hmax, hA, hAdim, hcomp, hspan, hL₁dim, hnab, hbr, hder, hfrat1, hfrat2,
      hd2, hchief, hb3⟩ := h2'
    exact Or.inr (Or.inl ⟨A, L₁, x, y, hmax, hA, by omega, hcomp, hspan, hL₁dim, hnab, hbr,
      hder, hfrat1, hfrat2, hd2, hchief, by omega, hb3⟩)
  · obtain ⟨A, hA, hAN, hidN, hAdim, hNdim, hst, hZAb, hZdim, hb3, hker⟩ := h3'
    exact Or.inr (Or.inr ⟨A, hA, hAN, hidN, by omega, by omega, hst, hZAb, hZdim, by omega, hb3,
      hker⟩)

/-- Any right Leibniz algebra satisfying the branch-(ii) structural hypotheses of
`solvcodim2_codim_two` over a field `F` with `(2 : F) ≠ 0` satisfies `⁅z, z⁆ = 0` for every
`z : L` (hence is a Lie algebra). -/
theorem lie_self_eq_zero_of_solvcodim2_branch_two (hchar : (2 : F) ≠ 0)
    {A : Subalgebra F L} {L₁ : Submodule F L} (hA : A.IsAbelian)
    (hcomp : IsCompl L₁ A.toSubmodule)
    (hbr : RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁)
    (hJ_frat : derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L)
    (hfrat_Z : frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L) :
    ∀ z : L, ⁅z, z⁆ = 0 :=
  lie_self_eq_zero_of_type_two hchar hA hcomp hbr
    (le_trans (le_of_eq (hJ_frat.trans hfrat_Z)) inf_le_left)

/-- Any right Leibniz algebra satisfying the branch-(ii) structural hypotheses of
`solvcodim2_codim_two` over a field `F` with `(2 : F) ≠ 0` has trivial Leibniz kernel
`leibnizKernel F L = ⊥`. -/
theorem leibnizKernel_eq_bot_of_solvcodim2_branch_two (hchar : (2 : F) ≠ 0)
    {A : Subalgebra F L} {L₁ : Submodule F L} (hA : A.IsAbelian)
    (hcomp : IsCompl L₁ A.toSubmodule)
    (hbr : RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁)
    (hJ_frat : derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L = frattiniIdeal F L)
    (hfrat_Z : frattiniIdeal F L = centerIdeal F L ⊓ derivedIdeal F L) :
    leibnizKernel F L = ⊥ :=
  leibnizKernel_eq_bot_of_type_two hchar hA hcomp hbr
    (le_trans (le_of_eq (hJ_frat.trans hfrat_Z)) inf_le_left)

/-- Over a field of characteristic different from `2`, every finite-dimensional supersolvable right
Leibniz algebra satisfying `α(L) + 2 = dim L` also satisfies `β(L) + 2 = dim L`. -/
theorem beta_eq_of_isSupersolvable_of_alpha_codim_two (hsup : IsSupersolvable F L)
    (hchar : (2 : F) ≠ 0) (hα : alpha F L + 2 = Module.finrank F L) :
    beta F L + 2 = Module.finrank F L := by
  let hfd := hsup.finiteDimensional
  rcases solvcodim2_codim_two hsup.isSolvable hchar hα with h1 | h2 | h3
  · exact h1
  · exfalso
    obtain ⟨A, L₁, x, y, hmax, hA, hAdim, hcomp, _, hL₁dim, _, _, hder, hJ_frat, _, hd2, hchief,
      _⟩ := h2
    let J : Ideal F L := derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L
    have hJA : J.toSubmodule ≤ A.toSubmodule := by
      change (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L).toSubmodule ≤ A.toSubmodule
      rw [hJ_frat]
      exact frattiniIdeal_le_of_isCoatom hmax
    have hder_sup : (derivedIdeal F L).toSubmodule = L₁ ⊔ J.toSubmodule := by
      change _ = L₁ ⊔ (derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L).toSubmodule
      rw [hd2, ← sup_assoc, hder]
    have hdisj : L₁ ⊓ J.toSubmodule = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf_left L₁ hJA) hcomp.disjoint.eq_bot.le)
    have hder_dim : Module.finrank F ↥(derivedIdeal F L).toSubmodule =
        Module.finrank F ↥J.toSubmodule + 2 := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq L₁ J.toSubmodule
      rw [← hder_sup, hdisj, finrank_bot, add_zero, hL₁dim] at hd
      omega
    obtain ⟨C, hJC, hCder, hCdim⟩ := hsup.exists_ideal_finrank_eq_succ hchief.1
    rcases hchief.2 C hJC.le hCder with rfl | rfl
    · have := Submodule.finrank_lt_finrank_of_lt (Ideal.toSubmodule_lt_toSubmodule.mpr hJC)
      omega
    · have : Module.finrank F ↥(derivedIdeal F L).toSubmodule =
          Module.finrank F ↥J.toSubmodule + 1 := hCdim
      omega
  · exfalso
    obtain ⟨A, hA, hAN, hidN, hAdim, hNdim, _, _, hZdim, hb3, hker⟩ := h3
    let N : Ideal F L := nilradical F L
    have hAdim' : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥N.toSubmodule := hAdim
    have hNdim' : Module.finrank F ↥N.toSubmodule + 1 = Module.finrank F L := hNdim
    have hZdim' : Module.finrank F ↥(idealCenter N).toSubmodule = beta F L := hZdim
    have hN_not_ab : ¬ N.IsAbelian := fun hNab ↦ by
      have hle := finrank_le_beta_of_isAbelian hNab; omega
    have hZN_lt_N : idealCenter N < N := by
      refine lt_of_le_of_ne (idealCenter_le N) fun heq ↦ ?_
      have hd := congrArg (fun K : Ideal F L ↦ Module.finrank F ↥K.toSubmodule) heq
      change Module.finrank F ↥(idealCenter N).toSubmodule = Module.finrank F ↥N.toSubmodule at hd
      omega
    obtain ⟨C, hZC, hCN, hCdim⟩ := hsup.exists_ideal_finrank_eq_succ hZN_lt_N
    obtain ⟨e₀, _, _, hN_sup⟩ := sup_span_eq_of_codim_one hAN hAdim'
    obtain ⟨x₀, _, _, hLx₀⟩ := sup_span_eq_of_codim_one (le_top : N.toSubmodule ≤ ⊤)
      (by rw [finrank_top]; exact hNdim')
    have hnot_inv : ¬ ∀ a ∈ A, ⁅x₀, a⁆ ∈ A ∧ ⁅a, x₀⁆ ∈ A := fun hinv ↦ by
      let B : Ideal F L :=
        { toSubmodule := A.toSubmodule
          lie_mem_left' := fun {a z} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hLx₀ ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul]
            exact A.add_mem (hidN m hm a ha).2 (A.smul_mem r (hinv a ha).2)
          lie_mem_right' := fun {z a} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hLx₀ ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie]
            exact A.add_mem (hidN m hm a ha).1 (A.smul_mem r (hinv a ha).1) }
      have hle := finrank_le_beta_of_isAbelian (B := B) hA
      change Module.finrank F ↥A.toSubmodule ≤ beta F L at hle
      omega
    have hCab := isAbelian_of_idealCenter_lt_of_codim2 hchar hA hidN hLx₀ hN_sup hnot_inv
      hN_not_ab hker hZC hCN hCdim
    have hCle := finrank_le_beta_of_isAbelian hCab
    omega

/-- Subtraction spelling of `beta_eq_of_isSupersolvable_of_alpha_codim_two`: if `2 ≤ dim L` and
`α(L) = dim L - 2` for a finite-dimensional supersolvable right Leibniz algebra `L` over a field
`F` with `(2 : F) ≠ 0`, then `β(L) = dim L - 2`. -/
theorem supsolvcodim2 (hsup : IsSupersolvable F L) (hchar : (2 : F) ≠ 0)
    (hn : 2 ≤ Module.finrank F L) (hα : alpha F L = Module.finrank F L - 2) :
    beta F L = Module.finrank F L - 2 := by
  let hfd := hsup.finiteDimensional
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have h1 : 1 ≤ alpha F L := one_le_alpha_of_nontrivial
  have hbeta := beta_eq_of_isSupersolvable_of_alpha_codim_two hsup hchar (by omega)
  omega

end SolvableCodimTwo

end Papers.arxiv_2105_06797
