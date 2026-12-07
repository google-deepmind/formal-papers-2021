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
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codimension-Two Nilradical Structure, Right Centralisers, Type-(ii) Lie Property, and Examples

Foundational structural lemmas for Section 3 of Ceballos and Towers (`arXiv:2105.06797v1`) on
abelian subalgebras of codimension two in right Leibniz algebras, together with the Lie-algebra
reduction for type-(ii) algebras and the 4- and 5-dimensional solvable benchmark examples over the
real numbers, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_06797.subalgebraCenter`, `Papers.arxiv_2105_06797.idealCenter`,
  `Papers.arxiv_2105_06797.codim2_structure`,
  `Papers.arxiv_2105_06797.codim2_finrank_of_not_isAbelian`,
  `Papers.arxiv_2105_06797.lie_add_swap_eq_zero_of_leibnizKernel_le_idealCenter`.
- `Papers.arxiv_2105_06797.centraliserIdeal_nilradical_le`,
  `Papers.arxiv_2105_06797.rightCentraliserIdeal`,
  `Papers.arxiv_2105_06797.finrank_le_rightCentraliser_add_one`.
- `Papers.arxiv_2105_06797.core_codim_one_of_codim_one_of_isSolvable`.
- `Papers.arxiv_2105_06797.lie_self_eq_zero_of_type_two`,
  `Papers.arxiv_2105_06797.leibnizKernel_eq_bot_of_type_two`.
- `Papers.arxiv_2105_06797.Example31`, `Papers.arxiv_2105_06797.Example32`.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 3:
  Lemma 3.1 (``, lines 171--208), skew-symmetry step in Proposition 3.2 and
  Corollary 3.6 (lines 215--219, 314), Lemma 3.3 (``, lines 233--236), Lemma 3.4
  (``, lines 238--244), cited codimension-one core step (`[Theorem 3.2]{qa}`,
  line 297), Proposition 3.7 (lines 325--345), Example 3.1 (lines 350--355), and Example 3.2
  (lines 357--361).

## Formalization Notes

- Section 3, Example 3.1 (`arXiv:2105.06797v1`, `main.tex` line 354): writes
  `I = L^{(2)} = Z(L) = φ(L) = F e_4` for a Lie algebra (`[x, x] = 0`), whereas its Leibniz kernel
  satisfies `I = 0` (`Example31.leibnizKernel_eq_bot`) and `L^{(2)} + I = F e_4`.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

private theorem finrank_span_singleton_le_one {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] (v : V) : Module.finrank F ↥(F ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton hv]

private theorem exists_eq_span_singleton_of_finrank_eq_one {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {J : Submodule F V}
    (hdim : Module.finrank F ↥J = 1) : ∃ j₀ ∈ J, J = F ∙ j₀ := by
  let b := Module.finBasisOfFinrankEq F ↥J hdim
  refine ⟨(b 0).1, (b 0).2, le_antisymm (fun x hx ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (b 0).2)⟩
  have hrepr := b.sum_repr ⟨x, hx⟩; rw [Fintype.sum_unique] at hrepr
  exact Submodule.mem_span_singleton.mpr ⟨b.repr ⟨x, hx⟩ 0, congrArg Subtype.val hrepr⟩

/-! ### 1. Centers of subalgebras and ideals, and the codimension-two ideal lemma -/

section SubalgebraAndIdealCenter
variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The center `Z(M) = {z ∈ M | ∀ m ∈ M, ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0}` of a right Leibniz subalgebra
`M`, realized as an `R`-submodule of the ambient algebra `L`. -/
@[expose] def subalgebraCenter (M : Subalgebra R L) : Submodule R L where
  carrier := {z : L | z ∈ M ∧ ∀ m ∈ M, ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0}
  zero_mem' := ⟨zero_mem M, fun m _ ↦ ⟨RightLeibnizRing.zero_lie m, RightLeibnizRing.lie_zero m⟩⟩
  add_mem' := by
    intro a b ha hb; refine ⟨add_mem ha.1 hb.1, fun m hm ↦ ⟨?_, ?_⟩⟩
    · rw [RightLeibnizRing.add_lie, (ha.2 m hm).1, (hb.2 m hm).1, add_zero]
    · rw [RightLeibnizRing.lie_add, (ha.2 m hm).2, (hb.2 m hm).2, add_zero]
  smul_mem' := by
    intro r z hz; refine ⟨SMulMemClass.smul_mem r hz.1, fun m hm ↦ ⟨?_, ?_⟩⟩
    · rw [RightLeibnizAlgebra.smul_lie, (hz.2 m hm).1, smul_zero]
    · rw [RightLeibnizAlgebra.lie_smul, (hz.2 m hm).2, smul_zero]

theorem subalgebraCenter_def (M : Subalgebra R L) :
    (subalgebraCenter M : Set L) = {z : L | z ∈ M ∧ ∀ m ∈ M, ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0} := rfl
@[grind =] theorem mem_subalgebraCenter_iff {M : Subalgebra R L} {z : L} :
    z ∈ subalgebraCenter M ↔ z ∈ M ∧ ∀ m ∈ M, ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0 := Iff.rfl
theorem subalgebraCenter_le (M : Subalgebra R L) : subalgebraCenter M ≤ M.toSubmodule :=
  fun _ hz ↦ hz.1
theorem subalgebraCenter_eq_inf_centraliser (M : Subalgebra R L) :
    subalgebraCenter M = M.toSubmodule ⊓ centraliser R M.toSubmodule := rfl

theorem subalgebraCenter_eq_map_center (M : Subalgebra R L) :
    subalgebraCenter M = (RightLeibnizAlgebra.center R ↥M).map M.incl.toLinearMap := by
  ext z; simp only [mem_subalgebraCenter_iff, Submodule.mem_map, Subalgebra.toLinearMap_incl,
    RightLeibnizAlgebra.mem_center_iff]
  refine ⟨fun ⟨hzM, hz⟩ ↦ ⟨⟨z, hzM⟩, ⟨fun ⟨m, hm⟩ ↦ Subtype.ext (hz m hm).1,
    fun ⟨m, hm⟩ ↦ Subtype.ext (hz m hm).2⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z, hzM⟩, ⟨h1, h2⟩, rfl⟩
  exact ⟨hzM, fun m hm ↦ ⟨congrArg Subtype.val (h1 ⟨m, hm⟩), congrArg Subtype.val (h2 ⟨m, hm⟩)⟩⟩

/-- When `M` is a two-sided ideal of `L`, its center `Z(M)` is itself a two-sided ideal of `L`. -/
@[expose] def idealCenter (M : Ideal R L) : Ideal R L where
  toSubmodule := subalgebraCenter M.toSubalgebra
  lie_mem_left' := by intro _ _ hz; exact (M ⊓ centraliserIdeal M).lie_mem_left hz
  lie_mem_right' := by intro _ _ hz; exact (M ⊓ centraliserIdeal M).lie_mem_right hz

@[simp] theorem idealCenter_toSubmodule (M : Ideal R L) :
    (idealCenter M).toSubmodule = subalgebraCenter M.toSubalgebra := rfl
@[grind =] theorem mem_idealCenter_iff {M : Ideal R L} {z : L} :
    z ∈ idealCenter M ↔ z ∈ M ∧ ∀ m ∈ M, ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0 := Iff.rfl
theorem idealCenter_eq_inf_centraliserIdeal (M : Ideal R L) :
    idealCenter M = M ⊓ centraliserIdeal M := rfl
theorem idealCenter_le (M : Ideal R L) : idealCenter M ≤ M := fun _ hz ↦ (hz.1 : _ ∈ M)

/-- The center `idealCenter M` of any ideal `M` is an abelian ideal of `L`. -/
theorem isAbelian_idealCenter (M : Ideal R L) : (idealCenter M).IsAbelian :=
  Ideal.isAbelian_iff.mpr fun _ hx y hy ↦ (hx.2 y (hy.1 : y ∈ M)).1

/-- Pushing an ideal `K` of `↥M` forward into `L` yields a subalgebra of `L` contained in `M` that
is closed under left and right brackets with all elements of `M`. -/
theorem Subalgebra.map_incl_lie_mem_of_ideal {M : Subalgebra R L} (K : Ideal R ↥M) :
    (K.toSubalgebra.map M.incl).toSubmodule ≤ M.toSubmodule ∧
      ∀ m ∈ M, ∀ a ∈ K.toSubalgebra.map M.incl,
        ⁅m, a⁆ ∈ K.toSubalgebra.map M.incl ∧ ⁅a, m⁆ ∈ K.toSubalgebra.map M.incl := by
  refine ⟨fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2, fun m hm a ha ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := (Subalgebra.mem_map M.incl K.toSubalgebra).mp ha
  exact ⟨(Subalgebra.mem_map M.incl K.toSubalgebra).mpr ⟨⁅⟨m, hm⟩, u⁆, K.lie_mem_right hu, rfl⟩,
    (Subalgebra.mem_map M.incl K.toSubalgebra).mpr ⟨⁅u, ⟨m, hm⟩⁆, K.lie_mem_left hu, rfl⟩⟩
end SubalgebraAndIdealCenter

section CodimTwoLemma
variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

private theorem sup_span_singleton_eq_of_mem_of_notMem {U W : Submodule F L} {e₀ e₁ : L}
    (hUW : U ⊔ (F ∙ e₀) = W) (he₁W : e₁ ∈ W) (he₁U : e₁ ∉ U) : U ⊔ (F ∙ e₁) = W := by
  refine le_antisymm (sup_le (hUW ▸ le_sup_left)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁W)) ?_
  rw [← hUW]; refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  rw [← hUW, Submodule.mem_sup] at he₁W; obtain ⟨u, hu, v, hv, huv⟩ := he₁W
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, add_zero] at huv; exact absurd (huv ▸ hu) he₁U
  · have h2 := congrArg (c⁻¹ • ·) (eq_sub_of_add_eq' huv)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2; rw [h2]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self e₁)))
      (Submodule.mem_sup_left (U.smul_mem c⁻¹ hu))

private theorem disjoint_span_singleton_of_notMem {U : Submodule F L} {e : L} (he : e ∉ U) :
    Disjoint U (F ∙ e) := by
  rw [disjoint_iff, eq_bot_iff]; intro v ⟨hvU, hve⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hve
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hinv := U.smul_mem c⁻¹ hvU
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv; exact absurd hinv he

private theorem exists_add_smul_of_sup_span_singleton {U W : Submodule F L} {e m : L}
    (hUW : U ⊔ (F ∙ e) = W) (hm : m ∈ W) : ∃ u ∈ U, ∃ c : F, u + c • e = m := by
  rw [← hUW, Submodule.mem_sup] at hm; obtain ⟨u, hu, v, hv, rfl⟩ := hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; exact ⟨u, hu, c, rfl⟩

private theorem exists_smul_lie_of_mem {M : Ideal F L} {A : Subalgebra F L} {e₁ m : L}
    (hA : A.IsAbelian) (hM₁ : A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule) (hm : m ∈ M) :
    ∃ c : F, (∀ b ∈ A, ⁅m, b⁆ = c • ⁅e₁, b⁆) ∧ (∀ b ∈ A, ⁅b, m⁆ = c • ⁅b, e₁⁆) := by
  obtain ⟨a₀, ha₀, c, rfl⟩ := exists_add_smul_of_sup_span_singleton hM₁ hm
  refine ⟨c, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [RightLeibnizRing.add_lie, Subalgebra.isAbelian_iff.mp hA a₀ ha₀ b hb, zero_add,
      RightLeibnizAlgebra.smul_lie]
  · rw [RightLeibnizRing.lie_add, Subalgebra.isAbelian_iff.mp hA b hb a₀ ha₀, zero_add,
      RightLeibnizAlgebra.lie_smul]

private theorem finrank_add_one_of_sup_span_singleton [FiniteDimensional F L]
    {U W : Submodule F L} {e : L} (hUW : U ⊔ (F ∙ e) = W) (he : e ∉ U) :
    Module.finrank F ↥U + 1 = Module.finrank F ↥W := by
  have he0 : e ≠ 0 := fun h0 ↦ he (h0 ▸ U.zero_mem)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ e)
  rw [hUW, (disjoint_span_singleton_of_notMem he).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton he0] at hsup; exact hsup.symm

private theorem lie_self_mem_of_sup_span_singleton {M : Ideal F L} {A : Subalgebra F L} {e₁ : L}
    (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hM₁ : A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule) (he₁A : e₁ ∉ A) : ⁅e₁, e₁⁆ ∈ A := by
  have he₁M : e₁ ∈ M.toSubmodule :=
    hM₁ ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₁)
  obtain ⟨a₀, ha₀, c, ha₀c⟩ :=
    exists_add_smul_of_sup_span_singleton hM₁ (M.lie_mem_left he₁M : ⁅e₁, e₁⁆ ∈ M.toSubmodule)
  have h0 : ⁅e₁, ⁅e₁, e₁⁆⁆ = 0 := RightLeibnizRing.lie_lie_self e₁ e₁
  rw [← ha₀c, RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul, ← ha₀c, smul_add,
    smul_smul] at h0
  rcases eq_or_ne c 0 with rfl | hc
  · simpa [← ha₀c] using ha₀
  · have hcc : c * c ≠ 0 := mul_ne_zero hc hc
    have hmem := add_mem (hAidealM e₁ he₁M a₀ ha₀).1 (SMulMemClass.smul_mem c ha₀)
    have hneg : (c * c) • e₁ = -(⁅e₁, a₀⁆ + c • a₀) :=
      eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h0)
    have hinv := SMulMemClass.smul_mem (c * c)⁻¹ (hneg ▸ neg_mem hmem)
    rw [smul_smul, inv_mul_cancel₀ hcc, one_smul] at hinv; exact absurd hinv he₁A

private theorem comap_sup_span_eq {M : Ideal F L} {A : Subalgebra F L} {e₁ e₂ : L}
    (f : L →ₗ[F] L) (hfe₂ : f e₂ = e₁) (hfA : ∀ a ∈ A, f a ∈ M) (he₂A : e₂ ∈ A)
    (hM₁ : A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule) :
    (A.toSubmodule ⊓ A.toSubmodule.comap f) ⊔ (F ∙ e₂) = A.toSubmodule := by
  refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr he₂A))
    fun a ha ↦ ?_
  obtain ⟨a₁, ha₁, c, ha₁c⟩ := exists_add_smul_of_sup_span_singleton hM₁ (hfA a ha)
  have hbA : a - c • e₂ ∈ A := sub_mem ha (SMulMemClass.smul_mem c he₂A)
  have hbX : f (a - c • e₂) ∈ A :=
    (by rw [map_sub, map_smul, hfe₂, ← ha₁c]; abel : f (a - c • e₂) = a₁) ▸ ha₁
  rw [(sub_add_cancel a (c • e₂)).symm]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hbA, hbX⟩)
    (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e₂)))

private theorem derived_le_and_le_subalgebra_aux {M : Ideal F L} {A : Subalgebra F L} {e₁ e₂ : L}
    (hA : A.IsAbelian) (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (he₁M : e₁ ∈ M) (he₂A : e₂ ∈ A) (he₁A : e₁ ∉ A)
    (hM₁ : A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule)
    (hr : ∀ a ∈ A, ⁅e₁, a⁆ ∈ F ∙ ⁅e₁, e₂⁆) (hl : ∀ a ∈ A, ⁅a, e₁⁆ ∈ F ∙ ⁅e₁, e₂⁆) :
    M.derived.toSubmodule ≤ (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ∧
      (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ≤ A.toSubmodule := by
  refine ⟨?_, sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hAidealM e₁ he₁M e₂ he₂A).1)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (lie_self_mem_of_sup_span_singleton hAidealM hM₁ he₁A))⟩
  rw [Ideal.derived_toSubmodule, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro m₁ hm₁ m₂ hm₂
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := exists_add_smul_of_sup_span_singleton hM₁ hm₁
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := exists_add_smul_of_sup_span_singleton hM₁ hm₂
  rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
    Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂, zero_add, RightLeibnizAlgebra.lie_smul,
    RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c₂ (hl a₁ ha₁)))
    (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c₁ (hr a₂ ha₂)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ c₁
        (Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self _)))))

private theorem mem_idealCenter_of_lie_e1_eq_zero {M : Ideal F L} {A : Subalgebra F L} {e₁ b : L}
    (hA : A.IsAbelian) (hM₁ : A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule) (hbA : b ∈ A)
    (hbl : ⁅b, e₁⁆ = 0) (hbr : ⁅e₁, b⁆ = 0) : b ∈ idealCenter M := by
  refine ⟨(hM₁ ▸ Submodule.mem_sup_left hbA : b ∈ M.toSubmodule), fun m hm ↦ ?_⟩
  obtain ⟨c, hmr, hml⟩ := exists_smul_lie_of_mem hA hM₁ hm
  rw [hml b hbA, hmr b hbA, hbl, hbr, smul_zero]; exact ⟨rfl, rfl⟩

/-- Structure theorem for an ideal `M = A + F e₀` containing a codimension-one abelian ideal `A` of
`M` that is not invariant under `x`: the center `Z(M)` has codimension at most `1` in `A`, and
there exist `e₁ ∈ M \ A` and `e₂ ∈ A` with `e₁ = ⁅x, e₂⁆` or `e₁ = ⁅e₂, x⁆`, `M = A + F e₁`, and
`M^2 ≤ F ⁅e₁, e₂⁆ + F ⁅e₁, e₁⁆ ≤ A`. -/
theorem codim2_structure {M : Ideal F L} {A : Subalgebra F L} {e₀ x : L}
    (hA : A.IsAbelian) (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hM : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule)
    (hnot : ¬ ∀ a ∈ A, ⁅x, a⁆ ∈ A ∧ ⁅a, x⁆ ∈ A) :
    ∃ (e₁ e₂ : L) (B : Submodule F L),
      e₁ ∈ M ∧ e₂ ∈ A ∧ (e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆) ∧ e₁ ∉ A ∧
      A.toSubmodule ⊔ (F ∙ e₁) = M.toSubmodule ∧
      B ≤ A.toSubmodule ⊓ (idealCenter M).toSubmodule ∧ B ⊔ (F ∙ e₂) = A.toSubmodule ∧
      M.derived.toSubmodule ≤ (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ∧
      (F ∙ ⁅e₁, e₂⁆) ⊔ (F ∙ ⁅e₁, e₁⁆) ≤ A.toSubmodule := by
  have hAM : A.toSubmodule ≤ M.toSubmodule := hM ▸ le_sup_left
  push Not at hnot; obtain ⟨e₂, he₂A, hcases⟩ := hnot
  have he₂M : e₂ ∈ M := hAM he₂A
  rcases (by tauto : ⁅x, e₂⁆ ∉ A ∨ ⁅e₂, x⁆ ∉ A) with hx_not | hx_not
  · let e₁ : L := ⁅x, e₂⁆
    have he₁M : e₁ ∈ M := M.lie_mem_right he₂M
    have hM₁ := sup_span_singleton_eq_of_mem_of_notMem hM he₁M hx_not
    let leftX : L →ₗ[F] L := ⟨⟨fun a ↦ ⁅x, a⁆, fun a b ↦ RightLeibnizRing.lie_add x a b⟩,
      fun r a ↦ RightLeibnizAlgebra.lie_smul r x a⟩
    let B : Submodule F L := A.toSubmodule ⊓ A.toSubmodule.comap leftX
    have hBe₂ := comap_sup_span_eq leftX rfl (fun _ ha ↦ M.lie_mem_right (hAM ha)) he₂A hM₁
    have he₁_right : ∀ a ∈ A, ⁅e₁, a⁆ ∈ F ∙ ⁅e₁, e₂⁆ := fun a ha ↦ by
      obtain ⟨c, hmr, _⟩ := exists_smul_lie_of_mem hA hM₁ (M.lie_mem_right (hAM ha) : ⁅x, a⁆ ∈ M)
      have hcalc : ⁅e₁, a⁆ = c • ⁅e₁, e₂⁆ := by
        change ⁅⁅x, e₂⁆, a⁆ = c • ⁅e₁, e₂⁆
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A a ha,
          RightLeibnizRing.lie_zero, add_zero, hmr e₂ he₂A]
      exact hcalc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have he₁_left : ∀ a ∈ A, ⁅a, e₁⁆ ∈ F ∙ ⁅e₁, e₂⁆ := fun a ha ↦ by
      obtain ⟨d, hmr, _⟩ := exists_smul_lie_of_mem hA hM₁ (M.lie_mem_left (hAM ha) : ⁅a, x⁆ ∈ M)
      have hcalc : ⁅a, e₁⁆ = d • ⁅e₁, e₂⁆ := by
        change ⁅a, ⁅x, e₂⁆⁆ = d • ⁅e₁, e₂⁆
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA a ha e₂ he₂A,
          RightLeibnizRing.zero_lie, sub_zero, hmr e₂ he₂A]
      exact hcalc ▸ Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
    have hB_center : B ≤ A.toSubmodule ⊓ (idealCenter M).toSubmodule := by
      intro b ⟨hbA, hbX⟩; change ⁅x, b⁆ ∈ A at hbX
      have hbe₁_right : ⁅e₁, b⁆ = 0 := by
        change ⁅⁅x, e₂⁆, b⁆ = 0
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A b hbA,
          RightLeibnizRing.lie_zero, add_zero, Subalgebra.isAbelian_iff.mp hA ⁅x, b⁆ hbX e₂ he₂A]
      obtain ⟨β₂, hβ₂r, hβ₂l⟩ := exists_smul_lie_of_mem hA hM₁ (M.lie_mem_left he₂M : ⁅e₂, x⁆ ∈ M)
      obtain ⟨βb, hβbr, hβbl⟩ :=
        exists_smul_lie_of_mem hA hM₁ (M.lie_mem_left (hAM hbA) : ⁅b, x⁆ ∈ M)
      have hbe₁_val : ⁅b, e₁⁆ = βb • ⁅e₁, e₂⁆ := by
        change ⁅b, ⁅x, e₂⁆⁆ = βb • ⁅e₁, e₂⁆
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA b hbA e₂ he₂A,
          RightLeibnizRing.zero_lie, sub_zero, hβbr e₂ he₂A]
      have hswap₂ : (1 + β₂) • ⁅b, e₁⁆ = 0 := by
        have hk := RightLeibnizRing.lie_lie_add_swap b x e₂; change ⁅b, e₁ + ⁅e₂, x⁆⁆ = 0 at hk
        rw [RightLeibnizRing.lie_add, hβ₂l b hbA] at hk; rw [add_smul, one_smul]; exact hk
      have hbe₁_left : ⁅b, e₁⁆ = 0 := by
        rcases eq_or_ne (1 + β₂) 0 with hβ₂0 | hβ₂ne
        · have he₂e₁ : ⁅e₂, e₁⁆ = -⁅e₁, e₂⁆ := by
            change ⁅e₂, ⁅x, e₂⁆⁆ = -⁅e₁, e₂⁆
            rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A e₂ he₂A,
              RightLeibnizRing.zero_lie, sub_zero, hβ₂r e₂ he₂A,
              eq_neg_of_add_eq_zero_right hβ₂0, neg_one_smul]
          have hswapb := RightLeibnizRing.lie_lie_add_swap e₂ x b
          rw [RightLeibnizRing.lie_add, Subalgebra.isAbelian_iff.mp hA e₂ he₂A ⁅x, b⁆ hbX,
            zero_add, hβbl e₂ he₂A, he₂e₁, smul_neg, neg_eq_zero] at hswapb
          rw [hbe₁_val, hswapb]
        · simpa [smul_smul, inv_mul_cancel₀ hβ₂ne] using congrArg ((1 + β₂)⁻¹ • ·) hswap₂
      exact ⟨hbA, mem_idealCenter_of_lie_e1_eq_zero hA hM₁ hbA hbe₁_left hbe₁_right⟩
    obtain ⟨hder, hspan_le_A⟩ :=
      derived_le_and_le_subalgebra_aux hA hAidealM he₁M he₂A hx_not hM₁ he₁_right he₁_left
    exact ⟨e₁, e₂, B, he₁M, he₂A, Or.inl rfl, hx_not, hM₁, hB_center, hBe₂, hder, hspan_le_A⟩
  · let e₁ : L := ⁅e₂, x⁆
    have he₁M : e₁ ∈ M := M.lie_mem_left he₂M
    have hM₁ := sup_span_singleton_eq_of_mem_of_notMem hM he₁M hx_not
    let B : Submodule F L :=
      A.toSubmodule ⊓ A.toSubmodule.comap (RightLeibnizAlgebra.rightMul F L x)
    have hBe₂ := comap_sup_span_eq (RightLeibnizAlgebra.rightMul F L x) rfl
      (fun _ ha ↦ M.lie_mem_left (hAM ha)) he₂A hM₁
    have he₂e₁ : ⁅e₂, e₁⁆ = -⁅e₁, e₂⁆ := by
      change ⁅e₂, ⁅e₂, x⁆⁆ = -⁅e₁, e₂⁆
      rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A e₂ he₂A,
        RightLeibnizRing.zero_lie, zero_sub]
    have he₁_right : ∀ a ∈ A, ⁅e₁, a⁆ ∈ F ∙ ⁅e₁, e₂⁆ := fun a ha ↦ by
      obtain ⟨c, _, hml⟩ := exists_smul_lie_of_mem hA hM₁ (M.lie_mem_right (hAM ha) : ⁅x, a⁆ ∈ M)
      have hcalc : ⁅e₁, a⁆ = (-c) • ⁅e₁, e₂⁆ := by
        change ⁅⁅e₂, x⁆, a⁆ = (-c) • ⁅e₁, e₂⁆
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A a ha,
          RightLeibnizRing.zero_lie, zero_add, hml e₂ he₂A, he₂e₁, smul_neg, neg_smul]
      exact hcalc ▸ Submodule.smul_mem _ (-c) (Submodule.mem_span_singleton_self _)
    have he₁_left : ∀ a ∈ A, ⁅a, e₁⁆ ∈ F ∙ ⁅e₁, e₂⁆ := fun a ha ↦ by
      obtain ⟨d, hmr, _⟩ := exists_smul_lie_of_mem hA hM₁ (M.lie_mem_left (hAM ha) : ⁅a, x⁆ ∈ M)
      have hcalc : ⁅a, e₁⁆ = (-d) • ⁅e₁, e₂⁆ := by
        change ⁅a, ⁅e₂, x⁆⁆ = (-d) • ⁅e₁, e₂⁆
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA a ha e₂ he₂A,
          RightLeibnizRing.zero_lie, zero_sub, hmr e₂ he₂A, neg_smul]
      exact hcalc ▸ Submodule.smul_mem _ (-d) (Submodule.mem_span_singleton_self _)
    have hB_center : B ≤ A.toSubmodule ⊓ (idealCenter M).toSubmodule := by
      intro b ⟨hbA, hbX⟩; change ⁅b, x⁆ ∈ A at hbX
      have hbe₁_left : ⁅b, e₁⁆ = 0 := by
        change ⁅b, ⁅e₂, x⁆⁆ = 0
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA b hbA e₂ he₂A,
          RightLeibnizRing.zero_lie, zero_sub, Subalgebra.isAbelian_iff.mp hA ⁅b, x⁆ hbX e₂ he₂A,
          neg_zero]
      have hbe₁_right : ⁅e₁, b⁆ = 0 := by
        have hk := RightLeibnizRing.lie_lie_add_swap e₂ x b
        rw [RightLeibnizRing.lie_add, Subalgebra.isAbelian_iff.mp hA e₂ he₂A ⁅b, x⁆ hbX,
          add_zero] at hk
        change ⁅⁅e₂, x⁆, b⁆ = 0
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA e₂ he₂A b hbA,
          RightLeibnizRing.zero_lie, zero_add, hk]
      exact ⟨hbA, mem_idealCenter_of_lie_e1_eq_zero hA hM₁ hbA hbe₁_left hbe₁_right⟩
    obtain ⟨hder, hspan_le_A⟩ :=
      derived_le_and_le_subalgebra_aux hA hAidealM he₁M he₂A hx_not hM₁ he₁_right he₁_left
    exact ⟨e₁, e₂, B, he₁M, he₂A, Or.inr rfl, hx_not, hM₁, hB_center, hBe₂, hder, hspan_le_A⟩

/-- If `M = A + F e₀` is non-abelian and `A` is abelian, then `idealCenter M` is contained in `A`.
-/
theorem idealCenter_le_of_sup_span_singleton_of_not_isAbelian {M : Ideal F L}
    {A : Subalgebra F L} {e₀ : L} (hA : A.IsAbelian)
    (hM : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule) (hMnot : ¬ M.IsAbelian) :
    (idealCenter M).toSubmodule ≤ A.toSubmodule := by
  intro z hz; by_contra hzA
  have hMz := sup_span_singleton_eq_of_mem_of_notMem hM hz.1 hzA
  refine hMnot (Ideal.isAbelian_iff.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_)
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := exists_add_smul_of_sup_span_singleton hMz hm₁
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := exists_add_smul_of_sup_span_singleton hMz hm₂
  have ha₁M : a₁ ∈ M.toSubmodule := hMz ▸ Submodule.mem_sup_left ha₁
  have ha₂M : a₂ ∈ M.toSubmodule := hMz ▸ Submodule.mem_sup_left ha₂
  rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
    Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a₂ ha₂,
    RightLeibnizAlgebra.lie_smul, (hz.2 a₁ ha₁M).2, smul_zero,
    RightLeibnizAlgebra.smul_lie, (hz.2 a₂ ha₂M).1, smul_zero,
    RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, (hz.2 z hz.1).1,
    smul_zero, smul_zero, add_zero, add_zero]

/-- Finite-dimensional codimension-one bound for `A ⊓ Z(M)` inside `A` under the hypotheses of
`codim2_structure`. -/
theorem codim2_finrank_le [FiniteDimensional F L] {M : Ideal F L} {A : Subalgebra F L} {e₀ x : L}
    (hA : A.IsAbelian) (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hM : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule)
    (hnot : ¬ ∀ a ∈ A, ⁅x, a⁆ ∈ A ∧ ⁅a, x⁆ ∈ A) :
    Module.finrank F ↥A.toSubmodule ≤
      Module.finrank F ↥(A.toSubmodule ⊓ (idealCenter M).toSubmodule) + 1 := by
  obtain ⟨_, e₂, B, _, _, _, _, _, hB_le, hBe₂, _, _⟩ := codim2_structure hA hAidealM hM hnot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq B (F ∙ e₂); rw [hBe₂] at h1
  have he₂dim := finrank_span_singleton_le_one (F := F) e₂
  have hBdim := Submodule.finrank_mono hB_le; omega

/-- Exact dimension identities in the codimension-two configuration when `L = M + F x` and `M` is
not abelian: `Z(M) ≤ A`, `dim Z(M) + 1 = dim A`, `dim A + 1 = dim M`, `dim M + 1 = dim L`, and
`dim Z(M) + 3 = dim L`. -/
theorem codim2_finrank_of_not_isAbelian [FiniteDimensional F L] {M : Ideal F L}
    {A : Subalgebra F L} {e₀ x : L} (hA : A.IsAbelian)
    (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hL : M.toSubmodule ⊔ (F ∙ x) = ⊤) (hM : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule)
    (hnot : ¬ ∀ a ∈ A, ⁅x, a⁆ ∈ A ∧ ⁅a, x⁆ ∈ A) (hMnot : ¬ M.IsAbelian) :
    (idealCenter M).toSubmodule ≤ A.toSubmodule ∧
      Module.finrank F ↥(idealCenter M).toSubmodule + 1 = Module.finrank F ↥A.toSubmodule ∧
      Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule ∧
      Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L ∧
      Module.finrank F ↥(idealCenter M).toSubmodule + 3 = Module.finrank F L := by
  obtain ⟨e₁, e₂, B, he₁M, _, he₁eq, he₁A, hM₁, hB_le, hBe₂, hder, _⟩ :=
    codim2_structure hA hAidealM hM hnot
  have hZM_le := idealCenter_le_of_sup_span_singleton_of_not_isAbelian hA hM hMnot
  have hdimM : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L := by
    have h := finrank_add_one_of_sup_span_singleton hL (fun hx ↦ hnot fun a ha ↦ hAidealM x hx a ha)
    rwa [finrank_top] at h
  have hdimA := finrank_add_one_of_sup_span_singleton hM₁ he₁A
  have he₂_not_ZM : e₂ ∉ idealCenter M := by
    intro he₂Z
    have he₁e₂ : ⁅e₁, e₂⁆ = 0 := (he₂Z.2 e₁ he₁M).2
    have he₁x_e₂ : ⁅⁅e₁, x⁆, e₂⁆ = 0 := (he₂Z.2 ⁅e₁, x⁆ (M.lie_mem_left he₁M)).2
    have he₁e₁ : ⁅e₁, e₁⁆ = 0 := by
      rcases he₁eq with rfl | rfl <;> (conv_lhs => rw [RightLeibnizRing.lie_leibniz]) <;>
        simp [he₁x_e₂, he₁e₂]
    apply hMnot
    rw [← Ideal.derived_eq_bot_iff, ← Ideal.toSubmodule_inj, Ideal.bot_toSubmodule, eq_bot_iff]
    refine le_trans hder ?_; rw [he₁e₂, he₁e₁, Submodule.span_zero_singleton, sup_idem]
  have hZM_sup : (idealCenter M).toSubmodule ⊔ (F ∙ e₂) = A.toSubmodule := by
    refine le_antisymm (sup_le hZM_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (hBe₂ ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₂)))) ?_
    rw [← hBe₂]; exact sup_le (le_trans hB_le (le_trans inf_le_right le_sup_left)) le_sup_right
  have hdimZM := finrank_add_one_of_sup_span_singleton hZM_sup he₂_not_ZM
  exact ⟨hZM_le, hdimZM, hdimA, hdimM, by omega⟩

/-- Skew-symmetry of `(e₁, e₂)` when `leibnizKernel F L ≤ idealCenter M`: if `e₂ ∈ M` has
`⁅e₂, e₂⁆ = 0` and `e₁ = ⁅x, e₂⁆` or `e₁ = ⁅e₂, x⁆`, then `⁅e₁, e₂⁆ + ⁅e₂, e₁⁆ = 0`. -/
theorem lie_add_swap_eq_zero_of_leibnizKernel_le_idealCenter {M : Ideal F L} {x e₁ e₂ : L}
    (he₂M : e₂ ∈ M) (he₂0 : ⁅e₂, e₂⁆ = 0) (he₁ : e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆)
    (hker : leibnizKernel F L ≤ idealCenter M) : ⁅e₁, e₂⁆ + ⁅e₂, e₁⁆ = 0 := by
  rcases he₁ with rfl | rfl
  · have hk : ⁅x, e₂⁆ + ⁅e₂, x⁆ ∈ idealCenter M := hker (lie_add_swap_mem_leibnizKernel x e₂)
    have hk0 : ⁅⁅x, e₂⁆ + ⁅e₂, x⁆, e₂⁆ = 0 := (hk.2 e₂ he₂M).1
    have h2 : ⁅⁅e₂, x⁆, e₂⁆ = ⁅e₂, ⁅x, e₂⁆⁆ := by
      rw [RightLeibnizRing.lie_right_leibniz, he₂0, RightLeibnizRing.zero_lie, zero_add]
    rwa [RightLeibnizRing.add_lie, h2] at hk0
  · rw [show ⁅e₂, ⁅e₂, x⁆⁆ = -⁅⁅e₂, x⁆, e₂⁆ by
      rw [RightLeibnizRing.lie_leibniz, he₂0, RightLeibnizRing.zero_lie, zero_sub], add_neg_cancel]
end CodimTwoLemma

/-! ### 2. Nilradical self-centraliser and right centraliser ideals -/

section NilradicalAndRightCentraliser
section NilradicalCentraliser
variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]
  [FiniteDimensional F L]

/-- In a finite-dimensional solvable right Leibniz algebra `L`, the centraliser ideal of the
nilradical is contained in the nilradical: `C_L(N(L)) ≤ N(L)`. -/
theorem centraliserIdeal_nilradical_le (hsolv : IsSolvable F L) :
    centraliserIdeal (nilradical F L) ≤ nilradical F L := by
  let N := nilradical F L; let C := centraliserIdeal N; by_contra hnot
  let I₀ : Ideal F L := N ⊓ C
  have hC_bar_ne : C.map I₀.mkQ ≠ ⊥ := by
    rw [Ne, Ideal.map_mkQ_eq_bot_iff]; exact fun h ↦ hnot (le_trans h inf_le_left)
  obtain ⟨J, hJC, hJmin⟩ := exists_isMinimal_ideal_le_of_ne_bot hC_bar_ne
  have hJab : J.IsAbelian := minimal_ideal_isAbelian_of_isSolvable (hsolv.quotient I₀) hJmin
  let A : Ideal F L := J.comap I₀.mkQ
  have hAC : A ≤ C := by
    have h1 : A ≤ (C.map I₀.mkQ).comap I₀.mkQ := fun _ hx ↦ hJC hx
    rwa [Ideal.comap_mkQ_map_mkQ (inf_le_right : I₀ ≤ C)] at h1
  have hA_not_le : ¬ (A ≤ I₀) := fun hle ↦
    hJmin.1 (Ideal.map_mkQ_comap_mkQ I₀ J ▸ Ideal.map_mkQ_eq_bot_iff.mpr hle)
  have hA1_le_N : (idealLowerCentralSeries A 1).toSubmodule ≤ N.toSubmodule := by
    rw [idealLowerCentralSeries_succ_toSubmodule, idealLowerCentralSeries_zero,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro a₁ ha₁ a₂ ha₂
    have hmk : I₀.mkQ ⁅a₁, a₂⁆ = 0 := by
      rw [RightLeibnizHom.map_lie]; exact Ideal.isAbelian_iff.mp hJab _ ha₁ _ ha₂
    exact ((I₀.mkQ_eq_zero_iff).mp hmk).1
  have hA2_bot : idealLowerCentralSeries A 2 = ⊥ := by
    rw [← Ideal.toSubmodule_inj, idealLowerCentralSeries_succ_toSubmodule, Ideal.bot_toSubmodule,
      eq_bot_iff, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro u hu a ha; rw [Submodule.mem_bot]
    exact (mem_centraliserIdeal_iff.mp (hAC ha) u (hA1_le_N hu)).2
  exact hA_not_le (le_inf (le_nilradical_of_isNilpotent (Ideal.isNilpotent_iff.mpr ⟨2, hA2_bot⟩))
    hAC)

/-- Submodule form of `centraliserIdeal_nilradical_le`: `C_L(N(L)) ≤ N(L)`. -/
theorem centraliser_nilradical_le (hsolv : IsSolvable F L) :
    centraliser F (nilradical F L).toSubmodule ≤ (nilradical F L).toSubmodule :=
  Ideal.toSubmodule_le_toSubmodule.mpr (centraliserIdeal_nilradical_le hsolv)
end NilradicalCentraliser

section RightCentraliserIdeal
variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- If `J` is a right ideal of `L` and `K` is a two-sided ideal of `L`, then the right centraliser
`C_K^r(J) = {k ∈ K | ∀ j ∈ J, ⁅j, k⁆ = 0}` is a two-sided ideal of `L`. -/
@[expose] def rightCentraliserIdeal {J : Submodule R L} (hJ : IsRightIdeal R L J) (K : Ideal R L) :
    Ideal R L where
  toSubmodule := rightCentraliser R K.toSubmodule J
  lie_mem_left' := by
    intro c y hc; refine ⟨K.lie_mem_left hc.1, fun j hj ↦ ?_⟩
    rw [RightLeibnizRing.lie_leibniz, hc.2 j hj, RightLeibnizRing.zero_lie,
      hc.2 ⁅j, y⁆ (hJ j hj y), sub_self]
  lie_mem_right' := by
    intro y c hc; refine ⟨K.lie_mem_right hc.1, fun j hj ↦ ?_⟩
    have h1 : ⁅j, ⁅c, y⁆⁆ = 0 := by
      rw [RightLeibnizRing.lie_leibniz, hc.2 j hj, RightLeibnizRing.zero_lie,
        hc.2 ⁅j, y⁆ (hJ j hj y), sub_self]
    have hswap := RightLeibnizRing.lie_lie_add_swap j c y
    rwa [RightLeibnizRing.lie_add, h1, zero_add] at hswap

@[simp] theorem rightCentraliserIdeal_toSubmodule {J : Submodule R L} (hJ : IsRightIdeal R L J)
    (K : Ideal R L) :
    (rightCentraliserIdeal hJ K).toSubmodule = rightCentraliser R K.toSubmodule J := rfl
@[grind =] theorem mem_rightCentraliserIdeal_iff {J : Submodule R L}
    {hJ : IsRightIdeal R L J} {K : Ideal R L} {x : L} :
    x ∈ rightCentraliserIdeal hJ K ↔ x ∈ K ∧ ∀ j ∈ J, ⁅j, x⁆ = 0 := Iff.rfl
theorem rightCentraliserIdeal_le {J : Submodule R L} (hJ : IsRightIdeal R L J) (K : Ideal R L) :
    rightCentraliserIdeal hJ K ≤ K := fun _ hx ↦ (hx.1 : _ ∈ K)
end RightCentraliserIdeal

section RightCentraliserFinrank
variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]
  [FiniteDimensional F L]

/-- If `J` is a right ideal of dimension at most `1`, then `rightCentraliser F K J` has codimension
at most `1` in `K`. -/
theorem finrank_le_rightCentraliser_add_one_of_le_one {J : Submodule F L}
    (hJ : IsRightIdeal F L J) (K : Submodule F L) (hdim : Module.finrank F ↥J ≤ 1) :
    Module.finrank F ↥K ≤ Module.finrank F ↥(rightCentraliser F K J) + 1 := by
  by_cases hJbot : J = ⊥
  · have heq : rightCentraliser F K J = K := by ext x; simp [mem_rightCentraliser_iff, hJbot]
    rw [heq]; omega
  · have hnt : Nontrivial ↥J := (Submodule.nontrivial_iff_ne_bot).mpr hJbot
    have hpos : 0 < Module.finrank F ↥J := Module.finrank_pos
    obtain ⟨j₀, hj₀J, hJspan⟩ := exists_eq_span_singleton_of_finrank_eq_one (J := J) (by omega)
    let θ : ↥K →ₗ[F] ↥J := ⟨⟨fun k ↦ ⟨⁅j₀, k.1⁆, hJ j₀ hj₀J k.1⟩,
      fun x y ↦ Subtype.ext (RightLeibnizRing.lie_add j₀ x.1 y.1)⟩,
      fun r x ↦ Subtype.ext (RightLeibnizAlgebra.lie_smul r j₀ x.1)⟩
    let eKer : LinearMap.ker θ ≃ₗ[F] ↥(rightCentraliser F K J) :=
      ⟨⟨⟨fun u ↦ ⟨u.1.1, u.1.2, fun j hj ↦ by
          have hk0 : ⁅j₀, u.1.1⁆ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.2)
          rw [hJspan] at hj; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hj
          rw [RightLeibnizAlgebra.smul_lie, hk0, smul_zero]⟩,
        fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun v ↦ ⟨⟨v.1, v.2.1⟩, LinearMap.mem_ker.mpr (Subtype.ext (v.2.2 j₀ hj₀J))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker θ; rw [eKer.finrank_eq] at hrn
    have hrg : Module.finrank F (LinearMap.range θ) ≤ 1 := le_trans (Submodule.finrank_le _) hdim
    omega

/-- If `J` is a 1-dimensional right ideal of `L`, then `rightCentraliser F K J` has codimension at
most `1` in `K`. -/
theorem finrank_le_rightCentraliser_add_one {J : Submodule F L} (hJ : IsRightIdeal F L J)
    (K : Submodule F L) (hdim : Module.finrank F ↥J = 1) :
    Module.finrank F ↥K ≤ Module.finrank F ↥(rightCentraliser F K J) + 1 :=
  finrank_le_rightCentraliser_add_one_of_le_one hJ K hdim.le

/-- Quotient form of the codimension-one bound for `rightCentraliser F K J`. -/
theorem finrank_quotient_rightCentraliser_le_one {J : Submodule F L} (hJ : IsRightIdeal F L J)
    (K : Submodule F L) (hdim : Module.finrank F ↥J ≤ 1) :
    Module.finrank F (↥K ⧸ (rightCentraliser F K J).comap K.subtype) ≤ 1 := by
  have h1 := Submodule.finrank_quotient_add_finrank ((rightCentraliser F K J).comap K.subtype)
  let eComap : ↥((rightCentraliser F K J).comap K.subtype) ≃ₗ[F] ↥(rightCentraliser F K J) :=
    ⟨⟨⟨fun u ↦ ⟨u.1.1, u.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [eComap.finrank_eq] at h1
  have h2 := finrank_le_rightCentraliser_add_one_of_le_one hJ K hdim; omega
end RightCentraliserFinrank
end NilradicalAndRightCentraliser

/-! ### 3. Codimension-one core theorem in solvable right Leibniz algebras -/

section CoreCodimOne
variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

private theorem core_map_core_mkQ_eq_bot (M : Subalgebra F L) :
    (M.map M.core.mkQ).core = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  let K : Ideal F L := (M.map M.core.mkQ).core.comap M.core.mkQ
  have hKM : K.toSubmodule ≤ M.toSubmodule := by
    intro y hy
    obtain ⟨m, hm, hmy⟩ := (Subalgebra.mem_map M.core.mkQ M).mp ((M.map M.core.mkQ).core_le hy)
    have hdiff : y - m ∈ M.core := by
      rw [← M.core.mkQ_eq_zero_iff]; change M.core.mkQ (y - m) = 0
      rw [map_sub, hmy]; exact sub_self _
    exact sub_add_cancel y m ▸ add_mem (M.core_le hdiff) hm
  have hbot : K.map M.core.mkQ = ⊥ := Ideal.map_mkQ_eq_bot_iff.mpr (Subalgebra.le_core_iff.mpr hKM)
  rw [Ideal.map_mkQ_comap_mkQ] at hbot; exact hbot ▸ hx

private def idealOfSupEqTop {Q : Type v} [RightLeibnizRing Q] [RightLeibnizAlgebra F Q]
    {M J : Submodule F Q} (hMJ : M ⊔ J = ⊤) (U : Submodule F Q)
    (hUM : ∀ u ∈ U, ∀ m ∈ M, ⁅u, m⁆ ∈ U ∧ ⁅m, u⁆ ∈ U)
    (hUJ : ∀ u ∈ U, ∀ j ∈ J, ⁅u, j⁆ = 0 ∧ ⁅j, u⁆ = 0) : Ideal F Q where
  toSubmodule := U
  lie_mem_left' := by
    intro u q hu
    obtain ⟨m, hm, j, hj, rfl⟩ := Submodule.mem_sup.mp (hMJ ▸ Submodule.mem_top : q ∈ _)
    rw [RightLeibnizRing.lie_add, (hUJ u hu j hj).1, add_zero]; exact (hUM u hu m hm).1
  lie_mem_right' := by
    intro q u hu
    obtain ⟨m, hm, j, hj, rfl⟩ := Submodule.mem_sup.mp (hMJ ▸ Submodule.mem_top : q ∈ _)
    rw [RightLeibnizRing.add_lie, (hUJ u hu j hj).2, add_zero]; exact (hUM u hu m hm).2

private theorem finrank_le_one_of_codim_one_of_core_eq_bot {Q : Type v} [RightLeibnizRing Q]
    [RightLeibnizAlgebra F Q] [FiniteDimensional F Q] (hsolv : IsSolvable F Q)
    {M : Subalgebra F Q} (hcodim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F Q)
    (hcore : M.core = ⊥) (hnot : ¬ ∃ K : Ideal F Q, K.toSubalgebra = M) :
    Module.finrank F ↥M.toSubmodule ≤ 1 := by
  have hntQ : Nontrivial Q := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨J, hJmin⟩ := exists_isMinimal_ideal (F := F) (L := Q)
  have hJab : J.IsAbelian := minimal_ideal_isAbelian_of_isSolvable hsolv hJmin
  have hJ_not_le : ¬ (J.toSubmodule ≤ M.toSubmodule) := fun hle ↦
    hJmin.1 (le_bot_iff.mp (hcore ▸ Subalgebra.le_core_iff.mpr hle))
  have hMJ_top : M.toSubmodule ⊔ J.toSubmodule = ⊤ := by
    have hlt : M.toSubmodule < M.toSubmodule ⊔ J.toSubmodule :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hJ_not_le (heq ▸ le_sup_right))
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := Submodule.finrank_le (M.toSubmodule ⊔ J.toSubmodule)
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hMJ_bot : M.toSubmodule ⊓ J.toSubmodule = ⊥ := by
    let W := idealOfSupEqTop hMJ_top (M.toSubmodule ⊓ J.toSubmodule)
      (fun w hw m hm ↦ ⟨⟨M.lie_mem hw.1 hm, J.lie_mem_left hw.2⟩,
        ⟨M.lie_mem hm hw.1, J.lie_mem_right hw.2⟩⟩)
      (fun w hw j hj ↦ ⟨Ideal.isAbelian_iff.mp hJab w hw.2 j hj,
        Ideal.isAbelian_iff.mp hJab j hj w hw.2⟩)
    have hW : W ≤ M.core := Subalgebra.le_core_iff.mpr inf_le_left
    rw [hcore, le_bot_iff, ← Ideal.toSubmodule_inj] at hW; exact hW
  have hJdim : Module.finrank F ↥J.toSubmodule = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule J.toSubmodule
    rw [hMJ_top, hMJ_bot, finrank_top, finrank_bot, add_zero] at h; omega
  obtain ⟨j₀, hj₀J, hJspan⟩ := exists_eq_span_singleton_of_finrank_eq_one hJdim
  let C : Ideal F Q := rightCentraliserIdeal J.isRightIdeal (⊤ : Ideal F Q)
  have hJC : J.toSubmodule ≤ C.toSubmodule := fun j hj ↦
    ⟨trivial, fun j' hj' ↦ Ideal.isAbelian_iff.mp hJab j' hj' j hj⟩
  have hMC_top : M.toSubmodule ⊔ C.toSubmodule = ⊤ :=
    eq_top_iff.mpr (hMJ_top ▸ sup_le_sup_left hJC _)
  have hC_codim : Module.finrank F Q ≤ Module.finrank F ↥C.toSubmodule + 1 := by
    have h := finrank_le_rightCentraliser_add_one J.isRightIdeal (⊤ : Submodule F Q) hJdim
    rwa [finrank_top] at h
  by_cases hMC : M.toSubmodule ≤ C.toSubmodule
  · exfalso
    by_cases hMj₀ : ∀ m ∈ M, ⁅m, j₀⁆ = 0
    · refine hnot ⟨idealOfSupEqTop hMJ_top M.toSubmodule
        (fun u hu m hm ↦ ⟨M.lie_mem hu hm, M.lie_mem hm hu⟩) (fun m hm j hj ↦ ?_), rfl⟩
      refine ⟨?_, (hMC hm).2 j hj⟩
      rw [hJspan] at hj; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hj
      rw [RightLeibnizAlgebra.lie_smul, hMj₀ m hm, smul_zero]
    · push Not at hMj₀; obtain ⟨m₁, hm₁, hm₁_ne⟩ := hMj₀
      have hm₁J : ⁅m₁, j₀⁆ ∈ F ∙ j₀ := hJspan ▸ (J.lie_mem_right hj₀J : ⁅m₁, j₀⁆ ∈ J.toSubmodule)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm₁J
      have hc0 : c ≠ 0 := fun h0 ↦ hm₁_ne (by rw [← hc, h0, zero_smul])
      have hc_ker : c • j₀ ∈ leibnizKernel F Q := by
        rw [hc, ← add_zero ⁅m₁, j₀⁆, ← (hMC hm₁).2 j₀ hj₀J]
        exact lie_add_swap_mem_leibnizKernel m₁ j₀
      have hj₀_ker : j₀ ∈ leibnizKernel F Q := by
        have hinv := (leibnizKernel F Q).smul_mem c⁻¹ hc_ker
        rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hinv
      exact hm₁_ne (lie_eq_zero_of_mem_leibnizKernel hj₀_ker m₁)
  · let K : Submodule F Q := M.toSubmodule ⊓ C.toSubmodule
    have hM_le_K : Module.finrank F ↥M.toSubmodule ≤ Module.finrank F ↥K + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule C.toSubmodule
      rw [hMC_top, finrank_top] at h
      change Module.finrank F Q + Module.finrank F ↥K = _ at h; omega
    have hm₀_ex : ∃ m₀ ∈ M, ⁅j₀, m₀⁆ ≠ 0 := by
      by_contra hall; push Not at hall; apply hMC; intro m hm; refine ⟨trivial, fun j hj ↦ ?_⟩
      rw [hJspan] at hj; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hj
      rw [RightLeibnizAlgebra.smul_lie, hall m hm, smul_zero]
    obtain ⟨m₀, _, hm₀_ne⟩ := hm₀_ex
    have hj₀m₀J : ⁅j₀, m₀⁆ ∈ F ∙ j₀ := hJspan ▸ (J.lie_mem_left hj₀J : ⁅j₀, m₀⁆ ∈ J.toSubmodule)
    have hm₀j₀J : ⁅m₀, j₀⁆ ∈ F ∙ j₀ := hJspan ▸ (J.lie_mem_right hj₀J : ⁅m₀, j₀⁆ ∈ J.toSubmodule)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hj₀m₀J
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hm₀j₀J
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hm₀_ne (by rw [← hc₁, h0, zero_smul])
    have hsum_ker : (c₀ + c₁) • j₀ ∈ leibnizKernel F Q := by
      rw [add_smul, hc₀, hc₁]; exact lie_add_swap_mem_leibnizKernel m₀ j₀
    have hKj₀ : ∀ k ∈ K, ⁅k, j₀⁆ = 0 := by
      intro k hk; have hj₀k : ⁅j₀, k⁆ = 0 := hk.2.2 j₀ hj₀J
      have hkj₀J : ⁅k, j₀⁆ ∈ F ∙ j₀ := hJspan ▸ (J.lie_mem_right hj₀J : ⁅k, j₀⁆ ∈ J.toSubmodule)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hkj₀J
      rcases eq_or_ne (c₀ + c₁) 0 with hsum0 | hsum_ne
      · have hc₀0 : c₀ ≠ 0 := fun h0 ↦ hc₁0 (by rwa [h0, zero_add] at hsum0)
        have hm₀j₀_ne : ⁅m₀, j₀⁆ ≠ 0 := fun h0 ↦ hc₀0 (by
          have hj₀_ne : j₀ ≠ 0 := fun hj ↦ hm₀_ne (by rw [hj, RightLeibnizRing.zero_lie])
          exact (smul_eq_zero.mp (hc₀.trans h0)).resolve_right hj₀_ne)
        have hj₀_not_ker : j₀ ∉ leibnizKernel F Q := fun hker ↦
          hm₀j₀_ne (lie_eq_zero_of_mem_leibnizKernel hker m₀)
        have hd_ker : d • j₀ ∈ leibnizKernel F Q := by
          rw [hd, ← add_zero ⁅k, j₀⁆, ← hj₀k]; exact lie_add_swap_mem_leibnizKernel k j₀
        rcases eq_or_ne d 0 with rfl | hd0
        · rw [← hd, zero_smul]
        · have hinv := (leibnizKernel F Q).smul_mem d⁻¹ hd_ker
          rw [smul_smul, inv_mul_cancel₀ hd0, one_smul] at hinv; exact absurd hinv hj₀_not_ker
      · have hj₀_ker : j₀ ∈ leibnizKernel F Q := by
          have hinv := (leibnizKernel F Q).smul_mem (c₀ + c₁)⁻¹ hsum_ker
          rwa [smul_smul, inv_mul_cancel₀ hsum_ne, one_smul] at hinv
        exact lie_eq_zero_of_mem_leibnizKernel hj₀_ker k
    let K_id := idealOfSupEqTop hMJ_top K
      (fun k hk m hm ↦ ⟨⟨M.lie_mem hk.1 hm, C.lie_mem_left hk.2⟩,
        ⟨M.lie_mem hm hk.1, C.lie_mem_right hk.2⟩⟩)
      (fun k hk j hj ↦ ⟨by
        rw [hJspan] at hj; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hj
        rw [RightLeibnizAlgebra.lie_smul, hKj₀ k hk, smul_zero], hk.2.2 j hj⟩)
    have hK_le : K_id ≤ M.core := Subalgebra.le_core_iff.mpr inf_le_left
    rw [hcore, le_bot_iff, ← Ideal.toSubmodule_inj, Ideal.bot_toSubmodule] at hK_le
    change K = ⊥ at hK_le; have hK0 : Module.finrank F ↥K = 0 := by rw [hK_le, finrank_bot]
    omega

/-- In a finite-dimensional solvable right Leibniz algebra `L`, if `M` is a subalgebra of
codimension `1` that is not a two-sided ideal of `L`, then its core `M.core` has codimension `1`
in `M`. -/
theorem core_codim_one_of_codim_one_of_isSolvable [FiniteDimensional F L] (hsolv : IsSolvable F L)
    {M : Subalgebra F L} (hcodim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L)
    (hnot : ¬ ∃ J : Ideal F L, J.toSubalgebra = M) :
    Module.finrank F ↥M.core.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule := by
  let M_bar : Subalgebra F (L ⧸ M.core.toSubmodule) := M.map M.core.mkQ
  have hQdim := Submodule.finrank_quotient_add_finrank M.core.toSubmodule
  let f : ↥M.toSubmodule →ₗ[F] L ⧸ M.core.toSubmodule :=
    M.core.toSubmodule.mkQ.comp M.toSubmodule.subtype
  have hrange : LinearMap.range f = M_bar.toSubmodule := by
    ext q; simp [f, M_bar, Subalgebra.map_toSubmodule]
  let eKer : LinearMap.ker f ≃ₗ[F] ↥M.core.toSubmodule :=
    ⟨⟨⟨fun u ↦ ⟨u.1.1,
        (Submodule.Quotient.mk_eq_zero M.core.toSubmodule).mp (LinearMap.mem_ker.mp u.2)⟩,
      fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun v ↦ ⟨⟨v.1, M.core_le v.2⟩,
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero M.core.toSubmodule).mpr v.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f; rw [hrange, eKer.finrank_eq] at hrn
  have hM_bar_codim :
      Module.finrank F ↥M_bar.toSubmodule + 1 = Module.finrank F (L ⧸ M.core.toSubmodule) := by
    omega
  have hnotQ : ¬ ∃ K : Ideal F (L ⧸ M.core.toSubmodule), K.toSubalgebra = M_bar := by
    rintro ⟨K, hK⟩; refine hnot ⟨K.comap M.core.mkQ, ?_⟩
    rw [Ideal.comap_toSubalgebra, hK, Subalgebra.comap_mkQ_map_mkQ M.core_le]
  have hle1 := finrank_le_one_of_codim_one_of_core_eq_bot (hsolv.quotient M.core) hM_bar_codim
    (core_map_core_mkQ_eq_bot M) hnotQ
  have hne_bot : M_bar ≠ ⊥ := fun hbot ↦ hnotQ ⟨⊥, by rw [hbot, Ideal.bot_toSubalgebra]⟩
  have hnt : Nontrivial ↥M_bar.toSubmodule :=
    (Submodule.nontrivial_iff_ne_bot).mpr fun h ↦ hne_bot (Subalgebra.toSubmodule_inj.mp h)
  have hpos : 0 < Module.finrank F ↥M_bar.toSubmodule := Module.finrank_pos
  omega
end CoreCodimOne

/-! ### 4. Lie-algebra property of type-(ii) right Leibniz algebras -/

section TypeTwoLie
variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

/-- Every right Leibniz algebra over a field of characteristic different from `2` admitting a
decomposition `L = L₁ ⊕ A` with `A` abelian, `[L₁, A] = L₁`, and `L^{(2)} + I ≤ Z(L)` has
identically vanishing diagonal brackets `⁅z, z⁆ = 0`, hence is a Lie algebra. -/
theorem lie_self_eq_zero_of_type_two (hchar : (2 : F) ≠ 0) {A : Subalgebra F L} (hA : A.IsAbelian)
    {L₁ : Submodule F L} (hcompl : IsCompl L₁ A.toSubmodule)
    (hbr : RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁)
    (hcenter : derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L ≤ centerIdeal F L) (z : L) :
    ⁅z, z⁆ = 0 := by
  have hkerZ : leibnizKernel F L ≤ centerIdeal F L := le_trans le_sup_right hcenter
  have hd2Z : derivedSeries F L 2 ≤ (centerIdeal F L).toSubmodule := by
    rw [← derivedSeriesIdeal_toSubmodule]
    exact Ideal.toSubmodule_le_toSubmodule.mpr (le_trans le_sup_left hcenter)
  have hL₁_le : L₁ ≤ derivedSeries F L 1 := by
    rw [← hbr, derivedSeries_succ, derivedSeries_zero]
    exact RightLeibnizAlgebra.bracketSubmodule_mono le_top le_top
  have hL₁_center : ∀ u ∈ L₁, ∀ v ∈ L₁, ⁅u, v⁆ ∈ centerIdeal F L := fun u hu v hv ↦
    hd2Z (RightLeibnizAlgebra.lie_mem_bracketSubmodule (hL₁_le hu) (hL₁_le hv))
  have hstep1 : ∀ w ∈ L₁, ∀ a ∈ A, ⁅a, w⁆ + ⁅w, a⁆ = 0 := by
    intro w hw; rw [← hbr] at hw
    refine Submodule.span_induction (p := fun w _ ↦ ∀ a ∈ A, ⁅a, w⁆ + ⁅w, a⁆ = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, _, a₁, ha₁, rfl⟩ a ha
      have h1 : ⁅a, ⁅u, a₁⁆⁆ = ⁅⁅a, u⁆, a₁⁆ := by
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA a ha a₁ ha₁,
          RightLeibnizRing.zero_lie, sub_zero]
      have h2 : ⁅⁅u, a₁⁆, a⁆ = ⁅⁅u, a⁆, a₁⁆ := by
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA a₁ ha₁ a ha,
          RightLeibnizRing.lie_zero, add_zero]
      rw [h1, h2, ← RightLeibnizRing.add_lie]
      exact (mem_centerIdeal_iff.mp (hkerZ (lie_add_swap_mem_leibnizKernel a u))).1 a₁
    · intro a _; rw [RightLeibnizRing.lie_zero, RightLeibnizRing.zero_lie, add_zero]
    · intro x y _ _ hx hy a ha
      rw [show ⁅a, x + y⁆ + ⁅x + y, a⁆ = (⁅a, x⁆ + ⁅x, a⁆) + (⁅a, y⁆ + ⁅y, a⁆) by
        simp only [RightLeibnizRing.lie_add, RightLeibnizRing.add_lie]; abel, hx a ha, hy a ha,
        add_zero]
    · intro r x _ hx a ha
      rw [RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.smul_lie, ← smul_add, hx a ha,
        smul_zero]
  have hstep2 : ∀ w ∈ L₁, ∀ v ∈ L₁, ⁅w, v⁆ + ⁅v, w⁆ = 0 := by
    intro w hw v hv; rw [← hbr] at hv
    refine Submodule.span_induction (p := fun v _ ↦ ⁅w, v⁆ + ⁅v, w⁆ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u, hu, a₁, ha₁, rfl⟩
      have hw1 : ⁅w, ⁅u, a₁⁆⁆ = -⁅⁅w, a₁⁆, u⁆ := by
        rw [RightLeibnizRing.lie_leibniz, (mem_centerIdeal_iff.mp (hL₁_center w hw u hu)).1 a₁,
          zero_sub]
      have hswap_ua : ⁅⁅u, a₁⁆ + ⁅a₁, u⁆, w⁆ = 0 :=
        (mem_centerIdeal_iff.mp (hkerZ (lie_add_swap_mem_leibnizKernel u a₁))).1 w
      rw [RightLeibnizRing.add_lie] at hswap_ua
      have hw2 : ⁅⁅u, a₁⁆, w⁆ = ⁅⁅w, a₁⁆, u⁆ := by
        rw [eq_neg_of_add_eq_zero_left hswap_ua, RightLeibnizRing.lie_right_leibniz,
          (mem_centerIdeal_iff.mp (hL₁_center u hu w hw)).2 a₁, add_zero,
          eq_neg_of_add_eq_zero_left (hstep1 w hw a₁ ha₁), RightLeibnizRing.neg_lie, neg_neg]
      rw [hw1, hw2, neg_add_cancel]
    · rw [RightLeibnizRing.lie_zero, RightLeibnizRing.zero_lie, add_zero]
    · intro x y _ _ hx hy
      rw [show ⁅w, x + y⁆ + ⁅x + y, w⁆ = (⁅w, x⁆ + ⁅x, w⁆) + (⁅w, y⁆ + ⁅y, w⁆) by
        simp only [RightLeibnizRing.lie_add, RightLeibnizRing.add_lie]; abel, hx, hy, add_zero]
    · intro r x _ hx
      rw [RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.smul_lie, ← smul_add, hx, smul_zero]
  have hL₁_self : ∀ w ∈ L₁, ⁅w, w⁆ = 0 := fun w hw ↦ by
    have h2w : (2 : F) • ⁅w, w⁆ = 0 := by rw [two_smul]; exact hstep2 w hw w hw
    simpa [smul_smul, inv_mul_cancel₀ hchar] using congrArg ((2 : F)⁻¹ • ·) h2w
  obtain ⟨w, hw, a, ha, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ _)
  rw [show ⁅w + a, w + a⁆ = ⁅w, w⁆ + (⁅a, w⁆ + ⁅w, a⁆) + ⁅a, a⁆ by
    simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel,
    hL₁_self w hw, hstep1 w hw a ha, Subalgebra.isAbelian_iff.mp hA a ha a ha, add_zero, add_zero]

/-- Equivalent Leibniz-kernel formulation of `lie_self_eq_zero_of_type_two`. -/
theorem leibnizKernel_eq_bot_of_type_two (hchar : (2 : F) ≠ 0) {A : Subalgebra F L}
    (hA : A.IsAbelian) {L₁ : Submodule F L} (hcompl : IsCompl L₁ A.toSubmodule)
    (hbr : RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁)
    (hcenter : derivedSeriesIdeal F L 2 ⊔ leibnizKernel F L ≤ centerIdeal F L) :
    leibnizKernel F L = ⊥ :=
  leibnizKernel_eq_bot_iff.mpr (lie_self_eq_zero_of_type_two hchar hA hcompl hbr hcenter)
end TypeTwoLie

/-! ### 5. Benchmark solvable examples in dimensions 4 and 5 -/

section Examples

private theorem eq_zero_of_sq_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- The 4-dimensional solvable Lie algebra on `F⁴` with nonzero brackets
`[e₁, e₂] = -[e₂, e₁] = e₃`, `[e₁, e₃] = -[e₃, e₁] = -e₂`, and `[e₂, e₃] = -[e₃, e₂] = -e₄`. -/
@[ext]
structure Example31 (F : Type u) where
  /-- Coordinates `(x1, x2, x3, x4)` with respect to the basis `(e₁, e₂, e₃, e₄)`. -/
  (x1 x2 x3 x4 : F)

namespace Example31
section CommRing
variable {R : Type u} [CommRing R]

instance instZero : Zero (Example31 R) := ⟨⟨0, 0, 0, 0⟩⟩
instance instAdd : Add (Example31 R) :=
  ⟨fun u v ↦ ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4⟩⟩
instance instNeg : Neg (Example31 R) := ⟨fun u ↦ ⟨-u.x1, -u.x2, -u.x3, -u.x4⟩⟩
instance instSub : Sub (Example31 R) :=
  ⟨fun u v ↦ ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4⟩⟩
instance instSMul : SMul R (Example31 R) :=
  ⟨fun r u ↦ ⟨r * u.x1, r * u.x2, r * u.x3, r * u.x4⟩⟩
instance instBracket : Bracket (Example31 R) (Example31 R) :=
  ⟨fun u v ↦ ⟨0, u.x3 * v.x1 - u.x1 * v.x3, u.x1 * v.x2 - u.x2 * v.x1,
    u.x3 * v.x2 - u.x2 * v.x3⟩⟩

@[simp] theorem zero_x1 : (0 : Example31 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Example31 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Example31 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Example31 R).x4 = 0 := rfl
@[simp] theorem add_x1 (u v : Example31 R) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_x2 (u v : Example31 R) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] theorem add_x3 (u v : Example31 R) : (u + v).x3 = u.x3 + v.x3 := rfl
@[simp] theorem add_x4 (u v : Example31 R) : (u + v).x4 = u.x4 + v.x4 := rfl
@[simp] theorem sub_x1 (u v : Example31 R) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp] theorem sub_x2 (u v : Example31 R) : (u - v).x2 = u.x2 - v.x2 := rfl
@[simp] theorem sub_x3 (u v : Example31 R) : (u - v).x3 = u.x3 - v.x3 := rfl
@[simp] theorem sub_x4 (u v : Example31 R) : (u - v).x4 = u.x4 - v.x4 := rfl
@[simp] theorem smul_x1 (r : R) (u : Example31 R) : (r • u).x1 = r * u.x1 := rfl
@[simp] theorem smul_x2 (r : R) (u : Example31 R) : (r • u).x2 = r * u.x2 := rfl
@[simp] theorem smul_x3 (r : R) (u : Example31 R) : (r • u).x3 = r * u.x3 := rfl
@[simp] theorem smul_x4 (r : R) (u : Example31 R) : (r • u).x4 = r * u.x4 := rfl
@[simp] theorem bracket_x1 (u v : Example31 R) : ⁅u, v⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (u v : Example31 R) : ⁅u, v⁆.x2 = u.x3 * v.x1 - u.x1 * v.x3 := rfl
@[simp] theorem bracket_x3 (u v : Example31 R) : ⁅u, v⁆.x3 = u.x1 * v.x2 - u.x2 * v.x1 := rfl
@[simp] theorem bracket_x4 (u v : Example31 R) : ⁅u, v⁆.x4 = u.x3 * v.x2 - u.x2 * v.x3 := rfl

instance instAddCommGroup : AddCommGroup (Example31 R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (Example31 R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_leibniz _ _ _ := by ext <;> simp <;> ring

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Example31 R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

private def c1 : Example31 R →ₗ[R] R := ⟨⟨x1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private def c2 : Example31 R →ₗ[R] R := ⟨⟨x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private def c3 : Example31 R →ₗ[R] R := ⟨⟨x3, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- All diagonal brackets in `Example31 R` vanish, so `Example31 R` is a Lie algebra. -/
theorem lie_self (z : Example31 R) : ⁅z, z⁆ = 0 := by ext <;> simp <;> ring

@[simp] theorem leibnizKernel_eq_bot : leibnizKernel R (Example31 R) = ⊥ :=
  leibnizKernel_eq_bot_iff.mpr lie_self

/-- Coordinate linear equivalence `Example31 R ≃ₗ[R] (Fin 4 → R)`. -/
def equivFin4 : Example31 R ≃ₗ[R] (Fin 4 → R) :=
  ⟨⟨⟨fun u ↦ ![u.x1, u.x2, u.x3, u.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun f ↦ ⟨f 0, f 1, f 2, f 3⟩, fun _ ↦ by ext <;> rfl, fun _ ↦ by ext i; fin_cases i <;> rfl⟩

/-- `Example31 R` is solvable of derived length at most `3`. -/
theorem isSolvable : IsSolvable R (Example31 R) := by
  have hd1 : derivedSeries R (Example31 R) 1 ≤ LinearMap.ker c1 :=
    RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun _ _ _ _ ↦ rfl
  have hd2 : derivedSeries R (Example31 R) 2 ≤
      LinearMap.ker c1 ⊓ (LinearMap.ker c2 ⊓ LinearMap.ker c3) := le_trans
    (RightLeibnizAlgebra.bracketSubmodule_mono hd1 hd1)
    (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha b hb ↦ by
      change a.x1 = 0 at ha; change b.x1 = 0 at hb
      exact ⟨rfl, by change ⁅a, b⁆.x2 = 0; simp [ha, hb], by change ⁅a, b⁆.x3 = 0; simp [ha, hb]⟩)
  refine ⟨3, eq_bot_iff.mpr (le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hd2 hd2) ?_)⟩
  refine RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha _ _ ↦ ?_
  change a.x1 = 0 ∧ a.x2 = 0 ∧ a.x3 = 0 at ha
  rw [Submodule.mem_bot]; ext <;> simp [ha.1, ha.2.1, ha.2.2]
end CommRing

section Field
variable {F : Type u} [Field F]

instance instFiniteDimensional : FiniteDimensional F (Example31 F) :=
  FiniteDimensional.of_injective (equivFin4 (R := F)).toLinearMap (equivFin4 (R := F)).injective

/-- `Example31 F` has dimension `4`. -/
@[simp] theorem finrank_eq : Module.finrank F (Example31 F) = 4 := by
  rw [(equivFin4 (R := F)).finrank_eq, Module.finrank_fin_fun]

/-- Over any field `F`, `alpha F (Example31 F) = 2`. -/
theorem alpha_eq : alpha F (Example31 F) = 2 := by
  rw [eq_alpha_iff]
  let W : Submodule F (Example31 F) := LinearMap.ker (c2 (R := F)) ⊓ LinearMap.ker (c3 (R := F))
  have hWlie : ∀ u ∈ W, ∀ v ∈ W, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    change u.x2 = 0 ∧ u.x3 = 0 at hu; change v.x2 = 0 ∧ v.x3 = 0 at hv
    ext <;> simp [hu.1, hu.2, hv.1, hv.2]
  let eW : ↥W ≃ₗ[F] (Fin 2 → F) :=
    ⟨⟨⟨fun u ↦ ![u.1.x1, u.1.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun f ↦ ⟨⟨f 0, 0, 0, f 1⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨u, hu2, hu3⟩ ↦ Subtype.ext (by
        change u.x2 = 0 at hu2; change u.x3 = 0 at hu3; ext <;> simp [hu2, hu3]),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
  refine ⟨⟨Subalgebra.ofSubmoduleOfLieZero W hWlie,
    Subalgebra.isAbelian_ofSubmoduleOfLieZero W hWlie,
    by change Module.finrank F ↥W = 2; rw [eW.finrank_eq, Module.finrank_fin_fun]⟩, fun B hB ↦ ?_⟩
  by_cases hx1 : ∀ u ∈ B, u.x1 = 0
  · let H : Submodule F (Example31 F) := LinearMap.ker (c1 (R := F))
    let eH : ↥H ≃ₗ[F] (Fin 3 → F) :=
      ⟨⟨⟨fun u ↦ ![u.1.x2, u.1.x3, u.1.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨0, f 0, f 1, f 2⟩, rfl⟩,
        fun ⟨u, hu1⟩ ↦ Subtype.ext (by change u.x1 = 0 at hu1; ext <;> simp [hu1]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    have hHdim : Module.finrank F ↥H = 3 := by rw [eH.finrank_eq, Module.finrank_fin_fun]
    have hlt : B.toSubmodule < H := lt_of_le_of_ne hx1 fun heq ↦ by
      have he2 : (⟨0, 1, 0, 0⟩ : Example31 F) ∈ B.toSubmodule :=
        heq.symm ▸ (rfl : (⟨0, 1, 0, 0⟩ : Example31 F) ∈ H)
      have he3 : (⟨0, 0, 1, 0⟩ : Example31 F) ∈ B.toSubmodule :=
        heq.symm ▸ (rfl : (⟨0, 0, 1, 0⟩ : Example31 F) ∈ H)
      have h0 := congrArg Example31.x4 (Subalgebra.isAbelian_iff.mp hB _ he2 _ he3)
      simp at h0
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt; omega
  · push Not at hx1; obtain ⟨u₀, hu₀B, hu₀1⟩ := hx1
    let φ : ↥B.toSubmodule →ₗ[F] Fin 2 → F :=
      ⟨⟨fun v ↦ ![v.1.x1, v.1.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩
    have hφ : Function.Injective φ := fun v w hvw ↦ by
      have hv1 : v.1.x1 = w.1.x1 := congrFun hvw 0
      have hv4 : v.1.x4 = w.1.x4 := congrFun hvw 1
      have hd1 : (v.1 - w.1).x1 = 0 := sub_eq_zero.mpr hv1
      have h0 := Subalgebra.isAbelian_iff.mp hB u₀ hu₀B (v.1 - w.1) (sub_mem v.2 w.2)
      have hx3 : (v.1 - w.1).x3 = 0 := by
        have h := congrArg Example31.x2 h0
        simp only [bracket_x2, hd1, mul_zero, zero_sub, zero_x2, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀1
      have hx2 : (v.1 - w.1).x2 = 0 := by
        have h := congrArg Example31.x3 h0
        simp only [bracket_x3, hd1, mul_zero, sub_zero, zero_x3] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀1
      exact Subtype.ext (by ext; exacts [hv1, sub_eq_zero.mp hx2, sub_eq_zero.mp hx3, hv4])
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hφ
end Field

section Real
/-- Over `ℝ`, `alpha ℝ (Example31 ℝ) = 2`. -/
theorem alpha_real : alpha ℝ (Example31 ℝ) = 2 := alpha_eq

/-- Every abelian ideal of `Example31 ℝ` is contained in the 1-dimensional center `ℝ ∙ e₄`. -/
theorem le_span_e4_of_isAbelian_ideal {J : Ideal ℝ (Example31 ℝ)} (hJ : J.IsAbelian) :
    J.toSubmodule ≤ ℝ ∙ (⟨0, 0, 0, 1⟩ : Example31 ℝ) := by
  have hx23 : ∀ u ∈ J, u.x2 = 0 ∧ u.x3 = 0 := fun u hu ↦ by
    let e₁ : Example31 ℝ := ⟨1, 0, 0, 0⟩
    have hw : ⁅e₁, u⁆ ∈ J := J.lie_mem_right hu
    have hw' : ⁅e₁, ⁅e₁, u⁆⁆ ∈ J := J.lie_mem_right hw
    have h0 := congrArg Example31.x4 (Ideal.isAbelian_iff.mp hJ ⁅e₁, u⁆ hw ⁅e₁, ⁅e₁, u⁆⁆ hw')
    simp only [bracket_x4, bracket_x3, bracket_x2, e₁, one_mul, zero_mul, zero_sub, sub_zero,
      zero_x4] at h0
    exact eq_zero_of_sq_add_sq_eq_zero (by linear_combination -h0)
  intro u hu; obtain ⟨hu2, hu3⟩ := hx23 u hu
  have hu1 : u.x1 = 0 := by simpa using (hx23 _ (J.lie_mem_left hu : ⁅u, ⟨0, 1, 0, 0⟩⁆ ∈ J)).2
  exact Submodule.mem_span_singleton.mpr ⟨u.x4, by ext <;> simp [hu1, hu2, hu3]⟩

/-- Over `ℝ`, `beta ℝ (Example31 ℝ) = 1`. -/
theorem beta_real : beta ℝ (Example31 ℝ) = 1 := by
  rw [eq_beta_iff]
  let e₄ : Example31 ℝ := ⟨0, 0, 0, 1⟩
  have he₄_ne : e₄ ≠ 0 := fun h ↦ one_ne_zero (congrArg Example31.x4 h)
  have hZ_ab : (centerIdeal ℝ (Example31 ℝ)).IsAbelian :=
    Ideal.isAbelian_iff.mpr fun _ hx y _ ↦ (mem_centerIdeal_iff.mp hx).1 y
  have hZ_eq : (centerIdeal ℝ (Example31 ℝ)).toSubmodule = ℝ ∙ e₄ := le_antisymm
    (le_span_e4_of_isAbelian_ideal hZ_ab) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_centerIdeal_iff.mpr ⟨fun _ ↦ by ext <;> simp [e₄], fun _ ↦ by ext <;> simp [e₄]⟩))
  refine ⟨⟨centerIdeal ℝ (Example31 ℝ), hZ_ab, by rw [hZ_eq, finrank_span_singleton he₄_ne]⟩,
    fun B hB ↦ le_trans (Submodule.finrank_mono (le_span_e4_of_isAbelian_ideal hB))
      (finrank_span_singleton_le_one e₄)⟩
end Real
end Example31

/-- The 5-dimensional solvable non-Lie right Leibniz algebra on `F⁵` with nonzero brackets
`[e₁, e₂] = -[e₂, e₁] = e₃`, `[e₁, e₃] = -[e₃, e₁] = -e₂`, `[e₂, e₃] = -[e₃, e₂] = e₄`, and
`[e₁, e₅] = e₄`. -/
@[ext]
structure Example32 (F : Type u) where
  /-- Coordinates `(x1, x2, x3, x4, x5)` with respect to the basis `(e₁, e₂, e₃, e₄, e₅)`. -/
  (x1 x2 x3 x4 x5 : F)

namespace Example32
section CommRing
variable {R : Type u} [CommRing R]

instance instZero : Zero (Example32 R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (Example32 R) :=
  ⟨fun u v ↦ ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4, u.x5 + v.x5⟩⟩
instance instNeg : Neg (Example32 R) := ⟨fun u ↦ ⟨-u.x1, -u.x2, -u.x3, -u.x4, -u.x5⟩⟩
instance instSub : Sub (Example32 R) :=
  ⟨fun u v ↦ ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4, u.x5 - v.x5⟩⟩
instance instSMul : SMul R (Example32 R) :=
  ⟨fun r u ↦ ⟨r * u.x1, r * u.x2, r * u.x3, r * u.x4, r * u.x5⟩⟩
instance instBracket : Bracket (Example32 R) (Example32 R) :=
  ⟨fun u v ↦ ⟨0, u.x3 * v.x1 - u.x1 * v.x3, u.x1 * v.x2 - u.x2 * v.x1,
    u.x2 * v.x3 - u.x3 * v.x2 + u.x1 * v.x5, 0⟩⟩

@[simp] theorem zero_x1 : (0 : Example32 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Example32 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Example32 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Example32 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : Example32 R).x5 = 0 := rfl
@[simp] theorem add_x1 (u v : Example32 R) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_x2 (u v : Example32 R) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] theorem add_x3 (u v : Example32 R) : (u + v).x3 = u.x3 + v.x3 := rfl
@[simp] theorem add_x4 (u v : Example32 R) : (u + v).x4 = u.x4 + v.x4 := rfl
@[simp] theorem add_x5 (u v : Example32 R) : (u + v).x5 = u.x5 + v.x5 := rfl
@[simp] theorem sub_x1 (u v : Example32 R) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp] theorem sub_x2 (u v : Example32 R) : (u - v).x2 = u.x2 - v.x2 := rfl
@[simp] theorem sub_x3 (u v : Example32 R) : (u - v).x3 = u.x3 - v.x3 := rfl
@[simp] theorem sub_x4 (u v : Example32 R) : (u - v).x4 = u.x4 - v.x4 := rfl
@[simp] theorem sub_x5 (u v : Example32 R) : (u - v).x5 = u.x5 - v.x5 := rfl
@[simp] theorem smul_x1 (r : R) (u : Example32 R) : (r • u).x1 = r * u.x1 := rfl
@[simp] theorem smul_x2 (r : R) (u : Example32 R) : (r • u).x2 = r * u.x2 := rfl
@[simp] theorem smul_x3 (r : R) (u : Example32 R) : (r • u).x3 = r * u.x3 := rfl
@[simp] theorem smul_x4 (r : R) (u : Example32 R) : (r • u).x4 = r * u.x4 := rfl
@[simp] theorem smul_x5 (r : R) (u : Example32 R) : (r • u).x5 = r * u.x5 := rfl
@[simp] theorem bracket_x1 (u v : Example32 R) : ⁅u, v⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (u v : Example32 R) : ⁅u, v⁆.x2 = u.x3 * v.x1 - u.x1 * v.x3 := rfl
@[simp] theorem bracket_x3 (u v : Example32 R) : ⁅u, v⁆.x3 = u.x1 * v.x2 - u.x2 * v.x1 := rfl
@[simp] theorem bracket_x4 (u v : Example32 R) :
    ⁅u, v⁆.x4 = u.x2 * v.x3 - u.x3 * v.x2 + u.x1 * v.x5 := rfl
@[simp] theorem bracket_x5 (u v : Example32 R) : ⁅u, v⁆.x5 = 0 := rfl

instance instAddCommGroup : AddCommGroup (Example32 R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (Example32 R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_leibniz _ _ _ := by ext <;> simp <;> ring

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Example32 R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- First coordinate projection on `Example32 R`. -/
@[expose] def c1 : Example32 R →ₗ[R] R := ⟨⟨x1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Second coordinate projection on `Example32 R`. -/
@[expose] def c2 : Example32 R →ₗ[R] R := ⟨⟨x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Third coordinate projection on `Example32 R`. -/
@[expose] def c3 : Example32 R →ₗ[R] R := ⟨⟨x3, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Over any nontrivial commutative ring `R`, `Example32 R` is a non-Lie right Leibniz algebra
(`leibnizKernel R (Example32 R) ≠ ⊥`). -/
theorem leibnizKernel_ne_bot [Nontrivial R] : leibnizKernel R (Example32 R) ≠ ⊥ := by
  rw [Ne, leibnizKernel_eq_bot_iff]; push Not
  exact ⟨⟨1, 0, 0, 0, 1⟩, fun h ↦ by have h4 := congrArg Example32.x4 h; simp at h4⟩

/-- Coordinate linear equivalence `Example32 R ≃ₗ[R] (Fin 5 → R)`. -/
def equivFin5 : Example32 R ≃ₗ[R] (Fin 5 → R) :=
  ⟨⟨⟨fun u ↦ ![u.x1, u.x2, u.x3, u.x4, u.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun f ↦ ⟨f 0, f 1, f 2, f 3, f 4⟩, fun _ ↦ by ext <;> rfl,
    fun _ ↦ by ext i; fin_cases i <;> rfl⟩

variable (R) in
/-- The codimension-one hyperplane ideal `span{e₂, e₃, e₄, e₅} = {u | u.x1 = 0}` of `Example32 R`.
-/
@[expose] def hyperplaneIdeal : Ideal R (Example32 R) where
  toSubmodule := LinearMap.ker c1
  lie_mem_left' := by intro _ _ _; rfl
  lie_mem_right' := by intro _ _ _; rfl

variable (R) in
/-- The 2-dimensional ideal `span{e₄, e₅} = {u | u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0}` of `Example32 R`.
-/
@[expose] def centerHyperplaneIdeal : Ideal R (Example32 R) where
  toSubmodule := LinearMap.ker c1 ⊓ (LinearMap.ker c2 ⊓ LinearMap.ker c3)
  lie_mem_left' := by
    intro u v hu; change u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 at hu
    exact ⟨rfl, by change ⁅u, v⁆.x2 = 0; simp [hu.1, hu.2.2],
      by change ⁅u, v⁆.x3 = 0; simp [hu.1, hu.2.1]⟩
  lie_mem_right' := by
    intro u v hv; change v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0 at hv
    exact ⟨rfl, by change ⁅u, v⁆.x2 = 0; simp [hv.1, hv.2.2],
      by change ⁅u, v⁆.x3 = 0; simp [hv.1, hv.2.1]⟩

/-- `Example32 R` is solvable of derived length at most `3`. -/
theorem isSolvable : IsSolvable R (Example32 R) := by
  have hd1 : derivedSeries R (Example32 R) 1 ≤ (hyperplaneIdeal R).toSubmodule :=
    RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun _ _ _ _ ↦ rfl
  have hd2 : derivedSeries R (Example32 R) 2 ≤ (centerHyperplaneIdeal R).toSubmodule := le_trans
    (RightLeibnizAlgebra.bracketSubmodule_mono hd1 hd1)
    (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha b hb ↦ by
      change a.x1 = 0 at ha; change b.x1 = 0 at hb
      exact ⟨rfl, by change ⁅a, b⁆.x2 = 0; simp [ha, hb], by change ⁅a, b⁆.x3 = 0; simp [ha, hb]⟩)
  refine ⟨3, eq_bot_iff.mpr (le_trans (RightLeibnizAlgebra.bracketSubmodule_mono hd2 hd2) ?_)⟩
  refine RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha _ _ ↦ ?_
  change a.x1 = 0 ∧ a.x2 = 0 ∧ a.x3 = 0 at ha
  rw [Submodule.mem_bot]; ext <;> simp [ha.1, ha.2.1, ha.2.2]
end CommRing

section Field
variable {F : Type u} [Field F]

instance instFiniteDimensional : FiniteDimensional F (Example32 F) :=
  FiniteDimensional.of_injective (equivFin5 (R := F)).toLinearMap (equivFin5 (R := F)).injective

/-- `Example32 F` has dimension `5`. -/
@[simp] theorem finrank_eq : Module.finrank F (Example32 F) = 5 := by
  rw [(equivFin5 (R := F)).finrank_eq, Module.finrank_fin_fun]

private theorem finrank_hyperplaneIdeal :
    Module.finrank F ↥(hyperplaneIdeal F).toSubmodule = 4 := by
  let eN : ↥(hyperplaneIdeal F).toSubmodule ≃ₗ[F] (Fin 4 → F) :=
    ⟨⟨⟨fun u ↦ ![u.1.x2, u.1.x3, u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun f ↦ ⟨⟨0, f 0, f 1, f 2, f 3⟩, rfl⟩,
      fun ⟨u, hu1⟩ ↦ Subtype.ext (by change u.x1 = 0 at hu1; ext <;> simp [hu1]),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
  rw [eN.finrank_eq, Module.finrank_fin_fun]

/-- Over any field `F`, `alpha F (Example32 F) = 3` (achieved by `span{e₃, e₄, e₅}`). -/
theorem alpha_eq : alpha F (Example32 F) = 3 := by
  rw [eq_alpha_iff]
  let W : Submodule F (Example32 F) := LinearMap.ker (c1 (R := F)) ⊓ LinearMap.ker (c2 (R := F))
  have hWlie : ∀ u ∈ W, ∀ v ∈ W, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    change u.x1 = 0 ∧ u.x2 = 0 at hu; change v.x1 = 0 ∧ v.x2 = 0 at hv
    ext <;> simp [hu.1, hu.2, hv.1, hv.2]
  let eW : ↥W ≃ₗ[F] (Fin 3 → F) :=
    ⟨⟨⟨fun u ↦ ![u.1.x3, u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun f ↦ ⟨⟨0, 0, f 0, f 1, f 2⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨u, hu1, hu2⟩ ↦ Subtype.ext (by
        change u.x1 = 0 at hu1; change u.x2 = 0 at hu2; ext <;> simp [hu1, hu2]),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
  refine ⟨⟨Subalgebra.ofSubmoduleOfLieZero W hWlie,
    Subalgebra.isAbelian_ofSubmoduleOfLieZero W hWlie,
    by change Module.finrank F ↥W = 3; rw [eW.finrank_eq, Module.finrank_fin_fun]⟩, fun B hB ↦ ?_⟩
  by_cases hx1 : ∀ u ∈ B, u.x1 = 0
  · have hlt : B.toSubmodule < (hyperplaneIdeal F).toSubmodule := lt_of_le_of_ne hx1 fun heq ↦ by
      have he2 : (⟨0, 1, 0, 0, 0⟩ : Example32 F) ∈ B.toSubmodule :=
        heq.symm ▸ (rfl : (⟨0, 1, 0, 0, 0⟩ : Example32 F) ∈ (hyperplaneIdeal F).toSubmodule)
      have he3 : (⟨0, 0, 1, 0, 0⟩ : Example32 F) ∈ B.toSubmodule :=
        heq.symm ▸ (rfl : (⟨0, 0, 1, 0, 0⟩ : Example32 F) ∈ (hyperplaneIdeal F).toSubmodule)
      have h0 := congrArg Example32.x4 (Subalgebra.isAbelian_iff.mp hB _ he2 _ he3)
      simp at h0
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hHdim := finrank_hyperplaneIdeal (F := F); omega
  · push Not at hx1; obtain ⟨u₀, hu₀B, hu₀1⟩ := hx1
    let φ : ↥B.toSubmodule →ₗ[F] Fin 2 → F :=
      ⟨⟨fun v ↦ ![v.1.x1, v.1.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩
    have hφ : Function.Injective φ := fun v w hvw ↦ by
      have hv1 : v.1.x1 = w.1.x1 := congrFun hvw 0
      have hv4 : v.1.x4 = w.1.x4 := congrFun hvw 1
      have hd1 : (v.1 - w.1).x1 = 0 := sub_eq_zero.mpr hv1
      have h0 := Subalgebra.isAbelian_iff.mp hB u₀ hu₀B (v.1 - w.1) (sub_mem v.2 w.2)
      have hx3 : (v.1 - w.1).x3 = 0 := by
        have h := congrArg Example32.x2 h0
        simp only [bracket_x2, hd1, mul_zero, zero_sub, zero_x2, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀1
      have hx2 : (v.1 - w.1).x2 = 0 := by
        have h := congrArg Example32.x3 h0
        simp only [bracket_x3, hd1, mul_zero, sub_zero, zero_x3] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀1
      have hx5 : (v.1 - w.1).x5 = 0 := by
        have h := congrArg Example32.x4 h0
        simp only [bracket_x4, hx2, hx3, mul_zero, sub_self, zero_add, zero_x4] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀1
      exact Subtype.ext (by
        ext; exacts [hv1, sub_eq_zero.mp hx2, sub_eq_zero.mp hx3, hv4, sub_eq_zero.mp hx5])
    have hle2 : Module.finrank F ↥B.toSubmodule ≤ 2 := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hφ
    omega

/-- The nilradical of `Example32 F` is `hyperplaneIdeal F = span{e₂, e₃, e₄, e₅}`. -/
theorem nilradical_eq : nilradical F (Example32 F) = hyperplaneIdeal F := by
  let N₀ := hyperplaneIdeal F
  have hN₀_nil : N₀.IsNilpotent := by
    have h1 : (idealLowerCentralSeries N₀ 1).toSubmodule ≤ (centerHyperplaneIdeal F).toSubmodule :=
      RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha b hb ↦ by
        change a.x1 = 0 at ha; change b.x1 = 0 at hb
        exact ⟨rfl, by change ⁅a, b⁆.x2 = 0; simp [ha, hb], by change ⁅a, b⁆.x3 = 0; simp [ha, hb]⟩
    refine Ideal.isNilpotent_iff.mpr ⟨2, ?_⟩
    rw [← Ideal.toSubmodule_inj, idealLowerCentralSeries_succ_toSubmodule, Ideal.bot_toSubmodule,
      eq_bot_iff]
    refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono h1 le_top)
      (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun a ha _ _ ↦ ?_)
    change a.x1 = 0 ∧ a.x2 = 0 ∧ a.x3 = 0 at ha
    rw [Submodule.mem_bot]; ext <;> simp [ha.1, ha.2.1, ha.2.2]
  refine le_antisymm ?_ (le_nilradical_of_isNilpotent hN₀_nil)
  intro u hu; change u.x1 = 0
  obtain ⟨m, hm⟩ := Ideal.isNilpotent_iff.mp (isNilpotent_nilradical (R := F) (L := Example32 F))
  let seq : ℕ → Example32 F := fun k ↦
    Nat.rec ⁅(⟨0, 1, 0, 0, 0⟩ : Example32 F), u⁆ (fun _ w ↦ ⁅w, u⁆) k
  have hseq_mem : ∀ k : ℕ, seq k ∈ idealLowerCentralSeries (nilradical F (Example32 F)) k := by
    intro k; induction k with
    | zero => rw [idealLowerCentralSeries_zero]; exact (nilradical F (Example32 F)).lie_mem_right hu
    | succ k ih =>
      rw [← Ideal.mem_toSubmodule, idealLowerCentralSeries_succ_toSubmodule]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule ih hu
  have hseq_inv : ∀ k : ℕ,
      (seq k).x1 = 0 ∧ (seq k).x2 ^ 2 + (seq k).x3 ^ 2 = u.x1 ^ (2 * k + 2) := by
    intro k; induction k with
    | zero => exact ⟨rfl, by simp [seq]⟩
    | succ k ih =>
      refine ⟨rfl, ?_⟩
      have hcalc : (seq (k + 1)).x2 ^ 2 + (seq (k + 1)).x3 ^ 2 =
          ((seq k).x2 ^ 2 + (seq k).x3 ^ 2) * u.x1 ^ 2 := by
        change ⁅seq k, u⁆.x2 ^ 2 + ⁅seq k, u⁆.x3 ^ 2 = _
        simp only [bracket_x2, bracket_x3, ih.1]; ring
      rw [hcalc, ih.2, ← pow_add]; rfl
  have hm0 : seq m = 0 := Ideal.mem_bot.mp (hm ▸ hseq_mem m)
  have hpow : u.x1 ^ (2 * m + 2) = 0 := by
    have h := (hseq_inv m).2.symm; rw [hm0] at h; simpa using h
  by_contra hne; exact pow_ne_zero (2 * m + 2) hne hpow

/-- The nilradical of `Example32 F` has dimension `4`. -/
theorem finrank_nilradical :
    Module.finrank F ↥(nilradical F (Example32 F)).toSubmodule = 4 := by
  rw [nilradical_eq]; exact finrank_hyperplaneIdeal

/-- The center `Z(N)` of the nilradical of `Example32 F` is `centerHyperplaneIdeal F =
span{e₄, e₅}`. -/
theorem idealCenter_nilradical_eq :
    idealCenter (nilradical F (Example32 F)) = centerHyperplaneIdeal F := by
  rw [nilradical_eq]; ext z; rw [mem_idealCenter_iff]
  change (z.x1 = 0 ∧ ∀ m : Example32 F, m.x1 = 0 → ⁅z, m⁆ = 0 ∧ ⁅m, z⁆ = 0) ↔
    z.x1 = 0 ∧ z.x2 = 0 ∧ z.x3 = 0
  refine ⟨fun ⟨hz1, hz⟩ ↦ ⟨hz1, ?_, ?_⟩, fun ⟨hz1, hz2, hz3⟩ ↦ ⟨hz1, fun m hm1 ↦ ⟨?_, ?_⟩⟩⟩
  · simpa [hz1] using congrArg Example32.x4 (hz ⟨0, 0, 1, 0, 0⟩ rfl).1
  · simpa [hz1] using congrArg Example32.x4 (hz ⟨0, 1, 0, 0, 0⟩ rfl).1
  · ext <;> simp [hz1, hz2, hz3, hm1]
  · ext <;> simp [hz1, hz2, hz3, hm1]

/-- The center `Z(N)` of the nilradical of `Example32 F` has dimension `2`. -/
theorem finrank_idealCenter_nilradical :
    Module.finrank F ↥(idealCenter (nilradical F (Example32 F))).toSubmodule = 2 := by
  rw [idealCenter_nilradical_eq]
  let eZ : ↥(centerHyperplaneIdeal F).toSubmodule ≃ₗ[F] (Fin 2 → F) :=
    ⟨⟨⟨fun u ↦ ![u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun f ↦ ⟨⟨0, 0, 0, f 0, f 1⟩, ⟨rfl, rfl, rfl⟩⟩,
      fun ⟨u, hu1, hu2, hu3⟩ ↦ Subtype.ext (by
        change u.x1 = 0 at hu1; change u.x2 = 0 at hu2; change u.x3 = 0 at hu3
        ext <;> simp [hu1, hu2, hu3]),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
  rw [eZ.finrank_eq, Module.finrank_fin_fun]
end Field

section Real
/-- Over `ℝ`, `alpha ℝ (Example32 ℝ) = 3`. -/
theorem alpha_real : alpha ℝ (Example32 ℝ) = 3 := alpha_eq

/-- Every abelian ideal of `Example32 ℝ` is contained in `idealCenter (nilradical ℝ (Example32 ℝ))`
(`= ℝ e₄ + ℝ e₅`). -/
theorem le_idealCenter_nilradical_of_isAbelian_ideal {J : Ideal ℝ (Example32 ℝ)}
    (hJ : J.IsAbelian) : J ≤ idealCenter (nilradical ℝ (Example32 ℝ)) := by
  rw [idealCenter_nilradical_eq]
  have hx23 : ∀ u ∈ J, u.x2 = 0 ∧ u.x3 = 0 := fun u hu ↦ by
    let e₁ : Example32 ℝ := ⟨1, 0, 0, 0, 0⟩
    have hw : ⁅e₁, u⁆ ∈ J := J.lie_mem_right hu
    have hw' : ⁅e₁, ⁅e₁, u⁆⁆ ∈ J := J.lie_mem_right hw
    have h0 := congrArg Example32.x4 (Ideal.isAbelian_iff.mp hJ ⁅e₁, u⁆ hw ⁅e₁, ⁅e₁, u⁆⁆ hw')
    simp only [bracket_x4, bracket_x3, bracket_x2, bracket_x5, bracket_x1, e₁, one_mul, zero_mul,
      zero_sub, sub_zero, add_zero, zero_x4] at h0
    exact eq_zero_of_sq_add_sq_eq_zero (by linear_combination h0)
  intro u hu; obtain ⟨hu2, hu3⟩ := hx23 u hu
  have hu1 : u.x1 = 0 := by simpa using (hx23 _ (J.lie_mem_left hu : ⁅u, ⟨0, 1, 0, 0, 0⟩⁆ ∈ J)).2
  exact ⟨hu1, hu2, hu3⟩

/-- Over `ℝ`, `beta ℝ (Example32 ℝ) = 2`, achieved uniquely by `Z(N(L)) = ℝ e₄ + ℝ e₅`. -/
theorem beta_real : beta ℝ (Example32 ℝ) = 2 := by
  rw [eq_beta_iff]
  refine ⟨⟨idealCenter (nilradical ℝ (Example32 ℝ)),
    isAbelian_idealCenter (nilradical ℝ (Example32 ℝ)), finrank_idealCenter_nilradical⟩,
    fun B hB ↦ le_trans (Submodule.finrank_mono
      (Ideal.toSubmodule_le_toSubmodule.mpr (le_idealCenter_nilradical_of_isAbelian_ideal hB)))
      finrank_idealCenter_nilradical.le⟩
end Real
end Example32

end Examples

end Papers.arxiv_2105_06797
