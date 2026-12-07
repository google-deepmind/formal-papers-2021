module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reemon Spector, "On the Smallest
   Non-trivial Action of SAut(Fn) for Small n", arXiv:2108.13152,
   https://arxiv.org/abs/2108.13152. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13152.RankFour
public import Papers.arxiv_2108_13152.RankThree
public import Papers.arxiv_2108_13152.SmallRanks
public import Papers.arxiv_2108_13152.SubgroupRestrictions

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm

/-!
# Genuine-Carrier Counterexamples for Compiled-Source Discrepancies

This module formalizes genuine-carrier counterexamples witnessing the minor mathematical
discrepancies in the compiled text of Reemon Spector, *"On the Smallest Non-trivial Action of
$\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`,
`main.tex`), all proved unconditionally under standard Lean axioms:

1. **Non-injectivity of rank-$2$ abelianization maps**: inner conjugation
   `MulAut.conj (FreeGroup.of 0)` defines a nontrivial element `innerZeroTwo` of
   $\mathrm{SAut}(F_2)$ lying in the kernel of both $\mathrm{ab}_+ : \mathrm{SAut}(F_2) \to
   \mathrm{SL}_2(\mathbb{Z})$ (`not_injective_specialAutToSL_two`) and
   $\mathrm{ab} : \mathrm{Aut}(F_2) \to \mathrm{GL}_2(\mathbb{Z})$ (`not_injective_abGLHom_two`).
2. **Rank-$2$ counterexample and $A_3$ ordered-pair non-transitivity**:
   - At $n = 2$, the subgroup $\langle D_2', \rho_{01} \rangle$ is a proper subgroup of
     $\mathrm{SAut}(F_2)$ (`sup_evenSignedPerm_rho_ne_top_two`), and there exist two distinct
     homomorphisms $\psi_1 \ne \psi_2 : \mathrm{SAut}(F_2) \to S_3$ agreeing on both $D_2'$ and
     $\rho_{01}$ (`exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two`).
   - At $n = 3$, $A_3$ does not act transitively on ordered pairs of distinct indices: no element
     of $A_3$ maps $(0, 1)$ to $(1, 0)$ (`not_exists_alt_three_swap_zero_one`).
3. **Small-rank nontrivial actions of degree $< 18$**: for $n \in \{2, 3, 4\}$,
   $\mathrm{SAut}(F_n)$ admits nontrivial finite actions of cardinalities $2$, $7$, and $8$,
   witnessing that the rank hypothesis $n \ge 5$ is indispensable for ruling out nontrivial
   actions on fewer than $18$ elements (`nontrivial_small_rank_actions_lt_eighteen`,
   `not_forall_rank_action_lt_eighteen_trivial`).

## Main declarations

- `Papers.arxiv_2108_13152.innerZeroTwo`,
  `Papers.arxiv_2108_13152.innerZeroTwo_ne_one`,
  `Papers.arxiv_2108_13152.specialAutToSL_innerZeroTwo`,
  `Papers.arxiv_2108_13152.not_injective_specialAutToSL_two`,
  `Papers.arxiv_2108_13152.not_injective_abGLHom_two`
- `Papers.arxiv_2108_13152.sup_evenSignedPerm_rho_ne_top_two`,
  `Papers.arxiv_2108_13152.exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two`,
  `Papers.arxiv_2108_13152.not_exists_alt_three_swap_zero_one`
- `Papers.arxiv_2108_13152.nontrivial_small_rank_actions_lt_eighteen`,
  `Papers.arxiv_2108_13152.not_forall_rank_action_lt_eighteen_trivial`

## Source correspondence

- `main.tex`:
  - Proof of Proposition 3.2 (``, `main.tex:135, 143`): `not_injective_abGLHom_two`,
    `not_injective_specialAutToSL_two`.
  - Statement and proof of Lemma 3.4 (``, `main.tex:157-170`):
    `sup_evenSignedPerm_rho_ne_top_two`,
    `exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two`,
    `not_exists_alt_three_swap_zero_one`.
  - Statement of Corollary 3.12 (``, `main.tex:257-260`):
    `nontrivial_small_rank_actions_lt_eighteen`,
    `not_forall_rank_action_lt_eighteen_trivial`.

## Formalization Notes

- **Proposition 3.2 proof (`main.tex:135, 143`)**: The compiled proof states that for $n = 2$ the
  canonical abelianization $\mathrm{Aut}(F_2) \twoheadrightarrow \mathrm{GL}_2(\mathbb{Z})$ is an
  isomorphism (attributing this to Nielsen, whereas Nielsen proved that $\mathrm{Out}(F_2) \to
  \mathrm{GL}_2(\mathbb{Z})$ is an isomorphism); inner automorphisms $\mathrm{Inn}(F_2) \cong F_2$
  form a nontrivial kernel (`not_injective_abGLHom_two`, `not_injective_specialAutToSL_two`).
- **Lemma 3.4 (`main.tex:157-170`)**: The statement omits $n \ge 3$ (failing at $n = 2$,
  `exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two`), and the proof invokes transitivity of
  $A_n$ on ordered distinct pairs $(i, j)$ (failing at $n = 3$,
  `not_exists_alt_three_swap_zero_one`).
- **Corollary 3.12 (`main.tex:257-260`)**: The displayed corollary omits the standing bound
  $n \ge 5$ suggested by its label ``; ranks $n \in \{2, 3, 4\}$ admit nontrivial
  actions of degrees $2$, $7$, and $8$ (`nontrivial_small_rank_actions_lt_eighteen`).
-/

public section

namespace Papers.arxiv_2108_13152

/-! ### Non-Injectivity of Rank-$2$ Abelianization Homomorphisms -/

/-- The inner automorphism conjugating $F_2$ by its first basis generator `FreeGroup.of 0`, viewed
as an element of $\mathrm{SAut}(F_2)$. -/
noncomputable def innerZeroTwo : FreeGroup.specialAut 2 :=
  ⟨MulAut.conj (FreeGroup.of 0), FreeGroup.conj_mem_specialAut (FreeGroup.of 0)⟩

lemma innerZeroTwo_def :
    innerZeroTwo =
      ⟨MulAut.conj (FreeGroup.of 0), FreeGroup.conj_mem_specialAut (FreeGroup.of 0)⟩ := by
  rfl

@[simp, grind =]
theorem coe_innerZeroTwo :
    (innerZeroTwo : MulAut (FreeGroup (Fin 2))) = MulAut.conj (FreeGroup.of 0) := by
  rfl

/-- Conjugation by `FreeGroup.of 0` is a nontrivial element of $\mathrm{SAut}(F_2)$. -/
theorem innerZeroTwo_ne_one : innerZeroTwo ≠ 1 := by
  intro h1
  have hconj : (MulAut.conj (FreeGroup.of (0 : Fin 2)) : MulAut (FreeGroup (Fin 2))) = 1 :=
    congrArg Subtype.val h1
  have hof : FreeGroup.of (0 : Fin 2) = 1 :=
    FreeGroup.conj_injective_two (hconj.trans (_root_.map_one MulAut.conj).symm)
  have hw := congrArg FreeGroup.toWord hof
  simp at hw

/-- The nontrivial inner automorphism `innerZeroTwo` lies in the kernel of
$\mathrm{ab}_+ : \mathrm{SAut}(F_2) \to \mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =]
theorem specialAutToSL_innerZeroTwo :
    FreeGroup.specialAutToSL 2 innerZeroTwo = 1 := by
  ext i j
  rw [FreeGroup.coe_specialAutToSL, coe_innerZeroTwo, FreeGroup.abMatrix_conj]
  rfl

/-- The special abelianization homomorphism $\mathrm{SAut}(F_2) \to \mathrm{SL}_2(\mathbb{Z})$ is
not injective. -/
theorem not_injective_specialAutToSL_two :
    ¬ Function.Injective (FreeGroup.specialAutToSL 2) := by
  intro hinj
  exact innerZeroTwo_ne_one (hinj (by rw [specialAutToSL_innerZeroTwo, map_one]))

/-- The abelianization homomorphism $\mathrm{Aut}(F_2) \to \mathrm{GL}_2(\mathbb{Z})$ is not
injective. -/
theorem not_injective_abGLHom_two :
    ¬ Function.Injective (FreeGroup.abGLHom 2) := by
  intro hinj
  have h1 : FreeGroup.abGLHom 2 (MulAut.conj (FreeGroup.of (0 : Fin 2))) = 1 := by
    ext i j
    rw [FreeGroup.coe_abGLHom, FreeGroup.abMatrix_conj]
    rfl
  have hconj : (MulAut.conj (FreeGroup.of (0 : Fin 2)) : MulAut (FreeGroup (Fin 2))) = 1 :=
    hinj (h1.trans (_root_.map_one (FreeGroup.abGLHom 2)).symm)
  exact innerZeroTwo_ne_one (Subtype.ext hconj)

/-! ### Rank-$2$ Failure of $(D_n', \rho_{01})$ Uniqueness and $A_3$ Ordered-Pair Orbit Failure -/

private lemma alt_two_eq_one (σ : Equiv.Perm (Fin 2)) (hσ : σ ∈ alternatingGroup (Fin 2)) :
    σ = 1 := by
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
  have h01_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h01_cases (σ 0) with h0 | h0
  · refine Equiv.ext fun k ↦ ?_
    rcases h01_cases k with rfl | rfl
    · exact h0
    · rcases h01_cases (σ 1) with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · have h1 : σ 1 = 0 := by
      rcases h01_cases (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    have hswap : σ = Equiv.swap 0 1 := by
      refine Equiv.ext fun k ↦ ?_
      rcases h01_cases k with rfl | rfl
      · exact h0
      · exact h1
    rw [hswap, Equiv.Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)

private lemma toSLModTwo_evenSignedPerm_two {g : FreeGroup.specialAut 2}
    (hg : g ∈ FreeGroup.evenSignedPermSubgroup 2) :
    FreeGroup.toSLModTwo 2 g = 1 := by
  obtain ⟨σ, ε, hσ, _, hge⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp hg
  have hσ1 : σ = Equiv.refl (Fin 2) := alt_two_eq_one σ hσ
  subst hσ1
  ext i j
  rw [FreeGroup.coe_toSLModTwo, hge, Matrix.map_apply, FreeGroup.abMatrix_apply,
    FreeGroup.signedPermAut_of, Equiv.refl_apply, Matrix.SpecialLinearGroup.coe_one]
  by_cases hij : j = i
  · subst hij
    rw [Matrix.one_apply_eq]
    cases ε j
    · change Int.castRingHom (ZMod 2) (FreeGroup.expSum j (FreeGroup.of j)⁻¹) = 1
      rw [FreeGroup.expSum_inv, FreeGroup.expSum_of_self]
      decide
    · change Int.castRingHom (ZMod 2) (FreeGroup.expSum j (FreeGroup.of j)) = 1
      rw [FreeGroup.expSum_of_self]
      rfl
  · rw [Matrix.one_apply_ne (Ne.symm hij)]
    cases ε j
    · change Int.castRingHom (ZMod 2) (FreeGroup.expSum i (FreeGroup.of j)⁻¹) = 0
      rw [FreeGroup.expSum_inv, FreeGroup.expSum_of_ne hij, neg_zero, map_zero]
    · change Int.castRingHom (ZMod 2) (FreeGroup.expSum i (FreeGroup.of j)) = 0
      rw [FreeGroup.expSum_of_ne hij, map_zero]

private def lowerTriSLModTwo : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) where
  carrier := { M | M.1 0 1 = 0 }
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1) 0 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    simp
  inv_mem' {A} hA := by
    revert A
    decide

/-- At rank $n = 2$, the subgroup generated by $D_2'$ and $\rho_{01}$ is strictly smaller than
$\mathrm{SAut}(F_2)$. -/
theorem sup_evenSignedPerm_rho_ne_top_two :
    FreeGroup.evenSignedPermSubgroup 2 ⊔ Subgroup.zpowers (rhoZeroOne (by decide)) ≠ ⊤ := by
  intro htop
  have hle :
      FreeGroup.evenSignedPermSubgroup 2 ⊔ Subgroup.zpowers (rhoZeroOne (by decide)) ≤
        lowerTriSLModTwo.comap (FreeGroup.toSLModTwo 2) := by
    refine sup_le ?_ ?_
    · intro g hg
      rw [Subgroup.mem_comap, toSLModTwo_evenSignedPerm_two hg]
      exact lowerTriSLModTwo.one_mem
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap, rhoZeroOne_def, toSLModTwo_rhoTransvection]
      change (Matrix.SpecialLinearGroup.transvection _ (1 : ZMod 2)).1 0 1 = 0
      decide
  have hmem_top :
      FreeGroup.rhoTransvection (by decide : (1 : Fin 2) ≠ 0) ∈
        (⊤ : Subgroup (FreeGroup.specialAut 2)) :=
    Subgroup.mem_top _
  rw [← htop] at hmem_top
  have hlow := hle hmem_top
  rw [Subgroup.mem_comap, toSLModTwo_rhoTransvection] at hlow
  have hlow' :
      (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)).1 0 1 =
        0 := hlow
  revert hlow'
  decide

/-- At rank $n = 2$ and degree $m = 3$, a permutation homomorphism out of $\mathrm{SAut}(F_2)$ is
not uniquely determined by its restriction to $D_2'$ and its value on $\rho_{01}$. -/
theorem exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two :
    ∃ (α : FreeGroup.evenSignedPermSubgroup 2 →* Equiv.Perm (Fin 3))
      (τ : Equiv.Perm (Fin 3))
      (ψ₁ ψ₂ : FreeGroup.specialAut 2 →* Equiv.Perm (Fin 3)),
      ψ₁ ≠ ψ₂ ∧
      ψ₁.comp (FreeGroup.evenSignedPermSubgroup 2).subtype = α ∧
      ψ₁ (rhoZeroOne (by decide)) = τ ∧
      ψ₂.comp (FreeGroup.evenSignedPermSubgroup 2).subtype = α ∧
      ψ₂ (rhoZeroOne (by decide)) = τ := by
  let e3 : { v : Fin 2 → ZMod 2 // v ≠ 0 } ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (card_nonzeroVec_modTwo 2)
  let ψ₁ : FreeGroup.specialAut 2 →* Equiv.Perm (Fin 3) :=
    e3.permCongrHom.toMonoidHom.comp (slModTwoNonzeroAction 2)
  let τ : Equiv.Perm (Fin 3) := ψ₁ (rhoZeroOne (by decide))
  let ψ₂ : FreeGroup.specialAut 2 →* Equiv.Perm (Fin 3) :=
    (MulAut.conj τ).toMonoidHom.comp ψ₁
  have hψ₁_D : ψ₁.comp (FreeGroup.evenSignedPermSubgroup 2).subtype = 1 := by
    refine MonoidHom.ext fun g ↦ ?_
    have hg : slModTwoNonzeroAction 2 g.1 = 1 := by
      ext v : 2
      rw [slModTwoNonzeroAction_apply_coe, toSLModTwo_evenSignedPerm_two g.2]
      simp
    dsimp only [ψ₁, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply]
    rw [hg, map_one]
  have hψ₂_D : ψ₂.comp (FreeGroup.evenSignedPermSubgroup 2).subtype = 1 := by
    refine MonoidHom.ext fun g ↦ ?_
    have hg1 : ψ₁ g.1 = 1 := DFunLike.congr_fun hψ₁_D g
    dsimp only [ψ₂, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply]
    rw [hg1, map_one]
  have hψ₂_rho : ψ₂ (rhoZeroOne (by decide)) = τ := by
    dsimp only [ψ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [MulAut.conj_apply]
    change τ * τ * τ⁻¹ = τ
    exact mul_inv_cancel_right τ τ
  refine ⟨1, τ, ψ₁, ψ₂, ?_, hψ₁_D, rfl, hψ₂_D, hψ₂_rho⟩
  intro h12
  let ρ₀₁ : FreeGroup.specialAut 2 := rhoZeroOne (by decide)
  let ρ₁₀ : FreeGroup.specialAut 2 := FreeGroup.rhoTransvection (by decide : (1 : Fin 2) ≠ 0)
  have hval : ψ₁ ρ₁₀ = ψ₂ ρ₁₀ := DFunLike.congr_fun h12 ρ₁₀
  dsimp only [ψ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hval
  rw [MulAut.conj_apply] at hval
  have hcomm_fin3 : τ * ψ₁ ρ₁₀ = ψ₁ ρ₁₀ * τ := by
    calc τ * ψ₁ ρ₁₀ = (τ * ψ₁ ρ₁₀ * τ⁻¹) * τ := by rw [inv_mul_cancel_right]
      _ = ψ₁ ρ₁₀ * τ := by rw [← hval]
  have hcomm_vec :
      slModTwoNonzeroAction 2 ρ₀₁ * slModTwoNonzeroAction 2 ρ₁₀ =
        slModTwoNonzeroAction 2 ρ₁₀ * slModTwoNonzeroAction 2 ρ₀₁ := by
    apply e3.permCongrHom.injective
    simpa [ψ₁, τ, ρ₀₁, map_mul] using hcomm_fin3
  let v₀ : { v : Fin 2 → ZMod 2 // v ≠ 0 } :=
    ⟨![1, 0], fun h0 ↦ absurd (congrFun h0 0) (by decide)⟩
  have hv := congrArg (fun w : { v : Fin 2 → ZMod 2 // v ≠ 0 } ↦ w.1 0)
    (DFunLike.congr_fun hcomm_vec v₀)
  simp only [Equiv.Perm.mul_apply, slModTwoNonzeroAction_apply_coe, ρ₀₁, ρ₁₀,
    rhoZeroOne_def, toSLModTwo_rhoTransvection] at hv
  change (((Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0)
      (1 : ZMod 2)).1.mulVec
    ((Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
      (1 : ZMod 2)).1.mulVec ![1, 0])) 0) =
    (((Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
      (1 : ZMod 2)).1.mulVec
    ((Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0)
      (1 : ZMod 2)).1.mulVec ![1, 0])) 0) at hv
  revert hv
  decide

/-- The alternating group $A_3$ is not transitive on ordered pairs of distinct indices: no element
of $A_3$ swaps $0$ and $1$. -/
theorem not_exists_alt_three_swap_zero_one :
    ¬ ∃ σ : alternatingGroup (Fin 3), σ.1 0 = 1 ∧ σ.1 1 = 0 := by
  decide

/-! ### Small-Rank Nontrivial Actions Below Degree $18$ -/

/-- For ranks $n \in \{2, 3, 4\}$, $\mathrm{SAut}(F_n)$ admits nontrivial finite actions of
cardinalities $2$, $7$, and $8$ respectively, each strictly less than $18$. -/
theorem nontrivial_small_rank_actions_lt_eighteen :
    NontrivialActionCard 2 2 ∧ NontrivialActionCard 3 7 ∧ NontrivialActionCard 4 8 :=
  ⟨nontrivialActionCard_two_two, nontrivialActionCard_three_seven,
    nontrivialActionCard_four_eight⟩

/-- It is not true for arbitrary rank $n$ that every action of $\mathrm{SAut}(F_n)$ on fewer than
$18$ elements is trivial (witnessed at $n \in \{2, 3, 4\}$). -/
theorem not_forall_rank_action_lt_eighteen_trivial :
    ¬ ∀ (n m : ℕ), m < 18 → ¬ NontrivialActionCard n m := by
  intro h
  exact h 2 2 (by decide) nontrivialActionCard_two_two

end Papers.arxiv_2108_13152
