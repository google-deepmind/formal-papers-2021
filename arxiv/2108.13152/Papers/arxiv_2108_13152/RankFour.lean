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

public import Papers.arxiv_2108_13152.SubgroupRestrictions

import PaperLib.GroupTheory.SpecificGroups.SteinbergModTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Smallest Nontrivial Action of $\mathrm{SAut}(F_4)$

This module formalizes the rank-$4$ case of Proposition 3.3 from Reemon Spector,
*"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`, `main.tex`), proved unconditionally under
standard Lean axioms:

- **Upper bound ($m = 8$)**: $\mathrm{SAut}(F_4)$ acts nontrivially on $8$ points via the mod-$2$
  abelianization $\mathrm{SAut}(F_4) \to \mathrm{SL}_4(\mathbb{F}_2)$ composed with an explicit
  embedding $\mathrm{SL}_4(\mathbb{F}_2) \simeq^* \mathrm{St}_4(\mathbb{F}_2) \to
  \mathrm{Sym}(\mathrm{Fin}\,8)$ realizing the exceptional isomorphism
  $\mathrm{SL}_4(\mathbb{F}_2) \cong A_8$.
- **Lower bound ($m < 8$)**: Every action of $\mathrm{SAut}(F_4)$ on fewer than $8$ points is
  trivial. Perfection of $\mathrm{SAut}(F_4)$ reduces any action on fewer than $8$ points to a
  homomorphism $\psi : \mathrm{SAut}(F_4) \to A_7$. Comparing $|D_4'| = 96$ with $|A_7| = 2520$
  forces $4 \mid |\ker(\psi|_{D_4'})|$:
  1. If $\ker(\psi|_{D_4'})$ projects nontrivially to $A_4$, normality in $A_4$ produces an
     element lifting $(0\,1)(2\,3)$ in $\ker \psi$, whose conjugation of $\rho_{02}$ commutes
     with $\rho_{23}$ and forces $\psi(\rho_{03}) = 1$, whence $\psi = 1$.
  2. Otherwise $\ker(\psi|_{D_4'})$ lies in the even-sign subgroup $(\mathbb{Z}/2\mathbb{Z})^3$
     and has order at least $4$, so it contains a double sign flip $w_{ab}^2$; $A_4$-conjugation
     then places all of $(\mathbb{Z}/2\mathbb{Z})^3$ in $\ker \psi$, factoring $\psi$ through
     $\mathrm{SL}_4(\mathbb{F}_2)$, which admits only the trivial homomorphism to $A_7$ since
     $|\mathrm{SL}_4(\mathbb{F}_2)| = 20160 \nmid 2520$.
- **Minimum degree**: `smallestActionCard 4 = 8`.

## Main declarations

- `Papers.arxiv_2108_13152.nontrivialActFour`,
  `Papers.arxiv_2108_13152.nontrivialActFour_ne_one`,
  `Papers.arxiv_2108_13152.nontrivialActionCard_four_eight`
- `Papers.arxiv_2108_13152.hom_specialAut_four_to_alt_seven_eq_one`,
  `Papers.arxiv_2108_13152.hom_specialAut_four_fin_eq_one_of_lt`,
  `Papers.arxiv_2108_13152.hom_specialAut_four_eq_one_of_card_lt`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_four_of_card_lt`,
  `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_four_of_enatCard_lt`
- `Papers.arxiv_2108_13152.smallestActionCard_four`,
  `Papers.arxiv_2108_13152.isLeast_nontrivialActionCard_four`

## Source correspondence

- `main.tex`: Proposition 3.3 (``, lines 146–153),
  rank $n = 4$, together with Lemma 3.3 of Baumeister–Kielak–Pierro cited therein.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Explicit Action of $\mathrm{SAut}(F_4)$ on $8$ Points via $\mathrm{St}_4(\mathbb{F}_2)$ -/

private def sl4GenFun (i j : Fin 4) : Fin 8 → Fin 8 :=
  match i, j with
  | 0, 1 => ![1, 0, 3, 2, 5, 4, 7, 6]
  | 0, 2 => ![6, 7, 5, 4, 3, 2, 0, 1]
  | 0, 3 => ![2, 3, 0, 1, 7, 6, 5, 4]
  | 1, 0 => ![1, 0, 4, 6, 2, 7, 3, 5]
  | 1, 2 => ![2, 4, 0, 7, 1, 6, 5, 3]
  | 1, 3 => ![5, 7, 6, 4, 3, 0, 2, 1]
  | 2, 0 => ![7, 5, 6, 4, 3, 1, 2, 0]
  | 2, 1 => ![3, 2, 1, 0, 7, 6, 5, 4]
  | 2, 3 => ![1, 0, 3, 2, 6, 7, 4, 5]
  | 3, 0 => ![4, 2, 1, 7, 0, 6, 5, 3]
  | 3, 1 => ![7, 6, 5, 4, 3, 2, 1, 0]
  | 3, 2 => ![1, 0, 4, 5, 2, 3, 7, 6]
  | _, _ => id

private lemma sl4GenFun_inv :
    ∀ i j : Fin 4, ∀ x : Fin 8, sl4GenFun i j (sl4GenFun i j x) = x := by
  decide

private def sl4Gen {i j : Fin 4} (_hij : i ≠ j) : Equiv.Perm (Fin 8) :=
  ⟨sl4GenFun i j, sl4GenFun i j, sl4GenFun_inv i j, sl4GenFun_inv i j⟩

private lemma sl4Gen_sq {i j : Fin 4} (hij : i ≠ j) : sl4Gen hij * sl4Gen hij = 1 := by
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq]
  exact sl4GenFun_inv i j x

private lemma sl4GenFun_comm :
    ∀ i j k l : Fin 4, i ≠ j → k ≠ l → j ≠ k → i ≠ l →
      ∀ x : Fin 8, sl4GenFun i j (sl4GenFun k l x) = sl4GenFun k l (sl4GenFun i j x) := by
  decide

private lemma sl4Gen_comm {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) : Commute (sl4Gen hij) (sl4Gen hkl) := by
  rw [commute_iff_eq]
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  exact sl4GenFun_comm i j k l hij hkl hjk hil x

private lemma sl4GenFun_chev :
    ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ∀ x : Fin 8,
      sl4GenFun i j (sl4GenFun j k (sl4GenFun i j (sl4GenFun j k x))) = sl4GenFun i k x := by
  decide

private lemma sl4Gen_chevalley {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅sl4Gen hij, sl4Gen hjk⁆ = sl4Gen hik := by
  rw [commutatorElement_def, inv_eq_of_mul_eq_one_right (sl4Gen_sq hij),
    inv_eq_of_mul_eq_one_right (sl4Gen_sq hjk)]
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  exact sl4GenFun_chev i j k hij hjk hik x

/-- Nontrivial permutation representation $\mathrm{SAut}(F_4) \to \mathrm{Sym}(\mathrm{Fin}\,8)$
factoring through $\mathrm{SL}_4(\mathbb{F}_2) \simeq^* \mathrm{St}_4(\mathbb{F}_2)$ via the
exceptional embedding $\mathrm{SL}_4(\mathbb{F}_2) \cong A_8 \le \mathrm{Sym}(\mathrm{Fin}\,8)$. -/
noncomputable def nontrivialActFour : FreeGroup.specialAut 4 →* Equiv.Perm (Fin 8) :=
  ((TauCeti.UnstableSteinbergGroup.liftModTwo sl4Gen sl4Gen_sq sl4Gen_comm sl4Gen_chevalley).comp
    (TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv (n := 4) (by omega)).symm.toMonoidHom).comp
    (FreeGroup.toSLModTwo 4)

/-- Explicit evaluation witnessing that `nontrivialActFour` moves $0 \in \mathrm{Fin}\,8$ to $1$
under $\rho_{01}$. -/
@[simp, grind =]
theorem nontrivialActFour_rhoZeroOne_zero :
    nontrivialActFour (rhoZeroOne (by decide : 2 ≤ 4)) 0 = 1 := by
  let h01 : (0 : Fin 4) ≠ 1 := by decide
  rw [rhoZeroOne_def]
  change TauCeti.UnstableSteinbergGroup.liftModTwo sl4Gen sl4Gen_sq sl4Gen_comm sl4Gen_chevalley
    ((TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv (n := 4) (by omega)).symm
      (FreeGroup.toSLModTwo 4 (FreeGroup.rhoTransvection h01))) 0 = 1
  rw [toSLModTwo_rhoTransvection h01]
  have hsymm :
      (TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv (n := 4) (by omega)).symm
        (Matrix.SpecialLinearGroup.transvection h01.symm (1 : ZMod 2)) =
      TauCeti.IndexedSteinbergGroup.gen h01.symm (1 : ZMod 2) := by
    rw [MulEquiv.symm_apply_eq, TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv_apply,
      TauCeti.UnstableSteinbergGroup.toSLModTwo_gen]
  rw [hsymm, TauCeti.UnstableSteinbergGroup.liftModTwo_gen_one]
  decide

/-- The permutation representation `nontrivialActFour` of $\mathrm{SAut}(F_4)$ on $8$ points is
nontrivial. -/
theorem nontrivialActFour_ne_one : nontrivialActFour ≠ 1 := by
  intro h1
  have h0 := congrArg (fun f : Equiv.Perm (Fin 8) ↦ f 0)
    (DFunLike.congr_fun h1 (rhoZeroOne (by decide : 2 ≤ 4)))
  rw [nontrivialActFour_rhoZeroOne_zero, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq] at h0
  exact absurd h0 (by decide)

/-- $\mathrm{SAut}(F_4)$ admits a nontrivial action on a finite set of cardinality $8$. -/
theorem nontrivialActionCard_four_eight : NontrivialActionCard 4 8 :=
  (nontrivialActionCard_def 4 8).mpr ⟨nontrivialActFour, nontrivialActFour_ne_one⟩

/-! ### Kernel Analysis on $D_4'$ and Triviality Below Degree $8$ -/

private lemma evenSignedPermProj_four_spec (x : FreeGroup.evenSignedPermSubgroup 4) :
    ∃ ε : Fin 4 → Bool,
      Even (Finset.univ.filter fun i : Fin 4 ↦ ε i = false).card ∧
      x.1.1 = FreeGroup.signedPermAut (evenSignedPermProj 4 x).1 ε := by
  let h := FreeGroup.mem_evenSignedPermSubgroup_iff.mp x.2
  rw [evenSignedPermProj_def]
  exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩

private lemma conj_rhoTransvection_evenSignedPerm (x : FreeGroup.evenSignedPermSubgroup 4)
    {i j : Fin 4} (hij : i ≠ j) :
    let hσ : (evenSignedPermProj 4 x).1 i ≠ (evenSignedPermProj 4 x).1 j :=
      (evenSignedPermProj 4 x).1.injective.ne hij
    x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹ = FreeGroup.rhoTransvection hσ ∨
    x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹ = (FreeGroup.rhoTransvection hσ)⁻¹ ∨
    x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹ = FreeGroup.lambdaTransvection hσ ∨
    x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹ = (FreeGroup.lambdaTransvection hσ)⁻¹ := by
  intro hσ
  obtain ⟨ε, _, hx⟩ := evenSignedPermProj_four_spec x
  let σ := (evenSignedPermProj 4 x).1
  have hinv_of : ∀ m : Fin 4,
      (x.1.1)⁻¹ (FreeGroup.of (σ m)) = if ε m then FreeGroup.of m else (FreeGroup.of m)⁻¹ := by
    intro m
    have hfwd :
        x.1.1 (if ε m then FreeGroup.of m else (FreeGroup.of m)⁻¹) = FreeGroup.of (σ m) := by
      rw [hx]
      cases hm : ε m <;> simp [σ, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hm]
    calc (x.1.1)⁻¹ (FreeGroup.of (σ m))
        = ((x.1.1)⁻¹ * x.1.1) (if ε m then FreeGroup.of m else (FreeGroup.of m)⁻¹) := by
            rw [MulAut.mul_apply, hfwd]
      _ = if ε m then FreeGroup.of m else (FreeGroup.of m)⁻¹ := by simp
  have heval : ∀ (t : FreeGroup.specialAut 4),
      (∀ k : Fin 4, (x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹).1 (FreeGroup.of k) =
        t.1 (FreeGroup.of k)) →
      x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹ = t := fun t ht ↦
    Subtype.ext (FreeGroup.mulAut_ext_of ht)
  have hne_step : ∀ k : Fin 4, k ≠ σ i →
      (x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹).1 (FreeGroup.of k) = FreeGroup.of k := by
    intro k hk
    have hmk : σ⁻¹ k ≠ i := fun h ↦ hk (by rw [← h, Equiv.Perm.inv_def, σ.apply_symm_apply])
    have hk_eq : k = σ (σ⁻¹ k) := by simp [Equiv.Perm.inv_def]
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply, MulAut.mul_apply]
    conv_lhs => arg 2; arg 2; rw [hk_eq, hinv_of (σ⁻¹ k)]
    cases hε : ε (σ⁻¹ k)
    · simp only [Bool.false_eq_true, ↓reduceIte, _root_.map_inv,
        FreeGroup.rhoTransvection_of_ne hij hmk]
      rw [hx, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hε]
      simp [σ, Equiv.Perm.inv_def]
    · simp only [↓reduceIte, FreeGroup.rhoTransvection_of_ne hij hmk]
      rw [hx, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hε]
      simp [σ, Equiv.Perm.inv_def]
  have hi_eq : (x.1 * FreeGroup.rhoTransvection hij * x.1⁻¹).1 (FreeGroup.of (σ i)) =
      if ε i then
        (if ε j then FreeGroup.of (σ i) * FreeGroup.of (σ j)
          else FreeGroup.of (σ i) * (FreeGroup.of (σ j))⁻¹)
      else
        (if ε j then (FreeGroup.of (σ j))⁻¹ * FreeGroup.of (σ i)
          else FreeGroup.of (σ j) * FreeGroup.of (σ i)) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply, MulAut.mul_apply,
      hinv_of i]
    cases hεi : ε i <;> cases hεj : ε j <;>
      simp [σ, hx, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hεi, hεj]
  cases hεi : ε i <;> cases hεj : ε j
  · right; right; left
    refine heval _ fun k ↦ ?_
    by_cases hk : k = σ i
    · subst hk; rw [hi_eq]; simp [σ, hεi, hεj, FreeGroup.lambdaTransvection_of_left]
    · rw [hne_step k hk, FreeGroup.lambdaTransvection_of_ne hσ hk]
  · right; right; right
    refine heval _ fun k ↦ ?_
    by_cases hk : k = σ i
    · subst hk; rw [hi_eq]; simp [σ, hεi, hεj, MulAut.inv_def,
        FreeGroup.lambdaTransvection_symm_of_left]
    · rw [hne_step k hk, Subgroup.coe_inv, MulAut.inv_def,
        FreeGroup.lambdaTransvection_symm_of_ne hσ hk]
  · right; left
    refine heval _ fun k ↦ ?_
    by_cases hk : k = σ i
    · subst hk; rw [hi_eq]; simp [σ, hεi, hεj, MulAut.inv_def,
        FreeGroup.rhoTransvection_symm_of_left]
    · rw [hne_step k hk, Subgroup.coe_inv, MulAut.inv_def,
        FreeGroup.rhoTransvection_symm_of_ne hσ hk]
  · left
    refine heval _ fun k ↦ ?_
    by_cases hk : k = σ i
    · subst hk; rw [hi_eq]; simp [σ, hεi, hεj, FreeGroup.rhoTransvection_of_left]
    · rw [hne_step k hk, FreeGroup.rhoTransvection_of_ne hσ hk]

private lemma exists_double_transp_of_normal_alt_four (M : Subgroup (alternatingGroup (Fin 4)))
    (hconj : ∀ g ∈ M, ∀ c : alternatingGroup (Fin 4), c * g * c⁻¹ ∈ M) (hM : M ≠ ⊥) :
    (⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 1, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩ : alternatingGroup (Fin 4)) ∈ M := by
  let v0 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 1, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩
  change v0 ∈ M
  let v1 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 2, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩
  let v2 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 3, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩
  have hdec : ∀ g : alternatingGroup (Fin 4), g ≠ 1 →
      ∃ c : alternatingGroup (Fin 4),
        c * g * c⁻¹ = v0 ∨ g * (c * g⁻¹ * c⁻¹) = v0 ∨
        g * (c * g⁻¹ * c⁻¹) = v1 ∨ g * (c * g⁻¹ * c⁻¹) = v2 := by
    decide
  have hcyc1 : ∃ c : alternatingGroup (Fin 4), c * v1 * c⁻¹ = v0 := by decide
  have hcyc2 : ∃ c : alternatingGroup (Fin 4), c * v2 * c⁻¹ = v0 := by decide
  obtain ⟨g, hgM, hg1⟩ : ∃ g ∈ M, g ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hM
    rw [eq_bot_iff]
    exact fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx)
  obtain ⟨c, hc | hc | hc | hc⟩ := hdec g hg1
  · exact hc ▸ hconj g hgM c
  · exact hc ▸ M.mul_mem hgM (hconj g⁻¹ (M.inv_mem hgM) c)
  · obtain ⟨c₁, hc₁⟩ := hcyc1
    have hv1 : v1 ∈ M := hc ▸ M.mul_mem hgM (hconj g⁻¹ (M.inv_mem hgM) c)
    exact hc₁ ▸ hconj v1 hv1 c₁
  · obtain ⟨c₂, hc₂⟩ := hcyc2
    have hv2 : v2 ∈ M := hc ▸ M.mul_mem hgM (hconj g⁻¹ (M.inv_mem hgM) c)
    exact hc₂ ▸ hconj v2 hv2 c₂

private lemma permSubgroupHom_conj_flipAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    FreeGroup.permSubgroupHom n σ * FreeGroup.flipAut a *
      (FreeGroup.permSubgroupHom n σ)⁻¹ = FreeGroup.flipAut (σ a) := by
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, ← _root_.map_inv]
  by_cases hk : k = σ a
  · subst hk
    simp [Equiv.Perm.inv_def]
  · have hne : σ⁻¹ k ≠ a := fun h ↦ hk (by rw [← h, Equiv.Perm.inv_def, σ.apply_symm_apply])
    rw [FreeGroup.permSubgroupHom_of, FreeGroup.flipAut_of_ne hne, FreeGroup.permSubgroupHom_of,
      FreeGroup.flipAut_of_ne hk, Equiv.Perm.inv_def, σ.apply_symm_apply]

private lemma eq_gerstenW_sq_of_filter_eq_pair {g : FreeGroup.specialAut 4} {ε : Fin 4 → Bool}
    (hg : g.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 4)) ε) {a b : Fin 4} (hab : a ≠ b)
    (hF : (Finset.univ.filter fun i : Fin 4 ↦ ε i = false) = {a, b}) :
    g = FreeGroup.gerstenW hab ^ 2 := by
  ext1
  rw [hg, FreeGroup.gerstenW_sq hab]
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  rw [MulAut.mul_apply, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
  by_cases hka : k = a
  · subst hka
    have hmem : k ∈ Finset.univ.filter (fun i : Fin 4 ↦ ε i = false) := hF ▸ by simp
    rw [(Finset.mem_filter.mp hmem).2]
    simp [hab]
  · by_cases hkb : k = b
    · subst hkb
      have hmem : k ∈ Finset.univ.filter (fun i : Fin 4 ↦ ε i = false) := hF ▸ by simp
      rw [(Finset.mem_filter.mp hmem).2]
      simp [hka]
    · have hnot : k ∉ Finset.univ.filter (fun i : Fin 4 ↦ ε i = false) := by
        rw [hF]
        simp [hka, hkb]
      have htrue : ε k = true := by
        by_contra hf
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩)
      rw [htrue]
      simp [hka, hkb]

/-- Every homomorphism from $\mathrm{SAut}(F_4)$ to $A_7$ is trivial. -/
theorem hom_specialAut_four_to_alt_seven_eq_one
    (ψ : FreeGroup.specialAut 4 →* alternatingGroup (Fin 7)) : ψ = 1 := by
  let φ := ψ.comp (FreeGroup.evenSignedPermSubgroup 4).subtype
  let N : Subgroup (FreeGroup.evenSignedPermSubgroup 4) := φ.ker
  have hD_card : Nat.card (FreeGroup.evenSignedPermSubgroup 4) = 96 := by
    rw [FreeGroup.natCard_evenSignedPermSubgroup (by decide : 2 ≤ 4)]
    decide
  have hA7_card : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    have hmul := two_mul_nat_card_alternatingGroup (α := Fin 7)
    rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 7 = 5040 by decide] at hmul
    omega
  have _ : Finite (FreeGroup.evenSignedPermSubgroup 4) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hN_mul : Nat.card N * Nat.card φ.range = 96 := by
    have h := Subgroup.card_mul_index N
    rw [hD_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h
    exact h
  have hrng_dvd : Nat.card φ.range ∣ 2520 := by
    rw [← hA7_card]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hrng_pos : 0 < Nat.card φ.range := Nat.card_pos
  have h4_dvd_N : 4 ∣ Nat.card N := by
    have hrng_dvd_96 : Nat.card φ.range ∣ 96 := ⟨Nat.card N, by rw [mul_comm, hN_mul]⟩
    have hrng_dvd_24 : Nat.card φ.range ∣ 24 := by
      have hg := Nat.dvd_gcd hrng_dvd_96 hrng_dvd
      simpa using hg
    obtain ⟨k, hk⟩ := hrng_dvd_24
    refine ⟨k, ?_⟩
    have hmul' : Nat.card N * Nat.card φ.range = (4 * k) * Nat.card φ.range := by
      rw [hN_mul, show (96 : ℕ) = 4 * 24 by decide, hk, mul_assoc, mul_comm k]
    exact Nat.eq_of_mul_eq_mul_right hrng_pos hmul'
  by_cases hcase : ∃ x ∈ N, evenSignedPermProj 4 x ≠ 1
  · let M := N.map (evenSignedPermProj 4)
    have hM_conj : ∀ g ∈ M, ∀ c : alternatingGroup (Fin 4), c * g * c⁻¹ ∈ M := by
      rintro _ ⟨x, hx, rfl⟩ c
      obtain ⟨c₀, rfl⟩ := evenSignedPermProj_surjective 4 c
      exact ⟨c₀ * x * c₀⁻¹, (MonoidHom.normal_ker φ).conj_mem x hx c₀, by simp⟩
    have hM_ne : M ≠ ⊥ := by
      obtain ⟨x, hx, hpx⟩ := hcase
      intro hbot
      exact hpx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem (evenSignedPermProj 4) hx))
    have hv0_mem := exists_double_transp_of_normal_alt_four M hM_conj hM_ne
    obtain ⟨y, hyN, hy_eq⟩ := Subgroup.mem_map.mp hv0_mem
    have hy_psi : ψ y.1 = 1 := φ.mem_ker.mp hyN
    have hy0 : (evenSignedPermProj 4 y).1 0 = 1 := by
      rw [congrArg (fun g : alternatingGroup (Fin 4) ↦ g.1 0) hy_eq]; decide
    have hy2 : (evenSignedPermProj 4 y).1 2 = 3 := by
      rw [congrArg (fun g : alternatingGroup (Fin 4) ↦ g.1 2) hy_eq]; decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have hconj_cases := conj_rhoTransvection_evenSignedPerm y h02
    have hconj_comm : Commute (y.1 * FreeGroup.rhoTransvection h02 * y.1⁻¹)
        (FreeGroup.rhoTransvection h23) := by
      have h13 : (evenSignedPermProj 4 y).1 0 ≠ (evenSignedPermProj 4 y).1 2 :=
        (evenSignedPermProj 4 y).1.injective.ne h02
      have h13_2 : (evenSignedPermProj 4 y).1 0 ≠ 2 := by rw [hy0]; decide
      have h13_3 : (evenSignedPermProj 4 y).1 0 ≠ 3 := by rw [hy0]; decide
      have h3_2 : (evenSignedPermProj 4 y).1 2 ≠ 2 := by rw [hy2]; decide
      rcases hconj_cases with h | h | h | h
      · rw [h]; exact FreeGroup.transvection_r1_rho h13 h23 h13_2 h13_3 h3_2
      · rw [h]; exact (FreeGroup.transvection_r1_rho h13 h23 h13_2 h13_3 h3_2).inv_left
      · rw [h]; exact (FreeGroup.transvection_r1_rho_lambda h23 h13 h3_2.symm h13_3.symm).symm
      · rw [h]
        exact (FreeGroup.transvection_r1_rho_lambda h23 h13 h3_2.symm h13_3.symm).inv_right.symm
    have hpsi_comm : Commute (ψ (FreeGroup.rhoTransvection h02))
        (ψ (FreeGroup.rhoTransvection h23)) := by
      have hm := hconj_comm.map ψ
      simpa [map_mul, map_inv, hy_psi] using hm
    have h03_one : ψ (FreeGroup.rhoTransvection h03) = 1 := by
      have hr := congrArg ψ (FreeGroup.transvection_r2_rho h02 h23 h03)
      rw [map_commutatorElement, map_inv, commutatorElement_def, hpsi_comm.inv_left.eq] at hr
      simpa using hr.symm
    exact eq_one_of_rho_eq_one_pair (by decide : 3 ≤ 4) ψ h03 h03_one
  · push Not at hcase
    have hN_le : N ≤ (evenSignedPermProj 4).ker :=
      fun x hx ↦ (evenSignedPermProj 4).mem_ker.mpr (hcase x hx)
    let _ : Fintype N := Fintype.ofFinite N
    have hN_card_ge4 : 4 ≤ Fintype.card N := by
      rw [← Nat.card_eq_fintype_card]
      obtain ⟨k, hk⟩ := h4_dvd_N
      have hN_pos : 0 < Nat.card N := by
        by_contra h0
        have h0' : Nat.card N = 0 := by omega
        rw [h0', zero_mul] at hN_mul
        omega
      omega
    let toBool : N → (Fin 4 → Bool) :=
      fun x i ↦ decide (x.1.1.1 (FreeGroup.of i) = FreeGroup.of i)
    have htoBool_spec : ∀ x : N, ∃ ε : Fin 4 → Bool,
        Even (Finset.univ.filter fun i : Fin 4 ↦ ε i = false).card ∧
        x.1.1.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 4)) ε ∧ toBool x = ε := by
      intro x
      obtain ⟨ε, hev, heq⟩ := FreeGroup.mem_evenSignSubgroup_iff.mp
        ((mem_ker_evenSignedPermProj_iff x.1).mp (hN_le x.2))
      refine ⟨ε, hev, heq, funext fun i ↦ ?_⟩
      dsimp only [toBool]
      rw [heq, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
      cases hεi : ε i
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, decide_eq_false_iff_not]
        intro hinv
        have hex := congrArg (FreeGroup.expSum i) hinv
        rw [FreeGroup.expSum_inv, FreeGroup.expSum_of_self] at hex
        omega
      · simp
    have htoBool_inj : Function.Injective toBool := fun x y hxy ↦ by
      obtain ⟨εx, _, hx_eq, hbx⟩ := htoBool_spec x
      obtain ⟨εy, _, hy_eq, hby⟩ := htoBool_spec y
      have hε : εx = εy := hbx.symm.trans (hxy.trans hby)
      exact Subtype.ext (Subtype.ext (Subtype.ext (hx_eq.trans (hε ▸ hy_eq.symm))))
    let S : Finset (Fin 4 → Bool) := Finset.univ.image toBool
    have hS_card : 4 ≤ S.card := by
      rw [Finset.card_image_of_injective _ htoBool_inj, Finset.card_univ]
      exact hN_card_ge4
    let S' := (S.erase (fun _ ↦ true)).erase (fun _ ↦ false)
    have hS'_pos : 0 < S'.card := by
      have h1 := Finset.pred_card_le_card_erase (a := (fun _ ↦ true)) (s := S)
      have h2 : (S.erase (fun _ ↦ true)).card - 1 ≤ S'.card :=
        Finset.pred_card_le_card_erase (a := (fun _ ↦ false)) (s := S.erase (fun _ ↦ true))
      omega
    obtain ⟨ε, hεS'⟩ := Finset.card_pos.mp hS'_pos
    have hε_not_false : ε ≠ (fun _ ↦ false) := (Finset.mem_erase.mp hεS').1
    have hε_not_true : ε ≠ (fun _ ↦ true) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hεS').2).1
    have hεS : ε ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hεS')
    obtain ⟨x₀, _, hx₀_eq⟩ := Finset.mem_image.mp hεS
    obtain ⟨ε₀, hε₀_ev, hx₀_aut, hx₀_toBool⟩ := htoBool_spec x₀
    have hε₀ : ε₀ = ε := hx₀_toBool.symm.trans hx₀_eq
    subst hε₀
    let F := Finset.univ.filter fun i : Fin 4 ↦ ε₀ i = false
    have hF_le4 : F.card ≤ 4 := by
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun i ↦ ε₀ i = false)
      rwa [Finset.card_univ, Fintype.card_fin] at hle
    have hF_ne0 : F.card ≠ 0 := by
      intro h0
      apply hε_not_true
      ext i
      by_contra hne
      have hi : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hne⟩
      rw [Finset.card_eq_zero.mp h0] at hi
      exact Finset.notMem_empty i hi
    have hF_ne4 : F.card ≠ 4 := by
      intro h4
      apply hε_not_false
      ext i
      have hFu : F = Finset.univ := Finset.eq_univ_of_card F (by simpa using h4)
      have hi : i ∈ F := hFu ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hF_card2 : F.card = 2 := by
      obtain ⟨t, ht⟩ := hε₀_ev
      change F.card = t + t at ht
      omega
    obtain ⟨a, b, hab, hF_eq⟩ := Finset.card_eq_two.mp hF_card2
    have hger_eq : x₀.1.1 = FreeGroup.gerstenW hab ^ 2 :=
      eq_gerstenW_sq_of_filter_eq_pair hx₀_aut hab hF_eq
    have hger_all_one : ∀ {c d : Fin 4} (hcd : c ≠ d), ψ (FreeGroup.gerstenW hcd ^ 2) = 1 := by
      intro c d hcd
      obtain ⟨σ, hσ⟩ := exists_alt_map_pair_or_swap hab hcd
      have hconj_aut : FreeGroup.permSubgroupHom 4 σ.1 * (FreeGroup.flipAut a *
            FreeGroup.flipAut b) * (FreeGroup.permSubgroupHom 4 σ.1)⁻¹ =
          FreeGroup.flipAut c * FreeGroup.flipAut d := by
        calc _ = (FreeGroup.permSubgroupHom 4 σ.1 * FreeGroup.flipAut a *
                (FreeGroup.permSubgroupHom 4 σ.1)⁻¹) *
              (FreeGroup.permSubgroupHom 4 σ.1 * FreeGroup.flipAut b *
                (FreeGroup.permSubgroupHom 4 σ.1)⁻¹) := by group
          _ = FreeGroup.flipAut (σ.1 a) * FreeGroup.flipAut (σ.1 b) := by
              rw [permSubgroupHom_conj_flipAut, permSubgroupHom_conj_flipAut]
          _ = FreeGroup.flipAut c * FreeGroup.flipAut d := by
              rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
              · rw [h1, h2, (FreeGroup.flipAut_comm d c).eq]
      have hconj_sp : FreeGroup.altSubgroupHom 4 σ * x₀.1.1 *
          (FreeGroup.altSubgroupHom 4 σ)⁻¹ = FreeGroup.gerstenW hcd ^ 2 := by
        ext1
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, FreeGroup.coe_altSubgroupHom,
          ← FreeGroup.permSubgroupHom_def, congrArg Subtype.val hger_eq, FreeGroup.gerstenW_sq hab,
          FreeGroup.gerstenW_sq hcd, hconj_aut]
      have hx₀_one : ψ x₀.1.1 = 1 := φ.mem_ker.mp x₀.2
      have hres := congrArg ψ hconj_sp
      rw [map_mul, map_mul, map_inv, hx₀_one, mul_one, mul_inv_cancel] at hres
      exact hres.symm
    have hevenSign_le : FreeGroup.evenSignSubgroup 4 ≤ ψ.ker := by
      intro g hg
      obtain ⟨εg, hevg, hge⟩ := FreeGroup.mem_evenSignSubgroup_iff.mp hg
      let Fg := Finset.univ.filter fun i : Fin 4 ↦ εg i = false
      have hFg_le4 : Fg.card ≤ 4 := by
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun i ↦ εg i = false)
        rwa [Finset.card_univ, Fintype.card_fin] at hle
      obtain ⟨t, ht⟩ := hevg
      change Fg.card = t + t at ht
      have hcases : Fg.card = 0 ∨ Fg.card = 2 ∨ Fg.card = 4 := by omega
      rcases hcases with h0 | h2 | h4
      · have hg1 : g = 1 := by
          ext1
          rw [hge, Subgroup.coe_one]
          refine FreeGroup.mulAut_ext_of fun k ↦ ?_
          have hknot : k ∉ Fg := by rw [Finset.card_eq_zero.mp h0]; simp
          have hktrue : εg k = true := by
            by_contra hf
            exact hknot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩)
          simp [FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hktrue]
        rw [hg1, MonoidHom.mem_ker, map_one]
      · obtain ⟨c, d, hcd, hFg_eq⟩ := Finset.card_eq_two.mp h2
        rw [eq_gerstenW_sq_of_filter_eq_pair hge hcd hFg_eq, MonoidHom.mem_ker]
        exact hger_all_one hcd
      · have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have hFg_univ : Fg = Finset.univ := Finset.eq_univ_of_card Fg (by simpa using h4)
        have hg_mul : g = FreeGroup.gerstenW h01 ^ 2 * FreeGroup.gerstenW h23 ^ 2 := by
          ext1
          rw [hge, Subgroup.coe_mul, FreeGroup.gerstenW_sq h01, FreeGroup.gerstenW_sq h23]
          refine FreeGroup.mulAut_ext_of fun k ↦ ?_
          have hkfalse : ∀ i : Fin 4, εg i = false := fun i ↦ by
            have hmem : i ∈ Fg := hFg_univ ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hmem).2
          fin_cases k <;>
            simp [MulAut.mul_apply, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq,
              hkfalse]
        rw [hg_mul, MonoidHom.mem_ker, map_mul, hger_all_one h01, hger_all_one h23, mul_one]
    obtain ⟨Φ, rfl⟩ :=
      factors_through_toSLModTwo_of_evenSign_le_ker (by decide : 3 ≤ 4) ψ hevenSign_le
    have hd : 20160 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) := by
      rw [Matrix.SpecialLinearGroup.card_modTwo_four]
    have hndvd : ¬ 20160 ∣ Nat.card (alternatingGroup (Fin 7)) := by
      rw [hA7_card]; decide
    have hΦ : Φ = 1 :=
      Matrix.SpecialLinearGroup.hom_modTwo_eq_one_of_card_not_dvd (by decide : 3 ≤ 4) hd hndvd Φ
    ext x
    simp [hΦ]

/-- Every permutation homomorphism $\mathrm{SAut}(F_4) \to \mathrm{Sym}(\mathrm{Fin}\,m)$ with
$m < 8$ is trivial. -/
theorem hom_specialAut_four_fin_eq_one_of_lt {m : ℕ} (hm : m < 8)
    (ψ : FreeGroup.specialAut 4 →* Equiv.Perm (Fin m)) : ψ = 1 := by
  have hcard : Nat.card (Fin m) ≤ 7 := by
    rw [Nat.card_fin]
    omega
  obtain ⟨ψ', hψ'⟩ := alternatingGroup_hom_of_perm_hom (by decide : 3 ≤ 4) hcard ψ
  exact hψ'.mp (hom_specialAut_four_to_alt_seven_eq_one ψ')

/-- Every permutation homomorphism from $\mathrm{SAut}(F_4)$ into $\mathrm{Sym}(X)$ for a finite
type $X$ with $\mathrm{Nat.card}\,X < 8$ is trivial. -/
theorem hom_specialAut_four_eq_one_of_card_lt {X : Type*} [Finite X] (hX : Nat.card X < 8)
    (ψ : FreeGroup.specialAut 4 →* Equiv.Perm X) : ψ = 1 :=
  hom_perm_eq_one_of_forall_fin_lt (fun hm ↦ hom_specialAut_four_fin_eq_one_of_lt hm) hX ψ

/-- Every multiplicative action of $\mathrm{SAut}(F_4)$ on a finite type $X$ with fewer than $8$
elements fixes every point. -/
theorem smul_eq_self_of_specialAut_four_of_card_lt {X : Type*} [Finite X]
    [MulAction (FreeGroup.specialAut 4) X] (hX : Nat.card X < 8)
    (g : FreeGroup.specialAut 4) (x : X) : g • x = x :=
  smul_eq_self_of_forall_fin_lt (fun hm ↦ hom_specialAut_four_fin_eq_one_of_lt hm) hX g x

/-- Cardinal-guarded triviality: every multiplicative action of $\mathrm{SAut}(F_4)$ on any type
$X$ satisfying $\mathrm{ENat.card}\,X < 8$ fixes every point. -/
theorem smul_eq_self_of_specialAut_four_of_enatCard_lt {X : Type*}
    [MulAction (FreeGroup.specialAut 4) X] (hX : ENat.card X < 8)
    (g : FreeGroup.specialAut 4) (x : X) : g • x = x :=
  smul_eq_self_of_enatCard_lt (k := 8) (fun hm ↦ hom_specialAut_four_fin_eq_one_of_lt hm) hX g x

/-- The smallest cardinality of a finite set admitting a nontrivial action of $\mathrm{SAut}(F_4)$
is $8$. -/
theorem smallestActionCard_four : smallestActionCard 4 = 8 :=
  (smallestActionCard_eq_iff (by decide : 2 ≤ 4)).mpr
    ⟨nontrivialActionCard_four_eight, fun hm ↦
      (not_nontrivialActionCard_iff 4 _).mpr (hom_specialAut_four_fin_eq_one_of_lt hm)⟩

/-- Equivalently, $8$ is the least natural number $m$ such that $\mathrm{SAut}(F_4)$ acts
nontrivially on a set of $m$ elements. -/
theorem isLeast_nontrivialActionCard_four :
    IsLeast { m : ℕ | NontrivialActionCard 4 m } 8 :=
  smallestActionCard_four ▸ isLeast_smallestActionCard (by decide : 2 ≤ 4)

end Papers.arxiv_2108_13152
