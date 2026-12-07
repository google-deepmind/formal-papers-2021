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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Smallest Nontrivial Action of $\mathrm{SAut}(F_3)$

This module formalizes the rank-$3$ case of Proposition 3.3 from Reemon Spector,
*"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`, `main.tex`), proved unconditionally under
standard Lean axioms:

- **Upper bound ($m = 7$)**: $\mathrm{SAut}(F_3)$ acts nontrivially on $7$ points via the mod-$2$
  abelianization $\mathrm{SAut}(F_3) \to \mathrm{SL}_3(\mathbb{F}_2)$ permuting the $7$ nonzero
  vectors of $\mathbb{F}_2^3$.
- **Lower bound ($m < 7$)**: Every action of $\mathrm{SAut}(F_3)$ on fewer than $7$ points is
  trivial. Using perfection of $\mathrm{SAut}(F_3)$ to land in $A_6$, an explicit orbit analysis
  proves that in $A_6$ the centralizer of every element of order greater than $2$ is abelian.
  Combined with Gersten's presentation relations, every transvection maps to an involution in
  $A_6$, factoring any homomorphism $\mathrm{SAut}(F_3) \to A_6$ through
  $\mathrm{St}_3(\mathbb{F}_2) \simeq^* \mathrm{SL}_3(\mathbb{F}_2)$, which admits only the
  trivial homomorphism into $A_6$ since $7 \nmid 6!$.
- **Minimum degree**: `smallestActionCard 3 = 7`.

## Main declarations

- `Papers.arxiv_2108_13152.nontrivialActThree`,
  `Papers.arxiv_2108_13152.nontrivialActThree_ne_one`,
  `Papers.arxiv_2108_13152.nontrivialActionCard_three_seven`
- `Papers.arxiv_2108_13152.hom_specialAut_three_to_alt_six_eq_one`,
  `Papers.arxiv_2108_13152.hom_specialAut_three_fin_eq_one_of_lt`,
  `Papers.arxiv_2108_13152.hom_specialAut_three_eq_one_of_card_lt`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_three_of_card_lt`,
  `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_three_of_enatCard_lt`
- `Papers.arxiv_2108_13152.smallestActionCard_three`,
  `Papers.arxiv_2108_13152.isLeast_nontrivialActionCard_three`

## Source correspondence

- `main.tex`: Proposition 3.3 (``, lines 146–153),
  rank $n = 3$, together with Lemma 3.1 of Baumeister–Kielak–Pierro cited therein.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Nontrivial Action of $\mathrm{SAut}(F_3)$ on $7$ Points -/

private lemma card_nonzeroVec_three :
    Fintype.card { v : Fin 3 → ZMod 2 // v ≠ 0 } = 7 :=
  card_nonzeroVec_modTwo 3

/-- Nontrivial permutation representation $\mathrm{SAut}(F_3) \to \mathrm{Sym}(\mathrm{Fin}\,7)$
induced by the linear action of $\mathrm{SL}_3(\mathbb{F}_2)$ on
$\mathbb{F}_2^3 \setminus \{0\}$. -/
noncomputable def nontrivialActThree : FreeGroup.specialAut 3 →* Equiv.Perm (Fin 7) :=
  (Fintype.equivFinOfCardEq card_nonzeroVec_three).permCongrHom.toMonoidHom.comp
    (slModTwoNonzeroAction 3)

lemma nontrivialActThree_def :
    nontrivialActThree =
      (Fintype.equivFinOfCardEq
        (card_nonzeroVec_modTwo 3)).permCongrHom.toMonoidHom.comp
          (slModTwoNonzeroAction 3) := by rfl

/-- The permutation representation `nontrivialActThree` of $\mathrm{SAut}(F_3)$ on $7$ points is
nontrivial. -/
theorem nontrivialActThree_ne_one : nontrivialActThree ≠ 1 := by
  let e : { v : Fin 3 → ZMod 2 // v ≠ 0 } ≃ Fin 7 :=
    Fintype.equivFinOfCardEq card_nonzeroVec_three
  intro h1
  apply slModTwoNonzeroAction_ne_one (by decide : 2 ≤ 3)
  refine MonoidHom.ext fun g ↦ Equiv.ext fun v ↦ e.injective ?_
  have hgv := DFunLike.congr_fun (DFunLike.congr_fun h1 g) (e v)
  dsimp only [nontrivialActThree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, MonoidHom.one_apply, Equiv.Perm.coe_one,
    id_eq] at hgv
  simpa [e, Equiv.symm_apply_apply] using hgv

/-- $\mathrm{SAut}(F_3)$ admits a nontrivial action on a finite set of cardinality $7$. -/
theorem nontrivialActionCard_three_seven : NontrivialActionCard 3 7 :=
  (nontrivialActionCard_def 3 7).mpr ⟨nontrivialActThree, nontrivialActThree_ne_one⟩

/-! ### Abelian Centralizers of Non-Involutions in $A_6$ -/

private lemma alt_three_comm : ∀ a b : alternatingGroup (Fin 3), Commute a b := by
  intro a b
  rw [commute_iff_eq]
  revert a b
  decide

private lemma perm_comm_of_iterate_eq {α : Type*} (x₀ y : Equiv.Perm α) (hxy : Commute x₀ y)
    (a₀ : α) (r : ℕ) (hy : y a₀ = (x₀ ^ r) a₀) (k : ℕ) :
    y ((x₀ ^ k) a₀) = (x₀ ^ r) ((x₀ ^ k) a₀) := by
  rw [← Equiv.Perm.mul_apply, (hxy.pow_left k).symm.eq, Equiv.Perm.mul_apply, hy,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm r k]

private lemma perm_pow_mod_eq {α : Type*} (x₀ : Equiv.Perm α) (a : α) (p : ℕ)
    (hp : (x₀ ^ p) a = a) (n : ℕ) : (x₀ ^ n) a = (x₀ ^ (n % p)) a := by
  have hxpd : ∀ d : ℕ, ((x₀ ^ p) ^ d) a = a := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, Equiv.Perm.mul_apply, hp, ih]
  have hdiv := Nat.div_add_mod n p
  conv_lhs => rw [← hdiv, add_comm, pow_add, pow_mul, Equiv.Perm.mul_apply]
  rw [hxpd]

private lemma perm_preserve_two_card_comm {α : Type*}
    (u v : Equiv.Perm α) (R : Finset α) (hR : R.card ≤ 2)
    (hu : ∀ z ∈ R, u z ∈ R) (hv : ∀ z ∈ R, v z ∈ R) :
    ∀ z ∈ R, u (v z) = v (u z) := by
  classical
  obtain h0 | h1 | h2 : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  · intro z hz
    rw [Finset.card_eq_zero.mp h0] at hz
    exact (Finset.notMem_empty z hz).elim
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    intro z hz
    rw [hb] at hu hv hz
    rw [Finset.mem_singleton] at hz
    have hub : u b = b := Finset.mem_singleton.mp (hu b (Finset.mem_singleton_self b))
    have hvb : v b = b := Finset.mem_singleton.mp (hv b (Finset.mem_singleton_self b))
    simp [hz, hub, hvb]
  · obtain ⟨b, c, hbc, hR_eq⟩ := Finset.card_eq_two.mp h2
    rw [hR_eq] at hu hv
    have hswap_or_fix :
        ∀ w : Equiv.Perm α,
          (∀ z ∈ ({b, c} : Finset α), w z ∈ ({b, c} : Finset α)) →
            (w b = b ∧ w c = c) ∨ (w b = c ∧ w c = b) := fun w hw ↦ by
      rcases Finset.mem_insert.mp (hw b (by simp)) with hwb | hwb
      · left
        refine ⟨hwb, ?_⟩
        rcases Finset.mem_insert.mp (hw c (by simp)) with hwc | hwc
        · exact (hbc (w.injective (hwc.trans hwb.symm)).symm).elim
        · exact Finset.mem_singleton.mp hwc
      · right
        refine ⟨Finset.mem_singleton.mp hwb, ?_⟩
        rcases Finset.mem_insert.mp (hw c (by simp)) with hwc | hwc
        · exact hwc
        · exact (hbc (w.injective
            ((Finset.mem_singleton.mp hwc).trans
              (Finset.mem_singleton.mp hwb).symm)).symm).elim
    have hu_cases := hswap_or_fix u hu
    have hv_cases := hswap_or_fix v hv
    intro z hz
    rw [hR_eq] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rcases hu_cases with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩ <;>
        rcases hv_cases with ⟨hb2, hc2⟩ | ⟨hb2, hc2⟩ <;> simp [hb1, hc1, hb2, hc2]
    · rw [Finset.mem_singleton] at hz
      subst hz
      rcases hu_cases with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩ <;>
        rcases hv_cases with ⟨hb2, hc2⟩ | ⟨hb2, hc2⟩ <;> simp [hb1, hc1, hb2, hc2]

private lemma perm_preserve_compl {α : Type*} [Fintype α] [DecidableEq α] (u : Equiv.Perm α)
    (O : Finset α) (hu : ∀ z ∈ O, u z ∈ O) :
    ∀ z ∈ Finset.univ \ O, u z ∈ Finset.univ \ O := by
  have himg : O.image u = O := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hu) (by rw [Finset.card_image_of_injective _ u.injective])
  intro z hz
  rw [Finset.mem_sdiff] at hz ⊢
  refine ⟨Finset.mem_univ _, fun huz ↦ hz.2 ?_⟩
  rw [← himg, Finset.mem_image] at huz
  obtain ⟨w, hw, hwu⟩ := huz
  exact u.injective hwu ▸ hw

private lemma perm_period_inj {α : Type*} (x₀ : Equiv.Perm α) (b : α) (p : ℕ)
    (hb_min : ∀ k : ℕ, 0 < k → k < p → (x₀ ^ k) b ≠ b) :
    Function.Injective (fun k : Fin p ↦ (x₀ ^ k.1) b) := by
  have haux : ∀ {i j : Fin p}, i.1 ≤ j.1 → (x₀ ^ i.1) b = (x₀ ^ j.1) b → i = j := by
    intro i j hle hij
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Fin.ext heq
    · exfalso
      have hmul : (x₀ ^ j.1) b = (x₀ ^ i.1) ((x₀ ^ (j.1 - i.1)) b) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hmul] at hij
      exact hb_min (j.1 - i.1) (by omega) (by omega) ((x₀ ^ i.1).injective hij.symm)
  intro i j hij
  rcases le_total i.1 j.1 with hle | hle
  · exact haux hle hij
  · exact (haux hle hij.symm).symm

private lemma alt_six_fix_three_comm {b₀ c₀ c₁ : Fin 6}
    (hbc0 : b₀ ≠ c₀) (hbc1 : b₀ ≠ c₁) (hc01 : c₀ ≠ c₁)
    (u v : alternatingGroup (Fin 6))
    (hu_out : ∀ z : Fin 6, z ∉ ({b₀, c₀, c₁} : Finset (Fin 6)) → u.1 z = z)
    (hv_out : ∀ z : Fin 6, z ∉ ({b₀, c₀, c₁} : Finset (Fin 6)) → v.1 z = z)
    (hu_R : ∀ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)), u.1 z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)))
    (hv_R : ∀ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)), v.1 z ∈ ({b₀, c₀, c₁} : Finset (Fin 6))) :
    Commute u.1 v.1 := by
  classical
  let f : Fin 3 → Fin 6 := ![b₀, c₀, c₁]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let e : Fin 3 ≃ Set.range f := Equiv.ofInjective f hf_inj
  have hrng : ∀ z : Fin 6, z ∈ Set.range f ↔ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)) := fun z ↦ by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f]
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨1, rfl⟩
        · rw [Finset.mem_singleton] at hz
          exact ⟨2, hz.symm⟩
  have hlift : ∀ w : alternatingGroup (Fin 6),
      (∀ z : Fin 6, z ∉ ({b₀, c₀, c₁} : Finset (Fin 6)) → w.1 z = z) →
      (∀ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)), w.1 z ∈ ({b₀, c₀, c₁} : Finset (Fin 6))) →
      ∃ w₂ : alternatingGroup (Fin 3), w.1 = w₂.1.extendDomain e := by
    intro w hw_out hw_R
    let g : Fin 3 → Fin 3 := fun i ↦
      if w.1 (f i) = b₀ then 0 else if w.1 (f i) = c₀ then 1 else 2
    have hfg : ∀ i : Fin 3, f (g i) = w.1 (f i) := fun i ↦ by
      have hmem := hw_R (f i) ((hrng (f i)).mp ⟨i, rfl⟩)
      dsimp only [g]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · rcases Finset.mem_insert.mp hmem with h | h
        · exact absurd h h1
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd h h2
          · exact (Finset.mem_singleton.mp h).symm
    have hg_inj : Function.Injective g := fun i₁ i₂ hij ↦
      hf_inj (w.1.injective ((hfg i₁).symm.trans ((congrArg f hij).trans (hfg i₂))))
    let w₂ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    have hw_eq : w.1 = w₂.extendDomain e := by
      refine Equiv.ext fun z ↦ ?_
      by_cases hz : z ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hz
        have hei : (e i : Fin 6) = f i := rfl
        rw [← hei, Equiv.Perm.extendDomain_apply_image w₂ e i, hei]
        exact (hfg i).symm
      · rw [Equiv.Perm.extendDomain_apply_not_subtype w₂ e hz]
        exact hw_out z (fun hmem ↦ hz ((hrng z).mpr hmem))
    have hsgn : w₂ ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hsign := Equiv.Perm.sign_extendDomain w₂ e
      rw [← hw_eq, Equiv.Perm.mem_alternatingGroup.mp w.2] at hsign
      exact hsign.symm
    exact ⟨⟨w₂, hsgn⟩, hw_eq⟩
  obtain ⟨u₂, hu₂⟩ := hlift u hu_out hu_R
  obtain ⟨v₂, hv₂⟩ := hlift v hv_out hv_R
  have hcomm₂ : Commute u₂.1 v₂.1 := congrArg Subtype.val (alt_three_comm u₂ v₂)
  rw [hu₂, hv₂]
  exact hcomm₂.map (Equiv.Perm.extendDomainHom e)

private lemma vec6_injective {a₀ a₁ a₂ c₀ c₁ c₂ : Fin 6}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (h00 : c₀ ≠ a₀) (h01' : c₀ ≠ a₁) (h02' : c₀ ≠ a₂)
    (h10 : c₁ ≠ a₀) (h11 : c₁ ≠ a₁) (h12' : c₁ ≠ a₂)
    (h20 : c₂ ≠ a₀) (h21 : c₂ ≠ a₁) (h22 : c₂ ≠ a₂) :
    Function.Injective ![a₀, a₁, a₂, c₀, c₁, c₂] := by
  intro i j hij
  rcases eq_or_ne i j with rfl | hne
  · rfl
  · fin_cases i <;> fin_cases j <;> dsimp only at hij
    all_goals first | exact absurd rfl hne | exact absurd hij (by assumption) |
      exact absurd hij.symm (by assumption)

private lemma sign_neg_one_of_vec_perm (v : Fin 6 → Fin 6) (hv : Function.Injective v)
    (y : alternatingGroup (Fin 6)) (σ₀ : Equiv.Perm (Fin 6)) (hs : Equiv.Perm.sign σ₀ = -1)
    (hy : ∀ i : Fin 6, y.1 (v i) = v (σ₀ i)) : False := by
  classical
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective v
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, rfl⟩)
  have hconj : e.symm.permCongr y.1 = σ₀ := by
    refine Equiv.ext fun i ↦ ?_
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq]
    exact hy i
  have hsgn := congrArg Equiv.Perm.sign hconj
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.mem_alternatingGroup.mp y.2, hs] at hsgn
  exact absurd hsgn (by decide)

private lemma alt_six_centralizer_comm (x u v : alternatingGroup (Fin 6))
    (hx : x ^ 2 ≠ 1) (hxu : Commute x u) (hxv : Commute x v) : Commute u v := by
  let x₀ : Equiv.Perm (Fin 6) := x.1
  let u₀ : Equiv.Perm (Fin 6) := u.1
  let v₀ : Equiv.Perm (Fin 6) := v.1
  have hxu₀ : Commute x₀ u₀ := congrArg Subtype.val hxu
  have hxv₀ : Commute x₀ v₀ := congrArg Subtype.val hxv
  have hxsq : x₀ * x₀ ≠ 1 := fun h ↦ hx (Subtype.ext (by simpa [sq] using h))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 6, x₀ (x₀ a₀) ≠ a₀ := by
    by_contra hall
    push Not at hall
    exact hxsq (Equiv.ext fun a ↦ hall a)
  let hP : ∃ k : ℕ, 0 < k ∧ (x₀ ^ k) a₀ = a₀ :=
    ⟨orderOf x₀, orderOf_pos x₀, by rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  classical
  let p : ℕ := Nat.find hP
  have hp_spec : 0 < p ∧ (x₀ ^ p) a₀ = a₀ := Nat.find_spec hP
  have hp_pos : 0 < p := hp_spec.1
  have hp_pow : (x₀ ^ p) a₀ = a₀ := hp_spec.2
  have hp_min : ∀ k : ℕ, 0 < k → k < p → (x₀ ^ k) a₀ ≠ a₀ := fun k hk1 hk2 hEq ↦
    Nat.find_min hP hk2 ⟨hk1, hEq⟩
  have hp_ge3 : 3 ≤ p := by
    have h1 : (x₀ ^ 1) a₀ ≠ a₀ := fun h ↦ by
      have h0 : x₀ a₀ = a₀ := by simpa using h
      exact ha₀ (by rw [h0, h0])
    have h2 : (x₀ ^ 2) a₀ ≠ a₀ := fun h ↦ ha₀ (by simpa [sq] using h)
    by_contra hp3
    have hcases : p = 1 ∨ p = 2 := by omega
    rcases hcases with h | h
    · exact h1 (h ▸ hp_pow)
    · exact h2 (h ▸ hp_pow)
  let orbit : Fin 6 → Finset (Fin 6) :=
    fun b ↦ Finset.univ.image (fun k : Fin p ↦ (x₀ ^ k.1) b)
  have horb_inv : ∀ b : Fin 6, (x₀ ^ p) b = b → ∀ z ∈ orbit b, x₀ z ∈ orbit b := by
    intro b hbp z hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨k, _, rfl⟩ := hz
    by_cases hk : k.1 + 1 < p
    · refine ⟨⟨k.1 + 1, hk⟩, Finset.mem_univ _, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hk1 : k.1 + 1 = p := by omega
      refine ⟨⟨0, hp_pos⟩, Finset.mem_univ _, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hk1, hbp, pow_zero, Equiv.Perm.coe_one, id_eq]
  have hy_orb_mem : ∀ y : Equiv.Perm (Fin 6), Commute x₀ y → y a₀ ∈ orbit a₀ →
      ∃ r : ℕ, (∀ z ∈ orbit a₀, y z = (x₀ ^ r) z) ∧ (∀ z ∈ orbit a₀, y z ∈ orbit a₀) := by
    intro y hxy hy
    rw [Finset.mem_image] at hy
    obtain ⟨r, _, hr⟩ := hy
    refine ⟨r.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Finset.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      exact perm_comm_of_iterate_eq x₀ y hxy a₀ r.1 hr.symm k.1
    · rw [Finset.mem_image] at hz ⊢
      obtain ⟨k, _, rfl⟩ := hz
      rw [perm_comm_of_iterate_eq x₀ y hxy a₀ r.1 hr.symm k.1,
        ← Equiv.Perm.mul_apply, ← pow_add, perm_pow_mod_eq x₀ a₀ p hp_pow]
      exact ⟨⟨(r.1 + k.1) % p, Nat.mod_lt _ hp_pos⟩, Finset.mem_univ _, rfl⟩
  have hy_orb_of_ge4 : 4 ≤ p → ∀ y : Equiv.Perm (Fin 6), Commute x₀ y → y a₀ ∈ orbit a₀ := by
    intro hp4 y hxy
    by_contra hnot
    have hyp : (x₀ ^ p) (y a₀) = y a₀ := by
      rw [← Equiv.Perm.mul_apply, (hxy.pow_left p).eq, Equiv.Perm.mul_apply, hp_pow]
    have hymin : ∀ k : ℕ, 0 < k → k < p → (x₀ ^ k) (y a₀) ≠ y a₀ := fun k hk1 hk2 heq ↦ by
      rw [← Equiv.Perm.mul_apply, (hxy.pow_left k).eq, Equiv.Perm.mul_apply] at heq
      exact hp_min k hk1 hk2 (y.injective heq)
    have hdisj : Disjoint (orbit (y a₀)) (orbit a₀) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rw [Finset.mem_image] at hz1 hz2
        obtain ⟨i, _, hi⟩ := hz1
        obtain ⟨j, _, hj⟩ := hz2
        have hpi : (x₀ ^ (p - i.1)) z = y a₀ := by
          rw [← hi, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel i.isLt.le, hyp]
        have hpj : (x₀ ^ (p - i.1)) z = (x₀ ^ (p - i.1 + j.1)) a₀ := by
          rw [← hj, ← Equiv.Perm.mul_apply, ← pow_add]
        have hy_eq : y a₀ = (x₀ ^ ((p - i.1 + j.1) % p)) a₀ := by
          calc y a₀ = (x₀ ^ (p - i.1 + j.1)) a₀ := hpi.symm.trans hpj
            _ = (x₀ ^ ((p - i.1 + j.1) % p)) a₀ := perm_pow_mod_eq x₀ a₀ p hp_pow _
        apply hnot
        rw [Finset.mem_image]
        exact ⟨⟨(p - i.1 + j.1) % p, Nat.mod_lt _ hp_pos⟩, Finset.mem_univ _, hy_eq.symm⟩
    have hcard1 : (orbit a₀).card = p := by
      rw [Finset.card_image_of_injective _ (perm_period_inj x₀ a₀ p hp_min), Finset.card_fin]
    have hcard2 : (orbit (y a₀)).card = p := by
      rw [Finset.card_image_of_injective _ (perm_period_inj x₀ (y a₀) p hymin), Finset.card_fin]
    have hunion : (orbit (y a₀) ∪ orbit a₀).card ≤ 6 := by
      simpa using Finset.card_le_univ (orbit (y a₀) ∪ orbit a₀)
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hunion
    omega
  suffices hcomm : u₀ * v₀ = v₀ * u₀ from Subtype.ext hcomm
  by_cases hp4 : 4 ≤ p
  · obtain ⟨r, hur, huO⟩ := hy_orb_mem u₀ hxu₀ (hy_orb_of_ge4 hp4 u₀ hxu₀)
    obtain ⟨s, hvs, hvO⟩ := hy_orb_mem v₀ hxv₀ (hy_orb_of_ge4 hp4 v₀ hxv₀)
    let R := Finset.univ \ orbit a₀
    have hOcard : (orbit a₀).card = p := by
      rw [Finset.card_image_of_injective _ (perm_period_inj x₀ a₀ p hp_min), Finset.card_fin]
    have hRcard : R.card ≤ 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hOcard]
      omega
    have huR := perm_preserve_compl u₀ (orbit a₀) huO
    have hvR := perm_preserve_compl v₀ (orbit a₀) hvO
    refine Equiv.ext fun z ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hz : z ∈ orbit a₀
    · calc u₀ (v₀ z) = (x₀ ^ r) (v₀ z) := hur _ (hvO z hz)
        _ = (x₀ ^ r) ((x₀ ^ s) z) := by rw [hvs z hz]
        _ = ((x₀ ^ r) * (x₀ ^ s)) z := rfl
        _ = ((x₀ ^ s) * (x₀ ^ r)) z := by rw [← pow_add, ← pow_add, add_comm r s]
        _ = (x₀ ^ s) (u₀ z) := by rw [Equiv.Perm.mul_apply, ← hur z hz]
        _ = v₀ (u₀ z) := (hvs (u₀ z) (huO z hz)).symm
    · exact perm_preserve_two_card_comm u₀ v₀ R hRcard huR hvR z
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩)
  · have hp3 : p = 3 := by omega
    let a₁ := x₀ a₀
    let a₂ := (x₀ ^ 2) a₀
    have ha01 : a₀ ≠ a₁ := fun h ↦ hp_min 1 (by decide) (by omega) (by simpa [a₁] using h.symm)
    have ha02 : a₀ ≠ a₂ := fun h ↦ hp_min 2 (by decide) (by omega) (by simpa [a₂] using h.symm)
    have ha12 : a₁ ≠ a₂ := fun h ↦ hp_min 1 (by decide) (by omega) (by
      have h' : x₀ a₀ = x₀ (x₀ a₀) := by simpa [a₁, a₂, sq] using h
      simpa using (x₀.injective h').symm)
    have hO₁ : orbit a₀ = {a₀, a₁, a₂} := by
      ext z
      simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, hk⟩, rfl⟩
        rw [hp3] at hk
        interval_cases k
        · left; simp
        · right; left; simp [a₁]
        · right; right; simp [a₂]
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, hp_pos⟩, by simp⟩
        · exact ⟨⟨1, by omega⟩, by simp [a₁]⟩
        · exact ⟨⟨2, by omega⟩, by simp [a₂]⟩
    have hx_a₁ : x₀ a₁ = a₂ := by simp [a₁, a₂, sq]
    have hx_a₂ : x₀ a₂ = a₀ := by
      have : (x₀ ^ 3) a₀ = a₀ := hp3 ▸ hp_pow
      simpa [a₂, pow_succ', sq] using this
    let R := Finset.univ \ orbit a₀
    have hOcard : (orbit a₀).card = 3 := by
      rw [hO₁, Finset.card_insert_of_notMem (by simp [ha01, ha02]),
        Finset.card_insert_of_notMem (by simp [ha12]), Finset.card_singleton]
    have hRcard : R.card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hOcard]
    have hxR : ∀ z ∈ R, x₀ z ∈ R := perm_preserve_compl x₀ (orbit a₀) (horb_inv a₀ hp_pow)
    have hdisj_R : ∀ z ∈ R, z ≠ a₀ ∧ z ≠ a₁ ∧ z ≠ a₂ := fun z hz ↦ by
      rw [Finset.mem_sdiff, hO₁] at hz
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hz.2
    have hinj_vec : ∀ c₀ c₁ c₂ : Fin 6, c₀ ∈ R → c₁ ∈ R → c₂ ∈ R →
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ → Function.Injective ![a₀, a₁, a₂, c₀, c₁, c₂] := by
      intro c₀ c₁ c₂ hc₀ hc₁ hc₂ h01 h02 h12
      obtain ⟨ha0c0, ha1c0, ha2c0⟩ := hdisj_R c₀ hc₀
      obtain ⟨ha0c1, ha1c1, ha2c1⟩ := hdisj_R c₁ hc₁
      obtain ⟨ha0c2, ha1c2, ha2c2⟩ := hdisj_R c₂ hc₂
      exact vec6_injective ha01 ha02 ha12 h01 h02 h12
        ha0c0 ha1c0 ha2c0 ha0c1 ha1c1 ha2c1 ha0c2 ha1c2 ha2c2
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    let b₁ := x₀ b₀
    let b₂ := (x₀ ^ 2) b₀
    have hb₁ : b₁ ∈ R := hxR b₀ hb₀
    have hb₂ : b₂ ∈ R := hxR b₁ hb₁
    by_cases hb01 : b₁ = b₀
    · obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hb₀, hRcard]; omega : 0 < (R.erase b₀).card)
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hc₀, Finset.card_erase_of_mem hb₀, hRcard]; omega :
        0 < ((R.erase b₀).erase c₀).card)
      have hc₀R : c₀ ∈ R := Finset.mem_of_mem_erase hc₀
      have hc₀b₀ : c₀ ≠ b₀ := (Finset.mem_erase.mp hc₀).1
      have hc₁c₀ : c₁ ≠ c₀ := (Finset.mem_erase.mp hc₁).1
      have hc₁R : c₁ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₁)
      have hc₁b₀ : c₁ ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₁)).1
      have hR_eq : R = {b₀, c₀, c₁} := (Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hb₀
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hc₀R
            · rw [Finset.mem_singleton] at hz; exact hz ▸ hc₁R)
        (by rw [Finset.card_insert_of_notMem (by simp [hc₀b₀.symm, hc₁b₀.symm]),
              Finset.card_insert_of_notMem (by simp [hc₁c₀.symm]),
              Finset.card_singleton, hRcard])).symm
      have hxc₀ : x₀ c₀ = c₀ := by
        by_contra hne
        have hxc₀_c₁ : x₀ c₀ = c₁ := by
          rcases Finset.mem_insert.mp (hR_eq ▸ hxR c₀ hc₀R) with h | h
          · exact absurd (x₀.injective (h.trans hb01.symm)) hc₀b₀
          · rcases Finset.mem_insert.mp h with h | h
            · exact absurd h hne
            · exact Finset.mem_singleton.mp h
        have hxc₁_c₀ : x₀ c₁ = c₀ := by
          rcases Finset.mem_insert.mp (hR_eq ▸ hxR c₁ hc₁R) with h | h
          · exact absurd (x₀.injective (h.trans hb01.symm)) hc₁b₀
          · rcases Finset.mem_insert.mp h with h | h
            · exact h
            · exact absurd (x₀.injective ((Finset.mem_singleton.mp h).trans hxc₀_c₁.symm)) hc₁c₀
        let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 4
        have hs₀ : Equiv.Perm.sign σ₀ = -1 := by decide
        refine (sign_neg_one_of_vec_perm ![a₀, a₁, a₂, c₀, c₁, b₀]
          (hinj_vec c₀ c₁ b₀ hc₀R hc₁R hb₀ hc₁c₀.symm hc₀b₀ hc₁b₀) x σ₀ hs₀
          fun i ↦ ?_).elim
        change x₀ (![a₀, a₁, a₂, c₀, c₁, b₀] i) = ![a₀, a₁, a₂, c₀, c₁, b₀] (σ₀ i)
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [show σ₀ 0 = 1 by decide]; rfl
        · rw [show σ₀ 1 = 2 by decide]; exact hx_a₁
        · rw [show σ₀ 2 = 0 by decide]; exact hx_a₂
        · rw [show σ₀ 3 = 4 by decide]; exact hxc₀_c₁
        · rw [show σ₀ 4 = 3 by decide]; exact hxc₁_c₀
        · rw [show σ₀ 5 = 5 by decide]; exact hb01
      have hxc₁ : x₀ c₁ = c₁ := by
        rcases Finset.mem_insert.mp (hR_eq ▸ hxR c₁ hc₁R) with h | h
        · exact absurd (x₀.injective (h.trans hb01.symm)) hc₁b₀
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd (x₀.injective (h.trans hxc₀.symm)) hc₁c₀
          · exact Finset.mem_singleton.mp h
      have hx_fix_R : ∀ z, z ∈ R ↔ x₀ z = z := fun z ↦ by
        constructor
        · intro hz
          rw [hR_eq] at hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hb01
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hxc₀
            · rw [Finset.mem_singleton] at hz; subst hz; exact hxc₁
        · intro hfix
          by_contra hnot
          have hzO : z ∈ orbit a₀ := by
            by_contra hzO
            exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzO⟩)
          rw [hO₁] at hzO
          rcases Finset.mem_insert.mp hzO with rfl | hzO
          · exact ha01 hfix.symm
          · rcases Finset.mem_insert.mp hzO with rfl | hzO
            · exact ha12 (by simpa [a₁, a₂, sq] using hfix.symm)
            · rw [Finset.mem_singleton] at hzO; subst hzO; exact ha02 (hx_a₂.symm.trans hfix)
      have hy_R_and_O : ∀ y : Equiv.Perm (Fin 6), Commute x₀ y →
          (∀ z ∈ R, y z ∈ R) ∧ (∀ z ∈ orbit a₀, y z ∈ orbit a₀) := fun y hxy ↦ by
        have hyR : ∀ z ∈ R, y z ∈ R := fun z hz ↦ by
          rw [hx_fix_R, ← Equiv.Perm.mul_apply, hxy.eq, Equiv.Perm.mul_apply, (hx_fix_R z).mp hz]
        exact ⟨hyR, fun z hz ↦ by
          have hz' : z ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hzr ↦ (Finset.mem_sdiff.mp hzr).2 hz⟩
          have hyz := perm_preserve_compl y R hyR z hz'
          rw [Finset.mem_sdiff] at hyz
          by_contra hnot
          exact hyz.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)⟩
      obtain ⟨huR, huO⟩ := hy_R_and_O u₀ hxu₀
      obtain ⟨hvR, hvO⟩ := hy_R_and_O v₀ hxv₀
      obtain ⟨r, hur, _⟩ := hy_orb_mem u₀ hxu₀ (huO a₀ (by rw [hO₁]; simp))
      obtain ⟨s, hvs, _⟩ := hy_orb_mem v₀ hxv₀ (hvO a₀ (by rw [hO₁]; simp))
      let u' : alternatingGroup (Fin 6) := (x⁻¹) ^ r * u
      let v' : alternatingGroup (Fin 6) := (x⁻¹) ^ s * v
      have hu'_out : ∀ z : Fin 6, z ∉ ({b₀, c₀, c₁} : Finset (Fin 6)) → u'.1 z = z :=
        fun z hz ↦ by
          have hzO : z ∈ orbit a₀ := by
            by_contra hno
            exact hz (hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno⟩)
          change ((x₀⁻¹ ^ r) * u₀) z = z
          rw [Equiv.Perm.mul_apply, hur z hzO, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel,
            Equiv.Perm.coe_one, id_eq]
      have hv'_out : ∀ z : Fin 6, z ∉ ({b₀, c₀, c₁} : Finset (Fin 6)) → v'.1 z = z :=
        fun z hz ↦ by
          have hzO : z ∈ orbit a₀ := by
            by_contra hno
            exact hz (hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno⟩)
          change ((x₀⁻¹ ^ s) * v₀) z = z
          rw [Equiv.Perm.mul_apply, hvs z hzO, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel,
            Equiv.Perm.coe_one, id_eq]
      have hx_inv_fix_R : ∀ t : ℕ, ∀ z ∈ R, (x₀⁻¹ ^ t) z = z := fun t z hz ↦ by
        have h1 : x₀⁻¹ z = z := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          exact ((hx_fix_R z).mp hz).symm
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h1]
      have hu'_R : ∀ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)),
          u'.1 z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)) := fun z hz ↦ by
        rw [← hR_eq] at hz ⊢
        change ((x₀⁻¹ ^ r) * u₀) z ∈ R
        rw [Equiv.Perm.mul_apply, hx_inv_fix_R r (u₀ z) (huR z hz)]
        exact huR z hz
      have hv'_R : ∀ z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)),
          v'.1 z ∈ ({b₀, c₀, c₁} : Finset (Fin 6)) := fun z hz ↦ by
        rw [← hR_eq] at hz ⊢
        change ((x₀⁻¹ ^ s) * v₀) z ∈ R
        rw [Equiv.Perm.mul_apply, hx_inv_fix_R s (v₀ z) (hvR z hz)]
        exact hvR z hz
      have hcomm' := alt_six_fix_three_comm hc₀b₀.symm hc₁b₀.symm hc₁c₀.symm
        u' v' hu'_out hv'_out hu'_R hv'_R
      have hu_eq : u₀ = x₀ ^ r * u'.1 := by
        change u₀ = x₀ ^ r * (x₀⁻¹ ^ r * u₀)
        rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      have hv_eq : v₀ = x₀ ^ s * v'.1 := by
        change v₀ = x₀ ^ s * (x₀⁻¹ ^ s * v₀)
        rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      have hxc_u' : Commute x₀ u'.1 := ((Commute.refl x₀).inv_right.pow_right r).mul_right hxu₀
      have hxc_v' : Commute x₀ v'.1 := ((Commute.refl x₀).inv_right.pow_right s).mul_right hxv₀
      rw [hu_eq, hv_eq]
      exact ((Commute.refl x₀).pow_pow r s).mul_left (hxc_u'.symm.pow_right s)
        |>.mul_right ((hxc_v'.pow_left r).mul_left hcomm') |>.eq
    · by_cases hb02 : b₂ = b₀
      · have hb₁_er : b₁ ∈ R.erase b₀ := Finset.mem_erase.mpr ⟨hb01, hb₁⟩
        obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hb₁_er, Finset.card_erase_of_mem hb₀, hRcard]; omega :
          0 < ((R.erase b₀).erase b₁).card)
        have hc₀R : c₀ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₀)
        have hc₀b₁ : c₀ ≠ b₁ := (Finset.mem_erase.mp hc₀).1
        have hc₀b₀ : c₀ ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₀)).1
        have hb01' : b₀ ≠ b₁ := Ne.symm hb01
        have hR_eq : R = {b₀, b₁, c₀} := (Finset.eq_of_subset_of_card_le
          (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hb₀
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hb₁
              · rw [Finset.mem_singleton] at hz; exact hz ▸ hc₀R)
          (by rw [Finset.card_insert_of_notMem (by simp [hb01', hc₀b₀.symm]),
                Finset.card_insert_of_notMem (by simp [hc₀b₁.symm]),
                Finset.card_singleton, hRcard])).symm
        have hxc₀ : x₀ c₀ = c₀ := by
          rcases Finset.mem_insert.mp (hR_eq ▸ hxR c₀ hc₀R) with h | h
          · exact absurd (x₀.injective (h.trans hb02.symm)) hc₀b₁
          · rcases Finset.mem_insert.mp h with h | h
            · exact absurd (x₀.injective h) hc₀b₀
            · exact Finset.mem_singleton.mp h
        let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 4
        have hs₀ : Equiv.Perm.sign σ₀ = -1 := by decide
        refine (sign_neg_one_of_vec_perm ![a₀, a₁, a₂, b₀, b₁, c₀]
          (hinj_vec b₀ b₁ c₀ hb₀ hb₁ hc₀R hb01' hc₀b₀.symm hc₀b₁.symm) x σ₀ hs₀
          fun i ↦ ?_).elim
        change x₀ (![a₀, a₁, a₂, b₀, b₁, c₀] i) = ![a₀, a₁, a₂, b₀, b₁, c₀] (σ₀ i)
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [show σ₀ 0 = 1 by decide]; rfl
        · rw [show σ₀ 1 = 2 by decide]; exact hx_a₁
        · rw [show σ₀ 2 = 0 by decide]; exact hx_a₂
        · rw [show σ₀ 3 = 4 by decide]; rfl
        · rw [show σ₀ 4 = 3 by decide]; simpa [b₁, b₂, sq] using hb02
        · rw [show σ₀ 5 = 5 by decide]; exact hxc₀
      · have hb01' : b₀ ≠ b₁ := Ne.symm hb01
        have hb02' : b₀ ≠ b₂ := Ne.symm hb02
        have hb12 : b₁ ≠ b₂ := fun h ↦ hb01 (x₀.injective (by simpa [b₁, b₂, sq] using h.symm))
        have hR_eq : R = {b₀, b₁, b₂} := (Finset.eq_of_subset_of_card_le
          (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hb₀
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hb₁
              · rw [Finset.mem_singleton] at hz; exact hz ▸ hb₂)
          (by rw [Finset.card_insert_of_notMem (by simp [hb01', hb02']),
                Finset.card_insert_of_notMem (by simp [hb12]),
                Finset.card_singleton, hRcard])).symm
        have hy_not_R : ∀ y : alternatingGroup (Fin 6), Commute x₀ y.1 → y.1 a₀ ∈ orbit a₀ := by
          intro y hxy
          by_contra hnot
          have hyd₀R : y.1 a₀ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          let d₀ := y.1 a₀
          let d₁ := x₀ d₀
          let d₂ := (x₀ ^ 2) d₀
          have hd₁R : d₁ ∈ R := hxR d₀ hyd₀R
          have hd₂R : d₂ ∈ R := hxR d₁ hd₁R
          have hy_a₁ : y.1 a₁ = d₁ := by
            change y.1 (x₀ a₀) = x₀ (y.1 a₀)
            rw [← Equiv.Perm.mul_apply, ← hxy.eq, Equiv.Perm.mul_apply]
          have hy_a₂ : y.1 a₂ = d₂ := by
            change y.1 ((x₀ ^ 2) a₀) = (x₀ ^ 2) (y.1 a₀)
            rw [← Equiv.Perm.mul_apply, ← (hxy.pow_left 2).eq, Equiv.Perm.mul_apply]
          have hd01 : d₀ ≠ d₁ := fun h ↦ ha01 (y.1.injective (h.trans hy_a₁.symm))
          have hd02 : d₀ ≠ d₂ := fun h ↦ ha02 (y.1.injective (h.trans hy_a₂.symm))
          have hd12 : d₁ ≠ d₂ := fun h ↦ hd01 (x₀.injective (by simpa [d₁, d₂, sq] using h))
          have hd_eq : R = {d₀, d₁, d₂} := (Finset.eq_of_subset_of_card_le
            (fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hyd₀R
              · rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hd₁R
                · rw [Finset.mem_singleton] at hz; exact hz ▸ hd₂R)
            (by rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]),
                  Finset.card_insert_of_notMem (by simp [hd12]),
                  Finset.card_singleton, hRcard])).symm
          have hyd₀_O : y.1 d₀ ∈ orbit a₀ := by
            by_contra hbad
            have hmemR : y.1 d₀ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbad⟩
            rw [hd_eq] at hmemR
            rcases Finset.mem_insert.mp hmemR with h | h
            · have ha : a₀ ∈ orbit a₀ := by rw [hO₁]; simp
              have hd0_eq : y.1 a₀ = a₀ := y.1.injective h
              exact hnot (hd0_eq.symm ▸ ha)
            · rcases Finset.mem_insert.mp h with h | h
              · have ha : a₁ ∈ orbit a₀ := by rw [hO₁]; simp
                have hd0_eq : y.1 a₀ = a₁ := y.1.injective (h.trans hy_a₁.symm)
                exact hnot (hd0_eq.symm ▸ ha)
              · rw [Finset.mem_singleton] at h
                have ha : a₂ ∈ orbit a₀ := by rw [hO₁]; simp
                have hd0_eq : y.1 a₀ = a₂ := y.1.injective (h.trans hy_a₂.symm)
                exact hnot (hd0_eq.symm ▸ ha)
          have hyd₁ : y.1 d₁ = x₀ (y.1 d₀) := by
            change y.1 (x₀ d₀) = x₀ (y.1 d₀)
            rw [← Equiv.Perm.mul_apply, ← hxy.eq, Equiv.Perm.mul_apply]
          have hyd₂ : y.1 d₂ = (x₀ ^ 2) (y.1 d₀) := by
            change y.1 ((x₀ ^ 2) d₀) = (x₀ ^ 2) (y.1 d₀)
            rw [← Equiv.Perm.mul_apply, ← (hxy.pow_left 2).eq, Equiv.Perm.mul_apply]
          rw [hO₁] at hyd₀_O
          rcases Finset.mem_insert.mp hyd₀_O with hda | hda
          · let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
            have hs₀ : Equiv.Perm.sign σ₀ = -1 := by decide
            refine sign_neg_one_of_vec_perm ![a₀, a₁, a₂, d₀, d₁, d₂]
              (hinj_vec d₀ d₁ d₂ hyd₀R hd₁R hd₂R hd01 hd02 hd12) y σ₀ hs₀ fun i ↦ ?_
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            · rw [show σ₀ 0 = 3 by decide]; rfl
            · rw [show σ₀ 1 = 4 by decide]; exact hy_a₁
            · rw [show σ₀ 2 = 5 by decide]; exact hy_a₂
            · rw [show σ₀ 3 = 0 by decide]; exact hda
            · rw [show σ₀ 4 = 1 by decide]; simp [hyd₁, hda, a₁]
            · rw [show σ₀ 5 = 2 by decide]; simp [hyd₂, hda, a₂]
          · rcases Finset.mem_insert.mp hda with hda | hda
            · let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 0 2 * Equiv.swap 0 4 *
                Equiv.swap 0 1 * Equiv.swap 0 3
              have hs₀ : Equiv.Perm.sign σ₀ = -1 := by decide
              refine sign_neg_one_of_vec_perm ![a₀, a₁, a₂, d₀, d₁, d₂]
                (hinj_vec d₀ d₁ d₂ hyd₀R hd₁R hd₂R hd01 hd02 hd12) y σ₀ hs₀ fun i ↦ ?_
              fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
              · rw [show σ₀ 0 = 3 by decide]; rfl
              · rw [show σ₀ 1 = 4 by decide]; exact hy_a₁
              · rw [show σ₀ 2 = 5 by decide]; exact hy_a₂
              · rw [show σ₀ 3 = 1 by decide]; exact hda
              · rw [show σ₀ 4 = 2 by decide]; simp [hyd₁, hda, hx_a₁]
              · rw [show σ₀ 5 = 0 by decide]
                calc y.1 d₂ = (x₀ ^ 2) a₁ := by rw [hyd₂, hda]
                  _ = x₀ (x₀ a₁) := by simp [sq]
                  _ = a₀ := by rw [hx_a₁, hx_a₂]
            · rw [Finset.mem_singleton] at hda
              let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 5 *
                Equiv.swap 0 2 * Equiv.swap 0 3
              have hs₀ : Equiv.Perm.sign σ₀ = -1 := by decide
              refine sign_neg_one_of_vec_perm ![a₀, a₁, a₂, d₀, d₁, d₂]
                (hinj_vec d₀ d₁ d₂ hyd₀R hd₁R hd₂R hd01 hd02 hd12) y σ₀ hs₀ fun i ↦ ?_
              fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
              · rw [show σ₀ 0 = 3 by decide]; rfl
              · rw [show σ₀ 1 = 4 by decide]; exact hy_a₁
              · rw [show σ₀ 2 = 5 by decide]; exact hy_a₂
              · rw [show σ₀ 3 = 2 by decide]; exact hda
              · rw [show σ₀ 4 = 0 by decide]; simp [hyd₁, hda, hx_a₂]
              · rw [show σ₀ 5 = 1 by decide]
                calc y.1 d₂ = (x₀ ^ 2) a₂ := by rw [hyd₂, hda]
                  _ = x₀ (x₀ a₂) := by simp [sq]
                  _ = a₁ := by rw [hx_a₂]
        obtain ⟨r, hur, huO⟩ := hy_orb_mem u₀ hxu₀ (hy_not_R u hxu₀)
        obtain ⟨s, hvs, hvO⟩ := hy_orb_mem v₀ hxv₀ (hy_not_R v hxv₀)
        have huR := perm_preserve_compl u₀ (orbit a₀) huO
        have hvR := perm_preserve_compl v₀ (orbit a₀) hvO
        have hR_orb : ∀ y : Equiv.Perm (Fin 6), Commute x₀ y → (∀ z ∈ R, y z ∈ R) →
            ∃ t : ℕ, ∀ z ∈ R, y z = (x₀ ^ t) z := by
          intro y hxy hyR
          have hyb₀ : y b₀ ∈ R := hyR b₀ hb₀
          rw [hR_eq] at hyb₀
          have hchoose : ∃ t : ℕ, y b₀ = (x₀ ^ t) b₀ := by
            rcases Finset.mem_insert.mp hyb₀ with h | h
            · exact ⟨0, by simpa using h⟩
            · rcases Finset.mem_insert.mp h with h | h
              · exact ⟨1, by simpa [b₁] using h⟩
              · rw [Finset.mem_singleton] at h
                exact ⟨2, by simpa [b₂] using h⟩
          obtain ⟨t, ht⟩ := hchoose
          refine ⟨t, fun z hz ↦ ?_⟩
          rw [hR_eq] at hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ht
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact perm_comm_of_iterate_eq x₀ y hxy b₀ t ht 1
            · rw [Finset.mem_singleton] at hz; subst hz
              exact perm_comm_of_iterate_eq x₀ y hxy b₀ t ht 2
        obtain ⟨tu, htu⟩ := hR_orb u₀ hxu₀ huR
        obtain ⟨tv, htv⟩ := hR_orb v₀ hxv₀ hvR
        refine Equiv.ext fun z ↦ ?_
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        by_cases hz : z ∈ orbit a₀
        · calc u₀ (v₀ z) = (x₀ ^ r) (v₀ z) := hur _ (hvO z hz)
            _ = (x₀ ^ r) ((x₀ ^ s) z) := by rw [hvs z hz]
            _ = ((x₀ ^ r) * (x₀ ^ s)) z := rfl
            _ = ((x₀ ^ s) * (x₀ ^ r)) z := by rw [← pow_add, ← pow_add, add_comm r s]
            _ = (x₀ ^ s) (u₀ z) := by rw [Equiv.Perm.mul_apply, ← hur z hz]
            _ = v₀ (u₀ z) := (hvs (u₀ z) (huO z hz)).symm
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
          calc u₀ (v₀ z) = (x₀ ^ tu) (v₀ z) := htu _ (hvR z hzR)
            _ = (x₀ ^ tu) ((x₀ ^ tv) z) := by rw [htv z hzR]
            _ = ((x₀ ^ tu) * (x₀ ^ tv)) z := rfl
            _ = ((x₀ ^ tv) * (x₀ ^ tu)) z := by rw [← pow_add, ← pow_add, add_comm tu tv]
            _ = (x₀ ^ tv) (u₀ z) := by rw [Equiv.Perm.mul_apply, ← htu z hzR]
            _ = v₀ (u₀ z) := (htv (u₀ z) (huR z hzR)).symm

private lemma exists_third_fin_three (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-! ### Triviality Below Degree $7$ and Exact Minimum Degree $x_3 = 7$ -/

/-- Every homomorphism from $\mathrm{SAut}(F_3)$ to $A_6$ is trivial. -/
theorem hom_specialAut_three_to_alt_six_eq_one
    (ψ : FreeGroup.specialAut 3 →* alternatingGroup (Fin 6)) : ψ = 1 := by
  refine eq_one_of_rho_sq_eq_one_of_slModTwo_trivial (by decide : 3 ≤ 3) ψ ?_ fun Φ ↦ ?_
  · intro i j hij
    by_contra hne
    obtain ⟨k, hki, hkj⟩ := exists_third_fin_three i j
    have hik : i ≠ k := hki.symm
    let x := ψ (FreeGroup.rhoTransvection hij)
    let u := ψ (FreeGroup.lambdaTransvection hik)
    let v := (ψ (FreeGroup.rhoTransvection hkj))⁻¹
    have hxu : Commute x u := (FreeGroup.transvection_r1_rho_lambda hij hik hik hij.symm).map ψ
    have hxv : Commute x v :=
      ((FreeGroup.transvection_r1_rho hij hkj hik hij hkj.symm).map ψ).inv_right
    have huv : Commute u v := alt_six_centralizer_comm x u v hne hxu hxv
    have hcomm_one : ⁅u, v⁆ = 1 := by
      rw [commutatorElement_def, huv.eq]
      group
    have hlam_eq := congrArg ψ (FreeGroup.commutator_lambda_rho_inv_eq_lambda hik hkj hij)
    rw [map_commutatorElement, map_inv] at hlam_eq
    have hlam_one : ψ (FreeGroup.lambdaTransvection hij) = 1 := by
      simpa [u, v, hcomm_one] using hlam_eq.symm
    have hconj := congrArg ψ (FreeGroup.gerstenW_sq_conj_rhoTransvection hij)
    rw [map_mul, map_mul, map_inv, hlam_one] at hconj
    have hx_one : x = 1 := by
      calc x = (ψ (FreeGroup.gerstenW hij ^ 2))⁻¹ *
              (ψ (FreeGroup.gerstenW hij ^ 2) * x * (ψ (FreeGroup.gerstenW hij ^ 2))⁻¹) *
              ψ (FreeGroup.gerstenW hij ^ 2) := by group
        _ = (ψ (FreeGroup.gerstenW hij ^ 2))⁻¹ * 1 * ψ (FreeGroup.gerstenW hij ^ 2) := by
            rw [hconj]
        _ = 1 := by group
    exact hne (by rw [show ψ (FreeGroup.rhoTransvection hij) = x from rfl, hx_one, one_pow])
  · exact Matrix.SpecialLinearGroup.hom_modTwo_to_alternating_eq_one (by decide) (by decide) Φ

/-- Every permutation homomorphism $\mathrm{SAut}(F_3) \to \mathrm{Sym}(\mathrm{Fin}\,m)$ with
$m < 7$ is trivial. -/
theorem hom_specialAut_three_fin_eq_one_of_lt {m : ℕ} (hm : m < 7)
    (ψ : FreeGroup.specialAut 3 →* Equiv.Perm (Fin m)) : ψ = 1 := by
  have hcard : Nat.card (Fin m) ≤ 6 := by
    rw [Nat.card_fin]
    omega
  obtain ⟨ψ', hψ'⟩ := alternatingGroup_hom_of_perm_hom (by decide : 3 ≤ 3) hcard ψ
  exact hψ'.mp (hom_specialAut_three_to_alt_six_eq_one ψ')

/-- Every permutation homomorphism from $\mathrm{SAut}(F_3)$ into $\mathrm{Sym}(X)$ for a finite
type $X$ with $\mathrm{Nat.card}\,X < 7$ is trivial. -/
theorem hom_specialAut_three_eq_one_of_card_lt {X : Type*} [Finite X] (hX : Nat.card X < 7)
    (ψ : FreeGroup.specialAut 3 →* Equiv.Perm X) : ψ = 1 :=
  hom_perm_eq_one_of_forall_fin_lt (fun hm ↦ hom_specialAut_three_fin_eq_one_of_lt hm) hX ψ

/-- Every multiplicative action of $\mathrm{SAut}(F_3)$ on a finite type $X$ with fewer than $7$
elements fixes every point. -/
theorem smul_eq_self_of_specialAut_three_of_card_lt {X : Type*} [Finite X]
    [MulAction (FreeGroup.specialAut 3) X] (hX : Nat.card X < 7)
    (g : FreeGroup.specialAut 3) (x : X) : g • x = x :=
  smul_eq_self_of_forall_fin_lt (fun hm ↦ hom_specialAut_three_fin_eq_one_of_lt hm) hX g x

/-- Cardinal-guarded triviality: every multiplicative action of $\mathrm{SAut}(F_3)$ on any type
$X$ satisfying $\mathrm{ENat.card}\,X < 7$ fixes every point. -/
theorem smul_eq_self_of_specialAut_three_of_enatCard_lt {X : Type*}
    [MulAction (FreeGroup.specialAut 3) X] (hX : ENat.card X < 7)
    (g : FreeGroup.specialAut 3) (x : X) : g • x = x :=
  smul_eq_self_of_enatCard_lt (k := 7) (fun hm ↦ hom_specialAut_three_fin_eq_one_of_lt hm) hX g x

/-- The smallest cardinality of a finite set admitting a nontrivial action of $\mathrm{SAut}(F_3)$
is $7$. -/
theorem smallestActionCard_three : smallestActionCard 3 = 7 :=
  (smallestActionCard_eq_iff (by decide : 2 ≤ 3)).mpr
    ⟨nontrivialActionCard_three_seven, fun hm ↦
      (not_nontrivialActionCard_iff 3 _).mpr (hom_specialAut_three_fin_eq_one_of_lt hm)⟩

/-- Equivalently, $7$ is the least natural number $m$ such that $\mathrm{SAut}(F_3)$ acts
nontrivially on a set of $m$ elements. -/
theorem isLeast_nontrivialActionCard_three :
    IsLeast { m : ℕ | NontrivialActionCard 3 m } 7 :=
  smallestActionCard_three ▸ isLeast_smallestActionCard (by decide : 2 ≤ 3)

end Papers.arxiv_2108_13152
