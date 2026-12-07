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

public import Papers.arxiv_2108_13152.RankThree
public import Papers.arxiv_2108_13152.SmallRanks
public import Papers.arxiv_2108_13152.SubgroupRestrictions

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group

/-!
# Monotonicity of Minimum Action Degrees and Closing Embeddings for $\mathrm{SAut}(F_n)$

This module formalizes the monotonicity theorem for the minimum nontrivial permutation action
degree $x_n$ of $\mathrm{SAut}(F_n)$ ($n \ge 2$) and the explicit alternating embeddings toward the
closing subgroup-extension question in Reemon Spector, *"On the Smallest Non-trivial Action of
$\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`,
`main.tex`), proved unconditionally under standard Lean axioms:

- **Centrality triviality lemma**: `eq_one_of_alt_central_in_range` proves Lemma 2.5(3) of
  Baumeister--Kielak--Pierro for all $n \ge 3$: if a homomorphism $\psi : \mathrm{SAut}(F_n) \to G$
  maps some nontrivial element $\sigma \in A_n$ into the center of $\mathrm{im}(\psi)$, then
  $\psi = 1$.
- **Stabilized embedding restriction**: `embSpecialAutSucc_altSubgroupHom` and
  `comp_embSpecialAutSucc_ne_one` show that for $k \ge 3$, restricting any nontrivial homomorphism
  out of $\mathrm{SAut}(F_{k+1})$ along $\mathrm{SAut}(F_k) \hookrightarrow \mathrm{SAut}(F_{k+1})$
  remains nontrivial.
- **Monotonicity of $(x_n)_{n \ge 2}$**: `nontrivialActionCard_of_succ`,
  `smallestActionCard_le_succ`, `smallestActionCard_le_of_le`, and `monotoneOn_smallestActionCard`
  combine the sharp rank-$2$ and rank-$3$ values ($x_2 = 2 \le 7 = x_3$) with the $k \ge 3$
  restriction step to establish $x_m \le x_n$ for all $2 \le m \le n$.
- **Explicit degree-$14$ alternating embeddings for $n = 5$**: `altSixToAltFourteen` and
  `signedSpecialFiveToAltFourteen` construct injective homomorphisms
  $A_6 \hookrightarrow A_{14}$ and $K_5 \hookrightarrow A_{14}$ agreeing on $A_5$, yielding
  `questionFourOne_five_of_not_nontrivial_fourteen`.

## Main declarations

- `Papers.arxiv_2108_13152.eq_one_of_alt_central_in_range`
- `Papers.arxiv_2108_13152.embSpecialAutSucc_altSubgroupHom`,
  `Papers.arxiv_2108_13152.comp_embSpecialAutSucc_ne_one`,
  `Papers.arxiv_2108_13152.nontrivialActionCard_of_succ`
- `Papers.arxiv_2108_13152.smallestActionCard_le_succ`,
  `Papers.arxiv_2108_13152.smallestActionCard_le_of_le`,
  `Papers.arxiv_2108_13152.monotoneOn_smallestActionCard`
- `Papers.arxiv_2108_13152.altSixToAltFourteen`,
  `Papers.arxiv_2108_13152.altSixToAltFourteen_injective`,
  `Papers.arxiv_2108_13152.signedSpecialFiveToAltFourteen`,
  `Papers.arxiv_2108_13152.signedSpecialFiveToAltFourteen_injective`,
  `Papers.arxiv_2108_13152.altSixToAltFourteen_comp_altToAltNext`,
  `Papers.arxiv_2108_13152.questionFourOne_five_of_not_nontrivial_fourteen`

## Source correspondence

- `main.tex`: Proposition 3.11 (``,
  `main.tex:244-255`, citing Lemma 2.5(3) of Baumeister--Kielak--Pierro at `main.tex:252`), and
  Section 4 Closing Remarks and Question 4.1 (`main.tex:266-273`).

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Centrality of Nontrivial Alternating Elements Forces Triviality -/

private lemma exists_third_index {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {i, j}
  have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hinter : (Finset.univ : Finset (Fin n)) ∩ {i, j} = {i, j} := by simp
  rw [hinter, Finset.card_fin] at hcard
  obtain ⟨k, hk⟩ := Finset.card_pos.mp
    (by omega : 0 < (Finset.univ \ {i, j} : Finset (Fin n)).card)
  exact ⟨k, fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h]),
    fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])⟩

private lemma rhoTransvection_congr {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    FreeGroup.rhoTransvection h₁ = FreeGroup.rhoTransvection h₂ := by
  subst hi; subst hj; rfl

private lemma altSubgroupHom_conj_rho {n : ℕ} (σ : alternatingGroup (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.altSubgroupHom n σ * FreeGroup.rhoTransvection hij *
      (FreeGroup.altSubgroupHom n σ)⁻¹ =
      FreeGroup.rhoTransvection (σ.1.injective.ne hij) := by
  ext1
  exact FreeGroup.permSubgroupHom_conj_rhoTransvection σ.1 hij

/-- For $n \ge 3$, if a homomorphism $\psi : \mathrm{SAut}(F_n) \to G$ sends some nontrivial even
permutation $\sigma \in A_n$ into the center of the image of $\psi$, then $\psi$ is trivial. -/
theorem eq_one_of_alt_central_in_range {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (hcent : ∀ g : FreeGroup.specialAut n, Commute (ψ (FreeGroup.altSubgroupHom n σ)) (ψ g)) :
    ψ = 1 := by
  have hex : ∃ i : Fin n, σ.1 i ≠ i := by
    by_contra hall
    push Not at hall
    exact hσ (Subtype.ext (Equiv.ext hall))
  obtain ⟨i, hi⟩ := hex
  let j : Fin n := σ.1 i
  have hij : i ≠ j := hi.symm
  let l : Fin n := σ.1⁻¹ i
  have hσl : σ.1 l = i := σ.1.apply_symm_apply i
  have hli : l ≠ i := by
    intro hle
    apply hi
    calc σ.1 i = σ.1 l := by rw [hle]
      _ = i := hσl
  have hconj :
      FreeGroup.altSubgroupHom n σ * FreeGroup.rhoTransvection hli *
        (FreeGroup.altSubgroupHom n σ)⁻¹ = FreeGroup.rhoTransvection hij := by
    rw [altSubgroupHom_conj_rho σ hli]
    exact rhoTransvection_congr (σ.1.injective.ne hli) hij hσl rfl
  have hψ_eq : ψ (FreeGroup.rhoTransvection hij) = ψ (FreeGroup.rhoTransvection hli) := by
    have hmap := congrArg ψ hconj
    rw [map_mul, map_mul, map_inv, (hcent (FreeGroup.rhoTransvection hli)).eq] at hmap
    calc ψ (FreeGroup.rhoTransvection hij)
        = ψ (FreeGroup.rhoTransvection hli) * ψ (FreeGroup.altSubgroupHom n σ) *
            (ψ (FreeGroup.altSubgroupHom n σ))⁻¹ := hmap.symm
      _ = ψ (FreeGroup.rhoTransvection hli) := by group
  obtain ⟨k, hki, hkj⟩ := exists_third_index hn i j
  have hcomm_li :
      Commute (ψ (FreeGroup.rhoTransvection hki)) (ψ (FreeGroup.rhoTransvection hli)) := by
    by_cases hkl : k = l
    · subst hkl
      exact Commute.refl _
    · exact (FreeGroup.transvection_r1_rho hki hli hkl hki hli.symm).map ψ
  have hcomm_ij :
      Commute (ψ (FreeGroup.rhoTransvection hki)) (ψ (FreeGroup.rhoTransvection hij)) := by
    rwa [hψ_eq]
  have hcomm_inv :
      Commute (ψ (FreeGroup.rhoTransvection hki))⁻¹ (ψ (FreeGroup.rhoTransvection hij))⁻¹ :=
    hcomm_ij.inv_inv
  have hr2 := congrArg ψ (gersten_r2_rho hki hij hkj)
  rw [map_commutatorElement, map_inv, map_inv, map_inv] at hr2
  have hinv_one : (ψ (FreeGroup.rhoTransvection hkj))⁻¹ = 1 := by
    rw [← hr2, commutatorElement_def, hcomm_inv.eq]
    group
  have hkj_one : ψ (FreeGroup.rhoTransvection hkj) = 1 := inv_eq_one.mp hinv_one
  exact eq_one_of_rho_eq_one_pair hn ψ hkj hkj_one

/-! ### Restriction Along Stabilized Rank Inclusion and Monotonicity -/

/-- The stabilized rank embedding $\mathrm{SAut}(F_n) \hookrightarrow \mathrm{SAut}(F_{n+1})$
intertwines the basis-permutation embeddings of $A_n$ and $A_{n+1}$. -/
@[simp, grind =]
theorem embSpecialAutSucc_altSubgroupHom (n : ℕ) (σ : alternatingGroup (Fin n)) :
    FreeGroup.embSpecialAutSucc n (FreeGroup.altSubgroupHom n σ) =
      FreeGroup.altSubgroupHom (n + 1) (altToAltNext n σ) := by
  ext1
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [FreeGroup.coe_embSpecialAutSucc, FreeGroup.embMulAutSucc_last,
      FreeGroup.coe_altSubgroupHom, ← FreeGroup.permSubgroupHom_def, FreeGroup.permSubgroupHom_of,
      coe_altToAltNext, FreeGroup.permCastSuccHom_last]
  · rw [FreeGroup.coe_embSpecialAutSucc, FreeGroup.embMulAutSucc_castSucc,
      FreeGroup.coe_altSubgroupHom, ← FreeGroup.permSubgroupHom_def, FreeGroup.permSubgroupHom_of,
      FreeGroup.map.of, FreeGroup.coe_altSubgroupHom, ← FreeGroup.permSubgroupHom_def,
      FreeGroup.permSubgroupHom_of, coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc]

/-- For $k \ge 3$, restricting any nontrivial homomorphism out of $\mathrm{SAut}(F_{k+1})$ along
the stabilized inclusion $\mathrm{SAut}(F_k) \hookrightarrow \mathrm{SAut}(F_{k+1})$ produces a
nontrivial homomorphism out of $\mathrm{SAut}(F_k)$. -/
theorem comp_embSpecialAutSucc_ne_one {k : ℕ} (hk : 3 ≤ k) {G : Type*} [Group G]
    {ψ : FreeGroup.specialAut (k + 1) →* G} (hψ : ψ ≠ 1) :
    ψ.comp (FreeGroup.embSpecialAutSucc k) ≠ 1 := by
  intro hcomp
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  let c : Equiv.Perm (Fin k) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
  have hc_alt : c ∈ alternatingGroup (Fin k) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    decide
  let σ₀ : alternatingGroup (Fin k) := ⟨c, hc_alt⟩
  have hσ₀ : σ₀ ≠ 1 := by
    intro h1
    have hval : c i₀ = i₀ := DFunLike.congr_fun (congrArg Subtype.val h1) i₀
    have hc0 : c i₀ = i₁ := by
      dsimp only [c, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    exact h01 (hval.symm.trans hc0)
  have hσ_next : altToAltNext k σ₀ ≠ 1 := fun h1 ↦
    hσ₀ (altToAltNext_injective k (h1.trans (map_one (altToAltNext k)).symm))
  have hmap_one : ψ (FreeGroup.altSubgroupHom (k + 1) (altToAltNext k σ₀)) = 1 := by
    rw [← embSpecialAutSucc_altSubgroupHom k σ₀]
    exact DFunLike.congr_fun hcomp (FreeGroup.altSubgroupHom k σ₀)
  have hcent :
      ∀ g : FreeGroup.specialAut (k + 1),
        Commute (ψ (FreeGroup.altSubgroupHom (k + 1) (altToAltNext k σ₀))) (ψ g) := by
    intro g
    rw [hmap_one]
    exact Commute.one_left (ψ g)
  exact hψ (eq_one_of_alt_central_in_range (by omega : 3 ≤ k + 1) ψ hσ_next hcent)

/-- For $k \ge 3$, any nontrivial finite permutation action of $\mathrm{SAut}(F_{k+1})$ of degree
$m$ restricts to a nontrivial action of $\mathrm{SAut}(F_k)$ of degree $m$. -/
theorem nontrivialActionCard_of_succ {k m : ℕ} (hk : 3 ≤ k)
    (h : NontrivialActionCard (k + 1) m) : NontrivialActionCard k m := by
  rw [nontrivialActionCard_def] at h ⊢
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.comp (FreeGroup.embSpecialAutSucc k), comp_embSpecialAutSucc_ne_one hk hψ⟩

/-- For every $n \ge 2$, the minimum nontrivial action degree satisfies $x_n \le x_{n+1}$. -/
theorem smallestActionCard_le_succ {n : ℕ} (hn : 2 ≤ n) :
    smallestActionCard n ≤ smallestActionCard (n + 1) := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [smallestActionCard_two, smallestActionCard_three]
    decide
  · have hn3 : 3 ≤ n := by omega
    exact (isLeast_smallestActionCard hn).2
      (nontrivialActionCard_of_succ hn3
        (isLeast_smallestActionCard (by omega : 2 ≤ n + 1)).1)

/-- For all $2 \le m \le n$, the minimum nontrivial action degree satisfies $x_m \le x_n$. -/
theorem smallestActionCard_le_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    smallestActionCard m ≤ smallestActionCard n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (smallestActionCard_le_succ (hm.trans hmk))

/-- The sequence $(x_n)_{n \ge 2}$ of minimum nontrivial action degrees of $\mathrm{SAut}(F_n)$ is
monotone nondecreasing on $\{n \in \mathbb{N} \mid 2 \le n\}$. -/
theorem monotoneOn_smallestActionCard : MonotoneOn smallestActionCard (Set.Ici 2) :=
  fun _ hm _ _ hmn ↦ smallestActionCard_le_of_le hm hmn

/-! ### Explicit Embeddings $A_6 \hookrightarrow A_{14}$ and $K_5 \hookrightarrow A_{14}$ -/

private noncomputable def equivFourteen : ((Fin 6 × Bool) ⊕ Bool) ≃ Fin 14 :=
  Fintype.equivFinOfCardEq (by decide : Fintype.card ((Fin 6 × Bool) ⊕ Bool) = 14)

private noncomputable def liftToAltFourteen {G : Type*} [Group G]
    (f : G →* Equiv.Perm ((Fin 6 × Bool) ⊕ Bool))
    (hf : ∀ g, Equiv.Perm.sign (f g) = 1) :
    G →* alternatingGroup (Fin 14) where
  toFun g := ⟨equivFourteen.permCongrHom (f g), Equiv.Perm.mem_alternatingGroup.mpr <| by
    rw [Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr, hf g]⟩
  map_one' := Subtype.ext <| Equiv.ext fun _ ↦ by simp
  map_mul' g₁ g₂ := Subtype.ext <| by simp

private lemma liftToAltFourteen_injective {G : Type*} [Group G]
    (f : G →* Equiv.Perm ((Fin 6 × Bool) ⊕ Bool))
    (hf : ∀ g, Equiv.Perm.sign (f g) = 1) (hinj : Function.Injective f) :
    Function.Injective (liftToAltFourteen f hf) := by
  intro g₁ g₂ h
  have hperm : equivFourteen.permCongrHom (f g₁) = equivFourteen.permCongrHom (f g₂) :=
    congrArg Subtype.val h
  exact hinj (equivFourteen.permCongrHom.injective hperm)

private def permSixToX14Hom : Equiv.Perm (Fin 6) →* Equiv.Perm ((Fin 6 × Bool) ⊕ Bool) where
  toFun τ := Equiv.sumCongr (Equiv.prodCongr τ (Equiv.refl Bool)) (Equiv.refl Bool)
  map_one' := Equiv.ext fun x ↦ by rcases x with ⟨_, _⟩ | _ <;> rfl
  map_mul' _ _ := Equiv.ext fun x ↦ by rcases x with ⟨_, _⟩ | _ <;> rfl

private lemma sign_prodCongr_refl_bool {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) :
    Equiv.Perm.sign (Equiv.prodCongr τ (Equiv.refl Bool)) = 1 := by
  have heq :
      Equiv.prodCongr τ (Equiv.refl Bool) =
        (Equiv.prodComm Bool α).permCongr (Equiv.prodCongrRight fun _ : Bool ↦ τ) := by
    ext ⟨x, b⟩ <;> rfl
  rw [heq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
  have hbool : (∏ _ : Bool, Equiv.Perm.sign τ) = Equiv.Perm.sign τ * Equiv.Perm.sign τ := by
    rw [Fintype.prod_bool]
  rw [hbool]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma sign_permSixToX14Hom (τ : Equiv.Perm (Fin 6)) :
    Equiv.Perm.sign (permSixToX14Hom τ) = 1 := by
  dsimp only [permSixToX14Hom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Equiv.Perm.sign_sumCongr, sign_prodCongr_refl_bool]
  simp

/-- Explicit injective homomorphism $A_6 \hookrightarrow A_{14}$ acting diagonally on two copies of
`Fin 6` and fixing two auxiliary points. -/
noncomputable def altSixToAltFourteen :
    alternatingGroup (Fin 6) →* alternatingGroup (Fin 14) :=
  liftToAltFourteen (permSixToX14Hom.comp (alternatingGroup (Fin 6)).subtype)
    (fun σ ↦ sign_permSixToX14Hom σ.1)

/-- The diagonal embedding `altSixToAltFourteen` of $A_6$ into $A_{14}$ is injective. -/
theorem altSixToAltFourteen_injective : Function.Injective altSixToAltFourteen := by
  refine liftToAltFourteen_injective _ _ fun σ₁ σ₂ h ↦ Subtype.ext (Equiv.ext fun i ↦ ?_)
  have hi := DFunLike.congr_fun h (Sum.inl (i, true))
  dsimp only [MonoidHom.comp_apply, Subgroup.coe_subtype, permSixToX14Hom, MonoidHom.coe_mk,
    OneHom.coe_mk, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply] at hi
  exact (Prod.mk.inj (Sum.inl.inj hi)).1

private def boolFlipPerm : Bool → Equiv.Perm Bool
  | true => 1
  | false => Equiv.swap true false

private def tailSignHom : ℤˣ →* Equiv.Perm Bool where
  toFun u := if u = 1 then 1 else Equiv.swap true false
  map_one' := rfl
  map_mul' u₁ u₂ := by
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> decide

private lemma sign_tailSignHom (u : ℤˣ) : Equiv.Perm.sign (tailSignHom u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma lastCases_const_true :
    (fun k : Fin 6 ↦ Fin.lastCases (n := 5) true (fun _ ↦ true) k) = fun _ ↦ true := by
  funext k
  exact Fin.lastCases Fin.lastCases_last (fun i ↦ Fin.lastCases_castSucc i) k

private def signedPairFiveToX14 (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    Equiv.Perm ((Fin 6 × Bool) ⊕ Bool) :=
  Equiv.sumCongr
    (signedPermToPerm (FreeGroup.permCastSuccHom 5 σ) (Fin.lastCases true ε))
    (tailSignHom (Equiv.Perm.sign σ))

private lemma signedPairFiveToX14_one :
    signedPairFiveToX14 (Equiv.refl (Fin 5)) (fun _ ↦ true) = 1 := by
  refine Equiv.ext fun x ↦ ?_
  rcases x with ⟨k, b⟩ | c
  · dsimp only [signedPairFiveToX14]
    rw [lastCases_const_true]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, signedPermToPerm_apply]
    refine congrArg Sum.inl (Prod.ext ?_ ?_)
    · exact DFunLike.congr_fun (_root_.map_one (FreeGroup.permCastSuccHom 5)) k
    · cases b <;> rfl
  · rfl

private lemma signedPairFiveToX14_mul (σ₁ σ₂ : Equiv.Perm (Fin 5))
    (ε₁ ε₂ : Fin 5 → Bool) :
    signedPairFiveToX14 (σ₁ * σ₂) (fun i ↦ ε₂ i == ε₁ (σ₂ i)) =
      signedPairFiveToX14 σ₁ ε₁ * signedPairFiveToX14 σ₂ ε₂ := by
  refine Equiv.ext fun x ↦ ?_
  rcases x with ⟨k, b⟩ | c
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [signedPairFiveToX14, Equiv.Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
        signedPermToPerm_apply, FreeGroup.permCastSuccHom_last, Fin.lastCases_last]
      cases b <;> rfl
    · simp only [signedPairFiveToX14, Equiv.Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl,
        signedPermToPerm_apply, map_mul, FreeGroup.permCastSuccHom_castSucc,
        Fin.lastCases_castSucc]
      cases b <;> cases ε₂ i <;> cases ε₁ (σ₂ i) <;> rfl
  · simp only [signedPairFiveToX14, Equiv.Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr,
      map_mul]

private lemma sign_signedPairFiveToX14 {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → Bool}
    (hmem : FreeGroup.signedPermAut σ ε ∈ FreeGroup.specialAut 5) :
    Equiv.Perm.sign (signedPairFiveToX14 σ ε) = 1 := by
  let σ' : Equiv.Perm (Fin 6) := FreeGroup.permCastSuccHom 5 σ
  let ε' : Fin 6 → Bool := Fin.lastCases true ε
  let flipFactor : Equiv.Perm (Fin 6 × Bool) :=
    Equiv.prodCongrRight fun k : Fin 6 ↦ boolFlipPerm (ε' k)
  have hdecomp :
      signedPermToPerm σ' ε' = Equiv.prodCongr σ' (Equiv.refl Bool) * flipFactor := by
    refine Equiv.ext fun ⟨k, b⟩ ↦ Prod.ext rfl ?_
    dsimp only [signedPermToPerm_apply, flipFactor, Equiv.Perm.mul_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.prodCongrRight_apply]
    cases b <;> cases ε' k <;> rfl
  have hsign_flip :
      Equiv.Perm.sign flipFactor = ∏ i : Fin 5, if ε i then (1 : ℤˣ) else -1 := by
    dsimp only [flipFactor, ε']
    rw [Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_castSucc]
    have hlast :
        Equiv.Perm.sign (boolFlipPerm (Fin.lastCases (n := 5) true ε (Fin.last 5))) = 1 := by
      rw [Fin.lastCases_last]
      rfl
    have hcast : ∀ i : Fin 5,
        Equiv.Perm.sign (boolFlipPerm (Fin.lastCases true ε i.castSucc)) =
          if ε i then (1 : ℤˣ) else -1 := by
      intro i
      rw [Fin.lastCases_castSucc]
      cases ε i <;> decide
    rw [hlast, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ hcast i
  have hsign_left :
      Equiv.Perm.sign (signedPermToPerm σ' ε') =
        ∏ i : Fin 5, if ε i then (1 : ℤˣ) else -1 := by
    rw [hdecomp, map_mul, sign_prodCongr_refl_bool, one_mul, hsign_flip]
  have hdet := (FreeGroup.signedPermAut_mem_specialAut_iff σ ε).mp hmem
  apply Units.ext
  rw [Units.val_one]
  dsimp only [signedPairFiveToX14]
  rw [Equiv.Perm.sign_sumCongr, hsign_left, sign_tailSignHom, Units.val_mul, mul_comm]
  have hprod_val :
      ((∏ i : Fin 5, if ε i then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) =
        ∏ i : Fin 5, if ε i then (1 : ℤ) else -1 := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ε i <;> rfl
  rw [hprod_val]
  exact hdet

private noncomputable def extractSignedSpecial {n : ℕ} (g : FreeGroup.signedSpecialSubgroup n) :
    Equiv.Perm (Fin n) × (Fin n → Bool) :=
  (show ∃ p : Equiv.Perm (Fin n) × (Fin n → Bool), g.1.1 = FreeGroup.signedPermAut p.1 p.2 from
    let ⟨σ, ε, hg⟩ := FreeGroup.mem_signedSpecialSubgroup_iff.mp g.2; ⟨(σ, ε), hg⟩).choose

private lemma extractSignedSpecial_spec {n : ℕ} (g : FreeGroup.signedSpecialSubgroup n) :
    g.1.1 = FreeGroup.signedPermAut (extractSignedSpecial g).1 (extractSignedSpecial g).2 :=
  (show ∃ p : Equiv.Perm (Fin n) × (Fin n → Bool), g.1.1 = FreeGroup.signedPermAut p.1 p.2 from
    let ⟨σ, ε, hg⟩ := FreeGroup.mem_signedSpecialSubgroup_iff.mp g.2; ⟨(σ, ε), hg⟩).choose_spec

private lemma extractSignedSpecial_eq {n : ℕ} (g : FreeGroup.signedSpecialSubgroup n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (hg : g.1.1 = FreeGroup.signedPermAut σ ε) :
    extractSignedSpecial g = (σ, ε) := by
  obtain ⟨hσ, hε⟩ := FreeGroup.signedPermAut_injective ((extractSignedSpecial_spec g).symm.trans hg)
  exact Prod.ext hσ hε

private noncomputable def signedSpecialFiveToX14Hom :
    FreeGroup.signedSpecialSubgroup 5 →* Equiv.Perm ((Fin 6 × Bool) ⊕ Bool) where
  toFun g := signedPairFiveToX14 (extractSignedSpecial g).1 (extractSignedSpecial g).2
  map_one' := by
    have h := extractSignedSpecial_eq (1 : FreeGroup.signedSpecialSubgroup 5)
      (Equiv.refl (Fin 5)) (fun _ ↦ true) (FreeGroup.signedPermAut_refl 5).symm
    rw [h, signedPairFiveToX14_one]
  map_mul' g₁ g₂ := by
    let p₁ := extractSignedSpecial g₁
    let p₂ := extractSignedSpecial g₂
    have hmul : (g₁ * g₂).1.1 =
        FreeGroup.signedPermAut (p₁.1 * p₂.1) (fun i ↦ p₂.2 i == p₁.2 (p₂.1 i)) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, extractSignedSpecial_spec g₁,
        extractSignedSpecial_spec g₂, FreeGroup.signedPermAut_mul_signedPermAut]
    have h := extractSignedSpecial_eq (g₁ * g₂) (p₁.1 * p₂.1)
      (fun i ↦ p₂.2 i == p₁.2 (p₂.1 i)) hmul
    rw [h, signedPairFiveToX14_mul]

private lemma sign_signedSpecialFiveToX14Hom (g : FreeGroup.signedSpecialSubgroup 5) :
    Equiv.Perm.sign (signedSpecialFiveToX14Hom g) = 1 := by
  have hmem :
      FreeGroup.signedPermAut (extractSignedSpecial g).1 (extractSignedSpecial g).2 ∈
        FreeGroup.specialAut 5 := by
    rw [← extractSignedSpecial_spec g]
    exact g.1.2
  exact sign_signedPairFiveToX14 hmem

/-- Explicit injective homomorphism $K_5 \hookrightarrow A_{14}$ from the signed-permutation
subgroup $K_5 = B_5 \cap \mathrm{SAut}(F_5)$ into $A_{14}$ via $10$ signed generator points, $2$
stabilized points, and $2$ parity-compensating points. -/
noncomputable def signedSpecialFiveToAltFourteen :
    FreeGroup.signedSpecialSubgroup 5 →* alternatingGroup (Fin 14) :=
  liftToAltFourteen signedSpecialFiveToX14Hom sign_signedSpecialFiveToX14Hom

/-- The embedding `signedSpecialFiveToAltFourteen` of $K_5$ into $A_{14}$ is injective. -/
theorem signedSpecialFiveToAltFourteen_injective :
    Function.Injective signedSpecialFiveToAltFourteen := by
  refine liftToAltFourteen_injective _ _ fun g₁ g₂ h ↦ ?_
  have hσ : (extractSignedSpecial g₁).1 = (extractSignedSpecial g₂).1 := by
    refine Equiv.ext fun i ↦ Fin.castSucc_inj.mp ?_
    have hi := DFunLike.congr_fun h (Sum.inl (i.castSucc, true))
    simp only [signedSpecialFiveToX14Hom, MonoidHom.coe_mk, OneHom.coe_mk, signedPairFiveToX14,
      Equiv.sumCongr_apply, Sum.map_inl, signedPermToPerm_apply,
      FreeGroup.permCastSuccHom_castSucc] at hi
    exact (Prod.mk.inj (Sum.inl.inj hi)).1
  have hε : (extractSignedSpecial g₁).2 = (extractSignedSpecial g₂).2 := by
    funext i
    have hi := DFunLike.congr_fun h (Sum.inl (i.castSucc, true))
    simp only [signedSpecialFiveToX14Hom, MonoidHom.coe_mk, OneHom.coe_mk, signedPairFiveToX14,
      Equiv.sumCongr_apply, Sum.map_inl, signedPermToPerm_apply, Fin.lastCases_castSucc] at hi
    have hb := (Prod.mk.inj (Sum.inl.inj hi)).2
    simpa using hb
  refine Subtype.ext (Subtype.ext ?_)
  rw [extractSignedSpecial_spec g₁, extractSignedSpecial_spec g₂, hσ, hε]

/-- The explicit embeddings $A_6 \hookrightarrow A_{14}$ and $K_5 \hookrightarrow A_{14}$ agree
upon restriction to $A_5$. -/
theorem altSixToAltFourteen_comp_altToAltNext :
    altSixToAltFourteen.comp (altToAltNext 5) =
      signedSpecialFiveToAltFourteen.comp (altToSignedSpecial 5) := by
  refine MonoidHom.ext fun σ ↦ Subtype.ext <|
    congrArg equivFourteen.permCongrHom <| Equiv.ext fun x ↦ ?_
  have hpair :
      extractSignedSpecial (altToSignedSpecial 5 σ) = (σ.1, fun _ ↦ true) :=
    extractSignedSpecial_eq (altToSignedSpecial 5 σ) σ.1 (fun _ ↦ true)
      (FreeGroup.coe_altSubgroupHom 5 σ)
  have hsign : Equiv.Perm.sign σ.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
  dsimp only [signedSpecialFiveToX14Hom, MonoidHom.coe_mk, OneHom.coe_mk, permSixToX14Hom,
    Subgroup.coe_subtype, MonoidHom.comp_apply]
  rw [hpair]
  rcases x with ⟨k, b⟩ | c
  · dsimp only [signedPairFiveToX14]
    rw [lastCases_const_true]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, signedPermToPerm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, coe_altToAltNext]
    cases b <;> rfl
  · dsimp only [signedPairFiveToX14, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
    rw [hsign]
    rfl

@[simp, grind =]
theorem signedSpecialFiveToAltFourteen_altToSignedSpecial (σ : alternatingGroup (Fin 5)) :
    signedSpecialFiveToAltFourteen (altToSignedSpecial 5 σ) =
      altSixToAltFourteen (altToAltNext 5 σ) :=
  (DFunLike.congr_fun altSixToAltFourteen_comp_altToAltNext σ).symm

/-- Conditional resolution at rank $n = 5$ via $m = 14$: once every action of $\mathrm{SAut}(F_5)$
on $14$ points is shown to be trivial, the explicit embeddings `altSixToAltFourteen` and
`signedSpecialFiveToAltFourteen` witness `QuestionFourOne 5`. -/
theorem questionFourOne_five_of_not_nontrivial_fourteen
    (h14 : ¬ NontrivialActionCard 5 14) : QuestionFourOne 5 := by
  rw [questionFourOne_iff]
  exact ⟨14, altSixToAltFourteen, signedSpecialFiveToAltFourteen,
    altSixToAltFourteen_injective, signedSpecialFiveToAltFourteen_injective,
    altSixToAltFourteen_comp_altToAltNext, h14⟩

end Papers.arxiv_2108_13152
