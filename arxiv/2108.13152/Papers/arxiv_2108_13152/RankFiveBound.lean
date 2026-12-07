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

public import Papers.arxiv_2108_13152.RankFiveAltSixOrbit

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Triviality of $\mathrm{SAut}(F_5)$ Actions Below Degree $18$

This module proves Theorem 3.10 (``, `main.tex:223-238`) of Reemon Spector,
*"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **$A_6$-orbit decomposition on $17$ points**: applying `exists_alt_six_embedding_pair` to any
  putative nontrivial homomorphism $\psi : \mathrm{SAut}(F_5) \to A_{17}$ splits
  $\mathrm{Fin}\,17$ into two disjoint standard $6$-element $A_6$-orbits
  $O_+ \cup \{c_1\}$ and $O_- \cup \{c_2\}$ together with a $5$-element complement $R$, on which
  simplicity of $A_6$ ($|A_6| = 360 > 120 = |S_5|$) forces $A_6$ and $E_5$ to act trivially.
- **Elimination of $\psi(\rho_{01})$**: centralizer commutation with $S = C_{D_5'}(\rho_{01})$,
  commutation with $\rho_{23} = \alpha \rho_{01} \alpha^{-1}$ for $\alpha = (0\;2)(1\;3)$, the
  $A_6$-inversion identity $\sigma_1 \rho_{01} \sigma_1^{-1} = \rho_{01}^{-1}$ for
  $\sigma_1 = (1\;5)(2\;3)$, and Gersten's relation $(\mathrm{r}_2)$ force
  $\psi(\rho_{01}) = 1$ on $R$, $\{\iota(2, \pm), \iota(3, \pm), \iota(4, \pm)\}$, $\{c_1, c_2\}$,
  $\iota(1, \pm)$, and $\iota(0, \pm)$, yielding $\psi = 1$ via `eq_one_of_rho_eq_one_pair`.
- **Degree $< 18$ triviality**: every action of $\mathrm{SAut}(F_5)$ on a set of fewer than $18$
  elements is trivial (`hom_specialAut_five_to_alt_seventeen_eq_one`,
  `eighteen_le_smallestActionCard_five`).

## Main declarations

- `Papers.arxiv_2108_13152.hom_specialAut_five_to_alt_seventeen_eq_one`
- `Papers.arxiv_2108_13152.hom_specialAut_five_fin_eq_one_of_lt`
- `Papers.arxiv_2108_13152.hom_specialAut_five_eq_one_of_card_lt`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_five_of_card_lt`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_five_of_enatCard_lt`
- `Papers.arxiv_2108_13152.five_not_nontrivialActionCard_of_lt`
- `Papers.arxiv_2108_13152.eighteen_le_smallestActionCard_five`

## Source correspondence

- `main.tex`: Theorem 3.10 (``, lines 223–238),
  together with Lemma 3.4, Lemma 3.5, Corollary 3.6, Remark 3.8, and Lemma 3.9.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Conjugation and Centralizer Identities for $\rho_{01}$ in Rank $5$ -/

private def swapZeroTwoOneThree : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def cycleZeroOneTwo : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def cycleOneTwoThree : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def cycleTwoThreeFour : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 2 3 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def swapOneFiveTwoThree : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 1 5 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma altSubgroupHom_conj_rhoTransvection_eq (σ : alternatingGroup (Fin 5))
    {i j i' j' : Fin 5} (hij : i ≠ j) (hi'j' : i' ≠ j')
    (hi : σ.1 i = i') (hj : σ.1 j = j') :
    FreeGroup.altSubgroupHom 5 σ * FreeGroup.rhoTransvection hij *
      (FreeGroup.altSubgroupHom 5 σ)⁻¹ = FreeGroup.rhoTransvection hi'j' := by
  ext1
  have h := FreeGroup.permSubgroupHom_conj_rhoTransvection σ.1 hij
  subst hi hj
  exact h

private lemma rhoZeroOne_of_zero' :
    (rhoZeroOne (by decide : 2 ≤ 5)).1 (FreeGroup.of 0) =
      FreeGroup.of 0 * FreeGroup.of 1 :=
  rhoZeroOne_of_zero (by decide)

private lemma rhoZeroOne_of_ne' {k : Fin 5} (hk : k ≠ 0) :
    (rhoZeroOne (by decide : 2 ≤ 5)).1 (FreeGroup.of k) = FreeGroup.of k :=
  rhoZeroOne_of_ne (by decide) hk

private lemma rhoZeroOne_symm_of_zero :
    (rhoZeroOne (by decide : 2 ≤ 5)).1.symm (FreeGroup.of 0) =
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  rw [rhoZeroOne_def]
  exact FreeGroup.rhoTransvection_symm_of_left _

private lemma rhoZeroOne_symm_of_ne {k : Fin 5} (hk : k ≠ 0) :
    (rhoZeroOne (by decide : 2 ≤ 5)).1.symm (FreeGroup.of k) = FreeGroup.of k := by
  rw [rhoZeroOne_def]
  exact FreeGroup.rhoTransvection_symm_of_ne _ hk

private lemma swapOneFiveTwoThree_conj_rhoZeroOne :
    FreeGroup.altNextHom 5 swapOneFiveTwoThree * rhoZeroOne (by decide) *
      (FreeGroup.altNextHom 5 swapOneFiveTwoThree)⁻¹ = (rhoZeroOne (by decide))⁻¹ := by
  have hmul :
      FreeGroup.altNextHom 5 swapOneFiveTwoThree * rhoZeroOne (by decide) =
        (rhoZeroOne (by decide))⁻¹ * FreeGroup.altNextHom 5 swapOneFiveTwoThree := by
    ext1
    refine FreeGroup.mulAut_ext_of fun k ↦ ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply, MulAut.mul_apply]
    have hs5 : swapOneFiveTwoThree.1 (Fin.last 5) = (1 : Fin 5).castSucc := by decide
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · have hs0 : swapOneFiveTwoThree.1 (0 : Fin 5).castSucc = (0 : Fin 5).castSucc := by decide
      have hs1 : swapOneFiveTwoThree.1 (1 : Fin 5).castSucc = Fin.last 5 := by decide
      rw [rhoZeroOne_of_zero', map_mul, FreeGroup.coe_altNextHom, FreeGroup.symmNextHom_of,
        FreeGroup.symmNextHom_of, hs0, hs1, hs5]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, map_mul, map_inv]
      change _ = (rhoZeroOne (by decide)).1.symm (FreeGroup.of 0) *
        ((rhoZeroOne (by decide)).1.symm (FreeGroup.of 1))⁻¹
      rw [rhoZeroOne_symm_of_zero, rhoZeroOne_symm_of_ne (by decide)]
    · have hs1 : swapOneFiveTwoThree.1 (1 : Fin 5).castSucc = Fin.last 5 := by decide
      rw [rhoZeroOne_of_ne' (by decide), FreeGroup.coe_altNextHom, FreeGroup.symmNextHom_of, hs1,
        hs5]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, map_inv]
      change _ = ((rhoZeroOne (by decide)).1.symm (FreeGroup.of 1))⁻¹
      rw [rhoZeroOne_symm_of_ne (by decide)]
    · have hs2 : swapOneFiveTwoThree.1 (2 : Fin 5).castSucc = (3 : Fin 5).castSucc := by decide
      rw [rhoZeroOne_of_ne' (by decide), FreeGroup.coe_altNextHom, FreeGroup.symmNextHom_of, hs2,
        hs5]
      simp only [Fin.lastCases_castSucc, map_mul, map_inv]
      change _ = (rhoZeroOne (by decide)).1.symm (FreeGroup.of 3) *
        ((rhoZeroOne (by decide)).1.symm (FreeGroup.of 1))⁻¹
      rw [rhoZeroOne_symm_of_ne (by decide), rhoZeroOne_symm_of_ne (by decide)]
    · have hs3 : swapOneFiveTwoThree.1 (3 : Fin 5).castSucc = (2 : Fin 5).castSucc := by decide
      rw [rhoZeroOne_of_ne' (by decide), FreeGroup.coe_altNextHom, FreeGroup.symmNextHom_of, hs3,
        hs5]
      simp only [Fin.lastCases_castSucc, map_mul, map_inv]
      change _ = (rhoZeroOne (by decide)).1.symm (FreeGroup.of 2) *
        ((rhoZeroOne (by decide)).1.symm (FreeGroup.of 1))⁻¹
      rw [rhoZeroOne_symm_of_ne (by decide), rhoZeroOne_symm_of_ne (by decide)]
    · have hs4 : swapOneFiveTwoThree.1 (4 : Fin 5).castSucc = (4 : Fin 5).castSucc := by decide
      rw [rhoZeroOne_of_ne' (by decide), FreeGroup.coe_altNextHom, FreeGroup.symmNextHom_of, hs4,
        hs5]
      simp only [Fin.lastCases_castSucc, map_mul, map_inv]
      change _ = (rhoZeroOne (by decide)).1.symm (FreeGroup.of 4) *
        ((rhoZeroOne (by decide)).1.symm (FreeGroup.of 1))⁻¹
      rw [rhoZeroOne_symm_of_ne (by decide), rhoZeroOne_symm_of_ne (by decide)]
  rw [hmul, mul_inv_cancel_right]

private lemma flipPair_mem_fixFirstTwo {a c : Fin 5} (hac : a ≠ c)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    flipPair hac ∈ fixFirstTwoSubgroup 5 (by decide) := by
  rw [mem_fixFirstTwoSubgroup_iff, flipPair_coe_aut]
  simp only [MulAut.mul_apply]
  constructor
  · change FreeGroup.flipAut a (FreeGroup.flipAut c (FreeGroup.of 0)) = FreeGroup.of 0
    rw [FreeGroup.flipAut_of_ne hc0.symm, FreeGroup.flipAut_of_ne ha0.symm]
  · change FreeGroup.flipAut a (FreeGroup.flipAut c (FreeGroup.of 1)) = FreeGroup.of 1
    rw [FreeGroup.flipAut_of_ne hc1.symm, FreeGroup.flipAut_of_ne ha1.symm]

private lemma cycleTwoThreeFour_mem_fixFirstTwo :
    altToEvenSignedPerm 5 cycleTwoThreeFour ∈ fixFirstTwoSubgroup 5 (by decide) := by
  rw [mem_fixFirstTwoSubgroup_iff]
  simp only [coe_altToEvenSignedPerm, FreeGroup.coe_altSubgroupHom,
    ← FreeGroup.permSubgroupHom_def, FreeGroup.permSubgroupHom_of]
  have h0 : cycleTwoThreeFour.1 0 = 0 := by decide
  have h1 : cycleTwoThreeFour.1 1 = 1 := by decide
  exact ⟨congrArg FreeGroup.of h0, congrArg FreeGroup.of h1⟩

private lemma fix_on_invariant_of_r2 (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17))
    (P : Fin 17 → Prop)
    (hτ : ∀ z, P z → P ((ψ (rhoZeroOne (by decide))).1 z))
    (hg₁ : ∀ z, P z → (ψ (FreeGroup.altSubgroupHom 5 cycleZeroOneTwo)).1 z = z)
    (hg₂ : ∀ z, P z → (ψ (FreeGroup.altSubgroupHom 5 cycleOneTwoThree)).1 z = z) :
    ∀ z, P z → (ψ (rhoZeroOne (by decide))).1 z = z := by
  let τ := (ψ (rhoZeroOne (by decide))).1
  let g₁ := (ψ (FreeGroup.altSubgroupHom 5 cycleZeroOneTwo)).1
  let g₂ := (ψ (FreeGroup.altSubgroupHom 5 cycleOneTwoThree)).1
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have hr12 : FreeGroup.rhoTransvection h12 =
      FreeGroup.altSubgroupHom 5 cycleZeroOneTwo * rhoZeroOne (by decide) *
        (FreeGroup.altSubgroupHom 5 cycleZeroOneTwo)⁻¹ := by
    rw [rhoZeroOne_def]
    exact (altSubgroupHom_conj_rhoTransvection_eq cycleZeroOneTwo h01 h12
      (by decide) (by decide)).symm
  have hr02 : FreeGroup.rhoTransvection h02 =
      FreeGroup.altSubgroupHom 5 cycleOneTwoThree * rhoZeroOne (by decide) *
        (FreeGroup.altSubgroupHom 5 cycleOneTwoThree)⁻¹ := by
    rw [rhoZeroOne_def]
    exact (altSubgroupHom_conj_rhoTransvection_eq cycleOneTwoThree h01 h02
      (by decide) (by decide)).symm
  have hρ12_eq : ∀ w, P w → (ψ (FreeGroup.rhoTransvection h12)).1 w = τ w := by
    intro w hw
    have hinv : g₁⁻¹ w = w := g₁.symm_apply_eq.mpr (hg₁ w hw).symm
    have hmap : (ψ (FreeGroup.rhoTransvection h12)).1 = g₁ * τ * g₁⁻¹ := by
      rw [hr12, map_mul, map_mul, map_inv]; rfl
    rw [hmap]
    change g₁ (τ (g₁⁻¹ w)) = τ w
    rw [hinv, hg₁ (τ w) (hτ w hw)]
  have hρ02_eq : ∀ w, P w → (ψ (FreeGroup.rhoTransvection h02)).1 w = τ w := by
    intro w hw
    have hinv : g₂⁻¹ w = w := g₂.symm_apply_eq.mpr (hg₂ w hw).symm
    have hmap : (ψ (FreeGroup.rhoTransvection h02)).1 = g₂ * τ * g₂⁻¹ := by
      rw [hr02, map_mul, map_mul, map_inv]; rfl
    rw [hmap]
    change g₂ (τ (g₂⁻¹ w)) = τ w
    rw [hinv, hg₂ (τ w) (hτ w hw)]
  have hr2 := congrArg ψ (FreeGroup.transvection_r2_rho h01 h12 h02)
  have hrel :
      (ψ (rhoZeroOne (by decide)))⁻¹ * ψ (FreeGroup.rhoTransvection h12) *
          ψ (rhoZeroOne (by decide)) =
        ψ (FreeGroup.rhoTransvection h02) * ψ (FreeGroup.rhoTransvection h12) := by
    rw [map_commutatorElement, map_inv, commutatorElement_def, inv_inv] at hr2
    calc (ψ (rhoZeroOne (by decide)))⁻¹ * ψ (FreeGroup.rhoTransvection h12) *
            ψ (rhoZeroOne (by decide))
        = ⁅(ψ (rhoZeroOne (by decide)))⁻¹, ψ (FreeGroup.rhoTransvection h12)⁆ *
            ψ (FreeGroup.rhoTransvection h12) := by
            rw [commutatorElement_def, inv_inv]; group
      _ = ψ (FreeGroup.rhoTransvection h02) * ψ (FreeGroup.rhoTransvection h12) := by
            have hr2' :
                (ψ (rhoZeroOne (by decide)))⁻¹ * ψ (FreeGroup.rhoTransvection h12) *
                  ψ (rhoZeroOne (by decide)) * (ψ (FreeGroup.rhoTransvection h12))⁻¹ =
                  ψ (FreeGroup.rhoTransvection h02) := by
              simpa [rhoZeroOne_def] using hr2
            calc (ψ (rhoZeroOne (by decide)))⁻¹ * ψ (FreeGroup.rhoTransvection h12) *
                    ψ (rhoZeroOne (by decide)) * (ψ (FreeGroup.rhoTransvection h12))⁻¹ *
                    ψ (FreeGroup.rhoTransvection h12)
                = ψ (FreeGroup.rhoTransvection h02) * ψ (FreeGroup.rhoTransvection h12) := by
                    rw [hr2']
              _ = _ := rfl
  intro z hz
  have hz' := congrArg (fun u : alternatingGroup (Fin 17) ↦ u.1 z) hrel
  change τ⁻¹ ((ψ (FreeGroup.rhoTransvection h12)).1 (τ z)) =
      (ψ (FreeGroup.rhoTransvection h02)).1 ((ψ (FreeGroup.rhoTransvection h12)).1 z) at hz'
  rw [hρ12_eq (τ z) (hτ z hz), Equiv.Perm.inv_def, τ.symm_apply_apply,
    hρ12_eq z hz, hρ02_eq (τ z) (hτ z hz)] at hz'
  exact (τ.injective hz').symm

/-! ### Theorem 3.10: Triviality of Actions of $\mathrm{SAut}(F_5)$ Below Degree $18$ -/

/-- Every homomorphism $\mathrm{SAut}(F_5) \to A_{17}$ is trivial. -/
theorem hom_specialAut_five_to_alt_seventeen_eq_one
    (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17)) : ψ = 1 := by
  by_contra hψ
  obtain ⟨ι, c₁, c₂, hc12, hc₁, hc₂, hA6_ι, hA6_c, hflip_ι, hflip_out⟩ :=
    exists_alt_six_embedding_pair hψ
  let f : Fin 6 × Bool → Fin 17 := fun p ↦
    p.1.lastCases (if p.2 then c₁ else c₂) (fun j ↦ ι (j, p.2))
  have hf_inj : Function.Injective f := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hab
    induction k₁ using Fin.lastCases <;> induction k₂ using Fin.lastCases
    · dsimp only [f] at hab
      simp only [Fin.lastCases_last] at hab
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd (by simpa using hab.symm) hc12
        · exact absurd (by simpa using hab) hc12
        · rfl
      subst hb; rfl
    · dsimp only [f] at hab
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exfalso; cases b₁ <;> [exact hc₂ ⟨_, hab.symm⟩; exact hc₁ ⟨_, hab.symm⟩]
    · dsimp only [f] at hab
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exfalso; cases b₂ <;> [exact hc₂ ⟨_, hab⟩; exact hc₁ ⟨_, hab⟩]
    · dsimp only [f] at hab
      simp only [Fin.lastCases_castSucc] at hab
      obtain ⟨hk, hb⟩ := Prod.mk.inj (ι.injective hab)
      subst hk hb; rfl
  let O₁₂ : Finset (Fin 17) := Finset.univ.image f
  let R : Finset (Fin 17) := O₁₂ᶜ
  have hO₁₂_card : O₁₂.card = 12 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  have hR_card : R.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hO₁₂_card]
  have hι_mem_O : ∀ (i : Fin 5) (b : Bool), ι (i, b) ∈ O₁₂ := fun i b ↦
    Finset.mem_image.mpr ⟨(i.castSucc, b), Finset.mem_univ _, by simp [f]⟩
  have hR_not_range : ∀ z ∈ R, z ∉ Set.range ι := by
    rintro z hz ⟨⟨i, b⟩, rfl⟩
    exact (Finset.mem_compl.mp hz) (hι_mem_O i b)
  have hA6_f : ∀ (σ : alternatingGroup (Fin 6)) (k : Fin 6) (b : Bool),
      (ψ (FreeGroup.altNextHom 5 σ)).1 (f (k, b)) = f (σ.1 k, b) := by
    intro σ k b
    induction k using Fin.lastCases with
    | last =>
      dsimp only [f]
      rw [Fin.lastCases_last]
      exact hA6_c σ b
    | cast i =>
      dsimp only [f]
      rw [Fin.lastCases_castSucc]
      exact hA6_ι σ i b
  have hA6_R_mem : ∀ (σ : alternatingGroup (Fin 6)) (z : Fin 17),
      z ∈ R → (ψ (FreeGroup.altNextHom 5 σ)).1 z ∈ R := by
    intro σ z hz
    rw [Finset.mem_compl]
    intro hmem
    obtain ⟨⟨k, b⟩, _, hkb⟩ := Finset.mem_image.mp hmem
    have hstep := hA6_f σ (σ.1⁻¹ k) b
    rw [Equiv.Perm.inv_def, σ.1.apply_symm_apply] at hstep
    have heq := (ψ (FreeGroup.altNextHom 5 σ)).1.injective (hstep.trans hkb)
    exact (Finset.mem_compl.mp hz)
      (heq ▸ Finset.mem_image.mpr ⟨(σ.1⁻¹ k, b), Finset.mem_univ _, rfl⟩)
  have hA6_fix_R : ∀ (σ : alternatingGroup (Fin 6)) (z : Fin 17),
      z ∈ R → (ψ (FreeGroup.altNextHom 5 σ)).1 z = z := by
    let φR : alternatingGroup (Fin 6) →* Equiv.Perm R :=
      { toFun := fun σ ↦
          { toFun := fun x ↦ ⟨(ψ (FreeGroup.altNextHom 5 σ)).1 x.1, hA6_R_mem σ x.1 x.2⟩
            invFun := fun x ↦ ⟨(ψ (FreeGroup.altNextHom 5 σ⁻¹)).1 x.1, hA6_R_mem σ⁻¹ x.1 x.2⟩
            left_inv := fun x ↦ Subtype.ext <| by
              dsimp only
              rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, ← map_mul, inv_mul_cancel,
                map_one, map_one, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
            right_inv := fun x ↦ Subtype.ext <| by
              dsimp only
              rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, ← map_mul, mul_inv_cancel,
                map_one, map_one, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq] }
        map_one' := Equiv.ext fun x ↦ Subtype.ext <| by
          change (ψ (FreeGroup.altNextHom 5 1)).1 x.1 = x.1
          rw [map_one, map_one]; rfl
        map_mul' := fun σ₁ σ₂ ↦ Equiv.ext fun x ↦ Subtype.ext <| by
          change (ψ (FreeGroup.altNextHom 5 (σ₁ * σ₂))).1 x.1 =
            (ψ (FreeGroup.altNextHom 5 σ₁)).1 ((ψ (FreeGroup.altNextHom 5 σ₂)).1 x.1)
          rw [map_mul, map_mul]; rfl }
    have hninj : ¬ Function.Injective φR := by
      intro hinj
      have hle := Nat.card_le_card_of_injective φR hinj
      have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
        have _ : Nontrivial (Fin 6) := inferInstance
        rw [nat_card_alternatingGroup, Nat.card_fin]
        decide
      have hPR : Nat.card (Equiv.Perm R) = 120 := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hR_card]
        decide
      rw [hA6, hPR] at hle
      omega
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
      alternatingGroup.isSimpleGroup (by simp)
    have hker : φR.ker = ⊤ := by
      rcases Subgroup.Normal.eq_bot_or_eq_top φR.ker with hbot | htop
      · exfalso
        exact hninj ((injective_iff_map_eq_one φR).mpr fun σ hσ ↦ by
          rw [← Subgroup.mem_bot, ← hbot]; exact hσ)
      · exact htop
    intro σ z hz
    have h1 : φR σ = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top σ)
    exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨z, hz⟩)
  have hA5_ι : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (ψ (FreeGroup.altSubgroupHom 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b) := fun σ i b ↦ by
    rw [← altNextHom_altToAltNext 5 σ]
    simpa [f] using hA6_ι (altToAltNext 5 σ) i b
  have hA5_c : ∀ (σ : alternatingGroup (Fin 5)) (b : Bool),
      (ψ (FreeGroup.altSubgroupHom 5 σ)).1 (if b then c₁ else c₂) = if b then c₁ else c₂ :=
    fun σ b ↦ by
      rw [← altNextHom_altToAltNext 5 σ]
      have hl : (altToAltNext 5 σ).1 (Fin.last 5) = Fin.last 5 := by
        rw [coe_altToAltNext, FreeGroup.permCastSuccHom_last]
      rw [hA6_c (altToAltNext 5 σ) b, hl, Fin.lastCases_last]
  have hA5_R : ∀ (σ : alternatingGroup (Fin 5)) (z : Fin 17),
      z ∈ R → (ψ (FreeGroup.altSubgroupHom 5 σ)).1 z = z := fun σ z hz ↦ by
    rw [← altNextHom_altToAltNext 5 σ]
    exact hA6_fix_R (altToAltNext 5 σ) z hz
  let τ : Equiv.Perm (Fin 17) := (ψ (rhoZeroOne (by decide))).1
  have hflip_preserve : ∀ {a c : Fin 5} (hac : a ≠ c),
      a ≠ 0 → a ≠ 1 → c ≠ 0 → c ≠ 1 →
      ∀ (i : Fin 5) (b : Bool), (i = a ∨ i = c) →
        ∃ (i' : Fin 5) (b' : Bool), (i' = a ∨ i' = c) ∧ τ (ι (i, b)) = ι (i', b') := by
    intro a c hac ha0 ha1 hc0 hc1 i b hic
    have hcomm := (commute_map_rhoZeroOne_of_mem_fixFirstTwo (by decide) ψ
      (flipPair_mem_fixFirstTwo hac ha0 ha1 hc0 hc1)).eq
    have hcomm_perm : τ * (ψ (flipPair hac).1).1 = (ψ (flipPair hac).1).1 * τ :=
      congrArg Subtype.val hcomm
    have hmove_lhs : (ψ (flipPair hac).1).1 (ι (i, b)) ≠ ι (i, b) := by
      rw [hflip_ι hac i b]
      simp only [hic, ↓reduceIte]
      intro heq
      have hb := (Prod.mk.inj (ι.injective heq)).2
      cases b <;> cases hb
    have hmove_rhs : (ψ (flipPair hac).1).1 (τ (ι (i, b))) ≠ τ (ι (i, b)) := by
      intro hfix
      apply hmove_lhs
      apply τ.injective
      have hact := DFunLike.congr_fun hcomm_perm (ι (i, b))
      change τ ((ψ (flipPair hac).1).1 (ι (i, b))) = (ψ (flipPair hac).1).1 (τ (ι (i, b))) at hact
      rw [hact, hfix]
    by_cases hin : τ (ι (i, b)) ∈ Set.range ι
    · obtain ⟨⟨i', b'⟩, hi'⟩ := hin
      refine ⟨i', b', ?_, hi'.symm⟩
      rw [← hi', hflip_ι hac i' b'] at hmove_rhs
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hmove_rhs
      exact hmove_rhs rfl
    · exfalso
      exact hmove_rhs (hflip_out hac hin)
  have hτ_pres_pair : ∀ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) → ∀ b : Bool,
      ∃ b' : Bool, τ (ι (i, b)) = ι (i, b') := by
    intro i hi b
    rcases hi with rfl | rfl | rfl
    · obtain ⟨i₁, b₁, hi₁, heq₁⟩ := hflip_preserve (by decide : (2 : Fin 5) ≠ 3)
        (by decide) (by decide) (by decide) (by decide) 2 b (Or.inl rfl)
      obtain ⟨i₂, b₂, hi₂, heq₂⟩ := hflip_preserve (by decide : (2 : Fin 5) ≠ 4)
        (by decide) (by decide) (by decide) (by decide) 2 b (Or.inl rfl)
      have heq12 := Prod.mk.inj (ι.injective (heq₁.symm.trans heq₂))
      have hi1_eq : i₁ = 2 := by
        rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
        · rfl
        · rfl
        · exact absurd heq12.1 (by decide)
        · exact absurd heq12.1 (by decide)
      subst hi1_eq
      exact ⟨b₁, heq₁⟩
    · obtain ⟨i₁, b₁, hi₁, heq₁⟩ := hflip_preserve (by decide : (2 : Fin 5) ≠ 3)
        (by decide) (by decide) (by decide) (by decide) 3 b (Or.inr rfl)
      obtain ⟨i₂, b₂, hi₂, heq₂⟩ := hflip_preserve (by decide : (3 : Fin 5) ≠ 4)
        (by decide) (by decide) (by decide) (by decide) 3 b (Or.inl rfl)
      have heq12 := Prod.mk.inj (ι.injective (heq₁.symm.trans heq₂))
      have hi1_eq : i₁ = 3 := by
        rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
        · exact absurd heq12.1 (by decide)
        · exact absurd heq12.1 (by decide)
        · rfl
        · rfl
      subst hi1_eq
      exact ⟨b₁, heq₁⟩
    · obtain ⟨i₁, b₁, hi₁, heq₁⟩ := hflip_preserve (by decide : (2 : Fin 5) ≠ 4)
        (by decide) (by decide) (by decide) (by decide) 4 b (Or.inr rfl)
      obtain ⟨i₂, b₂, hi₂, heq₂⟩ := hflip_preserve (by decide : (3 : Fin 5) ≠ 4)
        (by decide) (by decide) (by decide) (by decide) 4 b (Or.inr rfl)
      have heq12 := Prod.mk.inj (ι.injective (heq₁.symm.trans heq₂))
      have hi1_eq : i₁ = 4 := by
        rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
        · exact absurd heq12.1 (by decide)
        · exact absurd heq12.1 (by decide)
        · rfl
        · rfl
      subst hi1_eq
      exact ⟨b₁, heq₁⟩
  have hτ_preimage_234 : ∀ (z : Fin 17) (i : Fin 5) (b : Bool),
      (i = 2 ∨ i = 3 ∨ i = 4) → τ z = ι (i, b) → z = ι (i, true) ∨ z = ι (i, false) := by
    intro z i b hi hz
    obtain ⟨bt, hbt⟩ := hτ_pres_pair i hi true
    obtain ⟨bf, hbf⟩ := hτ_pres_pair i hi false
    have hne : bt ≠ bf := by
      intro heq
      subst heq
      have htf := τ.injective (hbt.trans hbf.symm)
      have htf' := (Prod.mk.inj (ι.injective htf)).2
      cases htf'
    have hb : b = bt ∨ b = bf := by
      cases b <;> cases bt <;> cases bf <;>
        first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
    rcases hb with rfl | rfl
    · exact Or.inl (τ.injective (hz.trans hbt.symm))
    · exact Or.inr (τ.injective (hz.trans hbf.symm))
  let a : Equiv.Perm (Fin 17) := (ψ (FreeGroup.altSubgroupHom 5 swapZeroTwoOneThree)).1
  have ha_inv : a⁻¹ = a := by
    have hsq : swapZeroTwoOneThree * swapZeroTwoOneThree = 1 := Subtype.ext (by decide)
    have hinv : swapZeroTwoOneThree⁻¹ = swapZeroTwoOneThree := inv_eq_of_mul_eq_one_right hsq
    change (ψ (FreeGroup.altSubgroupHom 5 swapZeroTwoOneThree))⁻¹.1 = _
    rw [← map_inv, ← map_inv, hinv]
  have hcomm₂₃ : Commute τ (a * τ * a) := by
    have h01 : (0 : Fin 5) ≠ 1 := by decide
    have h23 : (2 : Fin 5) ≠ 3 := by decide
    have hconj :
        FreeGroup.altSubgroupHom 5 swapZeroTwoOneThree * rhoZeroOne (by decide) *
            (FreeGroup.altSubgroupHom 5 swapZeroTwoOneThree)⁻¹ =
          FreeGroup.rhoTransvection h23 := by
      rw [rhoZeroOne_def]
      exact altSubgroupHom_conj_rhoTransvection_eq swapZeroTwoOneThree h01 h23
        (by decide) (by decide)
    have hcomm_r1 :=
      (FreeGroup.transvection_r1_rho h01 h23 (by decide) (by decide) (by decide)).map ψ
    have hτ_eq : τ = (ψ (FreeGroup.rhoTransvection h01)).1 := by
      simp [τ, rhoZeroOne_def]
    have hρ23 : (ψ (FreeGroup.rhoTransvection h23)).1 = a * τ * a := by
      rw [← hconj, map_mul, map_mul, map_inv]
      change a * τ * a⁻¹ = a * τ * a
      rw [ha_inv]
    rw [← hρ23, hτ_eq]
    exact congrArg Subtype.val hcomm_r1
  let s₁ : Equiv.Perm (Fin 17) := (ψ (FreeGroup.altNextHom 5 swapOneFiveTwoThree)).1
  have hs₁_inv : s₁⁻¹ = s₁ := by
    have hsq : swapOneFiveTwoThree * swapOneFiveTwoThree = 1 := Subtype.ext (by decide)
    have hinv : swapOneFiveTwoThree⁻¹ = swapOneFiveTwoThree := inv_eq_of_mul_eq_one_right hsq
    change (ψ (FreeGroup.altNextHom 5 swapOneFiveTwoThree))⁻¹.1 = _
    rw [← map_inv, ← map_inv, hinv]
  have hs₁_conj : s₁ * τ * s₁ = τ⁻¹ := by
    have h := congrArg (fun g : FreeGroup.specialAut 5 ↦ (ψ g).1)
      swapOneFiveTwoThree_conj_rhoZeroOne
    simpa [s₁, τ, hs₁_inv, map_mul, map_inv] using h
  have hτ_R_not_01 : ∀ z ∈ R, ∀ (i : Fin 5) (b : Bool), (i = 0 ∨ i = 1) → τ z ≠ ι (i, b) := by
    intro z hz i b hi hτz
    have haz : a z = z := hA5_R swapZeroTwoOneThree z hz
    have hact := DFunLike.congr_fun hcomm₂₃.eq z
    change τ (a (τ (a z))) = a (τ (a (τ z))) at hact
    rw [haz, hτz] at hact
    dsimp only [a] at hact
    rcases hi with rfl | rfl
    · obtain ⟨b', hb'⟩ := hτ_pres_pair 2 (Or.inl rfl) b
      have ha02 : swapZeroTwoOneThree.1 0 = 2 := by decide
      have ha20 : swapZeroTwoOneThree.1 2 = 0 := by decide
      rw [hA5_ι swapZeroTwoOneThree 0 b, ha02, hb',
        hA5_ι swapZeroTwoOneThree 2 b', ha20] at hact
      exact absurd (Prod.mk.inj (ι.injective hact)).1 (by decide)
    · obtain ⟨b', hb'⟩ := hτ_pres_pair 3 (Or.inr (Or.inl rfl)) b
      have ha13 : swapZeroTwoOneThree.1 1 = 3 := by decide
      have ha31 : swapZeroTwoOneThree.1 3 = 1 := by decide
      rw [hA5_ι swapZeroTwoOneThree 1 b, ha13, hb',
        hA5_ι swapZeroTwoOneThree 3 b', ha31] at hact
      exact absurd (Prod.mk.inj (ι.injective hact)).1 (by decide)
  have hτ_R_not_c : ∀ z ∈ R, ∀ b : Bool, τ z ≠ if b then c₁ else c₂ := by
    intro z hz b hτz
    have hs₁z : s₁ z = z := hA6_fix_R swapOneFiveTwoThree z hz
    have hs₁c : s₁ (if b then c₁ else c₂) = ι (1, b) := by
      have h5 : swapOneFiveTwoThree.1 (Fin.last 5) = (1 : Fin 5).castSucc := by decide
      change (ψ (FreeGroup.altNextHom 5 swapOneFiveTwoThree)).1 (if b then c₁ else c₂) = ι (1, b)
      rw [hA6_c swapOneFiveTwoThree b, h5, Fin.lastCases_castSucc]
    have hτinv_z : τ⁻¹ z = ι (1, b) := by
      have h := DFunLike.congr_fun hs₁_conj z
      change s₁ (τ (s₁ z)) = τ⁻¹ z at h
      rw [hs₁z, hτz, hs₁c] at h
      exact h.symm
    have hτinv_c : τ⁻¹ (if b then c₁ else c₂) = z := by
      rw [Equiv.Perm.inv_def]
      exact τ.symm_apply_eq.mpr hτz.symm
    have haz : a z = z := hA5_R swapZeroTwoOneThree z hz
    have hac : a (if b then c₁ else c₂) = if b then c₁ else c₂ :=
      hA5_c swapZeroTwoOneThree b
    obtain ⟨b', hb'⟩ := hτ_pres_pair 3 (by simp) b
    have ha13 : swapZeroTwoOneThree.1 1 = 3 := by decide
    have ha31 : swapZeroTwoOneThree.1 3 = 1 := by decide
    have hact := DFunLike.congr_fun hcomm₂₃.inv_left.eq z
    change τ⁻¹ (a (τ (a z))) = a (τ (a (τ⁻¹ z))) at hact
    rw [haz, hτz, hac, hτinv_c, hτinv_z, hA5_ι swapZeroTwoOneThree 1 b,
      ha13, hb', hA5_ι swapZeroTwoOneThree 3 b', ha31] at hact
    exact hR_not_range z hz ⟨(1, b'), hact.symm⟩
  have hτ_R_mem : ∀ z, z ∈ R → τ z ∈ R := by
    intro z hz
    by_contra hnot
    have hmemO : τ z ∈ O₁₂ := by simpa [R] using hnot
    obtain ⟨⟨k, b⟩, _, hkb⟩ := Finset.mem_image.mp hmemO
    induction k using Fin.lastCases with
    | last =>
      dsimp only [f] at hkb
      rw [Fin.lastCases_last] at hkb
      exact hτ_R_not_c z hz b hkb.symm
    | cast i =>
      dsimp only [f] at hkb
      rw [Fin.lastCases_castSucc] at hkb
      have hτz : τ z = ι (i, b) := hkb.symm
      fin_cases i
      · exact hτ_R_not_01 z hz 0 b (Or.inl rfl) hτz
      · exact hτ_R_not_01 z hz 1 b (Or.inr rfl) hτz
      · rcases hτ_preimage_234 z 2 b (Or.inl rfl) hτz with rfl | rfl <;>
          exact hR_not_range _ hz ⟨_, rfl⟩
      · rcases hτ_preimage_234 z 3 b (Or.inr (Or.inl rfl)) hτz with rfl | rfl <;>
          exact hR_not_range _ hz ⟨_, rfl⟩
      · rcases hτ_preimage_234 z 4 b (Or.inr (Or.inr rfl)) hτz with rfl | rfl <;>
          exact hR_not_range _ hz ⟨_, rfl⟩
  have hτ_fix_R : ∀ z, z ∈ R → τ z = z :=
    fix_on_invariant_of_r2 ψ (· ∈ R) hτ_R_mem
      (fun z hz ↦ hA5_R cycleZeroOneTwo z hz)
      (fun z hz ↦ hA5_R cycleOneTwoThree z hz)
  have hτ_fix_4 : ∀ b : Bool, τ (ι (4, b)) = ι (4, b) := by
    have h4 : ∀ z, (z = ι (4, true) ∨ z = ι (4, false)) → τ z = z :=
      fix_on_invariant_of_r2 ψ (fun z ↦ z = ι (4, true) ∨ z = ι (4, false))
        (fun z hz ↦ by
          rcases hz with rfl | rfl
          · obtain ⟨b', hb'⟩ := hτ_pres_pair 4 (Or.inr (Or.inr rfl)) true
            cases b' <;> [exact Or.inr hb'; exact Or.inl hb']
          · obtain ⟨b', hb'⟩ := hτ_pres_pair 4 (Or.inr (Or.inr rfl)) false
            cases b' <;> [exact Or.inr hb'; exact Or.inl hb'])
        (fun z hz ↦ by
          have hc : cycleZeroOneTwo.1 4 = 4 := by decide
          rcases hz with rfl | rfl <;> rw [hA5_ι cycleZeroOneTwo 4 _, hc])
        (fun z hz ↦ by
          have hc : cycleOneTwoThree.1 4 = 4 := by decide
          rcases hz with rfl | rfl <;> rw [hA5_ι cycleOneTwoThree 4 _, hc])
    intro b
    cases b
    · exact h4 _ (Or.inr rfl)
    · exact h4 _ (Or.inl rfl)
  have hτ_fix_23 : ∀ (i : Fin 5) (b : Bool), (i = 2 ∨ i = 3) → τ (ι (i, b)) = ι (i, b) := by
    have hcomm_234 := congrArg Subtype.val
      (commute_map_rhoZeroOne_of_mem_fixFirstTwo (by decide) ψ
        cycleTwoThreeFour_mem_fixFirstTwo).eq
    have h2 : ∀ b : Bool, τ (ι (2, b)) = ι (2, b) := fun b ↦ by
      have hc42 : cycleTwoThreeFour.1 4 = 2 := by decide
      have hact := DFunLike.congr_fun hcomm_234 (ι (4, b))
      change τ ((ψ (FreeGroup.altSubgroupHom 5 cycleTwoThreeFour)).1 (ι (4, b))) =
        (ψ (FreeGroup.altSubgroupHom 5 cycleTwoThreeFour)).1 (τ (ι (4, b))) at hact
      rw [hA5_ι cycleTwoThreeFour 4 b, hc42, hτ_fix_4 b,
        hA5_ι cycleTwoThreeFour 4 b, hc42] at hact
      exact hact
    have h3 : ∀ b : Bool, τ (ι (3, b)) = ι (3, b) := fun b ↦ by
      have hc23 : cycleTwoThreeFour.1 2 = 3 := by decide
      have hact := DFunLike.congr_fun hcomm_234 (ι (2, b))
      change τ ((ψ (FreeGroup.altSubgroupHom 5 cycleTwoThreeFour)).1 (ι (2, b))) =
        (ψ (FreeGroup.altSubgroupHom 5 cycleTwoThreeFour)).1 (τ (ι (2, b))) at hact
      rw [hA5_ι cycleTwoThreeFour 2 b, hc23, h2 b,
        hA5_ι cycleTwoThreeFour 2 b, hc23] at hact
      exact hact
    intro i b hi
    rcases hi with rfl | rfl
    · exact h2 b
    · exact h3 b
  have hτ_pres_c : ∀ z, (z = c₁ ∨ z = c₂) → (τ z = c₁ ∨ τ z = c₂) := by
    have hcb : ∀ b : Bool, τ (if b then c₁ else c₂) = c₁ ∨ τ (if b then c₁ else c₂) = c₂ := by
      intro b
      let cb : Fin 17 := if b then c₁ else c₂
      have hcb_not_range : cb ∉ Set.range ι := by
        cases b <;> [exact hc₂; exact hc₁]
      have hcb_O : cb ∈ O₁₂ :=
        Finset.mem_image.mpr ⟨(Fin.last 5, b), Finset.mem_univ _, by
          dsimp only [f]; rw [Fin.lastCases_last]⟩
      have hcb_not_R : cb ∉ R := fun hmem ↦ (Finset.mem_compl.mp hmem) hcb_O
      by_contra hnot
      have hnot_O : τ cb ∈ O₁₂ := by
        by_contra hnotO
        have hR : τ cb ∈ R := Finset.mem_compl.mpr hnotO
        have heq := τ.injective (hτ_fix_R (τ cb) hR)
        exact absurd (heq ▸ hR) hcb_not_R
      obtain ⟨⟨k, b'⟩, _, hkb'⟩ := Finset.mem_image.mp hnot_O
      induction k using Fin.lastCases with
      | last =>
        apply hnot
        dsimp only [f] at hkb'
        rw [Fin.lastCases_last] at hkb'
        have heq : τ cb = if b' then c₁ else c₂ := hkb'.symm
        cases b' <;> [exact Or.inr heq; exact Or.inl heq]
      | cast i =>
        dsimp only [f] at hkb'
        rw [Fin.lastCases_castSucc] at hkb'
        have hτcb : τ cb = ι (i, b') := hkb'.symm
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
          fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · have hj2 : swapZeroTwoOneThree.1 0 = 2 := by decide
          have ha20 : swapZeroTwoOneThree.1 2 = 0 := by decide
          have hact := DFunLike.congr_fun hcomm₂₃.eq cb
          change τ (a (τ (a cb))) = a (τ (a (τ cb))) at hact
          dsimp only [a] at hact
          rw [hA5_c swapZeroTwoOneThree b, hτcb, hA5_ι swapZeroTwoOneThree 0 b', hj2,
            hτ_fix_23 2 b' (Or.inl rfl), hA5_ι swapZeroTwoOneThree 2 b', ha20] at hact
          exact absurd (Prod.mk.inj (ι.injective hact)).1 (by decide)
        · have hj3 : swapZeroTwoOneThree.1 1 = 3 := by decide
          have ha31 : swapZeroTwoOneThree.1 3 = 1 := by decide
          have hact := DFunLike.congr_fun hcomm₂₃.eq cb
          change τ (a (τ (a cb))) = a (τ (a (τ cb))) at hact
          dsimp only [a] at hact
          rw [hA5_c swapZeroTwoOneThree b, hτcb, hA5_ι swapZeroTwoOneThree 1 b', hj3,
            hτ_fix_23 3 b' (Or.inr rfl), hA5_ι swapZeroTwoOneThree 3 b', ha31] at hact
          exact absurd (Prod.mk.inj (ι.injective hact)).1 (by decide)
        · have heq := τ.injective (hτcb.trans (hτ_fix_23 2 b' (Or.inl rfl)).symm)
          exact hcb_not_range ⟨(2, b'), heq.symm⟩
        · have heq := τ.injective (hτcb.trans (hτ_fix_23 3 b' (Or.inr rfl)).symm)
          exact hcb_not_range ⟨(3, b'), heq.symm⟩
        · have heq := τ.injective (hτcb.trans (hτ_fix_4 b').symm)
          exact hcb_not_range ⟨(4, b'), heq.symm⟩
    intro z hz
    rcases hz with rfl | rfl
    · exact hcb true
    · exact hcb false
  have hτ_fix_c : ∀ b : Bool, τ (if b then c₁ else c₂) = if b then c₁ else c₂ := by
    have hc : ∀ z, (z = c₁ ∨ z = c₂) → τ z = z :=
      fix_on_invariant_of_r2 ψ (fun z ↦ z = c₁ ∨ z = c₂) hτ_pres_c
        (fun z hz ↦ by
          rcases hz with rfl | rfl
          · exact hA5_c cycleZeroOneTwo true
          · exact hA5_c cycleZeroOneTwo false)
        (fun z hz ↦ by
          rcases hz with rfl | rfl
          · exact hA5_c cycleOneTwoThree true
          · exact hA5_c cycleOneTwoThree false)
    intro b
    cases b
    · exact hc c₂ (Or.inr rfl)
    · exact hc c₁ (Or.inl rfl)
  have hτ_fix_1 : ∀ b : Bool, τ (ι (1, b)) = ι (1, b) := by
    intro b
    have hs₁_1 : s₁ (ι (1, b)) = if b then c₁ else c₂ := by
      have h15 : swapOneFiveTwoThree.1 (1 : Fin 5).castSucc = Fin.last 5 := by decide
      change (ψ (FreeGroup.altNextHom 5 swapOneFiveTwoThree)).1 (ι (1, b)) = _
      rw [hA6_ι swapOneFiveTwoThree 1 b, h15, Fin.lastCases_last]
    have hs₁_c : s₁ (if b then c₁ else c₂) = ι (1, b) := by
      have h51 : swapOneFiveTwoThree.1 (Fin.last 5) = (1 : Fin 5).castSucc := by decide
      change (ψ (FreeGroup.altNextHom 5 swapOneFiveTwoThree)).1 (if b then c₁ else c₂) = _
      rw [hA6_c swapOneFiveTwoThree b, h51, Fin.lastCases_castSucc]
    have hinv_eq := DFunLike.congr_fun hs₁_conj (ι (1, b))
    change s₁ (τ (s₁ (ι (1, b)))) = τ⁻¹ (ι (1, b)) at hinv_eq
    rw [hs₁_1, hτ_fix_c b, hs₁_c, Equiv.Perm.inv_def] at hinv_eq
    exact (τ.symm_apply_eq.mp hinv_eq.symm).symm
  have hτ_fix_other : ∀ z : Fin 17, z ≠ ι (0, true) → z ≠ ι (0, false) → τ z = z := by
    intro z hzt hzf
    by_cases hzR : z ∈ R
    · exact hτ_fix_R z hzR
    · have hzO : z ∈ O₁₂ := by simpa [R] using hzR
      obtain ⟨⟨k, b⟩, _, hkb⟩ := Finset.mem_image.mp hzO
      rw [← hkb]
      induction k using Fin.lastCases with
      | last => exact hτ_fix_c b
      | cast i =>
        dsimp only [f]
        rw [Fin.lastCases_castSucc]
        dsimp only [f] at hkb
        rw [Fin.lastCases_castSucc] at hkb
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
          fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · cases b
          · exact absurd hkb.symm hzf
          · exact absurd hkb.symm hzt
        · exact hτ_fix_1 b
        · exact hτ_fix_23 2 b (Or.inl rfl)
        · exact hτ_fix_23 3 b (Or.inr rfl)
        · exact hτ_fix_4 b
  have hτ_one : τ = 1 := by
    by_cases h0t : τ (ι (0, true)) = ι (0, true)
    · have h0f : τ (ι (0, false)) = ι (0, false) := by
        by_contra hne_f
        have hne_t : τ (ι (0, false)) ≠ ι (0, true) := fun h ↦ by
          have := τ.injective (h.trans h0t.symm)
          have hb := (Prod.mk.inj (ι.injective this)).2
          cases hb
        have hfix := hτ_fix_other (τ (ι (0, false))) hne_t hne_f
        exact hne_f (τ.injective hfix)
      refine Equiv.ext fun z ↦ ?_
      by_cases hzt : z = ι (0, true)
      · subst hzt; exact h0t
      · by_cases hzf : z = ι (0, false)
        · subst hzf; exact h0f
        · exact hτ_fix_other z hzt hzf
    · exfalso
      have h0f_eq : τ (ι (0, true)) = ι (0, false) := by
        by_contra hne_f
        exact h0t (τ.injective (hτ_fix_other (τ (ι (0, true))) h0t hne_f))
      have h1f_eq : τ (ι (0, false)) = ι (0, true) := by
        by_contra hne_t
        have hne_f : τ (ι (0, false)) ≠ ι (0, false) := fun h ↦ by
          have := τ.injective (h.trans h0f_eq.symm)
          have hb := (Prod.mk.inj (ι.injective this)).2
          cases hb
        exact hne_f (τ.injective (hτ_fix_other (τ (ι (0, false))) hne_t hne_f))
      have hswap : τ = Equiv.swap (ι (0, true)) (ι (0, false)) := by
        refine Equiv.ext fun z ↦ ?_
        by_cases hzt : z = ι (0, true)
        · subst hzt; simp [h0f_eq]
        · by_cases hzf : z = ι (0, false)
          · subst hzf; simp [h1f_eq]
          · rw [hτ_fix_other z hzt hzf, Equiv.swap_apply_of_ne_of_ne hzt hzf]
      have hne_0tf : ι (0, true) ≠ ι (0, false) := fun h ↦ by
        have hb := (Prod.mk.inj (ι.injective h)).2
        cases hb
      have hsign_neg : Equiv.Perm.sign τ = -1 := by
        rw [hswap, Equiv.Perm.sign_swap hne_0tf]
      have hsign_pos : Equiv.Perm.sign τ = 1 :=
        Equiv.Perm.mem_alternatingGroup.mp (ψ (rhoZeroOne (by decide))).2
      rw [hsign_pos] at hsign_neg
      exact absurd hsign_neg (by decide)
  have hρ_one : ψ (FreeGroup.rhoTransvection (by decide : (0 : Fin 5) ≠ 1)) = 1 := by
    have h : rhoZeroOne (by decide) = FreeGroup.rhoTransvection (by decide : (0 : Fin 5) ≠ 1) :=
      rhoZeroOne_def (by decide)
    rw [← h]
    exact Subtype.ext hτ_one
  exact hψ (eq_one_of_rho_eq_one_pair (by decide : 3 ≤ 5) ψ (by decide : (0 : Fin 5) ≠ 1) hρ_one)

/-- Every permutation homomorphism $\mathrm{SAut}(F_5) \to \mathrm{Sym}(\mathrm{Fin}\,m)$ with
$m < 18$ is trivial. -/
theorem hom_specialAut_five_fin_eq_one_of_lt {m : ℕ} (hm : m < 18)
    (ψ : FreeGroup.specialAut 5 →* Equiv.Perm (Fin m)) : ψ = 1 := by
  have hcard : Nat.card (Fin m) ≤ 17 := by
    rw [Nat.card_fin]
    omega
  obtain ⟨ψ', hψ'⟩ := alternatingGroup_hom_of_perm_hom (by decide : 3 ≤ 5) hcard ψ
  exact hψ'.mp (hom_specialAut_five_to_alt_seventeen_eq_one ψ')

/-- Every permutation homomorphism from $\mathrm{SAut}(F_5)$ into $\mathrm{Sym}(X)$ for a finite
type $X$ with $\mathrm{Nat.card}\,X < 18$ is trivial. -/
theorem hom_specialAut_five_eq_one_of_card_lt {X : Type*} [Finite X] (hX : Nat.card X < 18)
    (ψ : FreeGroup.specialAut 5 →* Equiv.Perm X) : ψ = 1 :=
  hom_perm_eq_one_of_forall_fin_lt (fun hm ↦ hom_specialAut_five_fin_eq_one_of_lt hm) hX ψ

/-- Every multiplicative action of $\mathrm{SAut}(F_5)$ on a finite type $X$ with fewer than $18$
elements fixes every point. -/
theorem smul_eq_self_of_specialAut_five_of_card_lt {X : Type*} [Finite X]
    [MulAction (FreeGroup.specialAut 5) X] (hX : Nat.card X < 18)
    (g : FreeGroup.specialAut 5) (x : X) : g • x = x :=
  smul_eq_self_of_forall_fin_lt (fun hm ↦ hom_specialAut_five_fin_eq_one_of_lt hm) hX g x

/-- Cardinal-guarded triviality: every multiplicative action of $\mathrm{SAut}(F_5)$ on any type
$X$ satisfying $\mathrm{ENat.card}\,X < 18$ fixes every point. -/
theorem smul_eq_self_of_specialAut_five_of_enatCard_lt {X : Type*}
    [MulAction (FreeGroup.specialAut 5) X] (hX : ENat.card X < 18)
    (g : FreeGroup.specialAut 5) (x : X) : g • x = x :=
  smul_eq_self_of_enatCard_lt (k := 18)
    (fun hm ↦ hom_specialAut_five_fin_eq_one_of_lt hm) hX g x

/-- For every $m < 18$, $\mathrm{SAut}(F_5)$ admits no nontrivial action on $m$ points. -/
theorem five_not_nontrivialActionCard_of_lt {m : ℕ} (hm : m < 18) :
    ¬ NontrivialActionCard 5 m :=
  (not_nontrivialActionCard_iff 5 m).mpr (hom_specialAut_five_fin_eq_one_of_lt hm)

/-- The minimum nontrivial action degree of $\mathrm{SAut}(F_5)$ satisfies $x_5 \ge 18$. -/
theorem eighteen_le_smallestActionCard_five : 18 ≤ smallestActionCard 5 := by
  by_contra hlt
  have hlt' : smallestActionCard 5 < 18 := Nat.lt_of_not_ge hlt
  exact five_not_nontrivialActionCard_of_lt hlt'
    (isLeast_smallestActionCard (by decide : 2 ≤ 5)).1

end Papers.arxiv_2108_13152
