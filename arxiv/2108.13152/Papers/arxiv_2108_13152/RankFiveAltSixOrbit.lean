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

public import Papers.arxiv_2108_13152.RankFiveSignedOrbit

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# $A_6$-Orbit Extension on `Fin 17` for Rank-$5$ Representations

This module extends the signed $10$-orbit embedding $\iota : \mathrm{Fin}\,5 \times \mathrm{Bool}
\hookrightarrow \mathrm{Fin}\,17$ of `exists_signed_orbit_embedding_of_ne_one` to an explicit
classification of the $A_6 \le \mathrm{SAut}(F_5)$ action for Theorem 3.10 (``,
`main.tex:223-238`) of Reemon Spector, *"On the Smallest Non-trivial Action of
$\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`), proved unconditionally under standard
Lean axioms:

- **Elimination of $A_6$-orbit sizes $5, 10, 15$**: divisibility by
  $|\mathrm{Stab}_{A_5}(0)| = 12$ restricts each $A_6$-orbit containing
  $\iota(\mathrm{Fin}\,5 \times \{b\})$ to size $5, 6, 10,$ or $15$. Simplicity of $A_6$ rules out
  size $5$; the order-$36$ subgroup intersection $|H \cap A_5| = 12$ forces an $A_4$-invariant
  $3$-subset of $\mathrm{Fin}\,6$, ruling out size $10$; and index-$2$ normality of $A_4$ in an
  order-$24$ stabilizer forces an $A_5$-orbit of size $10$ inside $\mathrm{Fin}\,17$, ruling out
  size $15$.
- **Disjoint standard $6$-orbits**: consequently $\iota(\mathrm{Fin}\,5 \times \{\mathrm{true}\})$
  and $\iota(\mathrm{Fin}\,5 \times \{\mathrm{false}\})$ extend to disjoint standard $6$-point
  $A_6$-orbits $O_+ \cup \{c_1\}$ and $O_- \cup \{c_2\}$, with $c_1 \ne c_2$ outside
  $\mathrm{range}\,\iota$.

## Main declarations

- `Papers.arxiv_2108_13152.exists_alt_six_embedding_pair`

## Source correspondence

- `main.tex`: Theorem 3.10 (``, lines 223–238),
  phase $(\mathrm{P}_2)$ classifying $A_6$-orbits extending the signed $10$-orbit inside
  $\mathrm{Fin}\,17$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13152

/-! ### $A_6$-Orbit Classification on `Fin 17` -/

private lemma natCard_alt_six : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have _ : Nontrivial (Fin 6) := inferInstance
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma mem_range_altToAltNext_iff (σ : alternatingGroup (Fin 6)) :
    σ ∈ (altToAltNext 5).range ↔ σ.1 (Fin.last 5) = Fin.last 5 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [coe_altToAltNext, FreeGroup.permCastSuccHom_last]
  · intro hlast
    have himg : ∀ i : Fin 5, ∃ j : Fin 5, σ.1 i.castSucc = j.castSucc := fun i ↦ by
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr
        (fun h ↦ Fin.castSucc_ne_last i (σ.1.injective (h.trans hlast.symm)))
      exact ⟨j, hj.symm⟩
    let f : Fin 5 → Fin 5 := fun i ↦ (himg i).choose
    have hf : ∀ i : Fin 5, σ.1 i.castSucc = (f i).castSucc := fun i ↦ (himg i).choose_spec
    let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun i₁ i₂ h ↦ Fin.castSucc_inj.mp (σ.1.injective (by rw [hf, hf, h])), rfl⟩)
    have hσ_eq : σ.1 = FreeGroup.permCastSuccHom 5 τ := by
      refine Equiv.ext fun k ↦ ?_
      induction k using Fin.lastCases with
      | last => rw [FreeGroup.permCastSuccHom_last]; exact hlast
      | cast i => rw [FreeGroup.permCastSuccHom_castSucc, hf]; rfl
    have hτ_alt : τ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup, ← FreeGroup.sign_permCastSuccHom, ← hσ_eq]
      exact Equiv.Perm.mem_alternatingGroup.mp σ.2
    exact ⟨⟨τ, hτ_alt⟩, Subtype.ext hσ_eq.symm⟩

private lemma exists_alt_five_map_zero (i : Fin 5) :
    ∃ σ : alternatingGroup (Fin 5), σ.1 0 = i := by
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 4 * Equiv.swap 4 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩

private lemma exists_alt_six_map_zero (k : Fin 6) :
    ∃ σ : alternatingGroup (Fin 6), σ.1 0 = k := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 4 * Equiv.swap 4 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩
  · exact ⟨⟨Equiv.swap 0 5 * Equiv.swap 5 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      by decide⟩

private lemma exists_stabA5_zero_map {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) :
    ∃ σ : alternatingGroup (Fin 5), σ.1 0 = 0 ∧ σ.1 i = j := by
  by_cases hij : i = j
  · subst hij; exact ⟨1, rfl, rfl⟩
  · have hdiff : (Finset.univ \ ({0, i, j} : Finset (Fin 5))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) {0, i, j}
      have hle : ({0, i, j} : Finset (Fin 5)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      have hinter : (Finset.univ : Finset (Fin 5)) ∩ {0, i, j} = {0, i, j} := by simp
      rw [hempty, Finset.card_empty, zero_add, hinter, Finset.card_fin] at hc
      omega
    obtain ⟨k, hk⟩ := hdiff
    have hk_not := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    obtain ⟨hk0, hki, hkj⟩ := hk_not
    let τ : Equiv.Perm (Fin 5) := Equiv.swap i j * Equiv.swap j k
    have hτ : τ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hij,
        Equiv.Perm.sign_swap (Ne.symm hkj)]
      decide
    refine ⟨⟨τ, hτ⟩, ?_, ?_⟩
    · dsimp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hk0),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
    · dsimp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki), Equiv.swap_apply_left]

private lemma card_stab_zero_alt_five' :
    (Finset.univ.filter fun σ : alternatingGroup (Fin 5) ↦ σ.1 0 = 0).card = 12 := by
  decide

private def stabA5Zero : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {σ | σ.1 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a * b).1 0 = 0
    have ha0 : a.1 0 = 0 := ha
    have hb0 : b.1 0 = 0 := hb
    simp [Equiv.Perm.mul_apply, ha0, hb0]
  inv_mem' {a} ha := by
    change a.1⁻¹ 0 = 0
    have ha0 : a.1 0 = 0 := ha
    nth_rw 1 [← ha0]
    exact a.1.symm_apply_apply 0

private lemma natCard_stabA5Zero : Nat.card stabA5Zero = 12 := by
  let S_fin : Finset (alternatingGroup (Fin 5)) := Finset.univ.filter fun σ ↦ σ.1 0 = 0
  have heq : stabA5Zero ≃ S_fin :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_stab_zero_alt_five'

private lemma natCard_map_stabA5Zero :
    Nat.card (stabA5Zero.map (altToAltNext 5)) = 12 := by
  classical
  have heq : (stabA5Zero.map (altToAltNext 5)) ≃ stabA5Zero :=
    { toFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
      invFun := fun y ↦ ⟨altToAltNext 5 y.1, y.1, y.2, rfl⟩
      left_inv := fun x ↦ Subtype.ext x.2.choose_spec.2
      right_inv := fun y ↦ by
        have hm : altToAltNext 5 y.1 ∈ stabA5Zero.map (altToAltNext 5) := ⟨y.1, y.2, rfl⟩
        exact Subtype.ext (altToAltNext_injective 5 hm.choose_spec.2) }
  rw [Nat.card_congr heq, natCard_stabA5Zero]

private lemma stabA5Zero_map_le_stabilizer
    {β : alternatingGroup (Fin 6) →* alternatingGroup (Fin 17)}
    {ι : Fin 5 × Bool ↪ Fin 17} {b₀ : Bool}
    (hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (β (altToAltNext 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b)) :
    let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
      MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
    stabA5Zero.map (altToAltNext 5) ≤
      MulAction.stabilizer (alternatingGroup (Fin 6)) (ι (0, b₀)) := by
  dsimp only
  rintro _ ⟨σ, hσ, hx⟩
  rw [← hx]
  change (β (altToAltNext 5 σ)).1 (ι (0, b₀)) = ι (0, b₀)
  rw [hsmul_alt σ 0 b₀, (hσ : σ.1 0 = 0)]

private lemma orb_ne_five
    {β : alternatingGroup (Fin 6) →* alternatingGroup (Fin 17)}
    {ι : Fin 5 × Bool ↪ Fin 17} {b₀ : Bool}
    (hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (β (altToAltNext 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b))
    (h5 : let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
        MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
      Nat.card (MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, b₀))) = 5) : False := by
  classical
  let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
    MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
  let x₀ := ι (0, b₀)
  let O := MulAction.orbit (alternatingGroup (Fin 6)) x₀
  let φO : alternatingGroup (Fin 6) →* Equiv.Perm O := MulAction.toPermHom _ O
  have hninj : ¬ Function.Injective φO := by
    intro hinj
    have hle := Nat.card_le_card_of_injective φO hinj
    have hcardP : Nat.card (Equiv.Perm O) = 120 := by
      have _ : Fintype O := Fintype.ofFinite O
      rw [Nat.card_perm, h5]; decide
    rw [natCard_alt_six, hcardP] at hle
    omega
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hker_top : φO.ker = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top φO.ker with hbot | htop
    · exfalso
      exact hninj ((injective_iff_map_eq_one φO).mpr fun x hx ↦ by
        rw [← Subgroup.mem_bot, ← hbot]; exact hx)
    · exact htop
  let c012 : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hm : φO (altToAltNext 5 c012) = 1 :=
    MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top _)
  have hpt : (β (altToAltNext 5 c012)).1 x₀ = x₀ := by
    have h1 := DFunLike.congr_fun hm ⟨x₀, MulAction.mem_orbit_self _⟩
    exact congrArg (fun u : O ↦ u.1) h1
  rw [hsmul_alt c012 0 b₀] at hpt
  have h01 := (Prod.mk.inj (ι.injective hpt)).1
  have hc0 : c012.1 0 = 1 := by decide
  rw [hc0] at h01
  exact absurd h01 (by decide)

private lemma orb_ne_ten_aux
    {β : alternatingGroup (Fin 6) →* alternatingGroup (Fin 17)}
    {ι : Fin 5 × Bool ↪ Fin 17} {b₀ : Bool}
    (hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (β (altToAltNext 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b))
    (hH36 : let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
        MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
      Nat.card (MulAction.stabilizer (alternatingGroup (Fin 6)) (ι (0, b₀))) = 36) : False := by
  classical
  let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
    MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
  let x₀ := ι (0, b₀)
  let H := MulAction.stabilizer (alternatingGroup (Fin 6)) x₀
  let S₀ : Subgroup (alternatingGroup (Fin 6)) := stabA5Zero.map (altToAltNext 5)
  have hS₀_card : Nat.card S₀ = 12 := natCard_map_stabA5Zero
  have hS₀_le_H : S₀ ≤ H := stabA5Zero_map_le_stabilizer hsmul_alt
  let K : Subgroup (alternatingGroup (Fin 6)) := H ⊓ (altToAltNext 5).range
  have hS₀_le_K : S₀ ≤ K := le_inf hS₀_le_H (fun _ ⟨σ, _, h⟩ ↦ ⟨σ, h⟩)
  have hA5_card : Nat.card (altToAltNext 5).range = 60 := by
    rw [← natCard_alt_five]
    exact Nat.card_congr ((Equiv.ofInjective (altToAltNext 5)
      (altToAltNext_injective 5)).symm)
  have hK_dvd_36 : Nat.card K ∣ 36 := hH36 ▸ Subgroup.card_dvd_of_le inf_le_left
  have hK_dvd_60 : Nat.card K ∣ 60 := hA5_card ▸ Subgroup.card_dvd_of_le inf_le_right
  have h12_dvd_K : 12 ∣ Nat.card K := hS₀_card ▸ Subgroup.card_dvd_of_le hS₀_le_K
  have hK12 : Nat.card K = 12 := by
    have hK_dvd_12 : Nat.card K ∣ Nat.gcd 36 60 := Nat.dvd_gcd hK_dvd_36 hK_dvd_60
    rw [show Nat.gcd 36 60 = 12 by decide] at hK_dvd_12
    exact Nat.dvd_antisymm hK_dvd_12 h12_dvd_K
  let _ : MulAction H (Fin 6) :=
    MulAction.compHom (Fin 6) ((alternatingGroup (Fin 6)).subtype.comp H.subtype)
  let S_last := MulAction.stabilizer H (Fin.last 5)
  have hS_last_card : Nat.card S_last = 12 := by
    have h_eq : S_last = K.subgroupOf H := by
      ext ⟨h, hh⟩
      change h.1 (Fin.last 5) = Fin.last 5 ↔ h ∈ H ⊓ (altToAltNext 5).range
      rw [Subgroup.mem_inf, mem_range_altToAltNext_iff]
      exact ⟨fun hf ↦ ⟨hh, hf⟩, fun ⟨_, hf⟩ ↦ hf⟩
    rw [h_eq]
    have hle : K ≤ H := inf_le_left
    have heq : (K.subgroupOf H) ≃ K :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, hK12]
  let B := MulAction.orbit H (Fin.last 5)
  have hB_card : Nat.card B = 3 := by
    have horb : Nat.card B = S_last.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Fin.last 5))
    have hmul := (Subgroup.index_mul_card S_last).trans hH36
    rw [hS_last_card, ← horb] at hmul
    omega
  have hB_le2 : Nat.card B ≤ 2 := by
    let f : B → Bool := fun y ↦ decide (y.1 = 0)
    refine Nat.card_le_card_of_injective f ?_ |>.trans ?_
    · intro y₁ y₂ h
      have hy_sub : ∀ y ∈ B, y = (0 : Fin 6) ∨ y = Fin.last 5 := by
        intro y hy
        by_contra hnot
        push Not at hnot
        obtain ⟨hy0, hyl⟩ := hnot
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hyl
        have hj0 : j ≠ 0 := fun h0 ↦ hy0 (by rw [← hj, h0]; rfl)
        have hall : ∀ i : Fin 5, i ≠ 0 → i.castSucc ∈ B := by
          intro i hi0
          obtain ⟨σ, hσ0, hσji⟩ := exists_stabA5_zero_map hj0 hi0
          have hs_mem : altToAltNext 5 σ ∈ S₀ := ⟨σ, hσ0, rfl⟩
          have hsmul : (⟨altToAltNext 5 σ, hS₀_le_H hs_mem⟩ : H) • y = i.castSucc := by
            change (altToAltNext 5 σ).1 y = i.castSucc
            rw [← hj, coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc, hσji]
          obtain ⟨h, hh⟩ := hy
          dsimp only at hh
          exact ⟨⟨altToAltNext 5 σ, hS₀_le_H hs_mem⟩ * h, by
            dsimp only
            rw [mul_smul, hh, hsmul]⟩
        have hcard_ge4 : 4 ≤ Nat.card B := by
          let g : {i : Fin 5 // i ≠ 0} → B := fun i ↦ ⟨i.1.castSucc, hall i.1 i.2⟩
          have hginj : Function.Injective g := fun a b h' ↦
            Subtype.ext (Fin.castSucc_inj.mp (congrArg (fun u : B ↦ u.1) h'))
          have hc := Nat.card_le_card_of_injective g hginj
          have hcard4 : Nat.card {i : Fin 5 // i ≠ 0} = 4 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            decide
          omega
        omega
      rcases hy_sub y₁.1 y₁.2 with h1 | h1 <;> rcases hy_sub y₂.1 y₂.2 with h2 | h2
      · exact Subtype.ext (h1.trans h2.symm)
      · exfalso; simp [f, h1, h2] at h
      · exfalso; simp [f, h1, h2] at h
      · exact Subtype.ext (h1.trans h2.symm)
    · rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

private lemma orb_ne_fifteen
    {β : alternatingGroup (Fin 6) →* alternatingGroup (Fin 17)}
    {ι : Fin 5 × Bool ↪ Fin 17} {b₀ : Bool}
    (hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (β (altToAltNext 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b))
    (h15 : let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
        MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
      Nat.card (MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, b₀))) = 15)
    (hH24 : let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
        MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
      Nat.card (MulAction.stabilizer (alternatingGroup (Fin 6)) (ι (0, b₀))) = 24) : False := by
  classical
  let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
    MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
  let x₀ := ι (0, b₀)
  let O := MulAction.orbit (alternatingGroup (Fin 6)) x₀
  let H := MulAction.stabilizer (alternatingGroup (Fin 6)) x₀
  let S₀ : Subgroup (alternatingGroup (Fin 6)) := stabA5Zero.map (altToAltNext 5)
  have hS₀_card : Nat.card S₀ = 12 := natCard_map_stabA5Zero
  have hS₀_le_H : S₀ ≤ H := stabA5Zero_map_le_stabilizer hsmul_alt
  let S₀_sub : Subgroup H := S₀.subgroupOf H
  have hidx2 : S₀_sub.index = 2 := by
    have heq : S₀_sub ≃ S₀ :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hS₀_le_H x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmul := (Subgroup.index_mul_card S₀_sub).trans hH24
    rw [Nat.card_congr heq, hS₀_card] at hmul
    omega
  have hnorm : S₀_sub.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hex_h : ∃ h : H, h.1 ∉ S₀ := by
    by_contra hnone; push Not at hnone
    have htop : S₀_sub = ⊤ := eq_top_iff.mpr fun h _ ↦ hnone h
    rw [htop, Subgroup.index_top] at hidx2
    omega
  obtain ⟨h, hh_not⟩ := hex_h
  have hh_last_set : h.1.1 (Fin.last 5) = 0 ∨ h.1.1 (Fin.last 5) = Fin.last 5 := by
    by_contra hnot; push Not at hnot
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hnot.2
    have hj0 : j ≠ 0 := fun h0 ↦ hnot.1 (by rw [← hj, h0]; rfl)
    have hj' : ∃ j' : Fin 5, j' ≠ 0 ∧ j' ≠ j := by
      rcases eq_or_ne j 1 with rfl | h1
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, fun h ↦ h1 h.symm⟩
    obtain ⟨j', hj'0, hj'j⟩ := hj'
    obtain ⟨σ, hσ0, hσj⟩ := exists_stabA5_zero_map hj0 hj'0
    let s : H := ⟨altToAltNext 5 σ, hS₀_le_H ⟨σ, hσ0, rfl⟩⟩
    have hs_mem : s ∈ S₀_sub := ⟨σ, hσ0, rfl⟩
    obtain ⟨σ', _, hσ'eq⟩ := hnorm.conj_mem s hs_mem h⁻¹
    have hfix : (h⁻¹ * s * h).1.1 (Fin.last 5) = Fin.last 5 := by
      have h1 : (h⁻¹ * s * h⁻¹⁻¹).1.1 (Fin.last 5) = Fin.last 5 := by
        change (H.subtype (h⁻¹ * s * h⁻¹⁻¹)).1 (Fin.last 5) = Fin.last 5
        rw [← hσ'eq, coe_altToAltNext, FreeGroup.permCastSuccHom_last]
      simpa using h1
    have hs_val : s.1.1 (h.1.1 (Fin.last 5)) = h.1.1 (Fin.last 5) := by
      have h1 := congrArg h.1.1 hfix
      change h.1.1 (h.1.1⁻¹ (s.1.1 (h.1.1 (Fin.last 5)))) = h.1.1 (Fin.last 5) at h1
      simpa using h1
    rw [← hj, show s.1 = altToAltNext 5 σ from rfl, coe_altToAltNext,
      FreeGroup.permCastSuccHom_castSucc, hσj] at hs_val
    exact absurd (Fin.castSucc_inj.mp hs_val) hj'j
  have hh_last_zero : h.1.1 (Fin.last 5) = 0 := by
    rcases hh_last_set with hz | hl
    · exact hz
    · exfalso
      obtain ⟨σ, hσ⟩ := (mem_range_altToAltNext_iff h.1).mpr hl
      have hfix0 : (β h.1).1 x₀ = x₀ := h.2
      rw [← hσ, hsmul_alt] at hfix0
      have hσ0 : σ.1 0 = 0 := (Prod.mk.inj (ι.injective hfix0)).1
      exact hh_not (hσ ▸ ⟨σ, hσ0, rfl⟩)
  let Ob_fin : Finset (Fin 17) := Finset.univ.image (fun i : Fin 5 ↦ ι (i, b₀))
  let O_fin : Finset (Fin 17) := Finset.univ.filter (· ∈ O)
  have hOb_card : Ob_fin.card = 5 := by
    rw [Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj (ι.injective e)).1),
      Finset.card_fin]
  have hO_fin_card : O_fin.card = 15 := by
    have hc : Nat.card O_fin = 15 := by
      rw [← h15]
      exact Nat.card_congr
        { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
          invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hdiff_ne : (O_fin \ Ob_fin).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy⟩ := hdiff_ne
  have hyO : y ∈ O := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
  have hyOb : y ∉ Ob_fin := (Finset.mem_sdiff.mp hy).2
  obtain ⟨g, hg_eq⟩ := hyO
  dsimp only at hg_eq
  subst hg_eq
  let z : Fin 6 := g.1⁻¹ (Fin.last 5)
  have hz_ne_last : z ≠ Fin.last 5 := fun hzl ↦ by
    have h1 := congrArg g.1 hzl
    change g.1 (g.1⁻¹ (Fin.last 5)) = g.1 (Fin.last 5) at h1
    rw [Equiv.Perm.inv_def, g.1.apply_symm_apply] at h1
    obtain ⟨σ, hσ⟩ := (mem_range_altToAltNext_iff g).mpr h1.symm
    apply hyOb
    refine Finset.mem_image.mpr ⟨σ.1 0, Finset.mem_univ _, ?_⟩
    change ι (σ.1 0, b₀) = (β g).1 x₀
    rw [← hsmul_alt σ 0 b₀, hσ]
  have hz_ne_zero : z ≠ 0 := fun hz0 ↦ by
    have hgh_last : (g * h.1).1 (Fin.last 5) = Fin.last 5 := by
      change g.1 (h.1.1 (Fin.last 5)) = Fin.last 5
      rw [hh_last_zero, ← hz0]
      change g.1 (g.1⁻¹ (Fin.last 5)) = Fin.last 5
      rw [Equiv.Perm.inv_def, g.1.apply_symm_apply]
    obtain ⟨σ, hσ⟩ := (mem_range_altToAltNext_iff (g * h.1)).mpr hgh_last
    apply hyOb
    refine Finset.mem_image.mpr ⟨σ.1 0, Finset.mem_univ _, ?_⟩
    have hhx : (β h.1).1 x₀ = x₀ := h.2
    have h1 : (β g).1 x₀ = (β (g * h.1)).1 x₀ := by
      rw [map_mul]
      change (β g).1 x₀ = (β g).1 ((β h.1).1 x₀)
      rw [hhx]
    change ι (σ.1 0, b₀) = (β g).1 x₀
    rw [h1, ← hσ, hsmul_alt]
  let _ : MulAction H (Fin 6) :=
    MulAction.compHom (Fin 6) ((alternatingGroup (Fin 6)).subtype.comp H.subtype)
  let StabA5_y := { a : alternatingGroup (Fin 5) //
    (β (altToAltNext 5 a)).1 ((β g).1 x₀) = (β g).1 x₀ }
  let StabH_z := MulAction.stabilizer H z
  let φ_emb : StabA5_y → StabH_z := fun a ↦
    ⟨⟨g⁻¹ * altToAltNext 5 a.1 * g, by
      change (β (g⁻¹ * altToAltNext 5 a.1 * g)).1 x₀ = x₀
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      change (β g).1⁻¹ ((β (altToAltNext 5 a.1)).1 ((β g).1 x₀)) = x₀
      rw [a.2, Equiv.Perm.inv_def]; exact (β g).1.symm_apply_apply x₀⟩, by
      change (g⁻¹ * altToAltNext 5 a.1 * g).1 z = z
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, z]
      have heq : g.1 (g.1⁻¹ (Fin.last 5)) = Fin.last 5 := by
        rw [Equiv.Perm.inv_def, g.1.apply_symm_apply]
      rw [heq, coe_altToAltNext, FreeGroup.permCastSuccHom_last]⟩
  have hφ_inj : Function.Injective φ_emb := fun a₁ a₂ h' ↦ by
    apply Subtype.ext
    have hval : g⁻¹ * altToAltNext 5 a₁.1 * g = g⁻¹ * altToAltNext 5 a₂.1 * g :=
      congrArg (fun u : StabH_z ↦ u.1.1) h'
    have hconj : altToAltNext 5 a₁.1 = altToAltNext 5 a₂.1 := by
      calc altToAltNext 5 a₁.1 = g * (g⁻¹ * altToAltNext 5 a₁.1 * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * altToAltNext 5 a₂.1 * g) * g⁻¹ := by rw [hval]
        _ = altToAltNext 5 a₂.1 := by group
    exact altToAltNext_injective 5 hconj
  obtain ⟨jz, hjz⟩ := Fin.exists_castSucc_eq.mpr hz_ne_last
  have hjz0 : jz ≠ 0 := fun h0 ↦ hz_ne_zero (by rw [← hjz, h0]; rfl)
  have hHz_ge4 : 4 ≤ Nat.card (MulAction.orbit H z) := by
    let map4 : {i : Fin 5 // i ≠ 0} → MulAction.orbit H z := fun i ↦ by
      let p := exists_stabA5_zero_map hjz0 i.2
      exact ⟨i.1.castSucc, ⟨⟨altToAltNext 5 p.choose, hS₀_le_H ⟨p.choose, p.choose_spec.1, rfl⟩⟩,
        by change (altToAltNext 5 p.choose).1 z = i.1.castSucc
           rw [← hjz, coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc,
             p.choose_spec.2]⟩⟩
    have hminj : Function.Injective map4 := fun a b h' ↦
      Subtype.ext (Fin.castSucc_inj.mp (congrArg (fun u : MulAction.orbit H z ↦ u.1) h'))
    have hcard4 : Nat.card {i : Fin 5 // i ≠ 0} = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
    exact hcard4 ▸ Nat.card_le_card_of_injective map4 hminj
  have hStabH_le6 : Nat.card StabH_z ≤ 6 := by
    have horb : Nat.card (MulAction.orbit H z) = StabH_z.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H z)
    have hmul := (Subgroup.index_mul_card StabH_z).trans hH24
    rw [← horb] at hmul
    nlinarith
  have hStabA5_le6 : Nat.card StabA5_y ≤ 6 :=
    (Nat.card_le_card_of_injective φ_emb hφ_inj).trans hStabH_le6
  let StabA5_sub : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := { a | (β (altToAltNext 5 a)).1 ((β g).1 x₀) = (β g).1 x₀ }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (β (altToAltNext 5 (a * b))).1 ((β g).1 x₀) = (β g).1 x₀
        rw [map_mul, map_mul]
        change (β (altToAltNext 5 a)).1 ((β (altToAltNext 5 b)).1 ((β g).1 x₀)) = (β g).1 x₀
        rw [hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change (β (altToAltNext 5 a⁻¹)).1 ((β g).1 x₀) = (β g).1 x₀
        rw [map_inv, map_inv]
        exact (β (altToAltNext 5 a)).1.symm_apply_eq.mpr ha.symm }
  have hStabA5_sub_le6 : Nat.card StabA5_sub ≤ 6 := hStabA5_le6
  let A5Orb : Set (Fin 17) :=
    { w | ∃ a : alternatingGroup (Fin 5), (β (altToAltNext 5 a)).1 ((β g).1 x₀) = w }
  have hA5_orb_ge10 : 10 ≤ Nat.card A5Orb := by
    let q : (alternatingGroup (Fin 5) ⧸ StabA5_sub) → A5Orb :=
      Quotient.lift (fun a ↦ ⟨(β (altToAltNext 5 a)).1 ((β g).1 x₀), a, rfl⟩) fun a b hab ↦
        Subtype.ext <| by
          have hmem : a⁻¹ * b ∈ StabA5_sub := QuotientGroup.leftRel_apply.mp hab
          change (β (altToAltNext 5 (a⁻¹ * b))).1 ((β g).1 x₀) = (β g).1 x₀ at hmem
          have h1 : (β (altToAltNext 5 a)).1 ((β (altToAltNext 5 (a⁻¹ * b))).1 ((β g).1 x₀)) =
              (β (altToAltNext 5 a)).1 ((β g).1 x₀) := congrArg _ hmem
          have h2 : (β (altToAltNext 5 a)).1 ((β (altToAltNext 5 (a⁻¹ * b))).1 ((β g).1 x₀)) =
              (β (altToAltNext 5 b)).1 ((β g).1 x₀) := by
            rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, ← map_mul,
              mul_inv_cancel_left]
          exact h1.symm.trans h2
    have hq_inj : Function.Injective q := by
      intro x y hxy
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      change (β (altToAltNext 5 (a⁻¹ * b))).1 ((β g).1 x₀) = (β g).1 x₀
      have hval : (β (altToAltNext 5 a)).1 ((β g).1 x₀) =
          (β (altToAltNext 5 b)).1 ((β g).1 x₀) := congrArg (fun u : A5Orb ↦ u.1) hxy
      rw [map_mul, map_inv, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      exact (β (altToAltNext 5 a)).1.symm_apply_eq.mpr hval.symm
    have hle_idx := Nat.card_le_card_of_injective q hq_inj
    have hidx_mul := (Subgroup.index_mul_card StabA5_sub).trans natCard_alt_five
    rw [Subgroup.index_eq_card] at hidx_mul
    have hpos : 0 < Nat.card StabA5_sub := Nat.card_pos
    nlinarith
  have hA5_orb_le7 : Nat.card A5Orb ≤ 7 := by
    have hnot_range : (β g).1 x₀ ∉ Set.range ι := by
      rintro ⟨⟨i, b⟩, hib⟩
      have hb : b = !b₀ := by
        by_cases hbb : b = b₀
        · exfalso; subst hbb; exact hyOb (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hib⟩)
        · cases b <;> cases b₀ <;> simp_all
      subst hb
      let O_other := Finset.univ.image (fun j : Fin 5 ↦ ι (j, !b₀))
      have hsub : ∀ w ∈ A5Orb, w ∈ O_other := by
        rintro w ⟨a, rfl⟩
        refine Finset.mem_image.mpr ⟨a.1 i, Finset.mem_univ _, ?_⟩
        rw [← hib, ← hsmul_alt a i (!b₀)]
      let toO : A5Orb → O_other := fun w ↦ ⟨w.1, hsub w.1 w.2⟩
      have htoO_inj : Function.Injective toO := fun a b h' ↦
        Subtype.ext (congrArg (fun u : O_other ↦ u.1) h')
      have hcard_other : Nat.card O_other = 5 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe,
          Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj (ι.injective e)).1),
          Finset.card_fin]
      have hle5 := (Nat.card_le_card_of_injective toO htoO_inj).trans_eq hcard_other
      omega
    let R_fin : Finset (Fin 17) := Finset.univ.filter (· ∉ Set.range ι)
    have hR_card : R_fin.card = 7 := by
      have hdisj : Disjoint R_fin (Finset.univ.image ι) := by
        rw [Finset.disjoint_left]
        intro w hwR hwI
        rw [Finset.mem_filter] at hwR
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hwI
        exact hwR.2 ⟨p, rfl⟩
      have hunion : R_fin ∪ Finset.univ.image ι = Finset.univ := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, iff_true, R_fin]
        exact em' (w ∈ Set.range ι)
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ι.injective,
        Finset.card_univ, Finset.card_fin, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool] at hc
      omega
    have hsub_R : ∀ w ∈ A5Orb, w ∈ R_fin := by
      rintro w ⟨a, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨⟨i, b⟩, hib⟩
      apply hnot_range
      refine ⟨⟨a.1⁻¹ i, b⟩, ?_⟩
      have h1 := hsmul_alt a⁻¹ i b
      have h2 : (β (altToAltNext 5 a)).1 ((β (altToAltNext 5 a⁻¹)).1 (ι (i, b))) =
          (β (altToAltNext 5 a)).1 (ι (a.1⁻¹ i, b)) := congrArg _ h1
      rw [map_inv, map_inv, Subgroup.coe_inv] at h2
      have h3 : (β (altToAltNext 5 a)).1 ((β (altToAltNext 5 a)).1⁻¹ (ι (i, b))) = ι (i, b) := by
        rw [Equiv.Perm.inv_def]
        exact (β (altToAltNext 5 a)).1.apply_symm_apply _
      rw [h3] at h2
      exact (β (altToAltNext 5 a)).1.injective (h2.symm.trans hib)
    let toR : A5Orb → R_fin := fun w ↦ ⟨w.1, hsub_R w.1 w.2⟩
    have htoR_inj : Function.Injective toR := fun a b h' ↦
      Subtype.ext (congrArg (fun u : R_fin ↦ u.1) h')
    have hcard_R : Nat.card R_fin = 7 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hR_card]
    exact (Nat.card_le_card_of_injective toR htoR_inj).trans_eq hcard_R
  omega

private lemma orb_card_six_of_signed_orbit
    {ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17)}
    {ι : Fin 5 × Bool ↪ Fin 17}
    (hι_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (ψ (altToEvenSignedPerm 5 σ).1).1 (ι (i, b)) = ι (σ.1 i, b))
    (b₀ : Bool) :
    let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
      MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp
        (ψ.comp (FreeGroup.altNextHom 5)))
    Nat.card (MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, b₀))) = 6 := by
  classical
  let β := ψ.comp (FreeGroup.altNextHom 5)
  let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
    MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
  have hsmul_alt' : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (β (altToAltNext 5 σ)).1 (ι (i, b)) = ι (σ.1 i, b) := fun σ i b ↦ by
    change (ψ (FreeGroup.altNextHom 5 (altToAltNext 5 σ))).1 (ι (i, b)) = ι (σ.1 i, b)
    rw [altNextHom_altToAltNext, ← coe_altToEvenSignedPerm]
    exact hι_alt σ i b
  have hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (altToAltNext 5 σ) • ι (i, b) = ι (σ.1 i, b) := hsmul_alt'
  let x₀ := ι (0, b₀)
  let O := MulAction.orbit (alternatingGroup (Fin 6)) x₀
  let H := MulAction.stabilizer (alternatingGroup (Fin 6)) x₀
  let S₀ : Subgroup (alternatingGroup (Fin 6)) := stabA5Zero.map (altToAltNext 5)
  have hS₀_card : Nat.card S₀ = 12 := natCard_map_stabA5Zero
  have hS₀_le_H : S₀ ≤ H := stabA5Zero_map_le_stabilizer hsmul_alt'
  have h12_dvd_H : 12 ∣ Nat.card H := hS₀_card ▸ Subgroup.card_dvd_of_le hS₀_le_H
  have hmul360 : Nat.card O * Nat.card H = 360 := by
    have horb : Nat.card O = H.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 6)) x₀)
    rw [horb]
    exact (Subgroup.index_mul_card H).trans natCard_alt_six
  have hO_ge5 : 5 ≤ Nat.card O := by
    let f : Fin 5 → O := fun i ↦ ⟨ι (i, b₀), by
      obtain ⟨σ, hσ⟩ := exists_alt_five_map_zero i
      exact ⟨altToAltNext 5 σ, by dsimp only; rw [hsmul_alt, hσ]⟩⟩
    have hfinj : Function.Injective f := fun i₁ i₂ h ↦
      (Prod.mk.inj (ι.injective (congrArg (fun u : O ↦ u.1) h))).1
    have hle := Nat.card_le_card_of_injective f hfinj
    simpa [Nat.card_fin] using hle
  have hO_le17 : Nat.card O ≤ 17 := by
    have hle := Nat.card_le_card_of_injective (Subtype.val : O → Fin 17) Subtype.val_injective
    simpa [Nat.card_fin] using hle
  obtain ⟨k, hk⟩ := h12_dvd_H
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    rw [hk, mul_zero] at hmul360
    omega
  rw [hk] at hmul360
  have hOk30 : Nat.card O * k = 30 := by nlinarith
  have hO_cases : Nat.card O = 5 ∨ Nat.card O = 6 ∨ Nat.card O = 10 ∨ Nat.card O = 15 := by
    have hO_le30 : Nat.card O ≤ 30 := by
      have : Nat.card O ≤ Nat.card O * k := Nat.le_mul_of_pos_right _ hk_pos
      omega
    interval_cases hO : Nat.card O <;> simp_all <;> omega
  rcases hO_cases with h5 | h6 | h10 | h15
  · exact absurd h5 (orb_ne_five hsmul_alt')
  · exact h6
  · exfalso
    rw [h10] at hOk30
    have hk3 : k = 3 := by omega
    rw [hk3] at hk
    exact orb_ne_ten_aux hsmul_alt' (by omega)
  · exfalso
    rw [h15] at hOk30
    have hk2 : k = 2 := by omega
    rw [hk2] at hk
    exact orb_ne_fifteen hsmul_alt' h15 (by omega)

/-- Signed $10$-orbit plus $A_6$-extension data for any nontrivial
$\psi : \mathrm{SAut}(F_5) \to A_{17}$: the two signed $5$-point $A_5$-orbits extend to disjoint
standard $6$-point $A_6$-orbits via two distinct points $c_1 \ne c_2 \notin
\mathrm{range}\,\iota$. -/
theorem exists_alt_six_embedding_pair
    {ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17)}
    (hψ : ψ ≠ 1) :
    ∃ (ι : Fin 5 × Bool ↪ Fin 17) (c₁ c₂ : Fin 17),
      c₁ ≠ c₂ ∧ c₁ ∉ Set.range ι ∧ c₂ ∉ Set.range ι ∧
      (∀ (σ : alternatingGroup (Fin 6)) (i : Fin 5) (b : Bool),
        (ψ (FreeGroup.altNextHom 5 σ)).1 (ι (i, b)) =
          (σ.1 i.castSucc).lastCases (if b then c₁ else c₂) (fun j ↦ ι (j, b))) ∧
      (∀ (σ : alternatingGroup (Fin 6)) (b : Bool),
        (ψ (FreeGroup.altNextHom 5 σ)).1 (if b then c₁ else c₂) =
          (σ.1 (Fin.last 5)).lastCases (if b then c₁ else c₂) (fun j ↦ ι (j, b))) ∧
      (∀ {a c : Fin 5} (hac : a ≠ c) (i : Fin 5) (b : Bool),
        (ψ (flipPair hac).1).1 (ι (i, b)) = ι (i, if i = a ∨ i = c then !b else b)) ∧
      (∀ {a c : Fin 5} (hac : a ≠ c) {z : Fin 17},
        z ∉ Set.range ι → (ψ (flipPair hac).1).1 z = z) := by
  classical
  obtain ⟨ι, hι_alt, hι_flip, hι_out⟩ := exists_signed_orbit_embedding_of_ne_one hψ
  let β := ψ.comp (FreeGroup.altNextHom 5)
  let _ : MulAction (alternatingGroup (Fin 6)) (Fin 17) :=
    MulAction.compHom (Fin 17) ((alternatingGroup (Fin 17)).subtype.comp β)
  have hsmul_alt : ∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
      (altToAltNext 5 σ) • ι (i, b) = ι (σ.1 i, b) := fun σ i b ↦ by
    change (ψ (FreeGroup.altNextHom 5 (altToAltNext 5 σ))).1 (ι (i, b)) = ι (σ.1 i, b)
    rw [altNextHom_altToAltNext, ← coe_altToEvenSignedPerm]
    exact hι_alt σ i b
  let S₀ : Subgroup (alternatingGroup (Fin 6)) := stabA5Zero.map (altToAltNext 5)
  have hS₀_card : Nat.card S₀ = 12 := natCard_map_stabA5Zero
  have hA5_card : Nat.card (altToAltNext 5).range = 60 := by
    rw [← natCard_alt_five]
    exact Nat.card_congr ((Equiv.ofInjective (altToAltNext 5)
      (altToAltNext_injective 5)).symm)
  have horb_data : ∀ b₀ : Bool,
      ∃ c : Fin 17, c ∈ MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, b₀)) ∧
        (∀ i : Fin 5, c ≠ ι (i, b₀)) ∧
        (∀ (σ : alternatingGroup (Fin 6)) (i : Fin 5),
          (β σ).1 (ι (i, b₀)) =
            (σ.1 i.castSucc).lastCases c (fun j ↦ ι (j, b₀))) ∧
        (∀ σ : alternatingGroup (Fin 6),
          (β σ).1 c = (σ.1 (Fin.last 5)).lastCases c (fun j ↦ ι (j, b₀))) := by
    intro b₀
    let x₀ := ι (0, b₀)
    let O := MulAction.orbit (alternatingGroup (Fin 6)) x₀
    let H := MulAction.stabilizer (alternatingGroup (Fin 6)) x₀
    have hO6 : Nat.card O = 6 := orb_card_six_of_signed_orbit hι_alt b₀
    have hH60 : Nat.card H = 60 := by
      have horb : Nat.card O = H.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ x₀)
      have hmul := (Subgroup.index_mul_card H).trans natCard_alt_six
      rw [← horb, hO6] at hmul
      omega
    let Ob_fin : Finset (Fin 17) := Finset.univ.image (fun i : Fin 5 ↦ ι (i, b₀))
    let O_fin : Finset (Fin 17) := Finset.univ.filter (· ∈ O)
    have hOb_sub : Ob_fin ⊆ O_fin := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨σ, hσ⟩ := exists_alt_five_map_zero i
      exact ⟨altToAltNext 5 σ, by dsimp only; rw [hsmul_alt, hσ]⟩
    have hO_fin_card : O_fin.card = 6 := by
      have hc : Nat.card O_fin = 6 := by
        rw [← hO6]
        exact Nat.card_congr
          { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
            invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    have hOb_card : Ob_fin.card = 5 := by
      rw [Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj (ι.injective e)).1),
        Finset.card_fin]
    have hdiff_card : (O_fin \ Ob_fin).card = 1 := by
      rw [Finset.card_sdiff_of_subset hOb_sub, hO_fin_card, hOb_card]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hc_mem : c ∈ O_fin \ Ob_fin := hc_eq ▸ Finset.mem_singleton_self c
    have hcO : c ∈ O := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc_mem).1).2
    have hc_not_Ob : c ∉ Ob_fin := (Finset.mem_sdiff.mp hc_mem).2
    have hc_ne : ∀ i : Fin 5, c ≠ ι (i, b₀) := fun i heq ↦
      hc_not_Ob (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    have hS₀_le_H : S₀ ≤ H := by
      rintro _ ⟨σ, hσ, rfl⟩
      change (altToAltNext 5 σ) • x₀ = x₀
      rw [hsmul_alt, (hσ : σ.1 0 = 0)]
    let K := H ⊓ (altToAltNext 5).range
    have hK_lt : K < (altToAltNext 5).range := by
      refine lt_of_le_of_ne inf_le_right fun heq ↦ ?_
      let c₀₁₂ : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      have hmem : altToAltNext 5 c₀₁₂ ∈ K := heq.symm ▸ ⟨c₀₁₂, rfl⟩
      have hfix : (altToAltNext 5 c₀₁₂) • x₀ = x₀ := hmem.1
      rw [hsmul_alt] at hfix
      have h01 := (Prod.mk.inj (ι.injective hfix)).1
      have hc0 : c₀₁₂.1 0 = 1 := by decide
      rw [hc0] at h01
      exact absurd h01 (by decide)
    have hK12 : Nat.card K = 12 := by
      have hdvd60 : Nat.card K ∣ 60 := hA5_card ▸ Subgroup.card_dvd_of_le inf_le_right
      have h12_dvd : 12 ∣ Nat.card K :=
        hS₀_card ▸ Subgroup.card_dvd_of_le (le_inf hS₀_le_H (fun _ ⟨σ, _, h⟩ ↦ ⟨σ, h⟩))
      have hlt60 : Nat.card K < 60 := by
        by_contra hge
        have hle : Nat.card K ≤ 60 := Nat.le_of_dvd (by omega) hdvd60
        have heq60 : Nat.card K = 60 := by omega
        have _ : Finite (altToAltNext 5).range :=
          Nat.finite_of_card_ne_zero (by rw [hA5_card]; omega)
        exact hK_lt.ne (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq60, hA5_card]))
      obtain ⟨d, hd⟩ := h12_dvd
      rw [hd] at hdvd60 hlt60
      have hd_dvd5 : d ∣ 5 := by
        obtain ⟨q, hq⟩ := hdvd60
        refine ⟨q, ?_⟩
        nlinarith
      have hd_lt5 : d < 5 := by omega
      have hd1 : d = 1 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd_dvd5 with h1 | h5
        · exact h1
        · omega
      omega
    let _ : MulAction H (Fin 6) :=
      MulAction.compHom (Fin 6) ((alternatingGroup (Fin 6)).subtype.comp H.subtype)
    let S_last := MulAction.stabilizer H (Fin.last 5)
    have hS_last12 : Nat.card S_last = 12 := by
      have h_eq : S_last = K.subgroupOf H := by
        ext ⟨h, hh⟩
        change h.1 (Fin.last 5) = Fin.last 5 ↔ h ∈ H ⊓ (altToAltNext 5).range
        rw [Subgroup.mem_inf, mem_range_altToAltNext_iff]
        exact ⟨fun hf ↦ ⟨hh, hf⟩, fun ⟨_, hf⟩ ↦ hf⟩
      rw [h_eq]
      have hle : K ≤ H := inf_le_left
      have heq : K.subgroupOf H ≃ K :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, hK12]
    let B5 := MulAction.orbit H (Fin.last 5)
    have hB5_card : Nat.card B5 = 5 := by
      have horb : Nat.card B5 = S_last.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Fin.last 5))
      have hmul := (Subgroup.index_mul_card S_last).trans hH60
      rw [hS_last12, ← horb] at hmul
      omega
    let B5_fin : Finset (Fin 6) := Finset.univ.filter (· ∈ B5)
    have hB5_fin_card : B5_fin.card = 5 := by
      have hc : Nat.card B5_fin = 5 := by
        rw [← hB5_card]
        exact Nat.card_congr
          { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
            invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    have hB5c_card : B5_finᶜ.card = 1 := by
      have hadd := Finset.card_add_card_compl B5_fin
      rw [hB5_fin_card, Fintype.card_fin] at hadd
      omega
    obtain ⟨r, hr_set⟩ := Finset.card_eq_one.mp hB5c_card
    have hr_not_B5 : r ∉ B5 := by
      have hm : r ∈ B5_finᶜ := hr_set ▸ Finset.mem_singleton_self r
      simpa [B5_fin] using hm
    have hr_fix_H : ∀ h : H, h.1.1 r = r := fun h ↦ by
      have hm : h.1.1 r ∈ B5_finᶜ := by
        rw [Finset.mem_compl, Finset.mem_filter]
        refine fun ⟨_, horb⟩ ↦ hr_not_B5 ?_
        obtain ⟨h', hh'⟩ := horb
        dsimp only at hh'
        exact ⟨h⁻¹ * h', by dsimp only; rw [mul_smul, hh']; exact inv_smul_smul h r⟩
      rw [hr_set, Finset.mem_singleton] at hm
      exact hm
    have hr_ne_last : r ≠ Fin.last 5 := fun hrl ↦
      hr_not_B5 (hrl ▸ MulAction.mem_orbit_self (Fin.last 5))
    have hr0 : r = 0 := by
      obtain ⟨jr, hjr⟩ := Fin.exists_castSucc_eq.mpr hr_ne_last
      by_contra hne0
      have hjr0 : jr ≠ 0 := fun h0 ↦ hne0 (by rw [← hjr, h0]; rfl)
      have hjr' : ∃ j' : Fin 5, j' ≠ 0 ∧ j' ≠ jr := by
        rcases eq_or_ne jr 1 with rfl | h1
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, fun h ↦ h1 h.symm⟩
      obtain ⟨j', hj'0, hj'jr⟩ := hjr'
      obtain ⟨σ, hσ0, hσj⟩ := exists_stabA5_zero_map hjr0 hj'0
      have hfix := hr_fix_H ⟨altToAltNext 5 σ, hS₀_le_H ⟨σ, hσ0, rfl⟩⟩
      change (altToAltNext 5 σ).1 r = r at hfix
      rw [← hjr, coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc, hσj] at hfix
      exact hj'jr (Fin.castSucc_inj.mp hfix)
    have hH_le_fix0 : ∀ σ ∈ H, σ.1 0 = 0 := fun σ hσ ↦ hr0 ▸ hr_fix_H ⟨σ, hσ⟩
    let StabA6Zero : Subgroup (alternatingGroup (Fin 6)) :=
      { carrier := {σ | σ.1 0 = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b).1 0 = 0
          have ha0 : a.1 0 = 0 := ha
          have hb0 : b.1 0 = 0 := hb
          simp [Equiv.Perm.mul_apply, ha0, hb0]
        inv_mem' := fun {a} ha ↦ by
          change a.1⁻¹ 0 = 0
          have ha0 : a.1 0 = 0 := ha
          nth_rw 1 [← ha0]
          exact a.1.symm_apply_apply 0 }
    let _ : MulAction (alternatingGroup (Fin 6)) (Fin 6) :=
      MulAction.compHom (Fin 6) (alternatingGroup (Fin 6)).subtype
    have hStabA6_card : Nat.card StabA6Zero = 60 := by
      have h_eq : StabA6Zero = MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) := rfl
      have horb6 : Nat.card (MulAction.orbit (alternatingGroup (Fin 6)) (0 : Fin 6)) = 6 := by
        let e : Fin 6 → MulAction.orbit (alternatingGroup (Fin 6)) (0 : Fin 6) := fun k ↦
          ⟨k, exists_alt_six_map_zero k⟩
        have he_bij : Function.Bijective e :=
          ⟨fun a b h ↦ congrArg (fun u : _ ↦ u.1) h, fun ⟨k, _⟩ ↦ ⟨k, rfl⟩⟩
        rw [← Nat.card_congr (Equiv.ofBijective e he_bij), Nat.card_fin]
      have horb_idx : Nat.card (MulAction.orbit (alternatingGroup (Fin 6)) (0 : Fin 6)) =
          StabA6Zero.index := by
        rw [Subgroup.index_eq_card, h_eq]
        exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ (0 : Fin 6))
      have hmul := (Subgroup.index_mul_card StabA6Zero).trans natCard_alt_six
      rw [← horb_idx, horb6] at hmul
      omega
    have hH_eq_StabA6 : H = StabA6Zero := by
      have _ : Finite StabA6Zero := Nat.finite_of_card_ne_zero (by rw [hStabA6_card]; omega)
      exact Subgroup.eq_of_le_of_card_ge hH_le_fix0 (by rw [hH60, hStabA6_card])
    have hσ_zero : ∀ σ : alternatingGroup (Fin 6),
        (β σ).1 x₀ = (σ.1 0).lastCases c (fun j ↦ ι (j, b₀)) := by
      intro σ
      rcases eq_or_ne (σ.1 0) (Fin.last 5) with hlast | hnot
      · rw [hlast, Fin.lastCases_last]
        have hmO : (β σ).1 x₀ ∈ O_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, rfl⟩⟩
        have hmOb : (β σ).1 x₀ ∉ Ob_fin := by
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          obtain ⟨a, ha0⟩ := exists_alt_five_map_zero j
          have hmemH : (altToAltNext 5 a)⁻¹ * σ ∈ H := by
            change ((altToAltNext 5 a)⁻¹ * σ) • x₀ = x₀
            rw [mul_smul]
            have h1 : σ • x₀ = (altToAltNext 5 a) • x₀ := by
              change (β σ).1 x₀ = _
              rw [← hj, hsmul_alt, ha0]
            rw [h1, inv_smul_smul]
          have hfix0 : ((altToAltNext 5 a)⁻¹ * σ).1 0 = 0 := hH_le_fix0 _ hmemH
          have hs0 : σ.1 0 = (altToAltNext 5 a).1 0 := by
            have h1 := congrArg (altToAltNext 5 a).1 hfix0
            change (altToAltNext 5 a).1 ((altToAltNext 5 a).1⁻¹ (σ.1 0)) =
              (altToAltNext 5 a).1 0 at h1
            simpa using h1
          have ha_cast : (altToAltNext 5 a).1 (0 : Fin 5).castSucc = (a.1 0).castSucc := by
            rw [coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc]
          change σ.1 0 = (altToAltNext 5 a).1 (0 : Fin 5).castSucc at hs0
          rw [hlast, ha_cast] at hs0
          exact Fin.castSucc_ne_last (a.1 0) hs0.symm
        have hmc : (β σ).1 x₀ ∈ O_fin \ Ob_fin := Finset.mem_sdiff.mpr ⟨hmO, hmOb⟩
        rw [hc_eq, Finset.mem_singleton] at hmc
        exact hmc
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hnot
        obtain ⟨a, ha0⟩ := exists_alt_five_map_zero j
        have hmemH : (altToAltNext 5 a)⁻¹ * σ ∈ H := by
          rw [hH_eq_StabA6]
          change ((altToAltNext 5 a).1⁻¹ * σ.1) 0 = 0
          rw [Equiv.Perm.mul_apply, ← hj]
          have ha_cast : (altToAltNext 5 a).1 (0 : Fin 5).castSucc = j.castSucc := by
            rw [coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc, ha0]
          change (altToAltNext 5 a).1⁻¹ j.castSucc = (0 : Fin 5).castSucc
          rw [← ha_cast, Equiv.Perm.inv_def]
          exact (altToAltNext 5 a).1.symm_apply_apply _
        have hsm : ((altToAltNext 5 a)⁻¹ * σ) • x₀ = x₀ := hmemH
        rw [mul_smul] at hsm
        have h1 := congrArg ((altToAltNext 5 a) • ·) hsm
        rw [smul_inv_smul, hsmul_alt, ha0] at h1
        rw [← hj, Fin.lastCases_castSucc]
        exact h1
    have hσ_cast : ∀ (σ : alternatingGroup (Fin 6)) (i : Fin 5),
        (β σ).1 (ι (i, b₀)) = (σ.1 i.castSucc).lastCases c (fun j ↦ ι (j, b₀)) := by
      intro σ i
      obtain ⟨a, ha0⟩ := exists_alt_five_map_zero i
      have h1 : ι (i, b₀) = (altToAltNext 5 a) • x₀ := by rw [hsmul_alt, ha0]
      change σ • ι (i, b₀) = _
      rw [h1, ← mul_smul]
      change (β (σ * altToAltNext 5 a)).1 x₀ = _
      rw [hσ_zero (σ * altToAltNext 5 a), Subgroup.coe_mul, Equiv.Perm.mul_apply]
      have ha_cast : (altToAltNext 5 a).1 0 = i.castSucc := by
        change (altToAltNext 5 a).1 (0 : Fin 5).castSucc = i.castSucc
        rw [coe_altToAltNext, FreeGroup.permCastSuccHom_castSucc, ha0]
      rw [ha_cast]
    let f : Fin 6 → Fin 17 := Fin.lastCases c (fun j ↦ ι (j, b₀))
    have hf_inj : Function.Injective f := by
      intro a b hab
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · rfl
      · dsimp only [f] at hab
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab (hc_ne _)
      · dsimp only [f] at hab
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab.symm (hc_ne _)
      · dsimp only [f] at hab
        simp only [Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (Prod.mk.inj (ι.injective hab)).1
    have hf_mem : ∀ k : Fin 6, f k ∈ O_fin := fun k ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcO⟩
      · exact hOb_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [f]⟩)
    have himg_eq : Finset.univ.image f = O_fin :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ ↦ hf_mem k)
        (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hO_fin_card])
    have hσ_last : ∀ σ : alternatingGroup (Fin 6),
        (β σ).1 c = (σ.1 (Fin.last 5)).lastCases c (fun j ↦ ι (j, b₀)) := fun σ ↦ by
      have hc_img : (β σ).1 c ∈ Finset.univ.image f := by
        rw [himg_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨g, rfl⟩ := hcO
        exact ⟨σ * g, mul_smul _ _ _⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc_img
      suffices hk_eq : k = σ.1 (Fin.last 5) by rw [← hk, hk_eq]
      by_contra hkne
      obtain ⟨m, hm⟩ := σ.1.surjective k
      have hm_ne : m ≠ Fin.last 5 := fun hml ↦ hkne (hm ▸ congrArg σ.1 hml)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hm_ne
      have h1 : (β σ).1 (f i.castSucc) = f k := by
        dsimp only [f]
        rw [Fin.lastCases_castSucc, hσ_cast σ i, hi, hm]
      have h2 := (β σ).1.injective (h1.trans hk)
      exact hc_ne i (by simpa [f] using h2.symm)
    exact ⟨c, hcO, hc_ne, hσ_cast, hσ_last⟩
  obtain ⟨c₁, hc₁O, hc₁_ne, hc₁_cast, hc₁_last⟩ := horb_data true
  obtain ⟨c₂, hc₂O, hc₂_ne, hc₂_cast, hc₂_last⟩ := horb_data false
  have hO_disj :
      Disjoint (MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, true)))
        (MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, false))) := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have heq : MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, true)) =
        MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, false)) :=
      MulAction.orbit_eq_iff.mpr (by
        obtain ⟨g₁, hg₁⟩ := hw₁
        obtain ⟨g₂, hg₂⟩ := hw₂
        dsimp only at hg₁ hg₂
        exact ⟨g₁⁻¹ * g₂, by dsimp only; rw [mul_smul, hg₂, ← hg₁, inv_smul_smul]⟩)
    let f10 : Fin 5 × Bool → MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, true)) := fun p ↦
      ⟨ι p, by
        obtain ⟨σ, hσ⟩ := exists_alt_five_map_zero p.1
        cases hp : p.2
        · rw [heq]
          exact ⟨altToAltNext 5 σ, by
            dsimp only; rw [hsmul_alt, hσ]; exact congrArg ι (Prod.ext rfl hp.symm)⟩
        · exact ⟨altToAltNext 5 σ, by
            dsimp only; rw [hsmul_alt, hσ]; exact congrArg ι (Prod.ext rfl hp.symm)⟩⟩
    have hf10_inj : Function.Injective f10 := fun p₁ p₂ h ↦
      ι.injective (congrArg (fun u : _ ↦ u.1) h)
    have hle10 := Nat.card_le_card_of_injective f10 hf10_inj
    have h10 : Nat.card (Fin 5 × Bool) = 10 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [h10, orb_card_six_of_signed_orbit hι_alt true] at hle10
    omega
  have hc12_ne : c₁ ≠ c₂ := fun heq ↦
    Set.disjoint_left.mp hO_disj hc₁O (heq ▸ hc₂O)
  have hc₁_not_range : c₁ ∉ Set.range ι := by
    rintro ⟨⟨i, b⟩, hib⟩
    cases b
    · have him : ι (i, false) ∈
          MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, false)) := by
        obtain ⟨σ, hσ⟩ := exists_alt_five_map_zero i
        exact ⟨altToAltNext 5 σ, by dsimp only; rw [hsmul_alt, hσ]⟩
      exact Set.disjoint_left.mp hO_disj hc₁O (hib ▸ him)
    · exact hc₁_ne i hib.symm
  have hc₂_not_range : c₂ ∉ Set.range ι := by
    rintro ⟨⟨i, b⟩, hib⟩
    cases b
    · exact hc₂_ne i hib.symm
    · have him : ι (i, true) ∈
          MulAction.orbit (alternatingGroup (Fin 6)) (ι (0, true)) := by
        obtain ⟨σ, hσ⟩ := exists_alt_five_map_zero i
        exact ⟨altToAltNext 5 σ, by dsimp only; rw [hsmul_alt, hσ]⟩
      exact Set.disjoint_left.mp hO_disj (hib ▸ him) hc₂O
  refine ⟨ι, c₁, c₂, hc12_ne, hc₁_not_range, hc₂_not_range, ?_, ?_, hι_flip, hι_out⟩
  · intro σ i b
    cases b
    · exact hc₂_cast σ i
    · exact hc₁_cast σ i
  · intro σ b
    cases b
    · exact hc₂_last σ
    · exact hc₁_last σ

end Papers.arxiv_2108_13152
