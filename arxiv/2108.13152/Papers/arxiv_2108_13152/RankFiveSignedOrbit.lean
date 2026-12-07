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

public import Papers.arxiv_2108_13152.RankFiveOrbits

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Signed $10$-Orbit Parameterization for Rank-$5$ Alternating Representations

This module establishes the signed $10$-orbit parameterization for any nontrivial homomorphism
$\psi : \mathrm{SAut}(F_5) \to A_{17}$ in Reemon Spector, *"On the Smallest Non-trivial Action of
$\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`), proved under standard Lean axioms:

- **Subgroup of order $12$ in $A_5$**: every subgroup $K \le A_5$ of cardinality $12$ fixes a
  point of $\mathrm{Fin}\,5$.
- **Stabilizer identification on $10$-element $D_5'$-orbits**: after $A_5$-conjugation so that
  $\pi(\mathrm{Stab}_{D_5'}(y_0)) = \mathrm{Stab}_{A_5}(0)$, $A_4$-module irreducibility and
  order-$3$ elements force $\mathrm{Stab}_{D_5'}(y_0)$ to be
  $\{g \in D_5' \mid \pi(g)(0) = 0 \wedge \varepsilon_0(g) = \mathrm{true}\}$.
- **Equivariant signed-orbit embedding**: $\psi$ admits an injection
  $\iota : \mathrm{Fin}\,5 \times \mathrm{Bool} \hookrightarrow \mathrm{Fin}\,17$ equivariant under
  $A_5$ and `flipPair`, whose $7$-point complement is fixed pointwise by every `flipPair`.

## Main declarations

- `Papers.arxiv_2108_13152.exists_signed_orbit_embedding_of_ne_one`

## Source correspondence

- `main.tex`: Theorem 3.10 (``, lines 223–238),
  phase $(\mathrm{P}_2)$ classifying $10$-element signed $D_5'$-orbits inside $A_{17}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13152

/-! ### Signed $10$-Orbit Identification -/

private lemma card_stab_pair_zero_one_alt_five :
    (Finset.univ.filter fun σ : alternatingGroup (Fin 5) ↦
      ({σ.1 0, σ.1 1} : Finset (Fin 5)) = {0, 1}).card = 6 := by
  decide

private lemma card_stab_zero_alt_five :
    (Finset.univ.filter fun σ : alternatingGroup (Fin 5) ↦ σ.1 0 = 0).card = 12 := by
  decide

private lemma card_bool4_zero_true :
    (Finset.univ.filter fun b : Fin 4 → Bool ↦ b 0 = true).card = 8 := by
  decide

private lemma stab_zero_cube_or_mul_cube :
    ∀ σ : alternatingGroup (Fin 5), σ.1 0 = 0 →
      σ ^ 3 = 1 ∨
        ((⟨Equiv.swap 1 2 * Equiv.swap 2 3,
          Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : alternatingGroup (Fin 5)) * σ) ^ 3 =
          1 := by
  decide

private lemma flip_zero_mul_v12_cases :
    ∀ b : Fin 4 → Bool, b 0 = false →
      mulBool4 b (actBool4 (Equiv.swap 1 2 * Equiv.swap 3 4) b) = ![true, false, false, true] ∨
      mulBool4 b (actBool4 (Equiv.swap 1 2 * Equiv.swap 3 4) b) = ![true, true, true, false] := by
  decide

private def spanFixZeroSign (d : Fin 3 → Bool) : Fin 4 → Bool :=
  let g12 := if d 0 then ![true, false, false, true] else fun _ ↦ true
  let g13 := if d 1 then ![true, false, true, false] else fun _ ↦ true
  let g14 := if d 2 then ![true, false, true, true] else fun _ ↦ true
  mulBool4 g12 (mulBool4 g13 g14)

private lemma spanFixZeroSign_surj :
    ∀ b : Fin 4 → Bool, b 0 = true →
      ∃ d : Fin 3 → Bool, spanFixZeroSign d = b := by
  decide

private lemma exists_fixed_point_of_card_twelve_alt_five
    {K : Subgroup (alternatingGroup (Fin 5))} (hK : Nat.card K = 12) :
    ∃ r₀ : Fin 5, ∀ σ ∈ K, σ.1 r₀ = r₀ := by
  classical
  have hfinA : Finite (alternatingGroup (Fin 5)) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_alt_five]; omega)
  let _ : MulAction K (Fin 5) :=
    MulAction.compHom (Fin 5) ((alternatingGroup (Fin 5)).subtype.comp K.subtype)
  let O₀ := MulAction.orbit K (0 : Fin 5)
  let S₀ := MulAction.stabilizer K (0 : Fin 5)
  have horb_idx : Nat.card O₀ = S₀.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K (0 : Fin 5))
  have hmul : S₀.index * Nat.card S₀ = 12 := (Subgroup.index_mul_card S₀).trans hK
  let B₀ : Finset (Fin 5) := Finset.univ.filter (· ∈ O₀)
  have hB₀_card : B₀.card = S₀.index := by
    have hc : Nat.card B₀ = Nat.card O₀ :=
      Nat.card_congr
        { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
          invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, horb_idx] at hc
    exact hc
  have hB₀_le : S₀.index ≤ 5 := by
    rw [← hB₀_card]
    exact (Finset.card_le_univ B₀).trans (by simp)
  have hB₀_pos : 1 ≤ S₀.index := by
    by_contra h0; push Not at h0
    have hz : S₀.index = 0 := by omega
    rw [hz, zero_mul] at hmul; omega
  have hB₀_inv : ∀ σ ∈ K, ∀ i : Fin 5, σ.1 i ∈ B₀ ↔ i ∈ B₀ := by
    intro σ hσ i
    simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      dsimp only at hk
      refine ⟨(⟨σ, hσ⟩ : K)⁻¹ * k, ?_⟩
      dsimp only
      rw [mul_smul, hk]
      exact inv_smul_smul (⟨σ, hσ⟩ : K) i
    · rintro ⟨k, rfl⟩
      exact ⟨⟨σ, hσ⟩ * k, mul_smul _ _ _⟩
  have hcases : S₀.index = 1 ∨ S₀.index = 4 ∨ S₀.index = 2 ∨ S₀.index = 3 := by
    interval_cases S₀.index
    · left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · right; left; rfl
    · exfalso; omega
  rcases hcases with h1 | h4 | h23
  · refine ⟨0, fun σ hσ ↦ ?_⟩
    have htop : S₀ = ⊤ := Subgroup.index_eq_one.mp h1
    have hm : (⟨σ, hσ⟩ : K) ∈ S₀ := htop ▸ Subgroup.mem_top _
    exact hm
  · have hcompl_card : B₀ᶜ.card = 1 := by
      have hadd := Finset.card_add_card_compl B₀
      rw [hB₀_card, h4, Fintype.card_fin] at hadd
      omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcompl_card
    refine ⟨r₀, fun σ hσ ↦ ?_⟩
    have hr₀_mem : r₀ ∈ B₀ᶜ := hr₀ ▸ Finset.mem_singleton_self r₀
    have himg_mem : σ.1 r₀ ∈ B₀ᶜ := by
      rw [Finset.mem_compl] at hr₀_mem ⊢
      exact mt (hB₀_inv σ hσ r₀).mp hr₀_mem
    rw [hr₀, Finset.mem_singleton] at himg_mem
    exact himg_mem
  · exfalso
    have hex_pair : ∃ B : Finset (Fin 5), B.card = 2 ∧ ∀ σ ∈ K, B.image σ.1 = B := by
      rcases h23 with h2 | h3
      · refine ⟨B₀, hB₀_card.trans h2, fun σ hσ ↦ ?_⟩
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact (hB₀_inv σ hσ y).mpr hy
        · intro hx
          exact ⟨σ.1⁻¹ x, (hB₀_inv σ⁻¹ (K.inv_mem hσ) x).mpr hx, σ.1.apply_symm_apply x⟩
      · refine ⟨B₀ᶜ, ?_, fun σ hσ ↦ ?_⟩
        · have hadd := Finset.card_add_card_compl B₀
          rw [hB₀_card, h3, Fintype.card_fin] at hadd; omega
        · ext x
          simp only [Finset.mem_image, Finset.mem_compl]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact mt (hB₀_inv σ hσ y).mp hy
          · intro hx
            exact ⟨σ.1⁻¹ x, mt (hB₀_inv σ⁻¹ (K.inv_mem hσ) x).mp hx, σ.1.apply_symm_apply x⟩
    obtain ⟨B, hB2, hBinv⟩ := hex_pair
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB2
    obtain ⟨τ, ⟨hτa, hτb⟩ | ⟨hτa, hτb⟩⟩ :=
      exists_alt_map_pair_or_swap hab (by decide : (0 : Fin 5) ≠ 1)
    · let f : K → {σ : alternatingGroup (Fin 5) // ({σ.1 0, σ.1 1} : Finset (Fin 5)) = {0, 1}} :=
        fun k ↦ ⟨τ * k.1 * τ⁻¹, by
          have hkB := hBinv k.1 k.2
          have hpair : ({k.1.1 a, k.1.1 b} : Finset (Fin 5)) = {a, b} := by
            simpa [Finset.image_insert, Finset.image_singleton] using hkB
          have hτpair : ({a, b} : Finset (Fin 5)).image τ.1 = {0, 1} := by
            simp [Finset.image_insert, hτa, hτb]
          have hinv0 : τ.1⁻¹ 0 = a := by rw [← hτa]; exact τ.1.symm_apply_apply a
          have hinv1 : τ.1⁻¹ 1 = b := by rw [← hτb]; exact τ.1.symm_apply_apply b
          change ({τ.1 (k.1.1 (τ.1⁻¹ 0)), τ.1 (k.1.1 (τ.1⁻¹ 1))} : Finset (Fin 5)) = {0, 1}
          rw [hinv0, hinv1]
          calc ({τ.1 (k.1.1 a), τ.1 (k.1.1 b)} : Finset (Fin 5))
              = ({k.1.1 a, k.1.1 b} : Finset (Fin 5)).image τ.1 := by simp [Finset.image_insert]
            _ = ({a, b} : Finset (Fin 5)).image τ.1 := by rw [hpair]
            _ = {0, 1} := hτpair⟩
      have hfinj : Function.Injective f := by
        intro k₁ k₂ hf
        apply Subtype.ext
        have hval : τ * k₁.1 * τ⁻¹ = τ * k₂.1 * τ⁻¹ := congrArg Subtype.val hf
        calc k₁.1 = τ⁻¹ * (τ * k₁.1 * τ⁻¹) * τ := by group
          _ = τ⁻¹ * (τ * k₂.1 * τ⁻¹) * τ := by rw [hval]
          _ = k₂.1 := by group
      have hle := Nat.card_le_card_of_injective f hfinj
      have hsub_card :
          Nat.card {σ : alternatingGroup (Fin 5) // ({σ.1 0, σ.1 1} : Finset (Fin 5)) = {0, 1}} =
            6 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact card_stab_pair_zero_one_alt_five
      rw [hK, hsub_card] at hle
      omega
    · let f : K → {σ : alternatingGroup (Fin 5) // ({σ.1 0, σ.1 1} : Finset (Fin 5)) = {0, 1}} :=
        fun k ↦ ⟨τ * k.1 * τ⁻¹, by
          have hkB := hBinv k.1 k.2
          have hpair : ({k.1.1 a, k.1.1 b} : Finset (Fin 5)) = {a, b} := by
            simpa [Finset.image_insert, Finset.image_singleton] using hkB
          have hτpair : ({a, b} : Finset (Fin 5)).image τ.1 = {0, 1} := by
            rw [show ({0, 1} : Finset (Fin 5)) = {1, 0} by ext; simp [or_comm]]
            simp [Finset.image_insert, hτa, hτb]
          have hinv1 : τ.1⁻¹ 1 = a := by rw [← hτa]; exact τ.1.symm_apply_apply a
          have hinv0 : τ.1⁻¹ 0 = b := by rw [← hτb]; exact τ.1.symm_apply_apply b
          change ({τ.1 (k.1.1 (τ.1⁻¹ 0)), τ.1 (k.1.1 (τ.1⁻¹ 1))} : Finset (Fin 5)) = {0, 1}
          rw [hinv0, hinv1, show ({τ.1 (k.1.1 b), τ.1 (k.1.1 a)} : Finset (Fin 5)) =
            {τ.1 (k.1.1 a), τ.1 (k.1.1 b)} by ext; simp [or_comm]]
          calc ({τ.1 (k.1.1 a), τ.1 (k.1.1 b)} : Finset (Fin 5))
              = ({k.1.1 a, k.1.1 b} : Finset (Fin 5)).image τ.1 := by simp [Finset.image_insert]
            _ = ({a, b} : Finset (Fin 5)).image τ.1 := by rw [hpair]
            _ = {0, 1} := hτpair⟩
      have hfinj : Function.Injective f := by
        intro k₁ k₂ hf
        apply Subtype.ext
        have hval : τ * k₁.1 * τ⁻¹ = τ * k₂.1 * τ⁻¹ := congrArg Subtype.val hf
        calc k₁.1 = τ⁻¹ * (τ * k₁.1 * τ⁻¹) * τ := by group
          _ = τ⁻¹ * (τ * k₂.1 * τ⁻¹) * τ := by rw [hval]
          _ = k₂.1 := by group
      have hle := Nat.card_le_card_of_injective f hfinj
      have hsub_card :
          Nat.card {σ : alternatingGroup (Fin 5) // ({σ.1 0, σ.1 1} : Finset (Fin 5)) = {0, 1}} =
            6 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact card_stab_pair_zero_one_alt_five
      rw [hK, hsub_card] at hle
      omega

private def altMapZeroTo : Fin 5 → alternatingGroup (Fin 5)
  | 0 => 1
  | 1 => ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 2 => ⟨Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 3 => ⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 4 => ⟨Equiv.swap 0 4 * Equiv.swap 4 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma altMapZeroTo_apply_zero (i : Fin 5) : (altMapZeroTo i).1 0 = i := by
  fin_cases i <;> decide

/-- Signed $10$-orbit embedding for any nontrivial $\psi : \mathrm{SAut}(F_5) \to A_{17}$: there
exists an injection $\iota : \mathrm{Fin}\,5 \times \mathrm{Bool} \hookrightarrow \mathrm{Fin}\,17$
equivariant under $A_5$ and `flipPair`, such that every point outside $\mathrm{range}\,\iota$ is
fixed by every `flipPair`. -/
theorem exists_signed_orbit_embedding_of_ne_one
    {ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17)} (hψ : ψ ≠ 1) :
    ∃ ι : Fin 5 × Bool ↪ Fin 17,
      (∀ (σ : alternatingGroup (Fin 5)) (i : Fin 5) (b : Bool),
        (ψ (altToEvenSignedPerm 5 σ).1).1 (ι (i, b)) = ι (σ.1 i, b)) ∧
      (∀ {a c : Fin 5} (hac : a ≠ c) (i : Fin 5) (b : Bool),
        (ψ (flipPair hac).1).1 (ι (i, b)) = ι (i, if i = a ∨ i = c then !b else b)) ∧
      (∀ {a c : Fin 5} (hac : a ≠ c) {z : Fin 17},
        z ∉ Set.range ι → (ψ (flipPair hac).1).1 z = z) := by
  classical
  let D := FreeGroup.evenSignedPermSubgroup 5
  have hinj : Function.Injective (ψ.comp D.subtype) := by
    by_contra hninj
    exact hψ (hom_specialAut_five_eq_one_of_not_injective_evenSignedPerm (by omega : 17 < 31)
      ψ hninj)
  let _ : MulAction (FreeGroup.evenSignedPermSubgroup 5) (Fin 17) := evenSignedPermAction ψ
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hf01_ne1 : flipPair h01 ≠ 1 := by
    intro h1
    have hs := congrFun (congrArg evenSignedPermSign h1) 0
    rw [evenSignedPermSign_flipPair, evenSignedPermSign_one] at hs
    revert hs; decide
  have hex_move : ∃ x₀ : Fin 17, (flipPair h01) • x₀ ≠ x₀ := by
    by_contra hall; push Not at hall
    have hα1 : ψ.comp D.subtype (flipPair h01) = 1 :=
      Subtype.ext (Equiv.ext fun z ↦ hall z)
    exact hf01_ne1 (hinj (hα1.trans (map_one _).symm))
  obtain ⟨x₀, hx₀_move⟩ := hex_move
  have hdich := orbit_evenSignedPerm_five_dichotomy (X := Fin 17) (by simp) x₀
  rcases hdich with hfix | ⟨h16, hreg, _⟩ | ⟨h10, hM8, hK12⟩
  · exfalso
    exact hx₀_move (hfix ⟨flipPair h01, flipPair_mem_evenSignSubgroup h01⟩)
  · exfalso
    exact hψ (eq_one_of_orbit_card_sixteen_specialAut_five ψ x₀ h16 hreg)
  · obtain ⟨r₀, hr₀⟩ := exists_fixed_point_of_card_twelve_alt_five hK12
    let τ₀ : alternatingGroup (Fin 5) := (altMapZeroTo r₀)⁻¹
    have hτ₀_r₀ : τ₀.1 r₀ = 0 := by
      change (altMapZeroTo r₀).1⁻¹ r₀ = 0
      nth_rw 2 [← altMapZeroTo_apply_zero r₀]
      exact (altMapZeroTo r₀).1.symm_apply_apply 0
    let y₀ : Fin 17 := altToEvenSignedPerm 5 τ₀ • x₀
    let H₀ := MulAction.stabilizer D y₀
    let K₀ := H₀.map (evenSignedPermProj 5)
    let M₀ := H₀.subgroupOf EvenSignFive
    have horb_y₀ : MulAction.orbit D y₀ = MulAction.orbit D x₀ :=
      MulAction.orbit_eq_iff.mpr ⟨altToEvenSignedPerm 5 τ₀, rfl⟩
    have hy₀_move : ∃ e : EvenSignFive, e.1 • y₀ ≠ y₀ := by
      let e' : EvenSignFive := conjEvenSignFive τ₀ ⟨flipPair h01, flipPair_mem_evenSignSubgroup h01⟩
      refine ⟨e', fun hfix_y ↦ hx₀_move ?_⟩
      have heq : e'.1 * altToEvenSignedPerm 5 τ₀ =
          altToEvenSignedPerm 5 τ₀ * flipPair h01 := by
        change altToEvenSignedPerm 5 τ₀ * flipPair h01 * (altToEvenSignedPerm 5 τ₀)⁻¹ *
          altToEvenSignedPerm 5 τ₀ = _
        group
      have h1 : altToEvenSignedPerm 5 τ₀ • (flipPair h01 • x₀) = altToEvenSignedPerm 5 τ₀ • x₀ := by
        rw [← mul_smul, ← heq, mul_smul]
        exact hfix_y
      exact (MulAction.bijective (altToEvenSignedPerm 5 τ₀)).1 h1
    obtain ⟨h10_y, hM₀8, hK₀12⟩ :
        Nat.card (MulAction.orbit D y₀) = 10 ∧ Nat.card M₀ = 8 ∧ Nat.card K₀ = 12 := by
      rcases orbit_evenSignedPerm_five_dichotomy (X := Fin 17) (by simp) y₀ with
        hf | ⟨h16, _, _⟩ | hB
      · exfalso; obtain ⟨e, he⟩ := hy₀_move; exact he (hf e)
      · exfalso; rw [horb_y₀, h10] at h16; omega
      · exact hB
    let StabA5Zero : Subgroup (alternatingGroup (Fin 5)) :=
      { carrier := {σ | σ.1 0 = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b).1 0 = 0
          have ha0 : a.1 0 = 0 := ha
          have hb0 : b.1 0 = 0 := hb
          simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
          rw [hb0, ha0]
        inv_mem' := fun {a} ha ↦ by
          change a.1⁻¹ 0 = 0
          have ha0 : a.1 0 = 0 := ha
          nth_rw 1 [← ha0]
          exact a.1.symm_apply_apply 0 }
    have hStabA5_card : Nat.card StabA5Zero = 12 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      convert card_stab_zero_alt_five
    have hK₀_le : K₀ ≤ StabA5Zero := by
      rintro _ ⟨h, hh, rfl⟩
      have hh' : (altToEvenSignedPerm 5 τ₀)⁻¹ * h * altToEvenSignedPerm 5 τ₀ ∈
          MulAction.stabilizer D x₀ := by
        change ((altToEvenSignedPerm 5 τ₀)⁻¹ * h * altToEvenSignedPerm 5 τ₀) • x₀ = x₀
        rw [mul_smul, mul_smul]
        have hh_y : h • y₀ = y₀ := hh
        change h • (altToEvenSignedPerm 5 τ₀ • x₀) = altToEvenSignedPerm 5 τ₀ • x₀ at hh_y
        rw [hh_y, inv_smul_smul]
      have hproj_mem : τ₀⁻¹ * evenSignedPermProj 5 h * τ₀ ∈
          (MulAction.stabilizer D x₀).map (evenSignedPermProj 5) := by
        refine ⟨_, hh', ?_⟩
        rw [map_mul, map_mul, map_inv, evenSignedPermProj_altToEvenSignedPerm]
      have hfix_r₀ := hr₀ _ hproj_mem
      change τ₀.1⁻¹ ((evenSignedPermProj 5 h).1 (τ₀.1 r₀)) = r₀ at hfix_r₀
      rw [hτ₀_r₀] at hfix_r₀
      have h1 := congrArg τ₀.1 hfix_r₀
      change (evenSignedPermProj 5 h).1 0 = 0
      simpa [hτ₀_r₀] using h1
    have hK₀_eq : K₀ = StabA5Zero := by
      have : Finite StabA5Zero := Nat.finite_of_card_ne_zero (by rw [hStabA5_card]; omega)
      exact Subgroup.eq_of_le_of_card_ge hK₀_le (by rw [hK₀12, hStabA5_card])
    have hK₀_inv_M₀ : ∀ σ ∈ StabA5Zero, ∀ e ∈ M₀, conjEvenSignFive σ e ∈ M₀ := by
      intro σ hσ e heM
      have hσK : σ ∈ K₀ := hK₀_eq ▸ hσ
      obtain ⟨h, hhH, rfl⟩ := hσK
      change altToEvenSignedPerm 5 (evenSignedPermProj 5 h) * e.1 *
        (altToEvenSignedPerm 5 (evenSignedPermProj 5 h))⁻¹ ∈ H₀
      let c : D := h⁻¹ * altToEvenSignedPerm 5 (evenSignedPermProj 5 h)
      have hcE : c.1 ∈ FreeGroup.evenSignSubgroup 5 := by
        rw [← evenSignedPermProj_eq_one_iff, map_mul, map_inv,
          evenSignedPermProj_altToEvenSignedPerm, inv_mul_cancel]
      have halt : altToEvenSignedPerm 5 (evenSignedPermProj 5 h) = h * c := by simp [c]
      have hcomm : c * e.1 * c⁻¹ = e.1 := by
        rw [(evenSignSubgroup_comm hcE e.2).eq, mul_inv_cancel_right]
      rw [halt, mul_inv_rev, show h * c * e.1 * (c⁻¹ * h⁻¹) = h * (c * e.1 * c⁻¹) * h⁻¹ by group,
        hcomm]
      exact H₀.mul_mem (H₀.mul_mem hhH heM) (H₀.inv_mem hhH)
    have hM₀_sign0 : ∀ e ∈ M₀, evenSignedPermSign e.1 0 = true := by
      intro e₀ he₀
      by_contra hfalse
      have hb0 : toBool4 e₀ 0 = false := Bool.eq_false_iff.mpr hfalse
      let v₁₂ : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let v₁₃ : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 1 3 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let c₂₃₄ : alternatingGroup (Fin 5) :=
        ⟨perm234, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      have hv12_mem : v₁₂ ∈ StabA5Zero := by change v₁₂.1 0 = 0; decide
      have hv13_mem : v₁₃ ∈ StabA5Zero := by change v₁₃.1 0 = 0; decide
      have hc234_mem : c₂₃₄ ∈ StabA5Zero := by change c₂₃₄.1 0 = 0; decide
      let b₁ := mulBool4 (toBool4 e₀) (actBool4 v₁₂.1 (toBool4 e₀))
      have hb₁_mem : mkEvenSign5 b₁ ∈ M₀ := by
        rw [mkEvenSign5_mul, mkEvenSign5_toBool4, ← mkEvenSign5_conj_alt, mkEvenSign5_toBool4]
        exact M₀.mul_mem he₀ (hK₀_inv_M₀ v₁₂ hv12_mem e₀ he₀)
      have hg12_mem : mkEvenSign5 ![true, false, false, true] ∈ M₀ := by
        rcases flip_zero_mul_v12_cases (toBool4 e₀) hb0 with h12 | h34
        · rwa [← h12]
        · have hc := hK₀_inv_M₀ v₁₃ hv13_mem _ hb₁_mem
          change b₁ = ![true, true, true, false] at h34
          rw [mkEvenSign5_conj_alt, h34] at hc
          have heq : actBool4 v₁₃.1 ![true, true, true, false] = ![true, false, false, true] := by
            decide
          rwa [heq] at hc
      have hg13_mem : mkEvenSign5 ![true, false, true, false] ∈ M₀ := by
        have hc := hK₀_inv_M₀ c₂₃₄ hc234_mem _ hg12_mem
        rw [mkEvenSign5_conj_alt] at hc
        have heq : actBool4 perm234 ![true, false, false, true] = ![true, false, true, false] := by
          decide
        rwa [heq] at hc
      have hg14_mem : mkEvenSign5 ![true, false, true, true] ∈ M₀ := by
        have hc := hK₀_inv_M₀ c₂₃₄ hc234_mem _ hg13_mem
        rw [mkEvenSign5_conj_alt] at hc
        have heq : actBool4 perm234 ![true, false, true, false] = ![true, false, true, true] := by
          decide
        rwa [heq] at hc
      have hall_fix0 : ∀ b : Fin 4 → Bool, b 0 = true → mkEvenSign5 b ∈ M₀ := by
        intro b hb
        obtain ⟨d, rfl⟩ := spanFixZeroSign_surj b hb
        dsimp only [spanFixZeroSign]
        rw [mkEvenSign5_mul, mkEvenSign5_mul]
        refine M₀.mul_mem ?_ (M₀.mul_mem ?_ ?_)
        · split_ifs
          · exact hg12_mem
          · rw [mkEvenSign5_one]; exact M₀.one_mem
        · split_ifs
          · exact hg13_mem
          · rw [mkEvenSign5_one]; exact M₀.one_mem
        · split_ifs
          · exact hg14_mem
          · rw [mkEvenSign5_one]; exact M₀.one_mem
      have hall_E : ∀ b : Fin 4 → Bool, mkEvenSign5 b ∈ M₀ := by
        intro b
        cases hb : b 0
        · have hprod0 : mulBool4 (toBool4 e₀) b 0 = true := by
            rw [mulBool4_apply, hb0, hb]; rfl
          have hpmem := hall_fix0 _ hprod0
          have heq : b = mulBool4 (toBool4 e₀) (mulBool4 (toBool4 e₀) b) := by
            rw [← mulBool4_assoc, mulBool4_self, mulBool4_true_left]
          rw [heq, mkEvenSign5_mul, mkEvenSign5_toBool4]
          exact M₀.mul_mem he₀ hpmem
        · exact hall_fix0 b hb
      have hM₀_top : M₀ = ⊤ := eq_top_iff.mpr fun e _ ↦ by
        rw [← mkEvenSign5_toBool4 e]; exact hall_E _
      rw [hM₀_top, Nat.card_congr Subgroup.topEquiv.toEquiv, natCard_evenSignFive] at hM₀8
      omega
    have hH₀_iff : ∀ g : D, g ∈ H₀ ↔
        (evenSignedPermProj 5 g).1 0 = 0 ∧ evenSignedPermSign g 0 = true := by
      have hH₀_le : ∀ g ∈ H₀,
          (evenSignedPermProj 5 g).1 0 = 0 ∧ evenSignedPermSign g 0 = true := by
        intro g hg
        have hg0 : (evenSignedPermProj 5 g).1 0 = 0 := by
          have hm : evenSignedPermProj 5 g ∈ StabA5Zero := hK₀_eq ▸ ⟨g, hg, rfl⟩
          exact hm
        have hcube_sign : ∀ u ∈ H₀, (evenSignedPermProj 5 u).1 0 = 0 →
            (evenSignedPermProj 5 u) ^ 3 = 1 → evenSignedPermSign u 0 = true := by
          intro u hu hu0 hucube
          have hu3_E : (u ^ 3).1 ∈ FreeGroup.evenSignSubgroup 5 := by
            rw [← evenSignedPermProj_eq_one_iff, map_pow, hucube]
          have hu3_M : (⟨u ^ 3, hu3_E⟩ : EvenSignFive) ∈ M₀ := H₀.pow_mem hu 3
          have hs3 := hM₀_sign0 _ hu3_M
          change evenSignedPermSign (u ^ 3) 0 = true at hs3
          rw [show u ^ 3 = u * (u * u) by rw [pow_succ', pow_two], evenSignedPermSign_mul,
            evenSignedPermSign_mul,
            show (evenSignedPermProj 5 (u * u)).1 0 = 0 by
              rw [map_mul]; simp [Equiv.Perm.mul_apply, hu0],
            hu0] at hs3
          cases hs : evenSignedPermSign u 0 <;> simp [hs] at hs3 ⊢
        rcases stab_zero_cube_or_mul_cube (evenSignedPermProj 5 g) hg0 with hc | hmc
        · exact ⟨hg0, hcube_sign g hg hg0 hc⟩
        · let c₁₂₃ : alternatingGroup (Fin 5) :=
            ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
          have hc123_K : c₁₂₃ ∈ K₀ := by
            rw [hK₀_eq]; change c₁₂₃.1 0 = 0; decide
          obtain ⟨h, hhH, hhproj⟩ := hc123_K
          have hh0 : (evenSignedPermProj 5 h).1 0 = 0 := by rw [hhproj]; decide
          have hhs : evenSignedPermSign h 0 = true :=
            hcube_sign h hhH hh0 (by rw [hhproj]; decide)
          have hhg0 : (evenSignedPermProj 5 (h * g)).1 0 = 0 := by
            rw [map_mul]; simp [Equiv.Perm.mul_apply, hg0, hh0]
          have hhgs : evenSignedPermSign (h * g) 0 = true :=
            hcube_sign (h * g) (H₀.mul_mem hhH hg) hhg0 (by rwa [map_mul, hhproj])
          rw [evenSignedPermSign_mul, hg0, hhs] at hhgs
          exact ⟨hg0, by simpa using hhgs⟩
      let StabD5Zero : Subgroup D :=
        { carrier := {g | (evenSignedPermProj 5 g).1 0 = 0 ∧ evenSignedPermSign g 0 = true}
          one_mem' := ⟨by rw [map_one]; rfl, evenSignedPermSign_one 0⟩
          mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
            refine ⟨by rw [map_mul]; simp [Equiv.Perm.mul_apply, hg₂.1, hg₁.1], ?_⟩
            rw [evenSignedPermSign_mul, hg₂.1, hg₂.2, hg₁.2]; rfl
          inv_mem' := fun {g} hg ↦ by
            have hp : (evenSignedPermProj 5 g⁻¹).1 0 = 0 := by
              rw [map_inv]; change (evenSignedPermProj 5 g).1⁻¹ 0 = 0
              nth_rw 1 [← hg.1]; exact (evenSignedPermProj 5 g).1.symm_apply_apply 0
            have hm := evenSignedPermSign_mul g g⁻¹ 0
            rw [mul_inv_cancel, evenSignedPermSign_one, hp, hg.2] at hm
            exact ⟨hp, by simpa using hm.symm⟩ }
      have hcard_StabD5 : Nat.card StabD5Zero = 96 := by
        let eqv : StabA5Zero × {b : Fin 4 → Bool // b 0 = true} ≃ StabD5Zero :=
          { toFun := fun ⟨σ, b⟩ ↦ ⟨altToEvenSignedPerm 5 σ.1 * (mkEvenSign5 b.1).1, by
              refine ⟨?_, ?_⟩
              · rw [map_mul, evenSignedPermProj_altToEvenSignedPerm,
                  evenSignedPermProj_mkEvenSign5, mul_one]
                exact σ.2
              · rw [evenSignedPermSign_mul, evenSignedPermProj_mkEvenSign5,
                  evenSignedPermSign_mkEvenSign5, evenSignedPermSign_alt]
                simpa using (extSign_castSucc b.1 0).trans b.2⟩
            invFun := fun g ↦
              ⟨⟨evenSignedPermProj 5 g.1, g.2.1⟩,
                ⟨fun j ↦ evenSignedPermSign g.1 j.castSucc, g.2.2⟩⟩
            left_inv := fun ⟨σ, b⟩ ↦ by
              apply Prod.ext
              · apply Subtype.ext
                dsimp only
                rw [map_mul, evenSignedPermProj_altToEvenSignedPerm,
                  evenSignedPermProj_mkEvenSign5, mul_one]
              · apply Subtype.ext
                ext j
                dsimp only
                rw [evenSignedPermSign_mul, evenSignedPermProj_mkEvenSign5,
                  evenSignedPermSign_mkEvenSign5, evenSignedPermSign_alt]
                simpa using extSign_castSucc b.1 j
            right_inv := fun g ↦ by
              dsimp only
              apply Subtype.ext
              apply evenSignedPerm_ext
              · rw [map_mul, evenSignedPermProj_altToEvenSignedPerm,
                  evenSignedPermProj_mkEvenSign5, mul_one]
              · ext i
                rw [evenSignedPermSign_mul, evenSignedPermProj_mkEvenSign5,
                  evenSignedPermSign_mkEvenSign5, evenSignedPermSign_alt]
                simpa using congrFun (extSign_restrict (evenSignedPermSign g.1)
                  (evenSignedPermSign_even g.1)) i }
        have hcard_b : Nat.card {b : Fin 4 → Bool // b 0 = true} = 8 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          convert card_bool4_zero_true
        rw [← Nat.card_congr eqv, Nat.card_prod, hStabA5_card, hcard_b]
      have hcard_H₀ : Nat.card H₀ = 96 := by
        have hm := (Subgroup.index_mul_card H₀).trans natCard_evenSignedPerm_five
        have hidx10 : H₀.index = 10 := by
          rw [← h10_y, Subgroup.index_eq_card]
          exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D y₀).symm
        rw [hidx10] at hm; omega
      have hfinS : Finite StabD5Zero :=
        Nat.finite_of_card_ne_zero (by rw [hcard_StabD5]; omega)
      have hH₀_eq : H₀ = StabD5Zero :=
        Subgroup.eq_of_le_of_card_ge hH₀_le (by rw [hcard_H₀, hcard_StabD5])
      intro g
      rw [hH₀_eq]
      rfl
    let repD5 : Fin 5 × Bool → D
      | (i, true) => altToEvenSignedPerm 5 (altMapZeroTo i)
      | (i, false) => altToEvenSignedPerm 5 (altMapZeroTo i) * flipPair h01
    have hrep_proj : ∀ p : Fin 5 × Bool, (evenSignedPermProj 5 (repD5 p)).1 0 = p.1 := by
      rintro ⟨i, _ | _⟩
      · simp [repD5, altMapZeroTo_apply_zero]
      · simp [repD5, altMapZeroTo_apply_zero]
    have hrep_sign : ∀ p : Fin 5 × Bool, evenSignedPermSign (repD5 p) 0 = p.2 := by
      rintro ⟨i, _ | _⟩
      · simp [repD5, evenSignedPermSign_mul, evenSignedPermSign_flipPair, evenSignedPermSign_alt]
      · simp [repD5, evenSignedPermSign_alt]
    let ιFun : Fin 5 × Bool → Fin 17 := fun p ↦ repD5 p • y₀
    have hsmul_ι : ∀ (g : D) (i : Fin 5) (b : Bool),
        g • ιFun (i, b) = ιFun ((evenSignedPermProj 5 g).1 i, b == evenSignedPermSign g i) := by
      intro g i b
      let q : Fin 5 × Bool := ((evenSignedPermProj 5 g).1 i, b == evenSignedPermSign g i)
      change g • (repD5 (i, b) • y₀) = repD5 q • y₀
      suffices hmem : (repD5 q)⁻¹ * (g * repD5 (i, b)) ∈ H₀ by
        have hs : ((repD5 q)⁻¹ * (g * repD5 (i, b))) • y₀ = y₀ := hmem
        rw [mul_smul] at hs
        have hs' := congrArg (repD5 q • ·) hs
        simpa [mul_smul] using hs'
      rw [hH₀_iff]
      have hprod_proj : (evenSignedPermProj 5 (g * repD5 (i, b))).1 0 = q.1 := by
        rw [map_mul]
        change (evenSignedPermProj 5 g).1 ((evenSignedPermProj 5 (repD5 (i, b))).1 0) = q.1
        rw [hrep_proj]
      have hprod_sign : evenSignedPermSign (g * repD5 (i, b)) 0 = q.2 := by
        rw [evenSignedPermSign_mul, hrep_proj, hrep_sign]
      have hinv_proj : (evenSignedPermProj 5 (repD5 q)⁻¹).1 q.1 = 0 := by
        rw [map_inv]
        change (evenSignedPermProj 5 (repD5 q)).1⁻¹ q.1 = 0
        nth_rw 1 [← hrep_proj q]
        exact (evenSignedPermProj 5 (repD5 q)).1.symm_apply_apply 0
      have hinv_sign : evenSignedPermSign (repD5 q)⁻¹ q.1 = q.2 := by
        have hm := evenSignedPermSign_mul (repD5 q) (repD5 q)⁻¹ q.1
        rw [mul_inv_cancel, evenSignedPermSign_one, hinv_proj, hrep_sign] at hm
        exact beq_iff_eq.mp hm.symm
      refine ⟨?_, ?_⟩
      · rw [map_mul]
        change (evenSignedPermProj 5 (repD5 q)⁻¹).1
          ((evenSignedPermProj 5 (g * repD5 (i, b))).1 0) = 0
        rw [hprod_proj, hinv_proj]
      · rw [evenSignedPermSign_mul, hprod_proj, hprod_sign, hinv_sign]
        simp
    have hι_inj : Function.Injective ιFun := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      have hmem : (repD5 (i₂, b₂))⁻¹ * repD5 (i₁, b₁) ∈ H₀ := by
        change ((repD5 (i₂, b₂))⁻¹ * repD5 (i₁, b₁)) • y₀ = y₀
        rw [mul_smul]
        change (repD5 (i₂, b₂))⁻¹ • ιFun (i₁, b₁) = y₀
        rw [h]
        exact inv_smul_smul (repD5 (i₂, b₂)) y₀
      obtain ⟨hp, hs⟩ := (hH₀_iff _).mp hmem
      have hi : i₁ = i₂ := by
        rw [map_mul, map_inv] at hp
        change (evenSignedPermProj 5 (repD5 (i₂, b₂))).1⁻¹
          ((evenSignedPermProj 5 (repD5 (i₁, b₁))).1 0) = 0 at hp
        rw [hrep_proj] at hp
        have h1 := congrArg (evenSignedPermProj 5 (repD5 (i₂, b₂))).1 hp
        simpa [hrep_proj] using h1
      subst hi
      have hb : b₁ = b₂ := by
        have hrp : (evenSignedPermProj 5 (repD5 (i₁, b₂))).1 0 = i₁ := hrep_proj (i₁, b₂)
        have hinv_proj : (evenSignedPermProj 5 (repD5 (i₁, b₂))⁻¹).1 i₁ = 0 := by
          rw [map_inv]
          change (evenSignedPermProj 5 (repD5 (i₁, b₂))).1⁻¹ i₁ = 0
          nth_rw 2 [← hrp]
          exact (evenSignedPermProj 5 (repD5 (i₁, b₂))).1.symm_apply_apply 0
        have hinv_sign : evenSignedPermSign (repD5 (i₁, b₂))⁻¹ i₁ = b₂ := by
          have hm := evenSignedPermSign_mul (repD5 (i₁, b₂)) (repD5 (i₁, b₂))⁻¹ i₁
          rw [mul_inv_cancel, evenSignedPermSign_one, hinv_proj, hrep_sign] at hm
          exact beq_iff_eq.mp hm.symm
        rw [evenSignedPermSign_mul, hrep_proj, hrep_sign, hinv_sign] at hs
        exact beq_iff_eq.mp hs
      subst hb; rfl
    let ι : Fin 5 × Bool ↪ Fin 17 := ⟨ιFun, hι_inj⟩
    have hrange_eq : Set.range ι = MulAction.orbit D y₀ := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨repD5 p, rfl⟩
      · rintro ⟨g, rfl⟩
        have hy0_ι : y₀ = ι (0, true) := by
          change y₀ = altToEvenSignedPerm 5 (altMapZeroTo 0) • y₀
          rw [show altMapZeroTo 0 = 1 from rfl, map_one, one_smul]
        rw [hy0_ι]
        exact ⟨_, (hsmul_ι g 0 true).symm⟩
    refine ⟨ι, ?_, ?_, ?_⟩
    · intro σ i b
      have h := hsmul_ι (altToEvenSignedPerm 5 σ) i b
      rw [evenSignedPermProj_altToEvenSignedPerm, evenSignedPermSign_alt] at h
      have hb : (b == true) = b := by cases b <;> rfl
      rw [hb] at h
      exact h
    · intro a c hac i b
      have h := hsmul_ι (flipPair hac) i b
      rw [evenSignedPermProj_flipPair, Subgroup.coe_one, Equiv.Perm.one_apply,
        evenSignedPermSign_flipPair] at h
      have hbool : (b == decide (i ≠ a ∧ i ≠ c)) = (if i = a ∨ i = c then !b else b) := by
        by_cases hia : i = a <;> by_cases hic : i = c <;> cases b <;> simp [hia, hic]
      rw [hbool] at h
      exact h
    · intro a c hac z hz
      have hz_not_orb : z ∉ MulAction.orbit D y₀ := hrange_eq ▸ hz
      have horb_disj : Disjoint (MulAction.orbit D z) (MulAction.orbit D y₀) := by
        rw [Set.disjoint_left]
        intro w hwz hwy
        exact hz_not_orb (MulAction.orbit_eq_iff.mp
          ((MulAction.orbit_eq_iff.mpr hwz).symm.trans (MulAction.orbit_eq_iff.mpr hwy)))
      let Oz_fin : Finset (Fin 17) := Finset.univ.filter (· ∈ MulAction.orbit D z)
      let Oy_fin : Finset (Fin 17) := Finset.univ.filter (· ∈ MulAction.orbit D y₀)
      have hdisj_fin : Disjoint Oz_fin Oy_fin := by
        rw [Finset.disjoint_left]
        intro w hwz hwy
        exact Set.disjoint_left.mp horb_disj (Finset.mem_filter.mp hwz).2
          (Finset.mem_filter.mp hwy).2
      have hOy_card : Oy_fin.card = 10 := by
        have hc : Nat.card Oy_fin = 10 := by
          rw [← h10_y]
          exact Nat.card_congr
            { toFun := fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
              invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
      have hOz_le : Oz_fin.card ≤ 7 := by
        have hunion : (Oz_fin ∪ Oy_fin).card ≤ 17 :=
          (Finset.card_le_univ _).trans (by simp)
        rw [Finset.card_union_of_disjoint hdisj_fin, hOy_card] at hunion
        omega
      have horb_z_le : Nat.card (MulAction.orbit D z) ≤ 7 := by
        have hc : Nat.card (MulAction.orbit D z) = Oz_fin.card := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            { toFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
              invFun := fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        omega
      rcases orbit_evenSignedPerm_five_dichotomy (X := Fin 17) (by simp) z with
        hf | ⟨h16, _, _⟩ | ⟨h10', _, _⟩
      · exact hf ⟨flipPair hac, flipPair_mem_evenSignSubgroup hac⟩
      · change Nat.card (MulAction.orbit D z) = 16 at h16; omega
      · change Nat.card (MulAction.orbit D z) = 10 at h10'; omega

end Papers.arxiv_2108_13152
