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
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group

/-!
# Irreducibility of $E_5$ and Monomorphism Criterion for $\mathrm{SAut}(F_5)$ into $A_m$

This module formalizes Lemma 3.9 (``, `main.tex:210-221`) of Reemon Spector,
*"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`), together with the $A_5$-conjugation irreducibility of the even-sign
subgroup $E_5 = (\mathbb{Z}/2\mathbb{Z})^4 \le D_5'$, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_13152.flipPair`: the even-sign involution
  $\varepsilon_a \varepsilon_b \in E_n \le D_n'$ for $a \ne b$.
- `Papers.arxiv_2108_13152.evenSign_le_of_alt_conj_invariant_five`: any nontrivial subgroup of
  $E_5 \le D_5'$ invariant under conjugation by $A_5$ equals all of $E_5$.
- `Papers.arxiv_2108_13152.evenSign_le_normal_of_nontrivial_five`: every nontrivial normal
  subgroup of $D_5'$ contains $E_5$.
- `Papers.arxiv_2108_13152.hom_specialAut_five_eq_one_of_not_injective_evenSignedPerm`,
  `Papers.arxiv_2108_13152.hom_specialAut_five_eq_one_of_not_injective_altNext`,
  `Papers.arxiv_2108_13152.hom_specialAut_five_eq_one_of_not_injective`: Lemma 3.9 ($m < 31$).

## Source correspondence

- `main.tex`: Lemma 3.9 (``, lines 210–221).

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Pair Sign-Flip Generators and $A_5$-Irreducibility of $E_5$ -/

/-- Pair of basis sign flips $\varepsilon_a \varepsilon_b$ viewed as an element of $D_n'$. -/
@[expose] noncomputable def flipPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    FreeGroup.evenSignedPermSubgroup n :=
  let ε : Fin n → Bool := fun k ↦ decide (k ≠ a ∧ k ≠ b)
  have hε : Even (Finset.univ.filter fun k : Fin n ↦ ε k = false).card := by
    have hset : (Finset.univ.filter fun k : Fin n ↦ ε k = false) = {a, b} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_false_iff_not, not_and_or, not_ne_iff, ε]
    rw [hset, Finset.card_pair hab]
    exact ⟨1, rfl⟩
  have hmem : FreeGroup.signedPermAut (Equiv.refl (Fin n)) ε ∈ FreeGroup.specialAut n := by
    rw [FreeGroup.signedPermAut_mem_specialAut_iff_even]
    exact iff_of_true (Subgroup.one_mem _) hε
  ⟨⟨FreeGroup.signedPermAut (Equiv.refl (Fin n)) ε, hmem⟩,
    FreeGroup.mem_evenSignedPermSubgroup_iff.mpr
      ⟨Equiv.refl (Fin n), ε, Subgroup.one_mem _, hε, rfl⟩⟩

/-- Underlying automorphism of `flipPair hab` is `flipAut a * flipAut b`. -/
theorem flipPair_coe_aut {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (flipPair hab).1.1 = FreeGroup.flipAut a * FreeGroup.flipAut b :=
  FreeGroup.mulAut_ext_of fun k ↦ by
    rw [MulAut.mul_apply]
    change FreeGroup.signedPermAut (Equiv.refl (Fin n))
      (fun r ↦ decide (r ≠ a ∧ r ≠ b)) (FreeGroup.of k) = _
    rw [FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hka, hkb]

/-- `flipPair hab` lies in the even-sign subgroup $E_n$. -/
theorem flipPair_mem_evenSignSubgroup {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (flipPair hab).1 ∈ FreeGroup.evenSignSubgroup n := by
  rw [← evenSignedPermProj_eq_one_iff]
  exact evenSignedPermProj_signedPermAut (Subgroup.one_mem _) rfl

@[simp, grind =]
theorem evenSignedPermProj_flipPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    evenSignedPermProj n (flipPair hab) = 1 :=
  evenSignedPermProj_signedPermAut (Subgroup.one_mem _) rfl

@[simp, grind =]
theorem flipPair_mul_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    flipPair hab * flipPair hab = 1 := by
  ext1; ext1
  change (flipPair hab).1.1 * (flipPair hab).1.1 = 1
  rw [flipPair_coe_aut]
  calc FreeGroup.flipAut a * FreeGroup.flipAut b * (FreeGroup.flipAut a * FreeGroup.flipAut b)
      = FreeGroup.flipAut a * (FreeGroup.flipAut b * FreeGroup.flipAut a) *
          FreeGroup.flipAut b := by group
    _ = FreeGroup.flipAut a * (FreeGroup.flipAut a * FreeGroup.flipAut b) *
          FreeGroup.flipAut b := by rw [(FreeGroup.flipAut_comm b a).eq]
    _ = 1 := by
        rw [← mul_assoc (FreeGroup.flipAut a), FreeGroup.flipAut_mul_self, one_mul,
          FreeGroup.flipAut_mul_self]

@[simp, grind =]
theorem flipPair_inv {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (flipPair hab)⁻¹ = flipPair hab :=
  inv_eq_of_mul_eq_one_right (flipPair_mul_self hab)

/-- Conjugating `flipPair hab` by a signed permutation in $D_n'$ permutes the flipped indices. -/
theorem flipPair_conj_by_evenSignedPerm {n : ℕ} (g : FreeGroup.evenSignedPermSubgroup n)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hg : g.1.1 = FreeGroup.signedPermAut σ ε) {a b : Fin n} (hab : a ≠ b) :
    g * flipPair hab * g⁻¹ = flipPair (σ.injective.ne hab) := by
  have hconj_flip : ∀ c : Fin n,
      g.1.1 * FreeGroup.flipAut c * (g.1.1)⁻¹ = FreeGroup.flipAut (σ c) := fun c ↦ by
    refine FreeGroup.mulAut_ext_of fun k ↦ ?_
    rw [MulAut.mul_apply, MulAut.mul_apply]
    have hinv : (g.1.1)⁻¹ =
        FreeGroup.signedPermAut σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) := by
      rw [hg, FreeGroup.signedPermAut_inv_eq]
    by_cases hkc : k = σ c
    · subst hkc
      have h1 : (g.1.1)⁻¹ (FreeGroup.of (σ c)) = FreeGroup.mk [(c, ε c)] := by
        rw [hinv, FreeGroup.signedPermAut_of]
        simp
      rw [h1]
      cases hεc : ε c
      · simp [FreeGroup.mk_singleton_eq, hg, hεc]
      · simp [FreeGroup.mk_singleton_eq, hg, hεc]
    · have hne : σ⁻¹ k ≠ c := fun h ↦ hkc (by rw [← h, Equiv.Perm.inv_def, σ.apply_symm_apply])
      have hflip : FreeGroup.flipAut c ((g.1.1)⁻¹ (FreeGroup.of k)) =
          (g.1.1)⁻¹ (FreeGroup.of k) := by
        rw [hinv, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
        cases ε (σ⁻¹ k)
        · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]
          exact congrArg Inv.inv (FreeGroup.flipAut_of_ne hne)
        · simp only [↓reduceIte]
          exact FreeGroup.flipAut_of_ne hne
      rw [hflip, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply,
        FreeGroup.flipAut_of_ne hkc]
  ext1; ext1
  change g.1.1 * (flipPair hab).1.1 * (g.1.1)⁻¹ = (flipPair (σ.injective.ne hab)).1.1
  rw [flipPair_coe_aut, flipPair_coe_aut]
  calc g.1.1 * (FreeGroup.flipAut a * FreeGroup.flipAut b) * (g.1.1)⁻¹
      = (g.1.1 * FreeGroup.flipAut a * (g.1.1)⁻¹) *
          (g.1.1 * FreeGroup.flipAut b * (g.1.1)⁻¹) := by group
    _ = FreeGroup.flipAut (σ a) * FreeGroup.flipAut (σ b) := by
        rw [hconj_flip a, hconj_flip b]

/-- Any two elements of $D_n'$ lying in the even-sign subgroup $E_n$ commute. -/
theorem evenSignSubgroup_comm {n : ℕ} {x y : FreeGroup.evenSignedPermSubgroup n}
    (hx : x.1 ∈ FreeGroup.evenSignSubgroup n) (hy : y.1 ∈ FreeGroup.evenSignSubgroup n) :
    Commute x y := by
  obtain ⟨ε₁, _, hx_eq⟩ := FreeGroup.mem_evenSignSubgroup_iff.mp hx
  obtain ⟨ε₂, _, hy_eq⟩ := FreeGroup.mem_evenSignSubgroup_iff.mp hy
  rw [commute_iff_eq]
  ext1; ext1
  change x.1.1 * y.1.1 = y.1.1 * x.1.1
  rw [hx_eq, hy_eq, FreeGroup.signedPermAut_mul_signedPermAut,
    FreeGroup.signedPermAut_mul_signedPermAut]
  congr 1
  ext i
  exact Bool.beq_comm

/-- Irreducibility of $E_5$ as an $A_5$-module: any nontrivial subgroup $M \le E_5$ (inside
$D_5'$) invariant under conjugation by $A_5$ equals all of $E_5$. -/
theorem evenSign_le_of_alt_conj_invariant_five
    {M : Subgroup (FreeGroup.evenSignedPermSubgroup 5)}
    (hle : M ≤ (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5))
    (hinv : ∀ (σ : alternatingGroup (Fin 5)) {x : FreeGroup.evenSignedPermSubgroup 5},
      x ∈ M → altToEvenSignedPerm 5 σ * x * (altToEvenSignedPerm 5 σ)⁻¹ ∈ M)
    (hnt : ∃ x ∈ M, x ≠ 1) :
    M = (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5) := by
  refine le_antisymm hle ?_
  have hex_flip : ∃ (a b : Fin 5) (hab : a ≠ b), flipPair hab ∈ M := by
    obtain ⟨y, hyM, hy1⟩ := hnt
    have hy_even : y.1 ∈ FreeGroup.evenSignSubgroup 5 := hle hyM
    obtain ⟨ε, hε_even, hy_eq⟩ := FreeGroup.mem_evenSignSubgroup_iff.mp hy_even
    let S : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ ε i = false
    have hS_ne : S.Nonempty := by
      by_contra hsempty
      rw [Finset.not_nonempty_iff_eq_empty] at hsempty
      have hε_true : ε = fun _ ↦ true := funext fun i ↦ by
        by_contra h
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_false_iff.mpr h⟩
        rw [hsempty] at hi
        exact Finset.notMem_empty i hi
      apply hy1
      ext1; ext1
      change y.1.1 = 1
      rw [hy_eq, hε_true, FreeGroup.signedPermAut_refl]; rfl
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    have hS_le : S.card ≤ 5 := (Finset.card_le_univ S).trans (by simp)
    have hS_cases : S.card = 2 ∨ S.card = 4 := by
      obtain ⟨t, ht⟩ := hε_even
      have hst : S.card = t + t := ht
      omega
    rcases hS_cases with h2 | h4
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
      refine ⟨a, b, hab, ?_⟩
      have hyf : y = flipPair hab := by
        ext1; ext1
        refine FreeGroup.mulAut_ext_of fun k ↦ ?_
        rw [hy_eq, flipPair_coe_aut, MulAut.mul_apply, FreeGroup.signedPermAut_of,
          FreeGroup.mk_singleton_eq]
        have hkf : ε k = false ↔ k = a ∨ k = b := by
          have hkS : k ∈ S ↔ k = a ∨ k = b := by rw [hSab]; simp
          simpa [S] using hkS
        by_cases hka : k = a
        · subst hka
          have hεk : ε k = false := hkf.mpr (Or.inl rfl)
          simp [hεk, hab]
        · by_cases hkb : k = b
          · subst hkb
            have hεk : ε k = false := hkf.mpr (Or.inr rfl)
            simp [hεk, hka]
          · have hεk : ε k = true := by
              cases hεv : ε k
              · exfalso; rcases hkf.mp hεv with rfl | rfl <;> contradiction
              · rfl
            simp [hεk, hka, hkb]
      exact hyf ▸ hyM
    · have hSc_card : Sᶜ.card = 1 := by
        have hadd := Finset.card_add_card_compl S
        rw [h4, Fintype.card_fin] at hadd
        omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hSc_card
      have hε_iff : ∀ k : Fin 5, ε k = true ↔ k = r := fun k ↦ by
        have hmem : k ∈ Sᶜ ↔ k = r := by rw [hr]; simp
        simpa [S, Finset.mem_compl] using hmem
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have har : a ≠ r := fun h ↦ by
        have hmem : a ∈ Sᶜ := hr ▸ Finset.mem_singleton.mpr h
        exact (Finset.mem_compl.mp hmem) haS
      have hbr : b ≠ r := fun h ↦ by
        have hmem : b ∈ Sᶜ := hr ▸ Finset.mem_singleton.mpr h
        exact (Finset.mem_compl.mp hmem) hbS
      let τ : Equiv.Perm (Fin 5) := Equiv.swap r a * Equiv.swap a b
      have hτ : τ ∈ alternatingGroup (Fin 5) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap har.symm,
          Equiv.Perm.sign_swap hab]
        norm_num
      let g := altToEvenSignedPerm 5 ⟨τ, hτ⟩
      have hτr : τ r = a := by simp [τ, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm]
      have hyz : y * (g * y * g⁻¹) = flipPair har.symm := by
        ext1; ext1
        refine FreeGroup.mulAut_ext_of fun k ↦ ?_
        change y.1.1 (g.1.1 (y.1.1 ((g⁻¹).1.1 (FreeGroup.of k)))) =
          (flipPair har.symm).1.1 (FreeGroup.of k)
        have hginv : (g⁻¹).1.1 = FreeGroup.permSubgroupHom 5 τ⁻¹ := rfl
        have hg_of : ∀ j : Fin 5, g.1.1 (FreeGroup.of j) = FreeGroup.of (τ j) :=
          fun j ↦ FreeGroup.permSubgroupHom_of 5 τ j
        have hy_of : ∀ j : Fin 5, y.1.1 (FreeGroup.of j) =
            if j = r then FreeGroup.of r else (FreeGroup.of j)⁻¹ := fun j ↦ by
          rw [hy_eq, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
          by_cases hjr : j = r
          · subst hjr; simp [(hε_iff j).mpr rfl]
          · have hεj : ε j = false := Bool.eq_false_iff.mpr fun h ↦ hjr ((hε_iff j).mp h)
            simp [hεj, hjr]
        have hz_of : g.1.1 (y.1.1 ((g⁻¹).1.1 (FreeGroup.of k))) =
            if k = a then FreeGroup.of a else (FreeGroup.of k)⁻¹ := by
          rw [hginv, FreeGroup.permSubgroupHom_of, hy_of (τ⁻¹ k)]
          by_cases hka : k = a
          · subst hka
            have hinvr : τ.symm k = r := by rw [← hτr, τ.symm_apply_apply]
            simp [hinvr, hg_of, hτr]
          · have hne : τ⁻¹ k ≠ r := fun h ↦
              hka (by rw [← hτr, ← h, Equiv.Perm.inv_def, τ.apply_symm_apply])
            simp only [hka, hne, ↓reduceIte, map_inv, hg_of]
            congr 1
            rw [Equiv.Perm.inv_def, τ.apply_symm_apply]
        rw [hz_of, flipPair_coe_aut, MulAut.mul_apply]
        by_cases hkr : k = r
        · subst hkr
          simp only [har.symm, ↓reduceIte, map_inv, hy_of k, FreeGroup.flipAut_of_ne har.symm,
            FreeGroup.flipAut_of_self]
        · by_cases hka : k = a
          · subst hka
            simp only [↓reduceIte, hy_of k, har, FreeGroup.flipAut_of_self, map_inv,
              FreeGroup.flipAut_of_ne har]
          · simp only [hka, ↓reduceIte, map_inv, hy_of k, hkr, inv_inv,
              FreeGroup.flipAut_of_ne hka, FreeGroup.flipAut_of_ne hkr]
      refine ⟨r, a, har.symm, ?_⟩
      rw [← hyz]
      exact M.mul_mem hyM (hinv ⟨τ, hτ⟩ hyM)
  obtain ⟨a₀, b₀, hab₀, hf₀⟩ := hex_flip
  have hall_flips : ∀ {i j : Fin 5} (hij : i ≠ j), flipPair hij ∈ M := by
    intro i j hij
    obtain ⟨σ, ⟨hsi, hsj⟩ | ⟨hsj, hsi⟩⟩ := exists_alt_map_pair_or_swap hab₀ hij
    · have h := hinv σ hf₀
      rw [flipPair_conj_by_evenSignedPerm (altToEvenSignedPerm 5 σ) rfl hab₀] at h
      convert h using 2 <;> [exact hsi.symm; exact hsj.symm]
    · have h := hinv σ hf₀
      rw [flipPair_conj_by_evenSignedPerm (altToEvenSignedPerm 5 σ) rfl hab₀] at h
      have hcomm : flipPair hij = flipPair (σ.1.injective.ne hab₀) := by
        ext1; ext1
        rw [flipPair_coe_aut, flipPair_coe_aut, hsi, hsj, (FreeGroup.flipAut_comm j i).eq]
      exact hcomm ▸ h
  intro y hy
  rw [Subgroup.mem_subgroupOf, FreeGroup.mem_evenSignSubgroup_iff] at hy
  obtain ⟨ε, hε, hy_eq⟩ := hy
  suffices key : ∀ (k : ℕ) (z : FreeGroup.evenSignedPermSubgroup 5) (δ : Fin 5 → Bool),
      (Finset.univ.filter fun i : Fin 5 ↦ δ i = false).card = k →
      Even k → z.1.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 5)) δ → z ∈ M from
    key _ y ε rfl hε hy_eq
  intro k
  induction k using Nat.strongRecOn with | ind k ih =>
  intro z δ hk heven hz
  by_cases hk0 : k = 0
  · subst hk0
    have hδ : δ = fun _ ↦ true := funext fun i ↦ by
      by_contra h
      have hi : i ∈ Finset.univ.filter fun j : Fin 5 ↦ δ j = false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_false_iff.mpr h⟩
      rw [Finset.card_eq_zero.mp hk] at hi
      exact Finset.notMem_empty i hi
    have hz1 : z = 1 := by
      ext1; ext1
      change z.1.1 = 1
      rw [hz, hδ, FreeGroup.signedPermAut_refl]; rfl
    exact hz1 ▸ M.one_mem
  · have hk2 : 2 ≤ k := by obtain ⟨t, rfl⟩ := heven; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by rw [hk]; omega)
    let δ' : Fin 5 → Bool := fun r ↦ if r = i ∨ r = j then true else δ r
    have hcard' : (Finset.univ.filter fun r : Fin 5 ↦ δ' r = false).card = k - 2 := by
      have hset : (Finset.univ.filter fun r : Fin 5 ↦ δ' r = false) =
          ((Finset.univ.filter fun r : Fin 5 ↦ δ r = false).erase i).erase j := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, δ']
        by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj, hij, hij.symm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi, hk]
      omega
    have hmul : (z * flipPair hij).1.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 5)) δ' :=
      FreeGroup.mulAut_ext_of fun r ↦ by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, flipPair_coe_aut, hz,
          MulAut.mul_apply]
        by_cases hri : r = i
        · subst hri
          simp [δ', (Finset.mem_filter.mp hi).2, hij, FreeGroup.mk_singleton_eq]
        · by_cases hrj : r = j
          · subst hrj
            simp [δ', (Finset.mem_filter.mp hj).2, hri, FreeGroup.mk_singleton_eq]
          · simp [δ', hri, hrj, FreeGroup.mk_singleton_eq]
    have heven' : Even (k - 2) := by obtain ⟨t, rfl⟩ := heven; refine ⟨t - 1, by omega⟩
    have hmem := ih (k - 2) (by omega) (z * flipPair hij) δ' hcard' heven' hmul
    rw [show z = (z * flipPair hij) * (flipPair hij)⁻¹ by group]
    exact M.mul_mem hmem (M.inv_mem (hall_flips hij))

/-- Every nontrivial normal subgroup of $D_5'$ contains the even-sign subgroup $E_5$. -/
theorem evenSign_le_normal_of_nontrivial_five
    {N : Subgroup (FreeGroup.evenSignedPermSubgroup 5)} [N.Normal]
    (hnt : ∃ x ∈ N, x ≠ 1) :
    (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5) ≤ N := by
  have hexists_even : ∃ y ∈ N, y ≠ 1 ∧ y.1 ∈ FreeGroup.evenSignSubgroup 5 := by
    obtain ⟨x, hxN, hx1⟩ := hnt
    obtain ⟨σ, ε, hσ, hε, hx_eq⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp x.2
    by_cases hσ1 : σ = 1
    · subst hσ1
      exact ⟨x, hxN, hx1, FreeGroup.mem_evenSignSubgroup_iff.mpr ⟨ε, hε, hx_eq⟩⟩
    · have ha : ∃ a : Fin 5, σ a ≠ a := by
        by_contra hall
        push Not at hall
        exact hσ1 (Equiv.ext hall)
      obtain ⟨a, ha⟩ := ha
      have hb_ex : ∃ b : Fin 5, b ≠ a ∧ b ≠ σ a ∧ b ≠ σ⁻¹ a := by
        have hcard : ({a, σ a, σ⁻¹ a} : Finset (Fin 5)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5))
          {a, σ a, σ⁻¹ a}
        have hinter : (Finset.univ : Finset (Fin 5)) ∩ {a, σ a, σ⁻¹ a} = {a, σ a, σ⁻¹ a} := by
          simp
        rw [hinter, Finset.card_fin] at hsdiff
        obtain ⟨b, hb⟩ := Finset.card_pos.mp
          (by omega : 0 < (Finset.univ \ {a, σ a, σ⁻¹ a} : Finset (Fin 5)).card)
        have hmem := (Finset.mem_sdiff.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact ⟨b, hmem.1, hmem.2.1, hmem.2.2⟩
      obtain ⟨b, hba, hbsa, hbsia⟩ := hb_ex
      have hab : a ≠ b := hba.symm
      let f := flipPair hab
      let y : FreeGroup.evenSignedPermSubgroup 5 := ⁅x, f⁆
      have hyN : y ∈ N := by
        change x * (f * x⁻¹ * f⁻¹) ∈ N
        exact N.mul_mem hxN (‹N.Normal›.conj_mem x⁻¹ (N.inv_mem hxN) f)
      have hy_even : y.1 ∈ FreeGroup.evenSignSubgroup 5 := by
        rw [← evenSignedPermProj_eq_one_iff, map_commutatorElement, evenSignedPermProj_flipPair]
        simp [commutatorElement_def]
      have hy_eq : y.1.1 = FreeGroup.flipAut (σ a) * FreeGroup.flipAut (σ b) *
          (FreeGroup.flipAut a * FreeGroup.flipAut b) := by
        change (x * f * x⁻¹).1.1 * (f⁻¹).1.1 = _
        rw [flipPair_conj_by_evenSignedPerm x hx_eq hab, flipPair_inv, flipPair_coe_aut,
          flipPair_coe_aut]
      have hy_ne : y ≠ 1 := by
        intro hy1
        have hof := DFunLike.congr_fun
          (congrArg (fun z : FreeGroup.evenSignedPermSubgroup 5 ↦ z.1.1) hy1) (FreeGroup.of a)
        rw [hy_eq, Subgroup.coe_one, Subgroup.coe_one, MulAut.one_apply, MulAut.mul_apply,
          MulAut.mul_apply, MulAut.mul_apply] at hof
        have hσba : a ≠ σ b := fun h ↦ hbsia (by rw [h, Equiv.Perm.inv_def, σ.symm_apply_apply])
        rw [FreeGroup.flipAut_of_ne hab, FreeGroup.flipAut_of_self, map_inv,
          FreeGroup.flipAut_of_ne hσba, map_inv, FreeGroup.flipAut_of_ne ha.symm] at hof
        have hexp := congrArg (FreeGroup.expSum a) hof
        simp at hexp
      exact ⟨y, hyN, hy_ne, hy_even⟩
  obtain ⟨y, hyN, hy1, hy_even⟩ := hexists_even
  let E := (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5)
  have hM_eq : N ⊓ E = E :=
    evenSign_le_of_alt_conj_invariant_five inf_le_right
      (fun σ {z} hz ↦ ⟨‹N.Normal›.conj_mem z hz.1 (altToEvenSignedPerm 5 σ), by
        change (altToEvenSignedPerm 5 σ * z * (altToEvenSignedPerm 5 σ)⁻¹).1 ∈
          FreeGroup.evenSignSubgroup 5
        rw [← evenSignedPermProj_eq_one_iff, map_mul, map_mul, map_inv,
          (evenSignedPermProj_eq_one_iff z).mpr hz.2, mul_one, mul_inv_cancel]⟩)
      ⟨y, ⟨hyN, hy_even⟩, hy1⟩
  exact inf_eq_right.mp hM_eq

/-! ### Lemma 3.9: Monomorphism Criterion for $\mathrm{SAut}(F_5)$ into $A_m$ ($m < 31$) -/

/-- If $m < 31$ and the restriction of $\psi : \mathrm{SAut}(F_5) \to A_m$ to $D_5'$ is not
injective, then $\psi$ is trivial. -/
theorem hom_specialAut_five_eq_one_of_not_injective_evenSignedPerm {m : ℕ} (hm : m < 31)
    (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin m))
    (hninj : ¬ Function.Injective (ψ.comp (FreeGroup.evenSignedPermSubgroup 5).subtype)) :
    ψ = 1 := by
  let α := ψ.comp (FreeGroup.evenSignedPermSubgroup 5).subtype
  have hnt : ∃ x ∈ α.ker, x ≠ 1 := by
    by_contra hnone
    push Not at hnone
    exact hninj ((injective_iff_map_eq_one α).mpr fun x hx ↦ hnone x hx)
  have hsub := evenSign_le_normal_of_nontrivial_five hnt
  have hle : FreeGroup.evenSignSubgroup 5 ≤ ψ.ker := fun x hx ↦ by
    have hx' : (⟨x, evenSignSubgroup_le_evenSignedPermSubgroup 5 hx⟩ :
        FreeGroup.evenSignedPermSubgroup 5) ∈
        (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5) := hx
    exact hsub hx'
  obtain ⟨Φ, rfl⟩ := factors_through_toSLModTwo_of_evenSign_le_ker (by omega : 3 ≤ 5) ψ hle
  rw [Matrix.SpecialLinearGroup.hom_modTwo_five_to_alternating_eq_one (by omega : m ≤ 30) Φ,
    MonoidHom.one_comp]

/-- If $m < 31$ and the restriction of $\psi : \mathrm{SAut}(F_5) \to A_m$ to $A_6$ is not
injective, then $\psi$ is trivial. -/
theorem hom_specialAut_five_eq_one_of_not_injective_altNext {m : ℕ} (hm : m < 31)
    (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin m))
    (hninj : ¬ Function.Injective (ψ.comp (FreeGroup.altNextHom 5))) : ψ = 1 := by
  let β := ψ.comp (FreeGroup.altNextHom 5)
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hker : β.ker = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top β.ker with hbot | htop
    · exfalso
      exact hninj ((injective_iff_map_eq_one β).mpr fun x hx ↦ by
        rw [← Subgroup.mem_bot, ← hbot]; exact hx)
    · exact htop
  have hβ1 : β = 1 := MonoidHom.ext fun x ↦
    MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top x)
  have hα_nontriv : ¬ Function.Injective (ψ.comp (FreeGroup.evenSignedPermSubgroup 5).subtype) := by
    intro hinj
    obtain ⟨σ, hσ1⟩ := (nontrivial_iff_exists_ne (1 : alternatingGroup (Fin 5))).mp inferInstance
    have hmap : (ψ.comp (FreeGroup.evenSignedPermSubgroup 5).subtype)
        (altToEvenSignedPerm 5 σ) = 1 := by
      have h := DFunLike.congr_fun (restrict_evenSignedPerm_comp_alt_eq 5 ψ) σ
      dsimp only [MonoidHom.comp_apply] at h ⊢
      rw [h]
      change β (altToAltNext 5 σ) = 1
      rw [hβ1, MonoidHom.one_apply]
    have h1 := hinj (hmap.trans (map_one _).symm)
    exact hσ1 (altToEvenSignedPerm_injective 5 (h1.trans (map_one _).symm))
  exact hom_specialAut_five_eq_one_of_not_injective_evenSignedPerm hm ψ hα_nontriv

/-- If $m < 31$ and a homomorphism $\psi : \mathrm{SAut}(F_5) \to A_m$ fails to be injective on
either $D_5'$ or $A_6$, then $\psi$ is trivial. -/
theorem hom_specialAut_five_eq_one_of_not_injective {m : ℕ} (hm : m < 31)
    (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin m))
    (hninj : ¬ Function.Injective (ψ.comp (FreeGroup.evenSignedPermSubgroup 5).subtype) ∨
      ¬ Function.Injective (ψ.comp (FreeGroup.altNextHom 5))) : ψ = 1 :=
  hninj.elim (hom_specialAut_five_eq_one_of_not_injective_evenSignedPerm hm ψ)
    (hom_specialAut_five_eq_one_of_not_injective_altNext hm ψ)

end Papers.arxiv_2108_13152
