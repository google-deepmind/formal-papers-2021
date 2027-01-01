module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Minimal
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Papers.arxiv_2106_14217.EPPO

/-!
# Symmetric and alternating groups (Theorems 4.2 and 5.1)

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Theorem 4.2
(`symm:cograph`, `main.tex:412–426`) and Theorem 5.1 (`alter:cograph`, `main.tex:494–508`).

Points are numbered from `0`, so the paper's symbols `1, …, 7` become `0, …, 6`.

## Main declarations

- `not_isPCG_perm`: **Theorem 4.2, "only if"**: `S_n` is not a power-cograph group for `n ≥ 6`.
- `not_isPCG_alternatingGroup`: **Theorem 5.1, "only if"**: `A_n` is not a power-cograph group for
  `n ≥ 7`, via the `4`-`6` test with the repaired witness `a = (0 1 2 3)(4 5)`,
  `b = (0 2)(1 3)(4 5 6)`.
- `cyc4_not_mem_alternatingGroup`: the paper's element `a = (1 2 3 4)` is odd, so it does not lie
  in `A_n`.
- `isPCG_alternatingGroup_of_le_five`: `A_n` is a power-cograph group for `n ≤ 5` (from
  `PaperLib`'s `A₅` result).
-/

public section

open Equiv Equiv.Perm

namespace Papers.arxiv_2106_14217

section Embedding

variable {m n : ℕ}

/-- The embedding `Perm (Fin m) →* Perm (Fin n)` for `m ≤ n`, fixing the points `≥ m`. -/
noncomputable def permEmb (h : m ≤ n) : Perm (Fin m) →* Perm (Fin n) :=
  extendDomainHom (Equiv.ofInjective _ (Fin.castLE_injective h))

theorem permEmb_injective (h : m ≤ n) : Function.Injective (permEmb h) :=
  extendDomainHom_injective _

theorem sign_permEmb (h : m ≤ n) (e : Perm (Fin m)) : sign (permEmb h e) = sign e := by
  rw [permEmb, extendDomainHom_apply]
  exact sign_extendDomain e _

/-- The embedding `A_m →* A_n` for `m ≤ n`. -/
noncomputable def altEmb (h : m ≤ n) : alternatingGroup (Fin m) →* alternatingGroup (Fin n) :=
  ((permEmb h).comp (alternatingGroup (Fin m)).subtype).codRestrict _ fun x ↦ by
    rw [MonoidHom.comp_apply, mem_alternatingGroup, sign_permEmb]
    exact x.2

theorem altEmb_injective (h : m ≤ n) : Function.Injective (altEmb h) := fun _ _ hxy ↦
  Subtype.ext (permEmb_injective h (congrArg Subtype.val hxy))

/-- The power-cograph property passes from `S_n` to `S_m` for `m ≤ n`. -/
theorem IsPCG.perm_of_le (h : m ≤ n) (hn : IsPCG (Perm (Fin n))) : IsPCG (Perm (Fin m)) :=
  IsPCG.of_injective _ (permEmb_injective h) hn

/-- The power-cograph property passes from `A_n` to `A_m` for `m ≤ n`. -/
theorem IsPCG.alternatingGroup_of_le (h : m ≤ n) (hn : IsPCG (alternatingGroup (Fin n))) :
    IsPCG (alternatingGroup (Fin m)) :=
  IsPCG.of_injective _ (altEmb_injective h) hn

end Embedding

/-- `g₆ = (0 1 2)(3 4)`, the element `(p q r)(x y)` of the proof of Theorem 4.2. -/
def g6 : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 3 4

/-- `h₆ = (1 2 5)(3 4)`, the element `(q r z)(x y)` of the proof of Theorem 4.2. -/
def h6 : Perm (Fin 6) := swap 1 2 * swap 2 5 * swap 3 4

theorem orderOf_g6 : orderOf g6 = 2 * 3 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

theorem orderOf_h6 : orderOf h6 = 2 * 3 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- `(g₆, h₆)` is a Theorem 3.1 witness in `S₆` with `p = 2`, `q = r = 3`: the induced path
`(g₆, g₆³ = (3 4) = h₆³, h₆, h₆²)`. -/
theorem isCographWitness_g6_h6 : IsCographWitness g6 h6 2 3 3 := by
  refine isCographWitness_iff.mpr ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, by decide,
    orderOf_g6, orderOf_h6, by decide, fun _ hmem ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h0 : (h6 ^ 2 : Perm (Fin 6)) 0 = 0 := by decide
  have := zpow_apply_eq_self_of_apply_eq_self h0 k
  rw [hk] at this
  revert this
  decide

/-- **Theorem 4.2, "only if" direction.** For `n ≥ 6`, the symmetric group `S_n` is not a
power-cograph group. -/
theorem not_isPCG_perm {n : ℕ} (hn : 6 ≤ n) : ¬IsPCG (Perm (Fin n)) :=
  fun h ↦ isCographWitness_g6_h6.not_isPCG (h.perm_of_le hn)

private theorem cycleType_eq_two_three_of_not_isPrimePow {n : ℕ} (hn : n ≤ 6) {x : Perm (Fin n)}
    (hx1 : x ≠ 1) (hx : ¬IsPrimePow (orderOf x)) (hno6 : 6 ∉ x.cycleType) :
    x.cycleType = {2, 3} := by
  have hnot24 : ¬(∀ m ∈ x.cycleType, m = 2 ∨ m = 4) := by
    intro h24
    have hpow : orderOf x ∣ 2 ^ 2 := by
      rw [← x.lcm_cycleType, Multiset.lcm_dvd]
      intro m hm
      rcases h24 m hm with rfl | rfl <;> decide
    rw [Nat.dvd_prime_pow Nat.prime_two] at hpow
    obtain ⟨k, -, hk⟩ := hpow
    rcases k with _ | k
    · exact hx1 (orderOf_eq_one_iff.mp (by simpa using hk))
    · exact hx (hk ▸ Nat.prime_two.isPrimePow.pow (Nat.succ_ne_zero k))
  have hnot_eq : ∀ p : ℕ, p.Prime → ¬(∀ m ∈ x.cycleType, m = p) := by
    intro p hp hmp
    have hpow : orderOf x ∣ p := by
      rw [← x.lcm_cycleType, Multiset.lcm_dvd]
      intro m hm
      rw [hmp m hm]
    rcases (Nat.dvd_prime hp).mp hpow with h1 | hp'
    · exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hx (hp' ▸ hp.isPrimePow)
  have hsum6 : x.cycleType.sum ≤ 6 := by
    have hle : x.cycleType.sum ≤ Fintype.card (Fin n) := x.sum_cycleType_le
    rw [Fintype.card_fin] at hle
    exact hle.trans hn
  have hmem_le : ∀ m ∈ x.cycleType, 2 ≤ m ∧ m ≤ 6 := fun m hm ↦
    ⟨two_le_of_mem_cycleType hm, (Multiset.le_sum_of_mem hm).trans hsum6⟩
  have hno5 : 5 ∉ x.cycleType := by
    intro h5
    apply hnot_eq 5 (by decide)
    intro m hm
    by_contra hne
    have h2 := two_le_of_mem_cycleType hm
    have hsum : 5 + m ≤ x.cycleType.sum := by
      have h1 : x.cycleType = 5 ::ₘ x.cycleType.erase 5 := (Multiset.cons_erase h5).symm
      have hm' : m ∈ x.cycleType.erase 5 := (Multiset.mem_erase_of_ne hne).mpr hm
      have hle := Multiset.le_sum_of_mem hm'
      rw [h1, Multiset.sum_cons]
      omega
    omega
  have hno4 : 4 ∉ x.cycleType := by
    intro h4
    apply hnot24
    intro m hm
    by_cases hm4 : m = 4
    · exact Or.inr hm4
    · left
      have h2 := two_le_of_mem_cycleType hm
      have hsum : 4 + m ≤ x.cycleType.sum := by
        have h1 : x.cycleType = 4 ::ₘ x.cycleType.erase 4 := (Multiset.cons_erase h4).symm
        have hm' : m ∈ x.cycleType.erase 4 := (Multiset.mem_erase_of_ne hm4).mpr hm
        have hle := Multiset.le_sum_of_mem hm'
        rw [h1, Multiset.sum_cons]
        omega
      omega
  have h23 : ∀ m ∈ x.cycleType, m = 2 ∨ m = 3 := by
    intro m hm
    obtain ⟨hm2, hm6⟩ := hmem_le m hm
    have : m ≠ 4 := fun h ↦ hno4 (h ▸ hm)
    have : m ≠ 5 := fun h ↦ hno5 (h ▸ hm)
    have : m ≠ 6 := fun h ↦ hno6 (h ▸ hm)
    omega
  have h2 : 2 ∈ x.cycleType := by
    by_contra hno2
    exact hnot_eq 3 Nat.prime_three fun m hm ↦ (h23 m hm).resolve_left (fun h ↦ hno2 (h ▸ hm))
  have h3 : 3 ∈ x.cycleType := by
    by_contra hno3
    exact hnot_eq 2 Nat.prime_two fun m hm ↦ (h23 m hm).resolve_right (fun h ↦ hno3 (h ▸ hm))
  have h1 : x.cycleType = 2 ::ₘ x.cycleType.erase 2 := (Multiset.cons_erase h2).symm
  have h3' : 3 ∈ x.cycleType.erase 2 := (Multiset.mem_erase_of_ne (by decide)).mpr h3
  have h2' : x.cycleType.erase 2 = 3 ::ₘ (x.cycleType.erase 2).erase 3 :=
    (Multiset.cons_erase h3').symm
  have hrem : (x.cycleType.erase 2).erase 3 = 0 := by
    by_contra hne0
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hm' : m ∈ x.cycleType := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hm)
    have hm2 := two_le_of_mem_cycleType hm'
    have hsum : 2 + 3 + m ≤ x.cycleType.sum := by
      have hle := Multiset.le_sum_of_mem hm
      rw [h1, h2', Multiset.sum_cons, Multiset.sum_cons]
      omega
    omega
  rw [h1, h2', hrem]
  rfl

private theorem perm5_cycleType_of_orderOf_eq_six {g : Perm (Fin 5)} (hg : orderOf g = 6) :
    g.cycleType = {2, 3} := by
  refine cycleType_eq_two_three_of_not_isPrimePow (by decide) ?_ ?_ ?_
  · intro h1; rw [h1, orderOf_one] at hg; omega
  · rw [hg]; exact not_isPrimePow_mul Nat.prime_two Nat.prime_three (by decide)
  · intro h6
    have hle : 6 ≤ g.cycleType.sum := Multiset.le_sum_of_mem h6
    have hle' : g.cycleType.sum ≤ 5 := by simpa using g.sum_cycleType_le
    omega

private theorem perm5_pow3_cycleType {g : Perm (Fin 5)} (hg : orderOf g = 6) :
    (g ^ 3).cycleType = {2} := by
  have hct := perm5_cycleType_of_orderOf_eq_six hg
  have hsign : sign (g ^ 3) = -1 := by
    rw [map_pow, sign_of_cycleType, hct]; decide
  have hord : orderOf (g ^ 3) = 2 := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [hg]; decide), hg]
  have h2 : ∀ m ∈ (g ^ 3).cycleType, m = 2 := fun m hm ↦ by
    have h2_le := two_le_of_mem_cycleType hm
    have hdvd : m ∣ 2 := by
      have := (g ^ 3).lcm_cycleType ▸ hord
      exact this ▸ Multiset.dvd_lcm hm
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  generalize hc_eq : (g ^ 3).cycleType.card = c
  have hlen : (g ^ 3).cycleType = Multiset.replicate c 2 :=
    Multiset.eq_replicate.mpr ⟨hc_eq, h2⟩
  have hsum : (g ^ 3).cycleType.sum ≤ 5 := by simpa using (g ^ 3).sum_cycleType_le
  rw [hlen, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hcard_le : c ≤ 2 := by linarith
  rw [sign_of_cycleType', hlen, Multiset.map_replicate, Multiset.prod_replicate] at hsign
  have hc : c = 1 := by
    interval_cases h0 : c <;> simp_all
  rw [hlen, hc]
  rfl

private theorem perm5_pow2_cycleType {g : Perm (Fin 5)} (hg : orderOf g = 6) :
    (g ^ 2).cycleType = {3} := by
  have hord : orderOf (g ^ 2) = 3 := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [hg]; decide), hg]
  have h3 : ∀ m ∈ (g ^ 2).cycleType, m = 3 := fun m hm ↦ by
    have h2_le := two_le_of_mem_cycleType hm
    have hdvd : m ∣ 3 := by
      have := (g ^ 2).lcm_cycleType ▸ hord
      exact this ▸ Multiset.dvd_lcm hm
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with rfl | rfl
    · omega
    · rfl
  generalize hc_eq : (g ^ 2).cycleType.card = c
  have hlen : (g ^ 2).cycleType = Multiset.replicate c 3 :=
    Multiset.eq_replicate.mpr ⟨hc_eq, h3⟩
  have hsum : (g ^ 2).cycleType.sum ≤ 5 := by simpa using (g ^ 2).sum_cycleType_le
  rw [hlen, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hne0 : c ≠ 0 := fun h0 ↦ by
    have h0' : (g ^ 2).cycleType = 0 := Multiset.card_eq_zero.mp (hc_eq.trans h0)
    have := (g ^ 2).lcm_cycleType
    rw [h0', Multiset.lcm_zero, hord] at this
    exact absurd this (by decide)
  have hc : c = 1 := by
    have hle1 : c ≤ 1 := by linarith
    omega
  rw [hlen, hc]
  rfl

private theorem commute_pow2_pow3_support_disjoint {g : Perm (Fin 5)} (hg : orderOf g = 6) :
    Disjoint (g ^ 2).support (g ^ 3).support := by
  have hcomm : Commute (g ^ 2) (g ^ 3) := Commute.pow_pow rfl 2 3
  have hc2 : (g ^ 2).support.card = 3 := by
    rw [← sum_cycleType, perm5_pow2_cycleType hg]; decide
  have hc3 : (g ^ 3).support.card = 2 := by
    rw [← sum_cycleType, perm5_pow3_cycleType hg]; decide
  rw [Finset.disjoint_left]
  intro i hi2 hi3
  have him2 : (g ^ 2) i ∈ (g ^ 2).support := by simpa using hi2
  have him3 : (g ^ 3) i ∈ (g ^ 3).support := by simpa using hi3
  have hpres3 : ∀ x ∈ (g ^ 3).support, (g ^ 2) x ∈ (g ^ 3).support := fun x hx ↦ by
    rw [mem_support] at hx ⊢
    intro hfix
    apply hx
    have : (g ^ 2) ((g ^ 3) x) = (g ^ 2) x := by
      rw [← Perm.mul_apply, hcomm.eq, Perm.mul_apply, hfix]
    exact (g ^ 2).injective this
  exfalso
  have h1 : (g ^ 2) i ≠ i := mem_support.mp hi2
  have h2 : (g ^ 2) ((g ^ 2) i) ≠ i := by
    intro heq
    have h6 : (g ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, show 2 * 3 = 6 from rfl, ← hg, pow_orderOf_eq_one]
    have h3i : (g ^ 2) ((g ^ 2) ((g ^ 2) i)) = i := by
      have := congrArg (fun p : Perm (Fin 5) ↦ p i) h6
      simpa [pow_succ, Perm.mul_apply, Perm.one_apply] using this
    rw [heq] at h3i
    exact h1 h3i
  have h3 : (g ^ 2) ((g ^ 2) i) ≠ (g ^ 2) i := fun heq ↦ h1 ((g ^ 2).injective heq)
  have hm2 : (g ^ 2) i ∈ (g ^ 3).support := hpres3 i hi3
  have hm3 : (g ^ 2) ((g ^ 2) i) ∈ (g ^ 3).support := hpres3 _ hm2
  have hcard3 : ({i, (g ^ 2) i, (g ^ 2) ((g ^ 2) i)} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, h3.symm, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, h1.symm, h2.symm, or_self,
        not_false_eq_true]
  have hle : ({i, (g ^ 2) i, (g ^ 2) ((g ^ 2) i)} : Finset (Fin 5)) ⊆ (g ^ 3).support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hle
  omega

private theorem perm5_order6_pow2_eq {g h : Perm (Fin 5)} (hg : orderOf g = 6)
    (hh : orderOf h = 6) (hpow : g ^ 2 = h ^ 2) : g ^ 3 = h ^ 3 := by
  have hdg := commute_pow2_pow3_support_disjoint hg
  have hdh := commute_pow2_pow3_support_disjoint hh
  have hcg : (g ^ 3).support.card = 2 := by rw [← sum_cycleType, perm5_pow3_cycleType hg]; decide
  have hch : (h ^ 3).support.card = 2 := by rw [← sum_cycleType, perm5_pow3_cycleType hh]; decide
  have hcg2 : (g ^ 2).support.card = 3 := by rw [← sum_cycleType, perm5_pow2_cycleType hg]; decide
  have hsupp_eq : (g ^ 3).support = (h ^ 3).support := by
    have h1 : (g ^ 3).support = Finset.univ \ (g ^ 2).support := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdg.symm⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcg2, hcg]
    have h2 : (h ^ 3).support = Finset.univ \ (h ^ 2).support := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdh.symm⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          ← hpow, hcg2, hch]
    rw [h1, h2, hpow]
  -- Two transpositions with the same 2-element support `{a, b}` are equal!
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcg
  refine Equiv.ext fun x ↦ ?_
  by_cases hx : x ∈ (g ^ 3).support
  · have hxh : x ∈ (h ^ 3).support := hsupp_eq ▸ hx
    have hga : (g ^ 3) x ∈ (g ^ 3).support := by simpa using hx
    have hha : (h ^ 3) x ∈ (h ^ 3).support := by simpa using hxh
    have hgne : (g ^ 3) x ≠ x := mem_support.mp hx
    have hhne : (h ^ 3) x ≠ x := mem_support.mp hxh
    rw [hs] at hx hga
    rw [← hsupp_eq, hs] at hha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hga hha
    rcases hx with hxa | hxb
    · rw [hxa] at hgne hhne hga hha
      have hg1 : (g ^ 3) a = b := hga.resolve_left hgne
      have hh1 : (h ^ 3) a = b := hha.resolve_left hhne
      rw [hxa, hg1, hh1]
    · rw [hxb] at hgne hhne hga hha
      have hg1 : (g ^ 3) b = a := hga.resolve_right hgne
      have hh1 : (h ^ 3) b = a := hha.resolve_right hhne
      rw [hxb, hg1, hh1]
  · have hxh : x ∉ (h ^ 3).support := hsupp_eq ▸ hx
    rw [notMem_support] at hx hxh
    exact hx.trans hxh.symm

private theorem perm5_order6_pow3_eq {g h : Perm (Fin 5)} (hg : orderOf g = 6)
    (hh : orderOf h = 6) (hpow : g ^ 3 = h ^ 3) :
    g ^ 2 = h ^ 2 ∨ g ^ 2 = (h ^ 2) ^ 2 := by
  have hdg := commute_pow2_pow3_support_disjoint hg
  have hdh := commute_pow2_pow3_support_disjoint hh
  have hcg : (g ^ 2).support.card = 3 := by rw [← sum_cycleType, perm5_pow2_cycleType hg]; decide
  have hch : (h ^ 2).support.card = 3 := by rw [← sum_cycleType, perm5_pow2_cycleType hh]; decide
  have hcg3 : (g ^ 3).support.card = 2 := by rw [← sum_cycleType, perm5_pow3_cycleType hg]; decide
  have hsupp_eq : (g ^ 2).support = (h ^ 2).support := by
    have h1 : (g ^ 2).support = Finset.univ \ (g ^ 3).support := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdg⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcg3, hcg]
    have h2 : (h ^ 2).support = Finset.univ \ (h ^ 3).support := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdh⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          ← hpow, hcg3, hch]
    rw [h1, h2, hpow]
  -- Pick `a ∈ (g ^ 2).support`. Then `(g ^ 2) a` and `(h ^ 2) a` lie in
  -- `(g ^ 2).support \ {a}` (size 2).
  -- Actually, `(h ^ 2) a` and `(h ^ 2)^2 a` are the two distinct elements of
  -- `(g ^ 2).support \ {a}`!
  -- If `(g ^ 2) a = (h ^ 2) a`, then `g ^ 2 = h ^ 2`.
  -- If `(g ^ 2) a = (h ^ 2)^2 a`, then `g ^ 2 = (h ^ 2)^2`.
  obtain ⟨a, ha⟩ : (g ^ 2).support.Nonempty := Finset.card_pos.mp (by omega)
  have hg3 : (g ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 6 from rfl, ← hg, pow_orderOf_eq_one]
  have hh3 : (h ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 6 from rfl, ← hh, pow_orderOf_eq_one]
  have hga_ne : (g ^ 2) a ≠ a := mem_support.mp ha
  have hha_ne : (h ^ 2) a ≠ a := mem_support.mp (hsupp_eq ▸ ha)
  have hh2a_ne : ((h ^ 2) ^ 2) a ≠ a := by
    intro heq
    have h3a : (h ^ 2) (((h ^ 2) ^ 2) a) = a := by
      have := congrArg (fun p : Perm (Fin 5) ↦ p a) hh3
      simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
    rw [heq] at h3a
    exact hha_ne h3a
  have h12 : (h ^ 2) a ≠ ((h ^ 2) ^ 2) a := by
    intro heq
    have : (h ^ 2) a = (h ^ 2) ((h ^ 2) a) := by simpa [sq, Perm.mul_apply] using heq
    exact hha_ne ((h ^ 2).injective this).symm
  have hmem1 : (h ^ 2) a ∈ (g ^ 2).support := by
    rw [hsupp_eq, mem_support]
    intro heq
    exact hha_ne ((h ^ 2).injective heq)
  have hmem2 : ((h ^ 2) ^ 2) a ∈ (g ^ 2).support := by
    rw [hsupp_eq, mem_support]
    intro heq
    have : (h ^ 2) ((h ^ 2) a) = (h ^ 2) a := by simpa [sq, Perm.mul_apply] using heq
    exact hha_ne ((h ^ 2).injective this)
  have hset : (g ^ 2).support = {a, (h ^ 2) a, ((h ^ 2) ^ 2) a} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmem1
        · rw [Finset.mem_singleton.mp hx]
          exact hmem2
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcg]
      · exact Finset.mem_singleton.not.mpr h12
      · rw [Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨hha_ne.symm, hh2a_ne.symm⟩
  have hga_mem : (g ^ 2) a ∈ (g ^ 2).support := by simpa using ha
  rw [hset] at hga_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hga_mem
  rcases hga_mem.resolve_left hga_ne with heq1 | heq2
  · left
    refine Equiv.ext fun x ↦ ?_
    by_cases hx : x ∈ (g ^ 2).support
    · rw [hset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hg2a_ne : ((g ^ 2) ^ 2) a ≠ a := by
        intro heq
        have h3a : (g ^ 2) (((g ^ 2) ^ 2) a) = a := by
          have := congrArg (fun p : Perm (Fin 5) ↦ p a) hg3
          simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
        rw [heq] at h3a
        exact hga_ne h3a
      have hg2a_ne1 : ((g ^ 2) ^ 2) a ≠ (g ^ 2) a := by
        intro heq
        have : (g ^ 2) ((g ^ 2) a) = (g ^ 2) a := by simpa [sq, Perm.mul_apply] using heq
        exact hga_ne ((g ^ 2).injective this)
      have hg2a_mem : ((g ^ 2) ^ 2) a ∈ (g ^ 2).support := by
        rw [mem_support]
        intro heq
        have : (g ^ 2) ((g ^ 2) a) = (g ^ 2) a := by simpa [sq, Perm.mul_apply] using heq
        exact hga_ne ((g ^ 2).injective this)
      rw [hset] at hg2a_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg2a_mem
      have hg2a_eq : ((g ^ 2) ^ 2) a = ((h ^ 2) ^ 2) a :=
        ((hg2a_mem.resolve_left hg2a_ne).resolve_left (heq1 ▸ hg2a_ne1))
      rcases hx with rfl | rfl | rfl
      · exact heq1
      · calc (g ^ 2) ((h ^ 2) a) = (g ^ 2) ((g ^ 2) a) := by rw [heq1]
          _ = ((g ^ 2) ^ 2) a := rfl
          _ = ((h ^ 2) ^ 2) a := hg2a_eq
          _ = (h ^ 2) ((h ^ 2) a) := rfl
      · rw [← hg2a_eq]
        have h3g : (g ^ 2) (((g ^ 2) ^ 2) a) = a := by
          have := congrArg (fun p : Perm (Fin 5) ↦ p a) hg3
          simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
        have h3h : (h ^ 2) (((h ^ 2) ^ 2) a) = a := by
          have := congrArg (fun p : Perm (Fin 5) ↦ p a) hh3
          simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
        rw [← hg2a_eq] at h3h
        exact h3g.trans h3h.symm
    · have hxh : x ∉ (h ^ 2).support := hsupp_eq ▸ hx
      rw [notMem_support] at hx hxh
      exact hx.trans hxh.symm
  · right
    refine Equiv.ext fun x ↦ ?_
    by_cases hx : x ∈ (g ^ 2).support
    · rw [hset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hg2a_ne : ((g ^ 2) ^ 2) a ≠ a := by
        intro heq
        have h3a : (g ^ 2) (((g ^ 2) ^ 2) a) = a := by
          have := congrArg (fun p : Perm (Fin 5) ↦ p a) hg3
          simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
        rw [heq] at h3a
        exact hga_ne h3a
      have hg2a_ne1 : ((g ^ 2) ^ 2) a ≠ (g ^ 2) a := by
        intro heq
        have : (g ^ 2) ((g ^ 2) a) = (g ^ 2) a := by simpa [sq, Perm.mul_apply] using heq
        exact hga_ne ((g ^ 2).injective this)
      have hg2a_mem : ((g ^ 2) ^ 2) a ∈ (g ^ 2).support := by
        rw [mem_support]
        intro heq
        have : (g ^ 2) ((g ^ 2) a) = (g ^ 2) a := by simpa [sq, Perm.mul_apply] using heq
        exact hga_ne ((g ^ 2).injective this)
      rw [hset] at hg2a_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg2a_mem
      have hg2a_eq : ((g ^ 2) ^ 2) a = (h ^ 2) a :=
        (hg2a_mem.resolve_left hg2a_ne).resolve_right (heq2 ▸ hg2a_ne1)
      have h4h : ((h ^ 2) ^ 2) (((h ^ 2) ^ 2) a) = (h ^ 2) a := by
        have h3h : ((h ^ 2) ^ 3) ((h ^ 2) a) = (h ^ 2) a := by rw [hh3, Perm.one_apply]
        simpa [pow_succ, Perm.mul_apply, sq] using h3h
      have h3g : (g ^ 2) (((g ^ 2) ^ 2) a) = a := by
        have := congrArg (fun p : Perm (Fin 5) ↦ p a) hg3
        simpa [pow_succ', Perm.mul_apply, Perm.one_apply] using this
      rcases hx with rfl | rfl | rfl
      · exact heq2
      · have h1' : (g ^ 2) ((h ^ 2) a) = a := by
          rw [← hg2a_eq]
          exact h3g
        have h2' : ((h ^ 2) ^ 2) ((h ^ 2) a) = a := by
          have := congrArg (fun p : Perm (Fin 5) ↦ p a) hh3
          simpa [pow_succ, Perm.mul_apply, Perm.one_apply, sq] using this
        exact h1'.trans h2'.symm
      · have h1' : (g ^ 2) (((h ^ 2) ^ 2) a) = (h ^ 2) a := by
          rw [← heq2]
          exact hg2a_eq
        exact h1'.trans h4h.symm
    · have hxh : x ∉ (h ^ 2).support := hsupp_eq ▸ hx
      rw [notMem_support] at hx hxh
      calc (g ^ 2) x = x := hx
        _ = (h ^ 2) ((h ^ 2) x) := by rw [hxh, hxh]
        _ = ((h ^ 2) ^ 2) x := rfl

private theorem perm5_orderOf_cases {x : Perm (Fin 5)} (hx1 : x ≠ 1)
    (hx : ¬IsPrimePow (orderOf x)) : orderOf x = 6 ∧ sign x = -1 := by
  have hno6 : 6 ∉ x.cycleType := fun h6 ↦ by
    have hle : 6 ≤ x.cycleType.sum := Multiset.le_sum_of_mem h6
    have hle' : x.cycleType.sum ≤ 5 := by simpa using x.sum_cycleType_le
    omega
  have hct := cycleType_eq_two_three_of_not_isPrimePow (by decide) hx1 hx hno6
  refine ⟨?_, ?_⟩
  · rw [← x.lcm_cycleType, hct]; decide
  · rw [sign_of_cycleType, hct]; decide

/-- `S₅` is a power-cograph group. -/
theorem isPCG_perm_five : IsPCG (Perm (Fin 5)) := by
  by_contra hPCG
  obtain ⟨g, h, p, q, r, hp, hq, hr, hpq, hog, hoh, hpow, hne⟩ := thm_3_1.mp hPCG
  have hh1 : h ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hoh
    have := hp.two_le; have := hq.two_le; nlinarith
  have hg1 : g ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hog
    have := hp.two_le; have := hr.two_le; nlinarith
  obtain ⟨hoh6, hsign_h⟩ := perm5_orderOf_cases hh1 (hoh ▸ not_isPrimePow_mul hp hq hpq)
  have hne_cases : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by
    have h6 : p * q = 6 := hoh.symm.trans hoh6
    have hp6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) ⟨q, h6.symm⟩
    have hq6 : q ≤ 6 := Nat.le_of_dvd (by norm_num) ⟨p, by linarith⟩
    have := hp.two_le; have := hq.two_le; interval_cases p <;> interval_cases q <;> omega
  by_cases hpr : p = r
  · subst hpr
    rcases hne_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hsg : sign (g ^ 2) = 1 := by simp [map_pow, Int.units_sq]
      have hsh : sign (h ^ 3) = -1 := by rw [map_pow, hsign_h]; decide
      rw [hpow, hsh] at hsg
      exact absurd hsg (by decide)
    · have hord9 : orderOf g = 9 := hog
      have hdvd9 : 9 ∣ Fintype.card (Perm (Fin 5)) := by
        simpa [hord9] using orderOf_dvd_card (x := g)
      rw [Fintype.card_perm, Fintype.card_fin] at hdvd9
      revert hdvd9
      decide
  · obtain ⟨hog6, -⟩ := perm5_orderOf_cases hg1 (hog ▸ not_isPrimePow_mul hp hr hpr)
    have hqr : q = r := by
      have h1 : p * q = 6 := hoh.symm.trans hoh6
      have h2 : p * r = 6 := hog.symm.trans hog6
      exact mul_left_cancel₀ hp.ne_zero (h1.trans h2.symm)
    subst hqr
    rcases hne_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases perm5_order6_pow3_eq hog6 hoh6 hpow with heq | heq
      · exact hne rfl ⟨1, by simpa using heq.symm⟩
      · exact hne rfl ⟨2, by simpa using heq.symm⟩
    · have heq := perm5_order6_pow2_eq hog6 hoh6 hpow
      exact hne rfl ⟨1, by simpa using heq.symm⟩

/-- **Theorem 4.2** (`symm:cograph`). The symmetric group `S_n` is a power-cograph group iff
`n ≤ 5`. -/
theorem thm_4_2 {n : ℕ} : IsPCG (Perm (Fin n)) ↔ n ≤ 5 :=
  ⟨fun h ↦ not_lt.mp fun hn ↦ not_isPCG_perm hn h, fun hn ↦ isPCG_perm_five.perm_of_le hn⟩

/-- The repaired element `a = (0 1 2 3)(4 5)` of the `4`-`6` test for `A₇`. -/
def a7 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5

/-- The element `b = (0 2)(1 3)(4 5 6)` of the `4`-`6` test for `A₇`. -/
def b7 : Perm (Fin 7) := swap 0 2 * swap 1 3 * swap 4 5 * swap 5 6

/-- The paper's element `(0 1 2 3)` (its `(1, 2, 3, 4)`). -/
def cyc4 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3

theorem a7_mem : a7 ∈ alternatingGroup (Fin 7) := by
  simp [a7, mem_alternatingGroup, sign_swap']

theorem b7_mem : b7 ∈ alternatingGroup (Fin 7) := by
  simp [b7, mem_alternatingGroup, sign_swap']

/-- The paper's element `a = (1, 2, 3, 4)` in the proof of Theorem 5.1 is an odd permutation, so
it does not belong to `A_n`. -/
theorem cyc4_not_mem_alternatingGroup : cyc4 ∉ alternatingGroup (Fin 7) := by
  simp [cyc4, mem_alternatingGroup, sign_swap']

theorem orderOf_b7 : orderOf b7 = 6 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- The paper's pair still satisfies the order and power conditions of the `4`-`6` test in `S₇`:
`o((0 1 2 3)) = 4`, `o(b) = 6` and `(0 1 2 3)² = b³`. -/
theorem cyc4_b7 : orderOf cyc4 = 4 ∧ orderOf b7 = 6 ∧ cyc4 ^ 2 = b7 ^ 3 :=
  ⟨orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩, orderOf_b7, by decide⟩

theorem orderOf_a7 : orderOf a7 = 4 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

theorem a7_sq_eq_b7_cube : a7 ^ 2 = b7 ^ 3 := by decide

/-- `A₇` is not a power-cograph group, by the `4`-`6` test. -/
theorem not_isPCG_alternatingGroup_seven : ¬IsPCG (alternatingGroup (Fin 7)) := by
  refine not_isPCG_of_four_six_eq (a := ⟨a7, a7_mem⟩) (b := ⟨b7, b7_mem⟩) ?_ ?_ ?_
  · rw [Subgroup.orderOf_mk, orderOf_a7]
  · rw [Subgroup.orderOf_mk, orderOf_b7]
  · exact Subtype.ext a7_sq_eq_b7_cube

/-- **Theorem 5.1, "only if" direction.** For `n ≥ 7`, the alternating group `A_n` is not a
power-cograph group. -/
theorem not_isPCG_alternatingGroup {n : ℕ} (hn : 7 ≤ n) : ¬IsPCG (alternatingGroup (Fin n)) :=
  fun h ↦ not_isPCG_alternatingGroup_seven (h.alternatingGroup_of_le hn)

/-- `A₅` is a power-cograph group (`PaperLib`). -/
theorem isPCG_alternatingGroup_five : IsPCG (alternatingGroup (Fin 5)) :=
  isPCG_iff.mpr Group.isCograph_powerGraph_alternatingGroup_fin_five

/-- **Theorem 5.1, "if" direction, for `n ≤ 5`.** -/
theorem isPCG_alternatingGroup_of_le_five {n : ℕ} (hn : n ≤ 5) :
    IsPCG (alternatingGroup (Fin n)) :=
  isPCG_alternatingGroup_five.alternatingGroup_of_le hn

/-- `A₆` is an EPPO group: every non-identity element has order `2, 3, 4,` or `5`. -/
theorem isEPPO_alternatingGroup_six : IsEPPO (alternatingGroup (Fin 6)) := by
  rw [isEPPO_iff]
  intro x hx1
  by_contra hnp
  have hx1' : (x : Perm (Fin 6)) ≠ 1 := Subtype.coe_ne_coe.mpr hx1
  have hnp' : ¬IsPrimePow (orderOf (x : Perm (Fin 6))) := by
    simpa [Subgroup.orderOf_coe] using hnp
  have hsign1 : sign (x : Perm (Fin 6)) = 1 := mem_alternatingGroup.mp x.2
  by_cases h6 : 6 ∈ (x : Perm (Fin 6)).cycleType
  · have hrem : (x : Perm (Fin 6)).cycleType.erase 6 = 0 := by
      by_contra hne0
      obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne0
      have hm2 := two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hm)
      have h1 : (x : Perm (Fin 6)).cycleType = 6 ::ₘ (x : Perm (Fin 6)).cycleType.erase 6 :=
        (Multiset.cons_erase h6).symm
      have hsum : (x : Perm (Fin 6)).cycleType.sum ≤ 6 := by
        simpa using (x : Perm (Fin 6)).sum_cycleType_le
      have hle := Multiset.le_sum_of_mem hm
      rw [h1, Multiset.sum_cons] at hsum
      omega
    have hct : (x : Perm (Fin 6)).cycleType = {6} := by
      rw [← Multiset.cons_erase h6, hrem]; rfl
    have : sign (x : Perm (Fin 6)) = -1 := by rw [sign_of_cycleType, hct]; decide
    rw [hsign1] at this; exact absurd this (by decide)
  · have hct := cycleType_eq_two_three_of_not_isPrimePow (le_refl 6) hx1' hnp' h6
    have : sign (x : Perm (Fin 6)) = -1 := by rw [sign_of_cycleType, hct]; decide
    rw [hsign1] at this; exact absurd this (by decide)

/-- `A₆` is a power-cograph group. -/
theorem isPCG_alternatingGroup_six : IsPCG (alternatingGroup (Fin 6)) :=
  thm_1_2_pcg isEPPO_alternatingGroup_six

/-- **Theorem 5.1, "if" direction, for `n ≤ 6`.** -/
theorem isPCG_alternatingGroup_of_le_six {n : ℕ} (hn : n ≤ 6) :
    IsPCG (alternatingGroup (Fin n)) :=
  isPCG_alternatingGroup_six.alternatingGroup_of_le hn

/-- **Theorem 5.1** (`alter:cograph`). The alternating group `A_n` is a power-cograph group iff
`n ≤ 6`. -/
theorem thm_5_1 {n : ℕ} : IsPCG (alternatingGroup (Fin n)) ↔ n ≤ 6 :=
  ⟨fun h ↦ not_lt.mp fun hn ↦ not_isPCG_alternatingGroup hn h, isPCG_alternatingGroup_of_le_six⟩

end Papers.arxiv_2106_14217
