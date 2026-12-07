module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Formalised Theorem
   in the Partition Calculus", arXiv:2104.11613 (v1), https://arxiv.org/abs/2104.11613. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11613.InductiveConstruction

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Erdős–Milner Ordinal Partition Theorem and Larson's Lemma (`arXiv:2104.11613v2`)

This module proves the main theorems of Paulson's formalization of Erdős–Milner
(`theorem-partition.tex`):

1. `Papers.arxiv_2104_11613.erdos_milner_aux` (`eqn:thm2`): if $\alpha \to (k, \gamma)^2$,
   $\alpha$ is additively indecomposable, $k > 1$, and $\beta < \omega_1$, then
   $\alpha\beta \to (2k, \min(\gamma, \omega\beta))^2$.
2. `Papers.arxiv_2104_11613.erdos_milner` (`eqn:thm`, Figure 1): for every countable ordinal
   $\nu < \omega_1$ and every $n : \mathbb{N}$,
   $\omega^{1 + \nu n} \to (2^n, \omega^{1 + \nu})^2$.
3. `Papers.arxiv_2104_11613.erdos_omega0_opow_mul_nat` (`eqn:erdos`): Larson's lemma / Erdős's
   partition relation $\omega^{n \cdot k} \to (\omega^n, k)^2$ for all $n, k : \mathbb{N}$.
4. Intended-domain joint non-vacuity witnesses and edge-case sharpness checks.

## Main declarations

- `Papers.arxiv_2104_11613.erdos_milner_aux`
- `Papers.arxiv_2104_11613.erdos_milner`
- `Papers.arxiv_2104_11613.erdos_omega0_opow_mul_nat`

## Source correspondence

- `theorem-partition.tex`:
  - Section 4 & Section 5, `eqn:thm2` (`lines 147–154`) and `Erdos_Milner_aux` (`lines 260–263`):
    `Papers.arxiv_2104_11613.erdos_milner_aux`.
  - Section 4, `eqn:thm` (`lines 133–136`) and `Erdos_Milner` (Figure 1, `lines 169–203`):
    `Papers.arxiv_2104_11613.erdos_milner`.
  - Section 6, `eqn:erdos` (`lines 337–342`): `Papers.arxiv_2104_11613.erdos_omega0_opow_mul_nat`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2104_11613

open Function Ordinal Set
open scoped Cardinal

section MainTheorems

/-- Auxiliary Erdős–Milner stepping theorem for countable multipliers: if `α → (k, γ)^2` with
`α` additively indecomposable, `1 < k`, and `β < ω₁`, then
`α * β → (2 * k, min γ (ω * β))^2`. -/
theorem erdos_milner_aux {α β γ : Ordinal.{u}} {k : ℕ}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hk : 1 < k) (hβ : β < ω₁) :
    PartitionArrow₂ (α * β) ((2 * k : ℕ) : Ordinal.{u}) (min γ (ω * β)) := by
  rcases eq_or_ne β 0 with rfl | hβ0_ne
  · simp
  · have hβ0 : 0 < β := pos_iff_ne_zero.mpr hβ0_ne
    have hβ1 : 1 ≤ β := by simpa using Order.succ_le_iff.mpr hβ0
    have hk_gt : (1 : Ordinal.{u}) < (k : Ordinal.{u}) := by exact_mod_cast hk
    rcases le_or_gt α 1 with hα1 | hα1
    · have hγ_le : γ ≤ α := by
        let c : {s : Finset α.ToType // s.card = 2} → Fin 2 := fun _ ↦ 0
        rcases partitionArrow₂_iff.mp hpart c with ⟨H, hH, _⟩ | ⟨H, hH, _⟩
        · exfalso
          have hH_le : typeLT H ≤ α := typeLT_le_of_subset_toType H
          exact hk_gt.not_ge ((hH.symm.trans_le hH_le).trans hα1)
        · exact hH.symm.trans_le (typeLT_le_of_subset_toType H)
      rcases eq_or_ne α 0 with rfl | hα0
      · have hγ0 : γ = 0 := le_antisymm hγ_le (zero_le (α := Ordinal.{u}))
        rw [hγ0, zero_mul, min_eq_left (zero_le (α := Ordinal.{u}))]
        exact partitionArrow₂_zero_right 0 _
      · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα0
        have hα_ge : 1 ≤ α := by simpa using Order.succ_le_iff.mpr hα_pos
        have hα_eq : α = 1 := le_antisymm hα1 hα_ge
        rw [hα_eq, one_mul]
        have hmin1 : min γ (ω * β) ≤ 1 := (min_le_left _ _).trans (hγ_le.trans hα1)
        exact (partitionArrow₂_one_right hβ1 _).mono_right_target hmin1
    · have hX : typeLT (β.ToType ×ₗ α.ToType) = α * β := by
        rw [type_lt_prod_lex, type_toType, type_toType]
      by_contra hnot
      change ¬ Ordinal.PartitionArrow₂ (α * β) ((2 * k : ℕ) : Ordinal.{u}) (min γ (ω * β)) at hnot
      rw [partitionArrow₂_iff_wellOrder hX] at hnot
      push Not at hnot
      obtain ⟨c, hno0_set, hno1_min⟩ := hnot
      have hno0 : ¬ ∃ U : Finset (β.ToType ×ₗ α.ToType), U.card = 2 * k ∧
          ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
            (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ U → c s = 0 := by
        rintro ⟨U, hUcard, hcU⟩
        have hU_tp : typeLT (U : Set (β.ToType ×ₗ α.ToType)) = ((2 * k : ℕ) : Ordinal.{u}) := by
          have : Fintype (U : Set (β.ToType ×ₗ α.ToType)) := inferInstance
          simp [type_fintype, hUcard]
        obtain ⟨s, hs, hcs⟩ := hno0_set (U : Set (β.ToType ×ₗ α.ToType)) hU_tp
        exact hcs (hcU s hs)
      have hno1_gamma : ¬ ∃ H : Set (β.ToType ×ₗ α.ToType), typeLT H = γ ∧
          ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
            (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ H → c s = 1 := by
        rintro ⟨H, hHtp, hcH⟩
        obtain ⟨H', hH'sub, hH'tp⟩ :=
          exists_subset_typeLT_eq_of_le ((min_le_left γ (ω * β)).trans_eq hHtp.symm)
        obtain ⟨s, hs, hcs⟩ := hno1_min H' hH'tp
        exact hcs (hcH s (hs.trans hH'sub))
      obtain ⟨Z, hZ_tp, hcZ⟩ :=
        exists_monoOne_omega0_mul_of_no_zero_no_gamma hpart hα hα1 hβ0 hβ c hno0 hno1_gamma
      obtain ⟨Z', hZ'sub, hZ'tp⟩ :=
        exists_subset_typeLT_eq_of_le ((min_le_right γ (ω * β)).trans hZ_tp)
      obtain ⟨s, hs, hcs⟩ := hno1_min Z' hZ'tp
      exact hcs (hcZ s (hs.trans hZ'sub))

/-- **Erdős–Milner Partition Theorem**: for every countable ordinal `ν < ω₁` and every natural
number `n`, `ω ^ (1 + ν * n) → (2 ^ n, ω ^ (1 + ν))^2`. -/
theorem erdos_milner {ν : Ordinal.{u}} (hν : ν < ω₁) (n : ℕ) :
    PartitionArrow₂ (ω ^ (1 + ν * (n : Ordinal.{u}))) ((2 ^ n : ℕ) : Ordinal.{u})
      (ω ^ (1 + ν)) := by
  induction n with
  | zero =>
    have h1 : (1 : Ordinal.{u}) ≤ ω ^ (1 + ν * ((0 : ℕ) : Ordinal.{u})) := by
      simpa using Order.succ_le_iff.mpr (opow_pos (1 + ν * ((0 : ℕ) : Ordinal.{u})) omega0_pos)
    simpa using partitionArrow₂_one_left h1 (ω ^ (1 + ν))
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [zero_add, Nat.cast_one, mul_one, pow_one, Nat.cast_ofNat]
      exact partitionArrow₂_two_self (ω ^ (1 + ν))
    · have hk : 1 < 2 ^ n := Nat.one_lt_two_pow hn0
      have hα : IsPrincipal (· + ·) (ω ^ (1 + ν * (n : Ordinal.{u}))) :=
        isPrincipal_add_omega0_opow (1 + ν * (n : Ordinal.{u}))
      have hβ : (ω : Ordinal.{u}) ^ ν < ω₁ :=
        isPrincipal_opow_omega 1 omega0_lt_omega_one hν
      have haux := erdos_milner_aux ih hα hk hβ
      have hmin : min ((ω : Ordinal.{u}) ^ (1 + ν)) (ω * ω ^ ν) = ω ^ (1 + ν) := by
        rw [← opow_one_add, min_self]
      have hsrc : (ω : Ordinal.{u}) ^ (1 + ν * (n : Ordinal.{u})) * ω ^ ν =
          ω ^ (1 + ν * ((n + 1 : ℕ) : Ordinal.{u})) := by
        rw [← opow_add, add_assoc, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have h2k : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rwa [hmin, hsrc, h2k] at haux

/-- **Larson's Lemma / Erdős's Partition Relation**: for all natural numbers `n` and `k`,
`ω ^ (n * k) → (ω ^ n, k)^2`. -/
theorem erdos_omega0_opow_mul_nat (n k : ℕ) :
    PartitionArrow₂ ((ω : Ordinal.{u}) ^ (n * k)) ((ω : Ordinal.{u}) ^ n) (k : Ordinal.{u}) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simpa using partitionArrow₂_one_left (α := (1 : Ordinal.{u})) le_rfl (k : Ordinal.{u})
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hν : (n' : Ordinal.{u}) < ω₁ :=
        (natCast_lt_omega0 n').trans omega0_lt_omega_one
      have hem := (erdos_milner hν k').symm
      have h1n : 1 + (n' : Ordinal.{u}) = ((n' + 1 : ℕ) : Ordinal.{u}) := by
        norm_cast
        omega
      have hsrc : (ω : Ordinal.{u}) ^ (1 + (n' : Ordinal.{u}) * (k' : Ordinal.{u})) ≤
          (ω : Ordinal.{u}) ^ ((n' + 1) * (k' + 1)) := by
        have hexp : 1 + (n' : Ordinal.{u}) * (k' : Ordinal.{u}) ≤
            (((n' + 1) * (k' + 1) : ℕ) : Ordinal.{u}) := by
          norm_cast
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [← opow_natCast]
        exact opow_le_opow_right omega0_pos hexp
      have htarget : ((k' + 1 : ℕ) : Ordinal.{u}) ≤ ((2 ^ k' : ℕ) : Ordinal.{u}) := by
        norm_cast
        exact Nat.lt_two_pow_self.succ_le
      have hem' := (hem.mono_left hsrc).mono_right_target htarget
      rwa [h1n, opow_natCast] at hem'

end MainTheorems

section Witnesses

/-- Intended-domain joint non-vacuity witness for `erdos_milner`: at the infinite countable
ordinal `ν = ω < ω₁` and `n = 2`, the conclusion holds with infinite exponent and nontrivial target
`2 ^ 2 = 4`. -/
theorem witness_erdos_milner_infinite :
    ∃ ν : Ordinal.{u}, ν < ω₁ ∧ ω < ν + 1 ∧
      ∀ n : ℕ, PartitionArrow₂ (ω ^ (1 + ν * (n : Ordinal.{u}))) ((2 ^ n : ℕ) : Ordinal.{u})
        (ω ^ (1 + ν)) :=
  ⟨ω, omega0_lt_omega_one, lt_add_one ω, fun n ↦ erdos_milner omega0_lt_omega_one n⟩

/-- Intended-domain joint non-vacuity witness for `erdos_milner_aux`: all hypotheses hold jointly on
genuine infinite countable ordinals `α = ω ^ (1 + ω * 2)`, `k = 4`, `γ = ω ^ (1 + ω)`, and
`β = ω ^ ω`, with `ω < α`, `ω < β`, `ω < γ`, and `1 < k`. -/
theorem witness_erdos_milner_aux_joint :
    ∃ (α β γ : Ordinal.{u}) (k : ℕ),
      ω < α ∧ ω < β ∧ ω < γ ∧ 1 < k ∧
        PartitionArrow₂ α (k : Ordinal.{u}) γ ∧
        IsPrincipal (· + ·) α ∧
        β < ω₁ ∧
        PartitionArrow₂ (α * β) ((2 * k : ℕ) : Ordinal.{u}) (min γ (ω * β)) := by
  let α : Ordinal.{u} := ω ^ (1 + (ω : Ordinal.{u}) * ((2 : ℕ) : Ordinal.{u}))
  let β : Ordinal.{u} := (ω : Ordinal.{u}) ^ (ω : Ordinal.{u})
  let γ : Ordinal.{u} := (ω : Ordinal.{u}) ^ (1 + (ω : Ordinal.{u}))
  have hpart : PartitionArrow₂ α ((4 : ℕ) : Ordinal.{u}) γ := by
    have hem := erdos_milner.{u} omega0_lt_omega_one 2
    simpa [α, γ] using hem
  have hα : IsPrincipal (· + ·) α := isPrincipal_add_omega0_opow _
  have hβ : β < ω₁ :=
    isPrincipal_opow_omega 1 omega0_lt_omega_one omega0_lt_omega_one
  have hωα : ω < α := by
    dsimp [α]
    nth_rw 1 [← opow_one (ω : Ordinal.{u})]
    refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    calc (1 : Ordinal.{u}) < 1 + ω := lt_add_of_pos_right 1 omega0_pos
      _ ≤ 1 + ω * ((2 : ℕ) : Ordinal.{u}) :=
        add_le_add_right (le_mul_of_one_le_right (zero_le (α := Ordinal.{u}))
          (by exact_mod_cast (by decide : 1 ≤ 2))) 1
  have hωβ : ω < β := by
    dsimp [β]
    nth_rw 1 [← opow_one (ω : Ordinal.{u})]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  have hωγ : ω < γ := by
    dsimp [γ]
    nth_rw 1 [← opow_one (ω : Ordinal.{u})]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right 1 omega0_pos)
  exact ⟨α, β, γ, 4, hωα, hωβ, hωγ, by decide, hpart, hα, hβ,
    erdos_milner_aux hpart hα (by decide) hβ⟩

/-- Intended-domain witness for `erdos_omega0_opow_mul_nat` at `(n, k) = (3, 3)`:
`ω ^ 9 → (ω ^ 3, 3)^2`. -/
theorem witness_erdos_omega0_opow_mul_nat :
    PartitionArrow₂ ((ω : Ordinal.{u}) ^ 9) ((ω : Ordinal.{u}) ^ 3) (3 : Ordinal.{u}) :=
  erdos_omega0_opow_mul_nat 3 3

/-- Sharpness check for `hk : 1 < k` in `erdos_milner_aux`: at `k = 1`, `α = 1`, `β = 1`, `γ = 2`,
the partition assumption `1 → (1, 2)^2` holds whereas `1 * 1 → (2, min 2 ω)^2` fails. -/
theorem sharpness_k_gt_one_erdos_milner_aux :
    PartitionArrow₂ (1 : Ordinal.{u}) (1 : Ordinal.{u}) (2 : Ordinal.{u}) ∧
      ¬ PartitionArrow₂ ((1 : Ordinal.{u}) * 1) ((2 * 1 : ℕ) : Ordinal.{u})
        (min (2 : Ordinal.{u}) (ω * 1)) := by
  refine ⟨partitionArrow₂_one_left le_rfl 2, fun h ↦ ?_⟩
  change Ordinal.PartitionArrow₂ ((1 : Ordinal.{u}) * 1) ((2 * 1 : ℕ) : Ordinal.{u})
    (min (2 : Ordinal.{u}) (ω * 1)) at h
  rw [partitionArrow₂_iff] at h
  rcases h (fun _ ↦ 0) with ⟨H, hH, _⟩ | ⟨H, hH, _⟩
  · have hle : ((2 * 1 : ℕ) : Ordinal.{u}) ≤ 1 := by
      simpa using hH.symm.trans_le (typeLT_le_of_subset_toType H)
    have hnot : ¬ ((2 * 1 : ℕ) : Ordinal.{u}) ≤ (1 : Ordinal.{u}) := by
      exact_mod_cast (by decide : ¬ 2 * 1 ≤ 1)
    exact hnot hle
  · have hle : min (2 : Ordinal.{u}) (ω * 1) ≤ 1 := by
      simpa using hH.symm.trans_le (typeLT_le_of_subset_toType H)
    have h2 : (2 : Ordinal.{u}) ≤ ω * 1 := by
      rw [mul_one]
      exact (natCast_lt_omega0 2).le
    rw [min_eq_left h2] at hle
    have hnot : ¬ (2 : Ordinal.{u}) ≤ (1 : Ordinal.{u}) := by
      exact_mod_cast (by decide : ¬ 2 ≤ 1)
    exact hnot hle

/-- Positive non-degenerate witness for `claim8_zero_clique`: under a constant `0`-coloring of
pairs on `ULift ℕ` (which has order type `ω`), any subset of type `≥ ω` yields a `0`-monochromatic
`Finset` of cardinality `3`. -/
theorem witness_claim8_zero_clique :
    ∃ U : Finset (ULift.{u} ℕ), U.card = 3 ∧
      ∀ s : {s : Finset (ULift.{u} ℕ) // s.card = 2}, (s.1 : Set (ULift.{u} ℕ)) ⊆ U →
        (fun _ : {s : Finset (ULift.{u} ℕ) // s.card = 2} ↦ (0 : Fin 2)) s = 0 := by
  have hno1 : ¬ ∃ H : Set (ULift.{u} ℕ), typeLT H = ω ∧
      ∀ s : {s : Finset (ULift.{u} ℕ) // s.card = 2},
        (s.1 : Set (ULift.{u} ℕ)) ⊆ H → (0 : Fin 2) = 1 := by
    rintro ⟨H, hH, hc⟩
    have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < typeLT H := fun n ↦ hH ▸ natCast_lt_omega0 n
    let a : H := enum (α := H) (· < ·) ⟨(0 : Ordinal.{u}), Set.mem_Iio.mpr (by simpa using hnat 0)⟩
    let b : H := enum (α := H) (· < ·) ⟨(1 : Ordinal.{u}), Set.mem_Iio.mpr (by simpa using hnat 1)⟩
    have hab : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr (ne_of_lt ((enum_lt_enum (r := (· < ·))).mpr
      (Subtype.mk_lt_mk.mpr (by exact_mod_cast (by decide : 0 < 1)))))
    let s : Finset (ULift.{u} ℕ) := {a.1, b.1}
    have hs_card : s.card = 2 := Finset.card_pair hab
    have hs_sub : (s : Set (ULift.{u} ℕ)) ⊆ H := by
      intro z hz
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> exact Subtype.coe_prop _
    have h01 := hc ⟨s, hs_card⟩ hs_sub
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have huniv : (ω : Ordinal.{u}) ≤ typeLT (Set.univ : Set (ULift.{u} ℕ)) := by
    rw [typeLT_univ, type_lt_ulift, type_nat_lt, lift_omega0]
  obtain ⟨U, hUcard, -, hcU⟩ :=
    claim8_zero_clique (partitionArrow₂_omega0_omega0.mono_left_target (natCast_lt_omega0 3).le)
      hno1 huniv (k := 3)
  exact ⟨U, hUcard, hcU⟩

private abbrev WitnessN3 := ULift.{u} ℕ ×ₗ (ULift.{u} ℕ ×ₗ ULift.{u} ℕ)

private abbrev WitnessDom := (2 : Ordinal.{u}).ToType ×ₗ WitnessN3.{u}

private def witnessX (u : WitnessDom.{u}) : ℕ := (ofLex (ofLex u).2).1.down

private def witnessY (u : WitnessDom.{u}) : ℕ := (ofLex (ofLex (ofLex u).2).2).1.down

private def witnessZ (u : WitnessDom.{u}) : ℕ := (ofLex (ofLex (ofLex u).2).2).2.down

private noncomputable def witnessColor0 (s : {s : Finset WitnessDom.{u} // s.card = 2}) : Fin 2 :=
  let u := s.1.min' (Finset.card_pos.mp (by omega))
  let v := s.1.max' (Finset.card_pos.mp (by omega))
  if witnessY u < witnessX v ∧ witnessX v < witnessZ u ∧ witnessZ u < witnessY v then 0 else 1

private lemma witnessColor0_pair {s : {s : Finset WitnessDom.{u} // s.card = 2}}
    {u v : WitnessDom.{u}} (hu : u ∈ s.1) (hv : v ∈ s.1) (huv : u < v) :
    witnessColor0 s =
      if witnessY u < witnessX v ∧ witnessX v < witnessZ u ∧ witnessZ u < witnessY v then
        0
      else 1 := by
  classical
  have hs : s.1 = {u, v} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (by rw [Finset.card_pair huv.ne, s.2])).symm
  have hmin : s.1.min' (Finset.card_pos.mp (by omega)) = u := by
    refine le_antisymm (Finset.min'_le _ u hu) (Finset.le_min' _ _ _ ?_)
    intro w hw
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact le_rfl
    · exact huv.le
  have hmax : s.1.max' (Finset.card_pos.mp (by omega)) = v := by
    refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ v hv)
    intro w hw
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huv.le
    · exact le_rfl
  dsimp [witnessColor0]
  rw [hmin, hmax]

private lemma witnessColor0_no_zero :
    ¬ ∃ U : Finset WitnessDom.{u}, U.card = 2 * 2 ∧
      ∀ s : {s : Finset WitnessDom.{u} // s.card = 2},
        (s.1 : Set WitnessDom.{u}) ⊆ U → witnessColor0 s = 0 := by
  classical
  rintro ⟨U, hUcard, hcU⟩
  have hcpair : ∀ {u v : WitnessDom.{u}} (huv : u < v), u ∈ U → v ∈ U →
      witnessY u < witnessX v ∧ witnessX v < witnessZ u ∧ witnessZ u < witnessY v := by
    intro u v huv hu hv
    let s : {s : Finset WitnessDom.{u} // s.card = 2} := ⟨{u, v}, Finset.card_pair huv.ne⟩
    have hsub : (s.1 : Set WitnessDom.{u}) ⊆ U := by
      intro w hw
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    have h0 := hcU s hsub
    rw [witnessColor0_pair (Finset.mem_insert_self u _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv] at h0
    split_ifs at h0 with hcond
    · exact hcond
    · exact absurd h0 (by decide)
  let u₁ : WitnessDom.{u} := U.min' (Finset.card_pos.mp (by omega))
  have hu₁U : u₁ ∈ U := Finset.min'_mem U _
  let U₁ : Finset WitnessDom.{u} := U.erase u₁
  have hU₁_card : U₁.card = 3 := by
    rw [Finset.card_erase_of_mem hu₁U]
    omega
  let u₂ : WitnessDom.{u} := U₁.min' (Finset.card_pos.mp (by omega))
  have hu₂U₁ : u₂ ∈ U₁ := Finset.min'_mem U₁ _
  have hu₂U : u₂ ∈ U := Finset.mem_of_mem_erase hu₂U₁
  have hlt12 : u₁ < u₂ := lt_of_le_of_ne (Finset.min'_le U u₂ hu₂U)
    (Finset.ne_of_mem_erase hu₂U₁).symm
  let U₂ : Finset WitnessDom.{u} := U₁.erase u₂
  have hU₂_card : U₂.card = 2 := by
    rw [Finset.card_erase_of_mem hu₂U₁]
    omega
  let u₃ : WitnessDom.{u} := U₂.min' (Finset.card_pos.mp (by omega))
  have hu₃U₂ : u₃ ∈ U₂ := Finset.min'_mem U₂ _
  have hu₃U₁ : u₃ ∈ U₁ := Finset.mem_of_mem_erase hu₃U₂
  have hu₃U : u₃ ∈ U := Finset.mem_of_mem_erase hu₃U₁
  have hlt23 : u₂ < u₃ := lt_of_le_of_ne (Finset.min'_le U₁ u₃ hu₃U₁)
    (Finset.ne_of_mem_erase hu₃U₂).symm
  have hlt13 : u₁ < u₃ := hlt12.trans hlt23
  obtain ⟨_, h12b, h12c⟩ := hcpair hlt12 hu₁U hu₂U
  obtain ⟨h23a, h23b, _⟩ := hcpair hlt23 hu₂U hu₃U
  obtain ⟨_, h13b, _⟩ := hcpair hlt13 hu₁U hu₃U
  omega

private lemma witnessColor0_no_one :
    ¬ ∃ H : Set WitnessDom.{u}, typeLT H = (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) ∧
      ∀ s : {s : Finset WitnessDom.{u} // s.card = 2},
        (s.1 : Set WitnessDom.{u}) ⊆ H → witnessColor0 s = 1 := by
  classical
  rintro ⟨H, hHtp, hcH⟩
  let α : Ordinal.{u} := (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})
  have hα : IsPrincipal (· + ·) α := isPrincipal_add_omega0_opow 3
  have hβ_fin : Finite (2 : Ordinal.{u}).ToType := by
    rw [← Cardinal.lt_aleph0_iff_finite, Cardinal.mk_toType]
    simp
  let _ : Fintype (2 : Ordinal.{u}).ToType := Fintype.ofFinite (2 : Ordinal.{u}).ToType
  have hH_union : H ⊆ ⋃ i ∈ (Finset.univ : Finset (2 : Ordinal.{u}).ToType),
      {u ∈ H | (ofLex u).1 = i} := by
    intro u hu
    simp [hu]
  have hex_fiber : ∃ i₀ : (2 : Ordinal.{u}).ToType, α ≤ typeLT {u ∈ H | (ofLex u).1 = i₀} := by
    by_contra! hall
    have hlt := IsPrincipal.typeLT_biUnion_lt hα (opow_pos 3 omega0_pos)
      (Finset.univ : Finset (2 : Ordinal.{u}).ToType) (fun i ↦ {u ∈ H | (ofLex u).1 = i})
      (fun i _ ↦ hall i)
    exact (hHtp.symm.trans_le (typeLT_subset_le hH_union)).not_gt hlt
  obtain ⟨i₀, hi₀_tp⟩ := hex_fiber
  let S : Set WitnessN3.{u} := {t : WitnessN3.{u} | toLex (i₀, t) ∈ H}
  have hS_iso : S ≃o ({u ∈ H | (ofLex u).1 = i₀} : Set WitnessDom.{u}) :=
    { toFun := fun t ↦ ⟨toLex (i₀, t.1), t.2, rfl⟩
      invFun := fun u ↦ ⟨(ofLex u.1).2, by
        have hu1 : (ofLex u.1).1 = i₀ := u.2.2
        have hu_eq : toLex (i₀, (ofLex u.1).2) = u.1 :=
          ofLex.injective (Prod.ext hu1.symm rfl)
        simpa [S, hu_eq] using u.2.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun u ↦ Subtype.ext (ofLex.injective (Prod.ext u.2.2.symm rfl))
      map_rel_iff' := fun {_ _} ↦ by simp [Prod.Lex.toLex_le_toLex] }
  have hS_sub_H : ({u ∈ H | (ofLex u).1 = i₀} : Set WitnessDom.{u}) ⊆ H := fun _ hu ↦ hu.1
  have hS_tp : typeLT S = α :=
    le_antisymm ((type_eq.mpr ⟨hS_iso.toRelIsoLT⟩).trans_le
      ((typeLT_subset_le hS_sub_H).trans_eq hHtp))
      (hi₀_tp.trans_eq (type_eq.mpr ⟨hS_iso.toRelIsoLT⟩).symm)
  let xN : WitnessN3.{u} → ℕ := fun t ↦ (ofLex t).1.down
  let yN : WitnessN3.{u} → ℕ := fun t ↦ (ofLex (ofLex t).2).1.down
  let zN : WitnessN3.{u} → ℕ := fun t ↦ (ofLex (ofLex t).2).2.down
  have hS_avoid : ∀ {t₁ t₂ : WitnessN3.{u}}, t₁ ∈ S → t₂ ∈ S → t₁ < t₂ →
      ¬ (yN t₁ < xN t₂ ∧ xN t₂ < zN t₁ ∧ zN t₁ < yN t₂) := by
    intro t₁ t₂ ht₁ ht₂ ht12 hcond
    let u₁ : WitnessDom.{u} := toLex (i₀, t₁)
    let u₂ : WitnessDom.{u} := toLex (i₀, t₂)
    have hu12 : u₁ < u₂ := by
      rw [Prod.Lex.lt_iff]
      exact Or.inr ⟨rfl, ht12⟩
    let s : {s : Finset WitnessDom.{u} // s.card = 2} := ⟨{u₁, u₂}, Finset.card_pair hu12.ne⟩
    have hsub : (s.1 : Set WitnessDom.{u}) ⊆ H := by
      intro w hw
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ht₁
      · exact ht₂
    have h1 := hcH s hsub
    rw [witnessColor0_pair (Finset.mem_insert_self u₁ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)) hu12] at h1
    have hcond' : witnessY u₁ < witnessX u₂ ∧ witnessX u₂ < witnessZ u₁ ∧
        witnessZ u₁ < witnessY u₂ := hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h)] at h1
    exact (by decide : (0 : Fin 2) ≠ 1) h1
  let Sx : ℕ → Set WitnessN3.{u} := fun x ↦ {t ∈ S | xN t = x}
  let Sxy : ℕ → ℕ → Set WitnessN3.{u} := fun x y ↦ {t ∈ S | xN t = x ∧ yN t = y}
  have hSx_le : ∀ x : ℕ, typeLT (Sx x) ≤ (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
    intro x
    let emb : Sx x ↪o (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) :=
      OrderEmbedding.ofStrictMono (fun t ↦ (ofLex t.1).2) fun a b hab ↦ by
        have hab' : a.1 < b.1 := hab
        rw [Prod.Lex.lt_iff] at hab'
        rcases hab' with hlt | ⟨_, hlt⟩
        · exfalso
          exact hlt.ne (ULift.ext (a.2.2.trans b.2.2.symm))
        · exact hlt
    calc typeLT (Sx x) ≤ typeLT (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) := emb.ltEmbedding.ordinal_type_le
      _ = (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
        rw [type_lt_prod_lex, type_lt_ulift, type_nat_lt, lift_omega0]
        change ω * ω = (ω : Ordinal.{u}) ^ ((2 : ℕ) : Ordinal.{u})
        rw [opow_natCast, pow_two]
  have hSxy_le : ∀ x y : ℕ, typeLT (Sxy x y) ≤ (ω : Ordinal.{u}) := by
    intro x y
    let emb : Sxy x y ↪o ULift.{u} ℕ :=
      OrderEmbedding.ofStrictMono (fun t ↦ (ofLex (ofLex t.1).2).2) fun a b hab ↦ by
        have hab' : a.1 < b.1 := hab
        rw [Prod.Lex.lt_iff] at hab'
        rcases hab' with hlt | ⟨_, hlt⟩
        · exfalso
          exact hlt.ne (ULift.ext (a.2.2.1.trans b.2.2.1.symm))
        · rw [Prod.Lex.lt_iff] at hlt
          rcases hlt with hlt2 | ⟨_, hlt2⟩
          · exfalso
            exact hlt2.ne (ULift.ext (a.2.2.2.trans b.2.2.2.symm))
          · exact hlt2
    calc typeLT (Sxy x y) ≤ typeLT (ULift.{u} ℕ) := emb.ltEmbedding.ordinal_type_le
      _ = (ω : Ordinal.{u}) := by rw [type_lt_ulift, type_nat_lt, lift_omega0]
  have hω2_prin : IsPrincipal (· + ·) ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) :=
    isPrincipal_add_omega0_opow 2
  have hω2_lt_α : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) < α := by
    dsimp [α]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr
      (by exact_mod_cast (by decide : 2 < 3) : (2 : Ordinal.{u}) < 3)
  have hex_x : ∀ B : ℕ, ∃ x : ℕ, B ≤ x ∧ (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) ≤ typeLT (Sx x) := by
    intro B
    by_contra! hall
    let S_ge : Set WitnessN3.{u} := {t ∈ S | B ≤ xN t}
    have : IsWellOrder {t ∈ S | B ≤ xN t} (· < ·) := inferInstance
    have hS_ge_le : typeLT S_ge ≤ (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      by_contra! hlt
      let t : S_ge := enum (· < ·) ⟨(ω : Ordinal.{u}) ^ (2 : Ordinal.{u}), hlt⟩
      have hsub : {t' : S_ge | t' < t} ⊆
          Subtype.val ⁻¹' (⋃ x' ∈ Finset.Icc B (xN t.1), Sx x') := by
        intro t' ht'
        simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_Icc]
        refine ⟨xN t'.1, ⟨t'.2.2, ?_⟩, t'.2.1, rfl⟩
        have hlt' : t'.1 < t.1 := ht'
        rw [Prod.Lex.lt_iff] at hlt'
        rcases hlt' with hlt' | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt'
        · exact Nat.le_of_eq (congrArg ULift.down heq)
      have htypein : typein (· < ·) t ≤ typeLT (⋃ x' ∈ Finset.Icc B (xN t.1), Sx x') := by
        rw [← type_Iio_lt]
        let emb : Iio t ↪o (⋃ x' ∈ Finset.Icc B (xN t.1), Sx x' : Set WitnessN3.{u}) :=
          OrderEmbedding.ofStrictMono (fun t' ↦ ⟨t'.1.1, hsub t'.2⟩) fun _ _ h ↦ h
        exact emb.ltEmbedding.ordinal_type_le
      have hti_lt := htypein.trans_lt
        (IsPrincipal.typeLT_biUnion_lt hω2_prin (opow_pos 2 omega0_pos)
          (Finset.Icc B (xN t.1)) Sx (fun x' hx' ↦ hall x' (Finset.mem_Icc.mp hx').1))
      rw [typein_enum] at hti_lt
      exact hti_lt.false
    let S_lt : Set WitnessN3.{u} := {t ∈ S | xN t < B}
    have hS_lt_sub : S_lt ⊆ ⋃ x' ∈ Finset.range B, Sx x' := by
      intro t ht
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨xN t, ht.2, ht.1, rfl⟩
    have hS_lt_lt : typeLT S_lt < α :=
      (typeLT_subset_le hS_lt_sub).trans_lt
        (IsPrincipal.typeLT_biUnion_lt hα (opow_pos 3 omega0_pos) (Finset.range B) Sx
          (fun x' _ ↦ (hSx_le x').trans_lt hω2_lt_α))
    have hS_union : S ⊆ S_lt ∪ S_ge := fun t ht ↦ by
      by_cases hB : xN t < B
      · exact Or.inl ⟨ht, hB⟩
      · exact Or.inr ⟨ht, Nat.not_lt.mp hB⟩
    have htot := (hS_tp.symm.trans_le (typeLT_subset_le hS_union)).trans
      (typeLT_union_le_nadd S_lt S_ge)
    exact htot.not_gt (IsPrincipal.nadd_lt_of_lt hα hS_lt_lt (hS_ge_le.trans_lt hω2_lt_α))
  have hω_lt_ω2 : (ω : Ordinal.{u}) < (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
    nth_rw 1 [← opow_one (ω : Ordinal.{u})]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr
      (by exact_mod_cast (by decide : 1 < 2) : (1 : Ordinal.{u}) < 2)
  obtain ⟨x₁, _, hx₁⟩ := hex_x 0
  have hex_y₁ : ∃ y₁ : ℕ, (Sxy x₁ y₁).Infinite := by
    by_contra! hall_fin
    have : IsWellOrder {t ∈ S | xN t = x₁} (· < ·) := inferInstance
    have hSx₁_le : typeLT (Sx x₁) ≤ (ω : Ordinal.{u}) := by
      by_contra! hlt
      let t : Sx x₁ := enum (· < ·) ⟨(ω : Ordinal.{u}), hlt⟩
      have hfin_set : (⋃ y' ∈ Finset.range (yN t.1 + 1), Sxy x₁ y').Finite := by
        induction Finset.range (yN t.1 + 1) using Finset.induction with
        | empty => simp
        | insert a s _ ih => simpa using (hall_fin a).union ih
      have hsub : {t' : Sx x₁ | t' < t} ⊆
          Subtype.val ⁻¹' (⋃ y' ∈ Finset.range (yN t.1 + 1), Sxy x₁ y') := by
        intro t' ht'
        simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range]
        have hlt' : t'.1 < t.1 := ht'
        rw [Prod.Lex.lt_iff] at hlt'
        have hy_le : yN t'.1 ≤ yN t.1 := by
          rcases hlt' with hlt' | ⟨_, hlt'⟩
          · exfalso
            exact hlt'.ne (ULift.ext (t'.2.2.trans t.2.2.symm))
          · rw [Prod.Lex.lt_iff] at hlt'
            rcases hlt' with hlt2 | ⟨heq2, _⟩
            · exact Nat.le_of_lt hlt2
            · exact Nat.le_of_eq (congrArg ULift.down heq2)
        exact ⟨yN t'.1, Nat.lt_succ_of_le hy_le, t'.2.1, t'.2.2, rfl⟩
      have hfin_pred : (Iio t).Finite :=
        hfin_set.preimage Subtype.val_injective.injOn |>.subset hsub
      let _ : Fintype (Iio t) := hfin_pred.fintype
      have hti_lt : typein (· < ·) t < (ω : Ordinal.{u}) := by
        rw [← type_Iio_lt, type_fintype]
        exact natCast_lt_omega0 _
      rw [typein_enum] at hti_lt
      exact hti_lt.false
    exact (hx₁.trans hSx₁_le).not_gt hω_lt_ω2
  obtain ⟨y₁, hy₁_inf⟩ := hex_y₁
  obtain ⟨x₂, hx₂_ge, hx₂⟩ := hex_x (max x₁ y₁ + 1)
  have hx₁₂_lt : x₁ < x₂ := by omega
  have hxy₁_lt : y₁ < x₂ := by omega
  have hz_inj : Set.InjOn zN (Sxy x₁ y₁) := by
    intro a ha b hb hzab
    apply ofLex.injective
    refine Prod.ext (ULift.ext (ha.2.1.trans hb.2.1.symm)) ?_
    apply ofLex.injective
    exact Prod.ext (ULift.ext (ha.2.2.trans hb.2.2.symm)) (ULift.ext hzab)
  have hz_inf : (zN '' Sxy x₁ y₁).Infinite := hy₁_inf.image hz_inj
  have hex_t₁ : ∃ t₁ ∈ Sxy x₁ y₁, x₂ < zN t₁ := by
    by_contra! hle
    have hsub : zN '' Sxy x₁ y₁ ⊆ (Finset.range (x₂ + 1) : Set ℕ) := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (hle t ht)
    exact hz_inf ((Finset.range (x₂ + 1)).finite_toSet.subset hsub)
  obtain ⟨t₁, ht₁, hz₁_gt⟩ := hex_t₁
  have hex_t₂ : ∃ t₂ ∈ Sx x₂, zN t₁ < yN t₂ := by
    by_contra! hle
    have hsub : Sx x₂ ⊆ ⋃ y' ∈ Finset.range (zN t₁ + 1), Sxy x₂ y' := by
      intro t ht
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨yN t, Nat.lt_succ_of_le (hle t ht), ht.1, ht.2, rfl⟩
    have hlt := (typeLT_subset_le hsub).trans_lt
      (IsPrincipal.typeLT_biUnion_lt hω2_prin (opow_pos 2 omega0_pos)
        (Finset.range (zN t₁ + 1)) (Sxy x₂) (fun y' _ ↦ (hSxy_le x₂ y').trans_lt hω_lt_ω2))
    exact hx₂.not_gt hlt
  obtain ⟨t₂, ht₂, hy₂_gt⟩ := hex_t₂
  have ht12 : t₁ < t₂ := by
    rw [Prod.Lex.lt_iff]
    refine Or.inl (ULift.down_lt.mp ?_)
    change xN t₁ < xN t₂
    rw [ht₁.2.1, ht₂.2]
    exact hx₁₂_lt
  exact hS_avoid ht₁.1 ht₂.1 ht12
    ⟨by rw [ht₁.2.2, ht₂.2]; exact hxy₁_lt, by rw [ht₂.2]; exact hz₁_gt, hy₂_gt⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`exists_monoOne_omega0_mul_of_no_zero_no_gamma`: at `α = ω ^ 3`, `β = 2`, `γ = ω ^ 3`, `k = 2`,
all partition, additive-indecomposability, countability, and pair-coloring avoidance hypotheses hold
jointly on `(2 : Ordinal.{u}).ToType ×ₗ ((ω : Ordinal.{u}) ^ 3).ToType`, yielding a
`1`-monochromatic set `Z` of order type at least `ω * 2`. -/
theorem witness_exists_monoOne_omega0_mul :
    ∃ (α β γ : Ordinal.{u}) (k : ℕ)
      (c : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2} → Fin 2),
      1 < α ∧ 0 < β ∧ β < ω₁ ∧ 1 < k ∧
        PartitionArrow₂ α (k : Ordinal.{u}) γ ∧
        IsPrincipal (· + ·) α ∧
        (¬ ∃ U : Finset (β.ToType ×ₗ α.ToType), U.card = 2 * k ∧
          ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
            (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ U → c s = 0) ∧
        (¬ ∃ H : Set (β.ToType ×ₗ α.ToType), typeLT H = γ ∧
          ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
            (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ H → c s = 1) ∧
        ∃ Z : Set (β.ToType ×ₗ α.ToType),
          ω * β ≤ typeLT Z ∧
            ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
              (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ Z → c s = 1 := by
  let α : Ordinal.{u} := (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})
  let β : Ordinal.{u} := (2 : Ordinal.{u})
  let γ : Ordinal.{u} := (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})
  let k : ℕ := 2
  have hα1 : 1 < α := by
    calc (1 : Ordinal.{u}) < ω := one_lt_omega0
      _ = (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) := (opow_one _).symm
      _ < (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) :=
        (opow_lt_opow_iff_right one_lt_omega0).mpr
          (by exact_mod_cast (by decide : 1 < 3) : (1 : Ordinal.{u}) < 3)
  have hβ0 : 0 < β := by
    dsimp [β]
    exact zero_lt_two
  have hβ : β < ω₁ := (natCast_lt_omega0 2).trans omega0_lt_omega_one
  have hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ :=
    (partitionArrow₂_self_two α).symm
  have hα : IsPrincipal (· + ·) α := isPrincipal_add_omega0_opow (3 : Ordinal.{u})
  have hN3_tp : typeLT WitnessN3.{u} = α := by
    dsimp [WitnessN3, α]
    rw [type_nat_lt, lift_omega0]
    change ω * ω * ω = (ω : Ordinal.{u}) ^ ((3 : ℕ) : Ordinal.{u})
    rw [opow_natCast, pow_succ, pow_two]
  have hX_tp : typeLT WitnessDom.{u} = typeLT (β.ToType ×ₗ α.ToType) := by
    rw [type_lt_prod_lex (α := β.ToType) (β := α.ToType), type_toType, ← hN3_tp]
    dsimp [WitnessDom, WitnessN3]
  obtain ⟨r⟩ := type_eq.mp hX_tp
  let φ : WitnessDom.{u} ≃o (β.ToType ×ₗ α.ToType) := OrderIso.ofRelIsoLT r
  let c : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2} → Fin 2 := fun s ↦
    witnessColor0 ⟨s.1.map φ.symm.toEquiv.toEmbedding, by simp [s.2]⟩
  have hno0 : ¬ ∃ U : Finset (β.ToType ×ₗ α.ToType), U.card = 2 * k ∧
      ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
        (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ U → c s = 0 := by
    rintro ⟨U, hUcard, hcU⟩
    refine witnessColor0_no_zero ⟨U.map φ.symm.toEquiv.toEmbedding, by simpa [k] using hUcard, ?_⟩
    intro s₀ hs₀
    let s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2} :=
      ⟨s₀.1.map φ.toEquiv.toEmbedding, by simp [s₀.2]⟩
    have hsub : (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_map.mp (hs₀ hx₀) with ⟨y, hyU, hy⟩
      have hxy : φ.symm y = x₀ := hy
      have hyx : φ x₀ = y := (congrArg φ hxy).symm.trans (φ.apply_symm_apply y)
      change φ x₀ ∈ U
      rwa [hyx]
    have hmap : s.1.map φ.symm.toEquiv.toEmbedding = s₀.1 := by
      ext x₀
      simp [s]
    have h0 := hcU s hsub
    change witnessColor0 ⟨s.1.map φ.symm.toEquiv.toEmbedding, by simp [s.2]⟩ = 0 at h0
    have hseq : (⟨s.1.map φ.symm.toEquiv.toEmbedding, by simp [s.2]⟩ :
        {s : Finset WitnessDom.{u} // s.card = 2}) = s₀ := Subtype.ext hmap
    rwa [hseq] at h0
  have hno1 : ¬ ∃ H : Set (β.ToType ×ₗ α.ToType), typeLT H = γ ∧
      ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
        (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ H → c s = 1 := by
    rintro ⟨H, hHtp, hcH⟩
    let H₀ : Set WitnessDom.{u} := φ ⁻¹' H
    have hH₀_iso : H₀ ≃o H :=
      { toFun := fun u ↦ ⟨φ u.1, u.2⟩
        invFun := fun v ↦ ⟨φ.symm v.1, by simp [H₀]⟩
        left_inv := fun _ ↦ Subtype.ext (φ.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (φ.apply_symm_apply _)
        map_rel_iff' := fun {_ _} ↦ φ.le_iff_le }
    refine witnessColor0_no_one ⟨H₀, by rw [type_eq.mpr ⟨hH₀_iso.toRelIsoLT⟩, hHtp], ?_⟩
    intro s₀ hs₀
    let s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2} :=
      ⟨s₀.1.map φ.toEquiv.toEmbedding, by simp [s₀.2]⟩
    have hsub : (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ H := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
      exact hs₀ hx₀
    have hmap : s.1.map φ.symm.toEquiv.toEmbedding = s₀.1 := by
      ext x₀
      simp [s]
    have h1 := hcH s hsub
    change witnessColor0 ⟨s.1.map φ.symm.toEquiv.toEmbedding, by simp [s.2]⟩ = 1 at h1
    have hseq : (⟨s.1.map φ.symm.toEquiv.toEmbedding, by simp [s.2]⟩ :
        {s : Finset WitnessDom.{u} // s.card = 2}) = s₀ := Subtype.ext hmap
    rwa [hseq] at h1
  exact ⟨α, β, γ, k, c, hα1, hβ0, hβ, by decide, hpart, hα, hno0, hno1,
    exists_monoOne_omega0_mul_of_no_zero_no_gamma hpart hα hα1 hβ0 hβ c hno0 hno1⟩

end Witnesses

end Papers.arxiv_2104_11613
