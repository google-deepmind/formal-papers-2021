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

public import Papers.arxiv_2106_14217.Suzuki
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.GeneratorInclusion

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index

/-!
# Conjugacy Classification and Symplectic Invariance for `Sz(2^{2m+1})`

Helper lemmas for the sufficiency direction of Theorem 5.4 (`arXiv:2106.14217` §5.1):

* `suzuki_borel_card` and `suzuki_index_borel`: `|B| = q² (q - 1)` and `[Sz(q) : B] = q² + 1`.
* `exists_conj_in_U_or_H_of_prime_order`: every element of prime order dividing `q² (q - 1)` is
  conjugate into the unipotent subgroup `U` (if `p = 2`) or into the diagonal torus `H`
  (if `p ∣ q - 1`).
* `suzuki_symplectic_and_isogeny`: after `coordinateEquiv`, every element of `Sz(q)` preserves
  `JFin 2` and satisfies `symplecticSpecialIsogeny M = M.map (· ^ 2^(m+1))`.
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti TauCeti.Suzuki Matrix

/-- Cardinality of the Borel subgroup `B = H U` of `Sz(2^(2m+1))`. -/
lemma suzuki_borel_card (m : ℕ) :
    Nat.card (borelSubgroupOf m) = (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1) := by
  classical
  let q := 2 ^ (2 * m + 1)
  have hcardF : Nat.card (GaloisField 2 (2 * m + 1)) = q :=
    GaloisField.card 2 (2 * m + 1) (by omega)
  have hcardU : Nat.card (GaloisField 2 (2 * m + 1))ˣ = q - 1 := by
    let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardF]
  let e : (GaloisField 2 (2 * m + 1))ˣ × GaloisField 2 (2 * m + 1) ×
      GaloisField 2 (2 * m + 1) ≃ borelSubgroupOf m :=
    Equiv.ofBijective
      (fun ⟨κ, a, b⟩ ↦
        ⟨⟨torus m κ * unipotent m a b,
            borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩,
          mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩⟩)
      ⟨by
        rintro ⟨κ₁, a₁, b₁⟩ ⟨κ₂, a₂, b₂⟩ h
        have hv : torus m κ₁ * unipotent m a₁ b₁ = torus m κ₂ * unipotent m a₂ b₂ :=
          congrArg (fun x : borelSubgroupOf m ↦
            (x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1)))) h
        have h00 := congrArg
          (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
            (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 0) hv
        simp only [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply,
          Fin.sum_univ_four, torusMatrix_apply, unipotentMatrix_apply,
          Matrix.diagonal_apply] at h00
        have hκ : κ₁ = κ₂ := Units.ext (by simpa using h00)
        subst hκ
        have hu : unipotent m a₁ b₁ = unipotent m a₂ b₂ := mul_left_cancel hv
        obtain ⟨ha, hb⟩ := (unipotent_inj m).mp hu
        simp [ha, hb],
       by
        rintro ⟨⟨g, hg⟩, hB⟩
        obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroup.mp hB
        exact ⟨⟨κ, a, b⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, hcardU, hcardF]
  ring

/-- Index of the Borel subgroup `B` in `Sz(2^(2m+1))` is `q² + 1`. -/
lemma suzuki_index_borel (m : ℕ) (hm : 1 ≤ m) :
    (borelSubgroupOf m).index = (2 ^ (2 * m + 1)) ^ 2 + 1 := by
  have hlag := Subgroup.index_mul_card (borelSubgroupOf m)
  rw [suzuki_borel_card m, suzuki_card m hm] at hlag
  have hpos : 0 < (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1) := by
    have hq : 2 ≤ 2 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 2
    exact Nat.mul_pos (by positivity) (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

/-- Every element `torus κ * u(a, b)` in the Borel subgroup with `κ ≠ 1` is conjugate in
`suzukiGroup m` to `torusHom m κ`. -/
lemma exists_conj_torus_of_mem_borel (m : ℕ) (hm : 1 ≤ m)
    {κ : (GaloisField 2 (2 * m + 1))ˣ} (hκ : κ ≠ 1)
    (a b : GaloisField 2 (2 * m + 1)) :
    ∃ u : suzukiGroup m,
      u⁻¹ * ⟨torus m κ * unipotent m a b,
          borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩ * u =
        torusHom m κ := by
  let K := GaloisField 2 (2 * m + 1)
  have hcardU : Nat.card Kˣ = 2 ^ (2 * m + 1) - 1 := by
    classical
    let _ : Fintype K := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 (2 * m + 1) (by omega)]
  have hord_dvd : orderOf κ ∣ 2 ^ (2 * m + 1) - 1 := by
    rw [← hcardU]; exact orderOf_dvd_natCard κ
  have hord_ne1 : orderOf κ ≠ 1 := fun h1 ↦ hκ (orderOf_eq_one_iff.mp h1)
  have hne_pow : ∀ k : ℕ, Nat.Coprime k (2 ^ (2 * m + 1) - 1) → κ ^ k ≠ 1 := fun k hcop hk ↦ by
    have hd : orderOf κ ∣ Nat.gcd k (2 ^ (2 * m + 1) - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) hord_dvd
    rw [hcop.gcd_eq_one] at hd
    exact hord_ne1 (Nat.dvd_one.mp hd)
  have h2m : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  set α : K := ((κ⁻¹ : Kˣ) : K) ^ 2 ^ (m + 1) / ((κ⁻¹ : Kˣ) : K) ^ 2
  set β : K := (((κ⁻¹ : Kˣ) : K) ^ 2 ^ (m + 1))⁻¹
  have hα_ne1 : α ≠ 1 := by
    intro h
    have hpow : (κ⁻¹) ^ (2 ^ (m + 1) - 2) = 1 := by
      apply Units.ext
      change ((κ⁻¹ : Kˣ) : K) ^ (2 ^ (m + 1) - 2) = 1
      rw [pow_sub₀ _ (κ⁻¹).ne_zero h2m, ← div_eq_mul_inv]
      exact h
    have hκpow : κ ^ (2 ^ (m + 1) - 2) = 1 := by
      rw [← inv_eq_one, ← inv_pow]; exact hpow
    exact hne_pow (2 ^ (m + 1) - 2) (suzuki_coprime_theta_sub_two m hm) hκpow
  have hβ_ne1 : β ≠ 1 := by
    intro h
    have hpow : κ ^ 2 ^ (m + 1) = 1 := by
      apply Units.ext
      change (κ : K) ^ 2 ^ (m + 1) = 1
      have : ((κ⁻¹ : Kˣ) : K) ^ 2 ^ (m + 1) = 1 := inv_eq_one.mp h
      rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at this
      exact this
    exact hne_pow (2 ^ (m + 1)) (suzuki_coprime_theta m) hpow
  set c : K := a / (α + 1)
  have hα1 : α + 1 ≠ 0 := by
    rw [show α + 1 = α - 1 from by rw [sub_eq_add_neg, CharTwo.neg_eq]]
    exact sub_ne_zero.mpr hα_ne1
  have hc_eq : α * c + a + c = 0 := by
    have h1 : (α + 1) * c = a := mul_div_cancel₀ a hα1
    calc α * c + a + c = (α + 1) * c + a := by ring
      _ = a + a := by rw [h1]
      _ = 0 := CharTwo.add_self_eq_zero a
  set rhs : K :=
    b + β * (c * c ^ 2 ^ (m + 1)) + (α * c) * a ^ 2 ^ (m + 1) + (α * c + a) * c ^ 2 ^ (m + 1)
  have hβ1 : β + 1 ≠ 0 := by
    rw [show β + 1 = β - 1 from by rw [sub_eq_add_neg, CharTwo.neg_eq]]
    exact sub_ne_zero.mpr hβ_ne1
  set d : K := rhs / (β + 1)
  have hd_eq : β * d + rhs + d = 0 := by
    have h1 : (β + 1) * d = rhs := mul_div_cancel₀ rhs hβ1
    calc β * d + rhs + d = (β + 1) * d + rhs := by ring
      _ = rhs + rhs := by rw [h1]
      _ = 0 := CharTwo.add_self_eq_zero rhs
  refine ⟨⟨unipotent m c d, unipotent_mem_suzukiGroup (n := m) c d⟩, ?_⟩
  apply Subtype.ext
  have hconj : (torus m κ)⁻¹ * (unipotent m c d)⁻¹ * torus m κ =
      unipotent m (α * c) (β * (d + c * c ^ 2 ^ (m + 1))) := by
    rw [← map_inv, unipotent_inv]
    have h1 : torus m κ⁻¹ * unipotent m c (d + c * c ^ 2 ^ (m + 1)) * (torus m κ⁻¹)⁻¹ =
        unipotent m (α * c) (β * (d + c * c ^ 2 ^ (m + 1))) := by
      rw [torus_mul_unipotent_mul_torus_inv]
      congr 1
      simp [β, div_eq_mul_inv, mul_comm]
    simpa [map_inv, inv_inv] using h1
  change (unipotent m c d)⁻¹ * (torus m κ * unipotent m a b) * unipotent m c d =
    (torusHom m κ).val
  rw [torusHom_val]
  calc (unipotent m c d)⁻¹ * (torus m κ * unipotent m a b) * unipotent m c d
      = torus m κ * (((torus m κ)⁻¹ * (unipotent m c d)⁻¹ * torus m κ) *
          unipotent m a b * unipotent m c d) := by group
    _ = torus m κ * (unipotent m (α * c) (β * (d + c * c ^ 2 ^ (m + 1))) *
          unipotent m a b * unipotent m c d) := by
          rw [hconj]
    _ = torus m κ * unipotent m (α * c + a + c) (β * d + rhs + d) := by
          rw [unipotent_mul_unipotent, unipotent_mul_unipotent]
          congr 2; ring
    _ = torus m κ := by
          rw [hc_eq, hd_eq, unipotent_zero_zero, mul_one]

/-- Every element of `suzukiGroup m` of prime order `p` dividing `q² (q - 1)` is conjugate into
`unipotentSubgroupOf m` (if `p = 2`) or into `(torusHom m).range` (if `p ∣ q - 1`). -/
lemma exists_conj_in_U_or_H_of_prime_order (m : ℕ) (hm : 1 ≤ m)
    {g : suzukiGroup m} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    (hdvd : p ∣ (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1)) :
    (p = 2 ∧ ∃ x : suzukiGroup m, x⁻¹ * g * x ∈ unipotentSubgroupOf m ∧ x⁻¹ * g * x ≠ 1) ∨
    (p ∣ 2 ^ (2 * m + 1) - 1 ∧
      ∃ (x : suzukiGroup m) (κ : (GaloisField 2 (2 * m + 1))ˣ), κ ≠ 1 ∧
        x⁻¹ * g * x = torusHom m κ) := by
  let q := 2 ^ (2 * m + 1)
  have hp_not_dvd_idx : ¬p ∣ (borelSubgroupOf m).index := by
    rw [suzuki_index_borel m hm]
    intro hidx
    rcases hp.dvd_mul.mp hdvd with hq2 | hqm1
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hq2))
      rw [hp2] at hidx
      have hq_even : 2 ∣ q ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right hq_even).mp hidx
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by decide) h1
    · have hcop : Nat.Coprime (q - 1) (q ^ 2 + 1) := by
        have hmul := suzuki_mul_eq m
        obtain ⟨_, _, _, h0p, h0m, _⟩ := suzuki_four_coprime m
        rw [← hmul]
        exact h0p.mul_right h0m
      have hd1 : p ∣ 1 := by
        have := Nat.dvd_gcd hqm1 hidx
        rwa [hcop.gcd_eq_one] at this
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp.one_lt hd1
  have hfix : ∃ y : suzukiGroup m, y⁻¹ * g * y ∈ borelSubgroupOf m := by
    by_contra hno
    push Not at hno
    let H := Subgroup.zpowers g
    let Ω := suzukiGroup m ⧸ borelSubgroupOf m
    let _ : Fintype Ω := Fintype.ofFinite _
    have hcardΩ : Fintype.card Ω = (borelSubgroupOf m).index := by
      rw [← Nat.card_eq_fintype_card]; rfl
    have hcardH : Nat.card H = p := by rw [Nat.card_zpowers, hord]
    have hpart : p ∣ Fintype.card Ω := by
      have horb : ∀ ω : Ω, p ∣ Nat.card (MulAction.orbit H ω) := fun ω ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective ω
        have hstab : MulAction.stabilizer H (QuotientGroup.mk y : Ω) = ⊥ := by
          ext ⟨z, hz⟩
          simp only [Subgroup.mem_bot, MulAction.mem_stabilizer_iff]
          constructor
          · intro hsz
            by_contra hz1
            have hne1 : z ≠ 1 := fun h ↦ hz1 (Subtype.ext h)
            have hordz : orderOf z = p := by
              have h1 : orderOf z ∣ p := by
                rw [← hord]; exact orderOf_dvd_of_mem_zpowers hz
              have h2 : orderOf z ≠ 1 := fun h ↦ hne1 (orderOf_eq_one_iff.mp h)
              exact ((Nat.dvd_prime hp).mp h1).resolve_left h2
            have hg_in_z : g ∈ Subgroup.zpowers z :=
              mem_zpowers_of_orderOf_dvd (Subgroup.mem_zpowers g) hz (by rw [hord, hordz])
            have hgy : y⁻¹ * z * y ∈ borelSubgroupOf m := by
              have hmk : (QuotientGroup.mk (z * y) : Ω) = QuotientGroup.mk y := hsz
              rw [QuotientGroup.eq] at hmk
              have := inv_mem hmk
              simpa [mul_assoc] using this
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_in_z
            have hg_in_B : y⁻¹ * g * y ∈ borelSubgroupOf m := by
              rw [← hk]
              have : y⁻¹ * z ^ k * y = (y⁻¹ * z * y) ^ k :=
                map_zpow (MulAut.conj y⁻¹) z k
              rw [this]
              exact zpow_mem hgy k
            exact hno y hg_in_B
          · intro h1
            have hz1 : z = 1 := congrArg Subtype.val h1
            change (QuotientGroup.mk (z * y) : Ω) = QuotientGroup.mk y
            rw [hz1, one_mul]
        let _ : Fintype H := Fintype.ofFinite _
        let _ : Fintype (MulAction.orbit H (QuotientGroup.mk y : Ω)) := Fintype.ofFinite _
        let _ : Fintype (MulAction.stabilizer H (QuotientGroup.mk y : Ω)) := Fintype.ofFinite _
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H
          (QuotientGroup.mk y : Ω)
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card] at hmul
        have hbot : Nat.card (MulAction.stabilizer H (QuotientGroup.mk y : Ω)) = 1 := by
          rw [hstab]; exact Nat.card_unique
        rw [hbot, mul_one, hcardH] at hmul
        exact ⟨1, by omega⟩
      let e := MulAction.orbitRel H Ω
      let _ : Fintype (Quotient e) := Fintype.ofFinite _
      let _ : ∀ ω : Ω, Fintype (MulAction.orbit H ω) := fun _ ↦ Fintype.ofFinite _
      have hsum : Fintype.card Ω = ∑ c : Quotient e, Nat.card (MulAction.orbit H c.out) := by
        have hbij : (Σ c : Quotient e, MulAction.orbit H c.out) ≃ Ω :=
          { toFun := fun ⟨_, x⟩ ↦ x.1
            invFun := fun ω ↦
              ⟨Quotient.mk e ω, ⟨ω, by
                exact Quotient.exact (Quotient.out_eq (Quotient.mk e ω)).symm⟩⟩
            left_inv := fun ⟨c, ⟨ω, hω⟩⟩ ↦ by
              have hc : Quotient.mk e ω = c :=
                (Quotient.sound hω).trans (Quotient.out_eq c)
              subst hc
              rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_congr hbij, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Nat.card_eq_fintype_card]
      rw [hsum]
      exact Finset.dvd_sum fun c _ ↦ horb c.out
    rw [hcardΩ] at hpart
    exact hp_not_dvd_idx hpart
  obtain ⟨y, hy⟩ := hfix
  obtain ⟨κ, a, b, hB⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp hy)
  by_cases hκ : κ = 1
  · left
    have hmemU : y⁻¹ * g * y ∈ unipotentSubgroupOf m := by
      rw [Subgroup.mem_subgroupOf, ← hB, hκ, map_one, one_mul]
      exact mem_unipotentSubgroup.mpr ⟨a, b, rfl⟩
    have hne1 : y⁻¹ * g * y ≠ 1 := fun h1 ↦ by
      have hg1 : g = 1 := by
        calc g = y * (y⁻¹ * g * y) * y⁻¹ := by group
          _ = 1 := by rw [h1]; group
      rw [hg1, orderOf_one] at hord
      exact hp.ne_one hord.symm
    have hp2 : p = 2 := by
      have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; apply hne1
        apply Subtype.ext
        rw [← hB, hκ, map_one, one_mul, h.1, h.2, unipotent_zero_zero]
        rfl
      have ho := orderOf_unipotent_eq_two_or_four m a b hne_ab
      have hord_eq : orderOf (unipotent m a b) = p := by
        have h1 : orderOf (y⁻¹ * g * y) = p := by
          rw [show y⁻¹ * g * y = MulAut.conj y⁻¹ g from rfl, MulEquiv.orderOf_eq, hord]
        have h2 : orderOf (y⁻¹ * g * y).val = orderOf (y⁻¹ * g * y) :=
          orderOf_injective (suzukiGroup m).subtype Subtype.val_injective (y⁻¹ * g * y)
        have hval : (y⁻¹ * g * y).val = unipotent m a b := by
          rw [← hB, hκ, map_one, one_mul]
        rw [← hval, h2, h1]
      rcases ho with h2 | h4
      · rw [← hord_eq, h2]
      · rw [← hord_eq] at hp; rw [h4] at hp; exact absurd hp (by decide)
    exact ⟨hp2, y, hmemU, hne1⟩
  · right
    obtain ⟨u, hu⟩ := exists_conj_torus_of_mem_borel m hm hκ a b
    have hconj : (y * u)⁻¹ * g * (y * u) = torusHom m κ := by
      have h1 : y⁻¹ * g * y = ⟨torus m κ * unipotent m a b,
          borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩ :=
        Subtype.ext hB.symm
      calc (y * u)⁻¹ * g * (y * u) = u⁻¹ * (y⁻¹ * g * y) * u := by group
        _ = u⁻¹ * ⟨torus m κ * unipotent m a b,
            borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩ * u := by
            rw [h1]
        _ = torusHom m κ := hu
    have hpdvd : p ∣ 2 ^ (2 * m + 1) - 1 := by
      have hord_κ : orderOf κ = p := by
        have h1 : orderOf (torusHom m κ) = p := by
          rw [← hconj, show (y * u)⁻¹ * g * (y * u) = MulAut.conj (y * u)⁻¹ g from rfl,
            MulEquiv.orderOf_eq, hord]
        rw [← h1]
        exact (orderOf_injective (torusHom m) (torusHom_injective m) κ).symm
      rw [← hord_κ]
      classical
      let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
      have hc : Nat.card (GaloisField 2 (2 * m + 1))ˣ = 2 ^ (2 * m + 1) - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
          GaloisField.card 2 (2 * m + 1) (by omega)]
      rw [← hc]; exact orderOf_dvd_natCard κ
    exact ⟨hpdvd, y * u, κ, hκ, hconj⟩

/-- Every element of `suzukiGroup m`, after `coordinateEquiv`, preserves `JFin 2` and satisfies
the Suzuki special-isogeny equation `symplecticSpecialIsogeny M = M.map (· ^ 2^(m+1))`. -/
lemma suzuki_symplectic_and_isogeny (m : ℕ) (g : suzukiGroup m) :
    let M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1)) :=
      ((coordinateEquiv (GaloisField 2 (2 * m + 1)) g.val : GL (Fin 4) _) :
        Matrix (Fin 4) (Fin 4) _)
    M * JFin 2 (GaloisField 2 (2 * m + 1)) * Mᵀ = JFin 2 (GaloisField 2 (2 * m + 1)) ∧
    Matrix.symplecticSpecialIsogeny M = M.map (fun x ↦ x ^ 2 ^ (m + 1)) := by
  let K := GaloisField 2 (2 * m + 1)
  let P : GL (Fin 4) K → Prop := fun x ↦
    let M : Matrix (Fin 4) (Fin 4) K :=
      ((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
    M * JFin 2 K * Mᵀ = JFin 2 K ∧
    Matrix.symplecticSpecialIsogeny M = M.map (fun a ↦ a ^ 2 ^ (m + 1))
  let S : Subgroup (GL (Fin 4) K) :=
    { carrier := {x | P x}
      one_mem' := by
        simp only [P, Set.mem_ofPred_eq, map_one, Units.val_one, Matrix.one_mul,
          Matrix.transpose_one, Matrix.mul_one, Matrix.symplecticSpecialIsogeny_one]
        refine ⟨trivial, ?_⟩
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      mul_mem' := by
        intro x y hx hy
        simp only [P, Set.mem_ofPred_eq, map_mul, Units.val_mul] at hx hy ⊢
        refine ⟨?_, ?_⟩
        · calc (((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *
                ((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)) * JFin 2 K *
                (((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *
                ((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K))ᵀ
              = ((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *
                (((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) * JFin 2 K *
                  ((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ) *
                ((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ := by
                  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = JFin 2 K := by rw [hy.1, hx.1]
        · rw [Matrix.symplecticSpecialIsogeny_mul hx.1 hy.1, hx.2, hy.2]
          ext i j
          simp only [Matrix.mul_apply, Matrix.map_apply]
          have hpow : ∀ (a b : K), (a + b) ^ 2 ^ (m + 1) = a ^ 2 ^ (m + 1) + b ^ 2 ^ (m + 1) :=
            fun a b ↦ add_pow_char_pow a b 2 (m + 1)
          rw [show (∑ k : Fin 4,
              ((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) i k *
              ((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) k j) ^ 2 ^ (m + 1) =
              ∑ k : Fin 4,
                (((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) i k *
                ((coordinateEquiv K y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) k j) ^ 2 ^ (m + 1)
            from by simp only [Fin.sum_univ_four, hpow]]
          exact Finset.sum_congr rfl fun k _ ↦ (mul_pow _ _ _).symm
      inv_mem' := by
        intro x hx
        simp only [P, Set.mem_ofPred_eq, map_inv] at hx ⊢
        let Mx : Matrix (Fin 4) (Fin 4) K :=
          ((coordinateEquiv K x : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
        have hMx_inv : ((coordinateEquiv K x)⁻¹ : GL (Fin 4) K).val =
            -(JFin 2 K * Mxᵀ * JFin 2 K) := by
          have hright : Mx * -(JFin 2 K * Mxᵀ * JFin 2 K) = 1 := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hx.1, JFin_mul_self,
              neg_neg]
          have hleft : -(JFin 2 K * Mxᵀ * JFin 2 K) * Mx = 1 :=
            mul_eq_one_comm.mp hright
          have hunit : coordinateEquiv K x * (coordinateEquiv K x)⁻¹ = 1 := mul_inv_cancel _
          calc ((coordinateEquiv K x)⁻¹ : GL (Fin 4) K).val
              = (-(JFin 2 K * Mxᵀ * JFin 2 K) * Mx) *
                ((coordinateEquiv K x)⁻¹ : GL (Fin 4) K).val := by rw [hleft, Matrix.one_mul]
            _ = -(JFin 2 K * Mxᵀ * JFin 2 K) *
                (Mx * ((coordinateEquiv K x)⁻¹ : GL (Fin 4) K).val) := by rw [Matrix.mul_assoc]
            _ = -(JFin 2 K * Mxᵀ * JFin 2 K) := by
                  rw [← Units.val_mul, hunit, Units.val_one, Matrix.mul_one]
        rw [hMx_inv]
        refine ⟨neg_JFin_mul_transpose_mul_JFin_mul_JFin_mul_transpose (m := 2) hx.1, ?_⟩
        rw [Matrix.symplecticSpecialIsogeny_neg_jFin_mul_transpose_mul_jFin, hx.2]
        let f : K →+* K := frobenius K 2 ^ (m + 1)
        have hf : ∀ (a : K), a ^ 2 ^ (m + 1) = f a := fun a ↦ by
          change a ^ 2 ^ (m + 1) = (frobenius K 2 ^ (m + 1)) a
          have : ∀ n : ℕ, (frobenius K 2 ^ n) a = a ^ 2 ^ n := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ, show (frobenius K 2 ^ n * frobenius K 2) a =
                (frobenius K 2 ^ n) (frobenius K 2 a) from rfl,
                frobenius_def, map_pow, ih, ← pow_mul, pow_succ]
          exact (this (m + 1)).symm
        have hJmap : (JFin 2 K).map f = JFin 2 K := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [JFin_two_eq, CharTwo.neg_eq]
        have hneg : ∀ M : Matrix (Fin 4) (Fin 4) K, -M = M := fun M ↦ by
          ext r s; exact CharTwo.neg_eq (M r s)
        rw [hneg, hneg,
          show Mx.map (fun a ↦ a ^ 2 ^ (m + 1)) = Mx.map f from by ext r s; exact hf _,
          ← Matrix.transpose_map,
          show JFin 2 K * Mxᵀ.map f * JFin 2 K = (JFin 2 K * Mxᵀ * JFin 2 K).map f from by
            rw [Matrix.map_mul, Matrix.map_mul, hJmap]]
        ext i j
        exact (hf _).symm }
  have hle : suzukiGroup m ≤ S := by
    rw [Suzuki.suzukiGroup_le_iff]
    exact ⟨fun a b ↦ ⟨coordinateEquiv_unipotent_mul_jFin_mul_transpose m a b,
      symplecticSpecialIsogeny_coordinateEquiv_unipotent m a b⟩,
      ⟨coordinateEquiv_weyl_mul_jFin_mul_transpose m,
      symplecticSpecialIsogeny_coordinateEquiv_weyl m⟩⟩
  exact hle g.2

end Papers.arxiv_2106_14217
