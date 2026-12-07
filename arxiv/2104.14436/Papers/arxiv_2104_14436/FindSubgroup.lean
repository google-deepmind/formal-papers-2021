module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashwin Nayak, "Deterministic Algorithms for the Hidden Subgroup Problem", arXiv:2104.14436 (v3),
https://arxiv.org/abs/2104.14436 (DOI: 10.26421/QIC22.9-10-3). Original paper copyright (c)
2021-2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Factorization.ZappaSzep
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2104_14436.FindCollision

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases

/-!
# Finding the Hidden Subgroup via Collision Oracles (`arXiv:2104.14436v3`, Section 6)

This module formalizes Section 6 of Ashwin Nayak, *"Deterministic Algorithms for the Hidden
Subgroup Problem"*, `arXiv:2104.14436v3` (`main.tex`), extending
`Papers.arxiv_2104_14436.findCollision` and `Papers.arxiv_2104_14436.findNewCollision` to
deterministic subgroup-finding algorithms:

1. **Abelian subgroup-finding (`Papers.arxiv_2104_14436.findAbelianSubgroupAux`,
   `Papers.arxiv_2104_14436.findAbelianSubgroupLoop`,
   `Papers.arxiv_2104_14436.findAbelianSubgroup`,
   `Papers.arxiv_2104_14436.thm_abelian_find_hs`)**:
   Algorithm 2 (`Find-Abelian-Subgroup`, ``) and Theorem 6.1
   (``), lifting collisions from `G ⧸ H₁` via `Quotient.out` within
   `12 * (1 + √2) * (Nat.log 2 |H| + 1) * √(|G| / |H|)` queries (and
   `36 * (1 + √2) * Real.log |H| * √(|G| / |H|)` for `2 ≤ |H|`).
2. **General subgroup-finding (`Papers.arxiv_2104_14436.findSubgroupAux`,
   `Papers.arxiv_2104_14436.findSubgroupLoop`, `Papers.arxiv_2104_14436.findSubgroup`,
   `Papers.arxiv_2104_14436.thm_find_hs`)**:
   Algorithm 4 (`Find-Subgroup`, ``) and Theorem 6.3 (``),
   calling `findNewCollision G S H₁` when `G` admits `G₀` of order `|G| / |H|` with `|G₀ ⊓ H| = 1`,
   within `36 * (Nat.log 2 |H| + 1) * √((|G| / |H|) * max (Real.log (|G| / |H|)) 1)` queries
   (and `156 * Real.log |H| * √((|G| / |H|) * Real.log (|G| / |H|))` for `2 ≤ |H|, H < ⊤`).
3. **Complement, Zappa–Szép (bicrossed), and semidirect product corollaries**:
   `Papers.arxiv_2104_14436.thm_find_hs_of_isComplement'`,
   `Papers.arxiv_2104_14436.thm_find_hs_of_zappaSzepProduct`,
   `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct`,
   `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct_inr`.
4. **Concrete non-degenerate witnesses**:
   non-normal Zappa–Szép witness `Equiv.Perm (Fin 4) = stabThree · cycleFourSubgroup`
   (`Papers.arxiv_2104_14436.witness_perm4_zappaSzep_findSubgroup`) and abelian witness
   `Multiplicative (ZMod 4 × ZMod 2)`
   (`Papers.arxiv_2104_14436.witness_zmod4_prod_zmod2_findAbelianSubgroup`).

## Main declarations

- `Papers.arxiv_2104_14436.findAbelianSubgroupAux`,
  `Papers.arxiv_2104_14436.findAbelianSubgroupLoop`,
  `Papers.arxiv_2104_14436.findAbelianSubgroup`,
  `Papers.arxiv_2104_14436.thm_abelian_find_hs`.
- `Papers.arxiv_2104_14436.findSubgroupAux`, `Papers.arxiv_2104_14436.findSubgroupLoop`,
  `Papers.arxiv_2104_14436.findSubgroup`, `Papers.arxiv_2104_14436.thm_find_hs`.
- `Papers.arxiv_2104_14436.thm_find_hs_of_isComplement'`,
  `Papers.arxiv_2104_14436.thm_find_hs_of_zappaSzepProduct`,
  `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct`,
  `Papers.arxiv_2104_14436.thm_find_hs_of_semidirectProduct_inr`.
- `Papers.arxiv_2104_14436.witness_perm4_zappaSzep_findSubgroup`,
  `Papers.arxiv_2104_14436.witness_zmod4_prod_zmod2_findAbelianSubgroup`.

## Source correspondence

- ``, `` (`main.tex`,
  Algorithm 2 & Theorem 6.1).
- ``, `` (`main.tex`,
  Algorithm 4 & Theorem 6.3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14436

open QueryComplexity

attribute [local instance] Subgroup.fintypeOfFinite

section Helpers

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G]
    {H₁ H : Subgroup G} [Fintype H₁] [Fintype H] (hlt : H₁ < H) :
    Fintype.card H₁ < Fintype.card H := by
  obtain ⟨x, hxH, hxH₁⟩ := IsConcreteLE.exists_of_lt hlt
  refine Fintype.card_lt_of_injective_of_notMem (fun p : H₁ ↦ (⟨p.1, hlt.le p.2⟩ : H))
    (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)) (b := ⟨x, hxH⟩) ?_
  rintro ⟨y, hy⟩; exact hxH₁ (by cases hy; exact y.2)

private lemma card_closure_empty (G : Type*) [Group G] [Finite G] :
    Fintype.card (Subgroup.closure ((∅ : Finset G) : Set G)) = 1 := by
  classical
  refine Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subtype.ext ?_⟩
  have hx : (x : G) ∈ (⊥ : Subgroup G) :=
    (by simp : Subgroup.closure ((∅ : Finset G) : Set G) = ⊥) ▸ x.2
  exact Subgroup.mem_bot.mp hx

private lemma card_eq_one_of_eq_bot {G : Type*} [Group G] {K : Subgroup G} [Fintype K]
    (h : K = ⊥) : Fintype.card K = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subtype.ext ?_⟩
  exact Subgroup.mem_bot.mp (h ▸ x.2 : (x : G) ∈ (⊥ : Subgroup G))

private lemma closure_insert_lt_of_notMem {G : Type*} [Group G] [DecidableEq G]
    (gens : Finset G) {g : G} (hg : g ∉ Subgroup.closure (gens : Set G)) :
    Subgroup.closure (gens : Set G) < Subgroup.closure ((insert g gens : Finset G) : Set G) :=
  lt_of_le_of_ne (Subgroup.closure_mono (Finset.subset_insert g gens)) fun heq ↦
    hg (heq ▸ Subgroup.subset_closure (Finset.mem_insert_self g gens))

private lemma closure_insert_ne_bot {G : Type*} [Group G] [DecidableEq G]
    (gens : Finset G) {g : G} (hg : g ∉ Subgroup.closure (gens : Set G)) :
    (insert g gens).Nonempty → Subgroup.closure ((insert g gens : Finset G) : Set G) ≠ ⊥ := by
  intro _ hbot
  have hmem : g ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.subset_closure (Finset.mem_insert_self g gens)
  rw [Subgroup.mem_bot] at hmem
  exact hg (hmem ▸ (Subgroup.closure (gens : Set G)).one_mem)

private lemma card_eq_of_le_of_log_div_eq_zero {G : Type*} [Group G]
    {H₁ H : Subgroup G} [Fintype H₁] [Fintype H] (hle : H₁ ≤ H)
    (hlog0 : Nat.log 2 (Fintype.card H / Fintype.card H₁) ≤ 0) : H₁ = H := by
  by_contra hne
  have hlt_c := subgroup_card_lt_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨k, hk⟩ := (by simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle :
    Fintype.card H₁ ∣ Fintype.card H)
  have hk2 : 2 ≤ k := by
    by_contra hlt_k; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp at hk
    · simp at hk; omega
  have hdiv2 : 2 ≤ Fintype.card H / Fintype.card H₁ := by
    rw [hk, Nat.mul_div_cancel_left k Fintype.card_pos]; exact hk2
  have hlog1 : 1 ≤ Nat.log 2 (Fintype.card H / Fintype.card H₁) :=
    Nat.le_log_of_pow_le (by decide) hdiv2
  omega

private lemma nat_log_two_div_succ_le {m₁ m₂ m : ℕ}
    (h12 : m₁ < m₂) (hdvd12 : m₁ ∣ m₂) (hdvd2 : m₂ ∣ m) (hm₁ : 0 < m₁) (hm : 0 < m) :
    Nat.log 2 (m / m₂) + 1 ≤ Nat.log 2 (m / m₁) := by
  obtain ⟨k, rfl⟩ := hdvd12; obtain ⟨q, rfl⟩ := hdvd2
  have hk2 : 2 ≤ k := by
    by_contra hlt; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at h12 hm
  have hq_pos : 0 < q := by
    by_contra hq0; have : q = 0 := by omega
    subst this; simp at hm
  have hmk : 0 < m₁ * k := Nat.mul_pos hm₁ (by omega)
  rw [show m₁ * k * q / (m₁ * k) = q from Nat.mul_div_cancel_left q hmk,
    show m₁ * k * q = m₁ * (k * q) by ring, Nat.mul_div_cancel_left (k * q) hm₁]
  calc Nat.log 2 q + 1 = Nat.log 2 (q * 2) := (Nat.log_mul_base (by decide) hq_pos.ne').symm
    _ = Nat.log 2 (2 * q) := by rw [mul_comm]
    _ ≤ Nat.log 2 (k * q) := Nat.log_mono_right (Nat.mul_le_mul_right q hk2)

private lemma mul_log_div_succ_le (C : ℝ) (hC : 0 ≤ C) {m₁ m₂ m : ℕ}
    (h12 : m₁ < m₂) (hdvd12 : m₁ ∣ m₂) (hdvd2 : m₂ ∣ m) (hm₁ : 0 < m₁) (hm : 0 < m)
    {q_rec q_ih : ℝ} (hrec : q_rec ≤ C + q_ih)
    (hih : q_ih ≤ C * ((Nat.log 2 (m / m₂) : ℕ) + 1)) :
    q_rec ≤ C * ((Nat.log 2 (m / m₁) : ℕ) + 1) := by
  have hlog : ((Nat.log 2 (m / m₂) : ℕ) : ℝ) + 1 ≤ ((Nat.log 2 (m / m₁) : ℕ) : ℝ) := by
    exact_mod_cast nat_log_two_div_succ_le h12 hdvd12 hdvd2 hm₁ hm
  calc q_rec ≤ C + q_ih := hrec
    _ ≤ C + C * ((Nat.log 2 (m / m₂) : ℕ) + 1) := add_le_add le_rfl hih
    _ = C * (((Nat.log 2 (m / m₂) : ℕ) : ℝ) + 1 + 1) := by ring
    _ ≤ C * (((Nat.log 2 (m / m₁) : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hC

private lemma nat_log_two_add_one_le_three_mul_log (m : ℕ) (hm : 2 ≤ m) :
    (Nat.log 2 m : ℝ) + 1 ≤ 3 * Real.log m := by
  have hlog_pos : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have h1 : (Nat.log 2 m : ℝ) + 1 ≤ 2 * (Nat.log 2 m : ℝ) := by
    exact_mod_cast (by omega : Nat.log 2 m + 1 ≤ 2 * Nat.log 2 m)
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hln2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

private lemma quotient_subgroup_card_div {G : Type*} [CommGroup G] [Fintype G]
    (H H₁ : Subgroup G) [Fintype (G ⧸ H₁)] (hle : H₁ ≤ H) :
    (Fintype.card (G ⧸ H₁) : ℝ) / Fintype.card (H.map (QuotientGroup.mk' H₁)) =
      (Fintype.card G : ℝ) / Fintype.card H := by
  classical
  let φ : H →* G ⧸ H₁ := (QuotientGroup.mk' H₁).comp H.subtype
  have hrange : φ.range = H.map (QuotientGroup.mk' H₁) := by
    ext x
    simp only [MonoidHom.mem_range, Subgroup.mem_map, QuotientGroup.mk'_apply, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  let eRange : φ.range ≃ H.map (QuotientGroup.mk' H₁) :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eKer : φ.ker ≃* H₁ :=
    { toFun := fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp x.2⟩,
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, (QuotientGroup.eq_one_iff _).mpr y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hcardH : Fintype.card H = Fintype.card (H.map (QuotientGroup.mk' H₁)) * Fintype.card H₁ := by
    have hmul := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,
      Fintype.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      Fintype.card_congr eRange, Fintype.card_congr eKer.toEquiv, mul_comm] at hmul
    exact hmul.symm
  have hcardG : Fintype.card G = Fintype.card (G ⧸ H₁) * Fintype.card H₁ := by
    have hmul := Subgroup.card_mul_index H₁
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, mul_comm] at hmul
    rw [← hmul]
  have hH₁_pos : (Fintype.card H₁ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := H₁)).ne'
  rw [hcardG, hcardH, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hH₁_pos]

private lemma subgroup_eq_of_quotient_card_le_one {G : Type*} [Group G]
    (H H₁ : Subgroup G) [H₁.Normal] [Fintype (G ⧸ H₁)] (hle : H₁ ≤ H)
    (hcard : Fintype.card (G ⧸ H₁) ≤ 1) : H₁ = H := by
  have hsub : Subsingleton (G ⧸ H₁) := Fintype.card_le_one_iff_subsingleton.mp hcard
  refine le_antisymm hle fun x _ ↦ ?_
  rw [← QuotientGroup.eq_one_iff]; exact Subsingleton.elim _ _

private lemma subgroup_eq_of_quotient_map_eq_bot {G : Type*} [Group G]
    (H H₁ : Subgroup G) [H₁.Normal] (hle : H₁ ≤ H)
    (hbot : H.map (QuotientGroup.mk' H₁) = ⊥) : H₁ = H := by
  refine le_antisymm hle fun x hx ↦ ?_
  have hmem : QuotientGroup.mk' H₁ x ∈ (⊥ : Subgroup (G ⧸ H₁)) :=
    hbot ▸ Subgroup.mem_map_of_mem _ hx
  rwa [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem

private lemma loop_base_case_spec {G S : Type*} [Group G]
    (alg : OracleAlg G (fun _ ↦ S) (Option (Finset G))) (f : G → S)
    (gens : Finset G) (H : Subgroup G) (heqH : Subgroup.closure (gens : Set G) = H)
    (hne_bot : gens.Nonempty → Subgroup.closure (gens : Set G) ≠ ⊥)
    (hrun : alg.run f = if gens.Nonempty then some gens else none) :
    (alg.run f = none ↔ H = ⊥) ∧
    (∀ res : Finset G, alg.run f = some res →
      res.Nonempty ∧ Subgroup.closure (res : Set G) = H) := by
  refine ⟨?_, fun res hres ↦ ?_⟩
  · rw [hrun]; split_ifs with hne
    · simp only [false_iff]; rw [← heqH]; exact hne_bot hne
    · simp only [true_iff]
      rw [← heqH, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, Subgroup.closure_empty]
  · rw [hrun] at hres; split_ifs at hres with hne
    exact ⟨Option.some.inj hres ▸ hne, (Option.some.inj hres) ▸ heqH⟩

private lemma two_le_card_div_of_lt {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [Fintype H] (hlt : H < ⊤) :
    2 ≤ (Fintype.card G : ℝ) / Fintype.card H := by
  have hdvd : Fintype.card H ∣ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have hlt_card : Fintype.card H < Fintype.card G := by
    have h1 := subgroup_card_lt_of_lt hlt
    have htop : Fintype.card (⊤ : Subgroup G) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]
    omega
  have h2_div : 2 ≤ Fintype.card G / Fintype.card H :=
    (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by
      obtain ⟨q, hq_eq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        by_contra hlt_q; rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
        · simp at hq_eq
        · simp at hq_eq; omega
      nlinarith)
  have hdiv_exact : ((Fintype.card G / Fintype.card H : ℕ) : ℝ) =
      (Fintype.card G : ℝ) / Fintype.card H :=
    Nat.cast_div hdvd (by exact_mod_cast (Fintype.card_pos (α := H)).ne')
  rw [← hdiv_exact]; exact_mod_cast h2_div

end Helpers

section AbelianFindSubgroup

/-- Fuel-indexed recursive helper for `Papers.arxiv_2104_14436.findAbelianSubgroupLoop`:
given remaining fuel `steps`, finite abelian group `G`, and generator finset `gens`, queries
`findCollision (G ⧸ H₁) S` via `Quotient.out` and inserts `(Quotient.out q₁)⁻¹ * (Quotient.out q₂)`
until no collision remains or fuel runs out. -/
noncomputable def findAbelianSubgroupAux (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    ℕ → Finset G → OracleAlg G (fun _ ↦ S) (Option (Finset G))
  | 0, gens => OracleAlg.pure (if gens.Nonempty then some gens else none)
  | steps + 1, gens => by
      classical
      exact if _ : 1 < Fintype.card (G ⧸ Subgroup.closure (gens : Set G)) then
        ((findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).comapQuery
          Quotient.out).bind fun res ↦
          match res with
          | some (q₁, q₂) =>
            if _ : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∉ Subgroup.closure (gens : Set G) then
              findAbelianSubgroupAux G S steps
                (insert ((Quotient.out q₁)⁻¹ * Quotient.out q₂) gens)
            else
              OracleAlg.pure (if gens.Nonempty then some gens else none)
          | none => OracleAlg.pure (if gens.Nonempty then some gens else none)
      else
        OracleAlg.pure (if gens.Nonempty then some gens else none)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findAbelianSubgroupAux`. -/
lemma findAbelianSubgroupAux_def (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (steps : ℕ) (gens : Finset G) :
    findAbelianSubgroupAux G S steps gens =
      match steps with
      | 0 => OracleAlg.pure (if gens.Nonempty then some gens else none)
      | steps + 1 => by
          classical
          exact if _ : 1 < Fintype.card (G ⧸ Subgroup.closure (gens : Set G)) then
            ((findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).comapQuery
              Quotient.out).bind fun res ↦
              match res with
              | some (q₁, q₂) =>
                if _ : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∉
                    Subgroup.closure (gens : Set G) then
                  findAbelianSubgroupAux G S steps
                    (insert ((Quotient.out q₁)⁻¹ * Quotient.out q₂) gens)
                else
                  OracleAlg.pure (if gens.Nonempty then some gens else none)
              | none => OracleAlg.pure (if gens.Nonempty then some gens else none)
          else
            OracleAlg.pure (if gens.Nonempty then some gens else none) := by
  cases steps <;> rfl

/-- Recursive loop for `Papers.arxiv_2104_14436.findAbelianSubgroup`, running
`findAbelianSubgroupAux` with fuel `Fintype.card G - Fintype.card (Subgroup.closure gens) + 1`. -/
noncomputable def findAbelianSubgroupLoop (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (gens : Finset G) :
    OracleAlg G (fun _ ↦ S) (Option (Finset G)) :=
  findAbelianSubgroupAux G S
    (Fintype.card G - Fintype.card (Subgroup.closure (gens : Set G)) + 1) gens

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findAbelianSubgroupLoop`. -/
lemma findAbelianSubgroupLoop_def (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (gens : Finset G) :
    findAbelianSubgroupLoop G S gens =
      findAbelianSubgroupAux G S
        (Fintype.card G - Fintype.card (Subgroup.closure (gens : Set G)) + 1) gens := rfl

/-- Deterministic subgroup-finding algorithm for finite abelian groups: iteratively constructs
generators for the hidden subgroup of `G` starting from `gens = ∅`. -/
noncomputable def findAbelianSubgroup (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : OracleAlg G (fun _ ↦ S) (Option (Finset G)) :=
  findAbelianSubgroupLoop G S ∅

/-- Definitional equality `findAbelianSubgroup G S = findAbelianSubgroupLoop G S ∅`. -/
lemma findAbelianSubgroup_def (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    findAbelianSubgroup G S = findAbelianSubgroupLoop G S ∅ := rfl

private lemma findAbelianSubgroupAux_spec {G S : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H : Subgroup G) (f : G → S) (hf : HidesSubgroup f H) :
    ∀ (steps : ℕ) (gens : Finset G),
      Subgroup.closure (gens : Set G) ≤ H →
      (gens.Nonempty → Subgroup.closure (gens : Set G) ≠ ⊥) →
      Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) ≤ steps →
      ((findAbelianSubgroupAux G S steps gens).run f = none ↔ H = ⊥) ∧
      (∀ res : Finset G, (findAbelianSubgroupAux G S steps gens).run f = some res →
        res.Nonempty ∧ Subgroup.closure (res : Set G) = H) ∧
      ((findAbelianSubgroupAux G S steps gens).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) *
          ((Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) : ℕ) + 1) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := by
  classical
  intro steps
  induction steps with
  | zero =>
    intro gens hle hne_bot hlog0
    obtain ⟨h1, h2⟩ := loop_base_case_spec (findAbelianSubgroupAux G S 0 gens) f gens H
      (card_eq_of_le_of_log_div_eq_zero hle hlog0) hne_bot rfl
    refine ⟨h1, h2, ?_⟩
    rw [findAbelianSubgroupAux_def]; simp only [OracleAlg.queries_pure, Nat.cast_zero]; positivity
  | succ steps ih =>
    intro gens hle hne_bot hlog_le
    set C : ℝ := 12 * (1 + Real.sqrt 2) * Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)
    have hq_step : ∀ hcard : 1 < Fintype.card (G ⧸ Subgroup.closure (gens : Set G)),
        (((findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).comapQuery
          Quotient.out).queries f : ℝ) ≤ C := by
      intro hcard; rw [OracleAlg.queries_comapQuery]
      have hq_fc := (thm_fc (G ⧸ Subgroup.closure (gens : Set G)) S hcard
        (H.map (QuotientGroup.mk' (Subgroup.closure (gens : Set G))))
        (quotientOracle f (Subgroup.closure (gens : Set G)))
        (hidesSubgroup_quotientOracle hf hle)).2.2.1 (fun x y ↦ mul_comm x y)
      change ((findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).queries
        (quotientOracle f (Subgroup.closure (gens : Set G))) : ℝ) ≤ _ at hq_fc
      rwa [quotient_subgroup_card_div H (Subgroup.closure (gens : Set G)) hle] at hq_fc
    have hcomp_oracle :
        f ∘ (Quotient.out : G ⧸ Subgroup.closure (gens : Set G) → G) =
          quotientOracle f (Subgroup.closure (gens : Set G)) := by
      ext q; exact (quotientOracle_def f _ q).symm
    by_cases hcard : 1 < Fintype.card (G ⧸ Subgroup.closure (gens : Set G))
    · have hfc := thm_fc (G ⧸ Subgroup.closure (gens : Set G)) S hcard
        (H.map (QuotientGroup.mk' (Subgroup.closure (gens : Set G))))
        (quotientOracle f (Subgroup.closure (gens : Set G)))
        (hidesSubgroup_quotientOracle hf hle)
      cases hrun : (findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).run
          (quotientOracle f (Subgroup.closure (gens : Set G))) with
      | none =>
        have heqH : Subgroup.closure (gens : Set G) = H :=
          subgroup_eq_of_quotient_map_eq_bot H (Subgroup.closure (gens : Set G)) hle
            ((quotientOracle_map_eq_bot_iff hf hle).mp (hfc.1.mp hrun))
        have hrun' : (findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).run
            (f ∘ Quotient.out) = none := by rw [hcomp_oracle]; exact hrun
        have hloop_run : (findAbelianSubgroupAux G S (steps + 1) gens).run f =
            if gens.Nonempty then some gens else none := by
          rw [findAbelianSubgroupAux_def]; dsimp only
          rw [dite_eq_left hcard, OracleAlg.run_bind, OracleAlg.run_comapQuery, hrun']
          simp only [OracleAlg.run_pure]
        have hloop_q : ((findAbelianSubgroupAux G S (steps + 1) gens).queries f : ℝ) ≤ C := by
          rw [findAbelianSubgroupAux_def]; dsimp only
          rw [dite_eq_left hcard, OracleAlg.queries_bind, OracleAlg.run_comapQuery, hrun']
          simp only [OracleAlg.queries_pure, add_zero]; exact hq_step hcard
        obtain ⟨h1, h2⟩ :=
          loop_base_case_spec (findAbelianSubgroupAux G S (steps + 1) gens) f gens H
            heqH hne_bot hloop_run
        refine ⟨h1, h2, ?_⟩
        have hdiv1 : Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G)) = 1 :=
          heqH ▸ Nat.div_self Fintype.card_pos
        rw [hdiv1, Nat.log_one_right, Nat.cast_zero, zero_add, mul_one]; exact hloop_q
      | some q =>
        rcases q with ⟨q₁, q₂⟩
        obtain ⟨hqne, hfq, _⟩ := hfc.2.1 q₁ q₂ hrun
        set g := (Quotient.out q₁)⁻¹ * (Quotient.out q₂)
        have hg_not : g ∉ Subgroup.closure (gens : Set G) := fun hmem ↦ hqne (by
          have hmk := QuotientGroup.eq.mpr hmem
          change Quotient.mk _ (Quotient.out q₁) = Quotient.mk _ (Quotient.out q₂) at hmk
          rwa [Quotient.out_eq, Quotient.out_eq] at hmk)
        have hg_H : g ∈ H := (hf (Quotient.out q₁) (Quotient.out q₂)).mp hfq
        set gens' := insert g gens
        have hle₂ : Subgroup.closure (gens' : Set G) ≤ H := by
          rw [Subgroup.closure_le, Finset.coe_insert]
          exact Set.insert_subset hg_H fun x hx ↦ hle (Subgroup.subset_closure hx)
        have hlt₁₂ : Subgroup.closure (gens : Set G) < Subgroup.closure (gens' : Set G) :=
          closure_insert_lt_of_notMem gens hg_not
        have hdvd12 : Fintype.card (Subgroup.closure (gens : Set G)) ∣
            Fintype.card (Subgroup.closure (gens' : Set G)) := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hlt₁₂.le
        have hdvd2 : Fintype.card (Subgroup.closure (gens' : Set G)) ∣ Fintype.card H := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle₂
        have hlog_step :
            Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens' : Set G))) + 1 ≤
              Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) :=
          nat_log_two_div_succ_le (subgroup_card_lt_of_lt hlt₁₂) hdvd12 hdvd2
            Fintype.card_pos Fintype.card_pos
        obtain ⟨ih_none, ih_some, ih_q⟩ :=
          ih gens' hle₂ (closure_insert_ne_bot gens hg_not) (by omega)
        have hrun' : (findCollision (G ⧸ Subgroup.closure (gens : Set G)) S).run
            (f ∘ Quotient.out) = some (q₁, q₂) := by rw [hcomp_oracle]; exact hrun
        have hloop_run : (findAbelianSubgroupAux G S (steps + 1) gens).run f =
            (findAbelianSubgroupAux G S steps gens').run f := by
          rw [findAbelianSubgroupAux_def]; dsimp only
          rw [dite_eq_left hcard, OracleAlg.run_bind, OracleAlg.run_comapQuery, hrun']
          dsimp only; rw [dite_eq_left hg_not]
        refine ⟨hloop_run ▸ ih_none, hloop_run ▸ ih_some, ?_⟩
        have hq_rec : ((findAbelianSubgroupAux G S (steps + 1) gens).queries f : ℝ) ≤
            C + ((findAbelianSubgroupAux G S steps gens').queries f : ℝ) := by
          rw [findAbelianSubgroupAux_def]; dsimp only
          rw [dite_eq_left hcard, OracleAlg.queries_bind, OracleAlg.run_comapQuery, hrun']
          dsimp only; rw [dite_eq_left hg_not]
          push_cast; exact add_le_add (hq_step hcard) le_rfl
        have hq_bound := mul_log_div_succ_le C (by positivity) (subgroup_card_lt_of_lt hlt₁₂)
          hdvd12 hdvd2 Fintype.card_pos Fintype.card_pos hq_rec
          (ih_q.trans_eq (by simp only [C]; ring))
        exact hq_bound.trans_eq (by simp only [C]; ring)
    · have heqH : Subgroup.closure (gens : Set G) = H :=
        subgroup_eq_of_quotient_card_le_one H (Subgroup.closure (gens : Set G)) hle
          (Nat.le_of_not_lt hcard)
      have hloop_run : (findAbelianSubgroupAux G S (steps + 1) gens).run f =
          if gens.Nonempty then some gens else none := by
        rw [findAbelianSubgroupAux_def]; dsimp only; rw [dite_eq_right hcard]
        simp only [OracleAlg.run_pure]
      have hloop_q : ((findAbelianSubgroupAux G S (steps + 1) gens).queries f : ℝ) = 0 := by
        rw [findAbelianSubgroupAux_def]; dsimp only; rw [dite_eq_right hcard]; simp
      obtain ⟨h1, h2⟩ :=
        loop_base_case_spec (findAbelianSubgroupAux G S (steps + 1) gens) f gens H
          heqH hne_bot hloop_run
      exact ⟨h1, h2, by rw [hloop_q]; positivity⟩

/-- `Papers.arxiv_2104_14436.findAbelianSubgroup` solves the Hidden Subgroup Problem over any
finite abelian group `G` and recovers a non-empty generating set of any nontrivial hidden subgroup
`H` within `12 * (1 + √2) * (Nat.log 2 |H| + 1) * √(|G| / |H|)` queries (and
`36 * (1 + √2) * Real.log |H| * √(|G| / |H|)` queries when `2 ≤ |H|`). -/
theorem thm_abelian_find_hs (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H : Subgroup G) (f : G → S) (hf : HidesSubgroup f H) :
    ((findAbelianSubgroup G S).run f = none ↔ H = ⊥) ∧
    (∀ gens : Finset G, (findAbelianSubgroup G S).run f = some gens →
      gens.Nonempty ∧ Subgroup.closure (gens : Set G) = H) ∧
    ((findAbelianSubgroup G S).queries f : ℝ) ≤
      12 * (1 + Real.sqrt 2) * (Nat.log 2 (Fintype.card H) + 1) *
        Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) ∧
    (2 ≤ Fintype.card H →
      ((findAbelianSubgroup G S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) * Real.log (Fintype.card H) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) := by
  have hlog_le :
      Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure ((∅ : Finset G) : Set G))) ≤
        Fintype.card G - 1 + 1 := by
    rw [card_closure_empty, Nat.div_one]
    exact (Nat.log_mono_right (Fintype.card_subtype_le _)).trans
      ((Nat.log_lt_self 2 Fintype.card_pos.ne').le.trans (by omega))
  obtain ⟨hnone, hsome, hq⟩ := findAbelianSubgroupAux_spec (S := S) H f hf
    (Fintype.card G - 1 + 1) ∅ (by simp) (by simp) hlog_le
  rw [card_closure_empty, Nat.div_one] at hq
  rw [findAbelianSubgroup_def, findAbelianSubgroupLoop_def, card_closure_empty]
  refine ⟨hnone, hsome, hq, fun hm2 ↦ ?_⟩
  have hlog := nat_log_two_add_one_le_three_mul_log (Fintype.card H) hm2
  calc ((findAbelianSubgroupAux G S (Fintype.card G - 1 + 1) ∅).queries f : ℝ)
      ≤ 12 * (1 + Real.sqrt 2) * ((Nat.log 2 (Fintype.card H) : ℝ) + 1) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := hq
    _ ≤ 12 * (1 + Real.sqrt 2) * (3 * Real.log (Fintype.card H)) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
          (Real.sqrt_nonneg _)
    _ = 36 * (1 + Real.sqrt 2) * Real.log (Fintype.card H) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := by ring

end AbelianFindSubgroup

section GeneralFindSubgroup

/-- Fuel-indexed recursive helper for `Papers.arxiv_2104_14436.findSubgroupLoop`: given
remaining fuel `steps`, finite group `G`, and generator finset `gens`, calls
`findNewCollision G S H₁` and inserts `a⁻¹ * b ∉ H₁` until no new collision exists or fuel runs
out. -/
noncomputable def findSubgroupAux (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    ℕ → Finset G → OracleAlg G (fun _ ↦ S) (Option (Finset G))
  | 0, gens => OracleAlg.pure (if gens.Nonempty then some gens else none)
  | steps + 1, gens => by
      classical
      exact (findNewCollision G S (Subgroup.closure (gens : Set G))).bind fun res ↦
        match res with
        | some (a, b) =>
          if _ : a⁻¹ * b ∉ Subgroup.closure (gens : Set G) then
            findSubgroupAux G S steps (insert (a⁻¹ * b) gens)
          else
            OracleAlg.pure (if gens.Nonempty then some gens else none)
        | none => OracleAlg.pure (if gens.Nonempty then some gens else none)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findSubgroupAux`. -/
lemma findSubgroupAux_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (steps : ℕ) (gens : Finset G) :
    findSubgroupAux G S steps gens =
      match steps with
      | 0 => OracleAlg.pure (if gens.Nonempty then some gens else none)
      | steps + 1 => by
          classical
          exact (findNewCollision G S (Subgroup.closure (gens : Set G))).bind fun res ↦
            match res with
            | some (a, b) =>
              if _ : a⁻¹ * b ∉ Subgroup.closure (gens : Set G) then
                findSubgroupAux G S steps (insert (a⁻¹ * b) gens)
              else
                OracleAlg.pure (if gens.Nonempty then some gens else none)
            | none => OracleAlg.pure (if gens.Nonempty then some gens else none) := by
  cases steps <;> rfl

/-- Recursive loop for `Papers.arxiv_2104_14436.findSubgroup`, running `findSubgroupAux` with
fuel `Fintype.card G - Fintype.card (Subgroup.closure gens) + 1`. -/
noncomputable def findSubgroupLoop (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (gens : Finset G) :
    OracleAlg G (fun _ ↦ S) (Option (Finset G)) :=
  findSubgroupAux G S (Fintype.card G - Fintype.card (Subgroup.closure (gens : Set G)) + 1) gens

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findSubgroupLoop`. -/
lemma findSubgroupLoop_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (gens : Finset G) :
    findSubgroupLoop G S gens =
      findSubgroupAux G S
        (Fintype.card G - Fintype.card (Subgroup.closure (gens : Set G)) + 1) gens := rfl

/-- Deterministic subgroup-finding algorithm: iteratively constructs generators for the hidden
subgroup of `G` starting from `gens = ∅`. -/
noncomputable def findSubgroup (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : OracleAlg G (fun _ ↦ S) (Option (Finset G)) :=
  findSubgroupLoop G S ∅

/-- Definitional equality `findSubgroup G S = findSubgroupLoop G S ∅`. -/
lemma findSubgroup_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    findSubgroup G S = findSubgroupLoop G S ∅ := rfl

private lemma disjoint_of_card_inf_eq_one {G : Type*} [Group G]
    (G₀ H H₁ : Subgroup G) (hle : H₁ ≤ H) [Fintype ↥(G₀ ⊓ H)]
    (hinf : Fintype.card ↥(G₀ ⊓ H) = 1) :
    G₀ ⊓ H₁ = ⊥ := by
  have hsub : Subsingleton ↥(G₀ ⊓ H) := Fintype.card_le_one_iff_subsingleton.mp hinf.le
  rw [eq_bot_iff]; intro x hx
  exact Subtype.ext_iff.mp (Subsingleton.elim (⟨x, ⟨hx.1, hle hx.2⟩⟩ : ↥(G₀ ⊓ H)) 1)

private lemma findSubgroupAux_spec {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H : Subgroup G) (f : G → S) (hf : HidesSubgroup f H)
    (G₀ : Subgroup G) (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : Fintype.card ↥(G₀ ⊓ H) = 1) :
    ∀ (steps : ℕ) (gens : Finset G),
      Subgroup.closure (gens : Set G) ≤ H →
      (gens.Nonempty → Subgroup.closure (gens : Set G) ≠ ⊥) →
      Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) ≤ steps →
      ((findSubgroupAux G S steps gens).run f = none ↔ H = ⊥) ∧
      (∀ res : Finset G, (findSubgroupAux G S steps gens).run f = some res →
        res.Nonempty ∧ Subgroup.closure (res : Set G) = H) ∧
      ∀ Q : ℝ, 0 ≤ Q →
        (∀ K : Subgroup G, K ≤ H → ((findNewCollision G S K).queries f : ℝ) ≤ Q) →
        ((findSubgroupAux G S steps gens).queries f : ℝ) ≤
          Q * ((Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) : ℕ) +
            1) := by
  classical
  intro steps
  induction steps with
  | zero =>
    intro gens hle hne_bot hlog0
    obtain ⟨h1, h2⟩ := loop_base_case_spec (findSubgroupAux G S 0 gens) f gens H
      (card_eq_of_le_of_log_div_eq_zero hle hlog0) hne_bot rfl
    refine ⟨h1, h2, fun Q hQ _ ↦ ?_⟩
    rw [findSubgroupAux_def]; simp only [OracleAlg.queries_pure, Nat.cast_zero]; positivity
  | succ steps ih =>
    intro gens hle hne_bot hlog_le
    have hinf₁ : G₀ ⊓ Subgroup.closure (gens : Set G) = ⊥ :=
      disjoint_of_card_inf_eq_one G₀ H (Subgroup.closure (gens : Set G)) hle hG₀_inf
    have hfnc := thm_fnc G S H (Subgroup.closure (gens : Set G)) hle f hf G₀ hG₀_card hinf₁
    by_cases heq : Subgroup.closure (gens : Set G) = H
    · have hnone : (findNewCollision G S (Subgroup.closure (gens : Set G))).run f = none :=
        hfnc.2.1 heq
      have hloop_run : (findSubgroupAux G S (steps + 1) gens).run f =
          if gens.Nonempty then some gens else none := by
        rw [findSubgroupAux_def]; dsimp only; rw [OracleAlg.run_bind, hnone]
        simp only [OracleAlg.run_pure]
      obtain ⟨h1, h2⟩ := loop_base_case_spec (findSubgroupAux G S (steps + 1) gens) f gens H
        heq hne_bot hloop_run
      refine ⟨h1, h2, fun Q _ hstep ↦ ?_⟩
      have hdiv1 : Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G)) = 1 :=
        heq ▸ Nat.div_self Fintype.card_pos
      rw [hdiv1, Nat.log_one_right, Nat.cast_zero, zero_add, mul_one, findSubgroupAux_def]
      dsimp only; rw [OracleAlg.queries_bind, hnone]; simp only [OracleAlg.queries_pure, add_zero]
      exact hstep (Subgroup.closure (gens : Set G)) hle
    · have hlt : Subgroup.closure (gens : Set G) < H := lt_of_le_of_ne hle heq
      obtain ⟨a, b, hab, hfab, hab_not⟩ := hfnc.2.2.1 hlt
      set g := a⁻¹ * b
      have hg_H : g ∈ H := (hf a b).mp hfab
      set gens' := insert g gens
      have hle₂ : Subgroup.closure (gens' : Set G) ≤ H := by
        rw [Subgroup.closure_le, Finset.coe_insert]
        exact Set.insert_subset hg_H fun x hx ↦ hle (Subgroup.subset_closure hx)
      have hlt₁₂ : Subgroup.closure (gens : Set G) < Subgroup.closure (gens' : Set G) :=
        closure_insert_lt_of_notMem gens hab_not
      have hdvd12 : Fintype.card (Subgroup.closure (gens : Set G)) ∣
          Fintype.card (Subgroup.closure (gens' : Set G)) := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hlt₁₂.le
      have hdvd2 : Fintype.card (Subgroup.closure (gens' : Set G)) ∣ Fintype.card H := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle₂
      have hlog_step :
          Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens' : Set G))) + 1 ≤
            Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure (gens : Set G))) :=
        nat_log_two_div_succ_le (subgroup_card_lt_of_lt hlt₁₂) hdvd12 hdvd2
          Fintype.card_pos Fintype.card_pos
      obtain ⟨ih_none, ih_some, ih_q⟩ :=
        ih gens' hle₂ (closure_insert_ne_bot gens hab_not) (by omega)
      have hloop_run : (findSubgroupAux G S (steps + 1) gens).run f =
          (findSubgroupAux G S steps gens').run f := by
        rw [findSubgroupAux_def]; dsimp only; rw [OracleAlg.run_bind, hab]
        dsimp only; rw [dite_eq_left hab_not]
      refine ⟨hloop_run ▸ ih_none, hloop_run ▸ ih_some, fun Q hQ hstep ↦ ?_⟩
      have hq_rec : ((findSubgroupAux G S (steps + 1) gens).queries f : ℝ) ≤
          Q + ((findSubgroupAux G S steps gens').queries f : ℝ) := by
        rw [findSubgroupAux_def]; dsimp only; rw [OracleAlg.queries_bind, hab]
        dsimp only; rw [dite_eq_left hab_not]
        push_cast; exact add_le_add (hstep (Subgroup.closure (gens : Set G)) hle) le_rfl
      exact mul_log_div_succ_le Q hQ (subgroup_card_lt_of_lt hlt₁₂) hdvd12 hdvd2
        Fintype.card_pos Fintype.card_pos hq_rec (ih_q Q hQ hstep)

/-- When `f : G → S` hides `H : Subgroup G` and `G` admits a subgroup `G₀` of order `|G| / |H|`
with `|G₀ ⊓ H| = 1`, `Papers.arxiv_2104_14436.findSubgroup` recovers `H` within:
- `12 * (1 + √2) * (Nat.log 2 |H| + 1) * √(|G| / |H|)` (and `36 * (1 + √2) * Real.log |H| *
  √(|G| / |H|)` for `2 ≤ |H|`) queries when `G` is abelian, and
- `36 * (Nat.log 2 |H| + 1) * √((|G| / |H|) * max (Real.log (|G| / |H|)) 1)` (and
  `156 * Real.log |H| * √((|G| / |H|) * Real.log (|G| / |H|))` for `2 ≤ |H|, H < ⊤`) queries in
  general. -/
theorem thm_find_hs (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (H : Subgroup G) (f : G → S) (hf : HidesSubgroup f H)
    (G₀ : Subgroup G) (hG₀_card : Fintype.card G₀ = Fintype.card G / Fintype.card H)
    (hG₀_inf : Fintype.card ↥(G₀ ⊓ H) = 1) :
    ((findSubgroup G S).run f = none ↔ H = ⊥) ∧
    (∀ gens : Finset G, (findSubgroup G S).run f = some gens →
      gens.Nonempty ∧ Subgroup.closure (gens : Set G) = H) ∧
    ((∀ x y : G, x * y = y * x) →
      ((findSubgroup G S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) * (Nat.log 2 (Fintype.card H) + 1) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) ∧
    ((∀ x y : G, x * y = y * x) → 2 ≤ Fintype.card H →
      ((findSubgroup G S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) * Real.log (Fintype.card H) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) ∧
    (((findSubgroup G S).queries f : ℝ) ≤
      36 * (Nat.log 2 (Fintype.card H) + 1) *
        Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
          max (Real.log ((Fintype.card G : ℝ) / Fintype.card H)) 1)) ∧
    (2 ≤ Fintype.card H → H < ⊤ →
      ((findSubgroup G S).queries f : ℝ) ≤
        156 * Real.log (Fintype.card H) *
          Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
            Real.log ((Fintype.card G : ℝ) / Fintype.card H))) := by
  have hG₀_ub : (Fintype.card G₀ : ℝ) ≤ 1 * (Fintype.card G : ℝ) / Fintype.card H := by
    rw [hG₀_card, one_mul]; exact Nat.cast_div_le
  have hlog_le :
      Nat.log 2 (Fintype.card H / Fintype.card (Subgroup.closure ((∅ : Finset G) : Set G))) ≤
        Fintype.card G - 1 + 1 := by
    rw [card_closure_empty, Nat.div_one]
    exact (Nat.log_mono_right (Fintype.card_subtype_le _)).trans
      ((Nat.log_lt_self 2 Fintype.card_pos.ne').le.trans (by omega))
  obtain ⟨hnone, hsome, hq⟩ := findSubgroupAux_spec (S := S) H f hf G₀
    (le_of_eq hG₀_card.symm) hG₀_inf (Fintype.card G - 1 + 1) ∅ (by simp) (by simp) hlog_le
  rw [card_closure_empty, Nat.div_one] at hq
  rw [findSubgroup_def, findSubgroupLoop_def, card_closure_empty]
  have hab_bound : (∀ x y : G, x * y = y * x) →
      ((findSubgroupAux G S (Fintype.card G - 1 + 1) ∅).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) * (Nat.log 2 (Fintype.card H) + 1) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := by
    intro hcomm
    have hstep := hq (12 * (1 + Real.sqrt 2) * Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H))
      (by positivity) fun K hK ↦ by
        simpa using ((thm_fnc G S H K hK f hf G₀ (le_of_eq hG₀_card.symm)
          (disjoint_of_card_inf_eq_one G₀ H K hK hG₀_inf)).2.2.2 1 le_rfl hG₀_ub).1 hcomm
    exact hstep.trans_eq (by ring)
  refine ⟨hnone, hsome, hab_bound, fun hcomm hm2 ↦ ?_, ?_, fun hm2 hH_lt ↦ ?_⟩
  · have hlog := nat_log_two_add_one_le_three_mul_log (Fintype.card H) hm2
    calc ((findSubgroupAux G S (Fintype.card G - 1 + 1) ∅).queries f : ℝ)
        ≤ 12 * (1 + Real.sqrt 2) * ((Nat.log 2 (Fintype.card H) : ℝ) + 1) *
            Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := hab_bound hcomm
      _ ≤ 12 * (1 + Real.sqrt 2) * (3 * Real.log (Fintype.card H)) *
            Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
            (Real.sqrt_nonneg _)
      _ = 36 * (1 + Real.sqrt 2) * Real.log (Fintype.card H) *
            Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := by ring
  · have hstep := hq (36 * Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
        max (Real.log ((Fintype.card G : ℝ) / Fintype.card H)) 1)) (by positivity) fun K hK ↦ by
      simpa using ((thm_fnc G S H K hK f hf G₀ (le_of_eq hG₀_card.symm)
        (disjoint_of_card_inf_eq_one G₀ H K hK hG₀_inf)).2.2.2 1 le_rfl hG₀_ub).2.1
    exact hstep.trans_eq (by ring)
  · have h2_real : 2 ≤ 1 * (Fintype.card G : ℝ) / Fintype.card H := by
      rw [one_mul]; exact two_le_card_div_of_lt hH_lt
    have hstep := hq (52 * Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
        Real.log ((Fintype.card G : ℝ) / Fintype.card H))) (by positivity) fun K hK ↦ by
      simpa using ((thm_fnc G S H K hK f hf G₀ (le_of_eq hG₀_card.symm)
        (disjoint_of_card_inf_eq_one G₀ H K hK hG₀_inf)).2.2.2 1 le_rfl hG₀_ub).2.2 h2_real
    have hlog := nat_log_two_add_one_le_three_mul_log (Fintype.card H) hm2
    calc ((findSubgroupAux G S (Fintype.card G - 1 + 1) ∅).queries f : ℝ)
        ≤ 52 * Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
            Real.log ((Fintype.card G : ℝ) / Fintype.card H)) *
            ((Nat.log 2 (Fintype.card H) : ℝ) + 1) := hstep
      _ = 52 * ((Nat.log 2 (Fintype.card H) : ℝ) + 1) *
            Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
              Real.log ((Fintype.card G : ℝ) / Fintype.card H)) := by ring
      _ ≤ 52 * (3 * Real.log (Fintype.card H)) *
            Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
              Real.log ((Fintype.card G : ℝ) / Fintype.card H)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num))
            (Real.sqrt_nonneg _)
      _ = 156 * Real.log (Fintype.card H) *
            Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
              Real.log ((Fintype.card G : ℝ) / Fintype.card H)) := by ring

end GeneralFindSubgroup

section ProductCorollaries

/-- Complementary-subgroup specialization of `Papers.arxiv_2104_14436.thm_find_hs`: whenever
`H.IsComplement' K` in a finite group `G`, `Papers.arxiv_2104_14436.findSubgroup` recovers `H`
within the same query bounds. -/
theorem thm_find_hs_of_isComplement' (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S]
    {H K : Subgroup G} (hcomp : H.IsComplement' K) (f : G → S) (hf : HidesSubgroup f H) :
    ((findSubgroup G S).run f = none ↔ H = ⊥) ∧
    (∀ gens : Finset G, (findSubgroup G S).run f = some gens →
      gens.Nonempty ∧ Subgroup.closure (gens : Set G) = H) ∧
    ((∀ x y : G, x * y = y * x) →
      ((findSubgroup G S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) * (Nat.log 2 (Fintype.card H) + 1) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) ∧
    ((∀ x y : G, x * y = y * x) → 2 ≤ Fintype.card H →
      ((findSubgroup G S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) * Real.log (Fintype.card H) *
          Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) ∧
    (((findSubgroup G S).queries f : ℝ) ≤
      36 * (Nat.log 2 (Fintype.card H) + 1) *
        Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
          max (Real.log ((Fintype.card G : ℝ) / Fintype.card H)) 1)) ∧
    (2 ≤ Fintype.card H → H < ⊤ →
      ((findSubgroup G S).queries f : ℝ) ≤
        156 * Real.log (Fintype.card H) *
          Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
            Real.log ((Fintype.card G : ℝ) / Fintype.card H))) := by
  obtain ⟨hK_card, hK_inf⟩ := hcomp.card_eq_div_and_inf_eq_bot
  exact thm_find_hs G S H f hf K hK_card (card_eq_one_of_eq_bot hK_inf)

/-- Bicrossed / Zappa–Szép product specialization of `Papers.arxiv_2104_14436.thm_find_hs`: for
any matched pair `M : MatchedPair H K`, `Papers.arxiv_2104_14436.findSubgroup` recovers
`(ZappaSzepProduct.inl M).range` within the same query bounds. -/
theorem thm_find_hs_of_zappaSzepProduct {H K S : Type*} [Group H] [Group K]
    (M : MatchedPair H K) [Fintype (ZappaSzepProduct M)]
    [DecidableEq (ZappaSzepProduct M)] [DecidableEq S]
    (f : ZappaSzepProduct M → S) (hf : HidesSubgroup f (ZappaSzepProduct.inl M).range) :
    ((findSubgroup (ZappaSzepProduct M) S).run f = none ↔ (ZappaSzepProduct.inl M).range = ⊥) ∧
    (∀ gens : Finset (ZappaSzepProduct M),
      (findSubgroup (ZappaSzepProduct M) S).run f = some gens →
        gens.Nonempty ∧ Subgroup.closure (gens : Set (ZappaSzepProduct M)) =
          (ZappaSzepProduct.inl M).range) ∧
    ((∀ x y : ZappaSzepProduct M, x * y = y * x) →
      ((findSubgroup (ZappaSzepProduct M) S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) * (Nat.log 2 (Fintype.card (ZappaSzepProduct.inl M).range) + 1) *
          Real.sqrt ((Fintype.card (ZappaSzepProduct M) : ℝ) /
            Fintype.card (ZappaSzepProduct.inl M).range)) ∧
    ((∀ x y : ZappaSzepProduct M, x * y = y * x) →
      2 ≤ Fintype.card (ZappaSzepProduct.inl M).range →
      ((findSubgroup (ZappaSzepProduct M) S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) * Real.log (Fintype.card (ZappaSzepProduct.inl M).range) *
          Real.sqrt ((Fintype.card (ZappaSzepProduct M) : ℝ) /
            Fintype.card (ZappaSzepProduct.inl M).range)) ∧
    (((findSubgroup (ZappaSzepProduct M) S).queries f : ℝ) ≤
      36 * (Nat.log 2 (Fintype.card (ZappaSzepProduct.inl M).range) + 1) *
        Real.sqrt (((Fintype.card (ZappaSzepProduct M) : ℝ) /
          Fintype.card (ZappaSzepProduct.inl M).range) *
          max (Real.log ((Fintype.card (ZappaSzepProduct M) : ℝ) /
            Fintype.card (ZappaSzepProduct.inl M).range)) 1)) ∧
    (2 ≤ Fintype.card (ZappaSzepProduct.inl M).range →
      (ZappaSzepProduct.inl M).range < ⊤ →
      ((findSubgroup (ZappaSzepProduct M) S).queries f : ℝ) ≤
        156 * Real.log (Fintype.card (ZappaSzepProduct.inl M).range) *
          Real.sqrt (((Fintype.card (ZappaSzepProduct M) : ℝ) /
            Fintype.card (ZappaSzepProduct.inl M).range) *
            Real.log ((Fintype.card (ZappaSzepProduct M) : ℝ) /
              Fintype.card (ZappaSzepProduct.inl M).range))) :=
  thm_find_hs_of_isComplement' (ZappaSzepProduct M) S
    (ZappaSzepProduct.isComplement'_range_inl_range_inr M) f hf

private lemma isComplement'_semidirect_inl_inr {H K : Type*} [Group H] [Group K]
    (φ : K →* MulAut H) :
    (SemidirectProduct.inl : H →* H ⋊[φ] K).range.IsComplement'
      (SemidirectProduct.inr : K →* H ⋊[φ] K).range := by
  rw [Subgroup.IsComplement', Subgroup.isComplement_iff_bijective]
  refine ⟨?_, fun x ↦ ⟨(⟨SemidirectProduct.inl x.left, ⟨x.left, rfl⟩⟩,
    ⟨SemidirectProduct.inr x.right, ⟨x.right, rfl⟩⟩), by simp⟩⟩
  rintro ⟨⟨a, h, rfl⟩, ⟨b, k, rfl⟩⟩ ⟨⟨a', h', rfl⟩, ⟨b', k', rfl⟩⟩ hab
  simp only [← SemidirectProduct.mk_eq_inl_mul_inr, SemidirectProduct.ext_iff] at hab
  rw [hab.1, hab.2]

/-- Semidirect product specialization of `Papers.arxiv_2104_14436.thm_find_hs`: for any finite
semidirect product `H ⋊[φ] K`, `Papers.arxiv_2104_14436.findSubgroup` recovers the normal factor
`SemidirectProduct.inl.range` within the same query bounds. -/
theorem thm_find_hs_of_semidirectProduct {H K S : Type*} [Group H] [Group K]
    (φ : K →* MulAut H) [Fintype (H ⋊[φ] K)] [DecidableEq (H ⋊[φ] K)] [DecidableEq S]
    (f : H ⋊[φ] K → S)
    (hf : HidesSubgroup f (SemidirectProduct.inl : H →* H ⋊[φ] K).range) :
    ((findSubgroup (H ⋊[φ] K) S).run f = none ↔
      (SemidirectProduct.inl : H →* H ⋊[φ] K).range = ⊥) ∧
    (∀ gens : Finset (H ⋊[φ] K), (findSubgroup (H ⋊[φ] K) S).run f = some gens →
      gens.Nonempty ∧ Subgroup.closure (gens : Set (H ⋊[φ] K)) =
        (SemidirectProduct.inl : H →* H ⋊[φ] K).range) ∧
    ((∀ x y : H ⋊[φ] K, x * y = y * x) →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) *
          (Nat.log 2 (Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) + 1) *
          Real.sqrt ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range)) ∧
    ((∀ x y : H ⋊[φ] K, x * y = y * x) →
      2 ≤ Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) *
          Real.log (Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) *
          Real.sqrt ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range)) ∧
    (((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
      36 *
        (Nat.log 2 (Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) + 1) *
        Real.sqrt (((Fintype.card (H ⋊[φ] K) : ℝ) /
          Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) *
          max (Real.log ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range)) 1)) ∧
    (2 ≤ Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range →
      (SemidirectProduct.inl : H →* H ⋊[φ] K).range < ⊤ →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        156 *
          Real.log (Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) *
          Real.sqrt (((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range) *
            Real.log ((Fintype.card (H ⋊[φ] K) : ℝ) /
              Fintype.card (SemidirectProduct.inl : H →* H ⋊[φ] K).range))) :=
  thm_find_hs_of_isComplement' (H ⋊[φ] K) S (isComplement'_semidirect_inl_inr φ) f hf

/-- Complementary-normal-factor semidirect product specialization of
`Papers.arxiv_2104_14436.thm_find_hs`: for any finite semidirect product `H ⋊[φ] K`,
`Papers.arxiv_2104_14436.findSubgroup` recovers the right factor `SemidirectProduct.inr.range`
(using the normal complement `SemidirectProduct.inl.range`) within the same query bounds. -/
theorem thm_find_hs_of_semidirectProduct_inr {H K S : Type*} [Group H] [Group K]
    (φ : K →* MulAut H) [Fintype (H ⋊[φ] K)] [DecidableEq (H ⋊[φ] K)] [DecidableEq S]
    (f : H ⋊[φ] K → S)
    (hf : HidesSubgroup f (SemidirectProduct.inr : K →* H ⋊[φ] K).range) :
    ((findSubgroup (H ⋊[φ] K) S).run f = none ↔
      (SemidirectProduct.inr : K →* H ⋊[φ] K).range = ⊥) ∧
    (∀ gens : Finset (H ⋊[φ] K), (findSubgroup (H ⋊[φ] K) S).run f = some gens →
      gens.Nonempty ∧ Subgroup.closure (gens : Set (H ⋊[φ] K)) =
        (SemidirectProduct.inr : K →* H ⋊[φ] K).range) ∧
    ((∀ x y : H ⋊[φ] K, x * y = y * x) →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) *
          (Nat.log 2 (Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) + 1) *
          Real.sqrt ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range)) ∧
    ((∀ x y : H ⋊[φ] K, x * y = y * x) →
      2 ≤ Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) *
          Real.log (Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) *
          Real.sqrt ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range)) ∧
    (((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
      36 *
        (Nat.log 2 (Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) + 1) *
        Real.sqrt (((Fintype.card (H ⋊[φ] K) : ℝ) /
          Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) *
          max (Real.log ((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range)) 1)) ∧
    (2 ≤ Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range →
      (SemidirectProduct.inr : K →* H ⋊[φ] K).range < ⊤ →
      ((findSubgroup (H ⋊[φ] K) S).queries f : ℝ) ≤
        156 *
          Real.log (Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) *
          Real.sqrt (((Fintype.card (H ⋊[φ] K) : ℝ) /
            Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range) *
            Real.log ((Fintype.card (H ⋊[φ] K) : ℝ) /
              Fintype.card (SemidirectProduct.inr : K →* H ⋊[φ] K).range))) :=
  thm_find_hs_of_isComplement' (H ⋊[φ] K) S (isComplement'_semidirect_inl_inr φ).symm f hf

end ProductCorollaries

section ConcreteWitnesses

/-- Concrete non-normal Zappa–Szép witness on `Equiv.Perm (Fin 4)` (`S₄`, order `24`):
`Equiv.Perm (Fin 4) = stabThree · cycleFourSubgroup` where neither `stabThree` (order `6`) nor
`cycleFourSubgroup` (order `4`) is normal, and `Papers.arxiv_2104_14436.findSubgroup` recovers
`stabThree` from `fun σ ↦ σ 3` within the `thm_find_hs` query bound. -/
theorem witness_perm4_zappaSzep_findSubgroup :
    let f : Equiv.Perm (Fin 4) → Fin 4 := fun σ ↦ σ 3
    HidesSubgroup f ZappaSzepProduct.stabThree ∧
      ¬ ZappaSzepProduct.stabThree.Normal ∧
      ¬ ZappaSzepProduct.cycleFourSubgroup.Normal ∧
      (∃ gens : Finset (Equiv.Perm (Fin 4)),
        (findSubgroup (Equiv.Perm (Fin 4)) (Fin 4)).run f = some gens ∧
          gens.Nonempty ∧
          Subgroup.closure (gens : Set (Equiv.Perm (Fin 4))) = ZappaSzepProduct.stabThree) ∧
      ((findSubgroup (Equiv.Perm (Fin 4)) (Fin 4)).queries f : ℝ) ≤
        156 * Real.log 6 * Real.sqrt (4 * Real.log 4) := by
  intro f
  have hf : HidesSubgroup f ZappaSzepProduct.stabThree := by
    intro σ τ
    rw [ZappaSzepProduct.mem_stabThree_iff, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq, eq_comm]
  have hcomp := ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup
  have hcard24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard4 : Fintype.card ZappaSzepProduct.cycleFourSubgroup = 4 := by
    have h4 : ZappaSzepProduct.permFinFourCycle ^ 4 = 1 := by
      ext i; fin_cases i <;> simp [pow_succ]
    have hord : orderOf ZappaSzepProduct.permFinFourCycle = 4 := by
      refine orderOf_eq_of_pow_and_pow_div_prime h4 fun p hp hdiv ↦ ?_
      have hdiv' : p ∣ 2 ^ 2 := by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hdiv
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hdiv')
      subst hp2; intro heq
      have h0 := congr_arg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) heq
      simp [pow_succ] at h0
    rw [ZappaSzepProduct.cycleFourSubgroup_def, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  have hcard6 : Fintype.card ZappaSzepProduct.stabThree = 6 := by
    have hmul : Fintype.card ZappaSzepProduct.stabThree *
        Fintype.card ZappaSzepProduct.cycleFourSubgroup = Fintype.card (Equiv.Perm (Fin 4)) := by
      simpa [Nat.card_eq_fintype_card] using hcomp.card_mul_card
    rw [hcard4, hcard24] at hmul; omega
  have hne_bot : ZappaSzepProduct.stabThree ≠ ⊥ := fun hbot ↦ by
    have hmem : Equiv.swap (0 : Fin 4) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 4))) :=
      hbot ▸ (by rw [ZappaSzepProduct.mem_stabThree_iff]; decide :
        Equiv.swap (0 : Fin 4) 1 ∈ ZappaSzepProduct.stabThree)
    rw [Subgroup.mem_bot] at hmem
    exact absurd (Equiv.ext_iff.mp hmem 0) (by decide)
  have hlt_top : ZappaSzepProduct.stabThree < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hmem : ZappaSzepProduct.permFinFourCycle ∈ ZappaSzepProduct.stabThree :=
      htop ▸ Subgroup.mem_top _
    rw [ZappaSzepProduct.mem_stabThree_iff] at hmem
    simp at hmem
  obtain ⟨hnone, hsome, _, _, _, hq⟩ := thm_find_hs_of_isComplement' (Equiv.Perm (Fin 4)) (Fin 4)
    hcomp f hf
  obtain ⟨gens, hgens⟩ := Option.ne_none_iff_exists'.mp (mt hnone.mp hne_bot)
  have hq_bound := hq (by omega) hlt_top
  rw [hcard24, hcard6] at hq_bound
  have hdiv4 : ((24 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 4 := by norm_num
  rw [hdiv4] at hq_bound
  exact ⟨hf, ZappaSzepProduct.not_normal_stabThree, ZappaSzepProduct.not_normal_cycleFourSubgroup,
    ⟨gens, hgens, hsome gens hgens⟩, hq_bound⟩

/-- Concrete abelian subgroup-finding witness on `Multiplicative (ZMod 4 × ZMod 2)` (order `8`):
`Papers.arxiv_2104_14436.findAbelianSubgroup` recovers the nontrivial order-`2` hidden subgroup
of `fun x ↦ (Multiplicative.toAdd x).1` within the `thm_abelian_find_hs` query bound. -/
theorem witness_zmod4_prod_zmod2_findAbelianSubgroup :
    let G := Multiplicative (ZMod 4 × ZMod 2)
    let f : G → ZMod 4 := fun x ↦ (Multiplicative.toAdd x).1
    let H : Subgroup G :=
      { carrier := {x : G | (Multiplicative.toAdd x).1 = 0}
        mul_mem' := @fun a b ha hb ↦ by
          change (Multiplicative.toAdd (a * b)).1 = 0
          rw [toAdd_mul, Prod.fst_add, ha, hb, add_zero]
        one_mem' := by simp
        inv_mem' := @fun a ha ↦ by
          change (Multiplicative.toAdd a⁻¹).1 = 0
          rw [toAdd_inv, Prod.fst_neg, ha, neg_zero] }
    HidesSubgroup f H ∧
      (∃ gens : Finset G,
        (findAbelianSubgroup G (ZMod 4)).run f = some gens ∧
          gens.Nonempty ∧ Subgroup.closure (gens : Set G) = H) ∧
      ((findAbelianSubgroup G (ZMod 4)).queries f : ℝ) ≤
        36 * (1 + Real.sqrt 2) * Real.log 2 * Real.sqrt 4 := by
  intro G f H
  have hf : HidesSubgroup f H := fun x y ↦ by
    change (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 ↔
      (Multiplicative.toAdd (x⁻¹ * y)).1 = 0
    rw [toAdd_mul, toAdd_inv, Prod.fst_add, Prod.fst_neg, neg_add_eq_zero, eq_comm]
  have hne_bot : H ≠ ⊥ := fun hbot ↦ by
    have hmem : Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) ∈ H := by
      change (Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)))).1 = 0
      simp
    rw [hbot, Subgroup.mem_bot] at hmem
    have h01 := congrArg Multiplicative.toAdd hmem
    revert h01; decide
  have hcard8 : Fintype.card G = 8 := by decide
  have hcardH : Fintype.card H = 2 := by
    let eH : H ≃ ZMod 2 :=
      { toFun := fun x ↦ (Multiplicative.toAdd x.1).2
        invFun := fun b ↦ ⟨Multiplicative.ofAdd ((0 : ZMod 4), b), by
          change (Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ZMod 4), b))).1 = 0
          simp⟩
        left_inv := fun ⟨x, hx⟩ ↦
          Subtype.ext (Multiplicative.toAdd.injective (Prod.ext hx.symm rfl))
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eH, ZMod.card]
  obtain ⟨hnone, hsome, _, hq⟩ := thm_abelian_find_hs G (ZMod 4) H f hf
  obtain ⟨gens, hgens⟩ := Option.ne_none_iff_exists'.mp (mt hnone.mp hne_bot)
  have hq_bound := hq (by omega)
  rw [hcard8, hcardH] at hq_bound
  have hdiv4 : ((8 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 4 := by norm_num
  rw [hdiv4] at hq_bound
  exact ⟨hf, ⟨gens, hgens, hsome gens hgens⟩, hq_bound⟩

end ConcreteWitnesses

end Papers.arxiv_2104_14436
