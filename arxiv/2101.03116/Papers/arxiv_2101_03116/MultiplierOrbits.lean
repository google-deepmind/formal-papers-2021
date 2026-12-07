module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.FinSeq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Multiplier Orbits and Order-3 Subgroups of `(ZMod ℓ)ˣ`

Formalizes the order-`3` multiplier-subgroup theory, constructive triple classification, nonzero
multiplicative `H`-orbits, mod-`3` orbit counting (`orbitCountMod3`), structural list combinators,
and kernel-reducible tournament merge sort (`sortDedupNat`) for `arXiv:2101.03116v3` under standard
Lean axioms.

## Source Correspondence

- Section 2 (`main.tex`, lines 310–312): cyclicity and residue-class property `h ≡ 1 (mod 3)` of
  order-`3` subgroups `H ≤ (ZMod ℓ)ˣ` when `3 ∣ ℓ` (`isCyclic_and_mod_three_of_card_three`), and
  constancy of `x mod 3` along `H`-orbits (`val_mul_mod_three_eq`).
- Section 4 (`main.tex`, lines 457–740): constructive order-`3` subgroup builder and
  classification (`checkOrder3Triple`, `subgroupOfOrder3Triple`,
  `order3Subgroup_iff_exists_mem_listOrder3Triples`), nonzero orbit decomposition
  (`orbitOfUnitSubgroup`, `nonzeroOrbits`, `orbitCountMod3`), structural list helpers, and sorted
  deduplication (`sortDedupNat`).
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq

/-! ### Order-3 Subgroups of `(ZMod ℓ)ˣ` and Mod-3 Orbit Constancy -/

/-- If `3 ∣ ℓ` and `H` is a subgroup of `(ZMod ℓ)ˣ` of cardinality `3`, then `H` is cyclic and
every element of `H` is congruent to `1` modulo `3`. -/
theorem isCyclic_and_mod_three_of_card_three {ℓ : ℕ} [NeZero ℓ] (hdvd : 3 ∣ ℓ)
    (H : Subgroup (ZMod ℓ)ˣ) [Fintype H] (hcard : Fintype.card H = 3) :
    IsCyclic H ∧ ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val % 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨isCyclic_of_prime_card (p := 3) (by rw [Nat.card_eq_fintype_card, hcard]), fun h hh ↦ ?_⟩
  have hle : 3 ≤ ℓ := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne ℓ)) hdvd
  have hu3 : (⟨h, hh⟩ : H) ^ 3 = 1 := hcard ▸ pow_card_eq_one
  have hz3 : (((h : (ZMod ℓ)ˣ) : ZMod ℓ) ^ 3) = 1 := by
    simpa using congrArg (fun x : H ↦ ((x.1 : (ZMod ℓ)ˣ) : ZMod ℓ)) hu3
  set v := ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val
  have hv_cast : ((v ^ 3 : ℕ) : ZMod ℓ) = 1 := by
    rw [Nat.cast_pow, ZMod.natCast_zmod_val]; exact hz3
  have hv_mod_l : (v ^ 3) % ℓ = 1 := by
    have hval := congrArg ZMod.val hv_cast
    rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at hval
  have hv_mod3 : ((v % 3) ^ 3) % 3 = 1 := by
    rw [← Nat.pow_mod, ← Nat.mod_mod_of_dvd (v ^ 3) hdvd, hv_mod_l]
  rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h1 | h2
  · rw [h0] at hv_mod3; norm_num at hv_mod3
  · exact h1
  · rw [h2] at hv_mod3; norm_num at hv_mod3

/-- Multiplying `x : ZMod ℓ` by `h ∈ H` preserves `.val % 3` when `3 ∣ ℓ` and `H ≡ 1 (mod 3)`. -/
theorem val_mul_mod_three_eq {ℓ : ℕ} (hdvd : 3 ∣ ℓ) (H : Subgroup (ZMod ℓ)ˣ)
    (hmod : ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val % 3 = 1)
    {h : (ZMod ℓ)ˣ} (hh : h ∈ H) (x : ZMod ℓ) :
    (((h : (ZMod ℓ)ˣ) : ZMod ℓ) * x).val % 3 = x.val % 3 := by
  rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hmod h hh, one_mul, Nat.mod_mod]

/-! ### Constructive Order-3 Subgroup Builder and Classification -/

/-- Pure boolean check that `{1, u₁, u₂}` with `1 < u₁ < u₂ < ℓ` forms an order-`3` subgroup of
`(ZMod ℓ)ˣ`. -/
@[expose] def checkOrder3Triple (ℓ u₁ u₂ : ℕ) : Bool :=
  Nat.blt 1 u₁ && Nat.blt u₁ u₂ && Nat.blt u₂ ℓ &&
    ((u₁ * u₁) % ℓ == u₂) && ((u₁ * u₂) % ℓ == 1)

/-- Propositional characterization of `checkOrder3Triple`. -/
@[simp] theorem checkOrder3Triple_eq_true_iff {ℓ u₁ u₂ : ℕ} :
    checkOrder3Triple ℓ u₁ u₂ = true ↔
      1 < u₁ ∧ u₁ < u₂ ∧ u₂ < ℓ ∧ (u₁ * u₁) % ℓ = u₂ ∧ (u₁ * u₂) % ℓ = 1 := by
  simp [checkOrder3Triple, Bool.and_eq_true, Nat.blt_eq, and_assoc]

private lemma mul_cast_eq_one_of_checkOrder3Triple {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) : (u₁ : ZMod ℓ) * (u₂ : ZMod ℓ) = 1 := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, _, _, hm⟩
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, hm, Nat.cast_one]

/-- Smaller nontrivial generator `u₁ ∈ (ZMod ℓ)ˣ` of a verified order-`3` triple. -/
def unitOfOrder3Left (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) : (ZMod ℓ)ˣ :=
  ⟨(u₁ : ZMod ℓ), (u₂ : ZMod ℓ), mul_cast_eq_one_of_checkOrder3Triple h,
    mul_comm (u₂ : ZMod ℓ) (u₁ : ZMod ℓ) ▸ mul_cast_eq_one_of_checkOrder3Triple h⟩

/-- Larger nontrivial generator `u₂ ∈ (ZMod ℓ)ˣ` of a verified order-`3` triple. -/
def unitOfOrder3Right (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) : (ZMod ℓ)ˣ :=
  ⟨(u₂ : ZMod ℓ), (u₁ : ZMod ℓ),
    mul_comm (u₂ : ZMod ℓ) (u₁ : ZMod ℓ) ▸ mul_cast_eq_one_of_checkOrder3Triple h,
    mul_cast_eq_one_of_checkOrder3Triple h⟩

/-- Coercion of `unitOfOrder3Left` to `ZMod ℓ` is `(u₁ : ZMod ℓ)`. -/
@[simp] theorem coe_unitOfOrder3Left (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((unitOfOrder3Left ℓ u₁ u₂ h : (ZMod ℓ)ˣ) : ZMod ℓ) = (u₁ : ZMod ℓ) := by rfl

/-- Coercion of `unitOfOrder3Right` to `ZMod ℓ` is `(u₂ : ZMod ℓ)`. -/
@[simp] theorem coe_unitOfOrder3Right (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((unitOfOrder3Right ℓ u₁ u₂ h : (ZMod ℓ)ˣ) : ZMod ℓ) = (u₂ : ZMod ℓ) := by rfl

/-- Canonical representative `.val` of `unitOfOrder3Left` equals `u₁`. -/
theorem val_unitOfOrder3Left (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((unitOfOrder3Left ℓ u₁ u₂ h : (ZMod ℓ)ˣ) : ZMod ℓ).val = u₁ := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, hu12, hu2l, _, _⟩
  exact ZMod.val_natCast_of_lt (lt_trans hu12 hu2l)

/-- Canonical representative `.val` of `unitOfOrder3Right` equals `u₂`. -/
theorem val_unitOfOrder3Right (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((unitOfOrder3Right ℓ u₁ u₂ h : (ZMod ℓ)ˣ) : ZMod ℓ).val = u₂ := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, hu2l, _, _⟩
  exact ZMod.val_natCast_of_lt hu2l

private lemma unitOfOrder3_mul_rels {ℓ u₁ u₂ : ℕ} (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    let e₁ := unitOfOrder3Left ℓ u₁ u₂ h
    let e₂ := unitOfOrder3Right ℓ u₁ u₂ h
    e₁ * e₁ = e₂ ∧ e₁ * e₂ = 1 ∧ e₂ * e₁ = 1 ∧ e₂ * e₂ = e₁ := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, _, hsq, _⟩
  let e₁ := unitOfOrder3Left ℓ u₁ u₂ h
  let e₂ := unitOfOrder3Right ℓ u₁ u₂ h
  have h11 : e₁ * e₁ = e₂ := by
    ext; simp [e₁, e₂, coe_unitOfOrder3Left, coe_unitOfOrder3Right, ← Nat.cast_mul,
      ← ZMod.natCast_mod, hsq]
  have h12 : e₁ * e₂ = 1 := by ext; exact mul_cast_eq_one_of_checkOrder3Triple h
  have h21 : e₂ * e₁ = 1 := by rw [mul_comm]; exact h12
  refine ⟨h11, h12, h21, ?_⟩
  calc e₂ * e₂ = e₂ * (e₁ * e₁) := by rw [h11]
    _ = (e₂ * e₁) * e₁ := (mul_assoc _ _ _).symm
    _ = e₁ := by rw [h21, one_mul]

/-- Order-`3` subgroup `{1, u₁, u₂}` of `(ZMod ℓ)ˣ` associated to a verified triple. -/
def subgroupOfOrder3Triple (ℓ u₁ u₂ : ℕ) (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    Subgroup (ZMod ℓ)ˣ where
  carrier := {1, unitOfOrder3Left ℓ u₁ u₂ h, unitOfOrder3Right ℓ u₁ u₂ h}
  one_mem' := by simp
  mul_mem' := by
    rcases unitOfOrder3_mul_rels h with ⟨h11, h12, h21, h22⟩
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [h11, h12, h21, h22]
  inv_mem' := by
    rcases unitOfOrder3_mul_rels h with ⟨_, h12, h21, _⟩
    rintro a (rfl | rfl | rfl)
    · simp
    · simp [inv_eq_of_mul_eq_one_right h12]
    · simp [inv_eq_of_mul_eq_one_right h21]

/-- Membership in `subgroupOfOrder3Triple ℓ u₁ u₂ h` means equality with `1`, `u₁`, or `u₂`. -/
@[simp] theorem mem_subgroupOfOrder3Triple_iff {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) {x : (ZMod ℓ)ˣ} :
    x ∈ subgroupOfOrder3Triple ℓ u₁ u₂ h ↔
      x = 1 ∨ x = unitOfOrder3Left ℓ u₁ u₂ h ∨ x = unitOfOrder3Right ℓ u₁ u₂ h := by rfl

/-- Explicit `Fintype` instance on `subgroupOfOrder3Triple ℓ u₁ u₂ h`. -/
instance instFintypeSubgroupOfOrder3Triple (ℓ u₁ u₂ : ℕ)
    (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    Fintype (subgroupOfOrder3Triple ℓ u₁ u₂ h) where
  elems := {⟨1, by simp⟩, ⟨unitOfOrder3Left ℓ u₁ u₂ h, by simp⟩,
    ⟨unitOfOrder3Right ℓ u₁ u₂ h, by simp⟩}
  complete := by rintro ⟨x, rfl | rfl | rfl⟩ <;> simp

/-- Every `subgroupOfOrder3Triple ℓ u₁ u₂ h` has cardinality `3`. -/
@[simp] theorem card_subgroupOfOrder3Triple (ℓ u₁ u₂ : ℕ)
    (h : checkOrder3Triple ℓ u₁ u₂ = true)
    [inst : Fintype (subgroupOfOrder3Triple ℓ u₁ u₂ h)] :
    Fintype.card (subgroupOfOrder3Triple ℓ u₁ u₂ h) = 3 := by
  rw [Subsingleton.elim inst (instFintypeSubgroupOfOrder3Triple ℓ u₁ u₂ h)]
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨h1u1, hu12, hu2l, _, _⟩
  let valSub (z : subgroupOfOrder3Triple ℓ u₁ u₂ h) : ℕ := ((z.1 : (ZMod ℓ)ˣ) : ZMod ℓ).val
  have hval1 : (((1 : (ZMod ℓ)ˣ) : ZMod ℓ)).val = 1 := by
    rw [Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  have hne12 : (⟨1, by simp⟩ : subgroupOfOrder3Triple ℓ u₁ u₂ h) ≠
      ⟨unitOfOrder3Left ℓ u₁ u₂ h, by simp⟩ := fun heq ↦ by
    have hv := congrArg valSub heq; simp only [valSub, hval1, val_unitOfOrder3Left] at hv; omega
  have hne13 : (⟨1, by simp⟩ : subgroupOfOrder3Triple ℓ u₁ u₂ h) ≠
      ⟨unitOfOrder3Right ℓ u₁ u₂ h, by simp⟩ := fun heq ↦ by
    have hv := congrArg valSub heq; simp only [valSub, hval1, val_unitOfOrder3Right] at hv; omega
  have hne23 : (⟨unitOfOrder3Left ℓ u₁ u₂ h, by simp⟩ : subgroupOfOrder3Triple ℓ u₁ u₂ h) ≠
      ⟨unitOfOrder3Right ℓ u₁ u₂ h, by simp⟩ := fun heq ↦ by
    have hv := congrArg valSub heq
    simp only [valSub, val_unitOfOrder3Left, val_unitOfOrder3Right] at hv; omega
  change ({⟨1, by simp⟩, ⟨unitOfOrder3Left ℓ u₁ u₂ h, by simp⟩,
    ⟨unitOfOrder3Right ℓ u₁ u₂ h, by simp⟩} :
      Finset (subgroupOfOrder3Triple ℓ u₁ u₂ h)).card = 3
  rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Explicit expansion of `orbitUnion` for `subgroupOfOrder3Triple ℓ u₁ u₂ h`. -/
theorem orbitUnion_subgroupOfOrder3Triple {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (reps : Finset (ZMod ℓ)) :
    orbitUnion (subgroupOfOrder3Triple ℓ u₁ u₂ h) reps =
      reps ∪ reps.image (fun x ↦ (u₁ : ZMod ℓ) * x) ∪
        reps.image (fun x ↦ (u₂ : ZMod ℓ) * x) := by
  ext y; simp only [mem_orbitUnion_iff, mem_subgroupOfOrder3Triple_iff, Finset.mem_union,
    Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, _, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (by simpa using hr))
    · exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro ((hy | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩)
    · exact ⟨y, hy, 1, Or.inl rfl, by simp⟩
    · exact ⟨r, hr, unitOfOrder3Left ℓ u₁ u₂ h, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨r, hr, unitOfOrder3Right ℓ u₁ u₂ h, Or.inr (Or.inr rfl), rfl⟩

/-- Exhaustive computable enumeration of all pairs `(u₁, u₂)` defining order-`3` subgroups of
`(ZMod ℓ)ˣ`. -/
@[expose] def listOrder3Triples (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range ℓ).filterMap fun u₁ ↦
    if checkOrder3Triple ℓ u₁ ((u₁ * u₁) % ℓ) then some (u₁, (u₁ * u₁) % ℓ) else none

/-- A pair `p` belongs to `listOrder3Triples ℓ` if and only if `checkOrder3Triple ℓ p.1 p.2`. -/
@[simp] theorem mem_listOrder3Triples_iff {ℓ : ℕ} {p : ℕ × ℕ} :
    p ∈ listOrder3Triples ℓ ↔ checkOrder3Triple ℓ p.1 p.2 = true := by
  simp only [listOrder3Triples, List.mem_filterMap, List.mem_range]
  refine ⟨fun ⟨u₁, _, hif⟩ ↦ ?_, fun hc ↦ ?_⟩
  · by_cases h1 : checkOrder3Triple ℓ u₁ (u₁ * u₁ % ℓ) = true
    · rw [ite_eq_left_iff.mpr fun hnc ↦ absurd h1 hnc, Option.some.injEq] at hif
      exact hif ▸ h1
    · rw [Bool.not_eq_true] at h1; simp [h1] at hif
  · rcases checkOrder3Triple_eq_true_iff.mp hc with ⟨_, hu12, hu2l, hsq, _⟩
    exact ⟨p.1, lt_trans hu12 hu2l, by simp [hsq, hc]⟩

/-- The enumerated list `listOrder3Triples ℓ` has no duplicate pairs. -/
theorem nodup_listOrder3Triples (ℓ : ℕ) : (listOrder3Triples ℓ).Nodup := by
  refine List.Nodup.filterMap (fun a b z ha hb ↦ ?_) List.nodup_range
  by_cases hca : checkOrder3Triple ℓ a (a * a % ℓ) = true
  · by_cases hcb : checkOrder3Triple ℓ b (b * b % ℓ) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hca h] at ha
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcb h] at hb
      cases ha; cases hb; rfl
    · rw [Bool.not_eq_true] at hcb; simp [hcb] at hb
  · rw [Bool.not_eq_true] at hca; simp [hca] at ha

/-- Distinct verified pairs `(u₁, u₂)` yield distinct order-`3` subgroups of `(ZMod ℓ)ˣ`. -/
theorem subgroupOfOrder3Triple_injective {ℓ : ℕ} {p q : ℕ × ℕ}
    (hp : checkOrder3Triple ℓ p.1 p.2 = true) (hq : checkOrder3Triple ℓ q.1 q.2 = true)
    (heq : subgroupOfOrder3Triple ℓ p.1 p.2 hp = subgroupOfOrder3Triple ℓ q.1 q.2 hq) :
    p = q := by
  rcases checkOrder3Triple_eq_true_iff.mp hp with ⟨hp1, hp12, hp2l, _, _⟩
  rcases checkOrder3Triple_eq_true_iff.mp hq with ⟨hq1, hq12, hq2l, _, _⟩
  have hval1 : (((1 : (ZMod ℓ)ˣ) : ZMod ℓ)).val = 1 := by
    rw [Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  have hL : unitOfOrder3Left ℓ p.1 p.2 hp ∈ subgroupOfOrder3Triple ℓ q.1 q.2 hq := heq ▸ by simp
  have hR : unitOfOrder3Right ℓ p.1 p.2 hp ∈ subgroupOfOrder3Triple ℓ q.1 q.2 hq := heq ▸ by simp
  have hp1_eq : p.1 = 1 ∨ p.1 = q.1 ∨ p.1 = q.2 := by
    rcases (mem_subgroupOfOrder3Triple_iff hq).mp hL with h | h | h <;>
      have hv := congrArg (fun u : (ZMod ℓ)ˣ ↦ (u : ZMod ℓ).val) h <;>
      simp only [val_unitOfOrder3Left, val_unitOfOrder3Right, hval1] at hv <;> omega
  have hp2_eq : p.2 = 1 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
    rcases (mem_subgroupOfOrder3Triple_iff hq).mp hR with h | h | h <;>
      have hv := congrArg (fun u : (ZMod ℓ)ˣ ↦ (u : ZMod ℓ).val) h <;>
      simp only [val_unitOfOrder3Left, val_unitOfOrder3Right, hval1] at hv <;> omega
  ext <;> omega

/-- Classification of order-`3` subgroups of `(ZMod ℓ)ˣ`: a subgroup `H` has cardinality `3`
if and only if it arises from a pair in `listOrder3Triples ℓ`. -/
theorem order3Subgroup_iff_exists_mem_listOrder3Triples {ℓ : ℕ} [NeZero ℓ]
    (H : Subgroup (ZMod ℓ)ˣ) [Fintype H] :
    Fintype.card H = 3 ↔
      ∃ p ∈ listOrder3Triples ℓ, ∃ hp : checkOrder3Triple ℓ p.1 p.2 = true,
        H = subgroupOfOrder3Triple ℓ p.1 p.2 hp := by
  refine ⟨fun hcard ↦ ?_, ?_⟩
  swap
  · rintro ⟨p, _, hp, rfl⟩; exact card_subgroupOfOrder3Triple ℓ p.1 p.2 hp
  have h1l : 1 < ℓ := by
    by_contra hle; have hℓ1 : ℓ = 1 := by have := NeZero.ne ℓ; omega
    subst hℓ1; have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton H)
    omega
  have hc_er : ((Finset.univ : Finset H).erase 1).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset H).erase 1).card)
  have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
  have hx3 : x ^ 3 = 1 := hcard ▸ pow_card_eq_one
  have hx2_ne1 : x ^ 2 ≠ 1 := fun h2 ↦ hx_ne1 <| by
    calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [hx3, h2, inv_one, mul_one]
  have hx2_nex : x ^ 2 ≠ x := fun h2 ↦
    hx_ne1 <| mul_left_cancel (a := x) (by rw [← sq, h2, mul_one])
  have huniv : ({1, x, x ^ 2} : Finset H) = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_insert_of_notMem (by simp [hx_ne1.symm, hx2_ne1.symm]),
      Finset.card_insert_of_notMem (by simp [hx2_nex.symm]), Finset.card_singleton, hcard]
  have hval1 : (((1 : (ZMod ℓ)ˣ) : ZMod ℓ)).val = 1 := by
    rw [Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1l]
  have hg_gt1 : ∀ {y : H}, y ≠ 1 → 1 < ((y.1 : (ZMod ℓ)ˣ) : ZMod ℓ).val := fun {y} hy ↦ by
    have hne0 : ((y.1 : (ZMod ℓ)ˣ) : ZMod ℓ).val ≠ 0 := fun h0 ↦ by
      have hz : ((y.1 : (ZMod ℓ)ˣ) : ZMod ℓ) = 0 :=
        ZMod.val_injective ℓ (h0.trans (ZMod.val_zero (n := ℓ)).symm)
      have h10 := congrArg ZMod.val (y.1.val_inv.symm.trans (by rw [hz, zero_mul]))
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1l, ZMod.val_zero] at h10; omega
    have hne1 : ((y.1 : (ZMod ℓ)ˣ) : ZMod ℓ).val ≠ 1 := fun h1 ↦ hy <| by
      ext; exact ZMod.val_injective ℓ (h1.trans hval1.symm)
    omega
  let g₁ : (ZMod ℓ)ˣ := x.1
  let g₂ : (ZMod ℓ)ˣ := (x ^ 2).1
  have hg12 : g₁ * g₂ = 1 := congrArg Subtype.val ((by group : x * x ^ 2 = x ^ 3).trans hx3)
  have hg22 : g₂ * g₂ = g₁ := congrArg Subtype.val <| by
    calc x ^ 2 * x ^ 2 = x ^ 3 * x := by group
      _ = x := by rw [hx3, one_mul]
  have hH_cases : ∀ z ∈ H, z = 1 ∨ z = g₁ ∨ z = g₂ := fun z hz ↦ by
    have hmem : (⟨z, hz⟩ : H) ∈ ({1, x, x ^ 2} : Finset H) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h1 | hmem2
    · exact Or.inl (congrArg Subtype.val h1)
    · rcases Finset.mem_insert.mp hmem2 with h2 | h3
      · exact Or.inr (Or.inl (congrArg Subtype.val h2))
      · exact Or.inr (Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h3)))
  have hbuild : ∀ (u v : (ZMod ℓ)ˣ), u ∈ H → v ∈ H → (∀ z ∈ H, z = 1 ∨ z = u ∨ z = v) →
      1 < (u : ZMod ℓ).val → (u : ZMod ℓ).val < (v : ZMod ℓ).val → u * u = v → u * v = 1 →
      ∃ p ∈ listOrder3Triples ℓ, ∃ hp, H = subgroupOfOrder3Triple ℓ p.1 p.2 hp := by
    intro u v hu hv hHc hu1 huv huu huv1
    have hp : checkOrder3Triple ℓ (u : ZMod ℓ).val (v : ZMod ℓ).val = true := by
      rw [checkOrder3Triple_eq_true_iff]
      refine ⟨hu1, huv, ZMod.val_lt (v : ZMod ℓ), ?_, ?_⟩
      · rw [← ZMod.val_mul, ← Units.val_mul, huu]
      · rw [← ZMod.val_mul, ← Units.val_mul, huv1, hval1]
    refine ⟨((u : ZMod ℓ).val, (v : ZMod ℓ).val), mem_listOrder3Triples_iff.mpr hp, hp, ?_⟩
    ext z; rw [mem_subgroupOfOrder3Triple_iff]
    have hu_eq : unitOfOrder3Left ℓ (u : ZMod ℓ).val (v : ZMod ℓ).val hp = u := by ext; simp
    have hv_eq : unitOfOrder3Right ℓ (u : ZMod ℓ).val (v : ZMod ℓ).val hp = v := by ext; simp
    rw [hu_eq, hv_eq]
    exact ⟨hHc z, by rintro (rfl | rfl | rfl); exacts [H.one_mem, hu, hv]⟩
  have hv_ne : (g₁ : ZMod ℓ).val ≠ (g₂ : ZMod ℓ).val := fun heq ↦
    hx2_nex (by ext; exact ZMod.val_injective ℓ heq.symm)
  rcases lt_or_gt_of_ne hv_ne with hlt | hgt
  · exact hbuild g₁ g₂ x.2 (x ^ 2).2 hH_cases (hg_gt1 hx_ne1) hlt (by simp [g₁, g₂, sq]) hg12
  · exact hbuild g₂ g₁ (x ^ 2).2 x.2 (fun z hz ↦ by rcases hH_cases z hz with h | h | h <;> tauto)
      (hg_gt1 hx2_ne1) hgt hg22 (mul_comm g₁ g₂ ▸ hg12)

/-! ### Nonzero Orbits and Mod-3 Orbit Counts -/

/-- Multiplicative orbit `H · x = {h * x | h ∈ H}` of `x : ZMod ℓ` under `H ≤ (ZMod ℓ)ˣ`. -/
noncomputable def orbitOfUnitSubgroup {ℓ : ℕ} (H : Subgroup (ZMod ℓ)ˣ) (x : ZMod ℓ) :
    Finset (ZMod ℓ) :=
  orbitUnion H {x}

/-- Definitional bridge expressing `orbitOfUnitSubgroup H x` as `orbitUnion H {x}`. -/
theorem orbitOfUnitSubgroup_def {ℓ : ℕ} (H : Subgroup (ZMod ℓ)ˣ) (x : ZMod ℓ) :
    orbitOfUnitSubgroup H x = orbitUnion H {x} := by rfl

/-- Membership in `orbitOfUnitSubgroup H x`. -/
@[simp] theorem mem_orbitOfUnitSubgroup_iff {ℓ : ℕ} {H : Subgroup (ZMod ℓ)ˣ} {x y : ZMod ℓ} :
    y ∈ orbitOfUnitSubgroup H x ↔ ∃ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ) * x = y := by
  simp [orbitOfUnitSubgroup]

/-- Explicit `Finset.univ.image` formula for `orbitOfUnitSubgroup H x`. -/
@[simp] theorem orbitOfUnitSubgroup_eq_univ_image {ℓ : ℕ} (H : Subgroup (ZMod ℓ)ˣ) [Fintype H]
    (x : ZMod ℓ) :
    orbitOfUnitSubgroup H x = Finset.univ.image fun h : H ↦ ((h : (ZMod ℓ)ˣ) : ZMod ℓ) * x := by
  ext y; simp [mem_orbitOfUnitSubgroup_iff]

/-- Every element `x : ZMod ℓ` belongs to its own `H`-orbit. -/
theorem self_mem_orbitOfUnitSubgroup {ℓ : ℕ} (H : Subgroup (ZMod ℓ)ˣ) (x : ZMod ℓ) :
    x ∈ orbitOfUnitSubgroup H x :=
  mem_orbitOfUnitSubgroup_iff.mpr ⟨1, H.one_mem, by simp⟩

/-- Family of multiplicative `H`-orbits on the nonzero elements `(ZMod ℓ) \ {0}`. -/
noncomputable def nonzeroOrbits (ℓ : ℕ) (H : Subgroup (ZMod ℓ)ˣ) : Finset (Finset (ZMod ℓ)) :=
  if h0 : ℓ = 0 then ∅ else
    have : NeZero ℓ := ⟨h0⟩
    (Finset.univ.erase (0 : ZMod ℓ)).image (orbitOfUnitSubgroup H)

/-- For `ℓ ≠ 0`, `nonzeroOrbits ℓ H` is the image of `univ.erase 0` under
`orbitOfUnitSubgroup H`. -/
theorem nonzeroOrbits_eq_image {ℓ : ℕ} [NeZero ℓ] (H : Subgroup (ZMod ℓ)ˣ) :
    nonzeroOrbits ℓ H = (Finset.univ.erase (0 : ZMod ℓ)).image (orbitOfUnitSubgroup H) := by
  simp [nonzeroOrbits, NeZero.ne ℓ]

/-- Membership characterization for `nonzeroOrbits ℓ H`. -/
@[simp] theorem mem_nonzeroOrbits_iff {ℓ : ℕ} [NeZero ℓ] {H : Subgroup (ZMod ℓ)ˣ}
    {O : Finset (ZMod ℓ)} :
    O ∈ nonzeroOrbits ℓ H ↔ ∃ x : ZMod ℓ, x ≠ 0 ∧ orbitOfUnitSubgroup H x = O := by
  simp [nonzeroOrbits_eq_image]

/-- Any element `y` in the `H`-orbit of `x` generates the same orbit as `x`. -/
theorem orbitOfUnitSubgroup_eq_of_mem {ℓ : ℕ} {H : Subgroup (ZMod ℓ)ˣ} {x y : ZMod ℓ}
    (hy : y ∈ orbitOfUnitSubgroup H x) :
    orbitOfUnitSubgroup H y = orbitOfUnitSubgroup H x := by
  rcases mem_orbitOfUnitSubgroup_iff.mp hy with ⟨h₀, hh₀, rfl⟩
  ext z; simp only [mem_orbitOfUnitSubgroup_iff]
  refine ⟨fun ⟨h, hh, hz⟩ ↦ ⟨h * h₀, H.mul_mem hh hh₀, by rw [← hz]; push_cast; ring⟩,
    fun ⟨h, hh, hz⟩ ↦ ⟨h * h₀⁻¹, H.mul_mem hh (H.inv_mem hh₀), ?_⟩⟩
  rw [Units.val_mul, mul_assoc, ← mul_assoc ((h₀⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ), Units.inv_mul,
    one_mul, hz]

/-- No orbit in `nonzeroOrbits ℓ H` contains `0 : ZMod ℓ`. -/
theorem zero_notMem_of_mem_nonzeroOrbits {ℓ : ℕ} [NeZero ℓ] {H : Subgroup (ZMod ℓ)ˣ}
    {O : Finset (ZMod ℓ)} (hO : O ∈ nonzeroOrbits ℓ H) : (0 : ZMod ℓ) ∉ O := by
  rcases mem_nonzeroOrbits_iff.mp hO with ⟨x, hx, rfl⟩
  intro h0; rcases mem_orbitOfUnitSubgroup_iff.mp h0 with ⟨h, _, hmul⟩
  exact hx <| by
    calc x = ((h⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (((h : (ZMod ℓ)ˣ) : ZMod ℓ) * x) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [hmul, mul_zero]

/-- Distinct orbits in `nonzeroOrbits ℓ H` are disjoint. -/
theorem disjoint_of_mem_nonzeroOrbits {ℓ : ℕ} [NeZero ℓ] {H : Subgroup (ZMod ℓ)ˣ}
    {O₁ O₂ : Finset (ZMod ℓ)} (h₁ : O₁ ∈ nonzeroOrbits ℓ H) (h₂ : O₂ ∈ nonzeroOrbits ℓ H)
    (hne : O₁ ≠ O₂) : Disjoint O₁ O₂ := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  rcases mem_nonzeroOrbits_iff.mp h₁ with ⟨_, _, rfl⟩
  rcases mem_nonzeroOrbits_iff.mp h₂ with ⟨_, _, rfl⟩
  exact hne ((orbitOfUnitSubgroup_eq_of_mem hz₁).symm.trans (orbitOfUnitSubgroup_eq_of_mem hz₂))

/-- Number of nonzero `H`-orbits of cardinality `s` whose elements all satisfy `.val % 3 = j`. -/
noncomputable def orbitCountMod3 (ℓ : ℕ) (H : Subgroup (ZMod ℓ)ˣ) (s j : ℕ) : ℕ :=
  ((nonzeroOrbits ℓ H).filter fun O ↦ O.card = s ∧ ∀ x ∈ O, x.val % 3 = j).card

/-- Definitional expansion of `orbitCountMod3`. -/
theorem orbitCountMod3_def (ℓ : ℕ) (H : Subgroup (ZMod ℓ)ˣ) (s j : ℕ) :
    orbitCountMod3 ℓ H s j =
      ((nonzeroOrbits ℓ H).filter fun O ↦ O.card = s ∧ ∀ x ∈ O, x.val % 3 = j).card := by rfl

/-! ### Structural List Combinators and Tournament Merge Sort -/

/-- Structural right-associative `map` avoiding `reverseAux` spine overhead in kernel WHNF. -/
@[expose] def simpleMap {α β : Type*} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: simpleMap f xs

/-- `simpleMap` agrees extensionally with `List.map`. -/
theorem simpleMap_eq_map {α β : Type*} (f : α → β) :
    ∀ xs : List α, simpleMap f xs = xs.map f
  | [] => rfl
  | x :: xs => by simp [simpleMap, simpleMap_eq_map f xs]

/-- Structural right-associative `filterMap` avoiding `Array.push` spine nesting in WHNF. -/
@[expose] def simpleFilterMap {α β : Type*} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs =>
    match f x with
    | some y => y :: simpleFilterMap f xs
    | none => simpleFilterMap f xs

/-- `simpleFilterMap` agrees extensionally with `List.filterMap`. -/
theorem simpleFilterMap_eq_filterMap {α β : Type*} (f : α → Option β) :
    ∀ xs : List α, simpleFilterMap f xs = xs.filterMap f
  | [] => rfl
  | x :: xs => by
    dsimp only [simpleFilterMap]
    cases h : f x <;> simp [h, simpleFilterMap_eq_filterMap f xs]

/-- Structural right-associative `flatMap` avoiding `Array.push` spine nesting in WHNF. -/
@[expose] def simpleFlatMap {α β : Type*} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ simpleFlatMap f xs

/-- `simpleFlatMap` agrees extensionally with `List.flatMap`. -/
theorem simpleFlatMap_eq_flatMap {α β : Type*} (f : α → List β) :
    ∀ xs : List α, simpleFlatMap f xs = xs.flatMap f
  | [] => rfl
  | x :: xs => by simp [simpleFlatMap, simpleFlatMap_eq_flatMap f xs]

/-- Structural inner loop merging `x :: xs` with `ys` given `rec_xs = mergeSortedDedup xs`. -/
@[expose] def mergeSortedDedupAux (x : ℕ) (xs : List ℕ) (rec_xs : List ℕ → List ℕ) :
    List ℕ → List ℕ
  | [] => x :: xs
  | y :: ys =>
    if x.blt y then x :: rec_xs (y :: ys)
    else if x == y then x :: rec_xs ys
    else y :: mergeSortedDedupAux x xs rec_xs ys

/-- Merge two strictly increasing lists of natural numbers by pure structural recursion. -/
@[expose] def mergeSortedDedup : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeSortedDedupAux x xs (mergeSortedDedup xs) ys

/-- Merge adjacent pairs of sorted lists in one tournament pass. -/
@[expose] def mergeSortedPairs : List (List ℕ) → List (List ℕ)
  | l₁ :: l₂ :: rest => mergeSortedDedup l₁ l₂ :: mergeSortedPairs rest
  | ls => ls

/-- Apply `n` tournament passes of `mergeSortedPairs`. -/
@[expose] def mergeSortedPasses : ℕ → List (List ℕ) → List (List ℕ)
  | 0, ls => ls
  | n + 1, ls => mergeSortedPasses n (mergeSortedPairs ls)

/-- Iterated tournament passes collapsing a list of sorted lists into one sorted list. -/
@[expose] def mergeSortedAll : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [l] => l
  | 0, l :: _ => l
  | fuel + 1, ls => mergeSortedAll fuel (mergeSortedPairs ls)

/-- Sort and deduplicate a list of natural numbers in ascending order via tournament merge. -/
@[expose] def sortDedupNat (xs : List ℕ) : List ℕ :=
  let ls := mergeSortedPasses 12 (simpleMap (fun x ↦ [x]) xs)
  mergeSortedAll ls.length ls

private lemma mem_mergeSortedDedup {z : ℕ} :
    ∀ l₁ l₂ : List ℕ, z ∈ mergeSortedDedup l₁ l₂ ↔ z ∈ l₁ ∨ z ∈ l₂ := by
  intro l₁; induction l₁ with
  | nil => intro ys; simp [mergeSortedDedup]
  | cons x xs ihx =>
    intro l₂; induction l₂ with
    | nil => simp [mergeSortedDedup, mergeSortedDedupAux]
    | cons y ys ihy =>
      change z ∈ (if x.blt y then x :: mergeSortedDedup xs (y :: ys)
        else if x == y then x :: mergeSortedDedup xs ys
        else y :: mergeSortedDedup (x :: xs) ys) ↔ _
      by_cases hlt : x.blt y = true
      · simp only [hlt, ↓reduceIte, List.mem_cons, ihx (y :: ys)]; tauto
      · by_cases heq : (x == y) = true
        · obtain rfl := beq_iff_eq.mp heq
          simp only [hlt, Bool.false_eq_true, ↓reduceIte, heq, List.mem_cons, ihx ys]; tauto
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, heq, List.mem_cons, ihy]; tauto

private lemma pairwise_lt_mergeSortedDedup :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (mergeSortedDedup l₁ l₂).Pairwise (· < ·) := by
  intro l₁; induction l₁ with
  | nil => intro ys _ hp₂; simpa [mergeSortedDedup] using hp₂
  | cons x xs ihx =>
    intro l₂ hp₁; have hpx := List.pairwise_cons.mp hp₁
    induction l₂ with
    | nil => intro _; simpa [mergeSortedDedup, mergeSortedDedupAux] using hp₁
    | cons y ys ihy =>
      intro hp₂; have hpy := List.pairwise_cons.mp hp₂
      change (if x.blt y then x :: mergeSortedDedup xs (y :: ys)
        else if x == y then x :: mergeSortedDedup xs ys
        else y :: mergeSortedDedup (x :: xs) ys).Pairwise (· < ·)
      by_cases hlt : x.blt y = true
      · have hxy : x < y := Nat.blt_eq ▸ hlt
        simp only [hlt, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz ↦ ((mem_mergeSortedDedup xs (y :: ys)).mp hz).elim (hpx.1 z)
          fun hzy ↦ (List.mem_cons.mp hzy).elim (· ▸ hxy) (lt_trans hxy ∘ hpy.1 z),
          ihx hpx.2 hp₂⟩
      · by_cases heq : (x == y) = true
        · obtain rfl := beq_iff_eq.mp heq
          simp only [hlt, Bool.false_eq_true, ↓reduceIte, heq, List.pairwise_cons]
          exact ⟨fun z hz ↦ ((mem_mergeSortedDedup xs ys).mp hz).elim (hpx.1 z) (hpy.1 z),
            ihx hpx.2 hpy.2⟩
        · have hyx : y < x := by
            have := Nat.blt_eq ▸ hlt; have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq)
            omega
          simp only [hlt, Bool.false_eq_true, ↓reduceIte, heq, List.pairwise_cons]
          exact ⟨fun z hz ↦ ((mem_mergeSortedDedup (x :: xs) ys).mp hz).elim
            (fun hzx ↦ (List.mem_cons.mp hzx).elim (· ▸ hyx) (lt_trans hyx ∘ hpx.1 z))
            (hpy.1 z), ihy hpy.2⟩

private lemma length_mergeSortedPairs :
    ∀ ls : List (List ℕ), (mergeSortedPairs ls).length ≤ ls.length
  | [] | [_] => by simp [mergeSortedPairs]
  | _ :: _ :: rest => by
    simp only [mergeSortedPairs, List.length_cons]; have := length_mergeSortedPairs rest; omega

private lemma mem_mergeSortedPairs {z : ℕ} :
    ∀ ls : List (List ℕ), (∃ l ∈ mergeSortedPairs ls, z ∈ l) ↔ ∃ l ∈ ls, z ∈ l
  | [] | [_] => by simp [mergeSortedPairs]
  | l₁ :: l₂ :: rest => by
    simp only [mergeSortedPairs, List.mem_cons, exists_eq_or_imp, mem_mergeSortedDedup,
      mem_mergeSortedPairs rest]; tauto

private lemma pairwise_mergeSortedPairs :
    ∀ {ls : List (List ℕ)}, (∀ l ∈ ls, l.Pairwise (· < ·)) →
      ∀ l ∈ mergeSortedPairs ls, l.Pairwise (· < ·)
  | [], _, l, hl => by simp [mergeSortedPairs] at hl
  | [_], hls, l, hl => hls l (by simpa [mergeSortedPairs] using hl)
  | l₁ :: l₂ :: rest, hls, l, hl => (List.mem_cons.mp hl).elim
      (fun h ↦ h ▸ pairwise_lt_mergeSortedDedup (hls l₁ List.mem_cons_self)
        (hls l₂ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (pairwise_mergeSortedPairs
        (fun u hu ↦ hls u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) l)

private lemma mem_mergeSortedAll {z : ℕ} :
    ∀ (fuel : ℕ) (ls : List (List ℕ)), ls.length ≤ fuel + 1 →
      (z ∈ mergeSortedAll fuel ls ↔ ∃ l ∈ ls, z ∈ l)
  | _, [], _ | _, [_], _ => by simp [mergeSortedAll]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | fuel + 1, l₁ :: l₂ :: rest, hlen => by
    have hsub : (mergeSortedPairs (l₁ :: l₂ :: rest)).length ≤ fuel + 1 := by
      simp only [mergeSortedPairs, List.length_cons] at *; have := length_mergeSortedPairs rest
      omega
    change z ∈ mergeSortedAll fuel (mergeSortedPairs (l₁ :: l₂ :: rest)) ↔ _
    rw [mem_mergeSortedAll fuel _ hsub, mem_mergeSortedPairs]

private lemma pairwise_lt_mergeSortedAll :
    ∀ (fuel : ℕ) {ls : List (List ℕ)}, ls.length ≤ fuel + 1 →
      (∀ l ∈ ls, l.Pairwise (· < ·)) → (mergeSortedAll fuel ls).Pairwise (· < ·)
  | _, [], _, _ => by simp [mergeSortedAll]
  | _, [l], _, hls => by simpa [mergeSortedAll] using hls l List.mem_cons_self
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, l₁ :: l₂ :: rest, hlen, hls => by
    have hsub : (mergeSortedPairs (l₁ :: l₂ :: rest)).length ≤ fuel + 1 := by
      simp only [mergeSortedPairs, List.length_cons] at *; have := length_mergeSortedPairs rest
      omega
    exact pairwise_lt_mergeSortedAll fuel hsub (pairwise_mergeSortedPairs hls)

private lemma mem_mergeSortedPasses {z : ℕ} :
    ∀ (n : ℕ) (ls : List (List ℕ)), (∃ l ∈ mergeSortedPasses n ls, z ∈ l) ↔ ∃ l ∈ ls, z ∈ l
  | 0, _ => Iff.rfl
  | n + 1, ls => (mem_mergeSortedPasses n (mergeSortedPairs ls)).trans (mem_mergeSortedPairs ls)

private lemma pairwise_mergeSortedPasses :
    ∀ (n : ℕ) {ls : List (List ℕ)}, (∀ l ∈ ls, l.Pairwise (· < ·)) →
      ∀ l ∈ mergeSortedPasses n ls, l.Pairwise (· < ·)
  | 0, _, hls => hls
  | n + 1, _, hls => pairwise_mergeSortedPasses n (pairwise_mergeSortedPairs hls)

/-- An element belongs to `sortDedupNat xs` if and only if it belongs to `xs`. -/
theorem mem_sortDedupNat {z : ℕ} {xs : List ℕ} : z ∈ sortDedupNat xs ↔ z ∈ xs := by
  dsimp only [sortDedupNat]
  rw [mem_mergeSortedAll _ _ (Nat.le_succ _), mem_mergeSortedPasses]
  simp [simpleMap_eq_map]

/-- `sortDedupNat xs` is strictly increasing. -/
theorem pairwise_lt_sortDedupNat (xs : List ℕ) : (sortDedupNat xs).Pairwise (· < ·) := by
  dsimp only [sortDedupNat]
  refine pairwise_lt_mergeSortedAll _ (Nat.le_succ _) (pairwise_mergeSortedPasses 12 fun l hl ↦ ?_)
  rw [simpleMap_eq_map] at hl; rcases List.mem_map.mp hl with ⟨x, _, rfl⟩; simp

end Papers.arxiv_2101_03116

end
