module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashwin Nayak, "Deterministic Algorithms for the Hidden Subgroup Problem", arXiv:2104.14436 (v3),
https://arxiv.org/abs/2104.14436 (DOI: 10.26421/QIC22.9-10-3). Original paper copyright (c)
2021-2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.HiddenSubgroup
public import PaperLib.GroupTheory.SubsetProduct.GeneratingPair

import Mathlib.Tactic.FinCases

/-!
# Generating-Pair Algorithms for Abelian and General HSP (`arXiv:2104.14436v3`)

This module formalizes Sections 3 and 4 of Ashwin Nayak, *"Deterministic Algorithms for the
Hidden Subgroup Problem"*, `arXiv:2104.14436v3` (`main.tex`),
constructing deterministic black-box algorithms for the Hidden Subgroup Problem (HSP) from
subset generating pairs:

1. **Generic generating-pair HSP algorithm
   (`Papers.arxiv_2104_14436.generatingPairHSPAlg`)**:
   queries `f` on `S₁.image Inv.inv ∪ S₂` via `OracleAlg.queryFinset` and returns the `Finset G`
   of products `x * y` (`x ∈ S₁, y ∈ S₂`) with `f x⁻¹ = f y`, using at most `S₁.card + S₂.card`
   queries and recovering `H` whenever `Subgroup.IsGeneratingPair S₁ S₂` and `HidesSubgroup f H`.
2. **Abelian HSP (Section 3, ``--``)**:
   `lem_cyclic`, `lem_odd_power`, `lem_product`, `thm_abelian`, `abelianHSPAlg`, and `cor_ahsp`
   (plus additive `add_lem_product`, `add_thm_abelian`, `addAbelianHSPAlg`, `add_cor_ahsp`),
   achieving `≤ 4 √|G|` queries and exact subgroup recovery for every finite abelian group `G`.
3. **General HSP & coset-transversal specialization (Section 4, ``,
   ``)**:
   `thm_non_abelian`, `generalHSPAlg`, and `cor_non_abelian_hsp`, achieving
   `≤ 2 ⌈√(|G| log |G|)⌉` queries and exact subgroup recovery on every finite group `G`, together
   with the explicit coset-transversal algorithm `cosetTransversalHSPAlg`
   (`cor_coset_transversal_hsp`).
4. **Concrete witnesses**: non-vacuity and query-bound witnesses on `ZMod 4 × ZMod 2` and
   `Equiv.Perm (Fin 3)`.

## Main declarations

- `Papers.arxiv_2104_14436.generatingPairHSPAlg`,
  `Papers.arxiv_2104_14436.addGeneratingPairHSPAlg`,
  `Papers.arxiv_2104_14436.generatingPairHSPAlg_queries_le`,
  `Papers.arxiv_2104_14436.addGeneratingPairHSPAlg_queries_le`,
  `Papers.arxiv_2104_14436.generatingPairHSPAlg_run_eq_of_isGeneratingPair`,
  `Papers.arxiv_2104_14436.addGeneratingPairHSPAlg_run_eq_of_isGeneratingPair`.
- `Papers.arxiv_2104_14436.lem_cyclic`, `Papers.arxiv_2104_14436.lem_odd_power`,
  `Papers.arxiv_2104_14436.lem_product`, `Papers.arxiv_2104_14436.add_lem_product`,
  `Papers.arxiv_2104_14436.thm_abelian`, `Papers.arxiv_2104_14436.add_thm_abelian`,
  `Papers.arxiv_2104_14436.abelianHSPAlg`, `Papers.arxiv_2104_14436.addAbelianHSPAlg`,
  `Papers.arxiv_2104_14436.cor_ahsp`, `Papers.arxiv_2104_14436.add_cor_ahsp`.
- `Papers.arxiv_2104_14436.thm_non_abelian`, `Papers.arxiv_2104_14436.generalHSPAlg`,
  `Papers.arxiv_2104_14436.cor_non_abelian_hsp`,
  `Papers.arxiv_2104_14436.cosetTransversalHSPAlg`,
  `Papers.arxiv_2104_14436.addCosetTransversalHSPAlg`,
  `Papers.arxiv_2104_14436.cor_coset_transversal_hsp`,
  `Papers.arxiv_2104_14436.add_cor_coset_transversal_hsp`.

## Source correspondence

- ``, ``, ``, ``,
  `` (`main.tex`, Section 3).
- ``, ``, and Section 4 remark
  (`main.tex`, Section 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14436

open QueryComplexity

section GenericGeneratingPair

/-- Look up the recorded oracle answer for `z : Q` in a list of `(query, answer)` pairs. -/
def lookupAnswer {Q S : Type*} [DecidableEq Q] (pairs : List (Q × S)) (z : Q) : Option S :=
  (pairs.find? (fun p ↦ decide (p.1 = z))).map Prod.snd

/-- Definitional unfolding of `Papers.arxiv_2104_14436.lookupAnswer`. -/
lemma lookupAnswer_def {Q S : Type*} [DecidableEq Q] (pairs : List (Q × S)) (z : Q) :
    lookupAnswer pairs z = (pairs.find? (fun p ↦ decide (p.1 = z))).map Prod.snd := rfl

private lemma lookupAnswer_run_queryMap {Q S : Type*} [DecidableEq Q]
    (qs : List Q) (f : Q → S) (z : Q) :
    lookupAnswer ((OracleAlg.queryMap qs).run f) z =
      if z ∈ qs then some (f z) else none := by
  induction qs with
  | nil => rfl
  | cons a l ih =>
    rw [OracleAlg.queryMap_def, OracleAlg.run_query, OracleAlg.run_map]
    simp only [lookupAnswer_def, List.find?_cons, List.mem_cons]
    by_cases haz : a = z
    · subst haz; simp
    · rw [decide_eq_false haz]; exact ih.trans (by simp [Ne.symm haz])

private lemma lookupAnswer_run_queryFinset {Q S : Type*} [DecidableEq Q]
    (R : Finset Q) (f : Q → S) (z : Q) (hz : z ∈ R) :
    lookupAnswer ((OracleAlg.queryFinset R).run f) z = some (f z) := by
  rw [OracleAlg.queryFinset_def, lookupAnswer_run_queryMap]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_toList.mpr hz) h

/-- Deterministic HSP algorithm parameterized by subsets `S₁, S₂ : Finset G`: queries `f` on
`S₁.image Inv.inv ∪ S₂` via `OracleAlg.queryFinset` and returns all products `x * y` with
`x ∈ S₁`, `y ∈ S₂`, and `f x⁻¹ = f y`. -/
@[to_additive addGeneratingPairHSPAlg
  /-- Deterministic additive HSP algorithm parameterized by subsets `S₁, S₂ : Finset G`: queries
  `f` on `S₁.image Neg.neg ∪ S₂` via `OracleAlg.queryFinset` and returns all sums `x + y` with
  `x ∈ S₁`, `y ∈ S₂`, and `f (-x) = f y`. -/]
noncomputable def generatingPairHSPAlg {G S : Type*} [Group G] [DecidableEq G] [DecidableEq S]
    (S₁ S₂ : Finset G) : OracleAlg G (fun _ ↦ S) (Finset G) :=
  (OracleAlg.queryFinset (S₁.image Inv.inv ∪ S₂)).map fun pairs ↦
    ((S₁ ×ˢ S₂).filter fun p ↦
      lookupAnswer pairs p.1⁻¹ = lookupAnswer pairs p.2).image fun p ↦ p.1 * p.2

/-- Definitional unfolding of `Papers.arxiv_2104_14436.generatingPairHSPAlg`. -/
@[to_additive addGeneratingPairHSPAlg_def
  /-- Definitional unfolding of `Papers.arxiv_2104_14436.addGeneratingPairHSPAlg`. -/]
lemma generatingPairHSPAlg_def {G S : Type*} [Group G] [DecidableEq G] [DecidableEq S]
    (S₁ S₂ : Finset G) :
    generatingPairHSPAlg (S := S) S₁ S₂ =
      (OracleAlg.queryFinset (S₁.image Inv.inv ∪ S₂)).map fun pairs ↦
        ((S₁ ×ˢ S₂).filter fun p ↦
          lookupAnswer pairs p.1⁻¹ = lookupAnswer pairs p.2).image fun p ↦ p.1 * p.2 := rfl

/-- `generatingPairHSPAlg S₁ S₂` issues at most `S₁.card + S₂.card` oracle queries. -/
@[to_additive addGeneratingPairHSPAlg_queries_le
  /-- `addGeneratingPairHSPAlg S₁ S₂` issues at most `S₁.card + S₂.card` oracle queries. -/]
theorem generatingPairHSPAlg_queries_le {G S : Type*} [Group G] [DecidableEq G] [DecidableEq S]
    (S₁ S₂ : Finset G) (f : G → S) :
    (generatingPairHSPAlg S₁ S₂).queries f ≤ S₁.card + S₂.card := by
  rw [generatingPairHSPAlg_def, OracleAlg.queries_map, OracleAlg.queries_queryFinset]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl)

@[to_additive mem_run_addGeneratingPairHSPAlg]
private lemma mem_run_generatingPairHSPAlg {G S : Type*} [Group G] [DecidableEq G] [DecidableEq S]
    (S₁ S₂ : Finset G) (f : G → S) (g : G) :
    g ∈ (generatingPairHSPAlg S₁ S₂).run f ↔
      ∃ x ∈ S₁, ∃ y ∈ S₂, x * y = g ∧ f x⁻¹ = f y := by
  rw [generatingPairHSPAlg_def, OracleAlg.run_map, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, heq⟩
    rw [lookupAnswer_run_queryFinset _ f _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
      lookupAnswer_run_queryFinset _ f _ (Finset.mem_union_right _ hy)] at heq
    exact ⟨x, hx, y, hy, rfl, Option.some.inj heq⟩
  · rintro ⟨x, hx, y, hy, rfl, heq⟩
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
    rw [lookupAnswer_run_queryFinset _ f _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
      lookupAnswer_run_queryFinset _ f _ (Finset.mem_union_right _ hy), heq]

/-- When `(S₁, S₂)` is a generating pair of `G` and `f : G → S` hides `H : Subgroup G`,
`generatingPairHSPAlg S₁ S₂` recovers `H` as a set and detects `H ≠ ⊥` via `1 < card`. -/
@[to_additive addGeneratingPairHSPAlg_run_eq_of_isGeneratingPair
  /-- When `(S₁, S₂)` is an additive generating pair of `G` and `f : G → S` hides
  `H : AddSubgroup G`, `addGeneratingPairHSPAlg S₁ S₂` recovers `H` as a set and detects
  `H ≠ ⊥` via `1 < card`. -/]
theorem generatingPairHSPAlg_run_eq_of_isGeneratingPair
    {G S : Type*} [Group G] [DecidableEq G] [DecidableEq S]
    {S₁ S₂ : Finset G} (hgen : Subgroup.IsGeneratingPair S₁ S₂)
    {f : G → S} {H : Subgroup G} (hf : HidesSubgroup f H) :
    ((generatingPairHSPAlg S₁ S₂).run f : Set G) = (H : Set G) ∧
      (1 < ((generatingPairHSPAlg S₁ S₂).run f).card ↔ H ≠ ⊥) := by
  have hset : ((generatingPairHSPAlg S₁ S₂).run f : Set G) = (H : Set G) := by
    ext g; rw [Finset.mem_coe, SetLike.mem_coe, mem_run_generatingPairHSPAlg]
    refine ⟨?_, fun hg ↦ ?_⟩
    · rintro ⟨x, -, y, -, rfl, hxy⟩; have hmem := (hf x⁻¹ y).mp hxy; rwa [inv_inv] at hmem
    · obtain ⟨x, hx, y, hy, rfl⟩ := hgen g; refine ⟨x, hx, y, hy, rfl, (hf x⁻¹ y).mpr ?_⟩
      rwa [inv_inv]
  refine ⟨hset, ?_⟩
  have hone : (1 : G) ∈ (generatingPairHSPAlg S₁ S₂).run f := by
    rw [← Finset.mem_coe, hset]; exact H.one_mem
  constructor
  · intro hcard hbot; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    have ha1 : a = 1 := by rw [← Finset.mem_coe, hset, hbot] at ha; exact ha
    have hb1 : b = 1 := by rw [← Finset.mem_coe, hset, hbot] at hb; exact hb
    exact hab (ha1.trans hb1.symm)
  · intro hne; refine Finset.one_lt_card.mpr ⟨1, hone, ?_⟩
    by_contra hall; push Not at hall; apply hne; rw [eq_bot_iff]
    intro g hg; rw [← SetLike.mem_coe, ← hset, Finset.mem_coe] at hg; exact (hall g hg).symm

end GenericGeneratingPair

section AbelianHSP

/-- Explicit generating pair for cyclic groups `ZMod n` (`1 < n`). -/
theorem lem_cyclic (n : ℕ) (hn : 1 < n) :
    ∃ S₁ S₂ : Finset (ZMod n),
      AddSubgroup.IsGeneratingPair S₁ S₂ ∧
        S₁.card = Nat.ceil (Real.sqrt n) ∧
        S₂.card ≤ n / S₁.card + 1 ∧
        (∀ s : ℕ, n = s ^ 2 → S₁.card = s ∧ S₂.card = s) :=
  AddSubgroup.exists_isGeneratingPair_zmod n (Nat.le_of_lt hn)

/-- Explicit generating pair of size `p ^ ((k + l) / 2)` for `ZMod (p ^ k) × ZMod (p ^ l)` when
`p` is prime and `k, l` are odd. -/
theorem lem_odd_power {p k l : ℕ} (hp : p.Prime) (hk : Odd k) (hl : Odd l) :
    ∃ S₁ S₂ : Finset (ZMod (p ^ k) × ZMod (p ^ l)),
      AddSubgroup.IsGeneratingPair S₁ S₂ ∧
        S₁.card = p ^ ((k + l) / 2) ∧
        S₂.card = p ^ ((k + l) / 2) :=
  AddSubgroup.exists_isGeneratingPair_zmod_prime_pow_prod hp hk hl

/-- Product of generating pairs on direct products. -/
@[to_additive add_lem_product
  /-- Product of additive generating pairs on direct products. -/]
theorem lem_product {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ S₂ : Finset G₁} {T₁ T₂ : Finset G₂}
    (hS : Subgroup.IsGeneratingPair S₁ S₂) (hT : Subgroup.IsGeneratingPair T₁ T₂) :
    Subgroup.IsGeneratingPair (S₁ ×ˢ T₁) (S₂ ×ˢ T₂) :=
  hS.prod hT

/-- Every finite commutative group `G` admits a generating pair `(S₁, S₂)` with
`S₁.card, S₂.card ≤ 2 * Real.sqrt (Fintype.card G)`. -/
@[to_additive add_thm_abelian
  /-- Every finite additive commutative group `G` admits a generating pair `(S₁, S₂)` with
  `S₁.card, S₂.card ≤ 2 * Real.sqrt (Fintype.card G)`. -/]
theorem thm_abelian (G : Type*) [CommGroup G] [Fintype G] :
    ∃ S₁ S₂ : Finset G,
      Subgroup.IsGeneratingPair S₁ S₂ ∧
        (S₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) ∧
        (S₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) :=
  Subgroup.exists_isGeneratingPair_finite_comm G

/-- Deterministic `≤ 4 √|G|`-query algorithm for the Abelian Hidden Subgroup Problem. -/
@[to_additive addAbelianHSPAlg
  /-- Deterministic `≤ 4 √|G|`-query algorithm for the Additive Abelian Hidden Subgroup Problem. -/]
noncomputable def abelianHSPAlg (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : OracleAlg G (fun _ ↦ S) (Finset G) :=
  let h := Subgroup.exists_isGeneratingPair_finite_comm G
  generatingPairHSPAlg h.choose h.choose_spec.choose

/-- Definitional unfolding of `Papers.arxiv_2104_14436.abelianHSPAlg`. -/
@[to_additive addAbelianHSPAlg_def
  /-- Definitional unfolding of `Papers.arxiv_2104_14436.addAbelianHSPAlg`. -/]
lemma abelianHSPAlg_def (G S : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    abelianHSPAlg G S =
      let h := Subgroup.exists_isGeneratingPair_finite_comm G
      generatingPairHSPAlg h.choose h.choose_spec.choose := rfl

/-- Deterministic `≤ 4 √|G|`-query algorithm solving the Abelian Hidden Subgroup Problem and
recovering all elements of any hidden subgroup. -/
@[to_additive add_cor_ahsp
  /-- Deterministic `≤ 4 √|G|`-query algorithm solving the Additive Abelian Hidden Subgroup Problem
  and recovering all elements of any hidden subgroup. -/]
theorem cor_ahsp (G S : Type*) [CommGroup G] [Fintype G] [DecidableEq G] [DecidableEq S] :
    (∀ f : G → S, ((abelianHSPAlg G S).queries f : ℝ) ≤ 4 * Real.sqrt (Fintype.card G)) ∧
    (∀ (f : G → S) (H : Subgroup G), HidesSubgroup f H →
      ((abelianHSPAlg G S).run f : Set G) = (H : Set G) ∧
      (1 < ((abelianHSPAlg G S).run f).card ↔ H ≠ ⊥)) := by
  let h := Subgroup.exists_isGeneratingPair_finite_comm G
  obtain ⟨hgen, h1, h2⟩ := h.choose_spec.choose_spec
  refine ⟨fun f ↦ ?_, fun f H hf ↦ generatingPairHSPAlg_run_eq_of_isGeneratingPair hgen hf⟩
  have hq : ((abelianHSPAlg G S).queries f : ℝ) ≤
      (h.choose.card : ℝ) + (h.choose_spec.choose.card : ℝ) := by
    exact_mod_cast generatingPairHSPAlg_queries_le h.choose h.choose_spec.choose f
  linarith

end AbelianHSP

section GeneralHSP

/-- Every finite group `G` of order `1 < Fintype.card G` admits a generating pair `(S₁, S₂)` of
sizes at most `Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G)))`. -/
theorem thm_non_abelian (G : Type*) [Group G] [Fintype G] (hn : 1 < Fintype.card G) :
    ∃ S₁ S₂ : Finset G,
      Subgroup.IsGeneratingPair S₁ S₂ ∧
        S₁.card ≤ Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G))) ∧
        S₂.card ≤ Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G))) := by
  obtain ⟨S₁, S₂, hgen, h1, h2⟩ := Subgroup.exists_isGeneratingPair_finite G hn
  exact ⟨S₁, S₂, hgen, h1.le, h2.le⟩

/-- Deterministic `≤ 2 ⌈√(|G| log |G|)⌉`-query algorithm for the Hidden Subgroup Problem over an
arbitrary finite group `G`. -/
noncomputable def generalHSPAlg (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : OracleAlg G (fun _ ↦ S) (Finset G) :=
  if hn : 1 < Fintype.card G then
    let h := Subgroup.exists_isGeneratingPair_finite G hn
    generatingPairHSPAlg h.choose h.choose_spec.choose
  else
    OracleAlg.pure {1}

/-- Definitional unfolding of `Papers.arxiv_2104_14436.generalHSPAlg`. -/
lemma generalHSPAlg_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    generalHSPAlg G S =
      if hn : 1 < Fintype.card G then
        let h := Subgroup.exists_isGeneratingPair_finite G hn
        generatingPairHSPAlg h.choose h.choose_spec.choose
      else
        OracleAlg.pure {1} := rfl

/-- Deterministic `≤ 2 ⌈√(|G| log |G|)⌉`-query algorithm solving the general Hidden Subgroup
Problem and recovering all elements of any hidden subgroup. -/
theorem cor_non_abelian_hsp (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] :
    (∀ f : G → S,
      (generalHSPAlg G S).queries f ≤
        2 * Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G)))) ∧
    (∀ (f : G → S) (H : Subgroup G), HidesSubgroup f H →
      ((generalHSPAlg G S).run f : Set G) = (H : Set G) ∧
      (1 < ((generalHSPAlg G S).run f).card ↔ H ≠ ⊥)) := by
  by_cases hn : 1 < Fintype.card G
  · rw [generalHSPAlg_def, dite_eq_left]
    · dsimp only
      obtain ⟨hgen, h1, h2⟩ :=
        (Subgroup.exists_isGeneratingPair_finite G hn).choose_spec.choose_spec
      refine ⟨fun f ↦ ?_, fun f H hf ↦ generatingPairHSPAlg_run_eq_of_isGeneratingPair hgen hf⟩
      have hq := generatingPairHSPAlg_queries_le
        (Subgroup.exists_isGeneratingPair_finite G hn).choose
        (Subgroup.exists_isGeneratingPair_finite G hn).choose_spec.choose f
      omega
    · exact hn
  · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (Nat.le_of_not_lt hn)
    rw [generalHSPAlg_def, dite_eq_right]
    · refine ⟨fun _ ↦ by simp, fun _ H _ ↦ ⟨?_, ?_⟩⟩
      · ext g
        simp only [OracleAlg.run_pure, Finset.coe_singleton, Set.mem_singleton_iff, SetLike.mem_coe]
        exact ⟨fun hg ↦ hg ▸ H.one_mem, fun _ ↦ Subsingleton.elim g 1⟩
      · simp only [OracleAlg.run_pure, Finset.card_singleton, lt_self_iff_false, false_iff, not_not]
        rw [eq_bot_iff]; intro g _; exact Subsingleton.elim g 1
    · exact hn

/-- Explicit coset-transversal HSP algorithm using an auxiliary subgroup `K : Subgroup G` and a
right coset transversal of `K`. -/
@[to_additive addCosetTransversalHSPAlg
  /-- Explicit coset-transversal additive HSP algorithm using an auxiliary subgroup
  `K : AddSubgroup G` and a right coset transversal of `K`. -/]
noncomputable def cosetTransversalHSPAlg {G : Type*} (S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (K : Subgroup G) :
    OracleAlg G (fun _ ↦ S) (Finset G) :=
  generatingPairHSPAlg K.toFinset (Subgroup.exists_cosetTransversal K).choose

/-- Definitional unfolding of `Papers.arxiv_2104_14436.cosetTransversalHSPAlg`. -/
@[to_additive addCosetTransversalHSPAlg_def
  /-- Definitional unfolding of `Papers.arxiv_2104_14436.addCosetTransversalHSPAlg`. -/]
lemma cosetTransversalHSPAlg_def {G : Type*} (S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (K : Subgroup G) :
    cosetTransversalHSPAlg S K =
      generatingPairHSPAlg K.toFinset (Subgroup.exists_cosetTransversal K).choose := rfl

/-- Explicit coset-transversal HSP bound: for any auxiliary subgroup `K : Subgroup G`,
`cosetTransversalHSPAlg S K` uses at most `Nat.card K + K.index` queries and recovers every
hidden subgroup `H`. -/
@[to_additive add_cor_coset_transversal_hsp
  /-- Explicit coset-transversal additive HSP bound: for any `K : AddSubgroup G`,
  `addCosetTransversalHSPAlg S K` uses at most `Nat.card K + K.index` queries and recovers
  every hidden subgroup `H`. -/]
theorem cor_coset_transversal_hsp {G : Type*} (S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (K : Subgroup G) :
    (∀ f : G → S, (cosetTransversalHSPAlg S K).queries f ≤ Nat.card K + K.index) ∧
    (∀ (f : G → S) (H : Subgroup G), HidesSubgroup f H →
      ((cosetTransversalHSPAlg S K).run f : Set G) = (H : Set G) ∧
      (1 < ((cosetTransversalHSPAlg S K).run f).card ↔ H ≠ ⊥)) := by
  have hspec := (Subgroup.exists_cosetTransversal K).choose_spec
  refine ⟨fun f ↦ ?_, fun f H hf ↦ generatingPairHSPAlg_run_eq_of_isGeneratingPair
    (Subgroup.isGeneratingPair_cosetTransversal K _ hspec.1) hf⟩
  have hq :=
    generatingPairHSPAlg_queries_le K.toFinset (Subgroup.exists_cosetTransversal K).choose f
  rwa [Subgroup.card_toFinset, hspec.2] at hq

end GeneralHSP

section ConcreteWitnesses

/-- Concrete abelian HSP witness on `ZMod 4 × ZMod 2` (order `8`): `addAbelianHSPAlg` recovers the
nontrivial hidden subgroup `AddSubgroup.zmultiples (0, 1)` of `Prod.fst` in `≤ 4 √8` queries. -/
theorem abelianHSP_witness_zmod4_prod_zmod2 :
    let f : ZMod 4 × ZMod 2 → ZMod 4 := Prod.fst
    let H : AddSubgroup (ZMod 4 × ZMod 2) := AddSubgroup.zmultiples (0, 1)
    AddHidesSubgroup f H ∧
      ((addAbelianHSPAlg (ZMod 4 × ZMod 2) (ZMod 4)).queries f : ℝ) ≤ 4 * Real.sqrt 8 ∧
      ((addAbelianHSPAlg (ZMod 4 × ZMod 2) (ZMod 4)).run f : Set (ZMod 4 × ZMod 2)) =
        (H : Set (ZMod 4 × ZMod 2)) ∧
      1 < ((addAbelianHSPAlg (ZMod 4 × ZMod 2) (ZMod 4)).run f).card := by
  intro f H
  have hf : AddHidesSubgroup f H := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have h2 : ∀ b : ZMod 2, ((0 : ZMod 4), b) ∈ H := fun b ↦ by
        fin_cases b; exacts [zero_mem _, AddSubgroup.mem_zmultiples (0, 1)]
      rw [show -x + y = (0, -x.2 + y.2) from Prod.ext (neg_add_eq_zero.mpr hxy) rfl]
      exact h2 (-x.2 + y.2)
    · have h1 := congrArg Prod.fst hk
      simp only [Prod.smul_mk, smul_zero, Prod.fst_add, Prod.fst_neg] at h1
      exact neg_add_eq_zero.mp h1.symm
  have hne : H ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0, 1) : ZMod 4 × ZMod 2) ∈ (⊥ : AddSubgroup (ZMod 4 × ZMod 2)) :=
      hbot ▸ AddSubgroup.mem_zmultiples (0, 1)
    rw [AddSubgroup.mem_bot] at hmem; exact absurd hmem (by decide)
  obtain ⟨hq, hrun⟩ := add_cor_ahsp (ZMod 4 × ZMod 2) (ZMod 4)
  have hcard8 : (Fintype.card (ZMod 4 × ZMod 2) : ℝ) = 8 := by norm_num
  have hq8 := hq f; rw [hcard8] at hq8
  exact ⟨hf, hq8, (hrun f H hf).1, (hrun f H hf).2.mpr hne⟩

/-- Concrete non-abelian HSP witness on `Equiv.Perm (Fin 3)` (order `6`): `generalHSPAlg` recovers
the nontrivial non-normal point stabilizer `MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)`
of `fun σ ↦ σ 0` in `≤ 2 ⌈√(6 log 6)⌉` queries, while `cosetTransversalHSPAlg` with
`Equiv.Perm.sign.ker` uses `≤ 5` queries. -/
theorem generalHSP_witness_perm3 :
    let f : Equiv.Perm (Fin 3) → Fin 3 := fun σ ↦ σ 0
    let H : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    (generalHSPAlg (Equiv.Perm (Fin 3)) (Fin 3)).queries f ≤
        2 * Nat.ceil (Real.sqrt (6 * Real.log 6)) ∧
      ((generalHSPAlg (Equiv.Perm (Fin 3)) (Fin 3)).run f : Set (Equiv.Perm (Fin 3))) =
        (H : Set (Equiv.Perm (Fin 3))) ∧
      1 < ((generalHSPAlg (Equiv.Perm (Fin 3)) (Fin 3)).run f).card ∧
      (cosetTransversalHSPAlg (Fin 3) Equiv.Perm.sign.ker).queries f ≤ 5 := by
  intro f H
  have hne : H ≠ ⊥ := fun hbot ↦ by
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
      hbot ▸ (MulAction.mem_stabilizer_iff.mpr (by decide) : Equiv.swap (1 : Fin 3) 2 ∈ H)
    rw [Subgroup.mem_bot] at hmem; exact absurd (Equiv.ext_iff.mp hmem 1) (by decide)
  obtain ⟨hq, hrun⟩ := cor_non_abelian_hsp (Equiv.Perm (Fin 3)) (Fin 3)
  have hcard6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hq6 := hq f; rw [hcard6] at hq6
  have hcoset := (cor_coset_transversal_hsp (Fin 3) Equiv.Perm.sign.ker).1 f
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hidx2 : (Equiv.Perm.sign.ker : Subgroup (Equiv.Perm (Fin 3))).index = 2 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    decide
  have hcardK3 : Nat.card (Equiv.Perm.sign.ker : Subgroup (Equiv.Perm (Fin 3))) = 3 := by
    have hmul := (Equiv.Perm.sign.ker : Subgroup (Equiv.Perm (Fin 3))).card_mul_index
    rw [hidx2, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)), hcard6,
      Nat.card_eq_fintype_card] at hmul
    rw [Nat.card_eq_fintype_card]; omega
  refine ⟨hq6, (hrun f H hidesSubgroup_perm3_apply_zero).1,
    (hrun f H hidesSubgroup_perm3_apply_zero).2.mpr hne, ?_⟩
  omega

end ConcreteWitnesses

end Papers.arxiv_2104_14436

end
