module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02002.FullSimplexCounterexamples

/-!
# 4-Brunnian Links: Unconditional Lower Bound and Full-Simplex Classification

Formalization of the unconditional 4-variable lower bound `-1 ≤ interactionInfoBits p` on the full
probability 15-simplex and the exact 10-minimizer classification from Section 3 (Theorem 3.2,
*4-links of information*) of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».vec4`, `Papers.«arxiv-2103.02002».vec4_def`: 4-tuple constructor on
  `Fin 4 → α`.
- `Papers.«arxiv-2103.02002».interactionInfoBits_fin_four_decomp`: decomposition of
  `interactionInfoBits p + subsetEntropyBits p {i}` into three conditional pairwise mutual
  informations and a conditional singleton entropy.
- `Papers.«arxiv-2103.02002».fourLink_interactionInfoBits_ge_neg_singleton_entropy` and
  `Papers.«arxiv-2103.02002».fourLink_interactionInfoBits_ge_neg_one`: unconditional lower bounds
  $-H(X_i) \le J_4(p)$ (over arbitrary finite alphabets) and $-1 \le J_4(p)$ (on `Fin 4 → Bool`).
- `Papers.«arxiv-2103.02002».fourLink_min_singleton_and_cond_eq`: characterization of global
  minimizers $J_4(p) = -1$ via unbiased single-variable marginals and vanishing conditional pairwise
  mutual informations.
- `Papers.«arxiv-2103.02002».fourLink_fullSimplex_minimizers_iff`: exact 10-minimizer
  classification on the full 15-simplex (two chiral 4-Brunnian parity laws plus 8 antipodal laws).

## Source correspondence

In `paper1_GSI2021.tex`, Section 3 (Theorem 3.2, lines 124–181):
- Unconditional lower bound $J_4 \ge -\min_i H(X_i) \ge -1$ (line 141):
  `interactionInfoBits_fin_four_decomp`, `fourLink_interactionInfoBits_ge_neg_singleton_entropy`,
  `fourLink_interactionInfoBits_ge_neg_one`.
- Full-simplex minimizer conditions and 10-minimizer classification (lines 124–128, 139–181):
  `fourLink_min_singleton_and_cond_eq`, `fourLink_fullSimplex_minimizers_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section FourLinkLowerBound

/-- Helper constructor for a 4-tuple `(a, b, c, d) : Fin 4 → α`. -/
@[expose] def vec4 {α : Type*} (a b c d : α) : Fin 4 → α := ![a, b, c, d]

/-- Definitional unfolding of `vec4`. -/
lemma vec4_def {α : Type*} (a b c d : α) : vec4 a b c d = ![a, b, c, d] := rfl

private lemma sum_powerset_erase_empty_triple_alt {ι : Type*} [DecidableEq ι]
    (f : Finset ι → ℝ) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (∑ S ∈ ({i, j, l} : Finset ι).powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * f S) =
      f {i} + f {j} + f {l} - f {i, j} - f {i, l} - f {j, l} + f {i, j, l} := by
  have hi_not : i ∉ ({j, l} : Finset ι) := by simp [hij, hil]
  have hcard3 : ({i, j, l} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjl]
  rw [sum_powerset_erase_empty_insert _ hi_not, sum_powerset_erase_empty_pair _ hjl,
    sum_powerset_erase_empty_pair
      (fun S ↦ (-1 : ℝ) ^ ((insert i S).card - 1) * f (insert i S)) hjl]
  simp [Finset.card_pair hij, Finset.card_pair hil, Finset.card_pair hjl, hcard3]; ring

private lemma union_singleton_eq_insert {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    S ∪ {a} = insert a S := by ext x; simp

/-- Decomposition of 4-variable interaction information plus a singleton entropy into three
conditional pairwise mutual informations and a conditional singleton entropy. -/
theorem interactionInfoBits_fin_four_decomp {Y : Fin 4 → Type*}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (∀ i : Fin 4, Y i) → ℝ) {i j l m : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    interactionInfoBits p + subsetEntropyBits p {i} =
      condSubsetMutualInfoBits p {i, l} {j} +
      condSubsetMutualInfoBits p {i, m} {l} +
      condSubsetMutualInfoBits p {i, j} {m} +
      condSubsetEntropyBits p {i} {j, l, m} := by
  have hjlm_card : ({j, l, m} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hjl, hjm]), Finset.card_pair hlm]
  have huniv : ({i, j, l, m} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hij, hil, him]), hjlm_card, Fintype.card_fin]
  have hI4 : interactionInfoBits p = -subsetMutualInfoBits p {i, j, l, m} := by
    rw [interactionInfoBits_def, subsetInteractionInfoBits_def, huniv, Finset.card_univ,
      Fintype.card_fin]; norm_num
  have h1 : subsetMutualInfoBits p (insert i {j, l, m}) =
      subsetMutualInfoBits p {j, l, m} - condSubsetMutualInfoBits p {j, l, m} {i} :=
    subsetMutualInfoBits_insert p ⟨j, Finset.mem_insert_self j {l, m}⟩ (by simp [hij, hil, him])
  have hc1 : condSubsetMutualInfoBits p {j, l, m} {i} =
      subsetEntropyBits p ({j} ∪ {i}) + subsetEntropyBits p ({l} ∪ {i}) +
        subsetEntropyBits p ({m} ∪ {i}) - subsetEntropyBits p ({j, l} ∪ {i}) -
        subsetEntropyBits p ({j, m} ∪ {i}) - subsetEntropyBits p ({l, m} ∪ {i}) +
        subsetEntropyBits p ({j, l, m} ∪ {i}) - subsetEntropyBits p {i} := by
    rw [condSubsetMutualInfoBits_def,
      sum_powerset_erase_empty_triple_alt (fun S ↦ condSubsetEntropyBits p S {i}) hjl hjm hlm]
    simp only [condSubsetEntropyBits_def]; ring
  rw [hI4, show ({i, j, l, m} : Finset (Fin 4)) = insert i {j, l, m} from rfl, h1,
    subsetMutualInfoBits_triple p hjl hjm hlm, hc1, condSubsetMutualInfoBits_pair p hil {j},
    condSubsetMutualInfoBits_pair p him {l}, condSubsetMutualInfoBits_pair p hij {m},
    condSubsetEntropyBits_def]
  simp only [union_singleton_eq_insert, Finset.singleton_union]
  rw [Finset.insert_comm l i {m}, Finset.insert_comm j l {m}, Finset.insert_comm j i {l},
    Finset.insert_comm m i {j}, Finset.pair_comm m j, Finset.pair_comm j i, Finset.pair_comm l i,
    Finset.pair_comm m i]
  ring

private lemma fourLink_neg_singleton_le_of_distinct {Y : Fin 4 → Type*}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {p : (∀ i : Fin 4, Y i) → ℝ} (hp : IsProbDist p) {i j l m : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    -subsetEntropyBits p {i} ≤ interactionInfoBits p := by
  have hd := interactionInfoBits_fin_four_decomp p hij hil him hjl hjm hlm
  have h1 := condSubsetMutualInfoBits_pair_singleton_nonneg hp hil hij hjl.symm
  have h2 := condSubsetMutualInfoBits_pair_singleton_nonneg hp him hil hlm.symm
  have h3 := condSubsetMutualInfoBits_pair_singleton_nonneg hp hij him hjm
  have h4 := condSubsetEntropyBits_nonneg hp {i} {j, l, m}
  linarith

/-- Unconditional 4-variable lower bound on `interactionInfoBits p` (and upper bound on
`mutualInfoBits p`) in terms of any single-variable entropy `subsetEntropyBits p {i}`, over
arbitrary finite alphabets `Y : Fin 4 → Type*`. -/
theorem fourLink_interactionInfoBits_ge_neg_singleton_entropy
    {Y : Fin 4 → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    {p : (∀ j : Fin 4, Y j) → ℝ} (hp : IsProbDist p) (i : Fin 4) :
    -subsetEntropyBits p {i} ≤ interactionInfoBits p ∧
      mutualInfoBits p ≤ subsetEntropyBits p {i} := by
  have hJ : -subsetEntropyBits p {i} ≤ interactionInfoBits p := by
    have hex : ∀ x : Fin 4, ∃ j l m : Fin 4, x ≠ j ∧ x ≠ l ∧ x ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by
      decide
    rcases hex i with ⟨j, l, m, hij, hil, him, hjl, hjm, hlm⟩
    exact fourLink_neg_singleton_le_of_distinct hp hij hil him hjl hjm hlm
  have hI : interactionInfoBits p = -mutualInfoBits p := by
    rw [interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits, Fintype.card_fin]; norm_num
  exact ⟨hJ, by linarith⟩

/-- **Unconditional global lower bound for 4-way interaction information on the full probability
15-simplex**: for every `p : (Fin 4 → Bool) → ℝ` with `IsProbDist p` (without requiring subtuple
independence), `-1 ≤ interactionInfoBits p` and `mutualInfoBits p ≤ 1`. -/
theorem fourLink_interactionInfoBits_ge_neg_one {p : (Fin 4 → Bool) → ℝ}
    (hp : IsProbDist p) :
    -1 ≤ interactionInfoBits p ∧ mutualInfoBits p ≤ 1 := by
  have h0 := fourLink_interactionInfoBits_ge_neg_singleton_entropy hp 0
  have hle := IsProbDist.subsetEntropyBits_singleton_le_one hp 0
  exact ⟨by linarith, by linarith⟩

end FourLinkLowerBound

section FullSimplexMinimizers

private def pairProb (p : (Fin 4 → Bool) → ℝ) (i j : Fin 4) (u v : Bool) : ℝ :=
  marginalProb p {i, j} (fun k ↦ if k.1 = i then u else v)

private def pairCorr (p : (Fin 4 → Bool) → ℝ) (i j : Fin 4) : ℝ :=
  4 * pairProb p i j false false - 1

private lemma pairProb_eq_restrict {p : (Fin 4 → Bool) → ℝ} {i j : Fin 4} (hij : i ≠ j)
    (x : Fin 4 → Bool) :
    marginalProb p {i, j} (Finset.restrict {i, j} x) = pairProb p i j (x i) (x j) := by
  rw [pairProb]; congr 1; ext ⟨k, hk⟩
  by_cases hki : k = i
  · subst hki; simp [Finset.restrict]
  · have hkj : k = j := by simpa [hki] using hk
    subst hkj; simp [Finset.restrict, hij.symm]

private lemma pairProb_symm {p : (Fin 4 → Bool) → ℝ} {i j : Fin 4} (hij : i ≠ j) (u v : Bool) :
    pairProb p i j u v = pairProb p j i v u := by
  rw [pairProb, pairProb, marginalProb_def, marginalProb_def]
  refine Finset.sum_congr (Finset.filter_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
  have hiff : ∀ (a b : Fin 4) (hab : a ≠ b) (c d : Bool),
      (Finset.restrict {a, b} x = fun k ↦ if k.1 = a then c else d) ↔
        (x a = c ∧ x b = d) := fun a b hab c d ↦ ⟨
    fun h ↦ ⟨by simpa [Finset.restrict] using congrFun h ⟨a, by simp⟩,
      by simpa [Finset.restrict, hab.symm] using congrFun h ⟨b, by simp⟩⟩,
    fun ⟨ha, hb⟩ ↦ by
      ext ⟨k, hk⟩; by_cases hka : k = a
      · subst hka; simpa [Finset.restrict] using ha
      · have hkb : k = b := by simpa [hka] using hk
        subst hkb; simpa [Finset.restrict, hab.symm] using hb⟩
  rw [hiff i j hij u v, hiff j i hij.symm v u, and_comm]

private lemma pairProb_add_second {p : (Fin 4 → Bool) → ℝ} {i j : Fin 4} (hij : i ≠ j)
    (u : Bool) :
    pairProb p i j u false + pairProb p i j u true = marginalProb p {i} (fun _ ↦ u) := by
  have hsub : ({i} : Finset (Fin 4)) ⊆ {i, j} := Finset.singleton_subset_iff.mpr (by simp)
  rw [← sum_marginalProb_restrict₂ p hsub (fun _ ↦ u)]
  let x0 : ({i, j} : Finset (Fin 4)) → Bool := fun k ↦ if k.1 = i then u else false
  let x1 : ({i, j} : Finset (Fin 4)) → Bool := fun k ↦ if k.1 = i then u else true
  have hne : x0 ≠ x1 := fun h ↦ by
    have h01 := congrFun h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    simp [x0, x1, hij.symm] at h01
  have hfib : (Finset.univ.filter (fun xT : ({i, j} : Finset (Fin 4)) → Bool ↦
      Finset.restrict₂ (π := fun _ ↦ Bool) hsub xT = (fun _ ↦ u))) = {x0, x1} := by
    ext xT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hcoord : ∀ v : Bool, xT ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ = v →
          xT = fun k ↦ if k.1 = i then u else v := fun v hjv ↦ by
        ext ⟨k, hk⟩; rcases Finset.mem_insert.mp hk with hki | hk'
        · subst hki; simpa using congrFun hx ⟨k, Finset.mem_singleton_self k⟩
        · have hkj : k = j := Finset.mem_singleton.mp hk'
          subst hkj; simp [hij.symm, hjv]
      cases hjv : xT ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      · exact Or.inl (hcoord false hjv)
      · exact Or.inr (hcoord true hjv)
    · rintro (rfl | rfl) <;>
        · ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; simp [Finset.restrict₂, x0, x1]
  rw [hfib, Finset.sum_pair hne]; rfl

private lemma pairProb_values {p : (Fin 4 → Bool) → ℝ}
    (hmarg1 : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    {i j : Fin 4} (hij : i ≠ j) :
    pairProb p i j true true = pairProb p i j false false ∧
    pairProb p i j false true = 1 / 2 - pairProb p i j false false ∧
    pairProb p i j true false = 1 / 2 - pairProb p i j false false := by
  have hff_ft := pairProb_add_second (p := p) hij false
  have htf_tt := pairProb_add_second (p := p) hij true
  have hff_tf := pairProb_add_second (p := p) hij.symm false
  have hft_tt := pairProb_add_second (p := p) hij.symm true
  rw [hmarg1 i _] at hff_ft htf_tt; rw [hmarg1 j _] at hff_tf hft_tt
  rw [pairProb_symm hij.symm false false, pairProb_symm hij.symm false true] at hff_tf
  rw [pairProb_symm hij.symm true false, pairProb_symm hij.symm true true] at hft_tt
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma exists_fourth_coord {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ m : Fin 4, a ≠ m ∧ b ≠ m ∧ c ≠ m := by
  have hex : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ m : Fin 4, a ≠ m ∧ b ≠ m ∧ c ≠ m := by
    decide
  exact hex a b c hab hac hbc

/-- Any probability distribution `p : (Fin 4 → Bool) → ℝ` achieving `interactionInfoBits p = -1`
has unbiased single-variable marginals (`= 1 / 2`) and vanishing conditional pairwise mutual
information (`condSubsetMutualInfoBits p {a, b} {c} = 0`) for all distinct coordinates `a, b, c`. -/
theorem fourLink_min_singleton_and_cond_eq {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hJ : interactionInfoBits p = -1) :
    (∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2) ∧
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      condSubsetMutualInfoBits p {a, b} {c} = 0) := by
  refine ⟨fun i ↦ (IsProbDist.subsetEntropyBits_singleton_eq_one_iff hp i).mp ?_,
      fun a b c hab hac hbc ↦ ?_⟩
  · have h0 := fourLink_interactionInfoBits_ge_neg_singleton_entropy hp i
    have hs := IsProbDist.subsetEntropyBits_singleton_le_one hp i
    linarith
  · rcases exists_fourth_coord hab hac hbc with ⟨m, ham, hbm, hcm⟩
    have hd := interactionInfoBits_fin_four_decomp p hac hab ham hbc.symm hcm hbm
    have h1 := condSubsetMutualInfoBits_pair_singleton_nonneg hp hab hac hbc
    have h2 := condSubsetMutualInfoBits_pair_singleton_nonneg hp ham hab hbm.symm
    have h3 := condSubsetMutualInfoBits_pair_singleton_nonneg hp hac ham hcm
    have h4 := condSubsetEntropyBits_nonneg hp {a} {c, b, m}
    have hs := IsProbDist.subsetEntropyBits_singleton_le_one hp a
    linarith

private lemma cond_indep_of_condSubsetMutualInfoBits_eq_zero
    {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p) {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmarg1 : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hcond : condSubsetMutualInfoBits p {a, b} {c} = 0)
    (x : Fin 4 → Bool) :
    marginalProb p {a, b, c} (Finset.restrict {a, b, c} x) =
      2 * marginalProb p {a, c} (Finset.restrict {a, c} x) *
        marginalProb p {b, c} (Finset.restrict {b, c} x) := by
  let T : Finset (Fin 4) := {a, b, c}
  have hacT : ({a, c} : Finset (Fin 4)) ⊆ T := by simp [T]
  have hbcT : ({b, c} : Finset (Fin 4)) ⊆ T := by simp [T]
  have hcT : ({c} : Finset (Fin 4)) ⊆ T := by simp [T]
  let pT : (T → Bool) → ℝ := marginalProb p T
  let qT : (T → Bool) → ℝ := fun xT ↦
    2 * marginalProb p {a, c} (Finset.restrict₂ (π := fun _ ↦ Bool) hacT xT) *
      marginalProb p {b, c} (Finset.restrict₂ (π := fun _ ↦ Bool) hbcT xT)
  have hpT : IsProbDist pT := isProbDist_marginalProb hp T
  have hqT : IsProbDist qT := by
    refine isProbDist_iff.mpr ⟨fun xT ↦ mul_nonneg (mul_nonneg (by norm_num)
      (marginalProb_nonneg hp.nonneg _ _)) (marginalProb_nonneg hp.nonneg _ _), ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.restrict₂ (π := fun _ ↦ Bool) hbcT)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ xbc : ({b, c} : Finset (Fin 4)) → Bool,
        (∑ xT : T → Bool with Finset.restrict₂ (π := fun _ ↦ Bool) hbcT xT = xbc, qT xT) =
          marginalProb p {b, c} xbc := by
      intro xbc
      let mkT : Bool → T → Bool := fun v ⟨i, _⟩ ↦
        if i = a then v else if i = b then xbc ⟨b, by simp⟩ else xbc ⟨c, by simp⟩
      have hne : mkT false ≠ mkT true := fun h ↦ by
        have ha := congrFun h ⟨a, by simp [T]⟩; simp [mkT] at ha
      have hset : Finset.univ.filter (fun xT : T → Bool ↦
          Finset.restrict₂ (π := fun _ ↦ Bool) hbcT xT = xbc) = {mkT false, mkT true} := by
        ext xT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hcoord : ∀ v : Bool, xT ⟨a, by simp [T]⟩ = v → xT = mkT v := fun v hav ↦ by
            ext ⟨i, hi⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp [mkT, hav]
            · rcases Finset.mem_insert.mp hi' with rfl | hi''
              · have h1 := congrFun hx ⟨i, by simp⟩
                simpa [mkT, hab.symm] using h1
              · obtain rfl := Finset.mem_singleton.mp hi''
                have h1 := congrFun hx ⟨i, by simp⟩
                simpa [mkT, hac.symm, hbc.symm] using h1
          cases hav : xT ⟨a, by simp [T]⟩
          · exact Or.inl (hcoord false hav)
          · exact Or.inr (hcoord true hav)
        · rintro (rfl | rfl) <;>
            · ext ⟨i, hi⟩; rcases Finset.mem_insert.mp hi with rfl | hi'
              · simp [Finset.restrict₂, mkT, hab.symm]
              · obtain rfl := Finset.mem_singleton.mp hi'
                simp [Finset.restrict₂, mkT, hac.symm, hbc.symm]
      have hres_bc : ∀ v : Bool,
          Finset.restrict₂ (π := fun _ ↦ Bool) hbcT (mkT v) = xbc := fun v ↦ by
        ext ⟨i, hi⟩; rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp [Finset.restrict₂, mkT, hab.symm]
        · obtain rfl := Finset.mem_singleton.mp hi'
          simp [Finset.restrict₂, mkT, hac.symm, hbc.symm]
      have hres_ac : ∀ v : Bool,
          marginalProb p {a, c} (Finset.restrict₂ (π := fun _ ↦ Bool) hacT (mkT v)) =
            pairProb p a c v (xbc ⟨c, by simp⟩) := fun v ↦ by
        rw [pairProb]; congr 1; ext ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp [Finset.restrict₂, mkT]
        · obtain rfl := Finset.mem_singleton.mp hi'
          simp [Finset.restrict₂, mkT, hac.symm, hbc.symm]
      rw [hset, Finset.sum_pair hne]; dsimp [qT]
      rw [hres_bc false, hres_bc true, hres_ac false, hres_ac true]
      have hadd := pairProb_add_second (p := p) hac.symm (xbc ⟨c, by simp⟩)
      rw [pairProb_symm hac.symm _ false, pairProb_symm hac.symm _ true, hmarg1 c _] at hadd
      calc 2 * pairProb p a c false (xbc ⟨c, by simp⟩) * marginalProb p {b, c} xbc +
            2 * pairProb p a c true (xbc ⟨c, by simp⟩) * marginalProb p {b, c} xbc
          = 2 * (pairProb p a c false (xbc ⟨c, by simp⟩) +
              pairProb p a c true (xbc ⟨c, by simp⟩)) * marginalProb p {b, c} xbc := by ring
        _ = marginalProb p {b, c} xbc := by rw [hadd]; norm_num
    simp_rw [hfib]
    rw [sum_marginalProb_eq_sum (X := fun _ : Fin 4 ↦ Bool) p {b, c}, hp.sum_eq_one]
  have hsupp : ∀ xT : T → Bool, pT xT ≠ 0 → qT xT ≠ 0 := by
    intro xT hpT0
    have hpT_pos : 0 < pT xT := lt_of_le_of_ne (hpT.nonneg xT) (Ne.symm hpT0)
    have hsub_pos : ∀ {U : Finset (Fin 4)} (hU : U ⊆ T),
        0 < marginalProb p U (Finset.restrict₂ (π := fun _ ↦ Bool) hU xT) := fun {U} hU ↦ by
      have hle : pT xT ≤ marginalProb p U (Finset.restrict₂ (π := fun _ ↦ Bool) hU xT) := by
        rw [← sum_marginalProb_restrict₂ p hU (Finset.restrict₂ (π := fun _ ↦ Bool) hU xT)]
        exact Finset.single_le_sum (fun y _ ↦ hpT.nonneg y)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      exact lt_of_lt_of_le hpT_pos hle
    have hac_pos := hsub_pos hacT
    have hbc_pos := hsub_pos hbcT
    exact (by dsimp [qT]; positivity : 0 < qT xT).ne'
  have hkl : klDivBits pT qT = 0 := by
    have hlog_ratio := condSubsetMutualInfoBits_pair_singleton_eq_log_ratio hp.nonneg hab (k := c)
    rw [hcond] at hlog_ratio; rw [klDivBits_def]
    have hfib_sum : (∑ y : Fin 4 → Bool,
        if p y = 0 then 0 else p y * Real.log
          ((marginalProb p {a, c} (Finset.restrict {a, c} y) *
            marginalProb p {b, c} (Finset.restrict {b, c} y)) /
           (marginalProb p {c} (Finset.restrict {c} y) *
            marginalProb p {a, b, c} (Finset.restrict {a, b, c} y)))) =
        ∑ xT : T → Bool, if pT xT = 0 then 0 else pT xT * Real.log (qT xT / pT xT) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := T.restrict) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun xT _ ↦ ?_
      by_cases hpT0 : pT xT = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpT0)]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hpy0 : p y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hp.nonneg z).mp
          (by simpa [pT, marginalProb_def] using hpT0) y hy
        simp [hpy0]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpT0 h)]
        have hcongr : ∀ y ∈ Finset.univ.filter (fun z : Fin 4 → Bool ↦ T.restrict z = xT),
            (if p y = 0 then 0 else p y * Real.log
              ((marginalProb p {a, c} (Finset.restrict {a, c} y) *
                marginalProb p {b, c} (Finset.restrict {b, c} y)) /
               (marginalProb p {c} (Finset.restrict {c} y) *
                marginalProb p {a, b, c} (Finset.restrict {a, b, c} y)))) =
            p y * Real.log (qT xT / pT xT) := fun y hy ↦ by
          have hyT : T.restrict y = xT := (Finset.mem_filter.mp hy).2
          have hres : ∀ {U : Finset (Fin 4)} (hU : U ⊆ T),
              Finset.restrict U y = Finset.restrict₂ (π := fun _ ↦ Bool) hU xT := fun hU ↦ by
            ext ⟨i, hi⟩; rw [← hyT]; rfl
          have hfrac : (marginalProb p {a, c} (Finset.restrict {a, c} y) *
              marginalProb p {b, c} (Finset.restrict {b, c} y)) /
              (marginalProb p {c} (Finset.restrict {c} y) *
               marginalProb p {a, b, c} (Finset.restrict {a, b, c} y)) =
              qT xT / pT xT := by
            rw [hres hacT, hres hbcT, hres hcT, show Finset.restrict {a, b, c} y = xT from hyT,
              hmarg1 c (Finset.restrict₂ (π := fun _ ↦ Bool) hcT xT)]
            dsimp [pT, qT]; ring
          rw [hfrac]
          by_cases hpy0 : p y = 0
          · simp [hpy0]
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpy0 h)]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
        exact congrArg (· * Real.log (qT xT / pT xT)) (marginalProb_def p T xT).symm
    rw [← hfib_sum, ← hlog_ratio]
  have hpq : pT = qT := (klDivBits_eq_zero_iff hpT hqT hsupp).mp hkl
  exact congrFun hpq (Finset.restrict T x)

private lemma pairCorr_symm {p : (Fin 4 → Bool) → ℝ} {i j : Fin 4} (hij : i ≠ j) :
    pairCorr p i j = pairCorr p j i := by
  rw [pairCorr, pairCorr, pairProb_symm hij false false]

private lemma pairCorr_mul {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hmarg1 : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hcond : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → condSubsetMutualInfoBits p {a, b} {c} = 0)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairCorr p a b = pairCorr p a c * pairCorr p b c := by
  have habc_sub : ({a, b} : Finset (Fin 4)) ⊆ {a, b, c} := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto
  let x0 : Fin 4 → Bool := fun _ ↦ false
  let x1 : Fin 4 → Bool := Function.update (fun _ ↦ false) c true
  have hne : Finset.restrict {a, b, c} x0 ≠ Finset.restrict {a, b, c} x1 := fun h ↦ by
    have hc := congrFun h ⟨c, by simp⟩; simp [Finset.restrict, x0, x1] at hc
  have hfib : (Finset.univ.filter (fun xT : ({a, b, c} : Finset (Fin 4)) → Bool ↦
      Finset.restrict₂ (π := fun _ ↦ Bool) habc_sub xT = (fun _ ↦ false))) =
      {Finset.restrict {a, b, c} x0, Finset.restrict {a, b, c} x1} := by
    ext xT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hcoord : ∀ (x : Fin 4 → Bool), x a = false → x b = false → xT ⟨c, by simp⟩ = x c →
          xT = Finset.restrict {a, b, c} x := fun x hxa hxb hxc ↦ by
        ext ⟨k, hk⟩; rcases Finset.mem_insert.mp hk with rfl | hk'
        · simpa [Finset.restrict, hxa] using congrFun hx ⟨k, Finset.mem_insert_self k {b}⟩
        · rcases Finset.mem_insert.mp hk' with rfl | hk''
          · simpa [Finset.restrict, hxb] using
              congrFun hx ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
          · obtain rfl := Finset.mem_singleton.mp hk''
            simpa [Finset.restrict] using hxc
      cases hcv : xT ⟨c, by simp⟩
      · exact Or.inl (hcoord x0 rfl rfl hcv)
      · exact Or.inr (hcoord x1 (Function.update_of_ne hac true (fun _ ↦ false))
          (Function.update_of_ne hbc true (fun _ ↦ false)) (by simp [x1, hcv]))
    · rintro (rfl | rfl) <;>
        · ext ⟨k, hk⟩; rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [Finset.restrict₂, Finset.restrict, x0, x1, hac]
          · obtain rfl := Finset.mem_singleton.mp hk'
            simp [Finset.restrict₂, Finset.restrict, x0, x1, hbc]
  have hsum := sum_marginalProb_restrict₂ p habc_sub (fun _ : ({a, b} : Finset (Fin 4)) ↦ false)
  have hab_eq : marginalProb p {a, b} (fun _ : ({a, b} : Finset (Fin 4)) ↦ false) =
      pairProb p a b false false := by simp [pairProb]
  have hci0 := cond_indep_of_condSubsetMutualInfoBits_eq_zero hp hab hac hbc
    hmarg1 (hcond a b c hab hac hbc) x0
  have hci1 := cond_indep_of_condSubsetMutualInfoBits_eq_zero hp hab hac hbc
    hmarg1 (hcond a b c hab hac hbc) x1
  rw [hab_eq, hfib, Finset.sum_pair hne, hci0, hci1, pairProb_eq_restrict hac x0,
    pairProb_eq_restrict hbc x0, pairProb_eq_restrict hac x1, pairProb_eq_restrict hbc x1] at hsum
  have hft_ac := (pairProb_values hmarg1 hac).2.1
  have hft_bc := (pairProb_values hmarg1 hbc).2.1
  dsimp only [x1] at hsum
  rw [Function.update_of_ne hac true (fun _ ↦ false),
    Function.update_of_ne hbc true (fun _ ↦ false),
    Function.update_self c true (fun _ ↦ false), hft_ac, hft_bc] at hsum
  dsimp [pairCorr]; linarith

private lemma fourLink_brunnian_case {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hJ : interactionInfoBits p = -1)
    (hmarg1 : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hcond : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → condSubsetMutualInfoBits p {a, b} {c} = 0)
    (hzero : ∀ i j : Fin 4, i ≠ j → pairCorr p i j = 0) :
    p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true := by
  have hpair : ∀ {i j : Fin 4} (hij : i ≠ j) (xS : ({i, j} : Finset (Fin 4)) → Bool),
      marginalProb p {i, j} xS = 1 / 4 := by
    intro i j hij xS
    have hff : pairProb p i j false false = 1 / 4 := by
      have hcorr := hzero i j hij; dsimp [pairCorr] at hcorr; linarith
    have hvals := pairProb_values hmarg1 hij
    let u := xS ⟨i, Finset.mem_insert_self i {j}⟩
    let v := xS ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    have hxS : xS = fun k ↦ if k.1 = i then u else v := by
      ext ⟨k, hk⟩; by_cases hki : k = i
      · subst hki; simp [u]
      · have hkj : k = j := by simpa [hki] using hk
        subst hkj; simp [v, hij.symm]
    rw [hxS]; change pairProb p i j u v = 1 / 4; cases u <;> cases v <;> linarith
  have hind : IsSubtupleIndependent p := by
    intro S hSuniv xS
    have hScard : S.card < 4 := by
      have hle : S.card ≤ Fintype.card (Fin 4) := Finset.card_le_univ S
      rw [Fintype.card_fin] at hle
      exact lt_of_le_of_ne hle fun hEq ↦ hSuniv (Finset.eq_univ_of_card S (by simpa using hEq))
    simp_rw [hmarg1]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div_pow]
    interval_cases hcard : S.card
    · obtain rfl := Finset.card_eq_zero.mp hcard; simp [marginalProb_empty, hp.sum_eq_one]
    · rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩; simpa using hmarg1 i xS
    · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩; rw [hpair hij xS]; norm_num
    · rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
      let x : Fin 4 → Bool := fun k ↦
        if hk : k ∈ ({a, b, c} : Finset (Fin 4)) then xS ⟨k, hk⟩ else false
      have hx : Finset.restrict {a, b, c} x = xS := by
        ext ⟨k, hk⟩; dsimp [Finset.restrict, x]; split_ifs; rfl
      rw [← hx, cond_indep_of_condSubsetMutualInfoBits_eq_zero hp hab hac hbc
        hmarg1 (hcond a b c hab hac hbc) x, hpair hac _, hpair hbc _]
      norm_num
  exact (isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff (by decide) hp).mp ⟨hind, hJ⟩

private lemma fourLink_antipodal_case {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hmarg1 : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hcond : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → condSubsetMutualInfoBits p {a, b} {c} = 0)
    (hne : ¬ ∀ i j : Fin 4, i ≠ j → pairCorr p i j = 0) :
    ∃ u : Fin 4 → Bool, p = antipodalProb u := by
  push Not at hne
  rcases hne with ⟨a, b, hab, hnonzero⟩
  have hsq_other : ∀ {x y z : Fin 4}, x ≠ y → pairCorr p x y ≠ 0 →
      x ≠ z → y ≠ z → (pairCorr p y z) ^ 2 = 1 := fun {x y z} hxy hnz hxz hyz ↦ by
    have h1 := pairCorr_mul hp hmarg1 hcond hxy hxz hyz
    have h2 := pairCorr_mul hp hmarg1 hcond hxz hxy hyz.symm
    rw [pairCorr_symm hyz.symm] at h2
    exact mul_left_cancel₀ hnz (by
      calc pairCorr p x y * (pairCorr p y z) ^ 2
          = (pairCorr p x y * pairCorr p y z) * pairCorr p y z := by ring
        _ = pairCorr p x y * 1 := by rw [← h2, ← h1, mul_one])
  have hsq_all : ∀ i j : Fin 4, i ≠ j → (pairCorr p i j) ^ 2 = 1 := by
    have hba : pairCorr p b a ≠ 0 := by rwa [pairCorr_symm hab.symm]
    have ha_other : ∀ z : Fin 4, a ≠ z → b ≠ z → (pairCorr p a z) ^ 2 = 1 :=
      fun z haz hbz ↦ hsq_other hab.symm hba hbz haz
    have hb_other : ∀ z : Fin 4, a ≠ z → b ≠ z → (pairCorr p b z) ^ 2 = 1 :=
      fun z haz hbz ↦ hsq_other hab hnonzero haz hbz
    have hab_sq : (pairCorr p a b) ^ 2 = 1 := by
      have hex3 : ∀ x y : Fin 4, x ≠ y → ∃ c₀ : Fin 4, x ≠ c₀ ∧ y ≠ c₀ := by decide
      rcases hex3 a b hab with ⟨c₀, hac₀, hbc₀⟩
      rw [pairCorr_mul hp hmarg1 hcond hab hac₀ hbc₀, mul_pow,
        ha_other c₀ hac₀ hbc₀, hb_other c₀ hac₀ hbc₀, one_mul]
    intro i j hij
    by_cases hia : i = a
    · subst hia; by_cases hjb : j = b
      · subst hjb; exact hab_sq
      · exact ha_other j hij (Ne.symm hjb)
    · by_cases hib : i = b
      · subst hib; by_cases hja : j = a
        · subst hja; rw [pairCorr_symm hij]; exact hab_sq
        · exact hb_other j (Ne.symm hja) hij
      · have hia_sq : (pairCorr p i a) ^ 2 = 1 := by
          rw [pairCorr_symm hia]; exact ha_other i (Ne.symm hia) (Ne.symm hib)
        by_cases hja : j = a
        · subst hja; exact hia_sq
        · by_cases hjb : j = b
          · subst hjb; rw [pairCorr_symm hij]; exact hb_other i (Ne.symm hia) (Ne.symm hib)
          · have hja_sq : (pairCorr p j a) ^ 2 = 1 := by
              rw [pairCorr_symm hja]; exact ha_other j (Ne.symm hja) (Ne.symm hjb)
            rw [pairCorr_mul hp hmarg1 hcond hij hia hja, mul_pow, hia_sq, hja_sq, one_mul]
  let u : Fin 4 → Bool :=
    fun i ↦ if h : i = 0 then false else decide (pairProb p 0 i false false = 0)
  have hu0 : u 0 = false := by simp [u]
  have hzero_pair : ∀ i : Fin 4, i ≠ 0 →
      pairProb p 0 i false (!u i) = 0 ∧ pairProb p 0 i true (u i) = 0 := fun i hi ↦ by
    have h0i : (0 : Fin 4) ≠ i := hi.symm
    have hsq := sq_eq_one_iff.mp (hsq_all 0 i h0i)
    have hvals := pairProb_values hmarg1 h0i
    rw [show u i = decide (pairProb p 0 i false false = 0) by simp [u, hi]]
    rcases hsq with h1 | hm1
    · have hff : pairProb p 0 i false false = 1 / 2 := by dsimp [pairCorr] at h1; linarith
      simp only [decide_eq_false_iff_not.mpr (by linarith : pairProb p 0 i false false ≠ 0),
        Bool.not_false]
      exact ⟨by linarith, by linarith⟩
    · have hff : pairProb p 0 i false false = 0 := by dsimp [pairCorr] at hm1; linarith
      simp only [decide_eq_true_eq.mpr hff, Bool.not_true]
      exact ⟨by linarith, by linarith⟩
  have hout : ∀ x : Fin 4 → Bool, x ≠ u → x ≠ (fun i ↦ !u i) → p x = 0 := by
    intro x hxu hxnu
    cases hx0 : x 0
    · obtain ⟨i, hi_ne⟩ : ∃ i : Fin 4, x i ≠ u i := by
        by_contra hall; push Not at hall; exact hxu (funext hall)
      have hi0 : i ≠ 0 := fun h ↦ by subst h; simp [hx0, hu0] at hi_ne
      have hxi : x i = !u i := by cases h1 : x i <;> cases h2 : u i <;> simp_all
      have hle := le_marginalProb_of_nonneg hp.nonneg {0, i} x
      rw [pairProb_eq_restrict hi0.symm x, hx0, hxi, (hzero_pair i hi0).1] at hle
      exact le_antisymm hle (hp.nonneg x)
    · obtain ⟨i, hi_ne⟩ : ∃ i : Fin 4, x i ≠ !u i := by
        by_contra hall; push Not at hall; exact hxnu (funext hall)
      have hi0 : i ≠ 0 := fun h ↦ by subst h; simp [hx0, hu0] at hi_ne
      have hxi : x i = u i := by cases h1 : x i <;> cases h2 : u i <;> simp_all
      have hle := le_marginalProb_of_nonneg hp.nonneg {0, i} x
      rw [pairProb_eq_restrict hi0.symm x, hx0, hxi, (hzero_pair i hi0).2] at hle
      exact le_antisymm hle (hp.nonneg x)
  have hval_at : ∀ (b : Bool) (w : Fin 4 → Bool), w 0 = b →
      (∀ y : Fin 4 → Bool, y 0 = b → y ≠ w → p y = 0) → p w = 1 / 2 := by
    intro b w hw0 hother
    have hm : (∑ x : Fin 4 → Bool with Finset.restrict {0} x = (fun _ ↦ b), p x) = 1 / 2 := by
      simpa [marginalProb_def] using hmarg1 0 (fun _ ↦ b)
    have hsingle : (∑ x : Fin 4 → Bool with Finset.restrict {0} x = (fun _ ↦ b), p x) = p w := by
      refine Finset.sum_eq_single w (fun y hy hyw ↦ ?_) (fun hw ↦ False.elim (hw ?_))
      · exact hother y (congrFun (Finset.mem_filter.mp hy).2 ⟨0, Finset.mem_singleton_self 0⟩) hyw
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; exact hw0
    exact hsingle.symm.trans hm
  have hpu : p u = 1 / 2 := hval_at false u hu0 fun y hy0 hyu ↦
    hout y hyu fun h ↦ by have h0 := congrFun h 0; simp [hy0, hu0] at h0
  have hpnu : p (fun i ↦ !u i) = 1 / 2 := hval_at true (fun i ↦ !u i) (by simp [hu0])
    fun y hy0 hynu ↦ hout y (fun h ↦ by have h0 := congrFun h 0; simp [hy0, hu0] at h0) hynu
  refine ⟨u, ?_⟩; ext x; rw [antipodalProb_def]
  by_cases hx1 : x = u
  · subst hx1; simp [hpu]
  · by_cases hx2 : x = (fun i ↦ !u i)
    · subst hx2; simp [hpnu]
    · simp [hx1, hx2, hout x hx1 hx2]

/-- **Exact 10-minimizer classification on the full probability 15-simplex**: for any probability
distribution `p : (Fin 4 → Bool) → ℝ`, `interactionInfoBits p = -1` if and only if `p` is one of
the two chiral 4-Brunnian parity distributions (`brunnianParityProb 4 false` or
`brunnianParityProb 4 true`) or one of the 8 antipodal two-point distributions `antipodalProb u`.
-/
theorem fourLink_fullSimplex_minimizers_iff {p : (Fin 4 → Bool) → ℝ}
    (hp : IsProbDist p) :
    interactionInfoBits p = -1 ↔
      p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true ∨
      ∃ u : Fin 4 → Bool, p = antipodalProb u := by
  constructor
  · intro hJ
    obtain ⟨hmarg1, hcond⟩ := fourLink_min_singleton_and_cond_eq hp hJ
    by_cases hzero : ∀ i j : Fin 4, i ≠ j → pairCorr p i j = 0
    · rcases fourLink_brunnian_case hp hJ hmarg1 hcond hzero with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (fourLink_antipodal_case hp hmarg1 hcond hzero))
  · rintro (rfl | rfl | ⟨u, rfl⟩)
    · exact interactionInfoBits_brunnianParityProb (by decide) false
    · exact interactionInfoBits_brunnianParityProb (by decide) true
    · exact interactionInfoBits_antipodalProb_even (by decide) (by decide) u

end FullSimplexMinimizers

end Papers.arxiv_2103_02002
