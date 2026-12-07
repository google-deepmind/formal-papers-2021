module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11665.CodingCriteria

/-!
# Coset Evaluation Sets `S` and `T`

This module constructs the coset-union evaluation sets `S` (Eq. (1)) and `T` (Eq. (4)) over a
finite field `F` of odd square order `q = r ^ 2` inside `namespace Papers.arxiv_2103_11665`,
and proves coset distinctness, left-right disjointness, exact cardinalities, evenness,
nonemptiness, cardinality bounds (`≤ q - 1`), and quadratic-character squareness of the total
evaluation product.

## Main declarations

* `Papers.arxiv_2103_11665.pow_div_ne_of_lt_div_gcd`,
  `Papers.arxiv_2103_11665.odd_pow_half_div_ne_of_lt_div_gcd`: coset distinctness lemmas.
* `Papers.arxiv_2103_11665.evalSetSLeft`, `Papers.arxiv_2103_11665.evalSetSRight`,
  `Papers.arxiv_2103_11665.evalSetS`: evaluation set `S` (Eq. (1)).
* `Papers.arxiv_2103_11665.evalSetTLeft`, `Papers.arxiv_2103_11665.evalSetTRight`,
  `Papers.arxiv_2103_11665.evalSetT`: evaluation set `T` (Eq. (4)).
* `Papers.arxiv_2103_11665.card_evalSetS`, `Papers.arxiv_2103_11665.even_card_evalSetS`,
  `Papers.arxiv_2103_11665.card_evalSetS_le`,
  `Papers.arxiv_2103_11665.quadraticChar_neg_prod_evalSetS`: cardinality, parity, bound, and
  total-product character for `S`.
* `Papers.arxiv_2103_11665.card_evalSetT`, `Papers.arxiv_2103_11665.even_card_evalSetT`,
  `Papers.arxiv_2103_11665.card_evalSetT_le`,
  `Papers.arxiv_2103_11665.quadraticChar_neg_prod_evalSetT`: cardinality, parity, bound, and
  total-product character for `T`.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`, Sec. 3):
  * Eq. (1) (``): `evalSetS`, `card_evalSetS`, `even_card_evalSetS`,
    `quadraticChar_neg_prod_evalSetS`.
  * Eq. (4) (``): `evalSetT`, `card_evalSetT`, `even_card_evalSetT`,
    `quadraticChar_neg_prod_evalSetT`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti

namespace Papers.arxiv_2103_11665

/-! ### 1. Coset Distinctness and the Evaluation Sets `S` and `T` -/

section EvaluationSetDefinitions

variable {F : Type*} [Field F]

/-- If `orderOf θ = N` (`0 < N`), `a ∣ N`, `b ∣ N`, and `i₁ < i₂ < a / Nat.gcd a b`, then
`(((θ ^ b) ^ i₁ : Fˣ) : F) ^ (N / a) ≠ (((θ ^ b) ^ i₂ : Fˣ) : F) ^ (N / a)`. -/
theorem pow_div_ne_of_lt_div_gcd {θ : Fˣ} {N a b i₁ i₂ : ℕ}
    (hθ : orderOf θ = N) (hN : 0 < N) (ha : a ∣ N) (hb : b ∣ N)
    (h12 : i₁ < i₂) (hi₂ : i₂ < a / Nat.gcd a b) :
    (((θ ^ b) ^ i₁ : Fˣ) : F) ^ (N / a) ≠ (((θ ^ b) ^ i₂ : Fˣ) : F) ^ (N / a) := by
  intro heq
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hN
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hN
  have hma0 : 0 < N / a := Nat.div_pos (Nat.le_of_dvd hN ha) ha0
  have hu : (θ ^ b) ^ (i₁ * (N / a)) = (θ ^ b) ^ (i₂ * (N / a)) := by
    apply Units.ext
    simpa [pow_mul, Units.val_pow_eq_pow_val] using heq
  have hdiff : θ ^ (b * (N / a) * (i₂ - i₁)) = 1 := by
    apply mul_left_cancel (a := (θ ^ b) ^ (i₁ * (N / a)))
    rw [mul_one, ← pow_mul, ← pow_add]
    have hexp : b * (i₁ * (N / a)) + b * (N / a) * (i₂ - i₁) = b * (i₂ * (N / a)) := by
      have hsub : i₁ + (i₂ - i₁) = i₂ := Nat.add_sub_of_le h12.le
      calc b * (i₁ * (N / a)) + b * (N / a) * (i₂ - i₁)
          = b * (N / a) * (i₁ + (i₂ - i₁)) := by ring
        _ = b * (i₂ * (N / a)) := by rw [hsub]; ring
    rw [hexp, pow_mul, ← hu, ← pow_mul]
  have hdvdN : N ∣ b * (N / a) * (i₂ - i₁) := by
    have h := orderOf_dvd_of_pow_eq_one hdiff
    rwa [hθ] at h
  have ha_ma : a * (N / a) = N := Nat.mul_div_cancel' ha
  have hdvd_mul : (N / a) * a ∣ (N / a) * (b * (i₂ - i₁)) := by
    rw [mul_comm (N / a) a, ha_ma]
    convert hdvdN using 1
    ring
  have hab : a ∣ b * (i₂ - i₁) := (Nat.mul_dvd_mul_iff_left hma0).mp hdvd_mul
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
  have ha_g : Nat.gcd a b * (a / Nat.gcd a b) = a :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_g : Nat.gcd a b * (b / Nat.gcd a b) = b :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hdvd_g : Nat.gcd a b * (a / Nat.gcd a b) ∣
      Nat.gcd a b * ((b / Nat.gcd a b) * (i₂ - i₁)) := by
    have hmul : Nat.gcd a b * ((b / Nat.gcd a b) * (i₂ - i₁)) = b * (i₂ - i₁) := by
      rw [← mul_assoc, hb_g]
    rwa [ha_g, hmul]
  have hcop : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
    Nat.coprime_div_gcd_div_gcd hg0
  have hdvd_diff : a / Nat.gcd a b ∣ i₂ - i₁ :=
    hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg0).mp hdvd_g)
  have hle : a / Nat.gcd a b ≤ i₂ - i₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h12) hdvd_diff
  omega

/-- If further `Even b`, the odd powers `(θ ^ (b / 2)) ^ (2 * i + 1)` have distinct `(N / a)`-th
powers for `0 ≤ i₁ < i₂ < a / Nat.gcd a b`. -/
theorem odd_pow_half_div_ne_of_lt_div_gcd {θ : Fˣ} {N a b i₁ i₂ : ℕ}
    (hθ : orderOf θ = N) (hN : 0 < N) (ha : a ∣ N) (hb : b ∣ N) (hbeven : Even b)
    (h12 : i₁ < i₂) (hi₂ : i₂ < a / Nat.gcd a b) :
    (((θ ^ (b / 2)) ^ (2 * i₁ + 1) : Fˣ) : F) ^ (N / a) ≠
      (((θ ^ (b / 2)) ^ (2 * i₂ + 1) : Fˣ) : F) ^ (N / a) := by
  have hb2 : 2 * (b / 2) = b := Nat.mul_div_cancel' (even_iff_two_dvd.mp hbeven)
  have hsplit : ∀ i : ℕ, (θ ^ (b / 2)) ^ (2 * i + 1) = θ ^ (b / 2) * (θ ^ b) ^ i := by
    intro i
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    calc b / 2 * (2 * i + 1) = (2 * (b / 2)) * i + b / 2 := by ring
      _ = b / 2 + b * i := by rw [hb2]; ring
  rw [hsplit i₁, hsplit i₂, Units.val_mul, Units.val_mul, mul_pow, mul_pow]
  intro heq
  have hne0 : ((θ ^ (b / 2) : Fˣ) : F) ^ (N / a) ≠ 0 :=
    pow_ne_zero _ (θ ^ (b / 2)).ne_zero
  exact pow_div_ne_of_lt_div_gcd hθ hN ha hb h12 hi₂ (mul_left_cancel₀ hne0 heq)

variable [Fintype F] [DecidableEq F]

/-- The left coset union `⋃_{i=0}^{s-1} β^i A` of the first evaluation set, where
`α = θ ^ a`, `β = θ ^ b`, and `A = Subgroup.zpowers α`. -/
def evalSetSLeft (θ : Fˣ) (a b s : ℕ) : Finset F :=
  (Finset.range s).biUnion fun i ↦ cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i)

/-- Explicit definition of `evalSetSLeft`. -/
theorem evalSetSLeft_def (θ : Fˣ) (a b s : ℕ) :
    evalSetSLeft θ a b s =
      (Finset.range s).biUnion fun i ↦
        cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i) := (rfl)

/-- The right coset union `⋃_{j=0}^{t-1} γ^{2j+1} B` of the first evaluation set, where
`γ = θ ^ (a / 2)`, `β = θ ^ b`, and `B = Subgroup.zpowers β`. -/
def evalSetSRight (θ : Fˣ) (a b t : ℕ) : Finset F :=
  (Finset.range t).biUnion fun j ↦
    cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * j + 1))

/-- Explicit definition of `evalSetSRight`. -/
theorem evalSetSRight_def (θ : Fˣ) (a b t : ℕ) :
    evalSetSRight θ a b t =
      (Finset.range t).biUnion fun j ↦
        cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * j + 1)) := (rfl)

/-- The first coset-union evaluation set
`S = (⋃_{i=0}^{s-1} β^i A) ∪ (⋃_{j=0}^{t-1} γ^{2j+1} B)`. -/
def evalSetS (θ : Fˣ) (a b s t : ℕ) : Finset F :=
  evalSetSLeft θ a b s ∪ evalSetSRight θ a b t

/-- Explicit definition of `evalSetS`. -/
theorem evalSetS_def (θ : Fˣ) (a b s t : ℕ) :
    evalSetS θ a b s t = evalSetSLeft θ a b s ∪ evalSetSRight θ a b t := (rfl)

/-- The left coset union `⋃_{i=0}^{t-1} α^i B` of the second evaluation set. -/
def evalSetTLeft (θ : Fˣ) (a b t : ℕ) : Finset F :=
  evalSetSLeft θ b a t

/-- Explicit definition of `evalSetTLeft`. -/
theorem evalSetTLeft_def (θ : Fˣ) (a b t : ℕ) :
    evalSetTLeft θ a b t = evalSetSLeft θ b a t := (rfl)

/-- The right coset union `⋃_{j=0}^{s-1} ξ^{2j+1} A` of the second evaluation set. -/
def evalSetTRight (θ : Fˣ) (a b s : ℕ) : Finset F :=
  evalSetSRight θ b a s

/-- Explicit definition of `evalSetTRight`. -/
theorem evalSetTRight_def (θ : Fˣ) (a b s : ℕ) :
    evalSetTRight θ a b s = evalSetSRight θ b a s := (rfl)

/-- The second coset-union evaluation set
`T = (⋃_{i=0}^{t-1} α^i B) ∪ (⋃_{j=0}^{s-1} ξ^{2j+1} A)`. -/
def evalSetT (θ : Fˣ) (a b s t : ℕ) : Finset F :=
  evalSetTLeft θ a b t ∪ evalSetTRight θ a b s

/-- Explicit definition of `evalSetT`. -/
theorem evalSetT_def (θ : Fˣ) (a b s t : ℕ) :
    evalSetT θ a b s t = evalSetTLeft θ a b t ∪ evalSetTRight θ a b s := (rfl)

/-- Symmetry identity: `evalSetT θ a b s t = evalSetS θ b a t s`. -/
theorem evalSetT_eq_evalSetS_swap (θ : Fˣ) (a b s t : ℕ) :
    evalSetT θ a b s t = evalSetS θ b a t s := (rfl)

end EvaluationSetDefinitions

/-! ### 2. Disjointness, Cardinality, Evenness, and Total Product of `S` and `T` -/

section EvaluationSetCardAndDisjointness

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For `x ∈ evalSetSLeft θ a b s` (with `Even a` and `Even b`), `quadraticChar F x = 1`. -/
theorem quadraticChar_of_mem_evalSetSLeft {r a b s : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (ha : Even a) (hb : Even b)
    {x : F} (hx : x ∈ evalSetSLeft θ a b s) :
    quadraticChar F x = 1 := by
  rw [evalSetSLeft_def, Finset.mem_biUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  have hα : quadraticChar F ((θ ^ a : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow ha]
  rw [quadraticChar_of_mem_cosetFinset_zpowers hα hxi, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← pow_mul, quadraticChar_unit_pow_generator hF hr hθ,
    Even.neg_one_pow (hb.mul_right i)]

/-- For `x ∈ evalSetSRight θ a b t` (with `a % 4 = 2` and `Even b`), `quadraticChar F x = -1`. -/
theorem quadraticChar_of_mem_evalSetSRight {r a b t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (ha4 : a % 4 = 2) (hb : Even b)
    {x : F} (hx : x ∈ evalSetSRight θ a b t) :
    quadraticChar F x = -1 := by
  rw [evalSetSRight_def, Finset.mem_biUnion] at hx
  obtain ⟨j, _, hxj⟩ := hx
  have hβ : quadraticChar F ((θ ^ b : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow hb]
  have hodd_half : Odd (a / 2 * (2 * j + 1)) := by
    have ha_half : Odd (a / 2) := ⟨a / 4, by omega⟩
    exact ha_half.mul ⟨j, rfl⟩
  rw [quadraticChar_of_mem_cosetFinset_zpowers hβ hxj, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← pow_mul, quadraticChar_unit_pow_generator hF hr hθ,
    Odd.neg_one_pow hodd_half]

/-- The left and right coset unions `evalSetSLeft θ a b s` and `evalSetSRight θ a b t` are
disjoint whenever `a % 4 = 2` and `Even b`. -/
theorem disjoint_evalSetSLeft_evalSetSRight {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (ha4 : a % 4 = 2) (hb : Even b) :
    Disjoint (evalSetSLeft θ a b s) (evalSetSRight θ a b t) := by
  have ha : Even a := ⟨a / 2, by omega⟩
  rw [Finset.disjoint_left]
  intro x hxL hxR
  have h1 := quadraticChar_of_mem_evalSetSLeft hF hr hθ ha hb hxL
  have h2 := quadraticChar_of_mem_evalSetSRight hF hr hθ ha4 hb hxR
  omega

/-- The `s` cosets `cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i)` for
`i ∈ Finset.range s` are pairwise disjoint when `s ≤ a / Nat.gcd a b`. -/
theorem pairwiseDisjoint_evalSetSLeft
    {θ : Fˣ} {a b s : ℕ} (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ Fintype.card F - 1) (hb : b ∣ Fintype.card F - 1)
    (hs : s ≤ a / Nat.gcd a b) :
    Set.PairwiseDisjoint (Finset.range s : Set ℕ)
      (fun i ↦ cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i)) := by
  intro i₁ hi₁ i₂ hi₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
  have hN : 0 < Fintype.card F - 1 := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hcard : Fintype.card (Subgroup.zpowers (θ ^ a)) = (Fintype.card F - 1) / a :=
    card_zpowers_pow_of_orderOf hθ ha
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply disjoint_cosetFinset_of_pow_card_ne
    rw [hcard]
    exact pow_div_ne_of_lt_div_gcd hθ hN ha hb hlt (hi₂.trans_le hs)
  · exact (disjoint_cosetFinset_of_pow_card_ne (by
      rw [hcard]
      exact pow_div_ne_of_lt_div_gcd hθ hN ha hb hgt (hi₁.trans_le hs))).symm

/-- The `t` cosets `cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * j + 1))` for
`j ∈ Finset.range t` are pairwise disjoint when `Even a` and `t ≤ b / Nat.gcd a b`. -/
theorem pairwiseDisjoint_evalSetSRight
    {θ : Fˣ} {a b t : ℕ} (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ Fintype.card F - 1) (hb : b ∣ Fintype.card F - 1) (ha_even : Even a)
    (ht : t ≤ b / Nat.gcd a b) :
    Set.PairwiseDisjoint (Finset.range t : Set ℕ)
      (fun j ↦ cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * j + 1))) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hN : 0 < Fintype.card F - 1 := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hcard : Fintype.card (Subgroup.zpowers (θ ^ b)) = (Fintype.card F - 1) / b :=
    card_zpowers_pow_of_orderOf hθ hb
  have ht' : t ≤ b / Nat.gcd b a := by rwa [Nat.gcd_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply disjoint_cosetFinset_of_pow_card_ne
    rw [hcard]
    exact odd_pow_half_div_ne_of_lt_div_gcd hθ hN hb ha ha_even hlt (hj₂.trans_le ht')
  · exact (disjoint_cosetFinset_of_pow_card_ne (by
      rw [hcard]
      exact odd_pow_half_div_ne_of_lt_div_gcd hθ hN hb ha ha_even hgt (hj₁.trans_le ht'))).symm

/-- Exact cardinality of `evalSetSLeft θ a b s`: `s * ((r ^ 2 - 1) / a)`. -/
theorem card_evalSetSLeft {r a b s : ℕ}
    (hF : Fintype.card F = r ^ 2) {θ : Fˣ} (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (hs : s ≤ a / Nat.gcd a b) :
    (evalSetSLeft θ a b s).card = s * ((r ^ 2 - 1) / a) := by
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  rw [evalSetSLeft_def, Finset.card_biUnion (pairwiseDisjoint_evalSetSLeft hθ haF hbF hs)]
  simp [card_zpowers_pow_of_orderOf hθ haF, hF]

/-- Exact cardinality of `evalSetSRight θ a b t`: `t * ((r ^ 2 - 1) / b)`. -/
theorem card_evalSetSRight {r a b t : ℕ}
    (hF : Fintype.card F = r ^ 2) {θ : Fˣ} (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a)
    (ht : t ≤ b / Nat.gcd a b) :
    (evalSetSRight θ a b t).card = t * ((r ^ 2 - 1) / b) := by
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  rw [evalSetSRight_def, Finset.card_biUnion (pairwiseDisjoint_evalSetSRight hθ haF hbF ha_even ht)]
  simp [card_zpowers_pow_of_orderOf hθ hbF, hF]

/-- Exact cardinality of `evalSetS θ a b s t`:
`s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)`. -/
theorem card_evalSetS {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) (hb_even : Even b)
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    (evalSetS θ a b s t).card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) := by
  have ha_even : Even a := ⟨a / 2, by omega⟩
  rw [evalSetS_def, Finset.card_union_of_disjoint
    (disjoint_evalSetSLeft_evalSetSRight hF hr hθ ha4 hb_even),
    card_evalSetSLeft hF hθ ha hb hs, card_evalSetSRight hF hθ ha hb ha_even ht]

/-- Exact cardinality of `evalSetT θ a b s t`:
`s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)`. -/
theorem card_evalSetT {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb4 : b % 4 = 2)
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    (evalSetT θ a b s t).card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) := by
  have hs' : s ≤ a / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have ht' : t ≤ b / Nat.gcd b a := by rwa [Nat.gcd_comm]
  rw [evalSetT_eq_evalSetS_swap,
    card_evalSetS hF hr hθ hb ha hb4 ha_even ht' hs', add_comm]

/-- Every element of `evalSetS θ a b s t` is nonzero in `F`. -/
theorem ne_zero_of_mem_evalSetS {θ : Fˣ} {a b s t : ℕ} {x : F}
    (hx : x ∈ evalSetS θ a b s t) : x ≠ 0 := by
  rw [evalSetS_def, Finset.mem_union] at hx
  rcases hx with hxL | hxR
  · rw [evalSetSLeft_def, Finset.mem_biUnion] at hxL
    obtain ⟨i, _, hxi⟩ := hxL
    exact ne_zero_of_mem_cosetFinset hxi
  · rw [evalSetSRight_def, Finset.mem_biUnion] at hxR
    obtain ⟨j, _, hxj⟩ := hxR
    exact ne_zero_of_mem_cosetFinset hxj

/-- Since `0 ∉ evalSetS θ a b s t`, `(evalSetS θ a b s t).card ≤ Fintype.card F - 1`. -/
theorem card_evalSetS_le (θ : Fˣ) (a b s t : ℕ) :
    (evalSetS θ a b s t).card ≤ Fintype.card F - 1 := by
  have hsub : evalSetS θ a b s t ⊆ (Finset.univ : Finset F).erase 0 := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨ne_zero_of_mem_evalSetS hx, Finset.mem_univ x⟩
  calc (evalSetS θ a b s t).card
      ≤ ((Finset.univ : Finset F).erase 0).card := Finset.card_le_card hsub
    _ = Fintype.card F - 1 := by simp [Finset.card_erase_of_mem]

/-- Since `0 ∉ evalSetT θ a b s t`, `(evalSetT θ a b s t).card ≤ Fintype.card F - 1`. -/
theorem card_evalSetT_le (θ : Fˣ) (a b s t : ℕ) :
    (evalSetT θ a b s t).card ≤ Fintype.card F - 1 :=
  card_evalSetS_le θ b a t s

/-- Under the `r ≡ 1 (mod 4)` parameter conditions, `(evalSetS θ a b s t).card` is even. -/
theorem even_card_evalSetS {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 1) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    Even (evalSetS θ a b s t).card := by
  rw [card_evalSetS hF hr hθ ha hb ha4 hb_even hs ht]
  have hma_even : Even ((r ^ 2 - 1) / a) :=
    (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr ha ha4).2
  have hmb_even : Even ((r ^ 2 - 1) / b) :=
    (two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one hr4 ha4 hb h2b).2
  exact (hma_even.mul_left s).add (hmb_even.mul_left t)

/-- Under the `r ≡ 3 (mod 4)` parameter conditions, `(evalSetT θ a b s t).card` is even. -/
theorem even_card_evalSetT {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2) (h2a : 2 * a ∣ b * (r + 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    Even (evalSetT θ a b s t).card := by
  rw [card_evalSetT hF hr hθ ha hb ha_even hb4 hs ht]
  have hma_even : Even ((r ^ 2 - 1) / a) :=
    (two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three hr4 hb4 ha h2a).2
  have hmb_even : Even ((r ^ 2 - 1) / b) :=
    (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr hb hb4).2
  exact (hma_even.mul_left s).add (hmb_even.mul_left t)

/-- When `1 ≤ s`, `evalSetS θ a b s t` is nonempty. -/
theorem nonempty_evalSetS {θ : Fˣ} {a b s t : ℕ} (hs1 : 1 ≤ s) :
    (evalSetS θ a b s t).Nonempty := by
  refine ⟨1, Finset.mem_union_left _ ?_⟩
  rw [evalSetSLeft_def, Finset.mem_biUnion]
  refine ⟨0, Finset.mem_range.mpr hs1, mem_cosetFinset.mpr ⟨1, Subgroup.one_mem _, by simp⟩⟩

/-- When `1 ≤ t`, `evalSetT θ a b s t` is nonempty. -/
theorem nonempty_evalSetT {θ : Fˣ} {a b s t : ℕ} (ht1 : 1 ≤ t) :
    (evalSetT θ a b s t).Nonempty :=
  nonempty_evalSetS ht1

/-- The negative total product `-(∏ x ∈ evalSetS θ a b s t, x)` has `quadraticChar F = 1`
whenever `Even ((r ^ 2 - 1) / a)` and `Even ((r ^ 2 - 1) / b)`. -/
theorem quadraticChar_neg_prod_evalSetS {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) (hb_even : Even b)
    (hma_even : Even ((r ^ 2 - 1) / a)) (hmb_even : Even ((r ^ 2 - 1) / b))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    quadraticChar F (-(∏ x ∈ evalSetS θ a b s t, x)) = 1 := by
  have ha_even : Even a := ⟨a / 2, by omega⟩
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  have hα : quadraticChar F ((θ ^ a : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow ha_even]
  have hβ : quadraticChar F ((θ ^ b : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow hb_even]
  have hcardA : Even (Fintype.card (Subgroup.zpowers (θ ^ a))) := by
    simpa [card_zpowers_pow_of_orderOf hθ haF, hF] using hma_even
  have hcardB : Even (Fintype.card (Subgroup.zpowers (θ ^ b))) := by
    simpa [card_zpowers_pow_of_orderOf hθ hbF, hF] using hmb_even
  rw [neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul,
    evalSetS_def, Finset.prod_union (disjoint_evalSetSLeft_evalSetSRight hF hr hθ ha4 hb_even),
    map_mul, evalSetSLeft_def,
    Finset.prod_biUnion (pairwiseDisjoint_evalSetSLeft hθ haF hbF hs),
    evalSetSRight_def,
    Finset.prod_biUnion (pairwiseDisjoint_evalSetSRight hθ haF hbF ha_even ht),
    map_prod, map_prod]
  have hL : ∏ i ∈ Finset.range s,
      quadraticChar F (∏ x ∈ cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i), x) = 1 :=
    Finset.prod_eq_one fun i _ ↦ quadraticChar_prod_cosetFinset_zpowers hcardA hα
  have hR : ∏ j ∈ Finset.range t,
      quadraticChar F
        (∏ x ∈ cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * j + 1)), x) = 1 :=
    Finset.prod_eq_one fun j _ ↦ quadraticChar_prod_cosetFinset_zpowers hcardB hβ
  rw [hL, hR, mul_one]

/-- The negative total product `-(∏ x ∈ evalSetT θ a b s t, x)` has `quadraticChar F = 1`
whenever `Even ((r ^ 2 - 1) / a)` and `Even ((r ^ 2 - 1) / b)`. -/
theorem quadraticChar_neg_prod_evalSetT {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb4 : b % 4 = 2)
    (hma_even : Even ((r ^ 2 - 1) / a)) (hmb_even : Even ((r ^ 2 - 1) / b))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b) :
    quadraticChar F (-(∏ x ∈ evalSetT θ a b s t, x)) = 1 := by
  have hs' : s ≤ a / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have ht' : t ≤ b / Nat.gcd b a := by rwa [Nat.gcd_comm]
  exact quadraticChar_neg_prod_evalSetS hF hr hθ hb ha hb4 ha_even hmb_even hma_even ht' hs'

end EvaluationSetCardAndDisjointness

end Papers.arxiv_2103_11665
