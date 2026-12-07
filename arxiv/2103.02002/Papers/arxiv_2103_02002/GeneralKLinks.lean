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

public import Papers.arxiv_2103_02002.BrunnianParityLinks
public import Papers.arxiv_2103_02002.SubtupleIndependence

/-!
# General k-Brunnian Information Links and Hypercube Covering Characterization

Formalization of the complete `(H, I, G, J)` information profile of the chiral $k$-Brunnian
parity distributions and the repaired general $k$-Brunnian link characterization (Theorem 3.3,
*k-links of information*) from Section 3 (*Information $k$-links*) of Pierre Baudot,
*On Information Links* (`arXiv:2103.02002v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».entropyBits_const_pow_two`,
  `Papers.«arxiv-2103.02002».marginalProb_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_brunnianParityProb`: uniform proper marginals
  and subtuple ($(k-1)$-wise) independence of `brunnianParityProb k b`.
- `Papers.«arxiv-2103.02002».subsetEntropyBits_brunnianParityProb_of_ne_univ`,
  `Papers.«arxiv-2103.02002».entropyBits_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits_brunnianParityProb_univ`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits_brunnianParityProb_singleton`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_brunnianParityProb_singleton`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_brunnianParityProb_singleton`,
  `Papers.«arxiv-2103.02002».paperG1Bits_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_brunnianParityProb_of_ne_univ`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_brunnianParityProb_of_ne_univ`,
  `Papers.«arxiv-2103.02002».subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».totalCorrelationBits_brunnianParityProb`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_brunnianParityProb_ne_neg_one_pow_sub_one`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_profile`: complete
  information profile ($H_i = i$ for $i < k$, $H_k = k - 1$, $I_1 = G_1 = J_1 = 1$,
  $I_i = G_i = J_i = 0$ for $1 < i < k$, $J_k = -1$, $I_k = (-1)^k \ne (-1)^{k-1}$, and
  $G_k = 1$).
- `Papers.«arxiv-2103.02002».IsProbDist.subsetEntropyBits_singleton_le_one`,
  `Papers.«arxiv-2103.02002».IsProbDist.subsetEntropyBits_singleton_eq_one_iff`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_ge_neg_one_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_le_singleton_entropy_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».marginalProb_erase_eq_add_update`,
  `Papers.«arxiv-2103.02002».eq_ite_xorParity_of_add_update_eq`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_eq_neg_one_iff_hypercube_covering`,
  `Papers.«arxiv-2103.02002».exists_brunnian_link_witness`: unconditional lower bound
  $J_k \ge -1$ and upper bound $I_k \le \min_i H_1(X_i) \le 1$, uniqueness of
  `brunnianParityProb k false` and `brunnianParityProb k true`, bipartite hypercube-covering
  characterization, and non-vacuity witness for all $k \ge 2$.

## Source correspondence

In `paper1_GSI2021.tex`, Section 3 (lines 186–199):
- Theorem 3.3 (`k-links of information`, lines 187–195):
  `IsProbDist.subsetEntropyBits_singleton_le_one`,
  `IsProbDist.subsetEntropyBits_singleton_eq_one_iff`,
  `interactionInfoBits_ge_neg_one_of_isSubtupleIndependent`,
  `mutualInfoBits_le_singleton_entropy_of_isSubtupleIndependent`,
  `marginalProb_erase_eq_add_update`, `eq_ite_xorParity_of_add_update_eq`,
  `isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff`,
  `interactionInfoBits_eq_neg_one_iff_hypercube_covering`, `exists_brunnian_link_witness`.
- Information profile of the two $k$-Brunnian minima (lines 197–198):
  `entropyBits_const_pow_two`, `marginalProb_brunnianParityProb`,
  `isSubtupleIndependent_brunnianParityProb`, `subsetEntropyBits_brunnianParityProb_of_ne_univ`,
  `entropyBits_brunnianParityProb`, `subsetEntropyBits_brunnianParityProb_univ`,
  `subsetEntropyBits_brunnianParityProb_singleton`,
  `subsetMutualInfoBits_brunnianParityProb_singleton`,
  `subsetInteractionInfoBits_brunnianParityProb_singleton`, `paperG1Bits_brunnianParityProb`,
  `subsetMutualInfoBits_brunnianParityProb_of_ne_univ`,
  `subsetInteractionInfoBits_brunnianParityProb_of_ne_univ`,
  `subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ`,
  `interactionInfoBits_brunnianParityProb`, `mutualInfoBits_brunnianParityProb`,
  `totalCorrelationBits_brunnianParityProb`,
  `mutualInfoBits_brunnianParityProb_ne_neg_one_pow_sub_one`, `brunnianParityProb_profile`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Information Profile of the Chiral k-Brunnian Parity Distributions -/

section BrunnianProfile

/-- The Shannon entropy in bits of `fun _ : α ↦ 1 / 2 ^ m` on `Fintype.card α = 2 ^ m` is `m`. -/
theorem entropyBits_const_pow_two {α : Type*} [Fintype α] (m : ℕ)
    (hcard : Fintype.card α = 2 ^ m) :
    entropyBits (fun _ : α ↦ 1 / (2 : ℝ) ^ m) = (m : ℝ) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [entropyBits_def, infoConst_def, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, one_div, Real.log_inv, Real.log_pow]
  field_simp [hlog2, h2m]

/-- For any `k : ℕ`, `b : Bool`, and proper subset `S ≠ Finset.univ`, the marginal of
`brunnianParityProb k b` on `S` is the uniform distribution `1 / 2 ^ S.card`. -/
@[simp, grind =]
theorem marginalProb_brunnianParityProb {k : ℕ} (b : Bool) {S : Finset (Fin k)}
    (hS : S ≠ Finset.univ) (xS : S → Bool) :
    marginalProb (brunnianParityProb k b) S xS = 1 / (2 : ℝ) ^ S.card := by
  have hlt : S.card < k := by
    have hle : S.card ≤ Fintype.card (Fin k) := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle fun hEq ↦ hS (Finset.eq_univ_of_card S (by simpa using hEq))
  rw [marginalProb_def]
  simp only [brunnianParityProb_def, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_restrict_and_xorParity_eq hS xS b, Nat.cast_pow, Nat.cast_ofNat]
  have hexp : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1 - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h2 : (2 : ℝ) ^ (k - 1 - S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hexp]
  field_simp [h2]

/-- For `2 ≤ k` and `b : Bool`, `brunnianParityProb k b` is subtuple-independent. -/
theorem isSubtupleIndependent_brunnianParityProb {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    IsSubtupleIndependent (brunnianParityProb k b) := by
  intro S hS xS
  rw [marginalProb_brunnianParityProb b hS xS]
  have hsing : ∀ i : S, ({i.1} : Finset (Fin k)) ≠ Finset.univ := fun i hEq ↦ by
    have h1 := congrArg Finset.card hEq
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp_rw [marginalProb_brunnianParityProb b (hsing _) _, Finset.card_singleton, pow_one]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div_pow]

/-- For any proper subset `S ≠ Finset.univ`,
`subsetEntropyBits (brunnianParityProb k b) S = S.card` ($H_i = i$ for $i < k$). -/
theorem subsetEntropyBits_brunnianParityProb_of_ne_univ {k : ℕ} (b : Bool) {S : Finset (Fin k)}
    (hS : S ≠ Finset.univ) : subsetEntropyBits (brunnianParityProb k b) S = (S.card : ℝ) := by
  rw [subsetEntropyBits_def]
  have hmarg : marginalProb (brunnianParityProb k b) S =
      fun _ ↦ 1 / (2 : ℝ) ^ S.card := funext (marginalProb_brunnianParityProb b hS)
  rw [hmarg]
  refine entropyBits_const_pow_two S.card ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- For `1 ≤ k` and `b : Bool`, `entropyBits (brunnianParityProb k b) = k - 1` ($H_k = k - 1$). -/
@[simp, grind =]
theorem entropyBits_brunnianParityProb {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    entropyBits (brunnianParityProb k b) = (k : ℝ) - 1 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2k : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (by norm_num)
  rw [entropyBits_def, infoConst_def]
  have hterm : ∀ x : Fin k → Bool,
      brunnianParityProb k b x * Real.log (brunnianParityProb k b x) =
        if xorParity x = b then
          (1 / (2 : ℝ) ^ (k - 1)) * Real.log (1 / (2 : ℝ) ^ (k - 1))
        else 0 := fun x ↦ by rw [brunnianParityProb_def]; split_ifs <;> simp
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_xorParity_eq hk b, Nat.cast_pow, Nat.cast_ofNat, one_div, Real.log_inv,
    Real.log_pow, Nat.cast_sub hk, Nat.cast_one]
  field_simp [hlog2, h2k]

/-- For `1 ≤ k` and `b : Bool`, `subsetEntropyBits (brunnianParityProb k b) Finset.univ = k - 1`. -/
theorem subsetEntropyBits_brunnianParityProb_univ {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    subsetEntropyBits (brunnianParityProb k b) Finset.univ = (k : ℝ) - 1 := by
  rw [subsetEntropyBits_univ, entropyBits_brunnianParityProb hk b]

/-- For `2 ≤ k`, `b : Bool`, and `i : Fin k`,
`subsetEntropyBits (brunnianParityProb k b) {i} = 1`. -/
@[simp, grind =]
theorem subsetEntropyBits_brunnianParityProb_singleton {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    (i : Fin k) : subsetEntropyBits (brunnianParityProb k b) {i} = 1 := by
  have hne : ({i} : Finset (Fin k)) ≠ Finset.univ := fun hEq ↦ by
    have h1 := congrArg Finset.card hEq
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  simpa using subsetEntropyBits_brunnianParityProb_of_ne_univ b hne

/-- For `2 ≤ k`, `b : Bool`, and `i : Fin k`,
`subsetMutualInfoBits (brunnianParityProb k b) {i} = 1` ($I_1 = 1$). -/
theorem subsetMutualInfoBits_brunnianParityProb_singleton {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    (i : Fin k) : subsetMutualInfoBits (brunnianParityProb k b) {i} = 1 := by
  rw [subsetMutualInfoBits_singleton, subsetEntropyBits_brunnianParityProb_singleton hk b i]

/-- For `2 ≤ k`, `b : Bool`, and `i : Fin k`,
`subsetInteractionInfoBits (brunnianParityProb k b) {i} = 1` ($J_1 = 1$). -/
@[grind =]
theorem subsetInteractionInfoBits_brunnianParityProb_singleton {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    (i : Fin k) : subsetInteractionInfoBits (brunnianParityProb k b) {i} = 1 := by
  simp [subsetInteractionInfoBits_def, subsetEntropyBits_brunnianParityProb_singleton hk b i]

/-- For `2 ≤ k`, `b : Bool`, and `i : Fin k`, `paperG1Bits (brunnianParityProb k b) i = 1`. -/
@[simp, grind =]
theorem paperG1Bits_brunnianParityProb {k : ℕ} (hk : 2 ≤ k) (b : Bool) (i : Fin k) :
    paperG1Bits (brunnianParityProb k b) i = 1 :=
  subsetEntropyBits_brunnianParityProb_singleton hk b i

/-- For `2 ≤ k`, `b : Bool`, and proper `S ≠ Finset.univ` with `1 < S.card`,
`subsetMutualInfoBits (brunnianParityProb k b) S = 0` ($I_i = 0$ for $1 < i < k$). -/
theorem subsetMutualInfoBits_brunnianParityProb_of_ne_univ {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    {S : Finset (Fin k)} (hS1 : 1 < S.card) (hSuniv : S ≠ Finset.univ) :
    subsetMutualInfoBits (brunnianParityProb k b) S = 0 :=
  IsProbDist.subsetMutualInfoBits_eq_zero_of_isSubtupleIndependent
    (isProbDist_brunnianParityProb (by omega) b)
    (isSubtupleIndependent_brunnianParityProb hk b) hS1 hSuniv

/-- For `2 ≤ k`, `b : Bool`, and proper `S ≠ Finset.univ` with `1 < S.card`,
`subsetInteractionInfoBits (brunnianParityProb k b) S = 0` ($J_i = 0$ for $1 < i < k$). -/
theorem subsetInteractionInfoBits_brunnianParityProb_of_ne_univ {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    {S : Finset (Fin k)} (hS1 : 1 < S.card) (hSuniv : S ≠ Finset.univ) :
    subsetInteractionInfoBits (brunnianParityProb k b) S = 0 :=
  IsProbDist.subsetInteractionInfoBits_eq_zero_of_isSubtupleIndependent
    (isProbDist_brunnianParityProb (by omega) b)
    (isSubtupleIndependent_brunnianParityProb hk b) hS1 hSuniv

/-- For `2 ≤ k`, `b : Bool`, and proper `S ≠ Finset.univ`,
`subsetTotalCorrelationBits (brunnianParityProb k b) S = 0` ($G_i = 0$ for $1 < i < k$). -/
theorem subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ {k : ℕ} (hk : 2 ≤ k) (b : Bool)
    {S : Finset (Fin k)} (hSuniv : S ≠ Finset.univ) :
    subsetTotalCorrelationBits (brunnianParityProb k b) S = 0 :=
  IsProbDist.subsetTotalCorrelationBits_eq_zero_of_isSubtupleIndependent
    (isProbDist_brunnianParityProb (by omega) b)
    (isSubtupleIndependent_brunnianParityProb hk b) hSuniv

/-- For `2 ≤ k` and `b : Bool`, `interactionInfoBits (brunnianParityProb k b) = -1` ($J_k = -1$). -/
@[simp, grind =]
theorem interactionInfoBits_brunnianParityProb {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    interactionInfoBits (brunnianParityProb k b) = -1 := by
  rw [IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent
      (isProbDist_brunnianParityProb (by omega) b)
      (isSubtupleIndependent_brunnianParityProb hk b) (by simpa using hk),
    subsetEntropyBits_brunnianParityProb_univ (by omega) b]
  simp [subsetEntropyBits_brunnianParityProb_singleton hk b]

/-- For `2 ≤ k` and `b : Bool`, `mutualInfoBits (brunnianParityProb k b) = (-1) ^ k`. -/
@[simp, grind =]
theorem mutualInfoBits_brunnianParityProb {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    mutualInfoBits (brunnianParityProb k b) = (-1 : ℝ) ^ k := by
  rw [IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent
      (isProbDist_brunnianParityProb (by omega) b)
      (isSubtupleIndependent_brunnianParityProb hk b) (by simpa using hk),
    subsetEntropyBits_brunnianParityProb_univ (by omega) b, Fintype.card_fin]
  simp only [subsetEntropyBits_brunnianParityProb_singleton hk b, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_sub_cancel_left]
  conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]

/-- For `2 ≤ k` and `b : Bool`, `totalCorrelationBits (brunnianParityProb k b) = 1` ($G_k = 1$). -/
@[simp, grind =]
theorem totalCorrelationBits_brunnianParityProb {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    totalCorrelationBits (brunnianParityProb k b) = 1 := by
  rw [totalCorrelationBits_def, subsetTotalCorrelationBits_def,
    subsetEntropyBits_brunnianParityProb_univ (by omega) b]
  simp [subsetEntropyBits_brunnianParityProb_singleton hk b]

/-- For `2 ≤ k` and `b : Bool`, `mutualInfoBits (brunnianParityProb k b) ≠ (-1 : ℝ) ^ (k - 1)`,
clarifying why the printed formula $I_k = (-1)^{k-1}$ in Section 3 (line 198) is a sign typo
for $I_k = (-1)^k$ (since $J_k = (-1)^{k-1} I_k = -1$). -/
theorem mutualInfoBits_brunnianParityProb_ne_neg_one_pow_sub_one {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    mutualInfoBits (brunnianParityProb k b) ≠ (-1 : ℝ) ^ (k - 1) := by
  rw [mutualInfoBits_brunnianParityProb hk b]
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
  intro hEq
  have hmul : (-1 : ℝ) ^ (k - 1) * -1 = (-1 : ℝ) ^ (k - 1) * 1 := by simpa using hEq
  have h1 : (-1 : ℝ) = 1 := mul_left_cancel₀ (pow_ne_zero (k - 1) (by norm_num)) hmul
  norm_num at h1

/-- **Complete general-$k$ information profile of the two chiral $k$-Brunnian minima**
(`paper1_GSI2021.tex`, lines 197–198): for `2 ≤ k` and `b : Bool`, $H_i = i$ ($i < k$),
$H_k = k - 1$, $I_1 = G_1 = J_1 = 1$, $I_i = G_i = J_i = 0$ ($1 < i < k$), $J_k = -1$,
$I_k = (-1)^k$, and $G_k = 1$. -/
theorem brunnianParityProb_profile {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    (∀ S : Finset (Fin k), S ≠ Finset.univ →
      subsetEntropyBits (brunnianParityProb k b) S = (S.card : ℝ)) ∧
    subsetEntropyBits (brunnianParityProb k b) Finset.univ = (k : ℝ) - 1 ∧
    (∀ i : Fin k, subsetMutualInfoBits (brunnianParityProb k b) {i} = 1) ∧
    (∀ S : Finset (Fin k), 1 < S.card → S ≠ Finset.univ →
      subsetMutualInfoBits (brunnianParityProb k b) S = 0) ∧
    mutualInfoBits (brunnianParityProb k b) = (-1 : ℝ) ^ k ∧
    (∀ i : Fin k, paperG1Bits (brunnianParityProb k b) i = 1) ∧
    (∀ S : Finset (Fin k), S ≠ Finset.univ →
      subsetTotalCorrelationBits (brunnianParityProb k b) S = 0) ∧
    totalCorrelationBits (brunnianParityProb k b) = 1 ∧
    (∀ i : Fin k, subsetInteractionInfoBits (brunnianParityProb k b) {i} = 1) ∧
    (∀ S : Finset (Fin k), 1 < S.card → S ≠ Finset.univ →
      subsetInteractionInfoBits (brunnianParityProb k b) S = 0) ∧
    interactionInfoBits (brunnianParityProb k b) = -1 :=
  ⟨fun _ hS ↦ subsetEntropyBits_brunnianParityProb_of_ne_univ b hS,
    subsetEntropyBits_brunnianParityProb_univ (by omega) b,
    subsetMutualInfoBits_brunnianParityProb_singleton hk b,
    fun _ hS1 hSuniv ↦ subsetMutualInfoBits_brunnianParityProb_of_ne_univ hk b hS1 hSuniv,
    mutualInfoBits_brunnianParityProb hk b,
    paperG1Bits_brunnianParityProb hk b,
    fun _ hSuniv ↦ subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ hk b hSuniv,
    totalCorrelationBits_brunnianParityProb hk b,
    subsetInteractionInfoBits_brunnianParityProb_singleton hk b,
    fun _ hS1 hSuniv ↦ subsetInteractionInfoBits_brunnianParityProb_of_ne_univ hk b hS1 hSuniv,
    interactionInfoBits_brunnianParityProb hk b⟩

end BrunnianProfile

/-! ### Part 2: General k-Brunnian Information Link Characterization (Theorem 3.3) -/

section GeneralKLinksTheorem

private lemma erase_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Finset.univ.erase i : Finset ι) ≠ Finset.univ :=
  fun h ↦ (Finset.notMem_erase i Finset.univ) (h.symm ▸ Finset.mem_univ i)

/-- For any `p : (Fin k → Bool) → ℝ` with `IsProbDist p` and `i : Fin k`,
`subsetEntropyBits p {i} ≤ 1`. -/
theorem IsProbDist.subsetEntropyBits_singleton_le_one {k : ℕ} {p : (Fin k → Bool) → ℝ}
    (hp : IsProbDist p) (i : Fin k) : subsetEntropyBits p {i} ≤ 1 := by
  have hcard : Fintype.card (({i} : Finset (Fin k)) → Bool) = 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_singleton, pow_one]
  have hle := entropyBits_le_log_card (isProbDist_marginalProb hp {i})
  rw [hcard, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne'] at hle
  exact hle

/-- For any `p : (Fin k → Bool) → ℝ` with `IsProbDist p` and `i : Fin k`,
`subsetEntropyBits p {i} = 1` iff `marginalProb p {i}` is unbiased (`= 1 / 2`). -/
theorem IsProbDist.subsetEntropyBits_singleton_eq_one_iff {k : ℕ} {p : (Fin k → Bool) → ℝ}
    (hp : IsProbDist p) (i : Fin k) :
    subsetEntropyBits p {i} = 1 ↔
      ∀ xS : (({i} : Finset (Fin k)) → Bool), marginalProb p {i} xS = 1 / 2 := by
  have hcard : Fintype.card (({i} : Finset (Fin k)) → Bool) = 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_singleton, pow_one]
  have hiff := entropyBits_eq_log_card_iff (isProbDist_marginalProb hp {i})
  rw [hcard, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne'] at hiff
  exact hiff

/-- **Lower bound on $k$-way interaction information under $(k-1)$-wise independence**:
for `2 ≤ k`, `hp : IsProbDist p`, `hind : IsSubtupleIndependent p`, and `i : Fin k`,
`-subsetEntropyBits p {i} ≤ interactionInfoBits p` and `-1 ≤ interactionInfoBits p`. -/
theorem interactionInfoBits_ge_neg_one_of_isSubtupleIndependent {k : ℕ} (hk : 2 ≤ k)
    {p : (Fin k → Bool) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p) :
    (∀ i : Fin k, -subsetEntropyBits p {i} ≤ interactionInfoBits p) ∧
      -1 ≤ interactionInfoBits p := by
  have hi : ∀ i : Fin k, -subsetEntropyBits p {i} ≤ interactionInfoBits p := fun i ↦ by
    have hformula :=
      IsProbDist.interactionInfoBits_eq_sub_erase_sub_singleton hp hind (by simpa using hk) i
    have hmono := subsetEntropyBits_mono hp (Finset.subset_univ (Finset.univ.erase i))
    linarith
  let i₀ : Fin k := ⟨0, by omega⟩
  have h1 := hi i₀
  have h2 := IsProbDist.subsetEntropyBits_singleton_le_one hp i₀
  exact ⟨hi, by linarith⟩

/-- **Upper bound on $k$-way co-information under $(k-1)$-wise independence** (`paper1_GSI2021.tex`,
line 192): for `2 ≤ k`, `hp : IsProbDist p`, `hind : IsSubtupleIndependent p`, and `i : Fin k`,
`mutualInfoBits p ≤ subsetEntropyBits p {i}` and `mutualInfoBits p ≤ 1`. -/
theorem mutualInfoBits_le_singleton_entropy_of_isSubtupleIndependent {k : ℕ} (hk : 2 ≤ k)
    {p : (Fin k → Bool) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p) :
    (∀ i : Fin k, mutualInfoBits p ≤ subsetEntropyBits p {i}) ∧ mutualInfoBits p ≤ 1 := by
  have hJ_eq : interactionInfoBits p = -totalCorrelationBits p := by
    rw [IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent hp hind (by simpa using hk),
      totalCorrelationBits_def, subsetTotalCorrelationBits_def]
    ring
  have hJ_nonpos : interactionInfoBits p ≤ 0 := by
    linarith [totalCorrelationBits_nonneg hp]
  have hI_eq : mutualInfoBits p = (-1 : ℝ) ^ (k - 1) * interactionInfoBits p := by
    rw [interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits, Fintype.card_fin, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hge := interactionInfoBits_ge_neg_one_of_isSubtupleIndependent hk hp hind
  rcases neg_one_pow_eq_or ℝ (k - 1) with hpow | hpow
  · rw [hpow, one_mul] at hI_eq
    refine ⟨fun i ↦ ?_, by linarith⟩
    have hi := hge.1 i
    linarith
  · rw [hpow, neg_one_mul] at hI_eq
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hge.1 i
      linarith
    · let i₀ : Fin k := ⟨0, by omega⟩
      have hi₀ := hge.1 i₀
      have hle1 := IsProbDist.subsetEntropyBits_singleton_le_one hp i₀
      linarith

/-- For any `p : (Fin k → Bool) → ℝ`, `i : Fin k`, and `x : Fin k → Bool`, the
`(Finset.univ.erase i)`-marginal at `(Finset.univ.erase i).restrict x` equals
`p x + p (Function.update x i (!x i))`. -/
theorem marginalProb_erase_eq_add_update {k : ℕ} (p : (Fin k → Bool) → ℝ) (i : Fin k)
    (x : Fin k → Bool) :
    marginalProb p (Finset.univ.erase i) ((Finset.univ.erase i).restrict x) =
      p x + p (Function.update x i (!x i)) := by
  rw [marginalProb_def]
  have hset : Finset.univ.filter (fun y : Fin k → Bool ↦
      (Finset.univ.erase i).restrict y = (Finset.univ.erase i).restrict x) =
      {x, Function.update x i (!x i)} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      by_cases hyi : y i = x i
      · left
        ext j
        by_cases hji : j = i
        · subst hji; exact hyi
        · exact congrFun h ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
      · right
        ext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; cases hyj : y j <;> cases hxj : x j <;> simp_all
        · rw [Function.update_of_ne hji]
          exact congrFun h ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    · rintro (rfl | rfl)
      · rfl
      · ext ⟨j, hj⟩; have hji : j ≠ i := (Finset.mem_erase.mp hj).1; simp [Finset.restrict, hji]
  have hne : x ≠ Function.update x i (!x i) := fun h ↦ by
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact Bool.self_ne_not (x i) hi
  rw [hset, Finset.sum_pair hne]

/-- If `p : (Fin k → Bool) → ℝ` satisfies `p x + p (Function.update x i (!x i)) = c` along every
hypercube edge, then `p x = p (fun _ ↦ false)` on even-parity vertices and
`p x = c - p (fun _ ↦ false)` on odd-parity vertices. -/
theorem eq_ite_xorParity_of_add_update_eq {k : ℕ} {p : (Fin k → Bool) → ℝ} {c : ℝ}
    (hedge : ∀ (x : Fin k → Bool) (i : Fin k), p x + p (Function.update x i (!x i)) = c)
    (x : Fin k → Bool) :
    p x = if xorParity x = false then p (fun _ ↦ false) else c - p (fun _ ↦ false) := by
  suffices ∀ n : ℕ, ∀ y : Fin k → Bool, (trueCoords y).card = n →
      p y = if xorParity y = false then p (fun _ ↦ false) else c - p (fun _ ↦ false) from
    this (trueCoords x).card x rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have hy0 : y = fun _ ↦ false := by
      ext i
      have hempty : trueCoords y = ∅ := Finset.card_eq_zero.mp hy
      have hi : i ∉ trueCoords y := by simp [hempty]
      simpa using hi
    subst hy0
    simp
  | succ n ih =>
    intro y hy
    rcases Finset.card_pos.mp (by omega : 0 < (trueCoords y).card) with ⟨i, hi⟩
    have hyi : y i = true := mem_trueCoords.mp hi
    let z := Function.update y i (!y i)
    have hzi : trueCoords z = (trueCoords y).erase i := by
      dsimp [z]; rw [hyi, Bool.not_true, trueCoords_update_false]
    have hzcard : (trueCoords z).card = n := by rw [hzi, Finset.card_erase_of_mem hi, hy]; rfl
    have ihz := ih z hzcard
    have hsum : p y + p z = c := hedge y i
    have hpar : xorParity z = !xorParity y := xorParity_update y i
    cases hpy : xorParity y <;>
      simp only [hpy, Bool.not_false, Bool.not_true, ↓reduceIte] at hpar ihz ⊢ <;>
      (rw [hpar] at ihz; simp only [Bool.true_eq_false, ↓reduceIte] at ihz ⊢; linarith)

/-- **Uniqueness and Characterization of $k$-Brunnian Information Links**:
for `2 ≤ k` and any probability distribution `p : (Fin k → Bool) → ℝ`, `p` is $(k-1)$-wise
independent and achieves `interactionInfoBits p = -1` iff `p = brunnianParityProb k false` or
`p = brunnianParityProb k true`. -/
theorem isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff {k : ℕ} (hk : 2 ≤ k)
    {p : (Fin k → Bool) → ℝ} (hp : IsProbDist p) :
    (IsSubtupleIndependent p ∧ interactionInfoBits p = -1) ↔
      (p = brunnianParityProb k false ∨ p = brunnianParityProb k true) := by
  constructor
  · rintro ⟨hind, hJ⟩
    have hH1 : ∀ i : Fin k, subsetEntropyBits p {i} = 1 := fun i ↦ by
      have h1 := (interactionInfoBits_ge_neg_one_of_isSubtupleIndependent hk hp hind).1 i
      have h2 := IsProbDist.subsetEntropyBits_singleton_le_one hp i
      linarith
    have hmarg1 : ∀ (i : Fin k) (xS : ({i} : Finset (Fin k)) → Bool),
        marginalProb p {i} xS = 1 / 2 :=
      fun i ↦ (IsProbDist.subsetEntropyBits_singleton_eq_one_iff hp i).mp (hH1 i)
    have herase_marg : ∀ (i : Fin k) (xS : ↥(Finset.univ.erase i) → Bool),
        marginalProb p (Finset.univ.erase i) xS = 1 / (2 : ℝ) ^ (k - 1) := fun i xS ↦ by
      rw [hind (Finset.univ.erase i) (erase_ne_univ i) xS]
      simp_rw [hmarg1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        one_div_pow]
    have hedge : ∀ (x : Fin k → Bool) (i : Fin k),
        p x + p (Function.update x i (!x i)) = 1 / (2 : ℝ) ^ (k - 1) := fun x i ↦ by
      rw [← marginalProb_erase_eq_add_update p i x, herase_marg]
    have hp_form := eq_ite_xorParity_of_add_update_eq hedge
    let i₀ : Fin k := ⟨0, by omega⟩
    have hH_eq : subsetEntropyBits p Finset.univ = subsetEntropyBits p (Finset.univ.erase i₀) := by
      have hformula :=
        IsProbDist.interactionInfoBits_eq_sub_erase_sub_singleton hp hind (by simpa using hk) i₀
      have h1 := hH1 i₀
      linarith
    have hsum_log : ∑ x : Fin k → Bool,
        p x * (Real.log (1 / (2 : ℝ) ^ (k - 1)) - Real.log (p x)) = 0 := by
      rw [subsetEntropyBits_eq_infoConst_sum_full,
        subsetEntropyBits_eq_infoConst_sum_full] at hH_eq
      simp_rw [marginalProb_univ, herase_marg i₀] at hH_eq
      have hsub := sub_eq_zero.mpr hH_eq.symm
      rw [← mul_sub, mul_eq_zero, ← Finset.sum_sub_distrib] at hsub
      rcases hsub with hinfo | hsum
      · exact False.elim (infoConst_ne_zero hinfo)
      · rw [← hsum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    let a := p (fun _ ↦ false)
    have ha_nonneg : 0 ≤ a := hp.nonneg (fun _ ↦ false)
    have hterm_nonneg : ∀ x : Fin k → Bool,
        0 ≤ p x * (Real.log (1 / (2 : ℝ) ^ (k - 1)) - Real.log (p x)) := fun x ↦ by
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
        have hp_le : p x ≤ 1 / (2 : ℝ) ^ (k - 1) := by
          have h := le_marginalProb_of_nonneg hp.nonneg (Finset.univ.erase i₀) x
          rwa [herase_marg] at h
        exact mul_nonneg hp_pos.le (sub_nonneg.mpr (Real.log_le_log hp_pos hp_le))
    have ha0 : a * (Real.log (1 / (2 : ℝ) ^ (k - 1)) - Real.log a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nonneg x).mp hsum_log
        (fun _ ↦ false) (Finset.mem_univ _)
    have ha_cases : a = 0 ∨ a = 1 / (2 : ℝ) ^ (k - 1) := by
      rcases mul_eq_zero.mp ha0 with h0 | hlog
      · exact Or.inl h0
      · right
        have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg fun h ↦ by
          rw [← h] at hlog; simp only [Real.log_zero, sub_zero] at hlog
          have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
          rw [one_div, Real.log_inv, Real.log_pow, neg_eq_zero, mul_eq_zero] at hlog
          rcases hlog with h1 | h2
          · have : k - 1 = 0 := Nat.cast_eq_zero.mp h1; omega
          · exact hlog2 h2
        have hc_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
        exact Real.log_injOn_pos ha_pos hc_pos (sub_eq_zero.mp hlog).symm
    rcases ha_cases with ha_zero | ha_full
    · right
      ext x
      rw [hp_form x, show p (fun _ ↦ false) = 0 from ha_zero, sub_zero, brunnianParityProb_def]
      cases xorParity x <;> rfl
    · left
      ext x
      rw [hp_form x, show p (fun _ ↦ false) = 1 / (2 : ℝ) ^ (k - 1) from ha_full, sub_self,
        brunnianParityProb_def]
  · rintro (rfl | rfl) <;>
      exact ⟨isSubtupleIndependent_brunnianParityProb hk _,
        interactionInfoBits_brunnianParityProb hk _⟩

/-- **Hypercube-covering formulation of $k$-Brunnian information links**:
for `2 ≤ k` and a $(k-1)$-wise independent probability distribution `p : (Fin k → Bool) → ℝ`,
`interactionInfoBits p = -1` holds iff every single variable is unbiased, every atomic probability
`p x` belongs to `{1 / 2 ^ (k - 1), 0}`, and along every edge of `SimpleGraph.hypercubeGraph k`,
mass `1 / 2 ^ (k - 1)` connects only to mass `0` and conversely. -/
theorem interactionInfoBits_eq_neg_one_iff_hypercube_covering {k : ℕ} (hk : 2 ≤ k)
    {p : (Fin k → Bool) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p) :
    interactionInfoBits p = -1 ↔
      (∀ (i : Fin k) (xS : ({i} : Finset (Fin k)) → Bool), marginalProb p {i} xS = 1 / 2) ∧
      (∀ x : Fin k → Bool, p x = 1 / (2 : ℝ) ^ (k - 1) ∨ p x = 0) ∧
      (∀ x y : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Adj x y →
        (p x = 1 / (2 : ℝ) ^ (k - 1) ↔ p y = 0) ∧
        (p x = 0 ↔ p y = 1 / (2 : ℝ) ^ (k - 1))) := by
  constructor
  · intro hJ
    have hbrunn :=
      (isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff hk hp).mp ⟨hind, hJ⟩
    have hne : ∀ i : Fin k, ({i} : Finset (Fin k)) ≠ Finset.univ := fun i hEq ↦ by
      have hcard := congrArg Finset.card hEq
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hbrunn with rfl | rfl <;>
      exact ⟨fun i xS ↦ by simpa using marginalProb_brunnianParityProb _ (hne i) xS,
        fun x ↦ by rw [brunnianParityProb_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl],
        fun x y hadj ↦ brunnianParityProb_hypercubeGraph_adj_alternating _ hadj⟩
  · rintro ⟨_, hval, hadj⟩
    have hedge : ∀ (x : Fin k → Bool) (i : Fin k),
        p x + p (Function.update x i (!x i)) = 1 / (2 : ℝ) ^ (k - 1) := fun x i ↦ by
      have hadj_i : (SimpleGraph.hypercubeGraph k).Adj x (Function.update x i (!x i)) :=
        SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (hammingDist_update_not x i)
      rcases hval x with hx1 | hx0
      · rw [hx1, (hadj x (Function.update x i (!x i)) hadj_i).1.mp hx1, add_zero]
      · rw [hx0, (hadj x (Function.update x i (!x i)) hadj_i).2.mp hx0, zero_add]
    have hp_form := eq_ite_xorParity_of_add_update_eq hedge
    rcases hval (fun _ ↦ false) with ha1 | ha0
    · have hp_eq : p = brunnianParityProb k false := by
        ext x
        rw [hp_form x, ha1, sub_self, brunnianParityProb_def]
      rw [hp_eq, interactionInfoBits_brunnianParityProb hk false]
    · have hp_eq : p = brunnianParityProb k true := by
        ext x
        rw [hp_form x, ha0, sub_zero, brunnianParityProb_def]
        cases xorParity x <;> rfl
      rw [hp_eq, interactionInfoBits_brunnianParityProb hk true]

/-- **Unconditional non-vacuity witness for Theorem 3.3**: for every `2 ≤ k`,
`brunnianParityProb k false` is a subtuple-independent probability distribution on `Fin k → Bool`
achieving `interactionInfoBits p = -1`. -/
theorem exists_brunnian_link_witness (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : (Fin k → Bool) → ℝ,
      IsProbDist p ∧ IsSubtupleIndependent p ∧ interactionInfoBits p = -1 :=
  ⟨brunnianParityProb k false,
    isProbDist_brunnianParityProb (by omega) false,
    isSubtupleIndependent_brunnianParityProb hk false,
    interactionInfoBits_brunnianParityProb hk false⟩

end GeneralKLinksTheorem

end Papers.arxiv_2103_02002

end
