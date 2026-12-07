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

public import Papers.arxiv_2103_02002.MutualInformation

/-!
# Conditional Information Functions and Matsuda's Chain-Rule Inequalities

Formalization of conditional subset entropy, conditional multivariate mutual information
(conditional co-information), conditional interaction information, nonnegativity via polymatroid
monotonicity and submodularity, the conditioning chain rule, and Matsuda's chain-rule inequalities
from Sections 1 and 2 of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».condSubsetEntropyBits`,
  `Papers.«arxiv-2103.02002».condSubsetEntropyBits_def`,
  `Papers.«arxiv-2103.02002».condSubsetEntropyBits_empty`,
  `Papers.«arxiv-2103.02002».condSubsetEntropyBits_nonneg`: conditional subset Shannon entropy in
  bits and its nonnegativity from monotonicity of `subsetEntropyBits`.
- `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_def`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_empty`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_pair`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_pair_singleton_eq_log_ratio`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_pair_singleton_nonneg`: conditional
  multivariate mutual information (conditional co-information), pairwise log-ratio formula, and
  pairwise nonnegativity from submodularity of `subsetEntropyBits`.
- `Papers.«arxiv-2103.02002».subsetMutualInfoBits_insert`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_nonneg_iff_le`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_neg_iff_lt`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_fin_succ`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_fin_succ_nonneg_iff_le`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_fin_succ_neg_iff_lt`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_map_insert`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_map_nonneg_iff_le`,
  `Papers.«arxiv-2103.02002».condSubsetMutualInfoBits_map_neg_iff_lt`: co-information conditioning
  chain rule and Matsuda's chain-rule inequalities for joint weight functions,
  `Fin (n + 1)`-indexed variable tuples, and pushforward random-variable distributions.
- `Papers.«arxiv-2103.02002».condSubsetInteractionInfoBits`,
  `Papers.«arxiv-2103.02002».condSubsetInteractionInfoBits_def`,
  `Papers.«arxiv-2103.02002».condSubsetInteractionInfoBits_empty`,
  `Papers.«arxiv-2103.02002».condSubsetInteractionInfoBits_neg_iff`,
  `Papers.«arxiv-2103.02002».condSubsetInteractionInfoBits_singleton_neg_iff`: conditional
  multivariate interaction information $J(X_T \mid X_K; p)$ and its negativity characterizations.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 1 (lines 48–50): `subsetMutualInfoBits_insert`,
  `condSubsetMutualInfoBits_nonneg_iff_le`, `condSubsetMutualInfoBits_neg_iff_lt`,
  `mutualInfoBits_fin_succ`, `condSubsetMutualInfoBits_fin_succ_nonneg_iff_le`,
  `condSubsetMutualInfoBits_fin_succ_neg_iff_lt`, `subsetMutualInfoBits_map_insert`,
  `condSubsetMutualInfoBits_map_nonneg_iff_le`, `condSubsetMutualInfoBits_map_neg_iff_lt`,
  `condSubsetInteractionInfoBits`, `condSubsetInteractionInfoBits_neg_iff`,
  `condSubsetInteractionInfoBits_singleton_neg_iff`.
- Section 2, `\label{conditional mutual information}` (lines 100–103):
  `condSubsetEntropyBits`, `condSubsetMutualInfoBits`, `condSubsetMutualInfoBits_pair`,
  `condSubsetMutualInfoBits_pair_singleton_eq_log_ratio`,
  `condSubsetMutualInfoBits_pair_singleton_nonneg`, `condSubsetEntropyBits_nonneg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Conditional Entropy, Conditional Co-Information, and Matsuda's Inequalities -/

section ConditionalMutualInformation

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Conditional subset entropy in bits
$H(X_S \mid X_K; p) = H(X_{S \cup K}; p) - H(X_K; p)$. -/
@[expose] def condSubsetEntropyBits (p : (∀ i : ι, X i) → ℝ) (S K : Finset ι) : ℝ :=
  subsetEntropyBits p (S ∪ K) - subsetEntropyBits p K

/-- Definitional unfolding of `condSubsetEntropyBits`. -/
lemma condSubsetEntropyBits_def (p : (∀ i : ι, X i) → ℝ) (S K : Finset ι) :
    condSubsetEntropyBits p S K = subsetEntropyBits p (S ∪ K) - subsetEntropyBits p K := rfl

/-- Conditional subset entropy of the empty coordinate set vanishes. -/
@[simp, grind =]
theorem condSubsetEntropyBits_empty (p : (∀ i : ι, X i) → ℝ) (K : Finset ι) :
    condSubsetEntropyBits p ∅ K = 0 := by
  simp [condSubsetEntropyBits_def]

/-- Nonnegativity of conditional subset entropy $H(X_S \mid X_K; p) \ge 0$, derived from
monotonicity of `subsetEntropyBits`. -/
theorem condSubsetEntropyBits_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    (S K : Finset ι) :
    0 ≤ condSubsetEntropyBits p S K := by
  rw [condSubsetEntropyBits_def, sub_nonneg]
  exact subsetEntropyBits_mono hp Finset.subset_union_right

/-- Conditional multivariate mutual information (conditional co-information) in bits
$I(X_T \mid X_K; p) = \sum_{\emptyset \ne S \subseteq T} (-1)^{|S|-1} H(X_S \mid X_K; p)$. -/
@[expose] def condSubsetMutualInfoBits (p : (∀ i : ι, X i) → ℝ) (T K : Finset ι) : ℝ :=
  ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * condSubsetEntropyBits p S K

/-- Definitional unfolding of `condSubsetMutualInfoBits`. -/
lemma condSubsetMutualInfoBits_def (p : (∀ i : ι, X i) → ℝ) (T K : Finset ι) :
    condSubsetMutualInfoBits p T K =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * condSubsetEntropyBits p S K := rfl

/-- Conditional co-information on the empty coordinate set vanishes. -/
@[simp, grind =]
theorem condSubsetMutualInfoBits_empty (p : (∀ i : ι, X i) → ℝ) (K : Finset ι) :
    condSubsetMutualInfoBits p ∅ K = 0 := by
  simp [condSubsetMutualInfoBits_def]

/-- Pairwise conditional mutual information expansion: for `i ≠ j`,
$I(X_i; X_j \mid X_K) = H(X_{\{i\} \cup K}) + H(X_{\{j\} \cup K}) - H(X_K) -
H(X_{\{i,j\} \cup K})$. -/
theorem condSubsetMutualInfoBits_pair (p : (∀ i : ι, X i) → ℝ) {i j : ι} (hij : i ≠ j)
    (K : Finset ι) :
    condSubsetMutualInfoBits p {i, j} K =
      subsetEntropyBits p ({i} ∪ K) + subsetEntropyBits p ({j} ∪ K) -
        subsetEntropyBits p K - subsetEntropyBits p ({i, j} ∪ K) := by
  rw [condSubsetMutualInfoBits_def, sum_powerset_erase_empty_pair _ hij]
  simp [Finset.card_pair hij, condSubsetEntropyBits_def]; ring

/-- **Conditional mutual information log-ratio formula**: for `i ≠ j`, any conditioning coordinate
`k : ι`, and any pointwise nonnegative weight function `p`,
$$I(X_i; X_j \mid X_k; p) = c \sum_x p(x) \ln \frac{p_{\{i,k\}}(x) p_{\{j,k\}}(x)}
{p_{\{k\}}(x) p_{\{i,j,k\}}(x)}.$$ -/
theorem condSubsetMutualInfoBits_pair_singleton_eq_log_ratio {p : (∀ i : ι, X i) → ℝ}
    (hp : ∀ x, 0 ≤ p x) {i j k : ι} (hij : i ≠ j) :
    condSubsetMutualInfoBits p {i, j} {k} =
      infoConst * ∑ x : (∀ i : ι, X i),
        if p x = 0 then 0 else p x * Real.log
          ((marginalProb p {i, k} (Finset.restrict {i, k} x) *
            marginalProb p {j, k} (Finset.restrict {j, k} x)) /
           (marginalProb p {k} (Finset.restrict {k} x) *
            marginalProb p {i, j, k} (Finset.restrict {i, j, k} x))) := by
  rw [condSubsetMutualInfoBits_pair p hij {k}]
  have hik_union : ({i} : Finset ι) ∪ {k} = {i, k} := rfl
  have hjk_union : ({j} : Finset ι) ∪ {k} = {j, k} := rfl
  have hijk_union : ({i, j} : Finset ι) ∪ {k} = {i, j, k} := by ext a; simp
  rw [hik_union, hjk_union, hijk_union]
  simp only [subsetEntropyBits_eq_infoConst_sum_full, ← mul_add, ← mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpx h)]
    have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hik := (marginalProb_pos_of_pos hp hp_pos {i, k}).1.ne'
    have hjk := (marginalProb_pos_of_pos hp hp_pos {j, k}).1.ne'
    have hk := (marginalProb_pos_of_pos hp hp_pos {k}).1.ne'
    have hijk := (marginalProb_pos_of_pos hp hp_pos {i, j, k}).1.ne'
    rw [Real.log_div (mul_ne_zero hik hjk) (mul_ne_zero hk hijk),
      Real.log_mul hik hjk, Real.log_mul hk hijk]; ring

/-- Nonnegativity of conditional pairwise mutual information $I(X_a; X_b \mid X_c; p) \ge 0$
for distinct coordinates `a, b, c`, derived from submodularity of `subsetEntropyBits`. -/
theorem condSubsetMutualInfoBits_pair_singleton_nonneg {p : (∀ i : ι, X i) → ℝ}
    (hp : IsProbDist p) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 ≤ condSubsetMutualInfoBits p {a, b} {c} := by
  have hsub := subsetEntropyBits_submodular hp {a, c} {b, c}
  have hunion : ({a, c} : Finset ι) ∪ {b, c} = {a, b, c} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hinter : ({a, c} : Finset ι) ∩ {b, c} = {c} := by
    have h1 : ({a, c} : Finset ι).card = 2 := Finset.card_pair hac
    have h2 : ({b, c} : Finset ι).card = 2 := Finset.card_pair hbc
    have h3 : (({a, c} : Finset ι) ∪ {b, c}).card = 3 := by
      rw [hunion, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have h4 : (({a, c} : Finset ι) ∩ {b, c}).card = 1 := by
      have h := Finset.card_union_add_card_inter ({a, c} : Finset ι) {b, c}; omega
    rcases Finset.card_eq_one.mp h4 with ⟨x, hx⟩
    have hc : c ∈ ({a, c} : Finset ι) ∩ {b, c} := Finset.mem_inter.mpr ⟨by simp, by simp⟩
    rw [hx, Finset.mem_singleton] at hc; rw [hx, hc]
  rw [hunion, hinter] at hsub
  rw [condSubsetMutualInfoBits_pair p hab {c}]
  have habc : ({a, b} : Finset ι) ∪ {c} = {a, b, c} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [show ({a} : Finset ι) ∪ {c} = {a, c} from rfl,
    show ({b} : Finset ι) ∪ {c} = {b, c} from rfl, habc]
  linarith

/-- **Co-Information Conditioning Chain Rule**: for any nonempty coordinate subset `T : Finset ι`
and any coordinate `k ∉ T`,
$I(X_{\{k\} \cup T}; p) = I(X_T; p) - I(X_T \mid X_{\{k\}}; p)$. -/
theorem subsetMutualInfoBits_insert (p : (∀ i : ι, X i) → ℝ) {T : Finset ι} (hT : T.Nonempty)
    {k : ι} (hk : k ∉ T) :
    subsetMutualInfoBits p (insert k T) =
      subsetMutualInfoBits p T - condSubsetMutualInfoBits p T {k} := by
  rw [subsetMutualInfoBits_def, sum_powerset_erase_empty_insert _ hk, ← subsetMutualInfoBits_def,
    Finset.card_singleton, Nat.sub_self, pow_zero, one_mul]
  have hsum_k : subsetEntropyBits p {k} =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p {k} := by
    rw [← Finset.sum_mul, sum_powerset_erase_empty_neg_one_pow_card_sub_one hT, one_mul]
  have hins : (∑ S ∈ T.powerset.erase ∅,
      (-1 : ℝ) ^ ((insert k S).card - 1) * subsetEntropyBits p (insert k S)) =
      -(∑ S ∈ T.powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p (S ∪ {k})) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hkS : k ∉ S := fun h ↦ hk (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS) h)
    have hcard : 1 ≤ S.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    have hunion : insert k S = S ∪ {k} := by ext a; simp
    have hpow : (-1 : ℝ) ^ S.card = -((-1 : ℝ) ^ (S.card - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ, mul_neg_one]
    rw [Finset.card_insert_of_notMem hkS, Nat.add_sub_cancel, hpow, hunion]; ring
  rw [hins, hsum_k, condSubsetMutualInfoBits_def]
  have hcond : (∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * condSubsetEntropyBits p S {k}) =
      (∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p (S ∪ {k})) -
        (∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p {k}) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [condSubsetEntropyBits_def]; ring
  rw [hcond]; ring

/-- **Matsuda's first chain-rule inequality**: for any nonempty coordinate subset `T : Finset ι`
and `k ∉ T`, conditional co-information $I(X_T \mid X_{\{k\}}; p)$ is nonnegative if and only if
introducing $X_k$ does not increase co-information ($I(X_{\{k\} \cup T}; p) \le I(X_T; p)$). -/
theorem condSubsetMutualInfoBits_nonneg_iff_le (p : (∀ i : ι, X i) → ℝ) {T : Finset ι}
    (hT : T.Nonempty) {k : ι} (hk : k ∉ T) :
    0 ≤ condSubsetMutualInfoBits p T {k} ↔
      subsetMutualInfoBits p (insert k T) ≤ subsetMutualInfoBits p T := by
  have h := subsetMutualInfoBits_insert p hT hk; constructor <;> intro h1 <;> linarith

/-- **Matsuda's second chain-rule inequality**: for any nonempty coordinate subset `T : Finset ι`
and `k ∉ T`, conditional co-information $I(X_T \mid X_{\{k\}}; p)$ is strictly negative if and
only if introducing $X_k$ strictly increases co-information
($I(X_T; p) < I(X_{\{k\} \cup T}; p)$). -/
theorem condSubsetMutualInfoBits_neg_iff_lt (p : (∀ i : ι, X i) → ℝ) {T : Finset ι}
    (hT : T.Nonempty) {k : ι} (hk : k ∉ T) :
    condSubsetMutualInfoBits p T {k} < 0 ↔
      subsetMutualInfoBits p T < subsetMutualInfoBits p (insert k T) := by
  have h := subsetMutualInfoBits_insert p hT hk; constructor <;> intro h1 <;> linarith

/-- **Explicit `Fin (n + 1)` co-information conditioning chain rule**: for `1 ≤ n` and any
weight function `p : (∀ i : Fin (n + 1), Y i) → ℝ`,
$$I_{n+1}(p) = I(Y_{[n] \setminus \{n\}}; p) - I(Y_{[n] \setminus \{n\}} \mid Y_n; p).$$ -/
theorem mutualInfoBits_fin_succ {n : ℕ} (hn : 1 ≤ n) {Y : Fin (n + 1) → Type*}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (p : (∀ i : Fin (n + 1), Y i) → ℝ) :
    mutualInfoBits p =
      subsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) -
        condSubsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) {Fin.last n} := by
  have hne : (Finset.univ.erase (Fin.last n)).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_erase.mpr
      ⟨Fin.ne_of_val_ne (by simp; omega), Finset.mem_univ _⟩⟩
  rw [mutualInfoBits_def]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (Fin.last n))]
  exact subsetMutualInfoBits_insert p hne (Finset.notMem_erase (Fin.last n) Finset.univ)

/-- **Matsuda's first chain-rule inequality on `Fin (n + 1)`**: for `1 ≤ n` and any weight
function `p : (∀ i : Fin (n + 1), Y i) → ℝ`,
$$I(Y_{[n] \setminus \{n\}} \mid Y_n; p) \ge 0 \iff
  I_{n+1}(p) \le I(Y_{[n] \setminus \{n\}}; p).$$ -/
theorem condSubsetMutualInfoBits_fin_succ_nonneg_iff_le {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin (n + 1) → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (∀ i : Fin (n + 1), Y i) → ℝ) :
    0 ≤ condSubsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) {Fin.last n} ↔
      mutualInfoBits p ≤ subsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) := by
  have h := mutualInfoBits_fin_succ hn p
  constructor <;> intro h1 <;> linarith

/-- **Matsuda's second chain-rule inequality on `Fin (n + 1)`**: for `1 ≤ n` and any weight
function `p : (∀ i : Fin (n + 1), Y i) → ℝ`,
$$I(Y_{[n] \setminus \{n\}} \mid Y_n; p) < 0 \iff
  I(Y_{[n] \setminus \{n\}}; p) < I_{n+1}(p).$$ -/
theorem condSubsetMutualInfoBits_fin_succ_neg_iff_lt {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin (n + 1) → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (∀ i : Fin (n + 1), Y i) → ℝ) :
    condSubsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) {Fin.last n} < 0 ↔
      subsetMutualInfoBits p (Finset.univ.erase (Fin.last n)) < mutualInfoBits p := by
  have h := mutualInfoBits_fin_succ hn p
  constructor <;> intro h1 <;> linarith

/-- **Random-variable co-information conditioning chain rule**: for any family of finite-valued
random variables `Y : ∀ i : ι, Ω → X i` on a measurable space `(Ω, P)`, any nonempty coordinate
subset `T : Finset ι`, and `k ∉ T`,
$I(X_{\{k\} \cup T}; P_Y) = I(X_T; P_Y) - I(X_T \mid X_{\{k\}}; P_Y)$. -/
theorem subsetMutualInfoBits_map_insert {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [∀ i, MeasurableSpace (X i)] (Y : ∀ i : ι, Ω → X i) {T : Finset ι} (hT : T.Nonempty)
    {k : ι} (hk : k ∉ T) :
    subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) (insert k T) =
      subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T -
        condSubsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T {k} :=
  subsetMutualInfoBits_insert (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) hT hk

/-- **Matsuda's first chain-rule inequality for random variables**: for any family of finite-valued
random variables `Y : ∀ i : ι, Ω → X i` on a measurable space `(Ω, P)`, any nonempty coordinate
subset `T : Finset ι`, and `k ∉ T`, $I(X_T \mid X_{\{k\}}; P_Y) \ge 0$ if and only if
$I(X_{\{k\} \cup T}; P_Y) \le I(X_T; P_Y)$. -/
theorem condSubsetMutualInfoBits_map_nonneg_iff_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [∀ i, MeasurableSpace (X i)] (Y : ∀ i : ι, Ω → X i) {T : Finset ι} (hT : T.Nonempty)
    {k : ι} (hk : k ∉ T) :
    0 ≤ condSubsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T {k} ↔
      subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) (insert k T) ≤
        subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T :=
  condSubsetMutualInfoBits_nonneg_iff_le (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) hT hk

/-- **Matsuda's second chain-rule inequality for random variables**: for any family of finite-valued
random variables `Y : ∀ i : ι, Ω → X i` on a measurable space `(Ω, P)`, any nonempty coordinate
subset `T : Finset ι`, and `k ∉ T`, $I(X_T \mid X_{\{k\}}; P_Y) < 0$ if and only if
$I(X_T; P_Y) < I(X_{\{k\} \cup T}; P_Y)$. -/
theorem condSubsetMutualInfoBits_map_neg_iff_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [∀ i, MeasurableSpace (X i)] (Y : ∀ i : ι, Ω → X i) {T : Finset ι} (hT : T.Nonempty)
    {k : ι} (hk : k ∉ T) :
    condSubsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T {k} < 0 ↔
      subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) T <
        subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) (insert k T) :=
  condSubsetMutualInfoBits_neg_iff_lt (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) hT hk

/-- Conditional multivariate interaction information in bits
$J(X_T \mid X_K; p) = (-1)^{|T|-1} I(X_T \mid X_K; p)$. -/
@[expose] def condSubsetInteractionInfoBits (p : (∀ i : ι, X i) → ℝ) (T K : Finset ι) : ℝ :=
  (-1 : ℝ) ^ (T.card - 1) * condSubsetMutualInfoBits p T K

/-- Definitional unfolding of `condSubsetInteractionInfoBits`. -/
lemma condSubsetInteractionInfoBits_def (p : (∀ i : ι, X i) → ℝ) (T K : Finset ι) :
    condSubsetInteractionInfoBits p T K =
      (-1 : ℝ) ^ (T.card - 1) * condSubsetMutualInfoBits p T K := rfl

/-- Conditional interaction information on the empty coordinate set vanishes. -/
@[simp, grind =]
theorem condSubsetInteractionInfoBits_empty (p : (∀ i : ι, X i) → ℝ) (K : Finset ι) :
    condSubsetInteractionInfoBits p ∅ K = 0 := by
  simp [condSubsetInteractionInfoBits_def]

/-- **Conditional interaction information negativity characterization**:
$J(X_T \mid X_K; p) < 0$ holds if and only if $|T|$ is odd with $I(X_T \mid X_K; p) < 0$, or $|T|$
is even with $0 < I(X_T \mid X_K; p)$. -/
theorem condSubsetInteractionInfoBits_neg_iff (p : (∀ i : ι, X i) → ℝ) (T K : Finset ι) :
    condSubsetInteractionInfoBits p T K < 0 ↔
      (Odd T.card ∧ condSubsetMutualInfoBits p T K < 0) ∨
        (Even T.card ∧ 0 < condSubsetMutualInfoBits p T K) := by
  by_cases hT : T = ∅
  · subst hT
    simp [condSubsetInteractionInfoBits_def, condSubsetMutualInfoBits_def]
  · have h1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
    rcases Nat.even_or_odd T.card with hEven | hOdd
    · rcases hEven with ⟨m, hm⟩
      have hsub : Odd (T.card - 1) := ⟨m - 1, by omega⟩
      have hEv : Even T.card := ⟨m, hm⟩
      have hnotOdd : ¬ Odd T.card := Nat.not_odd_iff_even.mpr hEv
      rw [condSubsetInteractionInfoBits_def, hsub.neg_one_pow, neg_one_mul, neg_lt_zero]
      simp [hnotOdd, hEv]
    · rcases hOdd with ⟨m, hm⟩
      have hsub : Even (T.card - 1) := ⟨m, by omega⟩
      have hOd : Odd T.card := ⟨m, hm⟩
      have hnotEven : ¬ Even T.card := Nat.not_even_iff_odd.mpr hOd
      rw [condSubsetInteractionInfoBits_def, hsub.neg_one_pow, one_mul]
      simp [hnotEven, hOd]

/-- For any nonempty coordinate subset `T : Finset ι` and `k ∉ T`, conditional interaction
information $J(X_T \mid X_{\{k\}}; p)$ is strictly negative if and only if introducing $X_k$
strictly increases co-information when $|T|$ is odd, or strictly decreases co-information when
$|T|$ is even. -/
theorem condSubsetInteractionInfoBits_singleton_neg_iff (p : (∀ i : ι, X i) → ℝ)
    {T : Finset ι} (hT : T.Nonempty) {k : ι} (hk : k ∉ T) :
    condSubsetInteractionInfoBits p T {k} < 0 ↔
      (Odd T.card ∧ subsetMutualInfoBits p T < subsetMutualInfoBits p (insert k T)) ∨
        (Even T.card ∧ subsetMutualInfoBits p (insert k T) < subsetMutualInfoBits p T) := by
  rw [condSubsetInteractionInfoBits_neg_iff, condSubsetMutualInfoBits_neg_iff_lt p hT hk]
  have h := subsetMutualInfoBits_insert p hT hk
  have hpos : 0 < condSubsetMutualInfoBits p T {k} ↔
      subsetMutualInfoBits p (insert k T) < subsetMutualInfoBits p T := by
    constructor <;> intro h1 <;> linarith
  rw [hpos]

end ConditionalMutualInformation

end Papers.arxiv_2103_02002
