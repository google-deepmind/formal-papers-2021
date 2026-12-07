module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Papers.arxiv_2101_08173.Examples
public import Papers.arxiv_2101_08173.Forcing

import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Paley Graphs and Non-Forcing of Infinite Cycle, Star, and Tree Families

This module formalizes Example 4 (``, `(1 / 2)`-quasirandomness of Paley graphs
over prime and general finite fields `F` with `|F| ≡ 1 (mod 4)`) and the non-forcing of the
infinite families of all cycles, all stars, and all finite trees from Section 2 of Shapira and
Tyomkyn (*Quasirandom Graphs and the Pantograph Equation*, `arXiv:2101.08173v2`, lines 142–158).

## Main declarations

- **Example 4 (`` — `(1 / 2)`-quasirandomness of Paley graphs)**:
  `Papers.arxiv_2101_08173.abs_labelledCopyCount_induce_paleyGraph_sub_le`,
  `Papers.arxiv_2101_08173.quasirandomP3_paleyGraph`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_paleyGraph`,
  `Papers.arxiv_2101_08173.isQuasirandomSeq_paleyGraph`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_paleyGraph_zmod`,
  `Papers.arxiv_2101_08173.isQuasirandomSeq_paleyGraph_zmod`,
  `Papers.arxiv_2101_08173.paleyPrimeSeq`,
  `Papers.arxiv_2101_08173.strictMono_paleyPrimeSeq`,
  `Papers.arxiv_2101_08173.prime_paleyPrimeSeq`,
  `Papers.arxiv_2101_08173.instFactPrimePaleyPrimeSeq`,
  `Papers.arxiv_2101_08173.paleyPrimeSeq_mod_four`,
  `Papers.arxiv_2101_08173.tendsto_paleyPrimeSeq_atTop`,
  `Papers.arxiv_2101_08173.paleySeqGraph`,
  `Papers.arxiv_2101_08173.paleySeqGraph_def`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_paleySeqGraph`,
  `Papers.arxiv_2101_08173.isQuasirandomSeq_paleySeqGraph`.
- **Non-forcing infinite families — cycles, stars, and trees**:
  `Papers.arxiv_2101_08173.allCyclesFamily`,
  `Papers.arxiv_2101_08173.allCyclesFamily_def`,
  `Papers.arxiv_2101_08173.mem_allCyclesFamily_iff`,
  `Papers.arxiv_2101_08173.infinite_allCyclesFamily`,
  `Papers.arxiv_2101_08173.not_isForcingAt_allCyclesFamily`,
  `Papers.arxiv_2101_08173.not_isForcing_allCyclesFamily`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_isTree_bounds`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_completeBipartiteGraph_of_isTree`,
  `Papers.arxiv_2101_08173.allStarsFamily`,
  `Papers.arxiv_2101_08173.allStarsFamily_def`,
  `Papers.arxiv_2101_08173.mem_allStarsFamily_iff`,
  `Papers.arxiv_2101_08173.allTreesFamily`,
  `Papers.arxiv_2101_08173.allTreesFamily_def`,
  `Papers.arxiv_2101_08173.mem_allTreesFamily_iff`,
  `Papers.arxiv_2101_08173.allStarsFamily_subset_allTreesFamily`,
  `Papers.arxiv_2101_08173.infinite_allStarsFamily`,
  `Papers.arxiv_2101_08173.infinite_allTreesFamily`,
  `Papers.arxiv_2101_08173.not_isForcingAt_half_allTreesFamily`,
  `Papers.arxiv_2101_08173.not_isForcing_allTreesFamily`,
  `Papers.arxiv_2101_08173.not_isForcingAt_half_allStarsFamily`,
  `Papers.arxiv_2101_08173.not_isForcing_allStarsFamily`.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`) of `main.tex`
  (`arXiv:2101.08173v2`, lines 142–158):
  - `` (Example 4, lines 142–144): `abs_labelledCopyCount_induce_paleyGraph_sub_le`,
    `quasirandomP3_paleyGraph`, `isPQuasirandomSeq_paleyGraph`, `isQuasirandomSeq_paleyGraph`,
    `isPQuasirandomSeq_paleyGraph_zmod`, `isQuasirandomSeq_paleyGraph_zmod`, `paleyPrimeSeq`,
    `strictMono_paleyPrimeSeq`, `prime_paleyPrimeSeq`, `paleyPrimeSeq_mod_four`,
    `tendsto_paleyPrimeSeq_atTop`, `instFactPrimePaleyPrimeSeq`, `paleySeqGraph`,
    `paleySeqGraph_def`, `isPQuasirandomSeq_paleySeqGraph`, `isQuasirandomSeq_paleySeqGraph`.
  - Non-forcing of cycles, stars, and trees (lines 157–158): `allCyclesFamily`,
    `allCyclesFamily_def`, `mem_allCyclesFamily_iff`, `infinite_allCyclesFamily`,
    `not_isForcingAt_allCyclesFamily`, `not_isForcing_allCyclesFamily`,
    `labelledCopyCount_completeBipartiteGraph_isTree_bounds`,
    `hasAsymptoticLabelledCopyCount_completeBipartiteGraph_of_isTree`, `allStarsFamily`,
    `allStarsFamily_def`, `mem_allStarsFamily_iff`, `allTreesFamily`, `allTreesFamily_def`,
    `mem_allTreesFamily_iff`, `allStarsFamily_subset_allTreesFamily`, `infinite_allStarsFamily`,
    `infinite_allTreesFamily`, `not_isForcingAt_half_allTreesFamily`,
    `not_isForcing_allTreesFamily`, `not_isForcingAt_half_allStarsFamily`,
    `not_isForcing_allStarsFamily`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter
open scoped Finset Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2101_08173

/-! ### 1. Example 4 (``): Paley Graphs Are `(1 / 2)`-Quasirandom -/

section ExamplePaley

/-- **Paley subgraph edge-discrepancy bound:** over any finite field `F` with `|F| % 4 = 1`, for
every subset `S : Finset F`, the number of labeled edges induced on `S` in `FiniteField.paleyGraph F
hF` deviates from `(1 / 2) * |S| ^ 2` by at most `((√|F| + 1) / 2) * |S|`. -/
theorem abs_labelledCopyCount_induce_paleyGraph_sub_le {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) (S : Finset F) :
    |(((FiniteField.paleyGraph F hF).induce (S : Set F)).labelledCopyCount
        (⊤ : SimpleGraph (Fin 2)) : ℝ) - (1 / 2 : ℝ) * (S.card : ℝ) ^ 2| ≤
      ((Real.sqrt (Fintype.card F) + 1) / 2) * (S.card : ℝ) := by
  classical
  let G := FiniteField.paleyGraph F hF
  let C := FiniteField.paleySeidelMatrix F
  have hodd : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hF
  have hseidel := FiniteField.paleySeidelMatrix_eq_sub_adjMatrix hF
  have hadj_entry : ∀ u v : F,
      2 * (if G.Adj u v then (1 : ℝ) else 0) =
        1 - (if u = v then (1 : ℝ) else 0) - C u v := fun u v ↦ by
    have hent := congrArg (fun M : Matrix F F ℝ ↦ M u v) hseidel
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul] at hent
    change C u v = _ at hent; linarith
  have hsum2 : 2 * (((G.induce (S : Set F)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
      (1 / 2 : ℝ) * (S.card : ℝ) ^ 2) =
      -(S.card : ℝ) - ∑ u ∈ S, ∑ v ∈ S, C u v := by
    rw [labelledCopyCount_induce_top_fin_two_eq_sum]
    have hmul : 2 * ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
        ∑ u ∈ S, ∑ v ∈ S, (1 - (if u = v then (1 : ℝ) else 0) - C u v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ hadj_entry u v
    have h1 : (∑ u ∈ S, ∑ v ∈ S, (1 : ℝ)) = (S.card : ℝ) ^ 2 := by simp [sq]
    have hdiag : (∑ u ∈ S, ∑ v ∈ S, if u = v then (1 : ℝ) else 0) = (S.card : ℝ) := by
      have hinner : ∀ u ∈ S, (∑ v ∈ S, if u = v then (1 : ℝ) else 0) = 1 := fun u hu ↦ by simp [hu]
      rw [Finset.sum_congr rfl hinner]; simp
    have hexp : (∑ u ∈ S, ∑ v ∈ S, (1 - (if u = v then (1 : ℝ) else 0) - C u v)) =
        (S.card : ℝ) ^ 2 - (S.card : ℝ) - ∑ u ∈ S, ∑ v ∈ S, C u v := by
      simp only [Finset.sum_sub_distrib, h1, hdiag]
    linarith [hmul, hexp]
  let x : EuclideanSpace ℝ F := WithLp.toLp 2 (fun u : F ↦ if u ∈ S then (1 : ℝ) else 0)
  have hx_norm_sq : ‖x‖ ^ 2 = (S.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ u : F, ‖x.ofLp u‖ ^ 2 = if u ∈ S then (1 : ℝ) else 0 := fun u ↦ by
      change ‖if u ∈ S then (1 : ℝ) else 0‖ ^ 2 = _; split_ifs <;> norm_num
    simp_rw [hpt]; simp
  have hquad : (∑ u ∈ S, ∑ v ∈ S, C u v) = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) C x⟫ := by
    rw [Matrix.inner_toEuclideanCLM]; simp only [dotProduct, Matrix.mulVec]
    have hrow : ∀ u : F, (∑ v : F, C u v * x.ofLp v) = ∑ v ∈ S, C u v := fun u ↦ by
      change (∑ v : F, C u v * if v ∈ S then (1 : ℝ) else 0) = _
      simp [mul_ite, Finset.sum_ite_mem]
    simp_rw [hrow]
    change _ = ∑ u : F, (if u ∈ S then (1 : ℝ) else 0) * ∑ v ∈ S, C u v
    simp [ite_mul, Finset.sum_ite_mem]
  have hquad_abs : |∑ u ∈ S, ∑ v ∈ S, C u v| ≤ Real.sqrt (Fintype.card F) * (S.card : ℝ) := by
    rw [hquad]
    calc |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) C x⟫|
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (Real.sqrt (Fintype.card F) * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (FiniteField.norm_toEuclideanLin_paleySeidelMatrix_apply_le hodd x) (norm_nonneg x)
      _ = Real.sqrt (Fintype.card F) * ‖x‖ ^ 2 := by ring
      _ = Real.sqrt (Fintype.card F) * (S.card : ℝ) := by rw [hx_norm_sq]
  have habs2 : 2 * |(((G.induce (S : Set F)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
      (1 / 2 : ℝ) * (S.card : ℝ) ^ 2)| ≤
      (Real.sqrt (Fintype.card F) + 1) * (S.card : ℝ) := by
    have h2 : |2 * (((G.induce (S : Set F)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
        (1 / 2 : ℝ) * (S.card : ℝ) ^ 2)| =
        2 * |(((G.induce (S : Set F)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
          (1 / 2 : ℝ) * (S.card : ℝ) ^ 2)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← h2, hsum2, show -(S.card : ℝ) - ∑ u ∈ S, ∑ v ∈ S, C u v =
      -((S.card : ℝ) + ∑ u ∈ S, ∑ v ∈ S, C u v) by ring, abs_neg]
    calc |(S.card : ℝ) + ∑ u ∈ S, ∑ v ∈ S, C u v|
        ≤ |(S.card : ℝ)| + |∑ u ∈ S, ∑ v ∈ S, C u v| := abs_add_le _ _
      _ ≤ (S.card : ℝ) + Real.sqrt (Fintype.card F) * (S.card : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hquad_abs]
      _ = (Real.sqrt (Fintype.card F) + 1) * (S.card : ℝ) := by ring
  linarith

/-- Along any sequence of finite fields `F k` with `|F k| % 4 = 1` and `|F k| → ∞`, the Paley graph
sequence satisfies Chung–Graham–Wilson property `(P3)` at density `1 / 2`. -/
theorem quasirandomP3_paleyGraph {F : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hmod : ∀ k, Fintype.card (F k) % 4 = 1)
    (hcard : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop) :
    QuasirandomP3 (1 / 2) (fun k ↦ FiniteField.paleyGraph (F k) (hmod k)) := by
  rw [quasirandomP3_iff]
  intro c hc ε hε
  let M : ℕ := ⌈(2 / (ε * c)) ^ 2⌉₊ + 1
  filter_upwards [hcard.eventually_ge_atTop M] with k hk S hSc
  let q := Fintype.card (F k)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hk
  have hq_ge : (2 / (ε * c)) ^ 2 ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans ((by exact_mod_cast Nat.le_succ _ : _ ≤ (M : ℝ)).trans
      (by exact_mod_cast hk))
  let r := Real.sqrt (q : ℝ)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg (r - 1)]
  have h2_le : 2 / (ε * c) ≤ r :=
    (sq_le_sq₀ (by positivity) hr_nonneg).mp (hq_ge.trans_eq hr_sq.symm)
  have h2_mul : 2 ≤ r * (ε * c) := (div_le_iff₀ (mul_pos hε hc)).mp h2_le
  have hr_bound : r + 1 ≤ ε * (S.card : ℝ) := by
    have hmul_r : 2 * r ≤ ε * c * (q : ℝ) := by
      have h := mul_le_mul_of_nonneg_right h2_mul hr_nonneg
      nlinarith [hr_sq]
    linarith [mul_le_mul_of_nonneg_left hSc hε.le]
  refine (abs_labelledCopyCount_induce_paleyGraph_sub_le (hmod k) S).trans ?_
  have hfin := mul_le_mul_of_nonneg_right hr_bound (div_nonneg (Nat.cast_nonneg S.card) zero_le_two)
  dsimp only [r, q] at hfin
  linarith [show (Real.sqrt (Fintype.card (F k)) + 1) * ((S.card : ℝ) / 2) =
      ((Real.sqrt (Fintype.card (F k)) + 1) / 2) * (S.card : ℝ) by ring,
    show ε * (S.card : ℝ) * ((S.card : ℝ) / 2) = ε * ((1 / 2 : ℝ) * (S.card : ℝ) ^ 2) by ring]

/-- **Example 4 (``, general finite-field form):** along any sequence of finite
fields `F k` with `|F k| % 4 = 1` and `|F k| → ∞`, `FiniteField.paleyGraph (F k) (hmod k)` is
`(1 / 2)`-quasirandom. -/
theorem isPQuasirandomSeq_paleyGraph {F : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hmod : ∀ k, Fintype.card (F k) % 4 = 1)
    (hcard : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop) :
    IsPQuasirandomSeq (1 / 2) (fun k ↦ FiniteField.paleyGraph (F k) (hmod k)) :=
  (isPQuasirandomSeq_iff_quasirandomP3 (by norm_num) (by norm_num)).mpr
    ⟨hcard, quasirandomP3_paleyGraph hmod hcard⟩

/-- Along any sequence of finite fields `F k` with `|F k| % 4 = 1` and `|F k| → ∞`, the Paley graph
sequence is quasirandom. -/
theorem isQuasirandomSeq_paleyGraph {F : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hmod : ∀ k, Fintype.card (F k) % 4 = 1)
    (hcard : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop) :
    IsQuasirandomSeq (fun k ↦ FiniteField.paleyGraph (F k) (hmod k)) :=
  isQuasirandomSeq_iff.mpr
    ⟨1 / 2, by norm_num, by norm_num, isPQuasirandomSeq_paleyGraph hmod hcard⟩

/-- **Example 4 (``, prime `ZMod (q k)` form):** along any sequence of primes `q k`
with `q k % 4 = 1` and `q k → ∞`, the Paley graph sequence on `ZMod (q k)` is `(1 / 2)`-quasirandom.
-/
theorem isPQuasirandomSeq_paleyGraph_zmod {q : ℕ → ℕ} [∀ k, Fact (Nat.Prime (q k))]
    (hmod : ∀ k, q k % 4 = 1) (hq : Tendsto q atTop atTop) :
    IsPQuasirandomSeq (1 / 2)
      (fun k ↦ FiniteField.paleyGraph (ZMod (q k)) (by rw [ZMod.card]; exact hmod k)) := by
  refine isPQuasirandomSeq_paleyGraph (fun k ↦ by rw [ZMod.card]; exact hmod k) ?_
  simpa only [ZMod.card] using hq

/-- Along any sequence of primes `q k` with `q k % 4 = 1` and `q k → ∞`, the Paley graph sequence on
`ZMod (q k)` is quasirandom. -/
theorem isQuasirandomSeq_paleyGraph_zmod {q : ℕ → ℕ} [∀ k, Fact (Nat.Prime (q k))]
    (hmod : ∀ k, q k % 4 = 1) (hq : Tendsto q atTop atTop) :
    IsQuasirandomSeq
      (fun k ↦ FiniteField.paleyGraph (ZMod (q k)) (by rw [ZMod.card]; exact hmod k)) :=
  isQuasirandomSeq_iff.mpr
    ⟨1 / 2, by norm_num, by norm_num, isPQuasirandomSeq_paleyGraph_zmod hmod hq⟩

/-- Canonical strictly increasing sequence of primes congruent to `1` modulo `4`, starting at `5`
and recursively selecting a larger prime congruent to `1` modulo `8` via Dirichlet's theorem. -/
def paleyPrimeSeq : ℕ → ℕ
  | 0 => 5
  | k + 1 => Classical.choose (Nat.exists_prime_gt_and_mod_eight_eq_one (paleyPrimeSeq k))

/-- `paleyPrimeSeq` is strictly increasing. -/
theorem strictMono_paleyPrimeSeq : StrictMono paleyPrimeSeq :=
  strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (Nat.exists_prime_gt_and_mod_eight_eq_one (paleyPrimeSeq k))).1

/-- Every term of `paleyPrimeSeq` is prime. -/
theorem prime_paleyPrimeSeq (k : ℕ) : Nat.Prime (paleyPrimeSeq k) := by
  cases k with
  | zero => exact Nat.prime_five
  | succ k =>
    exact (Classical.choose_spec
      (Nat.exists_prime_gt_and_mod_eight_eq_one (paleyPrimeSeq k))).2.1

/-- `Fact` instance witnessing primality of `paleyPrimeSeq k` for `ZMod` field structure. -/
instance instFactPrimePaleyPrimeSeq (k : ℕ) : Fact (Nat.Prime (paleyPrimeSeq k)) :=
  ⟨prime_paleyPrimeSeq k⟩

/-- Every term of `paleyPrimeSeq` satisfies `paleyPrimeSeq k % 4 = 1`. -/
theorem paleyPrimeSeq_mod_four (k : ℕ) : paleyPrimeSeq k % 4 = 1 := by
  cases k with
  | zero => decide
  | succ k =>
    have h8 := (Classical.choose_spec
      (Nat.exists_prime_gt_and_mod_eight_eq_one (paleyPrimeSeq k))).2.2
    change Classical.choose (Nat.exists_prime_gt_and_mod_eight_eq_one (paleyPrimeSeq k)) % 4 = 1
    omega

/-- `paleyPrimeSeq k` tends to `∞` as `k → ∞`. -/
theorem tendsto_paleyPrimeSeq_atTop : Tendsto paleyPrimeSeq atTop atTop :=
  strictMono_paleyPrimeSeq.tendsto_atTop

/-- Canonical deterministic Paley graph sequence on `ZMod (paleyPrimeSeq k)`. -/
def paleySeqGraph (k : ℕ) : SimpleGraph (ZMod (paleyPrimeSeq k)) :=
  FiniteField.paleyGraph (ZMod (paleyPrimeSeq k))
    (by rw [ZMod.card]; exact paleyPrimeSeq_mod_four k)

/-- Defining equation of `paleySeqGraph`. -/
theorem paleySeqGraph_def (k : ℕ) :
    paleySeqGraph k = FiniteField.paleyGraph (ZMod (paleyPrimeSeq k))
      (by rw [ZMod.card]; exact paleyPrimeSeq_mod_four k) := by rfl

/-- Deterministic non-vacuity witness: `paleySeqGraph` is `(1 / 2)`-quasirandom. -/
theorem isPQuasirandomSeq_paleySeqGraph : IsPQuasirandomSeq (1 / 2) paleySeqGraph :=
  isPQuasirandomSeq_paleyGraph_zmod paleyPrimeSeq_mod_four tendsto_paleyPrimeSeq_atTop

/-- Deterministic non-vacuity witness: `paleySeqGraph` is quasirandom. -/
theorem isQuasirandomSeq_paleySeqGraph : IsQuasirandomSeq paleySeqGraph :=
  isQuasirandomSeq_paleyGraph_zmod paleyPrimeSeq_mod_four tendsto_paleyPrimeSeq_atTop

end ExamplePaley

/-! ### 2. Non-Forcing Infinite Families: Cycles, Stars, and Trees (Section 2, lines 157–158) -/

section NonForcingFamilies

/-- The infinite family of all cycle graphs `{C_ℓ : ℓ ≥ 3}` inside `FinSimpleGraph`. -/
def allCyclesFamily : Set FinSimpleGraph :=
  {F | ∃ ℓ : ℕ, 3 ≤ ℓ ∧ F = ⟨ℓ, SimpleGraph.cycleGraph ℓ⟩}

/-- Defining equation of `allCyclesFamily`. -/
theorem allCyclesFamily_def :
    allCyclesFamily = {F : FinSimpleGraph | ∃ ℓ : ℕ, 3 ≤ ℓ ∧ F = ⟨ℓ, SimpleGraph.cycleGraph ℓ⟩} :=
  by rfl

@[simp, grind =] theorem mem_allCyclesFamily_iff {F : FinSimpleGraph} :
    F ∈ allCyclesFamily ↔ ∃ ℓ : ℕ, 3 ≤ ℓ ∧ F = ⟨ℓ, SimpleGraph.cycleGraph ℓ⟩ := by rfl

/-- `allCyclesFamily` is an infinite graph family. -/
theorem infinite_allCyclesFamily : allCyclesFamily.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (⟨k + 3, SimpleGraph.cycleGraph (k + 3)⟩ : FinSimpleGraph))
    (fun a b hab ↦ by have h1 := congrArg Sigma.fst hab; dsimp only at h1; omega)
    (fun k ↦ ⟨k + 3, by omega, rfl⟩)

private lemma exists_indepSet_cliqueOnPrefix (n s : ℕ) :
    ∃ S : Finset (Fin n), (cliqueOnPrefix n s).IsIndepSet (S : Set (Fin n)) ∧
      S.card = n - min s n := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  have hcardA : #A = min s n := by
    let e : {i : Fin n // i ∈ A} ≃ Fin (min s n) :=
      { toFun := fun i ↦ ⟨i.1.val, lt_min (Finset.mem_filter.mp i.2).2 i.1.isLt⟩
        invFun := fun j ↦
          ⟨⟨j.val, lt_of_lt_of_le j.isLt (min_le_right s n)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.isLt (min_le_left s n)⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  refine ⟨Aᶜ, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro i hi _ _ _ hadj
    rw [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter] at hi
    exact hi ⟨Finset.mem_univ i, (cliqueOnPrefix_adj_iff.mp hadj).2.1⟩
  · rw [Finset.card_compl, Fintype.card_fin, hcardA]

/-- **The infinite family of all cycles is not forcing at any density `0 < p < 1`** (Section 2,
line 157): `cliqueOnPrefix (r + 1) ⌊p * (r + 1)⌋₊` has `(1 + o(1)) p ^ ℓ (r + 1) ^ ℓ` labeled
copies of `C_ℓ` for every `ℓ ≥ 3`, yet contains an independent set of size at least `(1 - p) *
(r + 1)` and therefore fails `(P3)`. -/
theorem not_isForcingAt_allCyclesFamily {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ IsForcingAt p allCyclesFamily := by
  rw [isForcingAt_iff]; intro hforce
  let n : ℕ → ℕ := fun r ↦ r + 1
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  let G : ∀ r, SimpleGraph (Fin (n r)) := fun r ↦ cliqueOnPrefix (n r) ⌊p * (n r : ℝ)⌋₊
  have hcopy : ∀ F ∈ allCyclesFamily, HasAsymptoticLabelledCopyCount p G F.2 := by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact hasAsymptoticLabelledCopyCount_cliqueOnPrefix_floor_cycleGraph hp0 hp1.le hn hℓ
  refine not_isPQuasirandomSeq_of_frequently_indepSet hp0 hp1 (sub_pos.mpr hp1) ?_
    (hforce hn G hcopy)
  refine Filter.Frequently.of_forall fun r ↦ ?_
  obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_cliqueOnPrefix (n r) ⌊p * (n r : ℝ)⌋₊
  refine ⟨S, hS_ind, ?_⟩
  rw [Fintype.card_fin]
  have hfloor_real : (⌊p * (n r : ℝ)⌋₊ : ℝ) ≤ p * (n r : ℝ) :=
    Nat.floor_le (mul_nonneg hp0.le (Nat.cast_nonneg _))
  have hfloor_le : ⌊p * (n r : ℝ)⌋₊ ≤ n r :=
    Nat.cast_le.mp (hfloor_real.trans
      (by simpa using mul_le_mul_of_nonneg_right hp1.le (Nat.cast_nonneg (n r))))
  rw [min_eq_left hfloor_le] at hS_card
  rw [hS_card, Nat.cast_sub hfloor_le]; linarith

/-- **The infinite family of all cycles is not forcing** (Section 2, line 157). -/
theorem not_isForcing_allCyclesFamily : ¬ IsForcing allCyclesFamily := fun h ↦
  not_isForcingAt_allCyclesFamily (p := 1 / 2) (by norm_num) (by norm_num)
    (isForcing_iff.mp h (1 / 2) (by norm_num) (by norm_num))

private lemma labelledCopyCount_completeBipartiteGraph_tree_step {W : Type*} [Fintype W]
    [DecidableEq W] {T : SimpleGraph W} {v u : W}
    (hvu : T.Adj v u) (hu_uniq : ∀ w : W, T.Adj v w → w = u) (N : ℕ) :
    let W' := ↥({v}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce ({v}ᶜ : Set W)
    let K := completeBipartiteGraph (Fin N) (Fin N)
    K.labelledCopyCount T' * (N - Fintype.card W') ≤ K.labelledCopyCount T ∧
      K.labelledCopyCount T ≤ K.labelledCopyCount T' * N := by
  classical
  intro W' T' K
  have hN_adj : ∀ y : Fin N ⊕ Fin N, #(Finset.univ.filter fun z ↦ K.Adj z y) = N := fun y ↦ by
    rcases y with a | b
    · have heq : (Finset.univ.filter fun z : Fin N ⊕ Fin N ↦ K.Adj z (Sum.inl a)) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z; rcases z with x | w <;> simp [K]
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have heq : (Finset.univ.filter fun z : Fin N ⊕ Fin N ↦ K.Adj z (Sum.inr b)) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext z; rcases z with x | w <;> simp [K]
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have huv_ne : u ≠ v := hvu.ne.symm
  let u' : W' := ⟨u, huv_ne⟩
  let res : SimpleGraph.Copy T K → SimpleGraph.Copy T' K :=
    fun c ↦ c.comp (SimpleGraph.Copy.induce T {v}ᶜ)
  have hfiber_card : ∀ c' : SimpleGraph.Copy T' K,
      Fintype.card {c : SimpleGraph.Copy T K // res c = c'} =
        #((Finset.univ.filter fun z ↦ K.Adj z (c' u')) \ Finset.univ.image c') := fun c' ↦ by
    set A : Finset (Fin N ⊕ Fin N) :=
      (Finset.univ.filter fun z ↦ K.Adj z (c' u')) \ Finset.univ.image c'
    let e : {c : SimpleGraph.Copy T K // res c = c'} ≃ ↥A :=
      { toFun := fun c ↦
          ⟨c.1 v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hcu : c.1 u = c' u' := congrArg (fun f : SimpleGraph.Copy T' K ↦ f u') c.2
            rw [← hcu]; exact c.1.toHom.map_rel hvu⟩,
            by
              rw [Finset.mem_image]; rintro ⟨w', -, hw'⟩
              have hcw : c.1 w'.1 = c' w' := congrArg (fun f : SimpleGraph.Copy T' K ↦ f w') c.2
              exact w'.2 (c.1.injective (hcw.trans hw'))⟩⟩
        invFun := fun x ↦
          ⟨{ toHom :=
               { toFun := fun w ↦
                   if hw : w = v then x.1 else c' ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩
                 map_rel' := fun {a b} hab ↦ by
                   have hx_adj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).2
                   by_cases ha : a = v
                   · subst ha; have hb : b = u := hu_uniq b hab; subst hb
                     simpa only [↓reduceDIte, huv_ne] using hx_adj
                   · by_cases hb : b = v
                     · subst hb; have ha' : a = u := hu_uniq a hab.symm; subst ha'
                       simpa only [huv_ne, ↓reduceDIte] using hx_adj.symm
                     · simp only [ha, hb, ↓reduceDIte]; exact c'.toHom.map_rel hab }
             injective' := fun a b hab ↦ by
               simp only [RelHom.coeFn_mk] at hab
               by_cases ha : a = v <;> by_cases hb : b = v
               · rw [ha, hb]
               · subst ha; simp only [↓reduceDIte, hb] at hab
                 exact False.elim ((Finset.mem_sdiff.mp x.2).2
                   (Finset.mem_image.mpr
                     ⟨⟨b, Set.mem_compl_singleton_iff.mpr hb⟩, Finset.mem_univ _, hab.symm⟩))
               · subst hb; simp only [ha, ↓reduceDIte] at hab
                 exact False.elim ((Finset.mem_sdiff.mp x.2).2
                   (Finset.mem_image.mpr
                     ⟨⟨a, Set.mem_compl_singleton_iff.mpr ha⟩, Finset.mem_univ _, hab⟩))
               · simp only [ha, hb, ↓reduceDIte] at hab
                 exact congrArg Subtype.val (c'.injective hab) },
           by
             ext w'
             have hw' : w'.1 ≠ v := Set.mem_compl_singleton_iff.mp w'.2
             change (if hw : w'.1 = v then x.1 else c' ⟨w'.1, Set.mem_compl_singleton_iff.mpr hw⟩) =
               c' w'
             simp [hw']⟩
        left_inv := fun c ↦ by
          ext w; by_cases hw : w = v
          · subst hw
            change (if hw : w = w then c.1 w else c' ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩) =
              c.1 w
            simp
          · have hcw : c.1 w = c' ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩ :=
              congrArg (fun f : SimpleGraph.Copy T' K ↦
                f ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩) c.2
            change (if hw' : w = v then c.1 v else c' ⟨w, Set.mem_compl_singleton_iff.mpr hw'⟩) =
              c.1 w
            simp [hw, hcw]
        right_inv := fun x ↦ by
          ext
          change (if hw : v = v then x.1 else c' ⟨v, Set.mem_compl_singleton_iff.mpr hw⟩) = x.1
          simp }
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hcntT : K.labelledCopyCount T = Fintype.card (SimpleGraph.Copy T K) := by
    rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun φ ↦ ⟨φ.1, φ.2⟩, fun c ↦ ⟨c.toHom, c.injective⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcntT' : Fintype.card (SimpleGraph.Copy T' K) = K.labelledCopyCount T' := by
    rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun c ↦ ⟨c.toHom, c.injective⟩, fun φ ↦ ⟨φ.1, φ.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : K.labelledCopyCount T =
      ∑ c' : SimpleGraph.Copy T' K,
        Fintype.card {c : SimpleGraph.Copy T K // res c = c'} := by
    rw [hcntT, ← Fintype.card_congr (Equiv.sigmaFiberEquiv res), Fintype.card_sigma]
  rw [hsum]
  constructor
  · calc K.labelledCopyCount T' * (N - Fintype.card W')
        = ∑ _c' : SimpleGraph.Copy T' K, (N - Fintype.card W') := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcntT']
      _ ≤ ∑ c' : SimpleGraph.Copy T' K,
            Fintype.card {c : SimpleGraph.Copy T K // res c = c'} := by
          refine Finset.sum_le_sum fun c' _ ↦ ?_
          rw [hfiber_card c']
          have hci : Function.Injective (⇑c') := c'.injective
          have h1 := Finset.le_card_sdiff (Finset.univ.image c')
            (Finset.univ.filter fun z ↦ K.Adj z (c' u'))
          rw [hN_adj, Finset.card_image_of_injective _ hci, Finset.card_univ] at h1
          exact h1
  · calc ∑ c' : SimpleGraph.Copy T' K,
            Fintype.card {c : SimpleGraph.Copy T K // res c = c'}
        ≤ ∑ _c' : SimpleGraph.Copy T' K, N := by
          refine Finset.sum_le_sum fun c' _ ↦ ?_
          rw [hfiber_card c']
          exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (hN_adj _)
      _ = K.labelledCopyCount T' * N := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcntT']

/-- **Finite sandwich for labeled copies of any tree in `K_{N, N}`:** for every finite tree
`T : SimpleGraph W` with `d = |V(T)| - 1` edges and every `N : ℕ`, the number of labeled copies of
`T` in `completeBipartiteGraph (Fin N) (Fin N)` lies between `2 * N * (N - d) ^ d` and
`2 * N * N ^ d`. -/
theorem labelledCopyCount_completeBipartiteGraph_isTree_bounds {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (N : ℕ) :
    2 * N * (N - (Fintype.card W - 1)) ^ (Fintype.card W - 1) ≤
        (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T ∧
      (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T ≤
        2 * N * N ^ (Fintype.card W - 1) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Fintype.card W = d + 1 := by
    have := hT.connected.nonempty
    exact ⟨Fintype.card W - 1, Nat.sub_add_cancel Fintype.card_pos |>.symm⟩
  rw [hd, Nat.add_sub_cancel]
  induction d generalizing W with
  | zero =>
    obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hd
    have hcnt : (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T = 2 * N := by
      rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount]
      let e : {φ : T →g completeBipartiteGraph (Fin N) (Fin N) // Function.Injective ⇑φ} ≃
          (Fin N ⊕ Fin N) :=
        { toFun := fun φ ↦ φ.1 w₀
          invFun := fun y ↦
            ⟨{ toFun := fun _ ↦ y
               map_rel' := fun {a b} hab ↦ by
                 rw [hw₀ a, hw₀ b] at hab; exact (T.loopless.irrefl w₀ hab).elim },
             fun a b _ ↦ (hw₀ a).trans (hw₀ b).symm⟩
          left_inv := fun φ ↦ by ext w; change φ.1 w₀ = φ.1 w; rw [hw₀ w]
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, two_mul]
    simp [hcnt]
  | succ d ih =>
    classical
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hvu, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    let W' := ↥({v}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce ({v}ᶜ : Set W)
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce {v}ᶜ⟩
    have hcardW' : Fintype.card W' = d + 1 := by
      have hc : Fintype.card W' = Fintype.card (({v} : Finset W)ᶜ : Finset W) :=
        Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr x.2)⟩
            invFun := fun x ↦ ⟨x.1, Finset.mem_singleton.not.mp (Finset.mem_compl.mp x.2)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hc, Fintype.card_coe, Finset.card_compl, Finset.card_singleton, hd]; omega
    obtain ⟨hlow', hhigh'⟩ := ih hT' hcardW'
    obtain ⟨hstep_low, hstep_high⟩ :=
      labelledCopyCount_completeBipartiteGraph_tree_step hvu (fun w hw ↦ hu_uniq w hw) N
    rw [hcardW'] at hstep_low
    refine ⟨?_, ?_⟩
    · calc 2 * N * (N - (d + 1)) ^ (d + 1)
          = (2 * N * (N - (d + 1)) ^ d) * (N - (d + 1)) := by rw [pow_succ]; ring
        _ ≤ (2 * N * (N - d) ^ d) * (N - (d + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
        _ ≤ (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T' * (N - (d + 1)) :=
            Nat.mul_le_mul_right _ hlow'
        _ ≤ (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T := hstep_low
    · calc (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T
          ≤ (completeBipartiteGraph (Fin N) (Fin N)).labelledCopyCount T' * N := hstep_high
        _ ≤ (2 * N * N ^ d) * N := Nat.mul_le_mul_right _ hhigh'
        _ = 2 * N * N ^ (d + 1) := by rw [pow_succ]; ring

/-- **Every finite tree has the `(1 / 2)`-random asymptotic copy count in `K_{m r, m r}`**
(Section 2, line 158): along any sequence `m r → ∞`, for every finite tree `T : SimpleGraph W`,
`completeBipartiteGraph (Fin (m r)) (Fin (m r))` has `(1 + o(1)) (1 / 2) ^ |E(T)| (2 * m r) ^
|V(T)|` labeled copies of `T`. -/
theorem hasAsymptoticLabelledCopyCount_completeBipartiteGraph_of_isTree {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    HasAsymptoticLabelledCopyCount (1 / 2)
      (fun r ↦ completeBipartiteGraph (Fin (m r)) (Fin (m r))) T := by
  rw [hasAsymptoticLabelledCopyCount_iff]
  have hW_pos : 1 ≤ Fintype.card W := by have := hT.connected.nonempty; exact Fintype.card_pos
  set d := Fintype.card W - 1
  have hd_card : Fintype.card W = d + 1 := by omega
  have hedge : Nat.card T.edgeSet = d := by
    have hnc := hT.ncard_edgeSet_add_one
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := W), hd_card] at hnc; omega
  rw [hedge, hd_card]
  have h2pow : (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
  have hlow_tendsto : Tendsto (fun r ↦ (1 / 2 : ℝ) ^ d * (1 - (d : ℝ) / (m r : ℝ)) ^ d)
      atTop (𝓝 ((1 / 2 : ℝ) ^ d)) := by
    have h1 : Tendsto (fun r ↦ (1 : ℝ) - (d : ℝ) / (m r : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm))
    rw [sub_zero] at h1
    simpa using (h1.pow d).const_mul ((1 / 2 : ℝ) ^ d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop d] with r hr
    have hmr_pos_nat : 0 < m r := lt_of_le_of_lt (Nat.zero_le d) hr
    have hmr_pos : (0 : ℝ) < (m r : ℝ) := Nat.cast_pos.mpr hmr_pos_nat
    have hcardV : (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) = 2 * (m r : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    have hden_pos : (0 : ℝ) < (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) := by
      rw [hcardV]; positivity
    obtain ⟨hlow_nat, _⟩ := labelledCopyCount_completeBipartiteGraph_isTree_bounds hT (m r)
    have hlow_real : ((2 * m r * (m r - d) ^ d : ℕ) : ℝ) /
          (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) ≤
        ((completeBipartiteGraph (Fin (m r)) (Fin (m r))).labelledCopyCount T : ℝ) /
          (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlow_nat) hden_pos.le
    refine le_trans (le_of_eq ?_) hlow_real
    rw [hcardV]; push_cast; rw [Nat.cast_sub hr.le, pow_succ', mul_pow]
    have hsub_eq : (1 - (d : ℝ) / (m r : ℝ)) ^ d * (m r : ℝ) ^ d = ((m r : ℝ) - (d : ℝ)) ^ d := by
      rw [← mul_pow]; congr 1; field_simp [hmr_pos.ne']
    have hprod_eq : (1 / 2 : ℝ) ^ d * (1 - (d : ℝ) / (m r : ℝ)) ^ d *
        (2 * (m r : ℝ) * ((2 : ℝ) ^ d * (m r : ℝ) ^ d)) =
        2 * (m r : ℝ) * ((m r : ℝ) - (d : ℝ)) ^ d := by
      calc (1 / 2 : ℝ) ^ d * (1 - (d : ℝ) / (m r : ℝ)) ^ d *
            (2 * (m r : ℝ) * ((2 : ℝ) ^ d * (m r : ℝ) ^ d))
          = ((1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d) * (2 * (m r : ℝ)) *
              ((1 - (d : ℝ) / (m r : ℝ)) ^ d * (m r : ℝ) ^ d) := by ring
        _ = 2 * (m r : ℝ) * ((m r : ℝ) - (d : ℝ)) ^ d := by rw [h2pow, one_mul, hsub_eq]
    have hden_ne : 2 * (m r : ℝ) * ((2 : ℝ) ^ d * (m r : ℝ) ^ d) ≠ 0 := by positivity
    exact (eq_div_iff hden_ne).mpr hprod_eq
  · filter_upwards [hm.eventually_gt_atTop 0] with r hr
    have hmr_pos : (0 : ℝ) < (m r : ℝ) := Nat.cast_pos.mpr hr
    have hcardV : (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) = 2 * (m r : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    have hden_pos : (0 : ℝ) < (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) := by
      rw [hcardV]; positivity
    obtain ⟨_, hhigh_nat⟩ := labelledCopyCount_completeBipartiteGraph_isTree_bounds hT (m r)
    have hhigh_real :
        ((completeBipartiteGraph (Fin (m r)) (Fin (m r))).labelledCopyCount T : ℝ) /
          (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) ≤
        ((2 * m r * m r ^ d : ℕ) : ℝ) /
          (Fintype.card (Fin (m r) ⊕ Fin (m r)) : ℝ) ^ (d + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhigh_nat) hden_pos.le
    refine hhigh_real.trans_eq ?_
    rw [hcardV]; push_cast; rw [pow_succ', mul_pow]
    have hden_ne : 2 * (m r : ℝ) * ((2 : ℝ) ^ d * (m r : ℝ) ^ d) ≠ 0 := by positivity
    refine (div_eq_iff hden_ne).mpr ?_
    calc 2 * (m r : ℝ) * (m r : ℝ) ^ d
        = 1 * (2 * (m r : ℝ) * (m r : ℝ) ^ d) := (one_mul _).symm
      _ = ((1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d) * (2 * (m r : ℝ) * (m r : ℝ) ^ d) := by rw [h2pow]
      _ = (1 / 2 : ℝ) ^ d * (2 * (m r : ℝ) * ((2 : ℝ) ^ d * (m r : ℝ) ^ d)) := by ring

/-- The infinite family of all stars `{K_{1, k} : k ≥ 1}` inside `FinSimpleGraph`. -/
def allStarsFamily : Set FinSimpleGraph :=
  {F | ∃ k : ℕ, 1 ≤ k ∧ F = ⟨k + 1, SimpleGraph.starGraph (0 : Fin (k + 1))⟩}

/-- Defining equation of `allStarsFamily`. -/
theorem allStarsFamily_def :
    allStarsFamily =
      {F : FinSimpleGraph |
        ∃ k : ℕ, 1 ≤ k ∧ F = ⟨k + 1, SimpleGraph.starGraph (0 : Fin (k + 1))⟩} := by rfl

@[simp, grind =] theorem mem_allStarsFamily_iff {F : FinSimpleGraph} :
    F ∈ allStarsFamily ↔
      ∃ k : ℕ, 1 ≤ k ∧ F = ⟨k + 1, SimpleGraph.starGraph (0 : Fin (k + 1))⟩ := by rfl

/-- The infinite family of all finite trees inside `FinSimpleGraph`. -/
def allTreesFamily : Set FinSimpleGraph := {F | F.2.IsTree}

/-- Defining equation of `allTreesFamily`. -/
theorem allTreesFamily_def : allTreesFamily = {F : FinSimpleGraph | F.2.IsTree} := by rfl

@[simp, grind =] theorem mem_allTreesFamily_iff {F : FinSimpleGraph} :
    F ∈ allTreesFamily ↔ F.2.IsTree := by rfl

/-- Every star in `allStarsFamily` is a tree in `allTreesFamily`. -/
theorem allStarsFamily_subset_allTreesFamily : allStarsFamily ⊆ allTreesFamily := by
  rintro _ ⟨k, -, rfl⟩; exact SimpleGraph.isTree_starGraph (0 : Fin (k + 1))

/-- `allStarsFamily` is an infinite graph family. -/
theorem infinite_allStarsFamily : allStarsFamily.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (⟨k + 2, SimpleGraph.starGraph (0 : Fin (k + 2))⟩ : FinSimpleGraph))
    (fun a b hab ↦ by have h1 := congrArg Sigma.fst hab; dsimp only at h1; omega)
    (fun k ↦ ⟨k + 1, by omega, rfl⟩)

/-- `allTreesFamily` is an infinite graph family. -/
theorem infinite_allTreesFamily : allTreesFamily.Infinite :=
  infinite_allStarsFamily.mono allStarsFamily_subset_allTreesFamily

/-- **The infinite family of all trees is not forcing at density `1 / 2`** (Section 2, line 158):
`completeBipartiteGraph (Fin (r + 1)) (Fin (r + 1))` has the `(1 / 2)`-random asymptotic copy count
for every tree, yet contains an independent set of size `r + 1 = |V| / 2`. -/
theorem not_isForcingAt_half_allTreesFamily : ¬ IsForcingAt (1 / 2) allTreesFamily := by
  rw [isForcingAt_iff_forall_fintype.{0}]; intro hforce
  let V : ℕ → Type := fun r ↦ Fin (r + 1) ⊕ Fin (r + 1)
  let G : ∀ r, SimpleGraph (V r) :=
    fun r ↦ completeBipartiteGraph (Fin (r + 1)) (Fin (r + 1))
  have hV : Tendsto (fun r ↦ Fintype.card (V r)) atTop atTop :=
    (tendsto_atTop_mono (fun r ↦ by omega : ∀ r : ℕ, r + 1 ≤ 2 * (r + 1))
      (tendsto_add_atTop_nat 1)).congr fun r ↦ by simp [V, two_mul]
  have hqr : IsPQuasirandomSeq (1 / 2) G :=
    hforce hV G fun F hF ↦
      hasAsymptoticLabelledCopyCount_completeBipartiteGraph_of_isTree hF (tendsto_add_atTop_nat 1)
  refine not_isPQuasirandomSeq_of_frequently_indepSet (p := 1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ?_ hqr
  refine Filter.Frequently.of_forall fun r ↦ ?_
  let S : Finset (V r) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨S, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ hadj
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    simp [G] at hadj
  · have hS : S.card = r + 1 := by simp [S]
    have hVc : Fintype.card (V r) = 2 * (r + 1) := by simp [V, two_mul]
    rw [hS, hVc]; push_cast; linarith

/-- **The infinite family of all trees is not forcing** (Section 2, line 158). -/
theorem not_isForcing_allTreesFamily : ¬ IsForcing allTreesFamily := fun h ↦
  not_isForcingAt_half_allTreesFamily (isForcing_iff.mp h (1 / 2) (by norm_num) (by norm_num))

/-- **The infinite family of all stars is not forcing at density `1 / 2`** (Section 2, line 158). -/
theorem not_isForcingAt_half_allStarsFamily : ¬ IsForcingAt (1 / 2) allStarsFamily := fun h ↦
  not_isForcingAt_half_allTreesFamily (h.mono allStarsFamily_subset_allTreesFamily)

/-- **The infinite family of all stars is not forcing** (Section 2, line 158). -/
theorem not_isForcing_allStarsFamily : ¬ IsForcing allStarsFamily := fun h ↦
  not_isForcing_allTreesFamily (h.mono allStarsFamily_subset_allTreesFamily)

end NonForcingFamilies

end Papers.arxiv_2101_08173
