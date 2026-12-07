module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2108_01642.RecurrenceDefs

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt

/-!
# Model Setting in $(\mathbb{Z}/2\mathbb{Z})^d$: Chromatic Recurrence vs. Density Recurrence

Section 2 of John T. Griesmer, *Separating topological recurrence from
measurable recurrence: exposition and extension of Kriz's example* (`arXiv:2108.01642v4`),
formalized under standard Lean axioms:

1. **Lovász's Kneser theorem and chromatic lower bound**:
   `Papers.arxiv_2108_01642.lovasz_kneser_chromaticNumber` via
   `SimpleGraph.chromaticNumber_kneserGraph_fin`, and
   `Papers.arxiv_2108_01642.chromaticLowerBound_kneser`.
2. **Hamming balls in $(\mathbb{Z}/2\mathbb{Z})^d$**:
   built directly on `hammingNorm`, `hammingDist`, `TauCeti.hammingBall`,
   `TauCeti.card_hammingBall`, and `TauCeti.hammingBallVolume`, with
   `Papers.arxiv_2108_01642.allOnes`,
   difference-set identity `Papers.arxiv_2108_01642.hammingBall_sub_hammingBall_zero`,
   antipodal disjointness `Papers.arxiv_2108_01642.disjoint_hammingBall_zero_allOnes_iff`, and
   cardinality specialization `Papers.arxiv_2108_01642.card_hammingBall_zero_zmodTwo`.
3. **Central binomial decay and nonrecurrence of Hamming balls**:
   `Papers.arxiv_2108_01642.tendsto_centralBinom_div_two_pow`,
   `Papers.arxiv_2108_01642.eventually_sum_choose_gt_mul_two_pow`, and
   `Papers.arxiv_2108_01642.isFinNonrecurrent_hammingBall_allOnes`.
4. **Kneser embeddings and Kříž's model theorem in $(\mathbb{Z}/2\mathbb{Z})^d$**:
   `Papers.arxiv_2108_01642.kneserGraphEmbeddingAddCayleyHammingBall`,
   `Papers.arxiv_2108_01642.isChromaticRecurrentK_hammingBall_allOnes`, and
   `Papers.arxiv_2108_01642.exists_isChromaticRecurrentK_and_isFinNonrecurrent_zmodTwo`.

## Main declarations

- **Kneser chromatic bounds**:
  `Papers.arxiv_2108_01642.lovasz_kneser_chromaticNumber`,
  `Papers.arxiv_2108_01642.chromaticLowerBound_kneser`.
- **Hamming geometry**:
  `Papers.arxiv_2108_01642.allOnes`,
  `Papers.arxiv_2108_01642.hammingBall_sub_hammingBall_zero`,
  `Papers.arxiv_2108_01642.disjoint_hammingBall_zero_allOnes_iff`,
  `Papers.arxiv_2108_01642.card_hammingBall_zero_zmodTwo`.
- **Binomial estimates & Hamming nonrecurrence**:
  `Papers.arxiv_2108_01642.tendsto_centralBinom_div_two_pow`,
  `Papers.arxiv_2108_01642.eventually_sum_choose_gt_mul_two_pow`,
  `Papers.arxiv_2108_01642.isFinNonrecurrent_hammingBall_allOnes`.
- **Model theorem**:
  `Papers.arxiv_2108_01642.kneserGraphEmbeddingAddCayleyHammingBall`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_hammingBall_allOnes`,
  `Papers.arxiv_2108_01642.exists_isChromaticRecurrentK_and_isFinNonrecurrent_zmodTwo`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- `\label{thm:KrizF2}`: `exists_isChromaticRecurrentK_and_isFinNonrecurrent_zmodTwo`.
- `\label{sec:CayleyKneser}`, `\label{thm:Lovasz}`: `lovasz_kneser_chromaticNumber`.
- `\label{cor:ChromaticLowerBound}`: `chromaticLowerBound_kneser`.
- `\label{eqn:HkHr}`: `hammingBall_sub_hammingBall_zero`.
- `\label{eqn:AntipodalH}`: `disjoint_hammingBall_zero_allOnes_iff`.
- `\label{eqn:Binom}`: `eventually_sum_choose_gt_mul_two_pow`, `card_hammingBall_zero_zmodTwo`.
- `\label{lem:HNonrecurrent}`: `isFinNonrecurrent_hammingBall_allOnes`.
- `\label{lem:HContainsKneser}`: `kneserGraphEmbeddingAddCayleyHammingBall`,
  `isChromaticRecurrentK_hammingBall_allOnes`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function
open scoped Pointwise Topology

namespace Papers.arxiv_2108_01642

/-! ### 1. Lovász's Kneser Theorem and Chromatic Lower Bound -/

section KneserChromatic

/-- **Lovász's Kneser theorem**: for `1 ≤ r` and `2 * r ≤ n`, the chromatic number of `KG(n, r)`
equals `n - 2 * r + 2`. -/
theorem lovasz_kneser_chromaticNumber {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) r).chromaticNumber = (n - 2 * r + 2 : ℕ) :=
  SimpleGraph.chromaticNumber_kneserGraph_fin hr hn

/-- If `n k → ∞` and `r k → ∞`, then the chromatic number of `KG(2 * n k + r k, n k)` tends to `⊤`
in `ℕ∞` (the auxiliary assumption `(r k)^2 / n k → 0` is unnecessary given Lovász's formula). -/
theorem chromaticLowerBound_kneser {n r : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ (SimpleGraph.kneserGraph (Fin (2 * n k + r k)) (n k)).chromaticNumber)
      Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  filter_upwards [hn.eventually_ge_atTop 1, hr.eventually_ge_atTop M] with k hnk hrk
  rw [lovasz_kneser_chromaticNumber hnk (Nat.le_add_right _ _)]
  norm_cast
  omega

end KneserChromatic

/-! ### 2. Hamming Geometry in `Fin d → ZMod 2` -/

section HammingBalls

/-- The all-ones vector `(1, ..., 1) : Fin d → ZMod 2`. -/
def allOnes (d : ℕ) : Fin d → ZMod 2 :=
  fun _ ↦ 1

/-- Unfolding lemma for `allOnes`. -/
lemma allOnes_def (d : ℕ) : allOnes d = fun _ : Fin d ↦ (1 : ZMod 2) := by
  rfl

/-- Evaluation of `allOnes`. -/
@[simp, grind =]
lemma allOnes_apply {d : ℕ} (j : Fin d) : allOnes d j = 1 := by
  rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_sub_self_eq_add {d : ℕ} (x y : Fin d → ZMod 2) :
    x - y = x + y := by
  ext j
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases zmod_two_eq_zero_or_one (x j) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (y j) with hy | hy <;>
    rw [hx, hy] <;> decide

private lemma zmod_two_neg_eq_self {d : ℕ} (x : Fin d → ZMod 2) : -x = x := by
  ext j
  rcases zmod_two_eq_zero_or_one (x j) with hx | hx <;> simp [hx]

private lemma hammingNorm_add_le {d : ℕ} (x y : Fin d → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have htri := hammingDist_triangle (-x) 0 y
  rw [hammingDist_eq_hammingNorm, neg_neg, hammingDist_zero_left] at htri
  simpa [hammingDist_zero_right, zmod_two_neg_eq_self] using htri

private lemma hammingDist_allOnes {d : ℕ} (x : Fin d → ZMod 2) :
    hammingDist (allOnes d) x = d - hammingNorm x := by
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ x j ≠ 0
  let T : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ allOnes d j ≠ x j
  have hcomp : T = Sᶜ := by
    ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not,
      allOnes_apply]
    rcases zmod_two_eq_zero_or_one (x j) with hx | hx <;> simp [hx]
  change T.card = d - S.card
  rw [hcomp, Finset.card_compl, Fintype.card_fin]

/-- Difference-set identity `H_k(0) - H_k(0) = H_{2k}(0)` in `(ℤ/2ℤ)^d`. -/
theorem hammingBall_sub_hammingBall_zero (k d : ℕ) :
    (TauCeti.hammingBall (0 : Fin d → ZMod 2) k : Set (Fin d → ZMod 2)) -
      (TauCeti.hammingBall (0 : Fin d → ZMod 2) k : Set (Fin d → ZMod 2)) =
      (TauCeti.hammingBall (0 : Fin d → ZMod 2) (2 * k) : Set (Fin d → ZMod 2)) := by
  ext z
  simp only [Set.mem_sub, Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_left]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [zmod_two_sub_self_eq_add]
    exact (hammingNorm_add_le x y).trans (by omega)
  · intro hz
    let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ z j ≠ 0
    have hScard : S.card ≤ 2 * k := hz
    let m : ℕ := min k S.card
    have hm : m ≤ S.card := min_le_right k S.card
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hm
    let x : Fin d → ZMod 2 := fun j ↦ if j ∈ A then z j else 0
    let y : Fin d → ZMod 2 := fun j ↦ if j ∈ S \ A then z j else 0
    refine ⟨x, ?_, y, ?_, ?_⟩
    · calc
        hammingNorm x ≤ A.card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hj
          by_contra hnot
          simp [hnot] at hj
        _ = m := hAcard
        _ ≤ k := min_le_left k S.card
    · calc
        hammingNorm y ≤ (S \ A).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hj
          by_contra hnot
          simp [hnot] at hj
        _ = S.card - A.card := Finset.card_sdiff_of_subset hAS
        _ ≤ k := by omega
    · ext j
      rw [Pi.sub_apply]
      by_cases hjS : j ∈ S
      · by_cases hjA : j ∈ A
        · simp [x, y, hjA]
        · have hjSA : j ∈ S \ A := Finset.mem_sdiff.mpr ⟨hjS, hjA⟩
          simp only [x, y, hjA, hjSA, ↓reduceIte, zero_sub]
          rcases zmod_two_eq_zero_or_one (z j) with hz0 | hz1
          · simp [hz0]
          · rw [hz1]; decide
      · have hjA : j ∉ A := fun h ↦ hjS (hAS h)
        have hz0 : z j = 0 := by
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [x, y, hjA, hz0]

/-- Antipodal Hamming balls `H_k(0)` and `H_r(1)` in `(ℤ/2ℤ)^d` are disjoint iff `k + r < d`. -/
theorem disjoint_hammingBall_zero_allOnes_iff (k r d : ℕ) :
    Disjoint (TauCeti.hammingBall (0 : Fin d → ZMod 2) k : Set (Fin d → ZMod 2))
      (TauCeti.hammingBall (allOnes d) r : Set (Fin d → ZMod 2)) ↔ k + r < d := by
  rw [Set.disjoint_left]
  simp only [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_left, hammingDist_allOnes]
  constructor
  · intro hdisj
    by_contra! hle
    let m : ℕ := min k d
    have hm : m ≤ (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact min_le_right k d
    obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq hm
    let x : Fin d → ZMod 2 := fun j ↦ if j ∈ A then 1 else 0
    have hwx : hammingNorm x = m := by
      have hfilt : (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0) = A := by
        ext j
        simp [x]
      change (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).card = m
      rw [hfilt, hAcard]
    have h1 : hammingNorm x ≤ k := hwx ▸ min_le_left k d
    have h2 : d - hammingNorm x ≤ r := by rw [hwx]; omega
    exact hdisj h1 h2
  · intro hlt x hx1 hx2
    omega

/-- Exact cardinality of the Hamming ball `H_k(0)` in `(ℤ/2ℤ)^d`, specialized from
`TauCeti.card_hammingBall` and `TauCeti.hammingBallVolume`. -/
theorem card_hammingBall_zero_zmodTwo (k d : ℕ) :
    (TauCeti.hammingBall (0 : Fin d → ZMod 2) k).card =
      ∑ j ∈ Finset.range (k + 1), d.choose j := by
  rw [TauCeti.card_hammingBall, TauCeti.hammingBallVolume_def, ZMod.card, Fintype.card_fin]
  simp

end HammingBalls

/-! ### 3. Binomial Tail Estimate and Nonrecurrence of `H_k(1)` -/

section BinomialAndNonrecurrence

private lemma choose_two_mul_sq_le_inv_two_mul_add_one (m : ℕ) :
    (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      have hnat := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom_eq_two_mul_choose] at hnat
      have hcast : ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          (2 * (2 * (m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      field_simp [hm1]
      linarith
    have hstep : (((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) ^ 2 =
        ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 *
          (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [hrec, pow_succ]
      field_simp [hm1, h4m]
      ring
    rw [hstep]
    have hsq_nonneg : 0 ≤ ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left ih hsq_nonneg).trans ?_
    have hpos1 : 0 < 2 * (m : ℝ) + 1 := by positivity
    have hpos2 : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hpos3 : 0 < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hpos3]
    push_cast
    nlinarith

private lemma central_choose_div_two_pow_le_choose_even (d : ℕ) :
    (d.choose (d / 2) : ℝ) / (2 : ℝ) ^ d ≤
      ((2 * (d / 2)).choose (d / 2) : ℝ) / (4 : ℝ) ^ (d / 2) := by
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := Nat.mul_div_cancel_left m zero_lt_two
    rw [hdiv]
    have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [pow_mul]
      norm_num
    rw [hpow]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hnat : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by
      rcases m with _ | m
      · norm_num
      · have h1 : (2 * (m + 1) + 1).choose (m + 1) =
            (2 * (m + 1)).choose m + (2 * (m + 1)).choose (m + 1) :=
          Nat.choose_succ_succ (2 * (m + 1)) m
        have h2 : (2 * (m + 1)).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
          have := Nat.choose_le_middle m (2 * (m + 1))
          rwa [Nat.mul_div_cancel_left (m + 1) zero_lt_two] at this
        omega
    have hreal : ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_add, pow_one, pow_mul]
      norm_num
      ring
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4m : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    nlinarith

/-- The central binomial probability `d.choose (d / 2) / 2 ^ d` tends to `0` as `d → ∞`. -/
theorem tendsto_centralBinom_div_two_pow :
    Filter.Tendsto (fun d : ℕ ↦ ((d.choose (d / 2) : ℝ) / (2 : ℝ) ^ d)) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / (2 * ((d / 2 : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun d : ℕ ↦ d / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun d hd ↦ by omega⟩
    have hlin : Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1)) Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.atTop_add ?_ tendsto_const_nhds
      exact Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop hlin).comp hhalf
  have hsqrt : Filter.Tendsto
      (fun d : ℕ ↦ Real.sqrt ((1 : ℝ) / (2 * ((d / 2 : ℕ) : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (Real.sqrt ∘ fun d : ℕ ↦ (1 : ℝ) / (2 * ((d / 2 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · refine Filter.Eventually.of_forall fun d ↦ by positivity
  · refine Filter.Eventually.of_forall fun d ↦ ?_
    calc
      (d.choose (d / 2) : ℝ) / (2 : ℝ) ^ d
          ≤ ((2 * (d / 2)).choose (d / 2) : ℝ) / (4 : ℝ) ^ (d / 2) :=
            central_choose_div_two_pow_le_choose_even d
      _ ≤ Real.sqrt (1 / (2 * ((d / 2 : ℕ) : ℝ) + 1)) :=
            Real.le_sqrt_of_sq_le (choose_two_mul_sq_le_inv_two_mul_add_one (d / 2))

private lemma two_pow_le_two_mul_lower_tail_add_middle {d k : ℕ} (hd : 2 * k + 2 ≤ d) :
    2 ^ d ≤ 2 * (∑ j ∈ Finset.range (d / 2 - k + 1), d.choose j) +
      (2 * k + 1) * d.choose (d / 2) := by
  set M : ℕ := d / 2 - k
  have hM_bound : 2 * M ≤ d := by dsimp [M]; omega
  have hsum_all : ∑ j ∈ Finset.range (d + 1), d.choose j = 2 ^ d := Nat.sum_range_choose d
  have hupper : ∑ j ∈ Finset.Ico (d - M) (d + 1), d.choose j =
      ∑ j ∈ Finset.range (M + 1), d.choose j := by
    refine Finset.sum_bij (fun j _ ↦ d - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨d - j, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ d)).symm
  have hmid : ∑ j ∈ Finset.Ico (M + 1) (d - M), d.choose j ≤
      (2 * k + 1) * d.choose (d / 2) := by
    calc
      ∑ j ∈ Finset.Ico (M + 1) (d - M), d.choose j
          ≤ ∑ _j ∈ Finset.Ico (M + 1) (d - M), d.choose (d / 2) :=
            Finset.sum_le_sum fun j _ ↦ Nat.choose_le_middle j d
      _ = (Finset.Ico (M + 1) (d - M)).card * d.choose (d / 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * k + 1) * d.choose (d / 2) := by
            rw [Nat.card_Ico]
            exact Nat.mul_le_mul_right _ (by dsimp [M]; omega)
  have hdisj_or : M + 1 ≤ d - M ∨ d - M = M := by omega
  rcases hdisj_or with hle | heq
  · have hpart : Finset.range (d + 1) =
        Finset.range (M + 1) ∪ Finset.Ico (M + 1) (d - M) ∪ Finset.Ico (d - M) (d + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) (d - M)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    have hdisj2 : Disjoint (Finset.range (M + 1) ∪ Finset.Ico (M + 1) (d - M))
        (Finset.Ico (d - M) (d + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [← hsum_all, hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hupper]
    omega
  · have hpart : Finset.range (d + 1) = Finset.range (M + 1) ∪ Finset.Ico (M + 1) (d + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) (d + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    have hsub : Finset.Ico (M + 1) (d + 1) ⊆ Finset.Ico (d - M) (d + 1) := by
      intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    have hle2 : ∑ j ∈ Finset.Ico (M + 1) (d + 1), d.choose j ≤
        ∑ j ∈ Finset.Ico (d - M) (d + 1), d.choose j :=
      Finset.sum_le_sum_of_subset hsub
    rw [← hsum_all, hpart, Finset.sum_union hdisj]
    rw [hupper] at hle2
    omega

/-- Lower-tail binomial sum bound: for `k : ℕ` and `δ < 1 / 2`, eventually in `d`,
`δ * 2 ^ d < ∑ j ∈ range (d / 2 - k + 1), (d.choose j : ℝ)`. -/
theorem eventually_sum_choose_gt_mul_two_pow (k : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∀ᶠ d in Filter.atTop,
      δ * (2 : ℝ) ^ d < ∑ j ∈ Finset.range (d / 2 - k + 1), (d.choose j : ℝ) := by
  have hdiff_pos : 0 < 1 / 2 - δ := sub_pos.mpr hδ
  have hcoeff_pos : 0 < (1 / 2 - δ) / ((k : ℝ) + 1) := by positivity
  have htend := (tendsto_centralBinom_div_two_pow.eventually
    (gt_mem_nhds hcoeff_pos)).and (Filter.eventually_ge_atTop (2 * k + 2))
  refine htend.mono fun d ⟨hbound, hd⟩ ↦ ?_
  have hle_split : (2 : ℝ) ^ d ≤
      2 * (∑ j ∈ Finset.range (d / 2 - k + 1), (d.choose j : ℝ)) +
        (2 * (k : ℝ) + 1) * (d.choose (d / 2) : ℝ) := by
    exact_mod_cast two_pow_le_two_mul_lower_tail_add_middle hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hchoose_lt : (k + 1 : ℝ) * (d.choose (d / 2) : ℝ) < (1 / 2 - δ) * (2 : ℝ) ^ d := by
    rw [div_lt_iff₀ h2d_pos] at hbound
    calc
      (k + 1 : ℝ) * (d.choose (d / 2) : ℝ)
          < (k + 1 : ℝ) * (((1 / 2 - δ) / ((k : ℝ) + 1)) * (2 : ℝ) ^ d) := by
            gcongr
      _ = (1 / 2 - δ) * (2 : ℝ) ^ d := by
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1]
  have hchoose_nonneg : (0 : ℝ) ≤ (d.choose (d / 2) : ℝ) := Nat.cast_nonneg _
  linarith

/-- For any `k : ℕ` and `δ < 1 / 2`, for all sufficiently large `d`, the Hamming ball `H_k(1)` in
`(ℤ/2ℤ)^d` is `δ`-nonrecurrent. -/
theorem isFinNonrecurrent_hammingBall_allOnes (k : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∀ᶠ d in Filter.atTop,
      IsFinNonrecurrent δ (TauCeti.hammingBall (allOnes d) k : Set (Fin d → ZMod 2)) := by
  filter_upwards [eventually_sum_choose_gt_mul_two_pow (k + 1) hδ,
    Filter.eventually_ge_atTop (2 * (k + 1))] with d hbinom hd
  rw [isFinNonrecurrent_def]
  refine ⟨TauCeti.hammingBall (0 : Fin d → ZMod 2) (d / 2 - (k + 1)), ?_, ?_⟩
  · rw [card_hammingBall_zero_zmodTwo]
    have hcard : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
      simp [ZMod.card]
    rw [hcard]
    exact_mod_cast hbinom
  · rw [hammingBall_sub_hammingBall_zero, disjoint_hammingBall_zero_allOnes_iff]
    omega

end BinomialAndNonrecurrence

/-! ### 4. Kneser Subgraphs and Kříž's Model Theorem in `(ℤ/2ℤ)^d` -/

section KrizModelTheorem

/-- For `2 * k ≤ d`, the Kneser graph `KG(d, ⌊d/2⌋ - k)` embeds as an induced subgraph into
`SimpleGraph.addCayley (TauCeti.hammingBall (allOnes d) (2 * k + 1))` on `(ℤ/2ℤ)^d`. -/
def kneserGraphEmbeddingAddCayleyHammingBall {k d : ℕ} (hkd : 2 * k ≤ d) :
    SimpleGraph.kneserGraph (Fin d) (d / 2 - k) ↪g
      SimpleGraph.addCayley
        (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)) where
  toFun C := fun j ↦ if j ∈ C.1 then 1 else 0
  inj' C₁ C₂ h := by
    refine Subtype.ext ?_
    ext j
    have hj := congrFun h j
    by_cases h1 : j ∈ C₁.1 <;> by_cases h2 : j ∈ C₂.1 <;> simp [h1, h2] at hj ⊢
  map_rel_iff' {C₁ C₂} := by
    let x₁ : Fin d → ZMod 2 := fun j ↦ if j ∈ C₁.1 then 1 else 0
    let x₂ : Fin d → ZMod 2 := fun j ↦ if j ∈ C₂.1 then 1 else 0
    change (SimpleGraph.addCayley
        (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2))).Adj x₁ x₂ ↔
      (SimpleGraph.kneserGraph (Fin d) (d / 2 - k)).Adj C₁ C₂
    have hsub : ∀ j : Fin d,
        (x₁ - x₂) j ≠ 0 ↔ (j ∈ C₁.1 ∧ j ∉ C₂.1) ∨ (j ∈ C₂.1 ∧ j ∉ C₁.1) := by
      intro j
      simp only [Pi.sub_apply]
      by_cases h1 : j ∈ C₁.1 <;> by_cases h2 : j ∈ C₂.1 <;> simp [x₁, x₂, h1, h2]
    have hsymm : (Finset.univ.filter fun j : Fin d ↦ (x₁ - x₂) j ≠ 0) = symmDiff C₁.1 C₂.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub j, Finset.mem_symmDiff]
    have hw_sub : hammingNorm (x₁ - x₂) = (symmDiff C₁.1 C₂.1).card := by
      change (Finset.univ.filter fun j : Fin d ↦ (x₁ - x₂) j ≠ 0).card = _
      rw [hsymm]
    have hcard_symm :
        (symmDiff C₁.1 C₂.1).card = C₁.1.card + C₂.1.card - 2 * (C₁.1 ∩ C₂.1).card := by
      have h1 : symmDiff C₁.1 C₂.1 = (C₁.1 \ C₂.1) ∪ (C₂.1 \ C₁.1) := rfl
      have hdisj : Disjoint (C₁.1 \ C₂.1) (C₂.1 \ C₁.1) :=
        disjoint_sdiff_self_right.mono_left sdiff_subset
      have hs1 : (C₁.1 \ C₂.1).card + (C₁.1 ∩ C₂.1).card = C₁.1.card :=
        Finset.card_sdiff_add_card_inter C₁.1 C₂.1
      have hs2 : (C₂.1 \ C₁.1).card + (C₂.1 ∩ C₁.1).card = C₂.1.card :=
        Finset.card_sdiff_add_card_inter C₂.1 C₁.1
      rw [h1, Finset.card_union_of_disjoint hdisj, Finset.inter_comm C₂.1 C₁.1] at *
      omega
    have hneg_eq : x₂ - x₁ = x₁ - x₂ := by
      rw [zmod_two_sub_self_eq_add, zmod_two_sub_self_eq_add, add_comm]
    have hball_iff :
        x₁ - x₂ ∈ (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)) ↔
          Disjoint C₁.1 C₂.1 := by
      rw [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_allOnes, hw_sub, hcard_symm,
        C₁.2, C₂.2, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hinter : (C₁.1 ∩ C₂.1).card ≤ d / 2 - k := by
        have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C₁.1) (s₂ := C₂.1))
        omega
      omega
    have hne_iff : x₁ ≠ x₂ ↔ C₁ ≠ C₂ := by
      constructor
      · intro hne heq
        exact hne (by subst heq; rfl)
      · intro hne heq
        apply hne
        refine Subtype.ext ?_
        ext j
        have hj := congrFun heq j
        by_cases h1 : j ∈ C₁.1 <;> by_cases h2 : j ∈ C₂.1 <;> simp [x₁, x₂, h1, h2] at hj ⊢
    rw [SimpleGraph.addCayley_adj, SimpleGraph.kneserGraph_adj, neg_add_eq_sub, neg_add_eq_sub,
      hneg_eq, or_self, hne_iff, hball_iff]

/-- For `2 * k ≤ d`, the Hamming ball `TauCeti.hammingBall (allOnes d) (2 * k + 1)` is
`2 * k`-chromatically recurrent in `(ℤ/2ℤ)^d`. -/
theorem isChromaticRecurrentK_hammingBall_allOnes {k d : ℕ} (hkd : 2 * k ≤ d) :
    IsChromaticRecurrentK (2 * k)
      (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)) := by
  by_cases hle : d ≤ 2 * k + 1
  · apply isChromaticRecurrentK_of_zero_mem
    rw [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_allOnes, hammingNorm_zero,
      Nat.sub_zero]
    exact hle
  · have h0 : (0 : Fin d → ZMod 2) ∉
        (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)) := by
      rw [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_allOnes, hammingNorm_zero,
        Nat.sub_zero]
      omega
    rw [isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley h0]
    have hkr : 1 ≤ d / 2 - k := by omega
    have hkn_le : (SimpleGraph.kneserGraph (Fin d) (d / 2 - k)).chromaticNumber ≤
        (SimpleGraph.addCayley
          (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2))).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom
        (kneserGraphEmbeddingAddCayleyHammingBall hkd).toHom
    have hlov := lovasz_kneser_chromaticNumber hkr (by omega : 2 * (d / 2 - k) ≤ d)
    have hlt : ((2 * k : ℕ) : ℕ∞) < (d - 2 * (d / 2 - k) + 2 : ℕ) := by
      norm_cast
      omega
    rw [← hlov] at hlt
    exact lt_of_lt_of_le hlt hkn_le

/-- Model theorem in `(ℤ/2ℤ)^d`: for every `δ < 1 / 2` and `k : ℕ`, for all sufficiently large `d`,
there exists `S ⊆ (ℤ/2ℤ)^d` that is both `k`-chromatically recurrent and `δ`-nonrecurrent. -/
theorem exists_isChromaticRecurrentK_and_isFinNonrecurrent_zmodTwo {δ : ℝ} (hδ : δ < 1 / 2)
    (k : ℕ) :
    ∀ᶠ d in Filter.atTop, ∃ S : Set (Fin d → ZMod 2),
      IsChromaticRecurrentK k S ∧ IsFinNonrecurrent δ S := by
  filter_upwards [isFinNonrecurrent_hammingBall_allOnes (2 * k + 1) hδ,
    Filter.eventually_ge_atTop (2 * k)] with d hnonrec hd
  refine ⟨(TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)), ?_, hnonrec⟩
  exact (isChromaticRecurrentK_hammingBall_allOnes hd).anti_k (by omega)

end KrizModelTheorem

end Papers.arxiv_2108_01642
