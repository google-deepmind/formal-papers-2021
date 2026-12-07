module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seong-Joon Park, Yongwoo Lee, Jong-Seon No,
   "Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy
   Algorithm", arXiv:2103.03540 (v3), https://arxiv.org/abs/2103.03540, DOI:
   https://doi.org/10.23919/JCN.2022.000008. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03540.GreedyMapping
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Polynomials and Uniform Probability Space Bridge (Equations (2)–(4))

This module formalizes the 6-tuple and prefix GC-count distributions and proves the exact
probabilistic identities of Section III-C of Seong-Joon Park, Yongwoo Lee, and Jong-Seon No,
*"Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy Algorithm"*
(`arXiv:2103.03540v3`), connecting the generating polynomials of Equations (2)–(4) to canonical
uniform probability measures:

1. **Exact 6-tuple and prefix GC-count distributions (lines 853–895)**:
   - Exact frequencies `sixTupleGCCountFreq` ($16, 148, 487, 724, 505, 152, 16$ over $2048$) and
     generating polynomial `sixTupleGCPolynomial` $= \sum_{l=0}^6 p_l x^l \in \mathbb{Q}[x]$.
   - Exact prefix GC-count distribution `prefixGCCountFreq r` and `prefixGCPolynomial r` for the
     first $r < 6$ nucleotides of a uniformly random 11-bit block.
   - Strand distribution polynomials `strandGCDistPoly` and `exactStrandGCDistPoly`, single- and
     multi-iteration probabilities `singleIterGCBalanceProb`, `multiIterGCBalanceProb`,
     `exactSingleIterGCBalanceProb`, `exactMultiIterGCBalanceProb`,
     `centeredSingleIterGCBalanceProb`, and `centeredMultiIterGCBalanceProb`.
2. **Probabilistic bridge on canonical uniform probability spaces (Equations (2)–(4))**:
   - Using `MeasureTheory.Measure.uniformOfFinset` and `TauCeti.Probability.pgf`, we prove:
     - `pgf_strandGCCount`: the probability generating function of total GC count $Y$ of $k$
       independent uniform 11-bit blocks equals $(\sum_{l=0}^6 p_l t^l)^k$.
     - `prob_strandGCCount_eq_coeff`: $P[Y = j] = [x^j](\sum_{l=0}^6 p_l x^l)^k$ (Equation (3)).
     - `prob_isGCBalanced_blocks11_eq`: for $n = 6k > 0$,
       $P(0.5 - \alpha \le r_{GC} \le 0.5 + \alpha) = p(\alpha, 6k)$ (Equation (4)).
     - `prob_strandPrefix_gcCount_eq_coeff` & `prob_isGCBalanced_strandPrefix_eq`: exact GC-count
       and $\alpha$-GC-balance probabilities for an exact length-$n$ prefix ($n = 6q + r$).
     - `prob_exists_multiTrial_eq`: over $I$ independent uniform trials,
       $P(\exists t \in \mathrm{Fin}\,I,\, E(\omega_t)) = 1 - (1 - P(E))^I$ (Equation (2)).

## Main declarations

- `Papers.arxiv_2103_03540.sixTupleGCCountFreq`, `Papers.arxiv_2103_03540.sixTupleGCProb`,
  `Papers.arxiv_2103_03540.sixTupleGCPolynomial`, `Papers.arxiv_2103_03540.strandGCDistPoly`,
  `Papers.arxiv_2103_03540.strandGCProbCoeff`,
  `Papers.arxiv_2103_03540.singleIterGCBalanceProb`,
  `Papers.arxiv_2103_03540.multiIterGCBalanceProb`,
  `Papers.arxiv_2103_03540.exactStrandGCDistPoly`,
  `Papers.arxiv_2103_03540.exactSingleIterGCBalanceProb`,
  `Papers.arxiv_2103_03540.centeredSingleIterGCBalanceProb`,
  `Papers.arxiv_2103_03540.centeredMultiIterGCBalanceProb`,
  `Papers.arxiv_2103_03540.exactSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd`,
  `Papers.arxiv_2103_03540.centeredSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd`
- `Papers.arxiv_2103_03540.uniformBlock11Measure`,
  `Papers.arxiv_2103_03540.encodeBlocks11`,
  `Papers.arxiv_2103_03540.strandGCCount`,
  `Papers.arxiv_2103_03540.strandPrefix`,
  `Papers.arxiv_2103_03540.pgf_strandGCCount`,
  `Papers.arxiv_2103_03540.prob_strandGCCount_eq_coeff`,
  `Papers.arxiv_2103_03540.prob_isGCBalanced_blocks11_eq`,
  `Papers.arxiv_2103_03540.prob_strandPrefix_gcCount_eq_coeff`,
  `Papers.arxiv_2103_03540.prob_isGCBalanced_strandPrefix_eq`,
  `Papers.arxiv_2103_03540.prob_exists_multiTrial_eq`

## Source correspondence

- `arXiv:2103.03540v3`, Section III-C (`main.tex:824–895`), Equations (2)–(4)
  (`main.tex:853–867`, `main.tex:893–895`) — `sixTupleGCCountFreq`,
  `sixTupleGCProb`, `sixTupleGCPolynomial`, `strandGCDistPoly`, `strandGCProbCoeff`,
  `singleIterGCBalanceProb`, `multiIterGCBalanceProb`, `uniformBlock11Measure`,
  `pgf_strandGCCount`, `prob_strandGCCount_eq_coeff`, `prob_isGCBalanced_blocks11_eq`,
  `prob_strandPrefix_gcCount_eq_coeff`, `prob_isGCBalanced_strandPrefix_eq`,
  `prob_exists_multiTrial_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Section III-C: Exact 6-Tuple & Prefix GC-Count Distributions -/

/-- Number of 11-bit blocks $v \in \{0, \dots, 2047\}$ whose 6-nt image `block11ToDNA6 v` has
exactly `l` GC bases ($C$ or $G$). -/
@[expose] def sixTupleGCCountFreq (l : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin 2048 ↦ tupleGCCount (block11ToDNA6 v) = l).card

lemma sixTupleGCCountFreq_def (l : ℕ) :
    sixTupleGCCountFreq l =
      (Finset.univ.filter fun v : Fin 2048 ↦ tupleGCCount (block11ToDNA6 v) = l).card := by rfl

/-- The GC count of a 6-nt block `block11ToDNA6 v` equals the sum of the GC counts of the two 3-nt
blocks associated with `(block11ToSymbolPair v).1` and `(block11ToSymbolPair v).2`. -/
lemma tupleGCCount_block11ToDNA6 (v : Fin 2048) :
    tupleGCCount (block11ToDNA6 v) =
      tupleGCCount (greedyDNAMap (block11ToSymbolPair v).1) +
        tupleGCCount (greedyDNAMap (block11ToSymbolPair v).2) := by
  rw [tupleGCCount_def, listOfFn_block11ToDNA6, gcCount_append, ← tupleGCCount_def,
    ← tupleGCCount_def]

private lemma sixTupleGCCountFreq_eq_sum_symbol48 (l : ℕ) :
    sixTupleGCCountFreq l =
      ∑ q : Symbol48,
        (Finset.univ.filter fun r : Symbol48 ↦
          48 * q.val + r.val < 2048 ∧
            tupleGCCount (greedyDNAMap q) + tupleGCCount (greedyDNAMap r) = l).card := by
  rw [sixTupleGCCountFreq_def]
  let P : Symbol48 → Symbol48 → Prop := fun q r ↦
    48 * q.val + r.val < 2048 ∧
      tupleGCCount (greedyDNAMap q) + tupleGCCount (greedyDNAMap r) = l
  have hbij :
      (Finset.univ.filter fun v : Fin 2048 ↦ tupleGCCount (block11ToDNA6 v) = l).card =
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Symbol48 × Symbol48 ↦ P p.1 p.2).card := by
    refine Finset.card_bij (fun v _ ↦ block11ToSymbolPair v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P]
      rw [block11ToSymbolPair_reconstruct, ← tupleGCCount_block11ToDNA6]
      exact ⟨v.isLt, hv⟩
    · intro u _ v _ h
      exact block11ToSymbolPair_injective h
    · rintro ⟨q, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P] at hp
      let v : Fin 2048 := ⟨48 * q.val + r.val, hp.1⟩
      have hv_pair : block11ToSymbolPair v = (q, r) := by
        have hq : (48 * q.val + r.val) / 48 = q.val := by have := r.isLt; omega
        have hr : (48 * q.val + r.val) % 48 = r.val := by have := r.isLt; omega
        rw [block11ToSymbolPair_def]
        ext <;> simp [v, hq, hr]
      refine ⟨v, ?_, hv_pair⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [tupleGCCount_block11ToDNA6, hv_pair]
      exact hp.2
  rw [hbij]
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- Probability $p_l = \mathrm{sixTupleGCCountFreq}(l) / 2048$ that a uniformly random 11-bit block
maps to a 6-nt tuple with `l` GC bases. -/
def sixTupleGCProb (l : ℕ) : ℚ :=
  (sixTupleGCCountFreq l : ℚ) / 2048

lemma sixTupleGCProb_def (l : ℕ) :
    sixTupleGCProb l = (sixTupleGCCountFreq l : ℚ) / 2048 := by rfl

lemma sixTupleGCCountFreq_nonneg (l : ℕ) : 0 ≤ sixTupleGCProb l := by
  unfold sixTupleGCProb
  positivity

@[simp, grind =] theorem sixTupleGCCountFreq_zero : sixTupleGCCountFreq 0 = 16 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_one : sixTupleGCCountFreq 1 = 148 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_two : sixTupleGCCountFreq 2 = 487 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_three : sixTupleGCCountFreq 3 = 724 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_four : sixTupleGCCountFreq 4 = 505 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_five : sixTupleGCCountFreq 5 = 152 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

@[simp, grind =] theorem sixTupleGCCountFreq_six : sixTupleGCCountFreq 6 = 16 := by
  rw [sixTupleGCCountFreq_eq_sum_symbol48]; decide

/-- The seven 6-tuple GC-count frequencies for $0 \le l \le 6$ sum to $2048 = 2^{11}$. -/
theorem sum_sixTupleGCCountFreq :
    ∑ l ∈ Finset.range 7, sixTupleGCCountFreq l = 2048 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    sixTupleGCCountFreq_zero, sixTupleGCCountFreq_one, sixTupleGCCountFreq_two,
    sixTupleGCCountFreq_three, sixTupleGCCountFreq_four, sixTupleGCCountFreq_five,
    sixTupleGCCountFreq_six]

private lemma finset_sum_div_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (d : ℚ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

/-- The seven 6-tuple GC-count probabilities $p_0, \dots, p_6$ sum to $1$. -/
theorem sum_sixTupleGCProb :
    ∑ l ∈ Finset.range 7, sixTupleGCProb l = 1 := by
  simp only [sixTupleGCProb, finset_sum_div_rat]
  have hsum : (∑ l ∈ Finset.range 7, (sixTupleGCCountFreq l : ℚ)) = 2048 := by
    exact_mod_cast sum_sixTupleGCCountFreq
  rw [hsum]
  norm_num

/-- Generating polynomial $\sum_{l=0}^6 p_l x^l \in \mathbb{Q}[x]$ of the 6-tuple GC base count
$\mathbf{X}_q$ (Equation (3), lines 858–860 and 894–895). -/
noncomputable def sixTupleGCPolynomial : Polynomial ℚ :=
  ∑ l ∈ Finset.range 7, Polynomial.C (sixTupleGCProb l) * Polynomial.X ^ l

lemma sixTupleGCPolynomial_def :
    sixTupleGCPolynomial =
      ∑ l ∈ Finset.range 7, Polynomial.C (sixTupleGCProb l) * Polynomial.X ^ l := by rfl

/-- Generating polynomial $(\sum_{l=0}^6 p_l x^l)^{n/6} = \sum_{j=0}^n a_j x^j$ of the total GC
base count across $n / 6$ independent 6-nt blocks in a length-$n$ DNA strand (Equation (3)). -/
noncomputable def strandGCDistPoly (n : ℕ) : Polynomial ℚ :=
  sixTupleGCPolynomial ^ (n / 6)

lemma strandGCDistPoly_def (n : ℕ) :
    strandGCDistPoly n = sixTupleGCPolynomial ^ (n / 6) := by rfl

/-- Coefficient $a_j = [x^j](\sum_{l=0}^6 p_l x^l)^{n/6}$ representing the probability that the
total number of GC bases across $n / 6$ independent 6-nt blocks equals $j$ (Equation (3)). -/
noncomputable def strandGCProbCoeff (n j : ℕ) : ℚ :=
  (strandGCDistPoly n).coeff j

lemma strandGCProbCoeff_def (n j : ℕ) :
    strandGCProbCoeff n j = (strandGCDistPoly n).coeff j := by rfl

/-- Single-iteration GC-balance probability
$p(\alpha, n) = \sum_{(1/2 - \alpha) n \le j \le (1/2 + \alpha) n} a_j$ (Equation (4)). -/
noncomputable def singleIterGCBalanceProb (α : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (n + 1)).filter
    (fun j : ℕ ↦ (1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)),
    strandGCProbCoeff n j

lemma singleIterGCBalanceProb_def (α : ℚ) (n : ℕ) :
    singleIterGCBalanceProb α n =
      ∑ j ∈ (Finset.range (n + 1)).filter
        (fun j : ℕ ↦ (1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)),
        strandGCProbCoeff n j := by rfl

/-- Cumulative $I$-iteration GC-balance success probability
$p_{GC}(\alpha, n, I) = 1 - (1 - p(\alpha, n))^I$ (Equation (2)). -/
noncomputable def multiIterGCBalanceProb (α : ℚ) (n I : ℕ) : ℚ :=
  1 - (1 - singleIterGCBalanceProb α n) ^ I

lemma multiIterGCBalanceProb_def (α : ℚ) (n I : ℕ) :
    multiIterGCBalanceProb α n I = 1 - (1 - singleIterGCBalanceProb α n) ^ I := by rfl

/-- GC count of the first `r` nucleotides of a 6-nt block `block11ToDNA6 v`. -/
def prefixGCCount (r : ℕ) (v : Fin 2048) : ℕ :=
  gcCount ((List.ofFn (block11ToDNA6 v)).take r)

lemma prefixGCCount_def (r : ℕ) (v : Fin 2048) :
    prefixGCCount r v = gcCount ((List.ofFn (block11ToDNA6 v)).take r) := by rfl

/-- Exact frequency of 11-bit blocks `v : Fin 2048` whose first `r` nucleotides contain `l` GC
bases. -/
def prefixGCCountFreq (r l : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin 2048 ↦ prefixGCCount r v = l).card

lemma prefixGCCountFreq_def (r l : ℕ) :
    prefixGCCountFreq r l =
      (Finset.univ.filter fun v : Fin 2048 ↦ prefixGCCount r v = l).card := by rfl

/-- Generating polynomial of the GC count in the first `r` nucleotides of a uniform 11-bit block. -/
noncomputable def prefixGCPolynomial (r : ℕ) : Polynomial ℚ :=
  ∑ l ∈ Finset.range (r + 1), Polynomial.C ((prefixGCCountFreq r l : ℚ) / 2048) * Polynomial.X ^ l

lemma prefixGCPolynomial_def (r : ℕ) :
    prefixGCPolynomial r =
      ∑ l ∈ Finset.range (r + 1),
        Polynomial.C ((prefixGCCountFreq r l : ℚ) / 2048) * Polynomial.X ^ l := by rfl

/-- Exact length-$n$ GC-count generating polynomial
$(\sum_{l=0}^6 p_l x^l)^{\lfloor n/6 \rfloor} \cdot P_{n \bmod 6}(x)$ for a length-$n$ strand
formed by taking the first $n$ nucleotides of $\lfloor n/6 \rfloor + 1$ independent uniform 11-bit
blocks. -/
noncomputable def exactStrandGCDistPoly (n : ℕ) : Polynomial ℚ :=
  sixTupleGCPolynomial ^ (n / 6) * prefixGCPolynomial (n % 6)

lemma exactStrandGCDistPoly_def (n : ℕ) :
    exactStrandGCDistPoly n = sixTupleGCPolynomial ^ (n / 6) * prefixGCPolynomial (n % 6) := by rfl

/-- Exact single-iteration GC-balance probability for an exact length-$n$ strand prefix. -/
noncomputable def exactSingleIterGCBalanceProb (α : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (n + 1)).filter
    (fun j : ℕ ↦ (1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)),
    (exactStrandGCDistPoly n).coeff j

lemma exactSingleIterGCBalanceProb_def (α : ℚ) (n : ℕ) :
    exactSingleIterGCBalanceProb α n =
      ∑ j ∈ (Finset.range (n + 1)).filter
        (fun j : ℕ ↦ (1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)),
        (exactStrandGCDistPoly n).coeff j := by rfl

/-- Exact cumulative $I$-iteration GC-balance probability for an exact length-$n$ strand prefix. -/
noncomputable def exactMultiIterGCBalanceProb (α : ℚ) (n I : ℕ) : ℚ :=
  1 - (1 - exactSingleIterGCBalanceProb α n) ^ I

lemma exactMultiIterGCBalanceProb_def (α : ℚ) (n I : ℕ) :
    exactMultiIterGCBalanceProb α n I = 1 - (1 - exactSingleIterGCBalanceProb α n) ^ I := by rfl

/-- Centered single-iteration GC-balance probability over the $k = \lfloor n / 6 \rfloor$ full
6-tuples, summing $[3k - \alpha n, 3k + \alpha n]$ (which coincides identically with
`singleIterGCBalanceProb α n` and `exactSingleIterGCBalanceProb α n` whenever $6 \mid n$, and
reproduces all $10$ minimum $\alpha$ entries of Table 4). -/
noncomputable def centeredSingleIterGCBalanceProb (α : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (6 * (n / 6) + 1)).filter
    (fun j : ℕ ↦
      ((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
        (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)),
    strandGCProbCoeff n j

lemma centeredSingleIterGCBalanceProb_def (α : ℚ) (n : ℕ) :
    centeredSingleIterGCBalanceProb α n =
      ∑ j ∈ (Finset.range (6 * (n / 6) + 1)).filter
        (fun j : ℕ ↦
          ((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
            (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)),
        strandGCProbCoeff n j := by rfl

/-- Cumulative $I$-iteration centered GC-balance probability. -/
noncomputable def centeredMultiIterGCBalanceProb (α : ℚ) (n I : ℕ) : ℚ :=
  1 - (1 - centeredSingleIterGCBalanceProb α n) ^ I

lemma centeredMultiIterGCBalanceProb_def (α : ℚ) (n I : ℕ) :
    centeredMultiIterGCBalanceProb α n I =
      1 - (1 - centeredSingleIterGCBalanceProb α n) ^ I := by rfl

/-- For prefix length $r = 0$, the prefix GC-count generating polynomial is identically $1$. -/
lemma prefixGCPolynomial_zero : prefixGCPolynomial 0 = 1 := by
  rw [prefixGCPolynomial_def, Finset.sum_range_one, pow_zero, mul_one]
  have hfreq : prefixGCCountFreq 0 0 = 2048 := by
    rw [prefixGCCountFreq_def]
    have hfilt :
        (Finset.univ.filter fun v : Fin 2048 ↦ prefixGCCount 0 v = 0) = Finset.univ := by
      ext v
      have hv : prefixGCCount 0 v = 0 := by rfl
      simp [hv]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  rw [hfreq]
  norm_num

/-- When $6 \mid n$, the exact length-$n$ GC-count generating polynomial coincides identically with
`strandGCDistPoly n`. -/
theorem exactStrandGCDistPoly_eq_strandGCDistPoly_of_dvd {n : ℕ} (h : 6 ∣ n) :
    exactStrandGCDistPoly n = strandGCDistPoly n := by
  rw [exactStrandGCDistPoly_def, strandGCDistPoly_def, Nat.mod_eq_zero_of_dvd h,
    prefixGCPolynomial_zero, mul_one]

/-- When $6 \mid n$, the exact single-iteration GC-balance probability coincides identically with
`singleIterGCBalanceProb α n`. -/
theorem exactSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd (α : ℚ) {n : ℕ}
    (h : 6 ∣ n) :
    exactSingleIterGCBalanceProb α n = singleIterGCBalanceProb α n := by
  rw [exactSingleIterGCBalanceProb_def, singleIterGCBalanceProb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [strandGCProbCoeff_def, exactStrandGCDistPoly_eq_strandGCDistPoly_of_dvd h]

/-- When $6 \mid n$, the exact cumulative $I$-iteration GC-balance probability coincides identically
with `multiIterGCBalanceProb α n I`. -/
theorem exactMultiIterGCBalanceProb_eq_multiIterGCBalanceProb_of_dvd (α : ℚ) {n : ℕ}
    (h : 6 ∣ n) (I : ℕ) :
    exactMultiIterGCBalanceProb α n I = multiIterGCBalanceProb α n I := by
  rw [exactMultiIterGCBalanceProb_def, multiIterGCBalanceProb_def,
    exactSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd α h]

/-- When $6 \mid n$, the centered single-iteration GC-balance probability coincides identically
with `singleIterGCBalanceProb α n`. -/
theorem centeredSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd (α : ℚ) {n : ℕ}
    (h : 6 ∣ n) :
    centeredSingleIterGCBalanceProb α n = singleIterGCBalanceProb α n := by
  rw [centeredSingleIterGCBalanceProb_def, singleIterGCBalanceProb_def]
  have hmul : 6 * (n / 6) = n := Nat.mul_div_cancel' h
  have hcenter : ((3 * (n / 6) : ℕ) : ℚ) = (1 / 2 : ℚ) * (n : ℚ) := by
    have h2 : (2 * (3 * (n / 6)) : ℕ) = n := by omega
    have h2q : (2 : ℚ) * ((3 * (n / 6) : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast h2
    linarith
  rw [hmul]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, hcenter]
  constructor <;> rintro ⟨hj, hlo, hhi⟩ <;> exact ⟨hj, by linarith, by linarith⟩

/-- When $6 \mid n$, the centered cumulative $I$-iteration GC-balance probability coincides
identically with `multiIterGCBalanceProb α n I`. -/
theorem centeredMultiIterGCBalanceProb_eq_multiIterGCBalanceProb_of_dvd (α : ℚ) {n : ℕ}
    (h : 6 ∣ n) (I : ℕ) :
    centeredMultiIterGCBalanceProb α n I = multiIterGCBalanceProb α n I := by
  rw [centeredMultiIterGCBalanceProb_def, multiIterGCBalanceProb_def,
    centeredSingleIterGCBalanceProb_eq_singleIterGCBalanceProb_of_dvd α h]

/-! ## Section III-C: Genuine Uniform Probability Space & PGF Bridge (Equations (2)–(4)) -/

/-- Canonical uniform probability measure on `k` independent 11-bit blocks `Fin k → Fin 2048`
using `MeasureTheory.Measure.uniformOfFinset`. -/
noncomputable def uniformBlock11Measure (k : ℕ) :
    MeasureTheory.Measure (Fin k → Fin 2048) :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Fin 2048))

lemma uniformBlock11Measure_def (k : ℕ) :
    uniformBlock11Measure k =
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Fin 2048)) := by rfl

/-- The $6k$-nt DNA strand obtained by encoding `k` 11-bit blocks via `block11ToDNA6`. -/
def encodeBlocks11 {k : ℕ} (vs : Fin k → Fin 2048) : List Nucleotide :=
  concatBlocks ((List.ofFn vs).map block11ToDNA6)

/-- Total GC count $Y = \sum_{q=0}^{k-1} \mathbf{X}_q$ of `k` encoded 11-bit blocks. -/
def strandGCCount (k : ℕ) (vs : Fin k → Fin 2048) : ℕ :=
  gcCount (encodeBlocks11 vs)

/-- Exact length-$n$ DNA strand obtained by taking the first `n` nucleotides of `n / 6 + 1`
encoded 11-bit blocks (modeling Section III-C partitioning of $F_{\mathrm{mapping}}$ into $n$-nt
strands). -/
def strandPrefix (n : ℕ) (vs : Fin (n / 6 + 1) → Fin 2048) : List Nucleotide :=
  (encodeBlocks11 vs).take n

lemma length_encodeBlocks11 {k : ℕ} (vs : Fin k → Fin 2048) :
    (encodeBlocks11 vs).length = 6 * k := by
  unfold encodeBlocks11
  rw [length_concatBlocks, List.length_map, List.length_ofFn]
  ring

lemma length_strandPrefix (n : ℕ) (vs : Fin (n / 6 + 1) → Fin 2048) :
    (strandPrefix n vs).length = n := by
  unfold strandPrefix
  rw [List.length_take, length_encodeBlocks11]
  omega

lemma strandGCCount_eq_sum {k : ℕ} (vs : Fin k → Fin 2048) :
    strandGCCount k vs = ∑ q : Fin k, tupleGCCount (block11ToDNA6 (vs q)) := by
  unfold strandGCCount encodeBlocks11
  rw [gcCount_concatBlocks, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

lemma gcCount_strandPrefix (n : ℕ) (vs : Fin (n / 6 + 1) → Fin 2048) :
    gcCount (strandPrefix n vs) =
      (∑ q : Fin (n / 6), tupleGCCount (block11ToDNA6 (vs q.castSucc))) +
        prefixGCCount (n % 6) (vs (Fin.last (n / 6))) := by
  unfold strandPrefix encodeBlocks11 prefixGCCount
  rw [List.ofFn_succ_last, List.map_append, List.map_singleton, concatBlocks_append,
    concatBlocks_singleton, List.take_append]
  have hlen :
      (concatBlocks ((List.ofFn fun i : Fin (n / 6) ↦ vs i.castSucc).map block11ToDNA6)).length =
        6 * (n / 6) := by
    rw [length_concatBlocks, List.length_map, List.length_ofFn]
    ring
  have hle : 6 * (n / 6) ≤ n := by omega
  have hsub : n - 6 * (n / 6) = n % 6 := by omega
  rw [List.take_of_length_le (by omega), hlen, hsub, gcCount_append, gcCount_concatBlocks,
    List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Real-valued probability of a predicate under the canonical uniform measure on `Finset.univ`. -/
lemma real_uniformOfFinset_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Ω → Prop) [DecidablePred P] :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω)).real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  norm_cast
  congr 1
  ext x
  simp

private lemma sixTupleGCPolynomial_eq_sum_fin :
    sixTupleGCPolynomial =
      Polynomial.C ((1 : ℚ) / 2048) *
        ∑ v : Fin 2048, Polynomial.X ^ tupleGCCount (block11ToDNA6 v) := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_finset_sum_poly, sixTupleGCPolynomial_def,
    coeff_finset_sum_poly]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < 7
  · rw [Finset.sum_ite_eq (Finset.range 7) j (fun l ↦ sixTupleGCProb l)]
    simp only [Finset.mem_range.mpr hj, ↓reduceIte, sixTupleGCProb_def, sixTupleGCCountFreq_def,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      div_eq_inv_mul, mul_one]
    refine congrArg ((2048 : ℚ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases h : tupleGCCount (block11ToDNA6 v) = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [Finset.sum_ite_eq (Finset.range 7) j (fun l ↦ sixTupleGCProb l)]
    have hnot : j ∉ Finset.range 7 := by simpa using hj
    simp only [hnot, ↓reduceIte]
    have hzero : ∀ v : Fin 2048,
        (if j = tupleGCCount (block11ToDNA6 v) then (1 : ℚ) else 0) = 0 := by
      intro v
      have hle : tupleGCCount (block11ToDNA6 v) ≤ 6 := tupleGCCount_le _
      have hne : j ≠ tupleGCCount (block11ToDNA6 v) := by omega
      simp [hne]
    simp [Finset.sum_congr rfl fun v _ ↦ hzero v]

private lemma prefixGCPolynomial_eq_sum_fin (r : ℕ) :
    prefixGCPolynomial r =
      Polynomial.C ((1 : ℚ) / 2048) *
        ∑ v : Fin 2048, Polynomial.X ^ prefixGCCount r v := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_finset_sum_poly, prefixGCPolynomial, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < r + 1
  · rw [Finset.sum_ite_eq (Finset.range (r + 1)) j (fun l ↦ (prefixGCCountFreq r l : ℚ) / 2048)]
    simp only [Finset.mem_range.mpr hj, ↓reduceIte, prefixGCCountFreq, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_eq_inv_mul, mul_one]
    refine congrArg ((2048 : ℚ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases h : prefixGCCount r v = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [Finset.sum_ite_eq (Finset.range (r + 1)) j (fun l ↦ (prefixGCCountFreq r l : ℚ) / 2048)]
    have hnot : j ∉ Finset.range (r + 1) := by simpa using hj
    simp only [hnot, ↓reduceIte]
    have hzero : ∀ v : Fin 2048, (if j = prefixGCCount r v then (1 : ℚ) else 0) = 0 := by
      intro v
      have hle : prefixGCCount r v ≤ r := by
        unfold prefixGCCount
        exact le_trans (gcCount_le_length _) (by simp)
      have hne : j ≠ prefixGCCount r v := by omega
      simp [hne]
    simp [Finset.sum_congr rfl fun v _ ↦ hzero v]

private lemma pow_sixTupleGCPolynomial_eq_sum (k : ℕ) :
    sixTupleGCPolynomial ^ k =
      Polynomial.C (((1 : ℚ) / 2048) ^ k) *
        ∑ vs : Fin k → Fin 2048, Polynomial.X ^ strandGCCount k vs := by
  rw [sixTupleGCPolynomial_eq_sum_fin, mul_pow, ← Polynomial.C_pow]
  congr 1
  have hprod :
      (∑ v : Fin 2048, (Polynomial.X : Polynomial ℚ) ^ tupleGCCount (block11ToDNA6 v)) ^ k =
        ∏ _q : Fin k, ∑ v : Fin 2048,
          (Polynomial.X : Polynomial ℚ) ^ tupleGCCount (block11ToDNA6 v) := by
    simp [Finset.prod_const]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun vs _ ↦ ?_
  rw [strandGCCount_eq_sum, Finset.prod_pow_eq_pow_sum]

/-- Equation (3) probabilistic mass identity (`main.tex:858–862, 879`): under the canonical uniform
probability measure `uniformBlock11Measure k` on `k` independent 11-bit blocks, the exact
probability that the total GC count $Y = \mathrm{strandGCCount}\,k$ equals $j$ is the coefficient
$[x^j](\sum_{l=0}^6 p_l x^l)^k$. -/
theorem prob_strandGCCount_eq_coeff (k j : ℕ) :
    (uniformBlock11Measure k).real {vs | strandGCCount k vs = j} =
      (((sixTupleGCPolynomial ^ k).coeff j : ℚ) : ℝ) := by
  unfold uniformBlock11Measure
  rw [real_uniformOfFinset_univ, pow_sixTupleGCPolynomial_eq_sum, Polynomial.coeff_C_mul,
    coeff_finset_sum_poly]
  simp only [Polynomial.coeff_X_pow]
  have hcard : (Fintype.card (Fin k → Fin 2048) : ℝ) = (2048 : ℝ) ^ k := by
    simp
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  push_cast
  rw [one_div, inv_pow, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun vs _ ↦ ?_
  by_cases h : strandGCCount k vs = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Probability generating function identity via `TauCeti.Probability.pgf`: the PGF of the total
GC count $Y$ of $k$ independent uniform 11-bit blocks equals the $k$-th power of the single-block
generating polynomial `sixTupleGCPolynomial` evaluated at $t$. -/
theorem pgf_strandGCCount (k : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf (strandGCCount k) (uniformBlock11Measure k) t =
      (Polynomial.aeval t sixTupleGCPolynomial) ^ k := by
  rw [TauCeti.Probability.pgf_def]
  unfold uniformBlock11Measure
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Fin 2048))) :=
    ⟨by
      rw [MeasureTheory.Measure.uniformOfFinset_apply]
      simp [ENNReal.div_self]⟩
  have hsum_int :
      ∫ vs : Fin k → Fin 2048, t ^ strandGCCount k vs
          ∂MeasureTheory.Measure.uniformOfFinset Finset.univ =
        (∑ vs : Fin k → Fin 2048, t ^ strandGCCount k vs) / (2048 : ℝ) ^ k := by
    rw [MeasureTheory.integral_fintype (.of_finite)]
    simp only [MeasureTheory.measureReal_def,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
    push_cast
    rfl
  rw [hsum_int]
  have haeval := congrArg (Polynomial.aeval t) (pow_sixTupleGCPolynomial_eq_sum k)
  simp only [map_pow, map_mul, Polynomial.aeval_C, map_sum, Polynomial.aeval_X,
    eq_ratCast] at haeval
  rw [haeval]
  push_cast
  rw [one_div, inv_pow, div_eq_inv_mul]

/-- Equation (4) exact probability identity for multiples of 6 (`n = 6 * k`, `k ≥ 1`): under the
canonical uniform probability measure on `Fin k → Fin 2048`, the exact probability that the
resulting $6k$-nt DNA strand satisfies `IsGCBalanced α` equals
`singleIterGCBalanceProb α (6 * k)`. -/
theorem prob_isGCBalanced_blocks11_eq (α : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    (uniformBlock11Measure k).real {vs | IsGCBalanced (α : ℝ) (encodeBlocks11 vs)} =
      (singleIterGCBalanceProb α (6 * k) : ℝ) := by
  classical
  let win : Finset ℕ := (Finset.range (6 * k + 1)).filter
    (fun j : ℕ ↦ (1 / 2 - α) * ((6 * k : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + α) * ((6 * k : ℕ) : ℚ))
  have hmem_iff : ∀ vs : Fin k → Fin 2048,
      IsGCBalanced (α : ℝ) (encodeBlocks11 vs) ↔ strandGCCount k vs ∈ win := by
    intro vs
    have hne : encodeBlocks11 vs ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [length_encodeBlocks11, List.length_nil] at this
      omega
    rw [isGCBalanced_iff_gcCount_bounds (α : ℝ) hne, length_encodeBlocks11]
    simp only [win, Finset.mem_filter, Finset.mem_range]
    have hle : strandGCCount k vs < 6 * k + 1 := by
      have h1 : strandGCCount k vs ≤ (encodeBlocks11 vs).length := gcCount_le_length _
      rw [length_encodeBlocks11] at h1
      omega
    have hl : ((1 / 2 - (α : ℝ)) * ((6 * k : ℕ) : ℝ) ≤ (gcCount (encodeBlocks11 vs) : ℝ)) ↔
        ((1 / 2 - α) * ((6 * k : ℕ) : ℚ) ≤ (strandGCCount k vs : ℚ)) := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
    have hr : ((gcCount (encodeBlocks11 vs) : ℝ) ≤ (1 / 2 + (α : ℝ)) * ((6 * k : ℕ) : ℝ)) ↔
        ((strandGCCount k vs : ℚ) ≤ (1 / 2 + α) * ((6 * k : ℕ) : ℚ)) := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
    rw [hl, hr]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hle, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  have hfilt :
      (Finset.univ.filter fun vs : Fin k → Fin 2048 ↦
          IsGCBalanced (α : ℝ) (encodeBlocks11 vs)) =
        win.biUnion (fun j ↦ Finset.univ.filter fun vs : Fin k → Fin 2048 ↦
          strandGCCount k vs = j) := by
    ext vs
    simp [hmem_iff]
  have hdisj : (win : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.univ.filter fun vs : Fin k → Fin 2048 ↦ strandGCCount k vs = j) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun vs h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  unfold uniformBlock11Measure
  rw [real_uniformOfFinset_univ, hfilt, Finset.card_biUnion hdisj, Nat.cast_sum,
    Finset.sum_div, singleIterGCBalanceProb_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprob := prob_strandGCCount_eq_coeff k j
  unfold uniformBlock11Measure at hprob
  rw [real_uniformOfFinset_univ] at hprob
  rw [hprob, strandGCProbCoeff_def, strandGCDistPoly_def, Nat.mul_div_right k (by decide)]

/-- Exact length-$n$ prefix probability mass identity for any `n : ℕ`: under
`uniformBlock11Measure (n / 6 + 1)`, the exact probability that the length-$n$ prefix
`strandPrefix n vs` has `j` GC bases equals `(exactStrandGCDistPoly n).coeff j`. -/
theorem prob_strandPrefix_gcCount_eq_coeff (n j : ℕ) :
    (uniformBlock11Measure (n / 6 + 1)).real {vs | gcCount (strandPrefix n vs) = j} =
      (((exactStrandGCDistPoly n).coeff j : ℚ) : ℝ) := by
  have hpoly :
      exactStrandGCDistPoly n =
        Polynomial.C (((1 : ℚ) / 2048) ^ (n / 6 + 1)) *
          ∑ vs : Fin (n / 6 + 1) → Fin 2048,
            Polynomial.X ^ gcCount (strandPrefix n vs) := by
    unfold exactStrandGCDistPoly
    rw [pow_sixTupleGCPolynomial_eq_sum (n / 6), prefixGCPolynomial_eq_sum_fin (n % 6)]
    have hmulC :
        Polynomial.C (((1 : ℚ) / 2048) ^ (n / 6)) *
            (∑ vs : Fin (n / 6) → Fin 2048, Polynomial.X ^ strandGCCount (n / 6) vs) *
          (Polynomial.C ((1 : ℚ) / 2048) *
            ∑ v : Fin 2048, Polynomial.X ^ prefixGCCount (n % 6) v) =
        Polynomial.C (((1 : ℚ) / 2048) ^ (n / 6 + 1)) *
          ((∑ vs : Fin (n / 6) → Fin 2048, Polynomial.X ^ strandGCCount (n / 6) vs) *
            ∑ v : Fin 2048, Polynomial.X ^ prefixGCCount (n % 6) v) := by
      rw [pow_succ, Polynomial.C_mul]
      ring
    rw [hmulC]
    congr 1
    rw [Finset.sum_mul_sum]
    let e : (Fin (n / 6) → Fin 2048) × Fin 2048 ≃ (Fin (n / 6 + 1) → Fin 2048) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun vs ↦ (fun q ↦ vs q.castSucc, vs (Fin.last (n / 6)))
        left_inv := fun ⟨f, a⟩ ↦ by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun vs ↦ by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro q; simp [Fin.snoc_castSucc] }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨f, a⟩ _ ↦ ?_
    rw [gcCount_strandPrefix, ← pow_add]
    congr 2
    · rw [strandGCCount_eq_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [e, Fin.snoc_castSucc]
    · simp [e, Fin.snoc_last]
  unfold uniformBlock11Measure
  rw [real_uniformOfFinset_univ, hpoly, Polynomial.coeff_C_mul, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_X_pow]
  have hcard : (Fintype.card (Fin (n / 6 + 1) → Fin 2048) : ℝ) = (2048 : ℝ) ^ (n / 6 + 1) := by
    simp
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  push_cast
  rw [one_div, inv_pow, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun vs _ ↦ ?_
  by_cases h : gcCount (strandPrefix n vs) = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Exact single-iteration GC-balance probability identity for an exact length-$n$ strand prefix
(`n ≥ 1`): under `uniformBlock11Measure (n / 6 + 1)`,
$P(\mathrm{IsGCBalanced}\,\alpha\,(\mathrm{strandPrefix}\,n\,vs)) =
\mathrm{exactSingleIterGCBalanceProb}\,\alpha\,n$. -/
theorem prob_isGCBalanced_strandPrefix_eq (α : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (uniformBlock11Measure (n / 6 + 1)).real {vs | IsGCBalanced (α : ℝ) (strandPrefix n vs)} =
      (exactSingleIterGCBalanceProb α n : ℝ) := by
  classical
  let win : Finset ℕ := (Finset.range (n + 1)).filter
    (fun j : ℕ ↦ (1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ))
  have hmem_iff : ∀ vs : Fin (n / 6 + 1) → Fin 2048,
      IsGCBalanced (α : ℝ) (strandPrefix n vs) ↔ gcCount (strandPrefix n vs) ∈ win := by
    intro vs
    have hne : strandPrefix n vs ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [length_strandPrefix, List.length_nil] at this
      omega
    rw [isGCBalanced_iff_gcCount_bounds (α : ℝ) hne, length_strandPrefix]
    simp only [win, Finset.mem_filter, Finset.mem_range]
    have hle : gcCount (strandPrefix n vs) < n + 1 := by
      have h1 : gcCount (strandPrefix n vs) ≤ (strandPrefix n vs).length := gcCount_le_length _
      rw [length_strandPrefix] at h1
      omega
    have hl : ((1 / 2 - (α : ℝ)) * (n : ℝ) ≤ (gcCount (strandPrefix n vs) : ℝ)) ↔
        ((1 / 2 - α) * (n : ℚ) ≤ (gcCount (strandPrefix n vs) : ℚ)) := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
    have hr : ((gcCount (strandPrefix n vs) : ℝ) ≤ (1 / 2 + (α : ℝ)) * (n : ℝ)) ↔
        ((gcCount (strandPrefix n vs) : ℚ) ≤ (1 / 2 + α) * (n : ℚ)) := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
    rw [hl, hr]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hle, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  have hfilt :
      (Finset.univ.filter fun vs : Fin (n / 6 + 1) → Fin 2048 ↦
        IsGCBalanced (α : ℝ) (strandPrefix n vs)) =
        win.biUnion (fun j ↦ Finset.univ.filter fun vs : Fin (n / 6 + 1) → Fin 2048 ↦
          gcCount (strandPrefix n vs) = j) := by
    ext vs
    simp [hmem_iff]
  have hdisj : (win : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.univ.filter fun vs : Fin (n / 6 + 1) → Fin 2048 ↦
        gcCount (strandPrefix n vs) = j) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun vs h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  unfold uniformBlock11Measure
  rw [real_uniformOfFinset_univ, hfilt, Finset.card_biUnion hdisj, Nat.cast_sum,
    Finset.sum_div, exactSingleIterGCBalanceProb, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprob := prob_strandPrefix_gcCount_eq_coeff n j
  unfold uniformBlock11Measure at hprob
  rw [real_uniformOfFinset_univ] at hprob
  exact hprob

/-- Equation (2) exact multi-iteration success probability identity (`main.tex:853–856`):
over `I` independent uniform trials (`Fin I → Ω`), the probability that at least one trial
satisfies event `E` equals $1 - (1 - P(E))^I$. -/
theorem prob_exists_multiTrial_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (E : Ω → Prop) (I : ℕ) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin I → Ω))).real
        {ω | ∃ t : Fin I, E (ω t)} =
      1 - (1 - (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω)).real
        {x | E x}) ^ I := by
  classical
  rw [real_uniformOfFinset_univ, real_uniformOfFinset_univ]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hpos
  have hcard_fn : (Fintype.card (Fin I → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ I := by
    simp
  have hcompl :
      (Finset.univ.filter fun ω : Fin I → Ω ↦ ∃ t : Fin I, E (ω t)).card +
        (Finset.univ.filter fun ω : Fin I → Ω ↦ ¬ ∃ t : Fin I, E (ω t)).card =
        Fintype.card Ω ^ I := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin I → Ω)))
      (fun ω ↦ ∃ t : Fin I, E (ω t))
    simpa [Fintype.card_fun] using h
  have hfail_eq :
      (Finset.univ.filter fun ω : Fin I → Ω ↦ ¬ ∃ t : Fin I, E (ω t)) =
        Fintype.piFinset (fun _ : Fin I ↦ Finset.univ.filter fun x : Ω ↦ ¬ E x) := by
    ext ω
    simp [Fintype.mem_piFinset]
  have hfail_card :
      (Finset.univ.filter fun ω : Fin I → Ω ↦ ¬ ∃ t : Fin I, E (ω t)).card =
        (Finset.univ.filter fun x : Ω ↦ ¬ E x).card ^ I := by
    rw [hfail_eq, Fintype.card_piFinset]
    simp [Finset.prod_const]
  have hsingle :
      (Finset.univ.filter fun x : Ω ↦ E x).card +
        (Finset.univ.filter fun x : Ω ↦ ¬ E x).card = Fintype.card Ω := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) E
  have hcompl_r :
      ((Finset.univ.filter fun ω : Fin I → Ω ↦ ∃ t : Fin I, E (ω t)).card : ℝ) =
        (Fintype.card Ω : ℝ) ^ I - ((Finset.univ.filter fun x : Ω ↦ ¬ E x).card : ℝ) ^ I := by
    have h : ((Finset.univ.filter fun ω : Fin I → Ω ↦ ∃ t : Fin I, E (ω t)).card : ℝ) +
        ((Finset.univ.filter fun x : Ω ↦ ¬ E x).card : ℝ) ^ I = (Fintype.card Ω : ℝ) ^ I := by
      exact_mod_cast (hfail_card ▸ hcompl)
    linarith
  have hsingle_r :
      ((Finset.univ.filter fun x : Ω ↦ ¬ E x).card : ℝ) =
        (Fintype.card Ω : ℝ) - ((Finset.univ.filter fun x : Ω ↦ E x).card : ℝ) := by
    have h : ((Finset.univ.filter fun x : Ω ↦ E x).card : ℝ) +
        ((Finset.univ.filter fun x : Ω ↦ ¬ E x).card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hsingle
    linarith
  rw [hcard_fn, hcompl_r, hsingle_r, sub_div, div_self (pow_ne_zero I hne), ← div_pow,
    sub_div, div_self hne]

end Papers.arxiv_2103_03540
