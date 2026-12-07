module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.Defs
public import Papers.arxiv_2107_09149.Staircase

/-!
# Combinatorial Interval Recursions and Subpartition Decompositions

This module formalizes the combinatorial poset decompositions and rank generating polynomial
recursions for intervals in Young's lattice, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».skewExample_le`, `Papers.«arxiv-2107.09149».skewExample_card_sdiff`:
  concrete skew containment $(3, 2) \le (5, 3, 2, 1)$ and skew box count.
- `Papers.«arxiv-2107.09149».leftArrowDiagram`, `Papers.«arxiv-2107.09149».rightArrowDiagram`,
  `Papers.«arxiv-2107.09149».icc_eq_union_leftArrow_rightArrow`,
  `Papers.«arxiv-2107.09149».skewIntervalPoly_eq_add_leftArrow_rightArrow`:
  additive interval splitting $[\mu, \lambda] = [\mu, \overleftarrow{\lambda}] \sqcup
  [\overrightarrow{\mu}, \lambda]$ and $P_{\mu, \lambda}(y) = P_{\mu, \overleftarrow{\lambda}}(y)
  + P_{\overrightarrow{\mu}, \lambda}(y)$, together with the $(3, 2, 2, 1) \le (5, 5, 4, 2, 2)$
  example at $r = 3$.
- `Papers.«arxiv-2107.09149».takeRows`, `Papers.«arxiv-2107.09149».dropRows`,
  `Papers.«arxiv-2107.09149».iccSubpartitionOrderIso`,
  `Papers.«arxiv-2107.09149».skewIntervalPoly_eq_mul_takeRows_dropRows`:
  subpartitions $\lambda(r)$ and $\lambda(r)^c$, the poset isomorphism
  $[\mu, \lambda] \simeq_o [\mu(r), \lambda(r)] \times [\mu(r)^c, \lambda(r)^c]$ when
  $\mu_r = \lambda_r$, the multiplicative identity $P_{\mu, \lambda}(y) =
  P_{\mu(r), \lambda(r)}(y) \cdot P_{\mu(r)^c, \lambda(r)^c}(y)$, and the
  $(4, 3, 3, 2, 1) \le (5, 4, 3, 3, 2, 2)$ example at $r = 3$.
- `Papers.«arxiv-2107.09149».rowDecrement`, `Papers.«arxiv-2107.09149».rowAddRect`,
  `Papers.«arxiv-2107.09149».partitionsOfLenLastEquivPred`,
  `Papers.«arxiv-2107.09149».partitionsOfLenLastEquivColLenLt`,
  `Papers.«arxiv-2107.09149».skewIntervalPoly_rectDiagram_left`,
  `Papers.«arxiv-2107.09149».intervalPoly_eq_rowDecrement_add_sum`:
  row decrement $\rho$, bijections on $\Lambda(k, m)$, the rectangular shift identity
  $P_{(m^k), \lambda}(y) = y^{m k} P_{\rho^m(\lambda)}(y)$, and the combined sum-product
  recursion for $P_\lambda(y)$.
- `Papers.«arxiv-2107.09149».PartitionsAtRow`,
  `Papers.«arxiv-2107.09149».PartitionsBoundedFirst`,
  `Papers.«arxiv-2107.09149».partitionsAtRowEquiv`,
  `Papers.«arxiv-2107.09149».partitionsAtRowEquiv_example`:
  bijection $\Lambda(r, k; t, m) \simeq \bar{\Lambda}(r) \times \Lambda_t(k - r, m - 1)$ and the
  worked example $(10, 8, 7, 5, 4) \mapsto ((3, 1, 0), (4, 3))$ at $r = 3, t = 7$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 3, skew example (p. 5, lines 347–359): `skewExample_le`, `skewExample_card_sdiff`.
- Section 3, `\label{L:sum}` and `\label{example-sum}` (pp. 5–6, lines 364–416):
  `leftArrowDiagram`, `rightArrowDiagram`, `disjoint_Icc_leftArrow_rightArrow`,
  `icc_eq_union_leftArrow_rightArrow`, `skewIntervalPoly_eq_add_leftArrow_rightArrow`,
  `skewIntervalPoly_example_sum`, `skewIntervalPoly_example_sum_typo_ne`.
- Section 3, `\label{L:product}` and `\label{example-product}` (p. 6, lines 419–461):
  `takeRows`, `dropRows`, `iccSubpartitionOrderIso`, `iccSubpartitionEquiv`,
  `skewIntervalPoly_eq_mul_takeRows_dropRows`, `skewIntervalPoly_example_product`.
- Section 3, row decrement $\rho$, `\label{P:Q_k1}` polynomial step, and `\label{L:product_sum}`
  (pp. 6–7, lines 466–504): `rowDecrement`, `rowAddRect`, `partitionsOfLenLastEquivPred`,
  `partitionsOfLenLastEquivColLenLt`, `partitionsOfLenLastOneEquiv`,
  `skewIntervalPoly_rectDiagram_left`, `intervalPoly_of_mem_partitionsOfLenLast_one`,
  `intervalPoly_eq_rowDecrement_add_sum`.
- Section 3, `\label{P:3rd_summand}` bijection and example (p. 8, lines 531–559):
  `PartitionsAtRow`, `PartitionsBoundedFirst`, `partitionsAtRowEquiv`,
  `partitionsAtRowEquiv_example`.

## Formalization notes

- In `main_v3.tex` (`arXiv:2107.09149v1`, Section 3,
  `\label{example-sum}`, p. 6, line 386), for $\mu = (3, 2, 2, 1)$, $\lambda = (5, 5, 4, 2, 2)$,
  and $r = 3$, the third part of $\lambda$ is $\lambda_3 = 4$, so the definition
  $\overrightarrow{\mu}_i = \max(\mu_i, \lambda_r)$ for $1 \le i \le r$ yields
  $\overrightarrow{\mu} = (4, 4, 4, 1)$ (as shaded in rows $1$–$3$ of the third diagram on
  lines 407–409, although row $4$ on line 410 also draws $3$ cells rather than $\lambda_4 = 2$).
  The displayed formula on line 386 writes $P_{(3, 3, 3, 1), (5, 5, 4, 2, 2)}(y)$ in place of
  $P_{(4, 4, 4, 1), (5, 5, 4, 2, 2)}(y)$. Both the repaired formula
  (`skewIntervalPoly_example_sum`) and the inequality disproving the literal displayed formula
  (`skewIntervalPoly_example_sum_typo_ne`) are established below.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2107_09149

private theorem colLen_zero_eq_iff_rowLen {k : ℕ} {lam : YoungDiagram} :
    lam.colLen 0 = k ↔ (∀ i < k, 1 ≤ lam.rowLen i) ∧ ∀ i, k ≤ i → lam.rowLen i = 0 :=
  mem_partitionsOfLen_iff_rowLen

private theorem colLen_zero_mkDiagram_le {n : ℕ} (f : Fin n → ℕ)
    (hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i) :
    (mkDiagram f hf).colLen 0 ≤ n := by
  by_contra hgt
  have hpos := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt))
  rw [rowLen_mkDiagram_ge le_rfl] at hpos
  omega

/-! ### 1. Concrete Skew Diagram Example -/

/-- Containment $(3, 2) \le (5, 3, 2, 1)$ for the introductory skew Young diagram example. -/
theorem skewExample_le :
    YoungDiagram.ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) ≤
      YoungDiagram.ofRowLensFin ![5, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i
  rcases i with _ | _ | _ | _ | i
  · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
  · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by decide)]; exact Nat.zero_le _
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by decide)]; exact Nat.zero_le _
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; exact Nat.zero_le _

/-- The skew Young diagram $(5, 3, 2, 1) \setminus (3, 2)$ consists of $6$ unshaded cells. -/
theorem skewExample_card_sdiff :
    ((YoungDiagram.ofRowLensFin ![5, 3, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))).cells \
      (YoungDiagram.ofRowLensFin ![3, 2]
        (Fin.antitone_iff_succ_le.mpr (by decide))).cells).card = 6 := by
  have hsub : (YoungDiagram.ofRowLensFin ![3, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))).cells ⊆
      (YoungDiagram.ofRowLensFin ![5, 3, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))).cells := by
    intro c hc
    rw [YoungDiagram.mem_cells] at hc ⊢
    exact skewExample_le hc
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  change (YoungDiagram.ofRowLensFin ![5, 3, 2, 1] _).card -
    (YoungDiagram.ofRowLensFin ![3, 2] _).card = 6
  simp [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_four]

/-! ### 2. Additive Recursion: $\overleftarrow{\lambda}$, $\overrightarrow{\mu}$, and Splitting -/

/-- Partition $\overleftarrow{\lambda}$ obtained by decrementing the $r$-th row (1-based index
`r ≥ 1`, 0-based row `r - 1`) of `lam` by `1` when `lam.rowLen r < lam.rowLen (r - 1)` (and
returning `lam` otherwise). -/
def leftArrowDiagram (lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  if h : 1 ≤ r ∧ lam.rowLen r < lam.rowLen (r - 1) then
    mkDiagram (fun i : Fin (lam.colLen 0) ↦
      if i.1 = r - 1 then lam.rowLen (r - 1) - 1 else lam.rowLen i.1)
      (by
        intro i j hij
        have hij_val : i.1 ≤ j.1 := hij
        split_ifs with hj hi hi
        · exact le_rfl
        · exact (Nat.sub_le _ _).trans (lam.rowLen_anti i.1 (r - 1) (by omega))
        · have hle := lam.rowLen_anti r j.1 (by omega)
          have := h.1; have := h.2; omega
        · exact lam.rowLen_anti i.1 j.1 hij_val)
  else lam

/-- Unfolding characterization of `leftArrowDiagram`. -/
theorem leftArrowDiagram_def (lam : YoungDiagram) (r : ℕ) :
    leftArrowDiagram lam r =
      if h : 1 ≤ r ∧ lam.rowLen r < lam.rowLen (r - 1) then
        mkDiagram (fun i : Fin (lam.colLen 0) ↦
          if i.1 = r - 1 then lam.rowLen (r - 1) - 1 else lam.rowLen i.1)
          (by
            intro i j hij
            have hij_val : i.1 ≤ j.1 := hij
            split_ifs with hj hi hi
            · exact le_rfl
            · exact (Nat.sub_le _ _).trans (lam.rowLen_anti i.1 (r - 1) (by omega))
            · have hle := lam.rowLen_anti r j.1 (by omega)
              have := h.1; have := h.2; omega
            · exact lam.rowLen_anti i.1 j.1 hij_val)
      else lam := by rfl

/-- Row lengths of $\overleftarrow{\lambda}$ when `1 ≤ r` and
`lam.rowLen r < lam.rowLen (r - 1)`. -/
@[simp, grind =]
theorem rowLen_leftArrowDiagram {lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (hlt : lam.rowLen r < lam.rowLen (r - 1)) (i : ℕ) :
    (leftArrowDiagram lam r).rowLen i =
      if i = r - 1 then lam.rowLen (r - 1) - 1 else lam.rowLen i := by
  rw [leftArrowDiagram_def, dite_eq_left ⟨hr, hlt⟩]
  have hrmem : r - 1 < lam.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  by_cases hi : i < lam.colLen 0
  · exact rowLen_mkDiagram hi
  · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi), ite_eq_right (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)]

/-- $\overleftarrow{\lambda}$ is always contained in $\lambda$. -/
theorem leftArrowDiagram_le (lam : YoungDiagram) (r : ℕ) : leftArrowDiagram lam r ≤ lam := by
  by_cases h : 1 ≤ r ∧ lam.rowLen r < lam.rowLen (r - 1)
  · rw [YoungDiagram.le_iff_forall_rowLen_le]
    intro i
    rw [rowLen_leftArrowDiagram h.1 h.2]
    split_ifs with hi
    · subst hi; exact Nat.sub_le _ _
    · exact le_rfl
  · rw [leftArrowDiagram_def, dite_eq_right h]

/-- Partition $\overrightarrow{\mu}$ setting the first `r` rows (0-based indices `i < r`) to
`max (μ.rowLen i) (lam.rowLen (r - 1))` and keeping rows `i ≥ r` equal to `μ.rowLen i`. -/
def rightArrowDiagram (μ lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  mkDiagram (fun i : Fin (max r (μ.colLen 0)) ↦
    if i.1 < r then max (μ.rowLen i.1) (lam.rowLen (r - 1)) else μ.rowLen i.1)
    (by
      intro i j hij
      have hij_val : i.1 ≤ j.1 := hij
      split_ifs with hj hi hi
      · exact max_le_max_right _ (μ.rowLen_anti i.1 j.1 hij_val)
      · omega
      · exact (μ.rowLen_anti i.1 j.1 hij_val).trans (le_max_left _ _)
      · exact μ.rowLen_anti i.1 j.1 hij_val)

/-- Unfolding characterization of `rightArrowDiagram`. -/
theorem rightArrowDiagram_def (μ lam : YoungDiagram) (r : ℕ) :
    rightArrowDiagram μ lam r =
      mkDiagram (fun i : Fin (max r (μ.colLen 0)) ↦
        if i.1 < r then max (μ.rowLen i.1) (lam.rowLen (r - 1)) else μ.rowLen i.1)
        (by
          intro i j hij
          have hij_val : i.1 ≤ j.1 := hij
          split_ifs with hj hi hi
          · exact max_le_max_right _ (μ.rowLen_anti i.1 j.1 hij_val)
          · omega
          · exact (μ.rowLen_anti i.1 j.1 hij_val).trans (le_max_left _ _)
          · exact μ.rowLen_anti i.1 j.1 hij_val) := by rfl

/-- Row lengths of $\overrightarrow{\mu}$ for all `i : ℕ`. -/
@[simp, grind =]
theorem rowLen_rightArrowDiagram (μ lam : YoungDiagram) (r i : ℕ) :
    (rightArrowDiagram μ lam r).rowLen i =
      if i < r then max (μ.rowLen i) (lam.rowLen (r - 1)) else μ.rowLen i := by
  rw [rightArrowDiagram_def]
  by_cases hi : i < max r (μ.colLen 0)
  · exact rowLen_mkDiagram hi
  · have hge := Nat.not_lt.mp hi
    rw [rowLen_mkDiagram_ge hge, ite_eq_right (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- $\mu$ is always contained in $\overrightarrow{\mu}$. -/
theorem le_rightArrowDiagram (μ lam : YoungDiagram) (r : ℕ) :
    μ ≤ rightArrowDiagram μ lam r := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i
  rw [rowLen_rightArrowDiagram]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- When $\mu \le \lambda$ and $1 \le r$, $\overrightarrow{\mu} \le \lambda$. -/
theorem rightArrowDiagram_le {μ lam : YoungDiagram} {r : ℕ} (hle : μ ≤ lam) (hr : 1 ≤ r) :
    rightArrowDiagram μ lam r ≤ lam := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i
  rw [rowLen_rightArrowDiagram]
  split_ifs with hi
  · exact max_le (YoungDiagram.rowLen_le_of_le hle i) (lam.rowLen_anti i (r - 1) (by omega))
  · exact YoungDiagram.rowLen_le_of_le hle i

/-- Disjointness of $[\mu, \overleftarrow{\lambda}]$ and $[\overrightarrow{\mu}, \lambda]$ when
`1 ≤ r` and `lam.rowLen r < lam.rowLen (r - 1)`. -/
theorem disjoint_Icc_leftArrow_rightArrow {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (hlt : lam.rowLen r < lam.rowLen (r - 1)) :
    Disjoint (Finset.Icc μ (leftArrowDiagram lam r))
      (Finset.Icc (rightArrowDiagram μ lam r) lam) := by
  rw [Finset.disjoint_left]
  intro ν h₁ h₂
  have hle₁ := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h₁).2 (r - 1)
  have hle₂ := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h₂).1 (r - 1)
  rw [rowLen_leftArrowDiagram hr hlt, ite_eq_left rfl] at hle₁
  rw [rowLen_rightArrowDiagram, ite_eq_left (by omega : r - 1 < r)] at hle₂
  omega

/-- Disjoint-union decomposition $[\mu, \lambda] = [\mu, \overleftarrow{\lambda}] \sqcup
[\overrightarrow{\mu}, \lambda]$ when $1 \le r$ and $\lambda_r > \lambda_{r+1}$. -/
theorem icc_eq_union_leftArrow_rightArrow {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (hlt : lam.rowLen r < lam.rowLen (r - 1)) :
    Finset.Icc μ lam =
      Finset.Icc μ (leftArrowDiagram lam r) ∪ Finset.Icc (rightArrowDiagram μ lam r) lam := by
  ext ν
  simp only [Finset.mem_union, Finset.mem_Icc]
  refine ⟨fun ⟨hμν, hνlam⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : ν.rowLen (r - 1) = lam.rowLen (r - 1)
    · right
      refine ⟨YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_, hνlam⟩
      rw [rowLen_rightArrowDiagram]
      split_ifs with hi
      · exact max_le (YoungDiagram.rowLen_le_of_le hμν i)
          (heq ▸ ν.rowLen_anti i (r - 1) (by omega))
      · exact YoungDiagram.rowLen_le_of_le hμν i
    · left
      refine ⟨hμν, YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_⟩
      rw [rowLen_leftArrowDiagram hr hlt]
      have hi_le := YoungDiagram.rowLen_le_of_le hνlam i
      split_ifs with hir
      · subst hir; omega
      · exact hi_le
  · rcases h with ⟨hμν, hνleft⟩ | ⟨hright, hνlam⟩
    · exact ⟨hμν, hνleft.trans (leftArrowDiagram_le lam r)⟩
    · exact ⟨(le_rightArrowDiagram μ lam r).trans hright, hνlam⟩

/-- **Additive recursion for skew interval polynomials**: if $1 \le r$ and
$\lambda_r > \lambda_{r+1}$, then
$P_{\mu, \lambda}(y) = P_{\mu, \overleftarrow{\lambda}}(y) + P_{\overrightarrow{\mu}, \lambda}(y)$
in `ℤ[X]`. -/
theorem skewIntervalPoly_eq_add_leftArrow_rightArrow {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (hlt : lam.rowLen r < lam.rowLen (r - 1)) :
    skewIntervalPoly μ lam =
      skewIntervalPoly μ (leftArrowDiagram lam r) +
        skewIntervalPoly (rightArrowDiagram μ lam r) lam := by
  rw [skewIntervalPoly_def, icc_eq_union_leftArrow_rightArrow hr hlt,
    Finset.sum_union (disjoint_Icc_leftArrow_rightArrow hr hlt),
    ← skewIntervalPoly_def, ← skewIntervalPoly_def]

/-- For $\lambda = (5, 5, 4, 2, 2)$ and $r = 3$, $\overleftarrow{\lambda} = (5, 5, 3, 2, 2)$. -/
theorem leftArrowDiagram_example_sum :
    leftArrowDiagram
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) 3 =
      YoungDiagram.ofRowLensFin ![5, 5, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  set lam := YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hlt : lam.rowLen 3 < lam.rowLen 2 := by
    dsimp only [lam]
    rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]
    decide
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_leftArrowDiagram (by decide : 1 ≤ 3) hlt]
  rcases i with _ | _ | _ | _ | _ | i
  · dsimp only [lam]; rw [ite_eq_right (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [lam]; rw [ite_eq_right (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [lam]; rw [ite_eq_left rfl, rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [lam]; rw [ite_eq_right (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [lam]; rw [ite_eq_right (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [lam]; rw [ite_eq_right (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

/-- For $\mu = (3, 2, 2, 1)$, $\lambda = (5, 5, 4, 2, 2)$, and $r = 3$,
$\overrightarrow{\mu} = (4, 4, 4, 1)$. -/
theorem rightArrowDiagram_example_sum :
    rightArrowDiagram
      (YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) 3 =
      YoungDiagram.ofRowLensFin ![4, 4, 4, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  set μ := YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set lam := YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hlam2 : lam.rowLen 2 = 4 := by
    dsimp only [lam]; rw [rowLen_ofRowLensFin_nat (by decide)]; rfl
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_rightArrowDiagram]
  change (if i < 3 then max (μ.rowLen i) (lam.rowLen 2) else μ.rowLen i) = _
  rw [hlam2]
  rcases i with _ | _ | _ | _ | i
  · dsimp only [μ]; rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; decide
  · dsimp only [μ]; rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; decide
  · dsimp only [μ]; rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; decide
  · dsimp only [μ]; rw [ite_eq_right (by decide), rowLen_ofRowLensFin_nat (by decide),
      rowLen_ofRowLensFin_nat (by decide)]; rfl
  · dsimp only [μ]; rw [ite_eq_right (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

/-- Additive skew interval identity for $\mu = (3, 2, 2, 1)$, $\lambda = (5, 5, 4, 2, 2)$, and
$r = 3$:
$P_{(3, 2, 2, 1), (5, 5, 4, 2, 2)}(y) = P_{(3, 2, 2, 1), (5, 5, 3, 2, 2)}(y) +
P_{(4, 4, 4, 1), (5, 5, 4, 2, 2)}(y)$. -/
theorem skewIntervalPoly_example_sum :
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) =
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) +
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![4, 4, 4, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) := by
  set lam := YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hlt : lam.rowLen 3 < lam.rowLen 2 := by
    dsimp only [lam]
    rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]
    decide
  rw [skewIntervalPoly_eq_add_leftArrow_rightArrow (by decide : 1 ≤ 3) hlt,
    leftArrowDiagram_example_sum, rightArrowDiagram_example_sum]

/-- Disproof of the literal displayed typo in the additive example: replacing
$\overrightarrow{\mu} = (4, 4, 4, 1)$ by $(3, 3, 3, 1)$ double-counts partitions of size $10$
such as $(3, 3, 3, 1)$. -/
theorem skewIntervalPoly_example_sum_typo_ne :
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) ≠
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) +
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![3, 3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) := by
  intro heq
  rw [skewIntervalPoly_example_sum, add_right_inj] at heq
  set μ₄ := YoungDiagram.ofRowLensFin ![4, 4, 4, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set μ₃ := YoungDiagram.ofRowLensFin ![3, 3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set lam := YoungDiagram.ofRowLensFin ![5, 5, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 10) heq
  rw [coeff_skewIntervalPoly, coeff_skewIntervalPoly] at hc
  have hμ₄_card : μ₄.card = 13 := by
    dsimp only [μ₄]; simp [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_four]
  have hzero : ((Finset.Icc μ₄ lam).filter fun ν ↦ ν.card = 10) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hν
    have hge : 13 ≤ ν.card := hμ₄_card ▸ Finset.card_le_card (Finset.mem_Icc.mp hmem).1
    omega
  have hμ₃_le : μ₃ ≤ lam := by
    rw [YoungDiagram.le_iff_forall_rowLen_le]
    intro i; dsimp only [μ₃, lam]
    rcases i with _ | _ | _ | _ | i
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; decide
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; exact Nat.zero_le _
  have hμ₃_mem : μ₃ ∈ (Finset.Icc μ₃ lam).filter fun ν ↦ ν.card = 10 := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hμ₃_le⟩, ?_⟩
    dsimp only [μ₃]; simp [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_four]
  have hpos : 0 < ((Finset.Icc μ₃ lam).filter fun ν ↦ ν.card = 10).card :=
    Finset.card_pos.mpr ⟨μ₃, hμ₃_mem⟩
  rw [hzero, Finset.card_empty, Nat.cast_zero] at hc
  exact (Nat.cast_pos.mpr hpos).ne hc

/-! ### 3. Subpartitions $\lambda(r)$ and $\lambda(r)^c$ and Multiplicative Recursion -/

/-- Upper subpartition $\lambda(r) = (\lambda_1, \dots, \lambda_r)$ keeping the first `r` rows of
`lam`. -/
def takeRows (lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  mkDiagram (fun i : Fin r ↦ lam.rowLen i.1) fun i j hij ↦ lam.rowLen_anti i.1 j.1 hij

/-- Unfolding characterization of `takeRows`. -/
theorem takeRows_def (lam : YoungDiagram) (r : ℕ) :
    takeRows lam r =
      mkDiagram (fun i : Fin r ↦ lam.rowLen i.1)
        fun i j hij ↦ lam.rowLen_anti i.1 j.1 hij := by rfl

/-- Row lengths of `takeRows lam r`. -/
@[simp, grind =]
theorem rowLen_takeRows (lam : YoungDiagram) (r i : ℕ) :
    (takeRows lam r).rowLen i = if i < r then lam.rowLen i else 0 := by
  rw [takeRows_def]
  split_ifs with hi
  · exact rowLen_mkDiagram hi
  · exact rowLen_mkDiagram_ge (Nat.not_lt.mp hi)

/-- Taking `0` rows produces `⊥`. -/
@[simp, grind =]
theorem takeRows_zero (lam : YoungDiagram) : takeRows lam 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Taking rows of `⊥` produces `⊥`. -/
@[simp, grind =]
theorem takeRows_bot (r : ℕ) : takeRows ⊥ r = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Taking at least `lam.colLen 0` rows leaves `lam` unchanged. -/
theorem takeRows_of_colLen_le {lam : YoungDiagram} {r : ℕ} (h : lam.colLen 0 ≤ r) :
    takeRows lam r = lam := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_takeRows]
  split_ifs with hi
  · rfl
  · exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (Nat.not_lt.mp hi))).symm

/-- `takeRows lam r` has column-0 length `min (lam.colLen 0) r`. -/
@[simp, grind =]
theorem colLen_zero_takeRows (lam : YoungDiagram) (r : ℕ) :
    (takeRows lam r).colLen 0 = min (lam.colLen 0) r := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · by_contra hgt
    have hmem := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt))
    rw [rowLen_takeRows, YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl, ite_self] at hmem
    omega
  · rw [takeRows_def]; exact colLen_zero_mkDiagram_le _ _
  · rcases Nat.eq_zero_or_pos (min (lam.colLen 0) r) with h0 | hpos
    · omega
    · set m := min (lam.colLen 0) r
      have hm1 : m - 1 < lam.colLen 0 := by omega
      have hm2 : m - 1 < r := by omega
      have hrow : 0 < (takeRows lam r).rowLen (m - 1) := by
        rw [rowLen_takeRows, ite_eq_left hm2]
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hm1)
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hrow)
      omega

/-- Monotonicity of `takeRows` in the diagram argument. -/
theorem takeRows_mono {μ lam : YoungDiagram} (h : μ ≤ lam) (r : ℕ) :
    takeRows μ r ≤ takeRows lam r := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i; simp only [rowLen_takeRows]
  split_ifs
  · exact YoungDiagram.rowLen_le_of_le h i
  · exact le_rfl

/-- Complementary lower subpartition $\lambda(r)^c = (\lambda_{r+1}, \dots, \lambda_k)$ obtained
by dropping the first `r` rows of `lam`. -/
def dropRows (lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  mkDiagram (fun i : Fin (lam.colLen 0 - r) ↦ lam.rowLen (r + i.1))
    fun i j hij ↦ lam.rowLen_anti (r + i.1) (r + j.1) (Nat.add_le_add_left hij r)

/-- Unfolding characterization of `dropRows`. -/
theorem dropRows_def (lam : YoungDiagram) (r : ℕ) :
    dropRows lam r =
      mkDiagram (fun i : Fin (lam.colLen 0 - r) ↦ lam.rowLen (r + i.1))
        fun i j hij ↦ lam.rowLen_anti (r + i.1) (r + j.1) (Nat.add_le_add_left hij r) := by rfl

/-- Row lengths of `dropRows lam r` shift the row index by `r`. -/
@[simp, grind =]
theorem rowLen_dropRows (lam : YoungDiagram) (r i : ℕ) :
    (dropRows lam r).rowLen i = lam.rowLen (r + i) := by
  rw [dropRows_def]
  by_cases hi : i < lam.colLen 0 - r
  · exact rowLen_mkDiagram hi
  · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- Dropping `0` rows leaves `lam` unchanged. -/
@[simp, grind =]
theorem dropRows_zero (lam : YoungDiagram) : dropRows lam 0 = lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Dropping rows of `⊥` produces `⊥`. -/
@[simp, grind =]
theorem dropRows_bot (r : ℕ) : dropRows ⊥ r = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Dropping at least `lam.colLen 0` rows produces `⊥`. -/
theorem dropRows_of_colLen_le {lam : YoungDiagram} {r : ℕ} (h : lam.colLen 0 ≤ r) :
    dropRows lam r = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_dropRows, YoungDiagram.rowLen_bot,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)])

/-- `dropRows lam r` has column-0 length `lam.colLen 0 - r`. -/
@[simp, grind =]
theorem colLen_zero_dropRows (lam : YoungDiagram) (r : ℕ) :
    (dropRows lam r).colLen 0 = lam.colLen 0 - r := by
  refine le_antisymm ?_ ?_
  · rw [dropRows_def]; exact colLen_zero_mkDiagram_le _ _
  · rcases Nat.eq_zero_or_pos (lam.colLen 0 - r) with h0 | hpos
    · omega
    · have hlt : r + (lam.colLen 0 - r - 1) < lam.colLen 0 := by omega
      have hrow : 0 < (dropRows lam r).rowLen (lam.colLen 0 - r - 1) := by
        rw [rowLen_dropRows]
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hrow)
      omega

/-- Monotonicity of `dropRows` in the diagram argument. -/
theorem dropRows_mono {μ lam : YoungDiagram} (h : μ ≤ lam) (r : ℕ) :
    dropRows μ r ≤ dropRows lam r := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i; simp only [rowLen_dropRows]
  exact YoungDiagram.rowLen_le_of_le h (r + i)

/-- Cell count decomposes additively across `takeRows` and `dropRows`:
$|\lambda(r)| + |\lambda(r)^c| = |\lambda|$. -/
@[simp, grind =]
theorem card_takeRows_add_card_dropRows (lam : YoungDiagram) (r : ℕ) :
    (takeRows lam r).card + (dropRows lam r).card = lam.card := by
  set N := max r (lam.colLen 0)
  have htake : (takeRows lam r).card = ∑ i ∈ Finset.range r, lam.rowLen i := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (N := r) (takeRows lam r)
      (by rw [colLen_zero_takeRows]; exact min_le_right _ _)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [rowLen_takeRows, ite_eq_left (Finset.mem_range.mp hi)]
  have hdrop : (dropRows lam r).card = ∑ i ∈ Finset.range (N - r), lam.rowLen (r + i) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (N := N - r) (dropRows lam r)
      (by rw [colLen_zero_dropRows]; exact Nat.sub_le_sub_right (le_max_right _ _) r)]
    exact Finset.sum_congr rfl fun i _ ↦ rowLen_dropRows lam r i
  have hfull : lam.card = ∑ i ∈ Finset.range N, lam.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen (N := N) lam (le_max_right _ _)
  have hsplit := Finset.sum_range_add (fun i ↦ lam.rowLen i) r (N - r)
  rw [show r + (N - r) = N by omega] at hsplit
  rw [htake, hdrop, hfull, hsplit]

private def appendRows {r : ℕ} (ν₁ ν₂ : YoungDiagram)
    (hjoin : ∀ i j : Fin (r + ν₂.colLen 0), i ≤ j →
      (if j.1 < r then ν₁.rowLen j.1 else ν₂.rowLen (j.1 - r)) ≤
        (if i.1 < r then ν₁.rowLen i.1 else ν₂.rowLen (i.1 - r))) : YoungDiagram :=
  mkDiagram (fun i : Fin (r + ν₂.colLen 0) ↦
    if i.1 < r then ν₁.rowLen i.1 else ν₂.rowLen (i.1 - r)) hjoin

private theorem rowLen_appendRows {r : ℕ} {ν₁ ν₂ : YoungDiagram}
    (hjoin : ∀ i j : Fin (r + ν₂.colLen 0), i ≤ j →
      (if j.1 < r then ν₁.rowLen j.1 else ν₂.rowLen (j.1 - r)) ≤
        (if i.1 < r then ν₁.rowLen i.1 else ν₂.rowLen (i.1 - r))) (i : ℕ) :
    (appendRows ν₁ ν₂ hjoin).rowLen i =
      if i < r then ν₁.rowLen i else ν₂.rowLen (i - r) := by
  rw [appendRows]
  by_cases hi : i < r + ν₂.colLen 0
  · exact rowLen_mkDiagram hi
  · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi), ite_eq_right (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

private theorem antitone_appendRows_of_mem_Icc {μ lam ν₁ ν₂ : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (heq : μ.rowLen (r - 1) = lam.rowLen (r - 1))
    (hν₁ : ν₁ ∈ Finset.Icc (takeRows μ r) (takeRows lam r))
    (hν₂ : ν₂ ∈ Finset.Icc (dropRows μ r) (dropRows lam r)) :
    ∀ i j : Fin (r + ν₂.colLen 0), i ≤ j →
      (if j.1 < r then ν₁.rowLen j.1 else ν₂.rowLen (j.1 - r)) ≤
        (if i.1 < r then ν₁.rowLen i.1 else ν₂.rowLen (i.1 - r)) := by
  intro i j hij
  have hij_val : i.1 ≤ j.1 := hij
  split_ifs with hj hi hi
  · exact ν₁.rowLen_anti i.1 j.1 hij_val
  · omega
  · have hlo : μ.rowLen (r - 1) ≤ ν₁.rowLen (r - 1) := by
      have h := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp hν₁).1 (r - 1)
      rwa [rowLen_takeRows, ite_eq_left (by omega)] at h
    have hhi : ν₂.rowLen 0 ≤ lam.rowLen r := by
      have h := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp hν₂).2 0
      rwa [rowLen_dropRows, add_zero] at h
    calc ν₂.rowLen (j.1 - r) ≤ ν₂.rowLen 0 := ν₂.rowLen_anti 0 (j.1 - r) (Nat.zero_le _)
      _ ≤ lam.rowLen r := hhi
      _ ≤ lam.rowLen (r - 1) := lam.rowLen_anti (r - 1) r (by omega)
      _ = μ.rowLen (r - 1) := heq.symm
      _ ≤ ν₁.rowLen (r - 1) := hlo
      _ ≤ ν₁.rowLen i.1 := ν₁.rowLen_anti i.1 (r - 1) (by omega)
  · exact ν₂.rowLen_anti (i.1 - r) (j.1 - r) (by omega)

/-- **Poset isomorphism for subpartition intervals**: when $1 \le r$ and $\mu_r = \lambda_r$, the
map $\nu \mapsto (\nu(r), \nu(r)^c)$ is an order isomorphism
$[\mu, \lambda] \simeq_o [\mu(r), \lambda(r)] \times [\mu(r)^c, \lambda(r)^c]$. -/
def iccSubpartitionOrderIso {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (heq : μ.rowLen (r - 1) = lam.rowLen (r - 1)) :
    {ν : YoungDiagram // ν ∈ Finset.Icc μ lam} ≃o
      {ν₁ : YoungDiagram // ν₁ ∈ Finset.Icc (takeRows μ r) (takeRows lam r)} ×
        {ν₂ : YoungDiagram // ν₂ ∈ Finset.Icc (dropRows μ r) (dropRows lam r)} where
  toFun ν :=
    ⟨⟨takeRows ν.1 r, Finset.mem_Icc.mpr ⟨takeRows_mono (Finset.mem_Icc.mp ν.2).1 r,
        takeRows_mono (Finset.mem_Icc.mp ν.2).2 r⟩⟩,
     ⟨dropRows ν.1 r, Finset.mem_Icc.mpr ⟨dropRows_mono (Finset.mem_Icc.mp ν.2).1 r,
        dropRows_mono (Finset.mem_Icc.mp ν.2).2 r⟩⟩⟩
  invFun p :=
    ⟨appendRows p.1.1 p.2.1 (antitone_appendRows_of_mem_Icc hr heq p.1.2 p.2.2), by
      rw [Finset.mem_Icc]
      obtain ⟨h₁lo, h₁hi⟩ := Finset.mem_Icc.mp p.1.2
      obtain ⟨h₂lo, h₂hi⟩ := Finset.mem_Icc.mp p.2.2
      refine ⟨YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_,
        YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_⟩
      · rw [rowLen_appendRows]
        split_ifs with hi
        · have h := YoungDiagram.rowLen_le_of_le h₁lo i
          rwa [rowLen_takeRows, ite_eq_left hi] at h
        · have h := YoungDiagram.rowLen_le_of_le h₂lo (i - r)
          rwa [rowLen_dropRows, show r + (i - r) = i by omega] at h
      · rw [rowLen_appendRows]
        split_ifs with hi
        · have h := YoungDiagram.rowLen_le_of_le h₁hi i
          rwa [rowLen_takeRows, ite_eq_left hi] at h
        · have h := YoungDiagram.rowLen_le_of_le h₂hi (i - r)
          rwa [rowLen_dropRows, show r + (i - r) = i by omega] at h⟩
  left_inv ν := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_appendRows]
    split_ifs with hi
    · rw [rowLen_takeRows, ite_eq_left hi]
    · rw [rowLen_dropRows, show r + (i - r) = i by omega]
  right_inv p := by
    obtain ⟨⟨ν₁, hν₁⟩, ⟨ν₂, hν₂⟩⟩ := p
    have hcol₁ : ν₁.colLen 0 ≤ r := by
      have h := YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp hν₁).2 0
      rw [colLen_zero_takeRows] at h
      exact h.trans (min_le_right _ _)
    refine Prod.ext (Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
      (Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
    · rw [rowLen_takeRows]
      split_ifs with hi
      · rw [rowLen_appendRows, ite_eq_left hi]
      · exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₁.trans (Nat.not_lt.mp hi))).symm
    · rw [rowLen_dropRows, rowLen_appendRows, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  map_rel_iff' {ν₁ ν₂} := by
    change (takeRows ν₁.1 r ≤ takeRows ν₂.1 r ∧ dropRows ν₁.1 r ≤ dropRows ν₂.1 r) ↔
      ν₁.1 ≤ ν₂.1
    refine ⟨fun ⟨h₁, h₂⟩ ↦ YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_,
      fun h ↦ ⟨takeRows_mono h r, dropRows_mono h r⟩⟩
    by_cases hi : i < r
    · have h := YoungDiagram.rowLen_le_of_le h₁ i
      rwa [rowLen_takeRows, rowLen_takeRows, ite_eq_left hi, ite_eq_left hi] at h
    · have h := YoungDiagram.rowLen_le_of_le h₂ (i - r)
      rwa [rowLen_dropRows, rowLen_dropRows, show r + (i - r) = i by omega] at h

/-- Underlying bijection of `iccSubpartitionOrderIso`. -/
def iccSubpartitionEquiv {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (heq : μ.rowLen (r - 1) = lam.rowLen (r - 1)) :
    {ν : YoungDiagram // ν ∈ Finset.Icc μ lam} ≃
      {ν₁ : YoungDiagram // ν₁ ∈ Finset.Icc (takeRows μ r) (takeRows lam r)} ×
        {ν₂ : YoungDiagram // ν₂ ∈ Finset.Icc (dropRows μ r) (dropRows lam r)} :=
  (iccSubpartitionOrderIso hr heq).toEquiv

/-- **Multiplicative recursion for skew interval polynomials**: if $1 \le r$ and
$\mu_r = \lambda_r$, then
$P_{\mu, \lambda}(y) = P_{\mu(r), \lambda(r)}(y) \cdot P_{\mu(r)^c, \lambda(r)^c}(y)$ in `ℤ[X]`. -/
theorem skewIntervalPoly_eq_mul_takeRows_dropRows {μ lam : YoungDiagram} {r : ℕ}
    (hr : 1 ≤ r) (heq : μ.rowLen (r - 1) = lam.rowLen (r - 1)) :
    skewIntervalPoly μ lam =
      skewIntervalPoly (takeRows μ r) (takeRows lam r) *
        skewIntervalPoly (dropRows μ r) (dropRows lam r) := by
  rw [skewIntervalPoly_def, skewIntervalPoly_def, skewIntervalPoly_def, Finset.sum_mul_sum,
    ← Finset.sum_product', ← Finset.sum_attach (Finset.Icc μ lam),
    ← Finset.sum_attach (Finset.Icc (takeRows μ r) (takeRows lam r) ×ˢ
      Finset.Icc (dropRows μ r) (dropRows lam r))]
  let eProd :
      {ν₁ : YoungDiagram // ν₁ ∈ Finset.Icc (takeRows μ r) (takeRows lam r)} ×
        {ν₂ : YoungDiagram // ν₂ ∈ Finset.Icc (dropRows μ r) (dropRows lam r)} ≃
      {p : YoungDiagram × YoungDiagram //
        p ∈ Finset.Icc (takeRows μ r) (takeRows lam r) ×ˢ
          Finset.Icc (dropRows μ r) (dropRows lam r)} :=
    ⟨fun p ↦ ⟨(p.1.1, p.2.1), Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩⟩,
     fun q ↦ (⟨q.1.1, (Finset.mem_product.mp q.2).1⟩, ⟨q.1.2, (Finset.mem_product.mp q.2).2⟩),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv ((iccSubpartitionEquiv hr heq).trans eProd)
    (fun ν ↦ (Polynomial.X : ℤ[X]) ^ ν.1.card)
    (fun q ↦ (Polynomial.X : ℤ[X]) ^ q.1.1.card * (Polynomial.X : ℤ[X]) ^ q.1.2.card) fun ν ↦ ?_
  have h1 : (((iccSubpartitionEquiv hr heq).trans eProd) ν).1.1 = takeRows ν.1 r := rfl
  have h2 : (((iccSubpartitionEquiv hr heq).trans eProd) ν).1.2 = dropRows ν.1 r := rfl
  rw [h1, h2, ← pow_add, card_takeRows_add_card_dropRows]

/-- Multiplicative skew interval identity for $\mu = (4, 3, 3, 2, 1)$,
$\lambda = (5, 4, 3, 3, 2, 2)$, and $r = 3$:
$P_{(4, 3, 3, 2, 1), (5, 4, 3, 3, 2, 2)}(y) = P_{(4, 3, 3), (5, 4, 3)}(y) \cdot
P_{(2, 1), (3, 2, 2)}(y)$. -/
theorem skewIntervalPoly_example_product :
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![4, 3, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 4, 3, 3, 2, 2]
        (Fin.antitone_iff_succ_le.mpr (by decide))) =
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![4, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![5, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))) *
    skewIntervalPoly
      (YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (YoungDiagram.ofRowLensFin ![3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) := by
  set μ := YoungDiagram.ofRowLensFin ![4, 3, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set lam :=
    YoungDiagram.ofRowLensFin ![5, 4, 3, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have heq : μ.rowLen 2 = lam.rowLen 2 := by
    dsimp only [μ, lam]
    rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
  rw [skewIntervalPoly_eq_mul_takeRows_dropRows (by decide : 1 ≤ 3) heq]
  have htμ : takeRows μ 3 =
      YoungDiagram.ofRowLensFin ![4, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_takeRows]; dsimp only [μ]
    rcases i with _ | _ | _ | i
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_right (by omega),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  have htlam : takeRows lam 3 =
      YoungDiagram.ofRowLensFin ![5, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_takeRows]; dsimp only [lam]
    rcases i with _ | _ | _ | i
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_right (by omega),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  have hdμ : dropRows μ 3 =
      YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_dropRows]; dsimp only [μ]
    rcases i with _ | _ | i
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  have hdlam : dropRows lam 3 =
      YoungDiagram.ofRowLensFin ![3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_dropRows]; dsimp only [lam]
    rcases i with _ | _ | _ | i
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  rw [htμ, htlam, hdμ, hdlam]

/-! ### 4. Row Decrement $\rho$, Partition Bijections, Shift Identity, and Combined Recursion -/

/-- Row decrement operator $\rho(\lambda) = (\lambda_1 - 1, \lambda_2 - 1, \dots)$ removing the
first column of `lam`. -/
def rowDecrement (lam : YoungDiagram) : YoungDiagram :=
  mkDiagram (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.1 - 1)
    fun i j hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti i.1 j.1 hij) 1

/-- Unfolding characterization of `rowDecrement`. -/
theorem rowDecrement_def (lam : YoungDiagram) :
    rowDecrement lam =
      mkDiagram (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.1 - 1)
        fun i j hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti i.1 j.1 hij) 1 := by rfl

/-- Row lengths of `rowDecrement lam` subtract `1` from each row length. -/
@[simp, grind =]
theorem rowLen_rowDecrement (lam : YoungDiagram) (i : ℕ) :
    (rowDecrement lam).rowLen i = lam.rowLen i - 1 := by
  rw [rowDecrement_def]
  by_cases hi : i < lam.colLen 0
  · exact rowLen_mkDiagram hi
  · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)]

/-- Iterated row decrement $\rho^m(\lambda)$ subtracts `m` from every row length. -/
@[simp, grind =]
theorem rowLen_iterate_rowDecrement (m : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (rowDecrement^[m] lam).rowLen i = lam.rowLen i - m := by
  induction m generalizing lam with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, rowLen_rowDecrement]; omega

/-- Row decrement of `⊥` is `⊥`. -/
@[simp, grind =]
theorem rowDecrement_bot : rowDecrement ⊥ = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- `rowDecrement lam` has column-0 length at most `lam.colLen 0`. -/
theorem colLen_zero_rowDecrement_le (lam : YoungDiagram) :
    (rowDecrement lam).colLen 0 ≤ lam.colLen 0 := by
  rw [rowDecrement_def]; exact colLen_zero_mkDiagram_le _ _

/-- Iterated `rowDecrement` has column-0 length at most `lam.colLen 0`. -/
theorem colLen_zero_iterate_rowDecrement_le (m : ℕ) (lam : YoungDiagram) :
    (rowDecrement^[m] lam).colLen 0 ≤ lam.colLen 0 := by
  induction m generalizing lam with
  | zero => exact le_rfl
  | succ m ih => exact (ih (rowDecrement lam)).trans (colLen_zero_rowDecrement_le lam)

/-- Inverse construction adding `m` cells to each of the first `k` rows of `lam` (and setting
rows `i ≥ k` to `0`). -/
def rowAddRect (k m : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  mkDiagram (fun i : Fin k ↦ lam.rowLen i.1 + m)
    fun i j hij ↦ Nat.add_le_add_right (lam.rowLen_anti i.1 j.1 hij) m

/-- Unfolding characterization of `rowAddRect`. -/
theorem rowAddRect_def (k m : ℕ) (lam : YoungDiagram) :
    rowAddRect k m lam =
      mkDiagram (fun i : Fin k ↦ lam.rowLen i.1 + m)
        fun i j hij ↦ Nat.add_le_add_right (lam.rowLen_anti i.1 j.1 hij) m := by rfl

/-- Row lengths of `rowAddRect k m lam`. -/
@[simp, grind =]
theorem rowLen_rowAddRect (k m : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (rowAddRect k m lam).rowLen i = if i < k then lam.rowLen i + m else 0 := by
  rw [rowAddRect_def]
  split_ifs with hi
  · exact rowLen_mkDiagram hi
  · exact rowLen_mkDiagram_ge (Nat.not_lt.mp hi)

/-- For `1 ≤ k` and `2 ≤ m`, `rowDecrement` defines a bijection
$\rho : \Lambda(k, m) \xrightarrow{\sim} \Lambda(k, m - 1)$. -/
def partitionsOfLenLastEquivPred {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    PartitionsOfLenLast k m ≃ PartitionsOfLenLast k (m - 1) where
  toFun lam :=
    ⟨rowDecrement lam.1, by
      obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp lam.2
      rw [mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · rw [rowLen_rowDecrement]
        have hge : lam.1.rowLen (k - 1) ≤ lam.1.rowLen i := lam.1.rowLen_anti i (k - 1) (by omega)
        omega
      · rw [rowLen_rowDecrement, (colLen_zero_eq_iff_rowLen.mp hlen).2 i hi]
      · rw [rowLen_rowDecrement, hlast]⟩
  invFun μ :=
    ⟨rowAddRect k 1 μ.1, by
      obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp μ.2
      rw [mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · rw [rowLen_rowAddRect, ite_eq_left hi]; omega
      · rw [rowLen_rowAddRect, ite_eq_right (Nat.not_lt.mpr hi)]
      · rw [rowLen_rowAddRect, ite_eq_left (by omega : k - 1 < k), hlast]; omega⟩
  left_inv lam := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp lam.2
    rw [rowLen_rowAddRect]
    split_ifs with hi
    · rw [rowLen_rowDecrement]
      have hge : lam.1.rowLen (k - 1) ≤ lam.1.rowLen i := lam.1.rowLen_anti i (k - 1) (by omega)
      omega
    · exact (colLen_zero_eq_iff_rowLen.mp hlen).2 i (Nat.not_lt.mp hi) |>.symm
  right_inv μ := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hlen, _⟩ := mem_partitionsOfLenLast_iff.mp μ.2
    rw [rowLen_rowDecrement, rowLen_rowAddRect]
    split_ifs with hi
    · omega
    · exact (colLen_zero_eq_iff_rowLen.mp hlen).2 i (Nat.not_lt.mp hi) |>.symm

/-- `partitionsOfLenLastEquivPred` acts as `rowDecrement` on the underlying diagram. -/
@[simp]
theorem coe_partitionsOfLenLastEquivPred_apply {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (lam : PartitionsOfLenLast k m) :
    (partitionsOfLenLastEquivPred hk hm lam : YoungDiagram) = rowDecrement lam.1 := by rfl

/-- For `1 ≤ k` and `1 ≤ m`, iterated row decrement $\rho^m$ defines a bijection
$\Lambda(k, m) \xrightarrow{\sim} \{\mu \mid \mu.\mathrm{colLen}\ 0 < k\} =
\bigsqcup_{k' < k} \Lambda(k')$. -/
def partitionsOfLenLastEquivColLenLt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    PartitionsOfLenLast k m ≃ {μ : YoungDiagram // μ.colLen 0 < k} where
  toFun lam :=
    ⟨rowDecrement^[m] lam.1, by
      obtain ⟨_, hlast⟩ := mem_partitionsOfLenLast_iff.mp lam.2
      by_contra hge
      have hmem : (k - 1, 0) ∈ rowDecrement^[m] lam.1 :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_iterate_rowDecrement, hlast, Nat.sub_self] at hpos
      omega⟩
  invFun μ :=
    ⟨rowAddRect k m μ.1, by
      rw [mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · rw [rowLen_rowAddRect, ite_eq_left hi]; omega
      · rw [rowLen_rowAddRect, ite_eq_right (Nat.not_lt.mpr hi)]
      · rw [rowLen_rowAddRect, ite_eq_left (by omega : k - 1 < k),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), zero_add]⟩
  left_inv lam := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp lam.2
    rw [rowLen_rowAddRect]
    split_ifs with hi
    · rw [rowLen_iterate_rowDecrement]
      have hge : lam.1.rowLen (k - 1) ≤ lam.1.rowLen i := lam.1.rowLen_anti i (k - 1) (by omega)
      omega
    · exact (colLen_zero_eq_iff_rowLen.mp hlen).2 i (Nat.not_lt.mp hi) |>.symm
  right_inv μ := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_iterate_rowDecrement, rowLen_rowAddRect]
    split_ifs with hi
    · omega
    · rw [Nat.zero_sub, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- `partitionsOfLenLastEquivColLenLt` acts as `rowDecrement^[m]` on the underlying diagram. -/
@[simp]
theorem coe_partitionsOfLenLastEquivColLenLt_apply {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (lam : PartitionsOfLenLast k m) :
    (partitionsOfLenLastEquivColLenLt hk hm lam : YoungDiagram) = rowDecrement^[m] lam.1 := by rfl

/-- Bijection $\Lambda(k, 1) \xrightarrow{\sim} \Lambda(k - 1)$ sending $\lambda \mapsto
\lambda(k - 1)$ for $1 \le k$. -/
def partitionsOfLenLastOneEquiv {k : ℕ} (hk : 1 ≤ k) :
    PartitionsOfLenLast k 1 ≃ PartitionsOfLen (k - 1) where
  toFun lam :=
    ⟨takeRows lam.1 (k - 1), by
      rw [mem_partitionsOfLen_iff, colLen_zero_takeRows,
        (mem_partitionsOfLenLast_iff.mp lam.2).1]; omega⟩
  invFun μ :=
    ⟨mkDiagram (fun i : Fin k ↦ if i.1 < k - 1 then μ.1.rowLen i.1 else 1)
        (fun i j hij ↦ by
          have hij_val : i.1 ≤ j.1 := hij
          have hpos := (mem_partitionsOfLen_iff_rowLen.mp μ.2).1
          split_ifs with hj hi hi
          · exact μ.1.rowLen_anti i.1 j.1 hij_val
          · omega
          · exact hpos i.1 hi
          · exact le_rfl), by
      rw [mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
      have hpos := (mem_partitionsOfLen_iff_rowLen.mp μ.2).1
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩, ?_⟩
      · rw [rowLen_mkDiagram hi]; dsimp only
        split_ifs with hik
        · exact hpos i hik
        · exact le_rfl
      · rw [rowLen_mkDiagram (by omega : k - 1 < k)]; dsimp only
        rw [ite_eq_right (Nat.lt_irrefl _)]⟩
  left_inv lam := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp lam.2
    by_cases hi : i < k
    · rw [rowLen_mkDiagram hi]; dsimp only
      split_ifs with hik
      · rw [rowLen_takeRows, ite_eq_left hik]
      · have heq : i = k - 1 := by omega
        rw [heq, hlast]
    · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi),
        (colLen_zero_eq_iff_rowLen.mp hlen).2 i (Nat.not_lt.mp hi)]
  right_inv μ := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    dsimp only
    rw [rowLen_takeRows]
    by_cases hi : i < k - 1
    · rw [ite_eq_left hi, rowLen_mkDiagram (by omega : i < k)]; dsimp only
      rw [ite_eq_left hi]
    · rw [ite_eq_right hi, (mem_partitionsOfLen_iff_rowLen.mp μ.2).2 i (Nat.not_lt.mp hi)]

/-- `partitionsOfLenLastOneEquiv` acts as `takeRows · (k - 1)` on the underlying diagram. -/
@[simp]
theorem coe_partitionsOfLenLastOneEquiv_apply {k : ℕ} (hk : 1 ≤ k)
    (lam : PartitionsOfLenLast k 1) :
    (partitionsOfLenLastOneEquiv hk lam : YoungDiagram) = takeRows lam.1 (k - 1) := by rfl

/-- Poset isomorphism $[(m^k), \lambda] \simeq_o [\emptyset, \rho^m(\lambda)]$ when
$(m^k) \le \lambda$ and $\lambda.\mathrm{colLen}\ 0 \le k$. -/
def iccRectDiagramOrderIso {k m : ℕ} {lam : YoungDiagram}
    (hle : rectDiagram k m ≤ lam) (hlen : lam.colLen 0 ≤ k) :
    {ν : YoungDiagram // ν ∈ Finset.Icc (rectDiagram k m) lam} ≃o
      {ν' : YoungDiagram // ν' ∈ Finset.Icc (⊥ : YoungDiagram) (rowDecrement^[m] lam)} where
  toFun ν :=
    ⟨rowDecrement^[m] ν.1, Finset.mem_Icc.mpr ⟨bot_le,
      YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
        rw [rowLen_iterate_rowDecrement, rowLen_iterate_rowDecrement]
        exact Nat.sub_le_sub_right (YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp ν.2).2 i) m⟩⟩
  invFun ν' :=
    ⟨rowAddRect k m ν'.1, Finset.mem_Icc.mpr
      ⟨YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
        rw [rowLen_rectDiagram, rowLen_rowAddRect]
        split_ifs <;> omega,
       YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
        rw [rowLen_rowAddRect]
        split_ifs with hi
        · have hle' := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp ν'.2).2 i
          rw [rowLen_iterate_rowDecrement] at hle'
          have hlo := YoungDiagram.rowLen_le_of_le hle i
          rw [rowLen_rectDiagram, ite_eq_left hi] at hlo
          omega
        · exact Nat.zero_le _⟩⟩
  left_inv ν := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hνlo, hνhi⟩ := Finset.mem_Icc.mp ν.2
    rw [rowLen_rowAddRect]
    split_ifs with hi
    · rw [rowLen_iterate_rowDecrement]
      have hlo := YoungDiagram.rowLen_le_of_le hνlo i
      rw [rowLen_rectDiagram, ite_eq_left hi] at hlo
      omega
    · have hcol : ν.1.colLen 0 ≤ k := (YoungDiagram.colLen_le_of_le hνhi 0).trans hlen
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hi))).symm
  right_inv ν' := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_iterate_rowDecrement, rowLen_rowAddRect]
    split_ifs with hi
    · omega
    · have hcol : ν'.1.colLen 0 ≤ k :=
        (YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp ν'.2).2 0).trans
          ((colLen_zero_iterate_rowDecrement_le m lam).trans hlen)
      rw [Nat.zero_sub, YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hi))]
  map_rel_iff' {ν₁ ν₂} := by
    change rowDecrement^[m] ν₁.1 ≤ rowDecrement^[m] ν₂.1 ↔ ν₁.1 ≤ ν₂.1
    refine ⟨fun h ↦ YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_,
      fun h ↦ YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_⟩
    · by_cases hi : i < k
      · have hle' := YoungDiagram.rowLen_le_of_le h i
        rw [rowLen_iterate_rowDecrement, rowLen_iterate_rowDecrement] at hle'
        have hlo₁ := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp ν₁.2).1 i
        have hlo₂ := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp ν₂.2).1 i
        rw [rowLen_rectDiagram, ite_eq_left hi] at hlo₁ hlo₂
        omega
      · have hcol₁ : ν₁.1.colLen 0 ≤ k :=
          (YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp ν₁.2).2 0).trans hlen
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₁.trans (Nat.not_lt.mp hi))]
        exact Nat.zero_le _
    · rw [rowLen_iterate_rowDecrement, rowLen_iterate_rowDecrement]
      exact Nat.sub_le_sub_right (YoungDiagram.rowLen_le_of_le h i) m

/-- **Rectangular shift identity**: if $(m^k) \le \lambda$ and $\lambda.\mathrm{colLen}\ 0 \le k$,
then $P_{(m^k), \lambda}(y) = y^{m k} P_{\rho^m(\lambda)}(y)$ in `ℤ[X]`. -/
theorem skewIntervalPoly_rectDiagram_left {k m : ℕ} {lam : YoungDiagram}
    (hle : rectDiagram k m ≤ lam) (hlen : lam.colLen 0 ≤ k) :
    skewIntervalPoly (rectDiagram k m) lam =
      Polynomial.X ^ (m * k) * intervalPoly (rowDecrement^[m] lam) := by
  rw [skewIntervalPoly_def, intervalPoly_eq_sum, Finset.mul_sum,
    ← Finset.sum_attach (Finset.Icc (rectDiagram k m) lam),
    ← Finset.sum_attach (Finset.Icc (⊥ : YoungDiagram) (rowDecrement^[m] lam))]
  refine Fintype.sum_equiv (iccRectDiagramOrderIso hle hlen).toEquiv
    (fun ν ↦ (Polynomial.X : ℤ[X]) ^ ν.1.card)
    (fun ν' ↦ (Polynomial.X : ℤ[X]) ^ (m * k) * (Polynomial.X : ℤ[X]) ^ ν'.1.card) fun ν ↦ ?_
  change (Polynomial.X : ℤ[X]) ^ ν.1.card =
    (Polynomial.X : ℤ[X]) ^ (m * k) * (Polynomial.X : ℤ[X]) ^ (rowDecrement^[m] ν.1).card
  rw [← pow_add]
  congr 1
  obtain ⟨hνlo, hνhi⟩ := Finset.mem_Icc.mp ν.2
  have hcol : ν.1.colLen 0 ≤ k := (YoungDiagram.colLen_le_of_le hνhi 0).trans hlen
  have hcol' : (rowDecrement^[m] ν.1).colLen 0 ≤ k :=
    (colLen_zero_iterate_rowDecrement_le m ν.1).trans hcol
  rw [YoungDiagram.card_eq_sum_range_rowLen ν.1 hcol,
    YoungDiagram.card_eq_sum_range_rowLen (rowDecrement^[m] ν.1) hcol']
  have hsum : ∑ i ∈ Finset.range k, ν.1.rowLen i =
      ∑ i ∈ Finset.range k, (m + (rowDecrement^[m] ν.1).rowLen i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [rowLen_iterate_rowDecrement]
    have hlo := YoungDiagram.rowLen_le_of_le hνlo i
    rw [rowLen_rectDiagram, ite_eq_left (Finset.mem_range.mp hi)] at hlo
    omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm k m]

/-- Rectangular shift identity specialized to $\lambda \in \Lambda(k, m)$. -/
theorem skewIntervalPoly_rectDiagram_of_mem_partitionsOfLenLast {k m : ℕ} {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLenLast k m) :
    skewIntervalPoly (rectDiagram k m) lam =
      Polynomial.X ^ (m * k) * intervalPoly (rowDecrement^[m] lam) := by
  obtain ⟨hlen, hlast⟩ := hlam
  refine skewIntervalPoly_rectDiagram_left (YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_)
    hlen.le
  rw [rowLen_rectDiagram]
  split_ifs with hi
  · exact hlast ▸ lam.rowLen_anti i (k - 1) (by omega)
  · exact Nat.zero_le _

/-- Interval polynomial decomposition for $\lambda \in \Lambda(k, 1)$ ($1 \le k$):
$P_\lambda(y) = P_{\lambda(k - 1)}(y) + y^k P_{\rho(\lambda)}(y)$. -/
theorem intervalPoly_of_mem_partitionsOfLenLast_one {k : ℕ} (hk : 1 ≤ k) {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLenLast k 1) :
    intervalPoly lam =
      intervalPoly (takeRows lam (k - 1)) + Polynomial.X ^ k * intervalPoly (rowDecrement lam) := by
  have ⟨hlen, hlast⟩ := hlam
  have hlt : lam.rowLen k < lam.rowLen (k - 1) := by
    rw [(colLen_zero_eq_iff_rowLen.mp hlen).2 k le_rfl, hlast]; exact Nat.zero_lt_one
  have hadd := skewIntervalPoly_eq_add_leftArrow_rightArrow (μ := ⊥) hk hlt
  have hleft : leftArrowDiagram lam k = takeRows lam (k - 1) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_leftArrowDiagram hk hlt, rowLen_takeRows]
    split_ifs with hi1 hi2 hi2
    · omega
    · subst hi1; rw [hlast]
    · rfl
    · exact (colLen_zero_eq_iff_rowLen.mp hlen).2 i (by omega)
  have hright : rightArrowDiagram ⊥ lam k = rectDiagram k 1 := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_rightArrowDiagram, rowLen_rectDiagram, YoungDiagram.rowLen_bot, hlast, zero_max]
  rw [skewIntervalPoly_bot_left, hleft, skewIntervalPoly_bot_left, hright,
    skewIntervalPoly_rectDiagram_of_mem_partitionsOfLenLast hlam, one_mul,
    Function.iterate_one] at hadd
  exact hadd

private def partialRowDecrement (lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  mkDiagram (fun i : Fin (lam.colLen 0) ↦ if i.1 < r then lam.rowLen i.1 else lam.rowLen i.1 - 1)
    fun i j hij ↦ by
      have hij_val : i.1 ≤ j.1 := hij
      split_ifs with hj hi hi
      · exact lam.rowLen_anti i.1 j.1 hij_val
      · omega
      · exact (Nat.sub_le _ _).trans (lam.rowLen_anti i.1 j.1 hij_val)
      · exact Nat.sub_le_sub_right (lam.rowLen_anti i.1 j.1 hij_val) 1

private theorem rowLen_partialRowDecrement (lam : YoungDiagram) (r i : ℕ) :
    (partialRowDecrement lam r).rowLen i =
      if i < r then lam.rowLen i else lam.rowLen i - 1 := by
  rw [partialRowDecrement]
  by_cases hi : i < lam.colLen 0
  · exact rowLen_mkDiagram hi
  · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi), ite_self]

/-- **Combined additive-multiplicative recursion for interval polynomials**: for $1 \le k$ and
$\lambda \in \Lambda(k)$,
$P_\lambda(y) = P_{\rho(\lambda)}(y) + P_{(\lambda_k)^k, \lambda}(y) +
\sum_{r=1}^{k-1} P_{(\lambda_r)^r, \lambda(r)}(y) \cdot P_{\rho(\lambda(r)^c)}(y)$. -/
theorem intervalPoly_eq_rowDecrement_add_sum {k : ℕ} (hk : 1 ≤ k) {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLen k) :
    intervalPoly lam =
      intervalPoly (rowDecrement lam) +
        skewIntervalPoly (rectDiagram k (lam.rowLen (k - 1))) lam +
        ∑ r ∈ Finset.Icc 1 (k - 1),
          skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
            intervalPoly (rowDecrement (dropRows lam r)) := by
  have hμ0 : partialRowDecrement lam 0 = rowDecrement lam :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [rowLen_partialRowDecrement, ite_eq_right (Nat.not_lt_zero i), rowLen_rowDecrement])
  have hμk : partialRowDecrement lam k = lam :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [rowLen_partialRowDecrement]
      split_ifs with hi
      · rfl
      · rw [(colLen_zero_eq_iff_rowLen.mp hlam).2 i (Nat.not_lt.mp hi)])
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      intervalPoly (partialRowDecrement lam r) =
        intervalPoly (partialRowDecrement lam (r - 1)) +
          skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (partialRowDecrement lam r) := by
    intro r hr1 hrk
    have hpos : 1 ≤ lam.rowLen (r - 1) :=
      (colLen_zero_eq_iff_rowLen.mp hlam).1 (r - 1) (by omega)
    have hlt : (partialRowDecrement lam r).rowLen r <
        (partialRowDecrement lam r).rowLen (r - 1) := by
      rw [rowLen_partialRowDecrement, ite_eq_right (Nat.lt_irrefl r),
        rowLen_partialRowDecrement, ite_eq_left (by omega : r - 1 < r)]
      have hanti := lam.rowLen_anti (r - 1) r (by omega)
      omega
    have hadd := skewIntervalPoly_eq_add_leftArrow_rightArrow (μ := ⊥) hr1 hlt
    have hleft : leftArrowDiagram (partialRowDecrement lam r) r =
        partialRowDecrement lam (r - 1) := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_leftArrowDiagram hr1 hlt]
      rcases lt_trichotomy i (r - 1) with hlt_i | rfl | hgt_i
      · rw [ite_eq_right (by omega), rowLen_partialRowDecrement, ite_eq_left (by omega),
          rowLen_partialRowDecrement, ite_eq_left hlt_i]
      · rw [ite_eq_left rfl, rowLen_partialRowDecrement, ite_eq_left (by omega),
          rowLen_partialRowDecrement, ite_eq_right (Nat.lt_irrefl _)]
      · rw [ite_eq_right (by omega), rowLen_partialRowDecrement, ite_eq_right (by omega),
          rowLen_partialRowDecrement, ite_eq_right (by omega)]
    have hright : rightArrowDiagram ⊥ (partialRowDecrement lam r) r =
        rectDiagram r (lam.rowLen (r - 1)) := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_rightArrowDiagram, rowLen_rectDiagram, YoungDiagram.rowLen_bot, zero_max,
        rowLen_partialRowDecrement, ite_eq_left (by omega : r - 1 < r)]
    rwa [skewIntervalPoly_bot_left, hleft, skewIntervalPoly_bot_left, hright] at hadd
  have htele : ∀ n : ℕ, n ≤ k →
      intervalPoly (partialRowDecrement lam n) =
        intervalPoly (partialRowDecrement lam 0) +
          ∑ r ∈ Finset.Icc 1 n,
            skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (partialRowDecrement lam r) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep (n + 1) (Nat.succ_pos n) hn, Nat.add_sub_cancel, ih (by omega),
        Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel, add_assoc]
  have hk_eq := htele k le_rfl
  rw [hμk, hμ0, show k = k - 1 + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1),
    show k - 1 + 1 = k by omega, hμk] at hk_eq
  have hprod : ∀ r ∈ Finset.Icc 1 (k - 1),
      skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (partialRowDecrement lam r) =
        skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
          intervalPoly (rowDecrement (dropRows lam r)) := by
    intro r hr
    obtain ⟨hr1, hrk1⟩ := Finset.mem_Icc.mp hr
    have heq_r : (rectDiagram r (lam.rowLen (r - 1))).rowLen (r - 1) =
        (partialRowDecrement lam r).rowLen (r - 1) := by
      rw [rowLen_rectDiagram, ite_eq_left (by omega : r - 1 < r),
        rowLen_partialRowDecrement, ite_eq_left (by omega : r - 1 < r)]
    rw [skewIntervalPoly_eq_mul_takeRows_dropRows hr1 heq_r]
    have ht1 : takeRows (rectDiagram r (lam.rowLen (r - 1))) r =
        rectDiagram r (lam.rowLen (r - 1)) :=
      takeRows_of_colLen_le (by rw [colLen_zero_rectDiagram]; split_ifs <;> omega)
    have ht2 : takeRows (partialRowDecrement lam r) r = takeRows lam r :=
      YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [rowLen_takeRows, rowLen_takeRows]
        split_ifs with hi
        · rw [rowLen_partialRowDecrement, ite_eq_left hi]
        · rfl)
    have hd1 : dropRows (rectDiagram r (lam.rowLen (r - 1))) r = ⊥ :=
      dropRows_of_colLen_le (by rw [colLen_zero_rectDiagram]; split_ifs <;> omega)
    have hd2 : dropRows (partialRowDecrement lam r) r = rowDecrement (dropRows lam r) :=
      YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [rowLen_dropRows, rowLen_partialRowDecrement, ite_eq_right (by omega),
          rowLen_rowDecrement, rowLen_dropRows])
    rw [ht1, ht2, hd1, hd2, skewIntervalPoly_bot_left]
  rw [Finset.sum_congr rfl hprod] at hk_eq
  rw [hk_eq]; ring

/-! ### 5. Subpartition Bijection $\Lambda(r, k; t, m) \simeq \bar{\Lambda}(r) \times \Lambda_t$ -/

/-- Set $\Lambda(r, k; t, m) = \{\lambda \in \Lambda(k, m) \mid \lambda_r = t\}$ (1-based `r`). -/
def PartitionsAtRow (r k t m : ℕ) : Set YoungDiagram :=
  {lam | lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen (r - 1) = t}

/-- Unfolding characterization of `PartitionsAtRow`. -/
theorem partitionsAtRow_def (r k t m : ℕ) :
    PartitionsAtRow r k t m =
      {lam | lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen (r - 1) = t} := by rfl

/-- Membership characterization for `PartitionsAtRow`. -/
@[simp, grind =]
theorem mem_partitionsAtRow_iff {r k t m : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsAtRow r k t m ↔
      lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen (r - 1) = t := by rfl

/-- Set $\Lambda_t(k, m) = \{\lambda \in \Lambda(k, m) \mid \lambda_1 < t\}$. -/
def PartitionsBoundedFirst (t k m : ℕ) : Set YoungDiagram :=
  {lam | lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen 0 < t}

/-- Unfolding characterization of `PartitionsBoundedFirst`. -/
theorem partitionsBoundedFirst_def (t k m : ℕ) :
    PartitionsBoundedFirst t k m =
      {lam | lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen 0 < t} := by rfl

/-- Membership characterization for `PartitionsBoundedFirst`. -/
@[simp, grind =]
theorem mem_partitionsBoundedFirst_iff {t k m : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsBoundedFirst t k m ↔
      lam ∈ PartitionsOfLenLast k m ∧ lam.rowLen 0 < t := by rfl

/-- Bijection $\Lambda(r, k; t, m) \xrightarrow{\sim} \bar{\Lambda}(r) \times
\Lambda_t(k - r, m - 1)$ given by $\lambda \mapsto (\rho^t(\lambda(r)), \rho(\lambda(r)^c))$
for $1 \le r < k$ and $2 \le m$. -/
def partitionsAtRowEquiv {r k t m : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (hm : 2 ≤ m) :
    PartitionsAtRow r k t m ≃
      {μ : YoungDiagram // μ.colLen 0 < r} × PartitionsBoundedFirst t (k - r) (m - 1) where
  toFun lam :=
    ⟨⟨rowDecrement^[t] (takeRows lam.1 r), by
        have hrow := (mem_partitionsAtRow_iff.mp lam.2).2
        by_contra hge
        have hmem : (r - 1, 0) ∈ rowDecrement^[t] (takeRows lam.1 r) :=
          YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        rw [rowLen_iterate_rowDecrement, rowLen_takeRows, ite_eq_left (by omega : r - 1 < r),
          hrow, Nat.sub_self] at hpos
        omega⟩,
     ⟨rowDecrement (dropRows lam.1 r), by
        obtain ⟨hlast_mem, hrow⟩ := mem_partitionsAtRow_iff.mp lam.2
        obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp hlast_mem
        rw [mem_partitionsBoundedFirst_iff, mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
        refine ⟨⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩, ?_⟩
        · rw [rowLen_rowDecrement, rowLen_dropRows]
          have hge := lam.1.rowLen_anti (r + i) (k - 1) (by omega)
          omega
        · rw [rowLen_rowDecrement, rowLen_dropRows,
            (colLen_zero_eq_iff_rowLen.mp hlen).2 (r + i) (by omega)]
        · rw [rowLen_rowDecrement, rowLen_dropRows, show r + (k - r - 1) = k - 1 by omega, hlast]
        · rw [rowLen_rowDecrement, rowLen_dropRows, add_zero]
          have hanti := lam.1.rowLen_anti (r - 1) r (by omega)
          have hpos : 1 ≤ lam.1.rowLen r := (colLen_zero_eq_iff_rowLen.mp hlen).1 r hrk
          omega⟩⟩
  invFun p :=
    ⟨mkDiagram (fun i : Fin k ↦ if i.1 < r then p.1.1.rowLen i.1 + t
        else p.2.1.rowLen (i.1 - r) + 1) (fun i j hij ↦ by
        have hij_val : i.1 ≤ j.1 := hij
        have hlt0 : p.2.1.rowLen 0 < t := (mem_partitionsBoundedFirst_iff.mp p.2.2).2
        split_ifs with hj hi hi
        · exact Nat.add_le_add_right (p.1.1.rowLen_anti i.1 j.1 hij_val) t
        · omega
        · have hle0 := p.2.1.rowLen_anti 0 (j.1 - r) (Nat.zero_le _)
          omega
        · exact Nat.add_le_add_right (p.2.1.rowLen_anti (i.1 - r) (j.1 - r) (by omega)) 1), by
      obtain ⟨hlast₂_mem, hlt0⟩ := mem_partitionsBoundedFirst_iff.mp p.2.2
      obtain ⟨hlen₂, hlast₂⟩ := mem_partitionsOfLenLast_iff.mp hlast₂_mem
      have hpos₂ := (colLen_zero_eq_iff_rowLen.mp hlen₂).1
      rw [mem_partitionsAtRow_iff, mem_partitionsOfLenLast_iff, colLen_zero_eq_iff_rowLen]
      refine ⟨⟨⟨fun i hi ↦ ?_, fun i hi ↦ rowLen_mkDiagram_ge hi⟩, ?_⟩, ?_⟩
      · rw [rowLen_mkDiagram hi]; dsimp only
        split_ifs with hir
        · omega
        · have := hpos₂ (i - r) (by omega); omega
      · rw [rowLen_mkDiagram (by omega : k - 1 < k)]; dsimp only
        rw [ite_eq_right (by omega), show k - 1 - r = k - r - 1 by omega, hlast₂]; omega
      · rw [rowLen_mkDiagram (by omega : r - 1 < k)]; dsimp only
        have hp1 := p.1.2
        rw [ite_eq_left (by omega : r - 1 < r),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), zero_add]⟩
  left_inv lam := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    dsimp only
    obtain ⟨hlast_mem, hrow⟩ := mem_partitionsAtRow_iff.mp lam.2
    obtain ⟨hlen, hlast⟩ := mem_partitionsOfLenLast_iff.mp hlast_mem
    by_cases hi : i < k
    · rw [rowLen_mkDiagram hi]; dsimp only
      split_ifs with hir
      · rw [rowLen_iterate_rowDecrement, rowLen_takeRows, ite_eq_left hir]
        have hge := lam.1.rowLen_anti i (r - 1) (by omega)
        omega
      · rw [rowLen_rowDecrement, rowLen_dropRows, show r + (i - r) = i by omega]
        have hpos := (colLen_zero_eq_iff_rowLen.mp hlen).1 i hi
        omega
    · rw [rowLen_mkDiagram_ge (Nat.not_lt.mp hi),
        (colLen_zero_eq_iff_rowLen.mp hlen).2 i (Nat.not_lt.mp hi)]
  right_inv p := by
    rcases p with ⟨⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩⟩
    obtain ⟨hlast₂_mem, _⟩ := mem_partitionsBoundedFirst_iff.mp hμ₂
    obtain ⟨hlen₂, _⟩ := mem_partitionsOfLenLast_iff.mp hlast₂_mem
    refine Prod.ext (Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
      (Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
    · dsimp only
      rw [rowLen_iterate_rowDecrement, rowLen_takeRows]
      by_cases hir : i < r
      · rw [ite_eq_left hir, rowLen_mkDiagram (by omega : i < k)]; dsimp only
        rw [ite_eq_left hir, Nat.add_sub_cancel]
      · rw [ite_eq_right hir, Nat.zero_sub,
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
    · dsimp only
      rw [rowLen_rowDecrement, rowLen_dropRows]
      by_cases hi : i < k - r
      · rw [rowLen_mkDiagram (by omega : r + i < k)]; dsimp only
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      · rw [rowLen_mkDiagram_ge (by omega), Nat.zero_sub,
          (colLen_zero_eq_iff_rowLen.mp hlen₂).2 i (Nat.not_lt.mp hi)]

/-- First component of `partitionsAtRowEquiv` on the underlying diagram. -/
@[simp]
theorem fst_partitionsAtRowEquiv_apply {r k t m : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (hm : 2 ≤ m)
    (lam : PartitionsAtRow r k t m) :
    ((partitionsAtRowEquiv hr1 hrk hm lam).1 : YoungDiagram) =
      rowDecrement^[t] (takeRows lam.1 r) := by rfl

/-- Second component of `partitionsAtRowEquiv` on the underlying diagram. -/
@[simp]
theorem snd_partitionsAtRowEquiv_apply {r k t m : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (hm : 2 ≤ m)
    (lam : PartitionsAtRow r k t m) :
    ((partitionsAtRowEquiv hr1 hrk hm lam).2 : YoungDiagram) =
      rowDecrement (dropRows lam.1 r) := by rfl

/-- Worked bijection example at $r = 3, k = 5, t = 7, m = 4$:
$(10, 8, 7, 5, 4) \mapsto ((3, 1, 0), (4, 3))$. -/
theorem partitionsAtRowEquiv_example :
    ∃ hmem : YoungDiagram.ofRowLensFin ![10, 8, 7, 5, 4]
        (Fin.antitone_iff_succ_le.mpr (by decide)) ∈ PartitionsAtRow 3 5 7 4,
      ((partitionsAtRowEquiv (by decide : 1 ≤ 3) (by decide : 3 < 5) (by decide : 2 ≤ 4)
          ⟨YoungDiagram.ofRowLensFin ![10, 8, 7, 5, 4]
            (Fin.antitone_iff_succ_le.mpr (by decide)), hmem⟩).1 : YoungDiagram) =
        YoungDiagram.ofRowLensFin ![3, 1, 0] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      ((partitionsAtRowEquiv (by decide : 1 ≤ 3) (by decide : 3 < 5) (by decide : 2 ≤ 4)
          ⟨YoungDiagram.ofRowLensFin ![10, 8, 7, 5, 4]
            (Fin.antitone_iff_succ_le.mpr (by decide)), hmem⟩).2 : YoungDiagram) =
        YoungDiagram.ofRowLensFin ![4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  set lam := YoungDiagram.ofRowLensFin ![10, 8, 7, 5, 4] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hmem : lam ∈ PartitionsAtRow 3 5 7 4 := by
    refine ⟨⟨colLen_zero_ofRowLensFin_of_pos _ (fun i ↦ by fin_cases i <;> decide), ?_⟩, ?_⟩
    · dsimp only [lam]; rw [rowLen_ofRowLensFin_nat (by decide)]; rfl
    · dsimp only [lam]; rw [rowLen_ofRowLensFin_nat (by decide)]; rfl
  refine ⟨hmem, YoungDiagram.rowLen_injective (funext fun i ↦ ?_),
    YoungDiagram.rowLen_injective (funext fun i ↦ ?_)⟩
  · rw [fst_partitionsAtRowEquiv_apply, rowLen_iterate_rowDecrement, rowLen_takeRows]
    dsimp only [lam]
    rcases i with _ | _ | _ | i
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_left (by decide), rowLen_ofRowLensFin_nat (by decide),
        rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [ite_eq_right (by omega), Nat.zero_sub,
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  · rw [snd_partitionsAtRowEquiv_apply, rowLen_rowDecrement, rowLen_dropRows]
    dsimp only [lam]
    rcases i with _ | _ | i
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [rowLen_ofRowLensFin_nat (by decide), rowLen_ofRowLensFin_nat (by decide)]; rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega), Nat.zero_sub,
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

end Papers.arxiv_2107_09149
