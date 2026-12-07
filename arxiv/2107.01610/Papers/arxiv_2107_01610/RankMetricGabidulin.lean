module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Two Public-Key
   Cryptosystems Based on Expanded Gabidulin Codes", arXiv:2107.01610 (v3),
   https://arxiv.org/abs/2107.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.SingletonBound

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Rank Metric Codes, Singleton-Type Bound, MRD Codes, and Gabidulin Codes

This module formalizes Section 2 of Wenshuo Guo and Fang-Wei Fu,
*"Two Public Key Cryptosystems Based on Expanded Gabidulin Codes"* (`arXiv:2107.01610v3`):

1. **Rank metric codes (Section 2.2)**:
   - `rankSupport F x`: the $F$-linear subspace of $E$ spanned by the components of
     $x : \iota \to E$ (Definition, `main.tex` line 132).
   - `rankWeight F x`: the $F$-dimension $w_R(x) = \dim_F(\mathrm{Supp}(x))$
     (Definition, `main.tex` line 136), together with $w_R(x) \le w_H(x)$
     (`rankWeight_le_hammingNorm`) and $w_R(g) = |\iota| \iff \mathrm{LinearIndependent}\ F\ g$
     (`rankWeight_eq_card_iff_linearIndependent`).
   - `rankDist F x y`: the rank distance $d_R(x, y) = w_R(x - y)$ (Definition, `main.tex` line 140)
     and its metric axioms.
   - `minRankDist F C`: the minimum rank distance $d_R(\mathcal{C})$ of a linear code
     $\mathcal{C} \subseteq E^\iota$ (Definition, `main.tex` line 144), bounded above by the minimum
     Hamming distance $d_H(\mathcal{C})$ (`minRankDist_le_hammingMinDist`).
   - **Proposition 1 (Singleton-type bound, `main.tex` line 150)**:
     `minRankDist_le_card_sub_finrank_add_one` and `singleton_rank_bound` proving
     $d_R(\mathcal{C}) \le n - k + 1$ for any nonzero $[n, k]$ linear code $\mathcal{C}$ over $E$.
   - **Remark 1 (MRD codes and MRD $\implies$ MDS, `main.tex` line 155)**:
     `IsMRD`, `isMRD_iff_minRankDist_eq`, `IsMRD.hammingMinDist_eq`, and `IsMRD.isMDS` proving the
     sandwich inequality $n - k + 1 \le w_R(c) \le w_H(c) \le n - k + 1$ at a minimum-Hamming-weight
     nonzero codeword and establishing that every MRD code is MDS in the Hamming metric.
2. **Gabidulin codes (Section 2.3)**:
   - `frobeniusPow`, `vecFrobeniusPow`, `matFrobeniusPow`, `codeFrobeniusPow`, and
     `frobeniusAuto`: componentwise Frobenius powers $\alpha^{[i]} = \alpha^{q^i}$,
     $\bm{v}^{[i]}$, and $\mathcal{C}^{[i]} = \{\bm{c}^{[i]} : \bm{c} \in \mathcal{C}\}$
     (`main.tex` line 160).
   - **Definition 5 (`main.tex` line 162)**:
     `gabidulinGenMatrix` and `gabidulinCode F k g` ($\mathrm{Gab}_{n, k}(\bm{g})$).
   - **Theorem 6 (`main.tex` line 175)**:
     `linearIndependent_row_gabidulinGenMatrix`, `finrank_gabidulinCode`,
     `card_sub_add_one_le_rankWeight_of_mem_gabidulinCode`, `minRankDist_gabidulinCode`,
     `isMRD_gabidulinCode`, `isMDS_gabidulinCode`, and `gabidulin_unique_rank_decoding` (unique
     decoding of rank errors up to $\lfloor (n - k) / 2 \rfloor$, `main.tex` line 179).
   - **Theorem 7 (`main.tex` line 181)**:
     `rankWeight_eq_of_mem_euclideanDual_gabidulinCode_sub_one` and
     `euclideanDual_gabidulinCode_eq` proving that the Euclidean dual of
     $\mathrm{Gab}_{n, k}(\bm{g})$ is $\mathrm{Gab}_{n, n - k}(\bm{h}^{q^{-(n - k - 1)}})$ for a
     vector $\bm{h} \in \mathrm{Gab}_{n, n - 1}(\bm{g})^\perp$ with $w_R(\bm{h}) = n$.

## Main declarations

* `Papers.arxiv_2107_01610.rankSupport`, `Papers.arxiv_2107_01610.rankWeight`,
  `Papers.arxiv_2107_01610.rankDist`, `Papers.arxiv_2107_01610.minRankDist`,
  `Papers.arxiv_2107_01610.IsMRD`: rank-metric invariants and Maximum Rank Distance predicate.
* `Papers.arxiv_2107_01610.minRankDist_le_card_sub_finrank_add_one`,
  `Papers.arxiv_2107_01610.singleton_rank_bound`,
  `Papers.arxiv_2107_01610.IsMRD.isMDS`: Singleton-type bound and MRD $\implies$ MDS theorem.
* `Papers.arxiv_2107_01610.frobeniusPow`, `Papers.arxiv_2107_01610.vecFrobeniusPow`,
  `Papers.arxiv_2107_01610.codeFrobeniusPow`, `Papers.arxiv_2107_01610.gabidulinGenMatrix`,
  `Papers.arxiv_2107_01610.gabidulinCode`: Frobenius powers and Gabidulin codes.
* `Papers.arxiv_2107_01610.isMRD_gabidulinCode`,
  `Papers.arxiv_2107_01610.minRankDist_gabidulinCode`,
  `Papers.arxiv_2107_01610.gabidulin_unique_rank_decoding`,
  `Papers.arxiv_2107_01610.euclideanDual_gabidulinCode_eq`: MRD optimality, unique rank-error
  decoding, and Euclidean duality of Gabidulin codes.

## Source correspondence

* `main.tex` (`arXiv:2107.01610v3`), Section 2:
  * Section 2.2 (lines 130–157): Definitions of `rankSupport`, `rankWeight`, `rankDist`,
    `minRankDist`, Proposition 1 (`singleton_rank_bound`), and Remark 1 (`IsMRD`, `IsMRD.isMDS`).
  * Section 2.3 (lines 159–184): Definition 5 (`gabidulinGenMatrix`,
    `gabidulinCode`), Theorem 6 (`isMRD_gabidulinCode`, `minRankDist_gabidulinCode`,
    `gabidulin_unique_rank_decoding`), and Theorem 7 (`euclideanDual_gabidulinCode_eq`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial Submodule TauCeti

namespace Papers.arxiv_2107_01610

/-! ### 1. Rank support, rank weight, rank distance, and minimum rank distance -/

section RankMetric

variable (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- The **rank support** $\mathrm{Supp}(\bm{x})$ of a vector $\bm{x} \in E^\iota$ over a base field
$F$, defined as the $F$-linear subspace of $E$ spanned by the components of $\bm{x}$. -/
@[expose] def rankSupport (x : ι → E) : Submodule F E :=
  Submodule.span F (Set.range x)

/-- Definitional unfolding of `rankSupport`. -/
theorem rankSupport_def (x : ι → E) :
    rankSupport F x = Submodule.span F (Set.range x) := rfl

/-- Every coordinate $x_i$ belongs to $\mathrm{Supp}(\bm{x})$. -/
theorem apply_mem_rankSupport (x : ι → E) (i : ι) : x i ∈ rankSupport F x :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The rank support of the zero vector is $\bot$. -/
@[simp, grind =]
theorem rankSupport_zero : rankSupport F (0 : ι → E) = ⊥ := by
  rw [rankSupport_def, Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  rfl

/-- The rank support is invariant under negation. -/
@[simp, grind =]
theorem rankSupport_neg (x : ι → E) : rankSupport F (-x) = rankSupport F x := by
  apply le_antisymm
  · rw [rankSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (rankSupport F x).neg_mem (apply_mem_rankSupport F x i)
  · rw [rankSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using (rankSupport F (-x)).neg_mem (apply_mem_rankSupport F (-x) i)

/-- The rank support of a sum is contained in the supremum of the rank supports. -/
theorem rankSupport_add_le (x y : ι → E) :
    rankSupport F (x + y) ≤ rankSupport F x ⊔ rankSupport F y := by
  rw [rankSupport_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.add_mem_sup (apply_mem_rankSupport F x i) (apply_mem_rankSupport F y i)

/-- The rank support of a difference is contained in the supremum of the rank supports. -/
theorem rankSupport_sub_le (x y : ι → E) :
    rankSupport F (x - y) ≤ rankSupport F x ⊔ rankSupport F y := by
  simpa [sub_eq_add_neg] using rankSupport_add_le F x (-y)

/-- The rank support of $\bm{x}$ equals the $F$-span of its nonzero coordinates. -/
theorem rankSupport_eq_span_image_support (x : ι → E) :
    rankSupport F x = Submodule.span F (x '' Function.support x) := by
  apply le_antisymm
  · rw [rankSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : x i = 0
    · rw [hi]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · exact Submodule.span_mono (Set.image_subset_range x _)

/-- For finite coordinate types, the rank support of any vector is finite-dimensional over $F$. -/
instance instFiniteRankSupport [Finite ι] (x : ι → E) :
    Module.Finite F (rankSupport F x) :=
  Module.Finite.span_of_finite F (Set.finite_range x)

/-- The **rank weight** $w_R(\bm{x})$ of a vector $\bm{x} \in E^\iota$ over $F$, defined as the
dimension of $\mathrm{Supp}(\bm{x})$ over $F$. -/
@[expose] def rankWeight (x : ι → E) : ℕ :=
  Module.finrank F (rankSupport F x)

/-- Definitional unfolding of `rankWeight`. -/
theorem rankWeight_def (x : ι → E) :
    rankWeight F x = Module.finrank F (rankSupport F x) := rfl

/-- The rank weight of the zero vector is $0$. -/
@[simp, grind =]
theorem rankWeight_zero : rankWeight F (0 : ι → E) = 0 := by
  rw [rankWeight_def, rankSupport_zero, finrank_bot]

/-- The rank weight is invariant under negation. -/
@[simp, grind =]
theorem rankWeight_neg (x : ι → E) : rankWeight F (-x) = rankWeight F x := by
  rw [rankWeight_def, rankSupport_neg, rankWeight_def]

/-- For finite coordinate types, $w_R(\bm{x}) = 0$ if and only if $\bm{x} = 0$. -/
@[simp, grind =]
theorem rankWeight_eq_zero_iff [Finite ι] {x : ι → E} :
    rankWeight F x = 0 ↔ x = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, rankSupport_def, Submodule.span_eq_bot]
  constructor
  · intro h
    ext i
    exact h (x i) ⟨i, rfl⟩
  · rintro rfl _ ⟨i, rfl⟩
    rfl

/-- For finite coordinate types, $0 < w_R(\bm{x})$ if and only if $\bm{x} \neq 0$. -/
theorem rankWeight_pos_iff [Finite ι] {x : ι → E} :
    0 < rankWeight F x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr (rankWeight_eq_zero_iff F))

/-- Subadditivity of rank weight: $w_R(\bm{x} + \bm{y}) \le w_R(\bm{x}) + w_R(\bm{y})$. -/
theorem rankWeight_add_le [Finite ι] (x y : ι → E) :
    rankWeight F (x + y) ≤ rankWeight F x + rankWeight F y := by
  rw [rankWeight_def, rankWeight_def, rankWeight_def]
  have hmono := Submodule.finrank_mono (rankSupport_add_le F x y)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (rankSupport F x) (rankSupport F y)
  omega

/-- Rank weight of a difference: $w_R(\bm{x} - \bm{y}) \le w_R(\bm{x}) + w_R(\bm{y})$. -/
theorem rankWeight_sub_le [Finite ι] (x y : ι → E) :
    rankWeight F (x - y) ≤ rankWeight F x + rankWeight F y := by
  simpa [sub_eq_add_neg] using rankWeight_add_le F x (-y)

/-- Applying an injective $F$-linear map on $E$ coordinatewise preserves rank weight. -/
theorem rankWeight_comp_linearEquiv (φ : E ≃ₗ[F] E) (x : ι → E) :
    rankWeight F (fun i ↦ φ (x i)) = rankWeight F x := by
  have hsupp : rankSupport F (fun i ↦ φ (x i)) = (rankSupport F x).map (φ : E →ₗ[F] E) := by
    rw [rankSupport_def, rankSupport_def, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [rankWeight_def, rankWeight_def, hsupp]
  exact LinearEquiv.finrank_map_eq φ (rankSupport F x)

/-- The rank weight of $\bm{x} \in E^\iota$ is at most the number of coordinates $|\iota|$. -/
theorem rankWeight_le_card [Fintype ι] (x : ι → E) :
    rankWeight F x ≤ Fintype.card ι := by
  classical
  have hcard : (Set.range x).toFinset.card ≤ Fintype.card ι := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  exact (finrank_span_le_card (Set.range x)).trans hcard

/-- The rank weight of $\bm{x} \in E^\iota$ is at most $\dim_F E$ when $E / F$ is
finite-dimensional. -/
theorem rankWeight_le_finrank [FiniteDimensional F E] (x : ι → E) :
    rankWeight F x ≤ Module.finrank F E :=
  Submodule.finrank_le (rankSupport F x)

/-- The rank weight of a vector is bounded above by its Hamming weight:
$w_R(\bm{x}) \le w_H(\bm{x})$. -/
theorem rankWeight_le_hammingNorm [Fintype ι] [DecidableEq E] (x : ι → E) :
    rankWeight F x ≤ hammingNorm x := by
  classical
  rw [rankWeight_def, rankSupport_eq_span_image_support]
  have himg : x '' Function.support x =
      ((Finset.univ.filter fun i ↦ x i ≠ 0).image x : Set E) := by
    ext a
    simp [Function.mem_support]
  rw [himg]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans le_rfl)

/-- A vector $\bm{g} \in E^\iota$ has full rank weight $w_R(\bm{g}) = |\iota|$ if and only if its
components are $F$-linearly independent. -/
theorem rankWeight_eq_card_iff_linearIndependent [Fintype ι] {g : ι → E} :
    rankWeight F g = Fintype.card ι ↔ LinearIndependent F g := by
  rw [rankWeight_def, rankSupport_def, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    eq_comm]

/-- If $w_R(\bm{g}) = |\iota|$ and $E / F$ is finite-dimensional, then $|\iota| \le \dim_F E$. -/
theorem card_le_finrank_of_rankWeight_eq_card [Fintype ι] [FiniteDimensional F E]
    {g : ι → E} (hg : rankWeight F g = Fintype.card ι) :
    Fintype.card ι ≤ Module.finrank F E := by
  rw [← hg]
  exact rankWeight_le_finrank F g

/-- The **rank distance** $d_R(\bm{x}, \bm{y}) = w_R(\bm{x} - \bm{y})$ between two vectors
$\bm{x}, \bm{y} \in E^\iota$. -/
@[expose] def rankDist (x y : ι → E) : ℕ :=
  rankWeight F (x - y)

/-- Definitional unfolding of `rankDist`. -/
theorem rankDist_def (x y : ι → E) :
    rankDist F x y = rankWeight F (x - y) := rfl

/-- The rank distance from a vector to itself is $0$. -/
@[simp, grind =]
theorem rankDist_self (x : ι → E) : rankDist F x x = 0 := by
  rw [rankDist_def, sub_self, rankWeight_zero]

/-- Symmetry of rank distance: $d_R(\bm{x}, \bm{y}) = d_R(\bm{y}, \bm{x})$. -/
theorem rankDist_comm (x y : ι → E) : rankDist F x y = rankDist F y x := by
  rw [rankDist_def, rankDist_def, ← neg_sub, rankWeight_neg]

/-- For finite coordinate types, $d_R(\bm{x}, \bm{y}) = 0 \iff \bm{x} = \bm{y}$. -/
@[simp, grind =]
theorem rankDist_eq_zero_iff [Finite ι] {x y : ι → E} :
    rankDist F x y = 0 ↔ x = y := by
  rw [rankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for rank distance:
$d_R(\bm{x}, \bm{z}) \le d_R(\bm{x}, \bm{y}) + d_R(\bm{y}, \bm{z})$. -/
theorem rankDist_triangle [Finite ι] (x y z : ι → E) :
    rankDist F x z ≤ rankDist F x y + rankDist F y z := by
  rw [rankDist_def, rankDist_def, rankDist_def]
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub]
  exact rankWeight_add_le F (x - y) (y - z)

/-- The rank distance is bounded above by the Hamming distance:
$d_R(\bm{x}, \bm{y}) \le d_H(\bm{x}, \bm{y})$. -/
theorem rankDist_le_hammingDist [Fintype ι] [DecidableEq E] (x y : ι → E) :
    rankDist F x y ≤ hammingDist x y := by
  have hnorm : hammingNorm (x - y) = hammingDist x y := by
    simp [hammingNorm, hammingDist, sub_ne_zero]
  rw [rankDist_def, ← hnorm]
  exact rankWeight_le_hammingNorm F (x - y)

/-- The **minimum rank distance** $d_R(\mathcal{C})$ of a linear code
$\mathcal{C} \subseteq E^\iota$, defined as the minimum rank weight of nonzero codewords in
$\mathcal{C}$ (and $0$ when $\mathcal{C} = \bot$). -/
@[expose] def minRankDist (C : LinearCode E ι) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = d}

/-- Definitional unfolding of `minRankDist`. -/
theorem minRankDist_def (C : LinearCode E ι) :
    minRankDist F C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = d} := rfl

/-- The minimum rank distance of the zero code $\bot$ is $0$. -/
@[simp, grind =]
theorem minRankDist_bot : minRankDist F (⊥ : LinearCode E ι) = 0 := by
  rw [minRankDist_def]
  have hemp : {d : ℕ | ∃ c ∈ (⊥ : LinearCode E ι), c ≠ 0 ∧ rankWeight F c = d} = ∅ := by
    ext d
    simp
  rw [hemp, Nat.sInf_empty]

/-- Every nonzero codeword $\bm{c} \in \mathcal{C}$ satisfies $d_R(\mathcal{C}) \le w_R(\bm{c})$. -/
theorem minRankDist_le_rankWeight {C : LinearCode E ι} {c : ι → E}
    (hc : c ∈ C) (hne : c ≠ 0) :
    minRankDist F C ≤ rankWeight F c :=
  Nat.sInf_le ⟨c, hc, hne, rfl⟩

/-- Distinct codewords $\bm{c}_1 \neq \bm{c}_2$ in $\mathcal{C}$ satisfy
$d_R(\mathcal{C}) \le d_R(\bm{c}_1, \bm{c}_2)$. -/
theorem minRankDist_le_rankDist {C : LinearCode E ι} {c₁ c₂ : ι → E}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    minRankDist F C ≤ rankDist F c₁ c₂ :=
  minRankDist_le_rankWeight F (C.sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)

/-- For a nonzero linear code $\mathcal{C} \neq \bot$, $d \le d_R(\mathcal{C})$ holds if and only
if $d \le w_R(\bm{c})$ for every nonzero codeword $\bm{c} \in \mathcal{C}$. -/
theorem le_minRankDist_iff {C : LinearCode E ι} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDist F C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ rankWeight F c := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hnonempty : {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w}.Nonempty :=
    ⟨rankWeight F c₀, c₀, hc₀, hne₀, rfl⟩
  rw [minRankDist_def, le_csInf_iff' hnonempty]
  constructor
  · intro h c hc hne
    exact h (rankWeight F c) ⟨c, hc, hne, rfl⟩
  · rintro h _ ⟨c, hc, hne, rfl⟩
    exact h c hc hne

/-- Every nonzero linear code $\mathcal{C} \neq \bot$ contains a nonzero codeword achieving
$w_R(\bm{c}) = d_R(\mathcal{C})$. -/
theorem exists_ne_zero_mem_rankWeight_eq_minRankDist {C : LinearCode E ι} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = minRankDist F C := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hnonempty : {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w}.Nonempty :=
    ⟨rankWeight F c₀, c₀, hc₀, hne₀, rfl⟩
  exact Nat.sInf_mem hnonempty

/-- For a nonzero code over a finite coordinate set, $0 < d_R(\mathcal{C})$. -/
theorem minRankDist_pos [Finite ι] {C : LinearCode E ι} (hC : C ≠ ⊥) :
    0 < minRankDist F C := by
  obtain ⟨c, hc, hne, heq⟩ := exists_ne_zero_mem_rankWeight_eq_minRankDist F hC
  rw [← heq, rankWeight_pos_iff]
  exact hne

/-- The minimum rank distance of any linear code is bounded above by its minimum Hamming distance:
$d_R(\mathcal{C}) \le d_H(\mathcal{C})$. -/
theorem minRankDist_le_hammingMinDist [Fintype ι] [DecidableEq E] (C : LinearCode E ι) :
    minRankDist F C ≤ (C : Set (ι → E)).hammingMinDist := by
  by_cases hC : C = ⊥
  · subst hC
    simp
  · have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    obtain ⟨c, hc, hne, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'
    have hc' : c ∈ C := hc
    rw [Submodule.coe_toAddSubgroup] at hwt
    rw [← hwt]
    exact (minRankDist_le_rankWeight F hc' hne).trans (rankWeight_le_hammingNorm F c)

/-- **Proposition 1 (Singleton-type bound, `main.tex` line 150)**:
For any nonzero linear code $\mathcal{C} \subseteq E^\iota$ over an extension field $E / F$,
$\dim_E \mathcal{C} + d_R(\mathcal{C}) \le |\iota| + 1$. -/
theorem finrank_add_minRankDist_le_card_add_one [Fintype ι] {C : LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C + minRankDist F C ≤ Fintype.card ι + 1 := by
  classical
  exact (Nat.add_le_add_left (minRankDist_le_hammingMinDist F C) _).trans
    (TauCeti.finrank_add_hammingMinDist_le_card_add_one hC)

/-- Subtraction form of **Proposition 1 (Singleton-type bound, `main.tex` line 152)**:
$d_R(\mathcal{C}) \le |\iota| - \dim_E \mathcal{C} + 1$. -/
theorem minRankDist_le_card_sub_finrank_add_one [Fintype ι] {C : LinearCode E ι} (hC : C ≠ ⊥) :
    minRankDist F C ≤ Fintype.card ι - Module.finrank E C + 1 := by
  have hle : Module.finrank E C ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le C
  have h := finrank_add_minRankDist_le_card_add_one F hC
  omega

/-- Paper-parameterized form of **Proposition 1 (Singleton-type bound, `main.tex` line 150)**:
for $1 \le k \le n \le m$ and an $[n, k]$ rank metric code
$\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ with $\dim_E \mathcal{C} = k$,
$d_R(\mathcal{C}) \le n - k + 1$. -/
theorem singleton_rank_bound {n k : ℕ} (hk : 1 ≤ k) {C : LinearCode E (Fin n)}
    (hdim : Module.finrank E C = k) :
    minRankDist F C ≤ n - k + 1 := by
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  simpa [hdim] using minRankDist_le_card_sub_finrank_add_one F hC

/-! ### 2. Maximum Rank Distance (MRD) codes and Remark 1 (MRD $\implies$ MDS) -/

/-- **Remark 1 (`main.tex` line 155)**: A nonzero linear code $\mathcal{C} \subseteq E^\iota$
attaining the Singleton-type bound $\dim_E \mathcal{C} + d_R(\mathcal{C}) = |\iota| + 1$ is called
a **Maximum Rank Distance (MRD)** code. -/
def IsMRD [Fintype ι] (C : LinearCode E ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank E C + minRankDist F C = Fintype.card ι + 1

/-- Definitional unfolding of `IsMRD`. -/
@[simp, grind =]
theorem isMRD_iff [Fintype ι] {C : LinearCode E ι} :
    IsMRD F C ↔ C ≠ ⊥ ∧ Module.finrank E C + minRankDist F C = Fintype.card ι + 1 := Iff.rfl

/-- An MRD code is nonzero. -/
theorem IsMRD.ne_bot [Fintype ι] {C : LinearCode E ι} (h : IsMRD F C) : C ≠ ⊥ := h.1

/-- The minimum rank distance of an MRD code $\mathcal{C}$ is $|\iota| - \dim_E \mathcal{C} + 1$. -/
theorem IsMRD.minRankDist_eq [Fintype ι] {C : LinearCode E ι} (h : IsMRD F C) :
    minRankDist F C = Fintype.card ι - Module.finrank E C + 1 := by
  have hle : Module.finrank E C ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le C
  have hsum := h.2
  omega

/-- For a nonzero linear code $\mathcal{C} \neq \bot$, `IsMRD F C` holds if and only if
$d_R(\mathcal{C}) = |\iota| - \dim_E \mathcal{C} + 1$. -/
theorem isMRD_iff_minRankDist_eq [Fintype ι] {C : LinearCode E ι} (hC : C ≠ ⊥) :
    IsMRD F C ↔ minRankDist F C = Fintype.card ι - Module.finrank E C + 1 := by
  have hle : Module.finrank E C ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le C
  rw [isMRD_iff, and_iff_right hC]
  omega

/-- **Remark 1 (`main.tex` line 156)**: For an $[n, k]$ MRD code $\mathcal{C}$ and a nonzero
codeword $\bm{c} \in \mathcal{C}$ with $w_H(\bm{c}) = d_H(\mathcal{C})$, the sandwich inequality
$n - k + 1 \le w_R(\bm{c}) \le w_H(\bm{c}) \le n - k + 1$ holds, forcing
$w_H(\bm{c}) = n - k + 1$. -/
theorem IsMRD.rankWeight_and_hammingNorm_eq_of_hammingNorm_eq_minDist
    [Fintype ι] [DecidableEq E] {C : LinearCode E ι} (h : IsMRD F C)
    {c : ι → E} (hc : c ∈ C) (hne : c ≠ 0)
    (hmin : hammingNorm c = (C : Set (ι → E)).hammingMinDist) :
    rankWeight F c = Fintype.card ι - Module.finrank E C + 1 ∧
      hammingNorm c = Fintype.card ι - Module.finrank E C + 1 := by
  have h1 : Fintype.card ι - Module.finrank E C + 1 ≤ rankWeight F c := by
    rw [← h.minRankDist_eq]
    exact minRankDist_le_rankWeight F hc hne
  have h2 : rankWeight F c ≤ hammingNorm c := rankWeight_le_hammingNorm F c
  have h3 : hammingNorm c ≤ Fintype.card ι - Module.finrank E C + 1 := by
    rw [hmin]
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one h.ne_bot
    have hle : Module.finrank E C ≤ Fintype.card ι := by simpa using Submodule.finrank_le C
    omega
  omega

/-- **Remark 1 (`main.tex` line 156)**: Every MRD code is Maximum Distance Separable
(`TauCeti.IsMDS`) in the Hamming metric. -/
theorem IsMRD.isMDS [Fintype ι] [DecidableEq E] {C : LinearCode E ι} (h : IsMRD F C) :
    TauCeti.IsMDS C := by
  rw [TauCeti.isMDS_def]
  refine ⟨h.ne_bot, le_antisymm
    (TauCeti.finrank_add_hammingMinDist_le_card_add_one h.ne_bot) ?_⟩
  rw [← h.2]
  exact Nat.add_le_add_left (minRankDist_le_hammingMinDist F C) _

/-- The minimum Hamming distance of an MRD code equals its minimum rank distance
$|\iota| - \dim_E \mathcal{C} + 1$. -/
theorem IsMRD.hammingMinDist_eq [Fintype ι] [DecidableEq E] {C : LinearCode E ι}
    (h : IsMRD F C) :
    (C : Set (ι → E)).hammingMinDist = Fintype.card ι - Module.finrank E C + 1 :=
  (h.isMDS).hammingMinDist_eq

end RankMetric

/-! ### 3. Frobenius powers and Definition 1 (Gabidulin codes) -/

section FrobeniusAndGabidulin

/-- The $i$-th $q$-Frobenius power $\alpha^{[i]} = \alpha^{q^i}$ (`main.tex` line 160). -/
@[expose] def frobeniusPow (q : ℕ) (i : ℕ) {R : Type*} [Semiring R] (x : R) : R :=
  x ^ (q ^ i)

/-- Definitional unfolding of `frobeniusPow`. -/
@[simp, grind =]
theorem frobeniusPow_def (q : ℕ) (i : ℕ) {R : Type*} [Semiring R] (x : R) :
    frobeniusPow q i x = x ^ (q ^ i) := rfl

/-- At $i = 0$, $\alpha^{[0]} = \alpha$. -/
@[grind =]
theorem frobeniusPow_zero (q : ℕ) {R : Type*} [Semiring R] (x : R) :
    frobeniusPow q 0 x = x := by
  simp [frobeniusPow]

/-- Composition of Frobenius powers: $(\alpha^{[i]})^{[j]} = \alpha^{[i + j]}$. -/
theorem frobeniusPow_frobeniusPow (q i j : ℕ) {R : Type*} [Semiring R] (x : R) :
    frobeniusPow q j (frobeniusPow q i x) = frobeniusPow q (i + j) x := by
  simp [frobeniusPow, ← pow_mul, ← pow_add]

/-- Componentwise $i$-th $q$-Frobenius power $\bm{v}^{[i]}$ of a vector $\bm{v} \in R^\iota$
(`main.tex` line 160). -/
@[expose] def vecFrobeniusPow (q : ℕ) (i : ℕ) {R ι : Type*} [Semiring R] (v : ι → R) : ι → R :=
  fun j ↦ frobeniusPow q i (v j)

/-- Pointwise evaluation of `vecFrobeniusPow`. -/
@[simp, grind =]
theorem vecFrobeniusPow_apply (q : ℕ) (i : ℕ) {R ι : Type*} [Semiring R] (v : ι → R) (j : ι) :
    vecFrobeniusPow q i v j = (v j) ^ (q ^ i) := rfl

/-- At $i = 0$, $\bm{v}^{[0]} = \bm{v}$. -/
@[simp, grind =]
theorem vecFrobeniusPow_zero (q : ℕ) {R ι : Type*} [Semiring R] (v : ι → R) :
    vecFrobeniusPow q 0 v = v := by
  ext j; simp

/-- Composition of componentwise Frobenius powers: $(\bm{v}^{[i]})^{[j]} = \bm{v}^{[i + j]}$. -/
theorem vecFrobeniusPow_vecFrobeniusPow (q i j : ℕ) {R ι : Type*} [Semiring R] (v : ι → R) :
    vecFrobeniusPow q j (vecFrobeniusPow q i v) = vecFrobeniusPow q (i + j) v := by
  ext l; exact frobeniusPow_frobeniusPow q i j (v l)

/-- Entrywise $i$-th $q$-Frobenius power $M^{[i]}$ of a matrix $M$. -/
@[expose] def matFrobeniusPow (q : ℕ) (i : ℕ) {R ρ ι : Type*} [Semiring R] (M : Matrix ρ ι R) :
    Matrix ρ ι R :=
  Matrix.of fun r c ↦ frobeniusPow q i (M r c)

/-- Entry formula for `matFrobeniusPow`. -/
@[simp, grind =]
theorem matFrobeniusPow_apply (q : ℕ) (i : ℕ) {R ρ ι : Type*} [Semiring R]
    (M : Matrix ρ ι R) (r : ρ) (c : ι) :
    matFrobeniusPow q i M r c = (M r c) ^ (q ^ i) := rfl

/-- Each row of $M^{[i]}$ is the $i$-th Frobenius power of the corresponding row of $M$. -/
@[simp]
theorem row_matFrobeniusPow (q : ℕ) (i : ℕ) {R ρ ι : Type*} [Semiring R]
    (M : Matrix ρ ι R) (r : ρ) :
    (matFrobeniusPow q i M).row r = vecFrobeniusPow q i (M.row r) := rfl

variable (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Algebra F E]

/-- In a commutative $F$-algebra $A$ over a finite field $F$, `frobeniusPow (Fintype.card F) i`
equals `(FiniteField.frobeniusAlgHom F A ^ i)`. -/
theorem frobeniusPow_eq_frobeniusAlgHom_pow {A : Type*} [CommRing A] [Algebra F A]
    (i : ℕ) (x : A) :
    frobeniusPow (Fintype.card F) i x = ((FiniteField.frobeniusAlgHom F A) ^ i) x := by
  rw [frobeniusPow_def, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- Over a finite extension $E / F$ of a finite field $F$, the $i$-th Frobenius power
$x \mapsto x^{|F|^i}$ is an $F$-algebra automorphism of $E$. -/
def frobeniusAuto [FiniteDimensional F E] (i : ℕ) : E ≃ₐ[F] E :=
  have : Finite E := Module.finite_of_finite F
  let φ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ i
  AlgEquiv.ofBijective φ ((Finite.injective_iff_bijective (f := φ)).mp φ.injective)

/-- Applying `frobeniusAuto F i` computes $x^{|F|^i}$. -/
@[simp, grind =]
theorem frobeniusAuto_apply [FiniteDimensional F E] (i : ℕ) (x : E) :
    frobeniusAuto F i x = x ^ (Fintype.card F ^ i) :=
  (frobeniusPow_eq_frobeniusAlgHom_pow F i x).symm

/-- The $i$-th Frobenius power $\mathcal{C}^{[i]} = \{\bm{c}^{[i]} : \bm{c} \in \mathcal{C}\}$ of
a linear code $\mathcal{C} \subseteq E^\iota$ (`main.tex` line 160), defined as the $E$-span of
$\{\bm{c}^{[i]} : \bm{c} \in \mathcal{C}\}$ (which coincides set-theoretically with
$\{\bm{c}^{[i]} : \bm{c} \in \mathcal{C}\}$ whenever $E / F$ is finite-dimensional). -/
@[expose] def codeFrobeniusPow (i : ℕ) (C : LinearCode E ι) : LinearCode E ι :=
  Submodule.span E (vecFrobeniusPow (Fintype.card F) i '' (C : Set (ι → E)))

omit [Field F] [Algebra F E] in
/-- Definitional unfolding of `codeFrobeniusPow`. -/
theorem codeFrobeniusPow_def (i : ℕ) (C : LinearCode E ι) :
    codeFrobeniusPow F i C =
      Submodule.span E (vecFrobeniusPow (Fintype.card F) i '' (C : Set (ι → E))) := rfl

omit [Field F] [Algebra F E] in
/-- If $\bm{c} \in \mathcal{C}$, then $\bm{c}^{[i]} \in \mathcal{C}^{[i]}$. -/
theorem vecFrobeniusPow_mem_codeFrobeniusPow (i : ℕ) {C : LinearCode E ι} {c : ι → E}
    (hc : c ∈ C) :
    vecFrobeniusPow (Fintype.card F) i c ∈ codeFrobeniusPow F i C :=
  Submodule.subset_span ⟨c, hc, rfl⟩

omit [Field F] [Algebra F E] in
/-- At $i = 0$, $\mathcal{C}^{[0]} = \mathcal{C}$. -/
@[simp, grind =]
theorem codeFrobeniusPow_zero (C : LinearCode E ι) :
    codeFrobeniusPow F 0 C = C := by
  have himg : vecFrobeniusPow (Fintype.card F) 0 '' (C : Set (ι → E)) = (C : Set (ι → E)) := by
    ext x
    simp
  rw [codeFrobeniusPow_def, himg, Submodule.span_eq]

/-- Over a finite extension $E / F$, membership in $\mathcal{C}^{[i]}$ is exact:
$\bm{w} \in \mathcal{C}^{[i]} \iff \exists \bm{c} \in \mathcal{C},\ \bm{c}^{[i]} = \bm{w}$. -/
@[simp, grind =]
theorem mem_codeFrobeniusPow_iff [FiniteDimensional F E] {i : ℕ} {C : LinearCode E ι}
    {w : ι → E} :
    w ∈ codeFrobeniusPow F i C ↔ ∃ c ∈ C, vecFrobeniusPow (Fintype.card F) i c = w := by
  let S : Set (ι → E) := vecFrobeniusPow (Fintype.card F) i '' (C : Set (ι → E))
  let M : LinearCode E ι :=
    { toAddSubmonoid :=
        { carrier := S
          zero_mem' := ⟨0, C.zero_mem, by ext j; simp [vecFrobeniusPow, frobeniusPow]⟩
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            refine ⟨x + y, C.add_mem hx hy, ?_⟩
            ext j
            simp only [Pi.add_apply, vecFrobeniusPow_apply, ← frobeniusAuto_apply F]
            exact map_add (frobeniusAuto F i) (x j) (y j) }
      smul_mem' := by
        rintro a _ ⟨x, hx, rfl⟩
        refine ⟨(frobeniusAuto F i).symm a • x, C.smul_mem _ hx, ?_⟩
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, vecFrobeniusPow_apply, ← frobeniusAuto_apply F]
        rw [map_mul, AlgEquiv.apply_symm_apply] }
  have hsub : Submodule.span E S = M := Submodule.span_eq M
  change w ∈ Submodule.span E S ↔ w ∈ S
  rw [hsub]
  rfl

/-- If $G$ is a generator matrix of $\mathcal{C}$, then $G^{[i]}$ is a generator matrix of
$\mathcal{C}^{[i]}$. -/
theorem generatedBy_matFrobeniusPow {ρ : Type*} [Fintype ρ] (i : ℕ) (G : Matrix ρ ι E) :
    (matFrobeniusPow (Fintype.card F) i G).generatedBy =
      codeFrobeniusPow F i G.generatedBy := by
  apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]
    intro r
    rw [row_matFrobeniusPow]
    exact vecFrobeniusPow_mem_codeFrobeniusPow F i (G.row_mem_generatedBy r)
  · rw [codeFrobeniusPow_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [SetLike.mem_coe, Matrix.mem_generatedBy_iff]
    refine ⟨fun r ↦ frobeniusPow (Fintype.card F) i (a r), ?_⟩
    ext j
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, matFrobeniusPow_apply,
      vecFrobeniusPow_apply, ← frobeniusPow_def, frobeniusPow_eq_frobeniusAlgHom_pow F i,
      ← map_mul, ← map_sum]

/-- Over a finite extension $E / F$, $\dim_E(\mathcal{C}^{[i]}) = \dim_E \mathcal{C}$. -/
@[simp]
theorem finrank_codeFrobeniusPow [FiniteDimensional F E] [Finite ι] (i : ℕ)
    (C : LinearCode E ι) :
    Module.finrank E (codeFrobeniusPow F i C) = Module.finrank E C := by
  let _ := Fintype.ofFinite ι
  let e : (ι → E) → (ι → E) := vecFrobeniusPow (Fintype.card F) i
  have he_add : ∀ x y : ι → E, e (x + y) = e x + e y := fun x y ↦ by
    ext j
    simp only [e, Pi.add_apply, vecFrobeniusPow_apply, ← frobeniusAuto_apply F, map_add]
  have he_smul : ∀ (a : E) (x : ι → E), e (a • x) = frobeniusAuto F i a • e x := fun a x ↦ by
    ext j
    simp only [e, Pi.smul_apply, smul_eq_mul, vecFrobeniusPow_apply, ← frobeniusAuto_apply F,
      map_mul]
  let b := Module.finBasis E C
  have hli : LinearIndependent E (fun r ↦ (⟨e (b r),
      (mem_codeFrobeniusPow_iff F).mpr ⟨b r, (b r).2, rfl⟩⟩ : codeFrobeniusPow F i C)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hg' : ∑ r, g r • e (b r) = 0 := by
      simpa using congrArg Subtype.val hg
    have hsymm : ∑ r, ((frobeniusAuto F i).symm (g r)) • (b r : ι → E) = 0 := by
      ext j
      have hj := congrFun hg' j
      have hmap := congrArg (frobeniusAuto F i).symm hj
      simp only [Finset.sum_apply, Pi.zero_apply, map_sum, map_zero] at hmap
      rw [Finset.sum_apply]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hmap
      simp only [e, Pi.smul_apply, smul_eq_mul, vecFrobeniusPow_apply, ← frobeniusAuto_apply F,
        map_mul, AlgEquiv.symm_apply_apply]
    have hsub : ∑ r, ((frobeniusAuto F i).symm (g r)) • b r = 0 :=
      Subtype.ext (by simpa using hsymm)
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub r
    exact (AlgEquiv.symm (frobeniusAuto F i)).injective (by simpa using h0)
  have hspan : ⊤ ≤ Submodule.span E
      (Set.range fun r ↦ (⟨e (b r),
        (mem_codeFrobeniusPow_iff F).mpr ⟨b r, (b r).2, rfl⟩⟩ : codeFrobeniusPow F i C)) := by
    rintro ⟨w, hw⟩ -
    obtain ⟨c, hc, rfl⟩ := (mem_codeFrobeniusPow_iff F).mp hw
    have hcb : (⟨c, hc⟩ : C) = ∑ r, b.repr ⟨c, hc⟩ r • b r := (b.sum_repr ⟨c, hc⟩).symm
    have hc_eq : c = ∑ r, b.repr ⟨c, hc⟩ r • (b r : ι → E) := by
      have hval := congrArg Subtype.val hcb
      rw [Submodule.coe_sum] at hval
      simpa [Submodule.coe_smul] using hval
    have hec : e c = ∑ r, frobeniusAuto F i (b.repr ⟨c, hc⟩ r) • e (b r) := by
      have hsum_e : ∀ s : Finset (Fin (Module.finrank E C)),
          e (∑ r ∈ s, b.repr ⟨c, hc⟩ r • (b r : ι → E)) =
            ∑ r ∈ s, frobeniusAuto F i (b.repr ⟨c, hc⟩ r) • e (b r) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => ext j; simp [e, vecFrobeniusPow, frobeniusPow]
        | cons r s hrs ih =>
          rw [Finset.sum_cons, Finset.sum_cons, he_add, he_smul, ih]
      conv_lhs => rw [hc_eq]
      exact hsum_e Finset.univ
    have hsub_eq : (⟨e c, hw⟩ : codeFrobeniusPow F i C) =
        ∑ r, frobeniusAuto F i (b.repr ⟨c, hc⟩ r) • ⟨e (b r),
          (mem_codeFrobeniusPow_iff F).mpr ⟨b r, (b r).2, rfl⟩⟩ :=
      Subtype.ext (by simpa using hec)
    rw [hsub_eq]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  let b' := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b', Fintype.card_fin]

/-- **Definition 5 (`main.tex` line 162)**:
The $k \times n$ generator matrix
$G = (g_j^{[i]})_{0 \le i < k, 0 \le j < n}$ of an $[n, k]$ Gabidulin code over $E$. -/
@[expose] def gabidulinGenMatrix (q : ℕ) {n : ℕ} (k : ℕ) (g : Fin n → E) :
    Matrix (Fin k) (Fin n) E :=
  Matrix.of fun (i : Fin k) (j : Fin n) ↦ frobeniusPow q (i : ℕ) (g j)

/-- Entry formula for `gabidulinGenMatrix`. -/
@[simp, grind =]
theorem gabidulinGenMatrix_apply (q : ℕ) {n : ℕ} (k : ℕ) (g : Fin n → E)
    (i : Fin k) (j : Fin n) :
    gabidulinGenMatrix q k g i j = (g j) ^ (q ^ (i : ℕ)) := rfl

/-- Row $i$ of `gabidulinGenMatrix q k g` is $\bm{g}^{[i]}$. -/
@[simp]
theorem row_gabidulinGenMatrix (q : ℕ) {n : ℕ} (k : ℕ) (g : Fin n → E) (i : Fin k) :
    (gabidulinGenMatrix q k g).row i = vecFrobeniusPow q (i : ℕ) g := rfl

/-- **Definition 5 (`main.tex` line 162)**:
The $[n, k]$ **Gabidulin code** $\mathrm{Gab}_{n, k}(\bm{g}) \subseteq E^{\mathrm{Fin}\ n}$
generated by $\bm{g} \in E^{\mathrm{Fin}\ n}$ over a finite base field $F$ of cardinality
$q = |F|$. -/
@[expose] def gabidulinCode {n : ℕ} (k : ℕ) (g : Fin n → E) : LinearCode E (Fin n) :=
  (gabidulinGenMatrix (Fintype.card F) k g).generatedBy

omit [Field F] [Algebra F E] in
/-- Definitional unfolding of `gabidulinCode`. -/
theorem gabidulinCode_def {n : ℕ} (k : ℕ) (g : Fin n → E) :
    gabidulinCode F k g = (gabidulinGenMatrix (Fintype.card F) k g).generatedBy := rfl

omit [Field F] [Algebra F E] in
/-- `gabidulinGenMatrix (Fintype.card F) k g` is a generator matrix of `gabidulinCode F k g`. -/
theorem isGeneratorMatrix_gabidulinGenMatrix {n : ℕ} (k : ℕ) (g : Fin n → E) :
    (gabidulinCode F k g).IsGeneratorMatrix (gabidulinGenMatrix (Fintype.card F) k g) :=
  Matrix.isGeneratorMatrix_generatedBy _

omit [Field F] [Algebra F E] in
/-- At $k = 0$, $\mathrm{Gab}_{n, 0}(\bm{g}) = \bot$. -/
@[simp, grind =]
theorem gabidulinCode_zero {n : ℕ} (g : Fin n → E) :
    gabidulinCode F 0 g = ⊥ := by
  rw [gabidulinCode_def, Matrix.generatedBy_eq_span_rows, Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  exact i.elim0

omit [Field F] [Algebra F E] in
/-- Monotonicity of Gabidulin codes in the dimension parameter $k$:
for $k_1 \le k_2$, $\mathrm{Gab}_{n, k_1}(\bm{g}) \le \mathrm{Gab}_{n, k_2}(\bm{g})$. -/
@[gcongr]
theorem gabidulinCode_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (g : Fin n → E) :
    gabidulinCode F k₁ g ≤ gabidulinCode F k₂ g := by
  rw [gabidulinCode_def, Matrix.generatedBy_le_iff]
  intro i
  have hrow : (gabidulinGenMatrix (Fintype.card F) k₁ g).row i =
      (gabidulinGenMatrix (Fintype.card F) k₂ g).row ⟨i, i.is_lt.trans_le hk⟩ := rfl
  rw [hrow]
  exact Matrix.row_mem_generatedBy _ _

/-! ### 4. $q$-Linearized polynomial evaluation bridge and Theorem 2 -/

omit [Field F] [Algebra F E] in
/-- Multiplying a coefficient vector $a : \mathrm{Fin}\ k \to E$ by `gabidulinGenMatrix` evaluates
the $|F|$-linearized polynomial $\mathcal{L}_{|F|}(\sum_{i < k} a_i X^i)$ at each $g_j$. -/
theorem vecMul_gabidulinGenMatrix_eq_eval_qLinearizedMap {n k : ℕ} (g : Fin n → E)
    (a : Fin k → E) (j : Fin n) :
    (a ᵥ* gabidulinGenMatrix (Fintype.card F) k g) j =
      (Polynomial.qLinearizedMap E (Fintype.card F)
        (∑ i : Fin k, Polynomial.monomial (i : ℕ) (a i))).eval (g j) := by
  change _ = (Polynomial.evalRingHom (g j))
    (Polynomial.qLinearizedMap E (Fintype.card F)
      (∑ i : Fin k, Polynomial.monomial (i : ℕ) (a i)))
  rw [map_sum, map_sum, Matrix.vecMul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Key rank-nullity lower bound on the rank weight of any nonzero $q$-linearized evaluation
word: if $w_R(\bm{g}) = n$, $k \le n$, and $a : \mathrm{Fin}\ k \to E$ is nonzero, then
$n - k + 1 \le w_R(a ᵥ* G)$ (and in particular $1 \le k$ and $a ᵥ* G \neq 0$). -/
theorem card_sub_add_one_le_rankWeight_vecMul_gabidulinGenMatrix {n k : ℕ}
    {g : Fin n → E} (hg : rankWeight F g = n) (hkn : k ≤ n)
    {a : Fin k → E} (ha : a ≠ 0) :
    n - k + 1 ≤ rankWeight F (a ᵥ* gabidulinGenMatrix (Fintype.card F) k g) := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    exact ha (Subsingleton.elim a 0)
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let f : E[X] := ∑ i : Fin k, Polynomial.monomial (i : ℕ) (a i)
  have hf_coeff : ∀ i : Fin k, f.coeff (i : ℕ) = a i := by
    intro i
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro l _ hne
      have hne' : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  have hf_ne : f ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    simp only [Pi.zero_apply] at hi₀
    intro h0
    apply hi₀
    rw [← hf_coeff i₀, h0, Polynomial.coeff_zero]
  have hf_deg : f.natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
    exact (Polynomial.natDegree_monomial_le (m := (i : ℕ)) (a := a i)).trans (by omega)
  let P : E[X] := Polynomial.qLinearizedMap E (Nat.card F) f
  have hP_lin : P.IsQLinearized (Nat.card F) :=
    Polynomial.isQLinearized_qLinearizedMap (Nat.card F) f
  have hq_nat : Nat.card F = q := Nat.card_eq_fintype_card
  have hP_ne : P ≠ 0 :=
    mt (Polynomial.qLinearizedMap_eq_zero_iff (hq_nat ▸ hq)).mp hf_ne
  have hP_deg : P.natDegree ≤ q ^ (k - 1) := by
    rw [Polynomial.natDegree_qLinearizedMap (hq_nat ▸ hq) hf_ne, hq_nat]
    exact Nat.pow_le_pow_right (zero_lt_one.trans hq) hf_deg
  let φ : E →ₗ[F] E := hP_lin.evalLinearMap
  have hvec : a ᵥ* gabidulinGenMatrix q k g = fun j ↦ φ (g j) := by
    ext j
    rw [vecMul_gabidulinGenMatrix_eq_eval_qLinearizedMap F g a j]
    change (Polynomial.qLinearizedMap E q f).eval (g j) = P.eval (g j)
    rw [← hq_nat]
  let W : Submodule F E := rankSupport F g
  have hsupp : rankSupport F (a ᵥ* gabidulinGenMatrix q k g) =
      LinearMap.range (φ.domRestrict W) := by
    have hrng : Set.range (fun j ↦ φ (g j)) = φ '' Set.range g := Set.range_comp φ g
    rw [hvec, rankSupport_def, hrng, ← Submodule.map_span, ← rankSupport_def]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.domRestrict_apply]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩, fun ⟨⟨x, hx⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩
  let K : Submodule F W := LinearMap.ker (φ.domRestrict W)
  have hrn : rankWeight F (a ᵥ* gabidulinGenMatrix q k g) + Module.finrank F K = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict W)
    rw [← hsupp, ← rankWeight_def, ← rankWeight_def, hg] at h
    exact h
  have : Module.Finite F W := instFiniteRankSupport F g
  have : Finite W := Module.finite_of_finite F
  have : Finite K := Subtype.finite
  let _ : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = q ^ Module.finrank F K :=
    Module.card_eq_pow_finrank (K := F) (V := K)
  have hK_le_roots : Fintype.card K ≤ P.natDegree := by
    classical
    let emb : K ↪ E :=
      ⟨fun x ↦ (x.1 : E), fun x y h ↦ Subtype.ext (Subtype.ext h)⟩
    have hsub : Finset.univ.map emb ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact LinearMap.mem_ker.mp z.2
    calc Fintype.card K
        = (Finset.univ.map emb).card := by simp
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hK_dim : Module.finrank F K ≤ k - 1 :=
    (Nat.pow_le_pow_iff_right hq).mp (hK_card ▸ hK_le_roots.trans hP_deg)
  omega

/-- When $w_R(\bm{g}) = n$ and $k \le n$, the rows of `gabidulinGenMatrix (Fintype.card F) k g`
are $E$-linearly independent. -/
theorem linearIndependent_row_gabidulinGenMatrix {n k : ℕ}
    {g : Fin n → E} (hg : rankWeight F g = n) (hkn : k ≤ n) :
    LinearIndependent E (gabidulinGenMatrix (Fintype.card F) k g).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra ha_ne
  have ha_ne' : a ≠ 0 := fun h ↦ ha_ne (fun i ↦ congrFun h i)
  have hvec : a ᵥ* gabidulinGenMatrix (Fintype.card F) k g = 0 := by
    rw [Matrix.vecMul_eq_sum]
    exact ha
  have hle := card_sub_add_one_le_rankWeight_vecMul_gabidulinGenMatrix F hg hkn ha_ne'
  rw [hvec, rankWeight_zero] at hle
  omega

/-- When $w_R(\bm{g}) = n$ and $k \le n$, the Gabidulin code $\mathrm{Gab}_{n, k}(\bm{g})$ has
dimension $\dim_E \mathrm{Gab}_{n, k}(\bm{g}) = k$. -/
theorem finrank_gabidulinCode {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hkn : k ≤ n) :
    Module.finrank E (gabidulinCode F k g) = k := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_gabidulinGenMatrix F k g)
    (linearIndependent_row_gabidulinGenMatrix F hg hkn)
  simpa using h.symm

/-- At $k = n$ with $w_R(\bm{g}) = n$, $\mathrm{Gab}_{n, n}(\bm{g}) = \top$. -/
theorem gabidulinCode_self_eq_top {n : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) :
    gabidulinCode F n g = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_gabidulinCode F hg le_rfl, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For $1 \le k \le n$ and $w_R(\bm{g}) = n$, $\mathrm{Gab}_{n, k}(\bm{g}) \neq \bot$. -/
theorem gabidulinCode_ne_bot {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    gabidulinCode F k g ≠ ⊥ := by
  intro hbot
  have hdim := finrank_gabidulinCode F hg hkn
  rw [hbot, finrank_bot] at hdim
  omega

/-- Every nonzero codeword $\bm{c} \in \mathrm{Gab}_{n, k}(\bm{g})$ (with $w_R(\bm{g}) = n$ and
$k \le n$) has rank weight $w_R(\bm{c}) \ge n - k + 1$. -/
theorem card_sub_add_one_le_rankWeight_of_mem_gabidulinCode {n k : ℕ}
    {g : Fin n → E} (hg : rankWeight F g = n) (hkn : k ≤ n)
    {c : Fin n → E} (hc : c ∈ gabidulinCode F k g) (hne : c ≠ 0) :
    n - k + 1 ≤ rankWeight F c := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact hne (Matrix.zero_vecMul _)
  exact card_sub_add_one_le_rankWeight_vecMul_gabidulinGenMatrix F hg hkn ha

/-- **Theorem 6 (`main.tex` line 175)**:
The minimum rank distance of an $[n, k]$ Gabidulin code $\mathrm{Gab}_{n, k}(\bm{g})$
(with $1 \le k \le n$ and $w_R(\bm{g}) = n$) attains the Singleton-type bound:
$d_R(\mathrm{Gab}_{n, k}(\bm{g})) = n - k + 1$. -/
theorem minRankDist_gabidulinCode {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    minRankDist F (gabidulinCode F k g) = n - k + 1 := by
  have hne := gabidulinCode_ne_bot F hg hk hkn
  apply le_antisymm
  · exact singleton_rank_bound F hk (finrank_gabidulinCode F hg hkn)
  · rw [le_minRankDist_iff F hne]
    exact fun c hc hne_c ↦ card_sub_add_one_le_rankWeight_of_mem_gabidulinCode F hg hkn hc hne_c

/-- **Theorem 6 (`main.tex` line 175)**:
Every $[n, k]$ Gabidulin code $\mathrm{Gab}_{n, k}(\bm{g})$ (with $1 \le k \le n$ and
$w_R(\bm{g}) = n$) is a Maximum Rank Distance (`IsMRD`) code. -/
theorem isMRD_gabidulinCode {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsMRD F (gabidulinCode F k g) := by
  rw [isMRD_iff_minRankDist_eq F (gabidulinCode_ne_bot F hg hk hkn),
    minRankDist_gabidulinCode F hg hk hkn, finrank_gabidulinCode F hg hkn, Fintype.card_fin]

/-- By Remark 1 and Theorem 6, every $[n, k]$ Gabidulin code (with $1 \le k \le n$ and
$w_R(\bm{g}) = n$) is Maximum Distance Separable (`TauCeti.IsMDS`) in the Hamming metric, with
$d_H(\mathrm{Gab}_{n, k}(\bm{g})) = n - k + 1$. -/
theorem isMDS_gabidulinCode [DecidableEq E] {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    TauCeti.IsMDS (gabidulinCode F k g) :=
  (isMRD_gabidulinCode F hg hk hkn).isMDS

/-- The minimum Hamming distance of an $[n, k]$ Gabidulin code (with $1 \le k \le n$ and
$w_R(\bm{g}) = n$) is $n - k + 1$. -/
theorem hammingMinDist_gabidulinCode [DecidableEq E] {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (gabidulinCode F k g : Set (Fin n → E)).hammingMinDist = n - k + 1 := by
  simpa [finrank_gabidulinCode F hg hkn] using
    (isMRD_gabidulinCode F hg hk hkn).hammingMinDist_eq

/-- **Unique rank-error decoding capability of Gabidulin codes (`main.tex` line 179)**:
The Gabidulin code $\mathrm{Gab}_{n, k}(\bm{g})$ uniquely corrects up to
$\lfloor \frac{n - k}{2} \rfloor$ rank errors: if $\bm{c}_1 + \bm{e}_1 = \bm{c}_2 + \bm{e}_2$
with $\bm{c}_1, \bm{c}_2 \in \mathrm{Gab}_{n, k}(\bm{g})$ and
$w_R(\bm{e}_1), w_R(\bm{e}_2) \le \lfloor \frac{n - k}{2} \rfloor$, then
$\bm{e}_1 = \bm{e}_2$ and $\bm{c}_1 = \bm{c}_2$. -/
theorem gabidulin_unique_rank_decoding {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hkn : k ≤ n)
    {c₁ c₂ e₁ e₂ : Fin n → E}
    (hc₁ : c₁ ∈ gabidulinCode F k g) (hc₂ : c₂ ∈ gabidulinCode F k g)
    (he₁ : rankWeight F e₁ ≤ (n - k) / 2) (he₂ : rankWeight F e₂ ≤ (n - k) / 2)
    (hy : c₁ + e₁ = c₂ + e₂) :
    e₁ = e₂ ∧ c₁ = c₂ := by
  have hce : c₁ - c₂ = e₂ - e₁ := by
    ext j
    have hj := congrFun hy j
    dsimp at hj ⊢
    linear_combination hj
  have hc_sub : c₁ - c₂ ∈ gabidulinCode F k g := (gabidulinCode F k g).sub_mem hc₁ hc₂
  by_cases hne : c₁ - c₂ = 0
  · have hc_eq : c₁ = c₂ := sub_eq_zero.mp hne
    subst hc_eq
    exact ⟨add_left_cancel hy, rfl⟩
  · exfalso
    have hlow := card_sub_add_one_le_rankWeight_of_mem_gabidulinCode F hg hkn hc_sub hne
    have hhigh : rankWeight F (c₁ - c₂) ≤ n - k := by
      rw [hce]
      calc rankWeight F (e₂ - e₁)
          ≤ rankWeight F e₂ + rankWeight F e₁ := rankWeight_sub_le F e₂ e₁
        _ ≤ (n - k) / 2 + (n - k) / 2 := Nat.add_le_add he₂ he₁
        _ ≤ n - k := by omega
    omega

/-- Syndrome version of `gabidulin_unique_rank_decoding`: if $H$ is a parity-check matrix of
$\mathrm{Gab}_{n, k}(\bm{g})$ and two error vectors $\bm{e}_1, \bm{e}_2 \in E^{\mathrm{Fin}\ n}$
with $w_R(\bm{e}_1), w_R(\bm{e}_2) \le \lfloor \frac{n - k}{2} \rfloor$ have the same syndrome
$H *ᵥ \bm{e}_1 = H *ᵥ \bm{e}_2$ (equivalently $\bm{e}_1 H^T = \bm{e}_2 H^T$), then
$\bm{e}_1 = \bm{e}_2$. -/
theorem gabidulin_unique_syndrome_decoding {n k : ℕ} {ρ : Type*}
    {g : Fin n → E} (hg : rankWeight F g = n) (hkn : k ≤ n)
    {H : Matrix ρ (Fin n) E} (hH : (gabidulinCode F k g).IsParityCheckMatrix H)
    {e₁ e₂ : Fin n → E}
    (he₁ : rankWeight F e₁ ≤ (n - k) / 2) (he₂ : rankWeight F e₂ ≤ (n - k) / 2)
    (hsyn : H *ᵥ e₁ = H *ᵥ e₂) :
    e₁ = e₂ := by
  have hmem : e₂ - e₁ ∈ gabidulinCode F k g := by
    rw [LinearCode.isParityCheckMatrix_def] at hH
    rw [← hH, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, hsyn, sub_self]
  have heq : (e₂ - e₁) + e₁ = 0 + e₂ := by abel
  exact (gabidulin_unique_rank_decoding F hg hkn hmem
    (gabidulinCode F k g).zero_mem he₁ he₂ heq).1

/-! ### 5. Theorem 7 (`main.tex` line 181: The dual of a Gabidulin code is a Gabidulin code) -/

/-- Every nonzero vector $\bm{h} \in \mathrm{Gab}_{n, n - 1}(\bm{g})^\perp$ (with $1 \le n$ and
$w_R(\bm{g}) = n$) has full rank weight $w_R(\bm{h}) = n$. -/
theorem rankWeight_eq_of_mem_euclideanDual_gabidulinCode_sub_one {n : ℕ}
    {g : Fin n → E} (hg : rankWeight F g = n) (hn : 1 ≤ n)
    {h : Fin n → E} (hh : h ∈ (gabidulinCode F (n - 1) g).euclideanDual) (hne : h ≠ 0) :
    rankWeight F h = n := by
  classical
  suffices hli : LinearIndependent F h by
    have hcard := (rankWeight_eq_card_iff_linearIndependent F).mpr hli
    simpa using hcard
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  push Not at hc_ne
  obtain ⟨j₀, hcj₀⟩ := hc_ne
  let a : Fin n → F := fun l ↦ (c j₀)⁻¹ * c l
  have hh_j₀ : h j₀ = -∑ l ∈ Finset.univ.erase j₀, a l • h l := by
    have hsum : c j₀ • h j₀ + ∑ l ∈ Finset.univ.erase j₀, c l • h l = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun l ↦ c l • h l) (Finset.mem_univ j₀)]
      exact hc
    have h1 : (c j₀)⁻¹ • (c j₀ • h j₀ + ∑ l ∈ Finset.univ.erase j₀, c l • h l) = 0 := by
      rw [hsum, smul_zero]
    rw [smul_add, inv_smul_smul₀ hcj₀, Finset.smul_sum] at h1
    have h2 : h j₀ + ∑ l ∈ Finset.univ.erase j₀, a l • h l = 0 := by
      simpa [a, mul_smul] using h1
    exact eq_neg_of_add_eq_zero_left h2
  let g' : Fin n → E := fun l ↦ if l = j₀ then g j₀ else g l - a l • g j₀
  have hsupp_eq : rankSupport F g' = rankSupport F g := by
    apply le_antisymm
    · rw [rankSupport_def, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      dsimp [g']
      split_ifs with hl
      · exact apply_mem_rankSupport F g j₀
      · exact (rankSupport F g).sub_mem (apply_mem_rankSupport F g l)
          ((rankSupport F g).smul_mem (a l) (apply_mem_rankSupport F g j₀))
    · rw [rankSupport_def, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      by_cases hl : l = j₀
      · subst hl
        have : g l = g' l := by simp [g']
        rw [this]
        exact apply_mem_rankSupport F g' l
      · have : g l = g' l + a l • g' j₀ := by
          simp [g', hl]
        rw [this]
        exact (rankSupport F g').add_mem (apply_mem_rankSupport F g' l)
          ((rankSupport F g').smul_mem (a l) (apply_mem_rankSupport F g' j₀))
  have hg' : rankWeight F g' = n := by
    rw [rankWeight_def, hsupp_eq, ← rankWeight_def, hg]
  let h' : Fin n → E := fun l ↦ if l = j₀ then 0 else h l
  have hh'_mem : h' ∈ (gabidulinCode F (n - 1) g').euclideanDual := by
    rw [gabidulinCode_def, Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
    rintro _ ⟨r, rfl⟩
    rw [row_gabidulinGenMatrix, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : vecFrobeniusPow (Fintype.card F) (r : ℕ) g' j₀ * h' j₀ = 0 := by
      simp [h']
    rw [h0, zero_add]
    have hterm : ∀ l ∈ Finset.univ.erase j₀,
        vecFrobeniusPow (Fintype.card F) (r : ℕ) g' l * h' l =
          vecFrobeniusPow (Fintype.card F) (r : ℕ) g l * h l -
            vecFrobeniusPow (Fintype.card F) (r : ℕ) g j₀ * (a l • h l) := by
      intro l hl
      have hne_l : l ≠ j₀ := Finset.ne_of_mem_erase hl
      have hg'_l : g' l = g l - a l • g j₀ := ite_eq_right_iff.mpr fun h ↦ False.elim (hne_l h)
      have hh'_l : h' l = h l := ite_eq_right_iff.mpr fun h ↦ False.elim (hne_l h)
      rw [vecFrobeniusPow_apply, vecFrobeniusPow_apply, vecFrobeniusPow_apply, hg'_l, hh'_l,
        ← frobeniusPow_def, ← frobeniusPow_def, ← frobeniusPow_def,
        frobeniusPow_eq_frobeniusAlgHom_pow F (r : ℕ), map_sub, map_smul,
        ← frobeniusPow_eq_frobeniusAlgHom_pow, ← frobeniusPow_eq_frobeniusAlgHom_pow]
      simp only [Algebra.smul_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have horth : vecFrobeniusPow (Fintype.card F) (r : ℕ) g ⬝ᵥ h = 0 :=
      Submodule.mem_euclideanDual.mp hh _
        (Matrix.row_mem_generatedBy (gabidulinGenMatrix (Fintype.card F) (n - 1) g) r)
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at horth
    rw [hh_j₀, mul_neg] at horth
    linear_combination horth
  have hh'_zero : h' = 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · ext l
      have hl : l = j₀ := Subsingleton.elim l j₀
      simp [h', hl]
    · have hk1 : 1 ≤ n - 1 := by omega
      have hkn1 : n - 1 ≤ n := by omega
      have hmds : TauCeti.IsMDS (gabidulinCode F (n - 1) g') :=
        isMDS_gabidulinCode F hg' hk1 hkn1
      have htop : gabidulinCode F (n - 1) g' ≠ ⊤ := by
        intro htop
        have hdim := finrank_gabidulinCode F hg' hkn1
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
        omega
      have hdual_mds : TauCeti.IsMDS (gabidulinCode F (n - 1) g').euclideanDual :=
        (TauCeti.isMDS_iff_isMDS_euclideanDual hmds.ne_bot htop).mp hmds
      have hdual_dim : Module.finrank E (gabidulinCode F (n - 1) g').euclideanDual = 1 := by
        have hsum := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F (n - 1) g')
        rw [finrank_gabidulinCode F hg' hkn1, Fintype.card_fin] at hsum
        omega
      have hdual_dist :
          ((gabidulinCode F (n - 1) g').euclideanDual : Set (Fin n → E)).hammingMinDist = n := by
        have h2 := hdual_mds.finrank_add_hammingMinDist
        rw [hdual_dim, Fintype.card_fin] at h2
        omega
      by_contra hh'_ne
      have hwt_ge : n ≤ hammingNorm h' := by
        have hmin := Set.hammingMinDist_le_hammingNorm
          (gabidulinCode F (n - 1) g').euclideanDual.zero_mem hh'_mem hh'_ne
        omega
      have hwt_lt : hammingNorm h' < n := by
        rw [hammingNorm]
        have hsub : (Finset.univ.filter fun l : Fin n ↦ h' l ≠ 0) ⊆
            Finset.univ.erase j₀ := by
          intro l hl
          rw [Finset.mem_filter] at hl
          rw [Finset.mem_erase]
          refine ⟨fun hEq ↦ hl.2 (by simp [h', hEq]), Finset.mem_univ l⟩
        calc (Finset.univ.filter fun l : Fin n ↦ h' l ≠ 0).card
            ≤ (Finset.univ.erase j₀).card := Finset.card_le_card hsub
          _ = n - 1 := by simp [Finset.card_erase_of_mem]
          _ < n := by omega
      omega
  apply hne
  ext l
  by_cases hl : l = j₀
  · subst hl
    rw [hh_j₀, Pi.zero_apply]
    simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ne : i ≠ l := Finset.ne_of_mem_erase hi
    have hhi : h i = h' i := by simp [h', hi_ne]
    rw [hhi, hh'_zero, Pi.zero_apply, smul_zero]
  · have hhl : h l = h' l := by simp [h', hl]
    rw [hhl, hh'_zero]

/-- Given a dual generator $\bm{h} \in \mathrm{Gab}_{n, n - 1}(\bm{g})^\perp$ with
$w_R(\bm{h}) = n$, its inverse Frobenius shift
$\bm{h}^{q^{-(n - k - 1)}} = (\sigma^{n - k - 1})^{-1}(\bm{h})$ has rank weight $n$ and generates
the Euclidean dual $\mathrm{Gab}_{n, k}(\bm{g})^\perp =
\mathrm{Gab}_{n, n - k}(\bm{h}^{q^{-(n - k - 1)}})$. -/
theorem euclideanDual_gabidulinCode_eq_of_mem_dual_sub_one [FiniteDimensional F E]
    {n k : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k < n)
    {h : Fin n → E} (hh : h ∈ (gabidulinCode F (n - 1) g).euclideanDual) (hne : h ≠ 0) :
    let d : Fin n → E := fun j ↦ (frobeniusAuto F (n - k - 1)).symm (h j)
    rankWeight F d = n ∧
      (gabidulinCode F k g).euclideanDual = gabidulinCode F (n - k) d := by
  intro d
  have hn : 1 ≤ n := hk.trans hkn.le
  have hh_rk : rankWeight F h = n :=
    rankWeight_eq_of_mem_euclideanDual_gabidulinCode_sub_one F hg hn hh hne
  have hd_rk : rankWeight F d = n := by
    change rankWeight F (fun j ↦ (frobeniusAuto F (n - k - 1)).symm.toLinearEquiv (h j)) = n
    rw [rankWeight_comp_linearEquiv, hh_rk]
  refine ⟨hd_rk, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [gabidulinCode_def, Matrix.generatedBy_le_iff]
    intro s
    rw [Submodule.mem_euclideanDual, gabidulinCode_def, Matrix.generatedBy_eq_span_rows]
    intro x hx
    refine Submodule.span_induction ?_ ?_
      (fun _ _ _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [smul_dotProduct, hx, smul_zero]) hx
    · rintro _ ⟨r, rfl⟩
      rw [row_gabidulinGenMatrix, row_gabidulinGenMatrix, dotProduct]
      have hidx : (r : ℕ) + (n - k - 1 - (s : ℕ)) < n - 1 := by omega
      let idx : Fin (n - 1) := ⟨(r : ℕ) + (n - k - 1 - (s : ℕ)), hidx⟩
      have horth : vecFrobeniusPow (Fintype.card F) (idx : ℕ) g ⬝ᵥ h = 0 :=
        Submodule.mem_euclideanDual.mp hh _
          (Matrix.row_mem_generatedBy (gabidulinGenMatrix (Fintype.card F) (n - 1) g) idx)
      apply (frobeniusAuto F (n - k - 1 - (s : ℕ))).injective
      rw [map_zero, map_sum]
      rw [← horth, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      congr 1
      · simp only [frobeniusAuto_apply, vecFrobeniusPow_apply, ← frobeniusPow_def,
          frobeniusPow_frobeniusPow]
        rfl
      · have hcomp : frobeniusPow (Fintype.card F) (n - k - 1 - (s : ℕ))
            (frobeniusPow (Fintype.card F) (s : ℕ) (d j)) =
            frobeniusPow (Fintype.card F) (n - k - 1) (d j) := by
          rw [frobeniusPow_frobeniusPow]
          congr 1
          omega
        have h1 : frobeniusAuto F (n - k - 1 - (s : ℕ))
            (vecFrobeniusPow (Fintype.card F) (s : ℕ) d j) =
            frobeniusPow (Fintype.card F) (n - k - 1 - (s : ℕ))
              (frobeniusPow (Fintype.card F) (s : ℕ) (d j)) := by
          simp [frobeniusAuto_apply, vecFrobeniusPow_apply]
        rw [h1, hcomp, frobeniusPow_eq_frobeniusAlgHom_pow F (n - k - 1)]
        exact (frobeniusAuto F (n - k - 1)).apply_symm_apply (h j)
    · exact zero_dotProduct _
  · have hsum := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F k g)
    rw [finrank_gabidulinCode F hg hkn.le, Fintype.card_fin] at hsum
    rw [finrank_gabidulinCode F hd_rk (by omega)]
    omega

/-- **Theorem 7 (`main.tex` line 181)**:
The Euclidean dual of an $[n, k]$ Gabidulin code $\mathrm{Gab}_{n, k}(\bm{g})$ (with
$1 \le k < n$ and $w_R(\bm{g}) = n$) is also a Gabidulin code: there exists
$\bm{h} \in \mathrm{Gab}_{n, n - 1}(\bm{g})^\perp$ with $w_R(\bm{h}) = n$ such that
$\mathrm{Gab}_{n, k}(\bm{g})^\perp = \mathrm{Gab}_{n, n - k}(\bm{h}^{q^{-(n - k - 1)}})$. -/
theorem euclideanDual_gabidulinCode_eq [FiniteDimensional F E]
    {n k : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ h ∈ (gabidulinCode F (n - 1) g).euclideanDual,
      rankWeight F h = n ∧
      rankWeight F (fun j ↦ (frobeniusAuto F (n - k - 1)).symm (h j)) = n ∧
      (gabidulinCode F k g).euclideanDual =
        gabidulinCode F (n - k) (fun j ↦ (frobeniusAuto F (n - k - 1)).symm (h j)) := by
  have hdual_ne : (gabidulinCode F (n - 1) g).euclideanDual ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F (n - 1) g)
    rw [hbot, finrank_bot, add_zero, finrank_gabidulinCode F hg (by omega),
      Fintype.card_fin] at hsum
    omega
  obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
  have hmain := euclideanDual_gabidulinCode_eq_of_mem_dual_sub_one F hg hk hkn hh hne
  exact ⟨h, hh,
    rankWeight_eq_of_mem_euclideanDual_gabidulinCode_sub_one F hg (hk.trans hkn.le) hh hne,
    hmain.1, hmain.2⟩

end FrobeniusAndGabidulin

end Papers.arxiv_2107_01610

end
