module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elyas Sabeti, Peter X. K. Song, Alfred O.
   Hero, "Data Discovery Using Lossless Compression-Based Sparse Representation",
   arXiv:2103.08765 (v2), https://arxiv.org/abs/2103.08765. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08765.SparseModel

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Optimal Sparse Representation Using Minimum Description Length

Formalization of the optimal lossless compression-based sparse representation in an orthonormal
wavelet basis under the Minimum Description Length (MDL) principle:

1. **Magnitude-ranking bijection and thresholding operators**: strict linear order properties of
   `magStrictLt`, bijectivity of `magRank` onto $\{0, \ldots, l - 1\}$, cardinality and partition
   identities for `smallestMagIndices` and `largestMagIndices`, orthogonal complementary
   decomposition $\triangle^{(k)}(\mathbf{y}) + \nabla^{(l-k)}(\mathbf{y}) = \mathbf{y}$, and the
   best $k$-sparse approximation theorem
   $\|\nabla^{(l-k)}\mathbf{y}\|^2 \le \|\mathbf{y} - \boldsymbol{\alpha}\|^2$ for all
   $\|\boldsymbol{\alpha}\|_0 \le k$.
2. **Maximum likelihood estimators**: closed-form maximum likelihood estimators
   $\boldsymbol{\widehat{\alpha}}^{(k)} = \triangle^{(k)}(\mathbf{W}\mathbf{x})$ and
   $\widehat{\sigma}^2 =
   \frac{1}{l}\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\widehat{\alpha}}^{(k)}\|^2 =
   \frac{1}{l}\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$, evaluated negative base-$2$
   log-likelihood at the MLE, and joint optimality over all $k$-sparse models
   $(\boldsymbol{\alpha}, \sigma^2)$.
3. **Binomial coefficient entropy bounds**: information-theoretic bounds
   $\log_2 \binom{l}{k} \le l H(k/l)$,
   $\log_2 \binom{l}{k} \le l H(k/l) - 1$ for $1 \le k < l$, and the Cover–Thomas bound
   $\log_2 \binom{l}{k} \le l H(k/l) + \frac{1}{2}\log_2 l + \log_2 \frac{\pi}{8}$.
4. **Optimal sparse MDL codelength decomposition**: three-part MDL codelength components
   $L(k)$, $L(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2 \mid k)$, and
   $L(\mathbf{x} \mid \boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2, k)$, exact
   separation of the total MDL codelength into the $k$-dependent objective $J(k)$ plus the
   $k$-independent constant, and existence and characterization of the optimal sparsity level $k$
   and minimum codelength $L$.
5. **Complexity-error trade-off and boundary divergence**: strict monotonicity of the complexity
   codelength on $0 \le k \le l/2$, antitonicity of the error codelength in $k$, vanishing of the
   residual at $k = l$, and divergence $\log_2 r \to -\infty$ as $r \to 0^+$.

## Main declarations
* `Papers.«arxiv-2103.08765».magStrictLt_irrefl`,
  `Papers.«arxiv-2103.08765».magStrictLt_trans`,
  `Papers.«arxiv-2103.08765».magStrictLt_asymm`,
  `Papers.«arxiv-2103.08765».magStrictLt_trichotomous`,
  `Papers.«arxiv-2103.08765».magRank_lt_length`,
  `Papers.«arxiv-2103.08765».magRank_lt_iff_magStrictLt`,
  `Papers.«arxiv-2103.08765».magRank_injective`,
  `Papers.«arxiv-2103.08765».image_magRank_univ`,
  `Papers.«arxiv-2103.08765».card_smallestMagIndices`,
  `Papers.«arxiv-2103.08765».card_largestMagIndices`.
* `Papers.«arxiv-2103.08765».keepLargest_add_keepSmallest`,
  `Papers.«arxiv-2103.08765».sub_keepLargest_eq_keepSmallest`,
  `Papers.«arxiv-2103.08765».inner_keepLargest_keepSmallest`,
  `Papers.«arxiv-2103.08765».norm_keepLargest_sq_add_norm_keepSmallest_sq`,
  `Papers.«arxiv-2103.08765».norm_keepSmallest_sub_sq_le_norm_sub_sq`.
* `Papers.«arxiv-2103.08765».mleWaveletCoeffs`,
  `Papers.«arxiv-2103.08765».mleNoiseVar`,
  `Papers.«arxiv-2103.08765».mleNoiseVar_eq_keepSmallest_norm_sq`,
  `Papers.«arxiv-2103.08765».norm_sub_waveletRecon_mleWaveletCoeffs_sq_le`,
  `Papers.«arxiv-2103.08765».gaussianNegLogLikelihood_mle_eq`,
  `Papers.«arxiv-2103.08765».gaussianNegLogLikelihood_mle_le`.
* `Papers.«arxiv-2103.08765».supportIndexCodelength`,
  `Papers.«arxiv-2103.08765».log2_choose_le_mul_binaryEntropyBits`,
  `Papers.«arxiv-2103.08765».log2_choose_le_mul_binaryEntropyBits_sub_one`,
  `Papers.«arxiv-2103.08765».log2_choose_le_cover_thomas`.
* `Papers.«arxiv-2103.08765».sparsityIndexCodelength`,
  `Papers.«arxiv-2103.08765».exactParamCodelength`,
  `Papers.«arxiv-2103.08765».approxParamCodelength`,
  `Papers.«arxiv-2103.08765».sparseDataCodelength`,
  `Papers.«arxiv-2103.08765».totalSparseMDLCodelength`,
  `Papers.«arxiv-2103.08765».exactTotalSparseMDLCodelength`,
  `Papers.«arxiv-2103.08765».totalSparseMDLCodelength_eq_objective_add_constant`,
  `Papers.«arxiv-2103.08765».exactTotalSparseMDLCodelength_le_objective_add_constant`,
  `Papers.«arxiv-2103.08765».IsOptimalSparsity`,
  `Papers.«arxiv-2103.08765».optimalSparsityK`,
  `Papers.«arxiv-2103.08765».optimalSparseCodelength_eq_inf_totalSparseMDLCodelength`.
* `Papers.«arxiv-2103.08765».complexityCodelength`,
  `Papers.«arxiv-2103.08765».errorCodelength`,
  `Papers.«arxiv-2103.08765».sparseMDLObjective_eq_complexity_add_error`,
  `Papers.«arxiv-2103.08765».complexityCodelength_strictMono`,
  `Papers.«arxiv-2103.08765».errorCodelength_anti`,
  `Papers.«arxiv-2103.08765».norm_keepSmallest_sub_self_eq_zero`,
  `Papers.«arxiv-2103.08765».tendsto_log2_residual_atBot`.

## Source correspondence
* `ICASSP2021_Final.tex`, Section 2.2 (`\label{sec:SparRepMDL}`),
  optimal sparse representation theorem (`\label{thm:OptimalK}`), its proof (lines 137–168), and
  conclusions (i) and (ii) (line 171 and `\label{fig:ComplexityVsError}`).

## Formalization notes
None.
-/

public section

open Filter Finset Function Matrix Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2103_08765

/-! ### 1. Magnitude Rank Bijection and Properties of $\triangle^{(k)}$ and $\nabla^{(k)}$ -/

/-- Irreflexivity of the strict magnitude-ordering relation `magStrictLt`. -/
theorem magStrictLt_irrefl {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    ¬magStrictLt y i i := by
  rw [magStrictLt_def]
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- Transitivity of the strict magnitude-ordering relation `magStrictLt`. -/
theorem magStrictLt_trans {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) {a b c : Fin l}
    (hab : magStrictLt y a b) (hbc : magStrictLt y b c) :
    magStrictLt y a c := by
  rw [magStrictLt_def] at hab hbc ⊢
  rcases hab with hab | ⟨hab_eq, hab_lt⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_lt⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hab.trans_eq hbc_eq)
  · exact Or.inl (hab_eq.trans_lt hbc)
  · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_lt.trans hbc_lt⟩

/-- Asymmetry of the strict magnitude-ordering relation `magStrictLt`. -/
theorem magStrictLt_asymm {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) {a b : Fin l}
    (hab : magStrictLt y a b) :
    ¬magStrictLt y b a :=
  fun hba ↦ magStrictLt_irrefl y a (magStrictLt_trans y hab hba)

/-- Trichotomy of the strict magnitude-ordering relation `magStrictLt` on `Fin l`. -/
theorem magStrictLt_trichotomous {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (a b : Fin l) :
    magStrictLt y a b ∨ a = b ∨ magStrictLt y b a := by
  rw [magStrictLt_def, magStrictLt_def]
  rcases lt_trichotomy |y a| |y b| with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hba⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Every coordinate's magnitude rank in a length-$l$ vector is strictly less than $l$. -/
theorem magRank_lt_length {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    magRank y i < l := by
  classical
  rw [magRank_def]
  have hss : Finset.univ.filter (fun j : Fin l ↦ magStrictLt y j i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [magStrictLt_irrefl]
  simpa using Finset.card_lt_card hss

private theorem magRank_lt_of_magStrictLt {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) {j i : Fin l}
    (hji : magStrictLt y j i) :
    magRank y j < magRank y i := by
  classical
  rw [magRank_def, magRank_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · simp [hji]
    · simp [magStrictLt_irrefl]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact magStrictLt_trans y hk hji

/-- Magnitude rank strictly preserves and reflects `magStrictLt`. -/
theorem magRank_lt_iff_magStrictLt {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (j i : Fin l) :
    magRank y j < magRank y i ↔ magStrictLt y j i := by
  refine ⟨fun h ↦ ?_, magRank_lt_of_magStrictLt y⟩
  rcases magStrictLt_trichotomous y j i with hji | rfl | hij
  · exact hji
  · exact absurd h (lt_irrefl _)
  · exact absurd (magRank_lt_of_magStrictLt y hij) (not_lt_of_gt h)

/-- The magnitude rank function `magRank y : Fin l → ℕ` is injective. -/
theorem magRank_injective {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    Function.Injective (magRank y) := by
  intro j i hji
  rcases magStrictLt_trichotomous y j i with hlt | rfl | hgt
  · exact absurd (magRank_lt_of_magStrictLt y hlt) (by rw [hji]; exact lt_irrefl _)
  · rfl
  · exact absurd (magRank_lt_of_magStrictLt y hgt) (by rw [hji]; exact lt_irrefl _)

/-- Coordinate magnitude $|y_j|$ is monotone with respect to `magRank y`. -/
theorem abs_le_of_magRank_le {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {j i : Fin l}
    (h : magRank y j ≤ magRank y i) :
    |y j| ≤ |y i| := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [magRank_injective y heq]
  · have hst := (magRank_lt_iff_magStrictLt y j i).mp hlt
    rw [magStrictLt_def] at hst
    rcases hst with h1 | ⟨h1, _⟩ <;> linarith

/-- Squared coordinate magnitude $y_j^2$ is monotone with respect to `magRank y`. -/
theorem sq_le_of_magRank_le {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {j i : Fin l}
    (h : magRank y j ≤ magRank y i) :
    y j ^ 2 ≤ y i ^ 2 := by
  rw [← sq_abs (y j), ← sq_abs (y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_magRank_le h) 2

/-- The image of `Finset.univ` under `magRank y` is `Finset.range l`. -/
theorem image_magRank_univ {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    Finset.image (magRank y) Finset.univ = Finset.range l := by
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (magRank_lt_length y i)
  · rw [Finset.card_range, Finset.card_image_of_injective _ (magRank_injective y),
      Finset.card_univ, Fintype.card_fin]

/-- For $k \le l$, the finset `smallestMagIndices y k` of the $k$ smallest-magnitude indices has
cardinality $k$. -/
theorem card_smallestMagIndices {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) :
    (smallestMagIndices y k).card = k := by
  have himg : Finset.image (magRank y) (smallestMagIndices y k) = Finset.range k := by
    ext m
    simp only [Finset.mem_image, mem_smallestMagIndices_iff, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · have hml : m ∈ Finset.range l := Finset.mem_range.mpr (hm.trans_le hk)
      rw [← image_magRank_univ y, Finset.mem_image] at hml
      rcases hml with ⟨i, _, rfl⟩
      exact ⟨i, hm, rfl⟩
  rw [← Finset.card_image_of_injective _ (magRank_injective y), himg, Finset.card_range]

/-- The finsets `largestMagIndices y k` and `smallestMagIndices y (l - k)` are disjoint. -/
theorem disjoint_largestMagIndices_smallestMagIndices {l : ℕ}
    (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    Disjoint (largestMagIndices y k) (smallestMagIndices y (l - k)) := by
  rw [Finset.disjoint_left]
  intro i hiL hiS
  rw [mem_largestMagIndices_iff] at hiL
  rw [mem_smallestMagIndices_iff] at hiS
  omega

/-- The finsets `largestMagIndices y k` and `smallestMagIndices y (l - k)` partition
`Finset.univ`. -/
theorem union_largestMagIndices_smallestMagIndices {l : ℕ}
    (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    largestMagIndices y k ∪ smallestMagIndices y (l - k) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_largestMagIndices_iff, mem_smallestMagIndices_iff,
    Finset.mem_univ, iff_true]
  exact le_or_gt (l - k) (magRank y i)

/-- For $k \le l$, the finset `largestMagIndices y k` of the $k$ largest-magnitude indices has
cardinality $k$. -/
theorem card_largestMagIndices {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) :
    (largestMagIndices y k).card = k := by
  have hunion := congrArg Finset.card (union_largestMagIndices_smallestMagIndices y k)
  rw [Finset.card_union_of_disjoint (disjoint_largestMagIndices_smallestMagIndices y k),
    card_smallestMagIndices (Nat.sub_le l k), Finset.card_univ, Fintype.card_fin] at hunion
  omega

/-- Complementary decomposition: $\triangle^{(k)}(\mathbf{y}) + \nabla^{(l-k)}(\mathbf{y}) =
\mathbf{y}$. -/
theorem keepLargest_add_keepSmallest {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    keepLargest k y + keepSmallest (l - k) y = y := by
  ext i
  simp only [PiLp.add_apply, keepLargest_apply, keepSmallest_apply]
  by_cases h : l - k ≤ magRank y i
  · have h' : ¬magRank y i < l - k := not_lt.mpr h
    simp [h, h']
  · have h' : magRank y i < l - k := lt_of_not_ge h
    simp [h, h']

/-- Complementary residual identity:
$\mathbf{y} - \triangle^{(k)}(\mathbf{y}) = \nabla^{(l-k)}(\mathbf{y})$. -/
theorem sub_keepLargest_eq_keepSmallest {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    y - keepLargest k y = keepSmallest (l - k) y := by
  nth_rw 1 [← keepLargest_add_keepSmallest y k]
  rw [add_sub_cancel_left]

private theorem inner_eq_sum {l : ℕ} (u v : EuclideanSpace ℝ (Fin l)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin l, u i * v i := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

private theorem norm_sq_eq_sum {l : ℕ} (u : EuclideanSpace ℝ (Fin l)) :
    ‖u‖ ^ 2 = ∑ i : Fin l, u i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm

/-- Orthogonality of $\triangle^{(k)}(\mathbf{y})$ and $\nabla^{(l-k)}(\mathbf{y})$. -/
theorem inner_keepLargest_keepSmallest {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ⟪keepLargest k y, keepSmallest (l - k) y⟫_ℝ = 0 := by
  rw [inner_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [keepLargest_apply, keepSmallest_apply]
  by_cases h : l - k ≤ magRank y i
  · have h' : ¬magRank y i < l - k := not_lt.mpr h
    simp [h, h']
  · simp [h]

/-- Pythagorean energy decomposition:
$\|\triangle^{(k)}(\mathbf{y})\|^2 + \|\nabla^{(l-k)}(\mathbf{y})\|^2 = \|\mathbf{y}\|^2$. -/
theorem norm_keepLargest_sq_add_norm_keepSmallest_sq {l : ℕ}
    (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ‖keepLargest k y‖ ^ 2 + ‖keepSmallest (l - k) y‖ ^ 2 = ‖y‖ ^ 2 := by
  nth_rw 3 [← keepLargest_add_keepSmallest y k]
  rw [norm_add_sq_real, inner_keepLargest_keepSmallest]
  ring

/-- Squared-norm identity for the $k$-sparse truncation residual:
$\|\mathbf{y} - \triangle^{(k)}(\mathbf{y})\|^2 = \|\nabla^{(l-k)}(\mathbf{y})\|^2$. -/
theorem norm_sub_keepLargest_sq {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ‖y - keepLargest k y‖ ^ 2 = ‖keepSmallest (l - k) y‖ ^ 2 := by
  rw [sub_keepLargest_eq_keepSmallest]

/-- The squared Euclidean norm of $\nabla^{(k)}(\mathbf{y})$ equals the sum of $y_i^2$ over
`smallestMagIndices y k`. -/
theorem norm_keepSmallest_sq_eq_sum {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ‖keepSmallest k y‖ ^ 2 = ∑ i ∈ smallestMagIndices y k, y i ^ 2 := by
  classical
  rw [norm_sq_eq_sum, smallestMagIndices_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [keepSmallest_apply]
  split_ifs <;> ring

/-- The squared Euclidean norm of $\triangle^{(k)}(\mathbf{y})$ equals the sum of $y_i^2$ over
`largestMagIndices y k`. -/
theorem norm_keepLargest_sq_eq_sum {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    ‖keepLargest k y‖ ^ 2 = ∑ i ∈ largestMagIndices y k, y i ^ 2 := by
  classical
  rw [norm_sq_eq_sum, largestMagIndices_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [keepLargest_apply]
  split_ifs <;> ring

/-- For $k \le l$, the $\ell_0$ sparsity of $\triangle^{(k)}(\mathbf{y})$ is at most $k$. -/
theorem l0Norm_keepLargest_le {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) :
    l0Norm (keepLargest k y) ≤ k := by
  rw [l0Norm_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (card_largestMagIndices (y := y) hk)
  rw [mem_supportFinset_iff, keepLargest_apply] at hi
  rw [mem_largestMagIndices_iff]
  split_ifs at hi with h
  · exact h
  · exact absurd rfl hi

/-- For $k \le l$, the $\ell_0$ sparsity of $\nabla^{(k)}(\mathbf{y})$ is at most $k$. -/
theorem l0Norm_keepSmallest_le {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) :
    l0Norm (keepSmallest k y) ≤ k := by
  rw [l0Norm_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (card_smallestMagIndices (y := y) hk)
  rw [mem_supportFinset_iff, keepSmallest_apply] at hi
  rw [mem_smallestMagIndices_iff]
  split_ifs at hi with h
  · exact h
  · exact absurd rfl hi

@[simp]
theorem keepSmallest_zero {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    keepSmallest 0 y = 0 := by
  ext i
  simp [keepSmallest_apply]

@[simp]
theorem keepLargest_zero {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    keepLargest 0 y = 0 := by
  ext i
  have hlt : magRank y i < l := magRank_lt_length y i
  simp only [keepLargest_apply, Nat.sub_zero, PiLp.zero_apply, ite_eq_right_iff]
  intro hle
  exact absurd hlt (not_lt.mpr hle)

@[simp]
theorem keepSmallest_self {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    keepSmallest l y = y := by
  ext i
  simp [keepSmallest_apply, magRank_lt_length y i]

@[simp]
theorem keepLargest_self {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) :
    keepLargest l y = y := by
  ext i
  simp [keepLargest_apply]

/-- Monotonicity of $\|\nabla^{(k)}(\mathbf{y})\|^2$ in $k$. -/
theorem norm_keepSmallest_sq_mono {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) :
    ‖keepSmallest k₁ y‖ ^ 2 ≤ ‖keepSmallest k₂ y‖ ^ 2 := by
  rw [norm_keepSmallest_sq_eq_sum, norm_keepSmallest_sq_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [mem_smallestMagIndices_iff] at hi ⊢
    exact hi.trans_le h
  · intro i _ _
    exact sq_nonneg (y i)

/-- Antitonicity of the residual energy $\|\nabla^{(l-k)}(\mathbf{y})\|^2$ in $k$. -/
theorem norm_keepSmallest_sub_sq_anti {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) :
    ‖keepSmallest (l - k₂) y‖ ^ 2 ≤ ‖keepSmallest (l - k₁) y‖ ^ 2 :=
  norm_keepSmallest_sq_mono (Nat.sub_le_sub_left h l)

private theorem inter_compl_union_inter {α : Type*} [DecidableEq α] [Fintype α]
    (A B : Finset α) :
    (A ∩ Bᶜ) ∪ (A ∩ B) = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  tauto

private theorem disjoint_inter_compl_inter {α : Type*} [DecidableEq α] [Fintype α]
    (A B : Finset α) :
    Disjoint (A ∩ Bᶜ) (A ∩ B) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_inter, Finset.mem_compl] at hx1 hx2
  exact hx1.2 hx2.2

/-- **Best $k$-Sparse Approximation Theorem**: for every $\boldsymbol{\alpha} \in \mathbb{R}^l$
with $\|\boldsymbol{\alpha}\|_0 \le k \le l$, the residual energy
$\|\nabla^{(l-k)}\mathbf{y}\|^2 = \|\mathbf{y} - \triangle^{(k)}\mathbf{y}\|^2$ minimizes
$\|\mathbf{y} - \boldsymbol{\alpha}\|^2$. -/
theorem norm_keepSmallest_sub_sq_le_norm_sub_sq {l : ℕ}
    {y α : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) (hα : l0Norm α ≤ k) :
    ‖keepSmallest (l - k) y‖ ^ 2 ≤ ‖y - α‖ ^ 2 := by
  classical
  set M := smallestMagIndices y (l - k)
  set L := largestMagIndices y k
  set S := supportFinset α
  have hLM_disj : Disjoint L M := disjoint_largestMagIndices_smallestMagIndices y k
  have hLM_union : L ∪ M = Finset.univ := union_largestMagIndices_smallestMagIndices y k
  have hsub_ge : ∑ i ∈ Sᶜ, y i ^ 2 ≤ ‖y - α‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    calc
      ∑ i ∈ Sᶜ, y i ^ 2 = ∑ i ∈ Sᶜ, (y - α) i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hα0 : α i = 0 := by
          simpa [S, mem_supportFinset_iff] using hi
        simp [hα0]
      _ ≤ ∑ i : Fin l, (y - α) i ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg ((y - α) i)
  have hM_split : ∑ i ∈ M, y i ^ 2 =
      (∑ i ∈ M ∩ Sᶜ, y i ^ 2) + ∑ i ∈ M ∩ S, y i ^ 2 := by
    rw [← Finset.sum_union (disjoint_inter_compl_inter M S), inter_compl_union_inter]
  have hSc_union : (M ∩ Sᶜ) ∪ (L ∩ Sᶜ) = Sᶜ := by
    rw [← Finset.union_inter_distrib_right, Finset.union_comm, hLM_union, Finset.univ_inter]
  have hSc_disj : Disjoint (M ∩ Sᶜ) (L ∩ Sᶜ) :=
    hLM_disj.symm.mono Finset.inter_subset_left Finset.inter_subset_left
  have hSc_split : ∑ i ∈ Sᶜ, y i ^ 2 =
      (∑ i ∈ M ∩ Sᶜ, y i ^ 2) + ∑ i ∈ L ∩ Sᶜ, y i ^ 2 := by
    nth_rw 1 [← hSc_union]
    exact Finset.sum_union hSc_disj
  have hS_union : (M ∩ S) ∪ (L ∩ S) = S := by
    rw [← Finset.union_inter_distrib_right, Finset.union_comm, hLM_union, Finset.univ_inter]
  have hS_disj : Disjoint (M ∩ S) (L ∩ S) :=
    hLM_disj.symm.mono Finset.inter_subset_left Finset.inter_subset_left
  have hS_card : (M ∩ S).card + (L ∩ S).card ≤ k := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, ← l0Norm_def]
    exact hα
  have hL_card : (L ∩ Sᶜ).card + (L ∩ S).card = k := by
    rw [← Finset.card_union_of_disjoint (disjoint_inter_compl_inter L S),
      inter_compl_union_inter]
    exact card_largestMagIndices hk
  have hcard_le : (M ∩ S).card ≤ (L ∩ Sᶜ).card := by omega
  have hcross : ∑ i ∈ M ∩ S, y i ^ 2 ≤ ∑ j ∈ L ∩ Sᶜ, y j ^ 2 := by
    rcases (M ∩ S).eq_empty_or_nonempty with hEmpty | hNe
    · rw [hEmpty, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)
    · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := (M ∩ S).exists_max_image (fun i ↦ y i ^ 2) hNe
      have hi₀M : magRank y i₀ < l - k :=
        (mem_smallestMagIndices_iff y (l - k) i₀).mp (Finset.mem_of_mem_inter_left hi₀_mem)
      calc
        ∑ i ∈ M ∩ S, y i ^ 2 ≤ ∑ _i ∈ M ∩ S, y i₀ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
        _ = ((M ∩ S).card : ℝ) * y i₀ ^ 2 := by simp
        _ ≤ ((L ∩ Sᶜ).card : ℝ) * y i₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg (y i₀))
        _ = ∑ _j ∈ L ∩ Sᶜ, y i₀ ^ 2 := by simp
        _ ≤ ∑ j ∈ L ∩ Sᶜ, y j ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjL : l - k ≤ magRank y j :=
            (mem_largestMagIndices_iff y k j).mp (Finset.mem_of_mem_inter_left hj)
          exact sq_le_of_magRank_le (hi₀M.le.trans hjL)
  rw [norm_keepSmallest_sq_eq_sum]
  change ∑ i ∈ M, y i ^ 2 ≤ ‖y - α‖ ^ 2
  linarith

/-! ### 2. Maximum Likelihood Estimators $\boldsymbol{\widehat{\alpha}}^{(k)}$ and
$\widehat{\sigma}^2$ -/

/-- Maximum likelihood $k$-sparse wavelet coefficient estimator
$\boldsymbol{\widehat{\alpha}}^{(k)} = \triangle^{(k)}(\mathbf{W}\mathbf{x})$. -/
noncomputable def mleWaveletCoeffs {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : EuclideanSpace ℝ (Fin l) :=
  keepLargest k (waveletCoeffs W x)

/-- Maximum likelihood noise variance estimator
$\widehat{\sigma}^2 = \frac{1}{l}\|\mathbf{x} -
\mathbf{W}^T\boldsymbol{\widehat{\alpha}}^{(k)}\|^2$. -/
noncomputable def mleNoiseVar {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  (1 / (l : ℝ)) * ‖x - waveletRecon W (mleWaveletCoeffs W x k)‖ ^ 2

theorem mleWaveletCoeffs_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    mleWaveletCoeffs W x k = keepLargest k (waveletCoeffs W x) := by rfl

theorem mleNoiseVar_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    mleNoiseVar W x k =
      (1 / (l : ℝ)) * ‖x - waveletRecon W (mleWaveletCoeffs W x k)‖ ^ 2 := by rfl

/-- The maximum likelihood noise variance estimator $\widehat{\sigma}^2$ is nonnegative. -/
theorem mleNoiseVar_nonneg {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    0 ≤ mleNoiseVar W x k := by
  rw [mleNoiseVar_def]
  positivity

/-- For $k \le l$, the MLE wavelet coefficient vector $\boldsymbol{\widehat{\alpha}}^{(k)}$ has
$\ell_0$ sparsity at most $k$. -/
theorem l0Norm_mleWaveletCoeffs_le {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hk : k ≤ l) :
    l0Norm (mleWaveletCoeffs W x k) ≤ k := by
  rw [mleWaveletCoeffs_def]
  exact l0Norm_keepLargest_le hk

/-- For an orthonormal wavelet matrix $\mathbf{W} \in O(l)$, the maximum likelihood noise variance
estimator satisfies $\widehat{\sigma}^2 = \frac{1}{l}\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$. -/
theorem mleNoiseVar_eq_keepSmallest_norm_sq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    mleNoiseVar W x k =
      (1 / (l : ℝ)) * ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 := by
  rw [mleNoiseVar_def, mleWaveletCoeffs_def, norm_sub_waveletRecon_sq_eq hW,
    norm_sub_keepLargest_sq]

/-- For an orthonormal wavelet matrix $\mathbf{W} \in O(l)$, the MLE wavelet coefficient vector
$\boldsymbol{\widehat{\alpha}}^{(k)}$ minimizes the reconstruction error
$\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}\|^2$ over all $k$-sparse coefficient vectors
$\|\boldsymbol{\alpha}\|_0 \le k$. -/
theorem norm_sub_waveletRecon_mleWaveletCoeffs_sq_le {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x α : EuclideanSpace ℝ (Fin l)) {k : ℕ}
    (hk : k ≤ l) (hα : l0Norm α ≤ k) :
    ‖x - waveletRecon W (mleWaveletCoeffs W x k)‖ ^ 2 ≤ ‖x - waveletRecon W α‖ ^ 2 := by
  rw [norm_sub_waveletRecon_sq_eq hW, norm_sub_waveletRecon_sq_eq hW, mleWaveletCoeffs_def,
    norm_sub_keepLargest_sq]
  exact norm_keepSmallest_sub_sq_le_norm_sub_sq hk hα

/-- Evaluated Gaussian negative base-$2$ log-likelihood at the maximum likelihood estimators
$(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2)$:
$L(\mathbf{x} \mid \boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2, k) =
\frac{l}{2}\log_2\left(\frac{2\pi}{l}\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2\right) +
\frac{l}{2\ln 2}$. -/
theorem gaussianNegLogLikelihood_mle_eq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) {x : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (hl : 0 < l) (hres : keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    gaussianNegLogLikelihood W x (mleWaveletCoeffs W x k) (mleNoiseVar W x k) =
      ((l : ℝ) / 2) * log2 ((2 * Real.pi / l) * ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2) +
        (l : ℝ) / (2 * Real.log 2) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hres_pos : 0 < ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hres)
  have hσ_eq := mleNoiseVar_eq_keepSmallest_norm_sq hW x k
  have hσ_pos : 0 < mleNoiseVar W x k := by
    rw [hσ_eq]
    positivity
  rw [gaussianNegLogLikelihood_eq W x (mleWaveletCoeffs W x k) hσ_pos,
    norm_sub_waveletRecon_sq_eq hW, mleWaveletCoeffs_def, norm_sub_keepLargest_sq, hσ_eq]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hres_ne : ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 ≠ 0 := hres_pos.ne'
  have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
  congr 1
  · congr 2
    ring
  · field_simp [hl_ne, hres_ne, hlog2]

/-- Joint maximum likelihood optimality: $(\boldsymbol{\widehat{\alpha}}^{(k)},
\widehat{\sigma}^2)$ minimizes the Gaussian negative base-$2$ log-likelihood over all $k$-sparse
coefficient vectors $\|\boldsymbol{\alpha}\|_0 \le k$ and noise variances $\sigma^2 > 0$. -/
theorem gaussianNegLogLikelihood_mle_le {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) {x α : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    {σSq : ℝ} (hl : 0 < l) (hk : k ≤ l) (hα : l0Norm α ≤ k) (hσ : 0 < σSq)
    (hres : keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    gaussianNegLogLikelihood W x (mleWaveletCoeffs W x k) (mleNoiseVar W x k) ≤
      gaussianNegLogLikelihood W x α σSq := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hres_pos : 0 < ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hres)
  have hσHat_eq := mleNoiseVar_eq_keepSmallest_norm_sq hW x k
  have hσHat_pos : 0 < mleNoiseVar W x k := by
    rw [hσHat_eq]
    positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnorm_le : (l : ℝ) * mleNoiseVar W x k ≤ ‖x - waveletRecon W α‖ ^ 2 := by
    rw [mleNoiseVar_def, ← mul_assoc, mul_one_div_cancel hl_pos.ne', one_mul]
    exact norm_sub_waveletRecon_mleWaveletCoeffs_sq_le hW x α hk hα
  have hlog_ineq : Real.log (2 * Real.pi * mleNoiseVar W x k) - Real.log (2 * Real.pi * σSq) ≤
      mleNoiseVar W x k / σSq - 1 := by
    have hpi : (2 * Real.pi * mleNoiseVar W x k) / (2 * Real.pi * σSq) =
        mleNoiseVar W x k / σSq := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [h2pi]
    rw [← Real.log_div (by positivity) (by positivity), hpi]
    exact Real.log_le_sub_one_of_pos (div_pos hσHat_pos hσ)
  rw [gaussianNegLogLikelihood_mle_eq hW hl hres, gaussianNegLogLikelihood_eq W x α hσ]
  have harg : (2 * Real.pi / (l : ℝ)) * ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 =
      2 * Real.pi * mleNoiseVar W x k := by
    rw [hσHat_eq]
    ring
  rw [harg]
  simp only [log2_def, Real.logb]
  have hdiv_le : ((l : ℝ) * mleNoiseVar W x k) / (2 * σSq * Real.log 2) ≤
      ‖x - waveletRecon W α‖ ^ 2 / (2 * σSq * Real.log 2) :=
    div_le_div_of_nonneg_right hnorm_le (by positivity)
  have hscale_pos : 0 < (l : ℝ) / (2 * Real.log 2) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hlog_ineq hscale_pos.le
  have hlin : ((l : ℝ) / 2) * (Real.log (2 * Real.pi * mleNoiseVar W x k) / Real.log 2) +
      (l : ℝ) / (2 * Real.log 2) ≤
      ((l : ℝ) / 2) * (Real.log (2 * Real.pi * σSq) / Real.log 2) +
      ((l : ℝ) * mleNoiseVar W x k) / (2 * σSq * Real.log 2) := by
    have h1 : ((l : ℝ) / 2) * (Real.log (2 * Real.pi * mleNoiseVar W x k) / Real.log 2) -
        ((l : ℝ) / 2) * (Real.log (2 * Real.pi * σSq) / Real.log 2) =
        ((l : ℝ) / (2 * Real.log 2)) *
          (Real.log (2 * Real.pi * mleNoiseVar W x k) - Real.log (2 * Real.pi * σSq)) := by
      ring
    have h2 : ((l : ℝ) / (2 * Real.log 2)) * (mleNoiseVar W x k / σSq - 1) =
        ((l : ℝ) * mleNoiseVar W x k) / (2 * σSq * Real.log 2) -
          (l : ℝ) / (2 * Real.log 2) := by
      field_simp [hσ.ne', hlog2_pos.ne']
    linarith
  linarith

/-! ### 3. Cover & Thomas (13.46) Binomial Coefficient Entropy Bound -/

/-- Support-index combinatorial codelength $\log_2 \binom{l}{k}$ required to encode the positions
of $k$ nonzero coefficients among $l$ wavelet coordinates. -/
noncomputable def supportIndexCodelength (l k : ℕ) : ℝ := log2 (l.choose k)

theorem supportIndexCodelength_def (l k : ℕ) :
    supportIndexCodelength l k = log2 (l.choose k) := by rfl

/-- Standard binomial entropy upper bound:
$\log_2 \binom{l}{k} \le l H(k/l)$ for all $1 \le l$ and $k \le l$. -/
theorem log2_choose_le_mul_binaryEntropyBits {l k : ℕ} (hl : 1 ≤ l) (hk : k ≤ l) :
    log2 (l.choose k) ≤ (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) := by
  have hvol := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (n := l) (m := k)
    (by decide) hl hk
  have hsphere : (TauCeti.hammingSphereVolume 2 l k : ℝ) = (l.choose k : ℝ) := by
    rw [TauCeti.hammingSphereVolume_def]
    simp
  rw [hsphere] at hvol
  have hch_pos : (0 : ℝ) < (l.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((l : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / l)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hlog := log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hch_pos)
    (Set.mem_Ioi.mpr hrpow_pos) hvol
  rwa [log2_rpow, ← binaryEntropyBits_def] at hlog

/-- Strengthened binomial entropy upper bound for interior sparsity levels $1 \le k < l$:
$\log_2 \binom{l}{k} \le l H(k/l) - 1$. -/
theorem log2_choose_le_mul_binaryEntropyBits_sub_one {l k : ℕ} (hk0 : 1 ≤ k) (hkl : k < l) :
    log2 (l.choose k) ≤ (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) - 1 := by
  have hl_pos : (0 : ℝ) < l := by
    exact_mod_cast Nat.zero_lt_of_lt (hk0.trans_lt hkl)
  set p : ℝ := (k : ℝ) / l
  have hp0 : 0 < p := div_pos (by exact_mod_cast hk0) hl_pos
  have hp1 : 0 < 1 - p := by
    rw [sub_pos, div_lt_one hl_pos]
    exact_mod_cast hkl
  have h1mp : 1 - p = ((l : ℝ) - k) / l := by
    dsimp [p]
    field_simp [hl_pos.ne']
  let f : ℕ → ℝ := fun j ↦ (l.choose j : ℝ) * (p ^ j * (1 - p) ^ (l - j))
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j ↦ by dsimp [f]; positivity
  have hsum : ∑ j ∈ Finset.range (l + 1), f j = 1 := by
    have h := add_pow p (1 - p) l
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring).trans h.symm
  have hstep : ∀ j < l, ((j + 1 : ℝ) * (l - k : ℝ)) * f (j + 1) =
      ((l - j : ℝ) * (k : ℝ)) * f j := fun j hj ↦ by
    have hch : ((j : ℝ) + 1) * (l.choose (j + 1) : ℝ) = ((l : ℝ) - j) * (l.choose j : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] using congrArg (Nat.cast (R := ℝ))
        (show (j + 1) * l.choose (j + 1) = (l - j) * l.choose j by
          linarith [Nat.choose_succ_right_eq l j])
    dsimp [f]
    rw [show l - j = (l - (j + 1)) + 1 by omega, pow_succ p, pow_succ (1 - p),
      show ((j + 1 : ℝ) * (l - k : ℝ)) * ((l.choose (j + 1) : ℝ) * ((p ^ j * p) *
        (1 - p) ^ (l - (j + 1)))) = (((j : ℝ) + 1) * (l.choose (j + 1) : ℝ)) *
        ((l - k : ℝ) * p) * (p ^ j * (1 - p) ^ (l - (j + 1))) by ring, hch,
      show (l - k : ℝ) * p = (k : ℝ) * (1 - p) by rw [h1mp]; dsimp [p]; ring]
    ring
  have h_prev : f k ≤ 2 * f (k - 1) := by
    have hst := hstep (k - 1) (by omega)
    have hk_sub : k - 1 + 1 = k := by omega
    rw [hk_sub] at hst
    have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_sub
    have hcast2 : (l : ℝ) - ((k - 1 : ℕ) : ℝ) = (l - k : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast1, hcast2] at hst
    have hlk1 : (1 : ℝ) ≤ (l : ℝ) - k := by
      have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      linarith
    have hk_r : (0 : ℝ) < k := by exact_mod_cast hk0
    have hcmp : (l - k + 1 : ℝ) * (k : ℝ) ≤ 2 * ((k : ℝ) * (l - k : ℝ)) := by nlinarith
    have hmul : ((k : ℝ) * (l - k : ℝ)) * f k ≤
        2 * ((k : ℝ) * (l - k : ℝ)) * f (k - 1) := by
      rw [hst]
      exact mul_le_mul_of_nonneg_right hcmp (hf_nonneg (k - 1))
    have hpos : 0 < (k : ℝ) * (l - k : ℝ) := by positivity
    nlinarith
  have h_next : f k ≤ 2 * f (k + 1) := by
    have hst := hstep k hkl
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hlk_pos : (0 : ℝ) < (l : ℝ) - k := by
      have : (k : ℝ) < l := by exact_mod_cast hkl
      linarith
    have hcmp : (k + 1 : ℝ) * (l - k : ℝ) ≤ 2 * ((l - k : ℝ) * (k : ℝ)) := by nlinarith
    have hmul : ((l - k : ℝ) * (k : ℝ)) * f k ≤
        2 * ((l - k : ℝ) * (k : ℝ)) * f (k + 1) := by
      rw [← hst]
      exact mul_le_mul_of_nonneg_right hcmp (hf_nonneg (k + 1))
    have hpos : 0 < (l - k : ℝ) * (k : ℝ) := by positivity
    nlinarith
  have hthree : f (k - 1) + f k + f (k + 1) ≤ 1 := by
    let T : Finset ℕ := {k - 1, k, k + 1}
    have hne1 : k - 1 ≠ k := by omega
    have hne2 : k - 1 ≠ k + 1 := by omega
    have hne3 : k ≠ k + 1 := by omega
    have hT_sub : T ⊆ Finset.range (l + 1) := by
      intro j hj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      rcases hj with rfl | rfl | rfl <;> omega
    have hT_sum : ∑ j ∈ T, f j = f (k - 1) + f k + f (k + 1) := by
      dsimp [T]
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
      ring
    rw [← hT_sum, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun j _ _ ↦ hf_nonneg j
  have h2fk : 2 * f k ≤ 1 := by linarith
  have hfk_pos : 0 < 2 * f k := by
    dsimp [f]
    have : 0 < l.choose k := Nat.choose_pos hkl.le
    positivity
  have hlog := log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hfk_pos)
    (Set.mem_Ioi.mpr zero_lt_one) h2fk
  rw [log2_one] at hlog
  have hch_ne : (l.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkl.le).ne'
  have hpow_ne : p ^ k * (1 - p) ^ (l - k) ≠ 0 := by positivity
  have hlog_expand : log2 (2 * f k) =
      1 + log2 (l.choose k) - (l : ℝ) * binaryEntropyBits p := by
    dsimp [f]
    rw [log2_mul two_ne_zero (mul_ne_zero hch_ne hpow_ne), log2_two,
      log2_mul hch_ne hpow_ne, log2_mul (pow_ne_zero k hp0.ne') (pow_ne_zero (l - k) hp1.ne'),
      binaryEntropyBits_eq_log2]
    simp only [log2_def, Real.logb, Real.log_pow, Nat.cast_sub hkl.le]
    have hkl_eq : (k : ℝ) = (l : ℝ) * p := by
      dsimp [p]
      field_simp [hl_pos.ne']
    rw [hkl_eq]
    ring
  linarith

/-- **Cover & Thomas (13.46) Binomial Coefficient Entropy Bound**: for all $1 \le k < l$,
$\log_2 \binom{l}{k} \le l H(k/l) + \frac{1}{2}\log_2 l + \log_2 \frac{\pi}{8}$. -/
theorem log2_choose_le_cover_thomas {l k : ℕ} (hk0 : 1 ≤ k) (hkl : k < l) :
    log2 (l.choose k) ≤
      (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) + (1 / 2 : ℝ) * log2 l +
        log2 (Real.pi / 8) := by
  have hsub := log2_choose_le_mul_binaryEntropyBits_sub_one hk0 hkl
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hprod_ge : 1 ≤ (l : ℝ) * (Real.pi / 4) ^ 2 := by nlinarith
  have hlog_nonneg : 0 ≤ Real.log ((l : ℝ) * (Real.pi / 4) ^ 2) :=
    Real.log_nonneg hprod_ge
  have hlog_eq : Real.log ((l : ℝ) * (Real.pi / 4) ^ 2) =
      Real.log l + 2 * (Real.log (Real.pi / 8) + Real.log 2) := by
    have h82 : Real.pi / 4 = Real.pi / 8 * 2 := by ring
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h82,
      Real.log_mul (by positivity) two_ne_zero]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconst : -1 ≤ (1 / 2 : ℝ) * log2 l + log2 (Real.pi / 8) := by
    simp only [log2_def, Real.logb]
    have hdiv : 0 ≤ (Real.log l + 2 * (Real.log (Real.pi / 8) + Real.log 2)) /
        (2 * Real.log 2) := by
      rw [← hlog_eq]
      positivity
    have halg : (1 / 2 : ℝ) * (Real.log l / Real.log 2) +
        Real.log (Real.pi / 8) / Real.log 2 - (-1) =
        (Real.log l + 2 * (Real.log (Real.pi / 8) + Real.log 2)) / (2 * Real.log 2) := by
      field_simp [hlog2_pos.ne']
      ring
    linarith
  linarith

/-! ### 4. Three-Part Codelength Components and Optimal Sparse MDL Theorem -/

/-- Model-index codelength $L(k) = \log_2 l$ required to encode the sparsity level $k \le l$. -/
noncomputable def sparsityIndexCodelength (l : ℕ) : ℝ := log2 l

/-- Exact parameter codelength
$L_{\mathrm{exact}}(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2 \mid k) =
\frac{5}{2}(k + 1) + \frac{k + 1}{2}\log_2 l + \log_2 \binom{l}{k}$. -/
noncomputable def exactParamCodelength (l k : ℕ) : ℝ :=
  (5 / 2 : ℝ) * (k + 1) + ((k + 1 : ℝ) / 2) * log2 l + log2 (l.choose k)

/-- Entropy-approximated parameter codelength
$L(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2 \mid k) =
\frac{5}{2}(k + 1) + \left(\frac{k}{2} + 1\right)\log_2 l + l H(k/l) + \log_2 \frac{\pi}{8}$. -/
noncomputable def approxParamCodelength (l k : ℕ) : ℝ :=
  (5 / 2 : ℝ) * (k + 1) + ((k : ℝ) / 2 + 1) * log2 l +
    (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) + log2 (Real.pi / 8)

/-- Data codelength at the maximum likelihood estimate:
$L(\mathbf{x} \mid \boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2, k) =
\frac{l}{2}\log_2\left(\frac{2\pi}{l}\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2\right) +
\frac{l}{2\ln 2}$. -/
noncomputable def sparseDataCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  ((l : ℝ) / 2) * log2 ((2 * Real.pi / l) * ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2) +
    (l : ℝ) / (2 * Real.log 2)

/-- Three-part MDL total codelength using the Cover–Thomas entropy parameter codelength:
$L(k) + L(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2 \mid k) +
L(\mathbf{x} \mid \boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2, k)$. -/
noncomputable def totalSparseMDLCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  generalMDLCodelength (sparsityIndexCodelength l) (approxParamCodelength l k)
    (sparseDataCodelength W x k)

/-- Exact three-part MDL total codelength using $\log_2 \binom{l}{k}$ in the parameter
codelength. -/
noncomputable def exactTotalSparseMDLCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  generalMDLCodelength (sparsityIndexCodelength l) (exactParamCodelength l k)
    (sparseDataCodelength W x k)

theorem sparsityIndexCodelength_def (l : ℕ) :
    sparsityIndexCodelength l = log2 l := by rfl

theorem exactParamCodelength_def (l k : ℕ) :
    exactParamCodelength l k =
      (5 / 2 : ℝ) * (k + 1) + ((k + 1 : ℝ) / 2) * log2 l + log2 (l.choose k) := by rfl

theorem approxParamCodelength_def (l k : ℕ) :
    approxParamCodelength l k =
      (5 / 2 : ℝ) * (k + 1) + ((k : ℝ) / 2 + 1) * log2 l +
        (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) + log2 (Real.pi / 8) := by rfl

theorem sparseDataCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    sparseDataCodelength W x k =
      ((l : ℝ) / 2) * log2 ((2 * Real.pi / l) * ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2) +
        (l : ℝ) / (2 * Real.log 2) := by rfl

theorem totalSparseMDLCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    totalSparseMDLCodelength W x k =
      generalMDLCodelength (sparsityIndexCodelength l) (approxParamCodelength l k)
        (sparseDataCodelength W x k) := by rfl

theorem exactTotalSparseMDLCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    exactTotalSparseMDLCodelength W x k =
      generalMDLCodelength (sparsityIndexCodelength l) (exactParamCodelength l k)
        (sparseDataCodelength W x k) := by rfl

/-- The exact parameter codelength decomposes into the parameter-value-independent MDL codelength
for $k + 1$ real parameters plus the combinatorial support-index codelength
$\log_2 \binom{l}{k}$. -/
theorem exactParamCodelength_eq_paramCodelengthIndep_add (l k : ℕ) :
    exactParamCodelength l k =
      paramCodelengthIndep (k + 1) l + supportIndexCodelength l k := by
  rw [exactParamCodelength_def, paramCodelengthIndep_def, supportIndexCodelength_def]
  push_cast
  ring

/-- For $1 \le k < l$, the Cover–Thomas entropy-approximated parameter codelength upper-bounds the
exact parameter codelength. -/
theorem exactParamCodelength_le_approxParamCodelength {l k : ℕ} (hk0 : 1 ≤ k) (hkl : k < l) :
    exactParamCodelength l k ≤ approxParamCodelength l k := by
  rw [exactParamCodelength_def, approxParamCodelength_def]
  linarith [log2_choose_le_cover_thomas hk0 hkl]

/-- For an orthonormal wavelet matrix $\mathbf{W} \in O(l)$, `sparseDataCodelength` equals the
Gaussian negative base-$2$ log-likelihood evaluated at the maximum likelihood estimators
$(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2)$. -/
theorem sparseDataCodelength_eq_gaussianNegLogLikelihood_mle {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ)
    {x : EuclideanSpace ℝ (Fin l)} {k : ℕ} (hl : 0 < l)
    (hres : keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    sparseDataCodelength W x k =
      gaussianNegLogLikelihood W x (mleWaveletCoeffs W x k) (mleNoiseVar W x k) := by
  rw [sparseDataCodelength_def, gaussianNegLogLikelihood_mle_eq hW hl hres]

/-- **Core Decomposition of Total Sparse MDL Codelength**: for $l > 0$ and nonzero residual
$\nabla^{(l-k)}\mathbf{W}\mathbf{x} \neq 0$, the three-part total sparse MDL codelength equals the
sum of the $k$-dependent objective $J(k)$ and the $k$-independent constant. -/
theorem totalSparseMDLCodelength_eq_objective_add_constant {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (hl : 0 < l) (hres : keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    totalSparseMDLCodelength W x k = sparseMDLObjective W x k + sparseMDLConstant l := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have h2pil_ne : 2 * Real.pi / (l : ℝ) ≠ 0 := by positivity
  have hres_ne : ‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hres)).ne'
  rw [totalSparseMDLCodelength_def, generalMDLCodelength_def, sparsityIndexCodelength_def,
    approxParamCodelength_def, sparseDataCodelength_def, sparseMDLObjective_def,
    sparseMDLConstant_def, log2_mul h2pil_ne hres_ne]
  ring

/-- For $1 \le k < l$ and nonzero residual $\nabla^{(l-k)}\mathbf{W}\mathbf{x} \neq 0$, the exact
three-part MDL codelength is bounded above by `sparseMDLObjective W x k + sparseMDLConstant l`. -/
theorem exactTotalSparseMDLCodelength_le_objective_add_constant {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (hk0 : 1 ≤ k) (hkl : k < l) (hres : keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    exactTotalSparseMDLCodelength W x k ≤
      sparseMDLObjective W x k + sparseMDLConstant l := by
  rw [← totalSparseMDLCodelength_eq_objective_add_constant
      (Nat.zero_lt_of_lt (hk0.trans_lt hkl)) hres,
    exactTotalSparseMDLCodelength_def, totalSparseMDLCodelength_def,
    generalMDLCodelength_def, generalMDLCodelength_def]
  linarith [exactParamCodelength_le_approxParamCodelength hk0 hkl]

/-- Predicate characterizing an optimal MDL sparsity level
$k \in \mathrm{arg\,min}_{1 \le k' < l/2} J(k')$. -/
def IsOptimalSparsity {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : Prop :=
  k ∈ admissibleSparsitySet l ∧
    ∀ k' ∈ admissibleSparsitySet l, sparseMDLObjective W x k ≤ sparseMDLObjective W x k'

theorem isOptimalSparsity_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    IsOptimalSparsity W x k =
      (k ∈ admissibleSparsitySet l ∧
        ∀ k' ∈ admissibleSparsitySet l,
          sparseMDLObjective W x k ≤ sparseMDLObjective W x k') := by rfl

@[simp, grind =]
theorem isOptimalSparsity_iff {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    IsOptimalSparsity W x k ↔
      k ∈ admissibleSparsitySet l ∧
        ∀ k' ∈ admissibleSparsitySet l,
          sparseMDLObjective W x k ≤ sparseMDLObjective W x k' := by rfl

/-- An admissible sparsity level $k$ is optimal if and only if its MDL objective value equals the
minimum `minSparseMDLObjective W x h`. -/
theorem isOptimalSparsity_iff_eq_minSparseMDLObjective {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (h : (admissibleSparsitySet l).Nonempty) :
    IsOptimalSparsity W x k ↔
      k ∈ admissibleSparsitySet l ∧ sparseMDLObjective W x k = minSparseMDLObjective W x h := by
  rw [isOptimalSparsity_iff, minSparseMDLObjective_def]
  refine and_congr_right fun hk ↦ ⟨fun hle ↦ ?_, fun heq k' hk' ↦ ?_⟩
  · exact le_antisymm ((Finset.le_inf'_iff _ _).mpr hle) (Finset.inf'_le _ hk)
  · rw [heq]
    exact Finset.inf'_le _ hk'

/-- Minimizing the $k$-dependent objective `sparseMDLObjective` over $1 \le k < l/2$ is equivalent
to minimizing the full three-part MDL codelength `totalSparseMDLCodelength`. -/
theorem isOptimalSparsity_iff_minimizes_totalSparseMDLCodelength {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (hres : ∀ k' ∈ admissibleSparsitySet l,
      keepSmallest (l - k') (waveletCoeffs W x) ≠ 0) :
    IsOptimalSparsity W x k ↔
      k ∈ admissibleSparsitySet l ∧
        ∀ k' ∈ admissibleSparsitySet l,
          totalSparseMDLCodelength W x k ≤ totalSparseMDLCodelength W x k' := by
  rw [isOptimalSparsity_iff]
  refine and_congr_right fun hk ↦ ?_
  have hl : 0 < l := by
    rcases (mem_admissibleSparsitySet_iff.mp hk) with ⟨hk1, hkl⟩
    have : (0 : ℝ) < l := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    exact_mod_cast this
  refine forall₂_congr fun k' hk' ↦ ?_
  rw [totalSparseMDLCodelength_eq_objective_add_constant hl (hres k hk),
    totalSparseMDLCodelength_eq_objective_add_constant hl (hres k' hk'),
    add_le_add_iff_right]

/-- Whenever the admissible sparsity search set $\{k : 1 \le k < l/2\}$ is nonempty (e.g. for any
block length $l \ge 3$), an optimal MDL sparsity level exists. -/
theorem exists_isOptimalSparsity {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x : EuclideanSpace ℝ (Fin l)} (h : (admissibleSparsitySet l).Nonempty) :
    ∃ k, IsOptimalSparsity W x k :=
  Finset.exists_min_image (admissibleSparsitySet l) (sparseMDLObjective W x) h

/-- Selected optimal MDL sparsity level
$k^* \in \mathrm{arg\,min}_{1 \le k < l/2} J(k)$. -/
noncomputable def optimalSparsityK {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) : ℕ :=
  (exists_isOptimalSparsity (W := W) (x := x) h).choose

/-- `optimalSparsityK W x h` satisfies `IsOptimalSparsity`. -/
theorem isOptimalSparsity_optimalSparsityK {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) :
    IsOptimalSparsity W x (optimalSparsityK W x h) :=
  (exists_isOptimalSparsity (W := W) (x := x) h).choose_spec

/-- `optimalSparsityK W x h` belongs to `admissibleSparsitySet l`. -/
theorem optimalSparsityK_mem_admissibleSparsitySet {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) :
    optimalSparsityK W x h ∈ admissibleSparsitySet l :=
  (isOptimalSparsity_optimalSparsityK W x h).1

/-- Evaluating `sparseMDLObjective` at `optimalSparsityK W x h` attains
`minSparseMDLObjective W x h`. -/
theorem sparseMDLObjective_optimalSparsityK_eq_minSparseMDLObjective {l : ℕ}
    (W : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l))
    (h : (admissibleSparsitySet l).Nonempty) :
    sparseMDLObjective W x (optimalSparsityK W x h) = minSparseMDLObjective W x h :=
  ((isOptimalSparsity_iff_eq_minSparseMDLObjective h).mp
    (isOptimalSparsity_optimalSparsityK W x h)).2

/-- Evaluating `totalSparseMDLCodelength` at `optimalSparsityK W x h` attains the optimal sparse
MDL codelength `optimalSparseCodelength W x h`. -/
theorem totalSparseMDLCodelength_optimalSparsityK_eq_optimalSparseCodelength {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)}
    (h : (admissibleSparsitySet l).Nonempty)
    (hres : ∀ k ∈ admissibleSparsitySet l,
      keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    totalSparseMDLCodelength W x (optimalSparsityK W x h) = optimalSparseCodelength W x h := by
  have hk_mem := optimalSparsityK_mem_admissibleSparsitySet W x h
  have hl : 0 < l := by
    rcases mem_admissibleSparsitySet_iff.mp hk_mem with ⟨hk1, hkl⟩
    have : (0 : ℝ) < l := by
      have : (1 : ℝ) ≤ optimalSparsityK W x h := by exact_mod_cast hk1
      linarith
    exact_mod_cast this
  rw [totalSparseMDLCodelength_eq_objective_add_constant hl (hres _ hk_mem),
    sparseMDLObjective_optimalSparsityK_eq_minSparseMDLObjective,
    optimalSparseCodelength_def]

/-- **Optimal Sparse MDL Codelength Theorem**: the minimum of the three-part total sparse MDL
codelength over $1 \le k < l/2$ equals `optimalSparseCodelength W x h`. -/
theorem optimalSparseCodelength_eq_inf_totalSparseMDLCodelength {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)}
    (h : (admissibleSparsitySet l).Nonempty)
    (hres : ∀ k ∈ admissibleSparsitySet l,
      keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    (admissibleSparsitySet l).inf' h (totalSparseMDLCodelength W x) =
      optimalSparseCodelength W x h := by
  apply le_antisymm
  · rw [← totalSparseMDLCodelength_optimalSparsityK_eq_optimalSparseCodelength h hres]
    exact Finset.inf'_le _ (optimalSparsityK_mem_admissibleSparsitySet W x h)
  · rw [Finset.le_inf'_iff]
    intro k hk
    rw [← totalSparseMDLCodelength_optimalSparsityK_eq_optimalSparseCodelength h hres]
    exact ((isOptimalSparsity_iff_minimizes_totalSparseMDLCodelength hres).mp
      (isOptimalSparsity_optimalSparsityK W x h)).2 k hk

/-- The minimum exact three-part MDL codelength over $1 \le k < l/2$ is bounded above by the
Cover–Thomas closed-form optimal sparse MDL codelength `optimalSparseCodelength W x h`. -/
theorem inf_exactTotalSparseMDLCodelength_le_optimalSparseCodelength {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} {x : EuclideanSpace ℝ (Fin l)}
    (h : (admissibleSparsitySet l).Nonempty)
    (hres : ∀ k ∈ admissibleSparsitySet l,
      keepSmallest (l - k) (waveletCoeffs W x) ≠ 0) :
    (admissibleSparsitySet l).inf' h (exactTotalSparseMDLCodelength W x) ≤
      optimalSparseCodelength W x h := by
  have hk_mem := optimalSparsityK_mem_admissibleSparsitySet W x h
  rcases mem_admissibleSparsitySet_iff.mp hk_mem with ⟨hk1, hkl2⟩
  have hkl : optimalSparsityK W x h < l := by
    have : (optimalSparsityK W x h : ℝ) < l := by
      have : (1 : ℝ) ≤ optimalSparsityK W x h := by exact_mod_cast hk1
      linarith
    exact_mod_cast this
  refine (Finset.inf'_le _ hk_mem).trans ?_
  rw [optimalSparseCodelength_def,
    ← sparseMDLObjective_optimalSparsityK_eq_minSparseMDLObjective]
  exact exactTotalSparseMDLCodelength_le_objective_add_constant hk1 hkl (hres _ hk_mem)

/-! ### 5. Complexity-Error Trade-Off and Boundary Divergence as $k \to l$ -/

/-- $k$-dependent model complexity codelength term
$\frac{5}{2}k + \frac{k}{2}\log_2 l + l H(k/l)$. -/
noncomputable def complexityCodelength (l k : ℕ) : ℝ :=
  (5 / 2 : ℝ) * k + ((k : ℝ) / 2) * log2 l + (l : ℝ) * binaryEntropyBits ((k : ℝ) / l)

/-- $k$-dependent residual error codelength term
$\frac{l}{2}\log_2\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$. -/
noncomputable def errorCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  ((l : ℝ) / 2) * log2 (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2)

theorem complexityCodelength_def (l k : ℕ) :
    complexityCodelength l k =
      (5 / 2 : ℝ) * k + ((k : ℝ) / 2) * log2 l +
        (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) := by rfl

theorem errorCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    errorCodelength W x k =
      ((l : ℝ) / 2) * log2 (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2) := by rfl

/-- The sparse MDL objective $J(k)$ decomposes into the sum of the complexity codelength and the
error codelength. -/
theorem sparseMDLObjective_eq_complexity_add_error {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    sparseMDLObjective W x k = complexityCodelength l k + errorCodelength W x k := by
  rw [sparseMDLObjective_def, complexityCodelength_def, errorCodelength_def]

/-- **Conclusion (i) — Strict Monotonicity of Complexity Codelength**: as the number of retained
coefficients $k$ increases in the range $0 \le k \le l/2$, the complexity codelength
$\frac{5}{2}k + \frac{k}{2}\log_2 l + l H(k/l)$ strictly increases. -/
theorem complexityCodelength_strictMono {l k₁ k₂ : ℕ} (hl : 1 ≤ l) (hk : k₁ < k₂)
    (hk₂ : (k₂ : ℝ) ≤ (l : ℝ) / 2) :
    complexityCodelength l k₁ < complexityCodelength l k₂ := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hk_r : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
  have hlogl_nonneg : 0 ≤ log2 l := by
    rcases eq_or_lt_of_le hl with rfl | hlt
    · simp
    · exact (log2_pos (by exact_mod_cast hlt)).le
  have h1 : (5 / 2 : ℝ) * k₁ < (5 / 2 : ℝ) * k₂ := by linarith
  have h2 : ((k₁ : ℝ) / 2) * log2 l ≤ ((k₂ : ℝ) / 2) * log2 l :=
    mul_le_mul_of_nonneg_right (by linarith) hlogl_nonneg
  have hp₁_mem : (k₁ : ℝ) / l ∈ Set.Icc 0 (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hl_pos]
    linarith
  have hp₂_mem : (k₂ : ℝ) / l ∈ Set.Icc 0 (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hl_pos]
    linarith
  have hp_lt : (k₁ : ℝ) / l < (k₂ : ℝ) / l := div_lt_div_of_pos_right hk_r hl_pos
  have h3 : (l : ℝ) * binaryEntropyBits ((k₁ : ℝ) / l) <
      (l : ℝ) * binaryEntropyBits ((k₂ : ℝ) / l) :=
    mul_lt_mul_of_pos_left (binaryEntropyBits_strictMonoOn hp₁_mem hp₂_mem hp_lt) hl_pos
  rw [complexityCodelength_def, complexityCodelength_def]
  linarith

/-- **Conclusion (i) — Antitonicity of Error Codelength**: as the number of retained coefficients
$k$ increases, the error codelength
$\frac{l}{2}\log_2\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$ decreases (provided the smaller
residual remains nonzero). -/
theorem errorCodelength_anti {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x : EuclideanSpace ℝ (Fin l)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hres : keepSmallest (l - k₂) (waveletCoeffs W x) ≠ 0) :
    errorCodelength W x k₂ ≤ errorCodelength W x k₁ := by
  have hres₂_pos : 0 < ‖keepSmallest (l - k₂) (waveletCoeffs W x)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hres)
  have hnorm_le : ‖keepSmallest (l - k₂) (waveletCoeffs W x)‖ ^ 2 ≤
      ‖keepSmallest (l - k₁) (waveletCoeffs W x)‖ ^ 2 :=
    norm_keepSmallest_sub_sq_anti hk
  have hres₁_pos : 0 < ‖keepSmallest (l - k₁) (waveletCoeffs W x)‖ ^ 2 :=
    hres₂_pos.trans_le hnorm_le
  have hlog_le := log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hres₂_pos)
    (Set.mem_Ioi.mpr hres₁_pos) hnorm_le
  rw [errorCodelength_def, errorCodelength_def]
  exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- **Conclusion (ii) — Vanishing Residual at $k = l$**: when $k = l$, all wavelet coefficients are
retained and the residual energy $\|\nabla^{(l-l)}\mathbf{W}\mathbf{x}\|^2$ vanishes. -/
theorem norm_keepSmallest_sub_self_eq_zero {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    ‖keepSmallest (l - l) (waveletCoeffs W x)‖ ^ 2 = 0 := by
  simp

/-- **Conclusion (ii) — Logarithmic Residual Divergence**: as the squared residual energy
$r = \|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2 \to 0^+$, its base-$2$ logarithm diverges to
$-\infty$ ($\log_2 r \to -\infty$). -/
theorem tendsto_log2_residual_atBot :
    Filter.Tendsto log2 (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B := Real.rpow_pos_of_pos zero_lt_two B
  filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
  have hlog := log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hr.1)
    (Set.mem_Ioi.mpr hpos) hr.2.le
  rwa [log2_rpow] at hlog

end Papers.arxiv_2103_08765
