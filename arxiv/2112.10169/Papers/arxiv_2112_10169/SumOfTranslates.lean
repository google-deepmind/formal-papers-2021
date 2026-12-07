module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.KernelFunction
public import Papers.arxiv_2112_10169.SimplexPartition

/-!
# Sum of Translates Functions, Interval Maxima, and Regularity Sets

Analytic and topological theory of pure and weighted sum-of-translates functions, interval maxima,
minimax/maximin extremal values, equioscillation configurations, and the interval maxima difference
map $\Phi$ on $[0, 1]$ for `arXiv:2112.10169v3`.

## Main declarations

- **External $n$-field functions**: `Papers.arxiv_2112_10169.singularitySet`,
  `Papers.arxiv_2112_10169.finitenessSet`, `Papers.arxiv_2112_10169.IsFieldFunction`,
  `Papers.arxiv_2112_10169.isFieldFunction_of_upperSemicontinuousOn`,
  `Papers.arxiv_2112_10169.zeroField`, `Papers.arxiv_2112_10169.isFieldFunction_zeroField`.
- **Sum-of-translates functions**: `Papers.arxiv_2112_10169.pureSumOfTranslates`,
  `Papers.arxiv_2112_10169.sumOfTranslates`,
  `Papers.arxiv_2112_10169.continuousOn_pureSumOfTranslates`,
  `Papers.arxiv_2112_10169.upperSemicontinuousOn_sumOfTranslates_snd`,
  `Papers.arxiv_2112_10169.exists_ball_concaveOn_pureSumOfTranslates`,
  `Papers.arxiv_2112_10169.exists_mem_Icc_sumOfTranslates_ne_bot`,
  `Papers.arxiv_2112_10169.exists_upper_bound_sumOfTranslates`.
- **Interval maxima, regularity set & equioscillation**:
  `Papers.arxiv_2112_10169.intervalMax`, `Papers.arxiv_2112_10169.intervalMaxVec`,
  `Papers.arxiv_2112_10169.maxIntervalMax`, `Papers.arxiv_2112_10169.maxIntervalMaxReal`,
  `Papers.arxiv_2112_10169.minIntervalMax`, `Papers.arxiv_2112_10169.minimaxVal`,
  `Papers.arxiv_2112_10169.maximinVal`, `Papers.arxiv_2112_10169.regularitySet`,
  `Papers.arxiv_2112_10169.IsEquioscillationPoint`, `Papers.arxiv_2112_10169.diffMap`,
  `Papers.arxiv_2112_10169.regularitySet_eq_interlacingSet`,
  `Papers.arxiv_2112_10169.isOpen_regularitySet`,
  `Papers.arxiv_2112_10169.isPathConnected_regularitySet`,
  `Papers.arxiv_2112_10169.regularitySet_eq_openSimplex_iff`,
  `Papers.arxiv_2112_10169.regularitySet_one_eq_openSimplex_counterexample`.
- **Continuity**: `Papers.arxiv_2112_10169.continuousOn_intervalMax`,
  `Papers.arxiv_2112_10169.continuousOn_maxIntervalMaxReal`,
  `Papers.arxiv_2112_10169.continuousOn_diffMap`,
  `Papers.arxiv_2112_10169.minimaxVal_openSimplex_eq_closedSimplex`.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 2 (`\label{sec:basics}`,
lines 318–466) and Section 3 (`\eqref{eq:equioscillation}`, lines 608–611).

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 2 (lines 451–452), $S = Y \iff \mathrm{int}(X) = \emptyset$
  holds for $n \ge 2$ (`Papers.arxiv_2112_10169.regularitySet_eq_openSimplex_iff`), whereas for
  $n = 1$ an upper semicontinuous $1$-field $J$ on $[0, 1]$ with $K = \log |\cdot|$ can satisfy
  $\mathrm{int}(X_J) = (1/3, 2/3) \ne \emptyset$ and $Y = S_1$
  (`Papers.arxiv_2112_10169.regularitySet_one_eq_openSimplex_counterexample`); the sharp $n = 1$
  criterion is `Papers.arxiv_2112_10169.regularitySet_one_eq_openSimplex_iff`.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

attribute [local instance 10] Classical.propDecidable

/-! ### 1. External $n$-Field Functions and Singularity/Finiteness Sets -/

/-- The singularity set $X_J = \{t \in [0, 1] : J(t) = -\infty\}$ of a field function $J$. -/
def singularitySet (J : ℝ → WithBot ℝ) : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | J t = ⊥}
theorem singularitySet_def (J : ℝ → WithBot ℝ) :
    singularitySet J = {t ∈ Set.Icc (0 : ℝ) 1 | J t = ⊥} := by rfl
@[simp, grind =] theorem mem_singularitySet_iff {J : ℝ → WithBot ℝ} {t : ℝ} :
    t ∈ singularitySet J ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ J t = ⊥ := by rfl

/-- The finiteness set $[0, 1] \setminus X_J = \{t \in [0, 1] : J(t) \ne -\infty\}$ of $J$. -/
def finitenessSet (J : ℝ → WithBot ℝ) : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | J t ≠ ⊥}
theorem finitenessSet_def (J : ℝ → WithBot ℝ) :
    finitenessSet J = {t ∈ Set.Icc (0 : ℝ) 1 | J t ≠ ⊥} := by rfl
@[simp, grind =] theorem mem_finitenessSet_iff {J : ℝ → WithBot ℝ} {t : ℝ} :
    t ∈ finitenessSet J ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ J t ≠ ⊥ := by rfl

/-- The finiteness set of $J$ is the complement in $[0, 1]$ of `singularitySet J`. -/
theorem finitenessSet_eq_diff (J : ℝ → WithBot ℝ) :
    finitenessSet J = Set.Icc (0 : ℝ) 1 \ singularitySet J := by
  ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hb⟩ ↦ h2 hb⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hb ↦ h2 ⟨h1, hb⟩⟩⟩

/-- The singularity set of $J$ is the complement in $[0, 1]$ of `finitenessSet J`. -/
theorem singularitySet_eq_diff (J : ℝ → WithBot ℝ) :
    singularitySet J = Set.Icc (0 : ℝ) 1 \ finitenessSet J := by
  ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hb⟩ ↦ hb h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, Classical.not_not.mp fun hb ↦ h2 ⟨h1, hb⟩⟩⟩

/-- An external $n$-field function $J : \mathbb{R} \to \underline{\mathbb{R}}$ is bounded above by
a real constant on $[0, 1]$ and has weighted finiteness count strictly exceeding $n$. -/
structure IsFieldFunction (n : ℕ) (J : ℝ → WithBot ℝ) : Prop where
  /-- `J` is bounded above on `[0, 1]` by a finite real number. -/
  exists_upper_bound : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : WithBot ℝ)
  /-- Twice the weighted cardinality of `{t ∈ [0, 1] | J t ≠ ⊥}` strictly exceeds `2 * n`. -/
  two_mul_lt_weightedPointCount : 2 * (n : ℕ∞) < weightedPointCount (finitenessSet J)

theorem isFieldFunction_iff {n : ℕ} {J : ℝ → WithBot ℝ} :
    IsFieldFunction n J ↔ (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : WithBot ℝ)) ∧
      2 * (n : ℕ∞) < weightedPointCount (finitenessSet J) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The image of $[0, 1]$ under an $n$-field function is bounded above in `WithBot ℝ`. -/
theorem IsFieldFunction.bddAbove_image_Icc {n : ℕ} {J : ℝ → WithBot ℝ}
    (hJ : IsFieldFunction n J) : BddAbove (J '' Set.Icc (0 : ℝ) 1) := by
  rcases hJ.exists_upper_bound with ⟨M, hM⟩
  exact ⟨(M : WithBot ℝ), by rintro _ ⟨t, ht, rfl⟩; exact hM t ht⟩

/-- Every $n$-field function takes finite values at least at one point of $[0, 1]$. -/
theorem IsFieldFunction.finitenessSet_nonempty {n : ℕ} {J : ℝ → WithBot ℝ}
    (hJ : IsFieldFunction n J) : (finitenessSet J).Nonempty := by
  obtain ⟨t, _, ht⟩ := exists_strictMono_mem_of_weightedPointCount hJ.two_mul_lt_weightedPointCount
  exact ⟨t 0, (ht 0).1⟩

/-- The singularity set of an $n$-field function is never the entire interval $[0, 1]$. -/
theorem IsFieldFunction.singularitySet_ne_Icc {n : ℕ} {J : ℝ → WithBot ℝ}
    (hJ : IsFieldFunction n J) : singularitySet J ≠ Set.Icc (0 : ℝ) 1 := by
  intro heq; obtain ⟨t, ht⟩ := hJ.finitenessSet_nonempty
  rw [finitenessSet_eq_diff, heq, Set.sdiff_self] at ht; exact Set.notMem_empty t ht

/-- Any function upper semicontinuous on $[0, 1]$ whose finiteness set has weighted point count
exceeding $n$ is automatically bounded above and hence an $n$-field function. -/
theorem isFieldFunction_of_upperSemicontinuousOn {n : ℕ} {J : ℝ → WithBot ℝ}
    (husc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hcnt : 2 * (n : ℕ∞) < weightedPointCount (finitenessSet J)) : IsFieldFunction n J := by
  obtain ⟨t₀, _, ht₀⟩ := husc.exists_isMaxOn ⟨0, by norm_num⟩ isCompact_Icc
  exact ⟨⟨realVal (J t₀), fun t ht ↦ (ht₀ ht).trans (le_coe_realVal (J t₀))⟩, hcnt⟩

/-- The identically zero external field $J \equiv 0$ corresponding to unweighted problems. -/
def zeroField : ℝ → WithBot ℝ := fun _ ↦ 0
theorem zeroField_def : zeroField = fun _ ↦ (0 : WithBot ℝ) := by rfl
@[simp, grind =] theorem zeroField_apply (t : ℝ) : zeroField t = 0 := by rfl

/-- `zeroField` is upper semicontinuous on $\mathbb{R}$. -/
theorem upperSemicontinuous_zeroField : UpperSemicontinuous zeroField :=
  continuous_const.upperSemicontinuous

private lemma infinite_Ioo_of_lt {a b : ℝ} (hab : a < b) : (Set.Ioo a b).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ a + (b - a) / ((k : ℝ) + 2)) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · have hdiv := (div_eq_div_iff (by positivity : (k₁ : ℝ) + 2 ≠ 0) (by positivity)).mp
      (add_left_cancel heq)
    exact Nat.cast_injective
      (by linarith [mul_left_cancel₀ (sub_pos.mpr hab).ne' hdiv] : (k₁ : ℝ) = (k₂ : ℝ))
  · have hpos : 0 < b - a := sub_pos.mpr hab
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by linarith [div_pos hpos (zero_lt_one.trans hk)], by linarith [div_lt_self hpos hk]⟩

/-- The zero external field is an $n$-field function for every $n \in \mathbb{N}$. -/
theorem isFieldFunction_zeroField (n : ℕ) : IsFieldFunction n zeroField := by
  refine ⟨⟨0, fun _ _ ↦ le_rfl⟩, two_mul_lt_weightedPointCount_iff.mpr (Or.inl ?_)⟩
  have heq : finitenessSet zeroField ∩ Set.Ioo 0 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; exact ⟨fun h ↦ h.2, fun ht ↦ ⟨⟨Set.Ioo_subset_Icc_self ht,
      by rw [zeroField_apply]; exact WithBot.zero_ne_bot⟩, ht⟩⟩
  rw [heq, (infinite_Ioo_of_lt zero_lt_one).encard_eq]; exact ENat.natCast_lt_top n

/-! ### 2. Pure and Weighted Sum of Translates Functions -/

/-- The pure sum-of-translates function $f(\mathbf{y}, t) = \sum_{j=0}^{n-1} r_j K(t - y_j)$. -/
def pureSumOfTranslates {n : ℕ} (K : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ) : WithBot ℝ :=
  ∑ j : Fin n, posMulWithBot (r j) (K (t - y j))
theorem pureSumOfTranslates_def {n : ℕ} (K : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ) :
    pureSumOfTranslates K r y t = ∑ j : Fin n, posMulWithBot (r j) (K (t - y j)) := by rfl

/-- The weighted sum-of-translates function $F(\mathbf{y}, t) = J(t) + f(\mathbf{y}, t)$. -/
def sumOfTranslates {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ) : WithBot ℝ :=
  J t + pureSumOfTranslates K r y t
theorem sumOfTranslates_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ) :
    sumOfTranslates K J r y t = J t + pureSumOfTranslates K r y t := by rfl
@[simp] theorem sumOfTranslates_zeroField {n : ℕ} (K : ℝ → WithBot ℝ) (r y : Fin n → ℝ)
    (t : ℝ) : sumOfTranslates K zeroField r y t = pureSumOfTranslates K r y t := by
  simp [sumOfTranslates]

/-- Splits `pureSumOfTranslates` across a subset `s : Finset (Fin n)` and its complement `sᶜ`. -/
theorem pureSumOfTranslates_eq_sum_add_sum_compl {n : ℕ} (K : ℝ → WithBot ℝ)
    (r y : Fin n → ℝ) (t : ℝ) (s : Finset (Fin n)) :
    pureSumOfTranslates K r y t = (∑ j ∈ s, posMulWithBot (r j) (K (t - y j))) +
      ∑ j ∈ sᶜ, posMulWithBot (r j) (K (t - y j)) :=
  (Finset.sum_add_sum_compl s _).symm

/-- Splits `sumOfTranslates` into the active sum over `s` plus the background on `sᶜ`. -/
theorem sumOfTranslates_eq_add_sum_compl {n : ℕ} (K J : ℝ → WithBot ℝ)
    (r y : Fin n → ℝ) (t : ℝ) (s : Finset (Fin n)) :
    sumOfTranslates K J r y t = (∑ j ∈ s, posMulWithBot (r j) (K (t - y j))) +
      (J t + ∑ j ∈ sᶜ, posMulWithBot (r j) (K (t - y j))) := by
  rw [sumOfTranslates_def, pureSumOfTranslates_eq_sum_add_sum_compl K r y t s, add_left_comm]

/-- Peels off the `k`-th translate from `pureSumOfTranslates` via `Fin.removeNth`. -/
theorem pureSumOfTranslates_eq_add_removeNth {n : ℕ} (K : ℝ → WithBot ℝ)
    (r y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (t : ℝ) :
    pureSumOfTranslates K r y t = posMulWithBot (r k) (K (t - y k)) +
      pureSumOfTranslates K (k.removeNth r) (k.removeNth y) t :=
  Fin.sum_univ_succAbove (fun j ↦ posMulWithBot (r j) (K (t - y j))) k

/-- Absorbing the `k`-th translate into the external field reduces an $(n + 1)$-node sum of
translates to an $n$-node sum of translates on `k.removeNth`. -/
theorem sumOfTranslates_removeNth_field {n : ℕ} (K J : ℝ → WithBot ℝ)
    (r y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (t : ℝ) :
    sumOfTranslates K (fun s ↦ J s + posMulWithBot (r k) (K (s - y k)))
        (k.removeNth r) (k.removeNth y) t = sumOfTranslates K J r y t := by
  rw [sumOfTranslates_def, sumOfTranslates_def, pureSumOfTranslates_eq_add_removeNth K r y k t,
    add_assoc]

section TranslatesAPI

variable {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ}

/-- Monotonicity of `pureSumOfTranslates` with respect to the kernel for nonnegative weights. -/
theorem pureSumOfTranslates_mono_kernel {K₁ K₂ : ℝ → WithBot ℝ} {t : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i, K₁ (t - y i) ≤ K₂ (t - y i)) :
    pureSumOfTranslates K₁ r y t ≤ pureSumOfTranslates K₂ r y t :=
  Finset.sum_le_sum fun i _ ↦ posMulWithBot_mono (hr i) (hK i)

/-- Monotonicity of `sumOfTranslates` in both the kernel and the external field. -/
theorem sumOfTranslates_mono {K₁ K₂ J₁ J₂ : ℝ → WithBot ℝ} {t : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hJ : J₁ t ≤ J₂ t) (hK : ∀ i, K₁ (t - y i) ≤ K₂ (t - y i)) :
    sumOfTranslates K₁ J₁ r y t ≤ sumOfTranslates K₂ J₂ r y t :=
  add_le_add hJ (pureSumOfTranslates_mono_kernel hr hK)

private lemma coe_finset_sum_withBot {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithBot ℝ)) = ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, WithBot.coe_add]

private lemma sub_mem_Icc_neg_one_one (hy : y ∈ closedSimplex n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) : t - y i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hyi := (mem_closedSimplex_iff.mp hy).1 i
  exact ⟨by linarith [ht.1, hyi.2], by linarith [ht.2, hyi.1]⟩

/-- Lower perturbation bound for `pureSumOfTranslates` under `sqrtPerturbKernel K η`. -/
theorem le_pureSumOfTranslates_sqrtPerturbKernel {η t : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) :
    pureSumOfTranslates K r y t ≤ pureSumOfTranslates (sqrtPerturbKernel K η) r y t :=
  pureSumOfTranslates_mono_kernel hr fun _ ↦ le_sqrtPerturbKernel hη

/-- Upper perturbation bound for `pureSumOfTranslates` under `sqrtPerturbKernel K η`. -/
theorem pureSumOfTranslates_sqrtPerturbKernel_le {η t : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η)
    (hy : y ∈ closedSimplex n) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pureSumOfTranslates (sqrtPerturbKernel K η) r y t ≤
      pureSumOfTranslates K r y t + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) := by
  calc
    pureSumOfTranslates (sqrtPerturbKernel K η) r y t
      ≤ ∑ i : Fin n, (posMulWithBot (r i) (K (t - y i)) + ((r i * η : ℝ) : WithBot ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hstep : sqrtPerturbKernel K η (t - y i) ≤ K (t - y i) + (η : WithBot ℝ) :=
            sqrtPerturbKernel_le_add_eta hη (sub_mem_Icc_neg_one_one hy ht i)
          simpa only [posMulWithBot_add_right, posMulWithBot_coe] using
            posMulWithBot_mono (hr i) hstep
    _ = pureSumOfTranslates K r y t + ∑ i : Fin n, ((r i * η : ℝ) : WithBot ℝ) :=
        Finset.sum_add_distrib
    _ = pureSumOfTranslates K r y t + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) := by
        rw [coe_finset_sum_withBot, Finset.mul_sum]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (r i) η

/-- Lower perturbation bound for `sumOfTranslates` under `sqrtPerturbKernel K η`. -/
theorem le_sumOfTranslates_sqrtPerturbKernel {η t : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) :
    sumOfTranslates K J r y t ≤ sumOfTranslates (sqrtPerturbKernel K η) J r y t :=
  add_le_add le_rfl (le_pureSumOfTranslates_sqrtPerturbKernel hr hη)

/-- Upper perturbation bound for `sumOfTranslates` under `sqrtPerturbKernel K η`. -/
theorem sumOfTranslates_sqrtPerturbKernel_le {η t : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η)
    (hy : y ∈ closedSimplex n) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sumOfTranslates (sqrtPerturbKernel K η) J r y t ≤
      sumOfTranslates K J r y t + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) := by
  rw [sumOfTranslates_def, sumOfTranslates_def, add_assoc]
  exact add_le_add le_rfl (pureSumOfTranslates_sqrtPerturbKernel_le hr hη hy ht)

private lemma continuousOn_finset_sum_withBot {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (I : Finset ι) {f : ι → α → WithBot ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
    exact ((hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun _ _ ↦ Finset.sum_insert ha

/-- Joint continuity of `pureSumOfTranslates` on $\overline{S}_n \times [0, 1]$ for $r_i > 0$. -/
theorem continuousOn_pureSumOfTranslates (hK : IsKernelFunction K) (hr : ∀ i, 0 < r i) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ pureSumOfTranslates K r p.1 p.2)
      (closedSimplex n ×ˢ Set.Icc (0 : ℝ) 1) :=
  continuousOn_finset_sum_withBot Finset.univ fun i _ ↦
    (continuous_posMulWithBot (hr i)).comp_continuousOn (hK.continuousOn_Icc.comp
      (continuous_snd.sub ((continuous_apply i).comp continuous_fst)).continuousOn
      fun _ hp ↦ sub_mem_Icc_neg_one_one hp.1 hp.2 i)

/-- Continuity of $t \mapsto f(\mathbf{y}, t)$ on $[0, 1]$ for $\mathbf{y} \in \overline{S}_n$. -/
theorem continuousOn_pureSumOfTranslates_snd (hK : IsKernelFunction K) (hr : ∀ i, 0 < r i)
    (hy : y ∈ closedSimplex n) : ContinuousOn (pureSumOfTranslates K r y) (Set.Icc (0 : ℝ) 1) :=
  (continuousOn_pureSumOfTranslates hK hr).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ ht ↦ ⟨hy, ht⟩

private lemma continuousOn_pureSumOfTranslates_fst (hK : IsKernelFunction K) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun z ↦ pureSumOfTranslates K r z t) (closedSimplex n) :=
  (continuousOn_pureSumOfTranslates hK hr).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hz ↦ ⟨hz, ht⟩

/-- Upper semicontinuity of $t \mapsto F(\mathbf{y}, t)$ on $[0, 1]$ when $J$ is USC on $[0, 1]$. -/
theorem upperSemicontinuousOn_sumOfTranslates_snd (hK : IsKernelFunction K) (hr : ∀ i, 0 < r i)
    (hJ : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hy : y ∈ closedSimplex n) :
    UpperSemicontinuousOn (sumOfTranslates K J r y) (Set.Icc (0 : ℝ) 1) :=
  UpperSemicontinuousOn.add_withBot hJ
    (continuousOn_pureSumOfTranslates_snd hK hr hy).upperSemicontinuousOn

/-- Upper semicontinuity of $t \mapsto F(\mathbf{y}, t)$ on each interval $I_j(\mathbf{y})$. -/
theorem upperSemicontinuousOn_sumOfTranslates_nodeInterval (hK : IsKernelFunction K)
    (hr : ∀ i, 0 < r i) (hJ : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    UpperSemicontinuousOn (sumOfTranslates K J r y) (nodeInterval y j) :=
  (upperSemicontinuousOn_sumOfTranslates_snd hK hr hJ hy).mono (nodeInterval_subset_Icc hy j)

private lemma finset_sum_eq_bot_iff {ι : Type*} {s : Finset ι} {f : ι → WithBot ℝ} :
    (∑ i ∈ s, f i) = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, WithBot.add_eq_bot, ih]

/-- The pure sum of translates equals `⊥` if and only if some shifted kernel value is `⊥`. -/
theorem pureSumOfTranslates_eq_bot_iff {t : ℝ} :
    pureSumOfTranslates K r y t = ⊥ ↔ ∃ i : Fin n, K (t - y i) = ⊥ := by
  simp [pureSumOfTranslates_def, finset_sum_eq_bot_iff]

/-- The weighted sum of translates equals `⊥` iff $J(t) = \bot$ or some $K(t - y_i) = \bot$. -/
theorem sumOfTranslates_eq_bot_iff {t : ℝ} :
    sumOfTranslates K J r y t = ⊥ ↔ J t = ⊥ ∨ ∃ i : Fin n, K (t - y i) = ⊥ := by
  rw [sumOfTranslates_def, WithBot.add_eq_bot, pureSumOfTranslates_eq_bot_iff]

private lemma realVal_pureSumOfTranslates_of_forall_ne_bot (r y : Fin n → ℝ) (t : ℝ)
    (hne : ∀ i : Fin n, K (t - y i) ≠ ⊥) :
    realVal (pureSumOfTranslates K r y t) = ∑ i : Fin n, r i * realVal (K (t - y i)) := by
  suffices pureSumOfTranslates K r y t =
      ((∑ i : Fin n, r i * realVal (K (t - y i)) : ℝ) : WithBot ℝ) by rw [this, realVal_coe]
  rw [pureSumOfTranslates_def, ← coe_finset_sum_withBot]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← coe_realVal_of_ne_bot (hne i)]
  rw [posMulWithBot_coe]

private lemma forall_kernel_ne_bot_of_sub_mem (hK : IsKernelFunction K) {t : ℝ}
    (hsub : ∀ i : Fin n, t - y i ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) (i : Fin n) :
    K (t - y i) ≠ ⊥ := (hsub i).elim (hK.ne_bot_on_neg _) (hK.ne_bot_on_pos _)

/-- For $\mathbf{y} \in \overline{S}_n$, `pureSumOfTranslates` is finite on
$(0, 1) \setminus \{y_0, \dots, y_{n-1}\}$. -/
theorem pureSumOfTranslates_ne_bot_of_mem_Ioo (hK : IsKernelFunction K) (hy : y ∈ closedSimplex n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i : Fin n, t ≠ y i) :
    pureSumOfTranslates K r y t ≠ ⊥ := by
  rw [Ne, pureSumOfTranslates_eq_bot_iff]; rintro ⟨i, hbot⟩
  exact forall_kernel_ne_bot_of_sub_mem hK (fun j ↦ (lt_or_gt_of_ne (hne j)).imp
    (fun hlt ↦ ⟨by linarith [ht.1, ((mem_closedSimplex_iff.mp hy).1 j).2], by linarith⟩)
    (fun hgt ↦ ⟨by linarith, by linarith [ht.2, ((mem_closedSimplex_iff.mp hy).1 j).1]⟩)) i hbot

/-- For singular $K$ and $\mathbf{y} \in \overline{S}_n$, at $t \in (0, 1)$ we have
$f(\mathbf{y}, t) = \bot$ iff $t$ equals some node $y_i$. -/
theorem IsSingularKernel.pureSumOfTranslates_eq_bot_iff_of_mem_Ioo (hK : IsSingularKernel K)
    (hy : y ∈ closedSimplex n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    pureSumOfTranslates K r y t = ⊥ ↔ ∃ i : Fin n, t = y i := by
  rw [pureSumOfTranslates_eq_bot_iff]; refine exists_congr fun i ↦ ?_
  have hyi := (mem_closedSimplex_iff.mp hy).1 i
  rw [hK.eq_bot_iff_of_mem_Ioo ⟨by linarith [ht.1, hyi.2], by linarith [ht.2, hyi.1]⟩, sub_eq_zero]

/-- For singular monotone $K$ and $\mathbf{y} \in \overline{S}_n$, at $t \in [0, 1]$ we have
$f(\mathbf{y}, t) = \bot$ iff $t$ equals some node $y_i$. -/
theorem IsSingularKernel.pureSumOfTranslates_eq_bot_iff_of_mem_Icc (hK : IsSingularKernel K)
    (hM : IsMonotoneKernel K) (hy : y ∈ closedSimplex n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pureSumOfTranslates K r y t = ⊥ ↔ ∃ i : Fin n, t = y i :=
  pureSumOfTranslates_eq_bot_iff.trans <| exists_congr fun i ↦
    (hK.eq_bot_iff_of_mem_Icc hM (sub_mem_Icc_neg_one_one hy ht i)).trans sub_eq_zero

private lemma convex_norm_sub_lt (y₀ : Fin n → ℝ) (δ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ‖x - y₀‖ < δ} := fun x hx z hz a b ha hb hab ↦ by
  have hsub : a • x + b • z - y₀ = a • (x - y₀) + b • (z - y₀) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y₀ i * hab
  rw [Set.mem_ofPred_eq, hsub]
  calc ‖a • (x - y₀) + b • (z - y₀)‖
    _ ≤ ‖a • (x - y₀)‖ + ‖b • (z - y₀)‖ := norm_add_le _ _
    _ = a * ‖x - y₀‖ + b * ‖z - y₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * δ + b * δ := by
        rcases ha.eq_or_lt with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hz
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left (le_of_lt hz) hb)
    _ = δ := by linear_combination δ * hab

/-- Local concavity of $\mathbf{x} \mapsto \mathrm{realVal}(f(\mathbf{x}, t))$ on a relative ball
around $\mathbf{y}_0$ in $\overline{S}_n$ whenever all $t - y_{0,i} \in (-1, 0) \cup (0, 1)$. -/
theorem exists_ball_concaveOn_pureSumOfTranslates (hK : IsKernelFunction K) {y₀ : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) {t : ℝ}
    (hsub : ∀ i : Fin n, t - y₀ i ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) :
    ∃ δ > 0, (∀ x : Fin n → ℝ, ‖x - y₀‖ < δ → pureSumOfTranslates K r x t ≠ ⊥) ∧
      ConcaveOn ℝ {x ∈ closedSimplex n | ‖x - y₀‖ < δ}
        (fun x ↦ realVal (pureSumOfTranslates K r x t)) := by
  let rad : Fin n → ℝ := fun i ↦ min |t - y₀ i| (1 - |t - y₀ i|)
  have hrad_pos : ∀ i : Fin n, 0 < rad i := fun i ↦
    (hsub i).elim
      (fun hn ↦ lt_min (abs_pos.mpr hn.2.ne) (by rw [abs_of_neg hn.2]; linarith [hn.1]))
      (fun hp ↦ lt_min (abs_pos.mpr hp.1.ne') (by rw [abs_of_pos hp.1]; linarith [hp.2]))
  rcases isEmpty_or_nonempty (Fin n) with hempty | _
  · refine ⟨1, zero_lt_one, fun x _ ↦ ?_, ?_⟩
    · rw [Ne, pureSumOfTranslates_eq_bot_iff]; exact fun ⟨i, _⟩ ↦ hempty.false i
    · refine (concaveOn_const (0 : ℝ)
        ((convex_closedSimplex n).inter (convex_norm_sub_lt y₀ 1))).congr fun x _ ↦ ?_
      rw [realVal_pureSumOfTranslates_of_forall_ne_bot r x t (fun i ↦ hempty.elim i)]; simp
  · let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty rad
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrad_pos i
    have hstay : ∀ (x : Fin n → ℝ) (_ : ‖x - y₀‖ < δ₀) (i : Fin n),
        (t - y₀ i ∈ Set.Ioo (-1 : ℝ) 0 → t - x i ∈ Set.Ioo (-1 : ℝ) 0) ∧
          (t - y₀ i ∈ Set.Ioo (0 : ℝ) 1 → t - x i ∈ Set.Ioo (0 : ℝ) 1) := by
      intro x hx i
      have hxi : |x i - y₀ i| < rad i :=
        ((pi_norm_lt_iff hδ₀_pos).mp hx i).trans_le (Finset.inf'_le rad (Finset.mem_univ i))
      rw [abs_lt] at hxi
      have hm1 : rad i ≤ |t - y₀ i| := min_le_left _ _
      have hm2 : rad i ≤ 1 - |t - y₀ i| := min_le_right _ _
      refine ⟨fun hn ↦ ?_, fun hp ↦ ?_⟩
      · rw [abs_of_neg hn.2] at hm1 hm2; exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
      · rw [abs_of_pos hp.1] at hm1 hm2; exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
    have hne_bot : ∀ (x : Fin n → ℝ), ‖x - y₀‖ < δ₀ → ∀ i : Fin n, K (t - x i) ≠ ⊥ :=
      fun x hx i ↦ (hsub i).elim (fun hn ↦ hK.ne_bot_on_neg _ ((hstay x hx i).1 hn))
        (fun hp ↦ hK.ne_bot_on_pos _ ((hstay x hx i).2 hp))
    have hconv := (convex_closedSimplex n).inter (convex_norm_sub_lt y₀ δ₀)
    refine ⟨δ₀, hδ₀_pos,
      fun x hx hb ↦ (pureSumOfTranslates_eq_bot_iff.mp hb).elim fun i hi ↦ hne_bot x hx i hi,
      hconv, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have hcomb := hconv hx hz ha hb hab; dsimp only
    rw [realVal_pureSumOfTranslates_of_forall_ne_bot r x t (hne_bot x hx.2),
      realVal_pureSumOfTranslates_of_forall_ne_bot r z t (hne_bot z hz.2),
      realVal_pureSumOfTranslates_of_forall_ne_bot r (a • x + b • z) t (hne_bot _ hcomb.2),
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlin : t - (a • x + b • z) i = a • (t - x i) + b • (t - z i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -t * hab
    have hstep : a * realVal (K (t - x i)) + b * realVal (K (t - z i)) ≤
        realVal (K (t - (a • x + b • z) i)) := by
      rw [hlin]
      exact (hsub i).elim
        (fun hn ↦ hK.concaveOn_neg.2 ((hstay x hx.2 i).1 hn) ((hstay z hz.2 i).1 hn) ha hb hab)
        (fun hp ↦ hK.concaveOn_pos.2 ((hstay x hx.2 i).2 hp) ((hstay z hz.2 i).2 hp) ha hb hab)
    linarith [mul_le_mul_of_nonneg_left hstep (hr i)]

/-- For any kernel $K$, $n$-field $J$, and $\mathbf{y} \in \overline{S}_n$, `sumOfTranslates` is
not identically $-\infty$ on $[0, 1]$. -/
theorem exists_mem_Icc_sumOfTranslates_ne_bot (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (r : Fin n → ℝ) (hy : y ∈ closedSimplex n) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, sumOfTranslates K J r y t ≠ ⊥ := by
  obtain ⟨t, ⟨htF, htIcc⟩, hsub⟩ :=
    exists_mem_avoiding_nodes_of_weightedPointCount hJ.two_mul_lt_weightedPointCount hy
  exact ⟨t, htIcc, fun hb ↦ (sumOfTranslates_eq_bot_iff.mp hb).elim htF.2
    fun ⟨i, hi⟩ ↦ forall_kernel_ne_bot_of_sub_mem hK hsub i hi⟩

private lemma exists_uniform_upper_bound_sumOfTranslates (hK : IsKernelFunction K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    ∃ M : ℝ, ∀ y ∈ closedSimplex n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sumOfTranslates K J r y t ≤ (M : WithBot ℝ) := by
  rcases hK.exists_upper_bound with ⟨MK, hMK⟩; rcases hJ.exists_upper_bound with ⟨MJ, hMJ⟩
  refine ⟨MJ + ∑ i : Fin n, r i * MK, fun y hy t ht ↦ ?_⟩
  rw [sumOfTranslates_def, WithBot.coe_add, ← coe_finset_sum_withBot]
  exact add_le_add (hMJ t ht) (Finset.sum_le_sum fun i _ ↦ by
    simpa only [posMulWithBot_coe] using
      posMulWithBot_mono (hr i) (hMK (t - y i) (sub_mem_Icc_neg_one_one hy ht i)))

/-- Real upper bound for `sumOfTranslates` on $[0, 1]$ for fixed $\mathbf{y} \in \overline{S}_n$. -/
theorem exists_upper_bound_sumOfTranslates (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, sumOfTranslates K J r y t ≤ (M : WithBot ℝ) :=
  let ⟨M, hM⟩ := exists_uniform_upper_bound_sumOfTranslates hK hJ hr; ⟨M, hM y hy⟩

/-- Any subset $s \subseteq [0, 1]$ has `BddAbove` image under `sumOfTranslates K J r y`. -/
theorem bddAbove_sumOfTranslates_subset_Icc (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) {s : Set ℝ} (hs : s ⊆ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun t ↦ sumOfTranslates K J r y t) '' s) := by
  rcases exists_upper_bound_sumOfTranslates hK hJ hr hy with ⟨M, hM⟩
  exact ⟨(M : WithBot ℝ), by rintro _ ⟨t, hts, rfl⟩; exact hM t (hs hts)⟩

end TranslatesAPI

/-! ### 3. Interval Maxima, Extremal Constants, Regularity Set, and Equioscillation -/

/-- Interval maximum $m_j(\mathbf{y}) = \sup_{t \in I_j(\mathbf{y})} F(\mathbf{y}, t)$. -/
noncomputable def intervalMax {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ)
    (j : Fin (n + 1)) : WithBot ℝ := sSup ((fun t ↦ sumOfTranslates K J r y t) '' nodeInterval y j)
theorem intervalMax_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (j : Fin (n + 1)) :
    intervalMax K J r y j =
      sSup ((fun t ↦ sumOfTranslates K J r y t) '' nodeInterval y j) := by rfl

/-- Interval maxima vector $\mathbf{m}(\mathbf{y}) = (m_0(\mathbf{y}), \dots, m_n(\mathbf{y}))$. -/
noncomputable def intervalMaxVec {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    Fin (n + 1) → WithBot ℝ := fun j ↦ intervalMax K J r y j
theorem intervalMaxVec_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    intervalMaxVec K J r y = fun j ↦ intervalMax K J r y j := by rfl
@[simp, grind =] theorem intervalMaxVec_apply {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ)
    (j : Fin (n + 1)) : intervalMaxVec K J r y j = intervalMax K J r y j := by rfl

/-- Maximum interval maximum $\overline{m}(\mathbf{y}) = \max_{0 \le j \le n} m_j(\mathbf{y})$. -/
noncomputable def maxIntervalMax {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) : WithBot ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ intervalMax K J r y j)
theorem maxIntervalMax_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    maxIntervalMax K J r y =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ intervalMax K J r y j) := by rfl

/-- Real-valued maximum $\overline{m}(\mathbf{y}) \in \mathbb{R}$ extracted via `realVal`. -/
noncomputable def maxIntervalMaxReal {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) : ℝ :=
  realVal (maxIntervalMax K J r y)
theorem maxIntervalMaxReal_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    maxIntervalMaxReal K J r y = realVal (maxIntervalMax K J r y) := by rfl

/-- Minimum interval maximum $\underline{m}(\mathbf{y}) = \min_{0 \le j \le n} m_j(\mathbf{y})$. -/
noncomputable def minIntervalMax {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) : WithBot ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ intervalMax K J r y j)
theorem minIntervalMax_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    minIntervalMax K J r y =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ intervalMax K J r y j) := by rfl

/-- The minimax value $M(A) = \inf_{\mathbf{x} \in A} \overline{m}(\mathbf{x})$ over $A$. -/
noncomputable def minimaxVal {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ)
    (A : Set (Fin n → ℝ)) : WithBot ℝ := sInf (maxIntervalMax K J r '' A)
theorem minimaxVal_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ) (A : Set (Fin n → ℝ)) :
    minimaxVal K J r A = sInf (maxIntervalMax K J r '' A) := by rfl

/-- The maximin value $m(A) = \sup_{\mathbf{x} \in A} \underline{m}(\mathbf{x})$ over $A$. -/
noncomputable def maximinVal {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ)
    (A : Set (Fin n → ℝ)) : WithBot ℝ := sSup (minIntervalMax K J r '' A)
theorem maximinVal_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ) (A : Set (Fin n → ℝ)) :
    maximinVal K J r A = sSup (minIntervalMax K J r '' A) := by rfl

/-- The regularity set $Y = \{\mathbf{y} \in S_n : \forall j,\; m_j(\mathbf{y}) \ne -\infty\}$. -/
def regularitySet {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y ∈ openSimplex n | ∀ j : Fin (n + 1), intervalMax K J r y j ≠ ⊥}
theorem regularitySet_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ) :
    regularitySet K J r = {y ∈ openSimplex n | ∀ j : Fin (n + 1), intervalMax K J r y j ≠ ⊥} := by
  rfl
@[simp, grind =] theorem mem_regularitySet_iff {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ} :
    y ∈ regularitySet K J r ↔
      y ∈ openSimplex n ∧ ∀ j : Fin (n + 1), intervalMax K J r y j ≠ ⊥ := by rfl

/-- A node system $\mathbf{w}$ is an equioscillation point if all $m_j(\mathbf{w})$ coincide. -/
def IsEquioscillationPoint {n : ℕ} (K J : ℝ → WithBot ℝ) (r w : Fin n → ℝ) : Prop :=
  ∀ i j : Fin (n + 1), intervalMax K J r w i = intervalMax K J r w j
theorem isEquioscillationPoint_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r w : Fin n → ℝ) :
    IsEquioscillationPoint K J r w ↔
      ∀ i j : Fin (n + 1), intervalMax K J r w i = intervalMax K J r w j := by rfl

/-- Interval maxima difference map
$\Phi(\mathbf{w})_k = \mathrm{realVal}(m_{k+1}(\mathbf{w})) - \mathrm{realVal}(m_k(\mathbf{w}))$. -/
noncomputable def diffMap {n : ℕ} (K J : ℝ → WithBot ℝ) (r w : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ realVal (intervalMax K J r w k.succ) - realVal (intervalMax K J r w k.castSucc)
theorem diffMap_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r w : Fin n → ℝ) :
    diffMap K J r w =
      fun k ↦ realVal (intervalMax K J r w k.succ) - realVal (intervalMax K J r w k.castSucc) := by
  rfl
@[simp, grind =] theorem diffMap_apply {n : ℕ} (K J : ℝ → WithBot ℝ) (r w : Fin n → ℝ)
    (k : Fin n) : diffMap K J r w k =
      realVal (intervalMax K J r w k.succ) - realVal (intervalMax K J r w k.castSucc) := by rfl

section IntervalMaxAPI

variable {n : ℕ} {K J : ℝ → WithBot ℝ} {r y w : Fin n → ℝ}

/-- Pointwise upper bounds on $I_j(\mathbf{y})$ bound `intervalMax` from above. -/
theorem intervalMax_le {j : Fin (n + 1)} {b : WithBot ℝ}
    (hb : ∀ t ∈ nodeInterval y j, sumOfTranslates K J r y t ≤ b) :
    intervalMax K J r y j ≤ b := csSup_le' (by rintro _ ⟨t, ht, rfl⟩; exact hb t ht)

/-- Pointwise values on $I_j(\mathbf{y})$ are bounded above by `intervalMax`. -/
theorem le_intervalMax (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ nodeInterval y j) : sumOfTranslates K J r y t ≤ intervalMax K J r y j :=
  le_csSup (bddAbove_sumOfTranslates_subset_Icc hK hJ hr hy (nodeInterval_subset_Icc hy j))
    (Set.mem_image_of_mem _ ht)

/-- Universal property of `intervalMax` for $\mathbf{y} \in \overline{S}_n$. -/
theorem intervalMax_le_iff (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} {b : WithBot ℝ} :
    intervalMax K J r y j ≤ b ↔ ∀ t ∈ nodeInterval y j, sumOfTranslates K J r y t ≤ b :=
  ⟨fun h _ ht ↦ (le_intervalMax hK hJ hr hy ht).trans h, intervalMax_le⟩

/-- $m_j(\mathbf{y}) = -\infty$ iff $F(\mathbf{y}, \cdot) \equiv -\infty$ on $I_j(\mathbf{y})$. -/
theorem intervalMax_eq_bot_iff (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} :
    intervalMax K J r y j = ⊥ ↔ ∀ t ∈ nodeInterval y j, sumOfTranslates K J r y t = ⊥ := by
  simpa only [le_bot_iff] using intervalMax_le_iff hK hJ hr hy (j := j) (b := ⊥)

/-- When $J$ is USC on $[0, 1]$ and $r_i > 0$, `sumOfTranslates` attains `intervalMax` on
$I_j(\mathbf{y})$. -/
theorem exists_isMaxOn_nodeInterval (hK : IsKernelFunction K) (hr : ∀ i, 0 < r i)
    (hJ : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) : ∃ t₀ ∈ nodeInterval y j,
      IsMaxOn (sumOfTranslates K J r y) (nodeInterval y j) t₀ ∧
        sumOfTranslates K J r y t₀ = intervalMax K J r y j := by
  obtain ⟨t₀, ht₀, hmax⟩ :=
    (upperSemicontinuousOn_sumOfTranslates_nodeInterval hK hr hJ hy j).exists_isMaxOn
      (nonempty_nodeInterval_of_mem_closedSimplex hy j) (isCompact_nodeInterval y j)
  exact ⟨t₀, ht₀, hmax, le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩ (Set.mem_image_of_mem _ ht₀))
    (intervalMax_le fun _ ht ↦ hmax ht)⟩

/-- Lower bound for `intervalMax` under `sqrtPerturbKernel K η`. -/
theorem le_intervalMax_sqrtPerturbKernel (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    intervalMax K J r y j ≤ intervalMax (sqrtPerturbKernel K η) J r y j :=
  intervalMax_le fun _ ht ↦ (le_sumOfTranslates_sqrtPerturbKernel hr hη).trans
    (le_intervalMax (isKernelFunction_sqrtPerturbKernel hK hη) hJ hr hy ht)

/-- Upper bound for `intervalMax` under `sqrtPerturbKernel K η`. -/
theorem intervalMax_sqrtPerturbKernel_le (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    intervalMax (sqrtPerturbKernel K η) J r y j ≤
      intervalMax K J r y j + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) :=
  intervalMax_le fun _ ht ↦
    (sumOfTranslates_sqrtPerturbKernel_le hr hη hy (nodeInterval_subset_Icc hy j ht)).trans
      (add_le_add (le_intervalMax hK hJ hr hy ht) le_rfl)

/-- Convergence $m_j^{(\eta)}(\mathbf{y}) \to m_j(\mathbf{y})$ as $\eta \downarrow 0$. -/
theorem tendsto_intervalMax_sqrtPerturbKernel (hK : IsKernelFunction K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) : Tendsto (fun η : ℝ ↦ intervalMax (sqrtPerturbKernel K η) J r y j)
      (𝓝[≥] (0 : ℝ)) (𝓝 (intervalMax K J r y j)) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ha.trans_le (le_intervalMax_sqrtPerturbKernel hK hJ hr hη hy j)
  · cases hm : intervalMax K J r y j with
    | bot =>
      rw [hm] at hb; filter_upwards [self_mem_nhdsWithin] with η hη
      have hle := intervalMax_sqrtPerturbKernel_le hK hJ hr hη hy j
      rw [hm, WithBot.bot_add] at hle; exact hle.trans_lt hb
    | coe m =>
      cases b with
      | bot => exact absurd (hm ▸ hb) not_lt_bot
      | coe B =>
        have hmB : m < B := WithBot.coe_lt_coe.mp (hm ▸ hb)
        let R : ℝ := ∑ i : Fin n, r i
        have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hr i
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (Iio_mem_nhds (div_pos (sub_pos.mpr hmB) (by linarith : 0 < R + 1)))] with η hη hη_lt
        have h2 : η * (R + 1) < B - m := (lt_div_iff₀ (by linarith)).mp hη_lt
        have hle := intervalMax_sqrtPerturbKernel_le hK hJ hr hη hy j
        rw [hm, ← WithBot.coe_add] at hle
        exact hle.trans_lt (WithBot.coe_lt_coe.mpr (by have : 0 ≤ η := hη; nlinarith))

/-- Each interval maximum is at least `minIntervalMax`. -/
theorem minIntervalMax_le_intervalMax (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (j : Fin (n + 1)) :
    minIntervalMax K J r y ≤ intervalMax K J r y j := Finset.inf'_le _ (Finset.mem_univ j)

/-- Each interval maximum is at most `maxIntervalMax`. -/
theorem intervalMax_le_maxIntervalMax (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (j : Fin (n + 1)) :
    intervalMax K J r y j ≤ maxIntervalMax K J r y := Finset.le_sup' _ (Finset.mem_univ j)

/-- `minIntervalMax` never exceeds `maxIntervalMax`. -/
theorem minIntervalMax_le_maxIntervalMax (K J : ℝ → WithBot ℝ) (r y : Fin n → ℝ) :
    minIntervalMax K J r y ≤ maxIntervalMax K J r y :=
  (minIntervalMax_le_intervalMax K J r y 0).trans (intervalMax_le_maxIntervalMax K J r y 0)

/-- Lower bound for `maxIntervalMax` under `sqrtPerturbKernel K η`. -/
theorem le_maxIntervalMax_sqrtPerturbKernel (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) :
    maxIntervalMax K J r y ≤ maxIntervalMax (sqrtPerturbKernel K η) J r y := by
  rw [maxIntervalMax_def]; exact Finset.sup'_le _ _ fun j _ ↦
    (le_intervalMax_sqrtPerturbKernel hK hJ hr hη hy j).trans
      (intervalMax_le_maxIntervalMax _ _ _ _ j)

/-- Upper bound for `maxIntervalMax` under `sqrtPerturbKernel K η`. -/
theorem maxIntervalMax_sqrtPerturbKernel_le (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) :
    maxIntervalMax (sqrtPerturbKernel K η) J r y ≤
      maxIntervalMax K J r y + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) := by
  rw [maxIntervalMax_def]; exact Finset.sup'_le _ _ fun j _ ↦
    (intervalMax_sqrtPerturbKernel_le hK hJ hr hη hy j).trans
      (add_le_add (intervalMax_le_maxIntervalMax K J r y j) le_rfl)

/-- Lower bound for `minIntervalMax` under `sqrtPerturbKernel K η`. -/
theorem le_minIntervalMax_sqrtPerturbKernel (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) :
    minIntervalMax K J r y ≤ minIntervalMax (sqrtPerturbKernel K η) J r y := by
  rw [minIntervalMax_def (sqrtPerturbKernel K η)]; exact Finset.le_inf' Finset.univ_nonempty _
    fun j _ ↦ (minIntervalMax_le_intervalMax K J r y j).trans
      (le_intervalMax_sqrtPerturbKernel hK hJ hr hη hy j)

/-- Upper bound for `minIntervalMax` under `sqrtPerturbKernel K η`. -/
theorem minIntervalMax_sqrtPerturbKernel_le (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    {η : ℝ} (hr : ∀ i, 0 ≤ r i) (hη : 0 ≤ η) (hy : y ∈ closedSimplex n) :
    minIntervalMax (sqrtPerturbKernel K η) J r y ≤
      minIntervalMax K J r y + ((η * ∑ i : Fin n, r i : ℝ) : WithBot ℝ) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ intervalMax K J r y j)
  exact (minIntervalMax_le_intervalMax _ _ _ _ j₀).trans
    ((minIntervalMax_def K J r y ▸ hj₀) ▸ intervalMax_sqrtPerturbKernel_le hK hJ hr hη hy j₀)

/-- For $\mathbf{y} \in \overline{S}_n$, $\overline{m}(\mathbf{y}) = \sup_{t \in [0, 1]}
F(\mathbf{y}, t)$. -/
theorem maxIntervalMax_eq_sSup_Icc (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) :
    maxIntervalMax K J r y = sSup ((fun t ↦ sumOfTranslates K J r y t) '' Set.Icc (0 : ℝ) 1) := by
  have hbdd := bddAbove_sumOfTranslates_subset_Icc hK hJ hr hy Subset.rfl
  refine le_antisymm ?_ (csSup_le' ?_)
  · rw [maxIntervalMax_def]; exact Finset.sup'_le _ _ fun j _ ↦ intervalMax_le fun t ht ↦
      le_csSup hbdd (Set.mem_image_of_mem _ (nodeInterval_subset_Icc hy j ht))
  · rintro _ ⟨t, ht, rfl⟩; obtain ⟨j, htj⟩ := exists_mem_nodeInterval y ht
    exact (le_intervalMax hK hJ hr hy htj).trans (intervalMax_le_maxIntervalMax K J r y j)

/-- For $\mathbf{y} \in \overline{S}_n$, $\overline{m}(\mathbf{y})$ is finite (`≠ ⊥`). -/
theorem maxIntervalMax_ne_bot (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) : maxIntervalMax K J r y ≠ ⊥ := by
  obtain ⟨t, ht, hne⟩ := exists_mem_Icc_sumOfTranslates_ne_bot hK hJ r hy
  obtain ⟨j, htj⟩ := exists_mem_nodeInterval y ht
  exact ne_bot_of_le_ne_bot hne
    ((le_intervalMax hK hJ hr hy htj).trans (intervalMax_le_maxIntervalMax K J r y j))

/-- Coercing `maxIntervalMaxReal` to `WithBot ℝ` recovers `maxIntervalMax` on $\overline{S}_n$. -/
theorem coe_maxIntervalMaxReal (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) :
    (maxIntervalMaxReal K J r y : WithBot ℝ) = maxIntervalMax K J r y :=
  coe_realVal_of_ne_bot (maxIntervalMax_ne_bot hK hJ hr hy)

private lemma sub_mem_Ioo_union_of_mem_openSimplex (hy : y ∈ openSimplex n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hne : ∀ i : Fin n, t ≠ y i) (i : Fin n) :
    t - y i ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 := by
  have hyi := (mem_openSimplex_iff.mp hy).1 i
  exact (lt_or_gt_of_ne (hne i)).imp (fun hlt ↦ ⟨by linarith [ht.1, hyi.2], by linarith⟩)
    (fun hgt ↦ ⟨by linarith, by linarith [ht.2, hyi.1]⟩)

/-- For any kernel function $K$, `interlacingSet n (finitenessSet J) ⊆ regularitySet K J r`. -/
theorem interlacingSet_finitenessSet_subset_regularitySet (hK : IsKernelFunction K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    interlacingSet n (finitenessSet J) ⊆ regularitySet K J r := by
  intro y hy_mem; obtain ⟨hy, hinter⟩ := mem_interlacingSet_iff.mp hy_mem
  refine mem_regularitySet_iff.mpr ⟨hy, fun j ↦ ?_⟩
  obtain ⟨t, htrint, htF⟩ := hinter j
  obtain ⟨htj, hne⟩ := (mem_relInteriorUnit_nodeInterval_iff hy).mp htrint
  have ht_ne : sumOfTranslates K J r y t ≠ ⊥ := fun hb ↦
    (sumOfTranslates_eq_bot_iff.mp hb).elim htF.2 fun ⟨i, hi⟩ ↦
      forall_kernel_ne_bot_of_sub_mem hK
        (sub_mem_Ioo_union_of_mem_openSimplex hy htF.1 hne) i hi
  exact ne_bot_of_le_ne_bot ht_ne
    (le_intervalMax hK hJ hr (openSimplex_subset_closedSimplex n hy) htj)

/-- The regularity set $Y$ is nonempty for every kernel $K$, $n$-field $J$, and $r_i \ge 0$. -/
theorem nonempty_regularitySet (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) : (regularitySet K J r).Nonempty :=
  (nonempty_interlacingSet_of_weightedPointCount hJ.two_mul_lt_weightedPointCount).mono
    (interlacingSet_finitenessSet_subset_regularitySet hK hJ hr)

/-- For singular $K$, any degenerate partition interval ($w_k = w_{k+1}$) has
$m_k(\mathbf{w}) = -\infty$. -/
theorem IsSingularKernel.intervalMax_eq_bot_of_extNode_eq (hK : IsSingularKernel K)
    (J : ℝ → WithBot ℝ) (r w : Fin n → ℝ) {k : Fin (n + 1)}
    (heq : extNode w k.castSucc = extNode w k.succ) : intervalMax K J r w k = ⊥ := by
  rw [← le_bot_iff]
  refine intervalMax_le fun t ht ↦ le_bot_iff.mpr (sumOfTranslates_eq_bot_iff.mpr (Or.inr ?_))
  obtain ⟨ht1, ht2⟩ := mem_nodeInterval_iff.mp ht
  have htl : t = extNode w k.castSucc := le_antisymm (ht2.trans_eq heq.symm) ht1
  have htr : t = extNode w k.succ := htl.trans heq
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last (0 : Fin (n + 1)) with ⟨i, hi⟩ | hlast
    · exact ⟨i, by rw [show t = w i by simpa only [hi, extNode_castSucc_succ] using htr,
        sub_self, hK.zero_eq_bot]⟩
    · exfalso; have h01 : (0 : ℝ) = 1 :=
        (extNode_zero w).symm.trans (heq.trans (by rw [hlast, Fin.succ_last, extNode_last]))
      norm_num at h01
  · exact ⟨i, by rw [extNode_succ_castSucc] at htl; rw [htl, sub_self, hK.zero_eq_bot]⟩

/-- For singular $K$ and $\mathbf{w} \in \overline{S}_n$, any degenerate interval satisfies
$m_k(\mathbf{w}) < \overline{m}(\mathbf{w})$. -/
theorem IsSingularKernel.intervalMax_lt_maxIntervalMax_of_extNode_eq (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) (hw : w ∈ closedSimplex n) {k : Fin (n + 1)}
    (heq : extNode w k.castSucc = extNode w k.succ) :
    intervalMax K J r w k < maxIntervalMax K J r w := by
  rw [hK.intervalMax_eq_bot_of_extNode_eq J r w heq, bot_lt_iff_ne_bot]
  exact maxIntervalMax_ne_bot hK.toIsKernelFunction hJ hr hw

/-- Every degenerate node system $\mathbf{y} \in \partial S_n$ has some $y_j = y_{j+1}$. -/
theorem exists_extNode_eq_of_mem_degenerateSimplex (hy : y ∈ degenerateSimplex n) :
    ∃ j : Fin (n + 1), extNode y j.castSucc = extNode y j.succ := by
  obtain ⟨hycl, hynot⟩ := mem_degenerateSimplex_iff.mp hy
  have hnot : ¬ StrictMono (extNode y) := mt mem_openSimplex_iff_extNode_strictMono.mpr hynot
  rw [Fin.strictMono_iff_lt_succ, not_forall] at hnot; obtain ⟨j, hj⟩ := hnot
  exact ⟨j, le_antisymm (mem_closedSimplex_iff_extNode_mono.mp hycl (Fin.castSucc_le_succ j))
    (not_lt.mp hj)⟩

/-- For singular $K$, every $\mathbf{y} \in \partial S_n$ has some $m_j(\mathbf{y}) = -\infty$. -/
theorem IsSingularKernel.exists_intervalMax_eq_bot_of_mem_degenerateSimplex
    (hK : IsSingularKernel K) (J : ℝ → WithBot ℝ) (r : Fin n → ℝ)
    (hy : y ∈ degenerateSimplex n) : ∃ j : Fin (n + 1), intervalMax K J r y j = ⊥ :=
  let ⟨j, hj⟩ := exists_extNode_eq_of_mem_degenerateSimplex hy
  ⟨j, hK.intervalMax_eq_bot_of_extNode_eq J r y hj⟩

/-- For singular $K$, every $\mathbf{y} \in \partial S_n$ has $\underline{m}(\mathbf{y}) = \bot$. -/
theorem IsSingularKernel.minIntervalMax_eq_bot_of_mem_degenerateSimplex (hK : IsSingularKernel K)
    (J : ℝ → WithBot ℝ) (r : Fin n → ℝ) (hy : y ∈ degenerateSimplex n) :
    minIntervalMax K J r y = ⊥ :=
  let ⟨j, hj⟩ := hK.exists_intervalMax_eq_bot_of_mem_degenerateSimplex J r hy
  le_bot_iff.mp ((minIntervalMax_le_intervalMax K J r y j).trans_eq hj)

/-- For singular $K$ and $\mathbf{y} \in S_n$, $m_j(\mathbf{y}) = -\infty$ iff
$\mathrm{rint}\, I_j(\mathbf{y}) \subseteq X_J$. -/
theorem IsSingularKernel.intervalMax_eq_bot_iff_relInteriorUnit_subset (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) (hy : y ∈ openSimplex n) (j : Fin (n + 1)) :
    intervalMax K J r y j = ⊥ ↔ relInteriorUnit (nodeInterval y j) ⊆ singularitySet J := by
  rw [intervalMax_eq_bot_iff hK.toIsKernelFunction hJ hr (openSimplex_subset_closedSimplex n hy)]
  refine ⟨fun hall t ht ↦ ?_, fun hsub t htj ↦ ?_⟩
  · have htIcc := (relInteriorUnit_subset _ ht).2
    obtain ⟨htj, hne⟩ := (mem_relInteriorUnit_nodeInterval_iff hy).mp ht
    exact ⟨htIcc, (sumOfTranslates_eq_bot_iff.mp (hall t htj)).resolve_right fun ⟨i, hb⟩ ↦
      forall_kernel_ne_bot_of_sub_mem hK.toIsKernelFunction
        (sub_mem_Ioo_union_of_mem_openSimplex hy htIcc hne) i hb⟩
  · rw [sumOfTranslates_eq_bot_iff]
    by_cases hex : ∃ i : Fin n, t = y i
    · rcases hex with ⟨i, rfl⟩; exact Or.inr ⟨i, by rw [sub_self, hK.zero_eq_bot]⟩
    · push Not at hex
      exact Or.inl (hsub ((mem_relInteriorUnit_nodeInterval_iff hy).mpr ⟨htj, hex⟩)).2

/-- Singular characterization of the regularity set: $Y = Y_n([0, 1] \setminus X_J)$. -/
theorem regularitySet_eq_interlacingSet (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) : regularitySet K J r = interlacingSet n (finitenessSet J) := by
  refine Subset.antisymm (fun y hy_reg ↦ ?_)
    (interlacingSet_finitenessSet_subset_regularitySet hK.toIsKernelFunction hJ hr)
  obtain ⟨hy, hreg⟩ := mem_regularitySet_iff.mp hy_reg
  refine mem_interlacingSet_iff.mpr ⟨hy, fun j ↦ ?_⟩
  obtain ⟨t, htrint, htsing⟩ := Set.not_subset.mp
    (mt (hK.intervalMax_eq_bot_iff_relInteriorUnit_subset hJ hr hy j).mpr (hreg j))
  exact ⟨t, htrint, (relInteriorUnit_subset _ htrint).2,
    fun hb ↦ htsing ⟨(relInteriorUnit_subset _ htrint).2, hb⟩⟩

/-- For a singular kernel, the regularity set $Y$ is open in `Fin n → ℝ`. -/
theorem isOpen_regularitySet (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) : IsOpen (regularitySet K J r) :=
  regularitySet_eq_interlacingSet hK hJ hr ▸ isOpen_interlacingSet n (finitenessSet J)

/-- For a singular kernel, the regularity set $Y$ is path-connected. -/
theorem isPathConnected_regularitySet (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) : IsPathConnected (regularitySet K J r) :=
  regularitySet_eq_interlacingSet hK hJ hr ▸ isPathConnected_interlacingSet
    (nonempty_interlacingSet_of_weightedPointCount hJ.two_mul_lt_weightedPointCount)

/-- For $n \ge 2$ and singular $K$, $Y = S_n$ iff $\mathrm{int}(X_J) = \emptyset$. -/
theorem regularitySet_eq_openSimplex_iff (hn : 2 ≤ n) (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    regularitySet K J r = openSimplex n ↔ interior (singularitySet J) = ∅ := by
  rw [regularitySet_eq_interlacingSet hK hJ hr, finitenessSet_eq_diff]
  exact interlacingSet_Icc_diff_eq_openSimplex_iff hn (fun _ h ↦ h.1)

end IntervalMaxAPI

/-- Exact $n = 1$ criterion for $Y = S_1$: neither $0$ nor $1$ lies in $\mathrm{rint}(X_J)$. -/
theorem regularitySet_one_eq_openSimplex_iff {K J : ℝ → WithBot ℝ}
    (hK : IsSingularKernel K) (hJ : IsFieldFunction 1 J) {r : Fin 1 → ℝ} (hr : ∀ i, 0 ≤ r i) :
    regularitySet K J r = openSimplex 1 ↔
      (0 : ℝ) ∉ relInteriorUnit (singularitySet J) ∧
        (1 : ℝ) ∉ relInteriorUnit (singularitySet J) := by
  rw [regularitySet_eq_interlacingSet hK hJ hr, finitenessSet_eq_diff]
  exact interlacingSet_one_Icc_diff_eq_openSimplex_iff

/-- Explicit $n = 1$ counterexample with $K = \log |\cdot|$ and upper semicontinuous $1$-field
$J = -\infty \cdot \mathbf{1}_{(1/3, 2/3)}$ with $\mathrm{int}(X_J) \ne \emptyset$ and $Y = S_1$. -/
theorem regularitySet_one_eq_openSimplex_counterexample {r : Fin 1 → ℝ} (hr : ∀ i, 0 ≤ r i) :
    let J : ℝ → WithBot ℝ :=
      fun t ↦ if t ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) then (⊥ : WithBot ℝ) else 0
    IsSingularKernel logKernel ∧ IsFieldFunction 1 J ∧
      UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) ∧
      (interior (singularitySet J)).Nonempty ∧ regularitySet logKernel J r = openSimplex 1 := by
  intro J
  have hsing : singularitySet J = Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    ext t; rw [mem_singularitySet_iff]; dsimp only [J]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ ⟨⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩⟩
    · exact ⟨fun ⟨_, hb⟩ ↦ absurd hb WithBot.zero_ne_bot, fun ht ↦ absurd ht h⟩
  have husc : UpperSemicontinuous J := by
    rw [upperSemicontinuous_iff_isOpen_preimage]; intro b
    by_cases hb0 : (0 : WithBot ℝ) < b
    · convert isOpen_univ; ext t
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true, J]
      split_ifs <;> [exact bot_lt_of_lt hb0; exact hb0]
    · cases b with
      | bot => convert isOpen_empty; ext t; simp
      | coe c =>
        have hc : c ≤ 0 := WithBot.coe_le_coe.mp (not_lt.mp hb0)
        convert isOpen_Ioo (a := (1 / 3 : ℝ)) (b := 2 / 3); ext t
        simp only [Set.mem_preimage, Set.mem_Iio]; dsimp only [J]; split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ WithBot.bot_lt_coe c⟩
        · exact ⟨fun hlt ↦ absurd (WithBot.coe_lt_coe.mp hlt) (not_lt.mpr hc),
            fun ht ↦ absurd ht h⟩
  have hJ : IsFieldFunction 1 J := by
    refine isFieldFunction_of_upperSemicontinuousOn (husc.upperSemicontinuousOn _)
      (two_mul_lt_weightedPointCount_iff.mpr (Or.inl ?_))
    have hsub : Set.Ioo (0 : ℝ) (1 / 3) ⊆ finitenessSet J ∩ Set.Ioo 0 1 := fun t ht ↦ by
      have hnot : t ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3) := fun h ↦ by linarith [ht.2, h.1]
      exact ⟨⟨⟨ht.1.le, by linarith [ht.2]⟩,
        by simp only [J, hnot, ↓reduceIte]; exact WithBot.zero_ne_bot⟩, ht.1, by linarith [ht.2]⟩
    rw [((infinite_Ioo_of_lt (by norm_num : (0 : ℝ) < 1 / 3)).mono hsub).encard_eq]
    exact ENat.natCast_lt_top 1
  refine ⟨isSingularKernel_logKernel, hJ, husc.upperSemicontinuousOn _, ?_, ?_⟩
  · rw [hsing, isOpen_Ioo.interior_eq]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  · rw [regularitySet_one_eq_openSimplex_iff isSingularKernel_logKernel hJ hr, hsing]
    exact ⟨fun h0 ↦ by have h := (relInteriorUnit_subset _ h0).1; norm_num at h,
      fun h1 ↦ by have h := (relInteriorUnit_subset _ h1).1; norm_num at h⟩

section ContinuityAndEnvelope

variable {n : ℕ} {K J : ℝ → WithBot ℝ} {r y w : Fin n → ℝ}

private lemma bddAbove_minIntervalMax_closedSimplex (hK : IsKernelFunction K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    BddAbove (minIntervalMax K J r '' closedSimplex n) := by
  rcases exists_uniform_upper_bound_sumOfTranslates hK hJ hr with ⟨M, hM⟩
  refine ⟨(M : WithBot ℝ), ?_⟩; rintro _ ⟨y, hy, rfl⟩
  refine (minIntervalMax_le_maxIntervalMax K J r y).trans ?_; rw [maxIntervalMax_def]
  exact Finset.sup'_le _ _ fun j _ ↦ intervalMax_le fun t ht ↦
    hM y hy t (nodeInterval_subset_Icc hy j ht)

/-- Maximin identity $m(Y) = m(S_n)$ for any kernel function $K$. -/
theorem maximinVal_regularitySet_eq_openSimplex (hK : IsKernelFunction K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    maximinVal K J r (regularitySet K J r) = maximinVal K J r (openSimplex n) := by
  have hsub : regularitySet K J r ⊆ openSimplex n := fun _ h ↦ h.1
  have hbddS := (bddAbove_minIntervalMax_closedSimplex hK hJ hr).mono
    (Set.image_mono (openSimplex_subset_closedSimplex n))
  refine le_antisymm (csSup_le_csSup hbddS ((nonempty_regularitySet hK hJ hr).image _)
    (Set.image_mono hsub)) (csSup_le' ?_)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyY : y ∈ regularitySet K J r
  · exact le_csSup (hbddS.mono (Set.image_mono hsub)) (Set.mem_image_of_mem _ hyY)
  · have hex : ∃ j : Fin (n + 1), intervalMax K J r y j = ⊥ := by
      by_contra hnone; push Not at hnone; exact hyY (mem_regularitySet_iff.mpr ⟨hy, hnone⟩)
    rcases hex with ⟨j, hj⟩
    rw [le_bot_iff.mp ((minIntervalMax_le_intervalMax K J r y j).trans_eq hj)]; exact bot_le

/-- Maximin identity $m(S_n) = m(\overline{S}_n)$ for any singular kernel $K$. -/
theorem maximinVal_openSimplex_eq_closedSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    maximinVal K J r (openSimplex n) = maximinVal K J r (closedSimplex n) := by
  have hbddC := bddAbove_minIntervalMax_closedSimplex hK.toIsKernelFunction hJ hr
  have hbddS := hbddC.mono (Set.image_mono (openSimplex_subset_closedSimplex n))
  refine le_antisymm (csSup_le_csSup hbddC ((nonempty_openSimplex n).image _)
    (Set.image_mono (openSimplex_subset_closedSimplex n))) (csSup_le' ?_)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyS : y ∈ openSimplex n
  · exact le_csSup hbddS (Set.mem_image_of_mem _ hyS)
  · rw [hK.minIntervalMax_eq_bot_of_mem_degenerateSimplex J r
      (mem_degenerateSimplex_iff.mpr ⟨hy, hyS⟩)]; exact bot_le

/-! ### 4. Continuity of Interval Maxima and Equioscillation API -/

private lemma eventually_mem_nodeInterval_of_ne_nodes (hy : y ∈ closedSimplex n) {j : Fin (n + 1)}
    {t₀ : ℝ} (ht₀ : t₀ ∈ nodeInterval y j) (hne : ∀ i : Fin n, t₀ ≠ y i) :
    ∀ᶠ z in 𝓝 y, t₀ ∈ nodeInterval z j := by
  have ht₀Icc := nodeInterval_subset_Icc hy j ht₀
  obtain ⟨htl, htr⟩ := mem_nodeInterval_iff.mp ht₀
  have hleft : ∀ᶠ z in 𝓝 y, extNode z j.castSucc ≤ t₀ := by
    by_cases hj0 : j = 0
    · exact Eventually.of_forall fun z ↦ by simpa [hj0] using ht₀Icc.1
    · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      have hlt := lt_of_le_of_ne (by simpa [extNode_succ_castSucc] using htl) (Ne.symm (hne i))
      filter_upwards [(isOpen_lt (continuous_apply i) continuous_const).mem_nhds hlt] with z hz
      exact (extNode_succ_castSucc z i).symm ▸ le_of_lt hz
  have hright : ∀ᶠ z in 𝓝 y, t₀ ≤ extNode z j.succ := by
    by_cases hjl : j = Fin.last n
    · exact Eventually.of_forall fun z ↦ by simpa [hjl, Fin.succ_last] using ht₀Icc.2
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
      have hlt := lt_of_le_of_ne (by simpa [extNode_castSucc_succ] using htr) (hne i)
      filter_upwards [(isOpen_lt continuous_const (continuous_apply i)).mem_nhds hlt] with z hz
      exact (extNode_castSucc_succ z i).symm ▸ le_of_lt hz
  filter_upwards [hleft, hright] with z hzl hzr using mem_nodeInterval_iff.mpr ⟨hzl, hzr⟩

private lemma exists_open_inter_Icc_subset_nodeInterval (y : Fin n → ℝ) (j : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ nodeInterval y j) (hne : ∀ i : Fin n, t ≠ y i) :
    ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ∩ Set.Icc (0 : ℝ) 1 ⊆ nodeInterval y j := by
  obtain ⟨ht1, ht2⟩ := mem_nodeInterval_iff.mp ht
  refine ⟨(if j = 0 then Set.univ else Set.Ioi (extNode y j.castSucc)) ∩
    (if j = Fin.last n then Set.univ else Set.Iio (extNode y j.succ)),
    IsOpen.inter (by split_ifs <;> [exact isOpen_univ; exact isOpen_Ioi])
      (by split_ifs <;> [exact isOpen_univ; exact isOpen_Iio]), ⟨?_, ?_⟩, ?_⟩
  · split_ifs with hj0; · trivial
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    exact lt_of_le_of_ne ht1 fun h ↦ hne i (h.symm.trans (extNode_succ_castSucc y i))
  · split_ifs with hjl; · trivial
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
    exact lt_of_le_of_ne ht2 fun h ↦ hne i (h.trans (extNode_castSucc_succ y i))
  · rintro s ⟨⟨hs1, hs2⟩, hsIcc⟩; refine mem_nodeInterval_iff.mpr ⟨?_, ?_⟩
    · by_cases hj0 : j = 0; · subst hj0; simpa using hsIcc.1
      simp only [hj0, ↓reduceIte, Set.mem_Ioi] at hs1; exact hs1.le
    · by_cases hjl : j = Fin.last n; · subst hjl; simpa [Fin.succ_last] using hsIcc.2
      simp only [hjl, ↓reduceIte, Set.mem_Iio] at hs2; exact hs2.le

private lemma exists_open_prod_of_mem_nhdsWithin {t : ℝ} {W : Set ((Fin n → ℝ) × ℝ)}
    (hW : W ∈ 𝓝[closedSimplex n ×ˢ Set.Icc (0 : ℝ) 1] (y, t)) :
    ∃ (U : Set (Fin n → ℝ)) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∀ z ∈ U ∩ closedSimplex n, ∀ s ∈ V ∩ Set.Icc (0 : ℝ) 1, (z, s) ∈ W := by
  obtain ⟨O, hO_open, hpO, hOW⟩ := mem_nhdsWithin.mp hW
  obtain ⟨U, V, hU, hV, hyU, htV, hUV⟩ := isOpen_prod_iff.mp hO_open y t hpO
  exact ⟨U, V, hU, hV, hyU, htV, fun z hz s hs ↦ hOW ⟨hUV ⟨hz.1, hs.1⟩, hz.2, hs.2⟩⟩

private lemma local_upper_bound_notMem_nodeInterval {j : Fin (n + 1)} {t B' : ℝ}
    (ht_not : t ∉ nodeInterval y j) :
    ∃ (U : Set (Fin n → ℝ)) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∀ z ∈ U ∩ closedSimplex n, ∀ s ∈ V ∩ nodeInterval z j,
        sumOfTranslates K J r z s ≤ (B' : WithBot ℝ) := by
  rcases (not_and_or.mp (mt mem_nodeInterval_iff.mpr ht_not)).imp not_le.mp not_le.mp with h | h
  · let mid := (t + extNode y j.castSucc) / 2
    exact ⟨{z | mid < extNode z j.castSucc}, Set.Iio mid,
      isOpen_lt continuous_const (continuous_extNode j.castSucc), isOpen_Iio,
      show mid < extNode y j.castSucc by dsimp [mid]; linarith,
      show t < mid by dsimp [mid]; linarith, fun _ hz _ hs ↦ False.elim (by
        linarith [(mem_nodeInterval_iff.mp hs.2).1, show mid < extNode _ j.castSucc from hz.1,
          show _ < mid from hs.1])⟩
  · let mid := (extNode y j.succ + t) / 2
    exact ⟨{z | extNode z j.succ < mid}, Set.Ioi mid,
      isOpen_lt (continuous_extNode j.succ) continuous_const, isOpen_Ioi,
      show extNode y j.succ < mid by dsimp [mid]; linarith,
      show mid < t by dsimp [mid]; linarith, fun _ hz _ hs ↦ False.elim (by
        linarith [(mem_nodeInterval_iff.mp hs.2).2, show extNode _ j.succ < mid from hz.1,
          show mid < _ from hs.1])⟩

private lemma local_upper_bound_kernel_eq_bot (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) {t B' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {i₀ : Fin n} (hbot : K (t - y i₀) = ⊥) :
    ∃ (U : Set (Fin n → ℝ)) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∀ z ∈ U ∩ closedSimplex n, ∀ s ∈ V ∩ nodeInterval z j,
        sumOfTranslates K J r z s ≤ (B' : WithBot ℝ) := by
  rcases hK.exists_upper_bound with ⟨MK, hMK⟩; rcases hJ.exists_upper_bound with ⟨MJ, hMJ⟩
  let Crest : ℝ := MJ + ∑ i ∈ Finset.univ.erase i₀, r i * MK
  let g : (Fin n → ℝ) × ℝ → WithBot ℝ := fun p ↦ posMulWithBot (r i₀) (K (p.2 - p.1 i₀))
  have hg_cont : ContinuousOn g (closedSimplex n ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuous_posMulWithBot (hr i₀)).comp_continuousOn (hK.continuousOn_Icc.comp
      (continuous_snd.sub ((continuous_apply i₀).comp continuous_fst)).continuousOn
      fun _ hp ↦ sub_mem_Icc_neg_one_one hp.1 hp.2 i₀)
  have hg_yt : g (y, t) < ((B' - Crest : ℝ) : WithBot ℝ) := by
    simp only [g, hbot, posMulWithBot_bot]; exact WithBot.bot_lt_coe _
  obtain ⟨U, V, hU, hV, hyU, htV, hUV⟩ := exists_open_prod_of_mem_nhdsWithin
    ((hg_cont (y, t) ⟨hy, ht⟩).preimage_mem_nhdsWithin (Iio_mem_nhds hg_yt))
  refine ⟨U, V, hU, hV, hyU, htV, fun z hz s hs ↦ ?_⟩
  have hsIcc := nodeInterval_subset_Icc hz.2 j hs.2
  have hrest : J s + ∑ i ∈ Finset.univ.erase i₀, posMulWithBot (r i) (K (s - z i)) ≤
      (Crest : WithBot ℝ) := by
    rw [WithBot.coe_add, ← coe_finset_sum_withBot]
    exact add_le_add (hMJ s hsIcc) (Finset.sum_le_sum fun i _ ↦ by
      simpa only [posMulWithBot_coe] using
        posMulWithBot_mono (hr i).le (hMK (s - z i) (sub_mem_Icc_neg_one_one hz.2 hsIcc i)))
  rw [sumOfTranslates_def, pureSumOfTranslates_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_left_comm]
  exact (add_le_add (le_of_lt (hUV z hz s ⟨hs.1, hsIcc⟩)) hrest).trans_eq
    (by rw [← WithBot.coe_add, sub_add_cancel])

private lemma local_upper_bound_regular_point (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) {t B' : ℝ}
    (htj : t ∈ nodeInterval y j) (hne_bot : ∀ i : Fin n, K (t - y i) ≠ ⊥)
    (hmB' : intervalMax K J r y j < (B' : WithBot ℝ)) :
    ∃ (U : Set (Fin n → ℝ)) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∀ z ∈ U ∩ closedSimplex n, ∀ s ∈ V ∩ nodeInterval z j,
        sumOfTranslates K J r z s ≤ (B' : WithBot ℝ) := by
  have htIcc := nodeInterval_subset_Icc hy j htj
  obtain ⟨V₁, hV₁_open, htV₁, hV₁_sub⟩ := exists_open_inter_Icc_subset_nodeInterval y j htj
    fun i heq ↦ hne_bot i (by rw [heq, sub_self, hK.zero_eq_bot])
  obtain ⟨ε, hε, hm_eps⟩ : ∃ ε > (0 : ℝ), intervalMax K J r y j + ↑ε ≤ (B' : WithBot ℝ) := by
    cases hm : intervalMax K J r y j with
    | bot => exact ⟨1, zero_lt_one, by simp⟩
    | coe m =>
      have hm_lt : m < B' := WithBot.coe_lt_coe.mp (hm ▸ hmB')
      exact ⟨(B' - m) / 2, by linarith, by rw [← WithBot.coe_add, WithBot.coe_le_coe]; linarith⟩
  have hp_ne : pureSumOfTranslates K r y t ≠ ⊥ := fun hb ↦
    (pureSumOfTranslates_eq_bot_iff.mp hb).elim fun i hi ↦ hne_bot i hi
  let F₀ : ℝ := realVal (pureSumOfTranslates K r y t)
  have hIoo_mem : Set.Ioo ((F₀ - ε / 2 : ℝ) : WithBot ℝ) ((F₀ + ε / 2 : ℝ) : WithBot ℝ) ∈
      𝓝 (pureSumOfTranslates K r y t) := by
    rw [← coe_realVal_of_ne_bot hp_ne]
    exact Ioo_mem_nhds (WithBot.coe_lt_coe.mpr (by linarith)) (WithBot.coe_lt_coe.mpr (by linarith))
  obtain ⟨U, V₂, hU, hV₂, hyU, htV₂, hUV₂⟩ := exists_open_prod_of_mem_nhdsWithin
    ((continuousOn_pureSumOfTranslates hK.toIsKernelFunction hr (y, t) ⟨hy, htIcc⟩
      ).preimage_mem_nhdsWithin hIoo_mem)
  refine ⟨U, V₁ ∩ V₂, hU, hV₁_open.inter hV₂, hyU, ⟨htV₁, htV₂⟩, fun z hz s hs ↦ ?_⟩
  have hsIcc := nodeInterval_subset_Icc hz.2 j hs.2
  have hp_le : pureSumOfTranslates K r z s ≤ pureSumOfTranslates K r y s + (ε : WithBot ℝ) :=
    (hUV₂ z hz s ⟨hs.1.2, hsIcc⟩).2.le.trans
      ((by rw [← WithBot.coe_add]; congr 1; ring :
        ((F₀ + ε / 2 : ℝ) : WithBot ℝ) = ((F₀ - ε / 2 : ℝ) : WithBot ℝ) + (ε : WithBot ℝ)).trans_le
        (add_le_add (hUV₂ y ⟨hyU, hy⟩ s ⟨hs.1.2, hsIcc⟩).1.le le_rfl))
  calc
    sumOfTranslates K J r z s
      ≤ J s + (pureSumOfTranslates K r y s + (ε : WithBot ℝ)) := add_le_add le_rfl hp_le
    _ = sumOfTranslates K J r y s + (ε : WithBot ℝ) := by rw [← add_assoc, ← sumOfTranslates_def]
    _ ≤ intervalMax K J r y j + (ε : WithBot ℝ) := add_le_add
        (le_intervalMax hK.toIsKernelFunction hJ (fun i ↦ (hr i).le) hy (hV₁_sub ⟨hs.1.1, hsIcc⟩))
        le_rfl
    _ ≤ (B' : WithBot ℝ) := hm_eps

/-- Continuity of each interval maximum $m_j : \overline{S}_n \to \underline{\mathbb{R}}$ in the
`WithBot ℝ` order topology for any singular kernel $K$ and arbitrary $n$-field function $J$. -/
theorem continuousOn_intervalMax (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (j : Fin (n + 1)) :
    ContinuousOn (fun y ↦ intervalMax K J r y j) (closedSimplex n) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  intro y hy; rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hnot_le := mt intervalMax_le (not_le.mpr ha); push Not at hnot_le
    obtain ⟨t₀, ht₀, hat₀⟩ := hnot_le
    have ht₀_ne : sumOfTranslates K J r y t₀ ≠ ⊥ := ne_bot_of_gt hat₀
    have hev_mem : ∀ᶠ z in 𝓝[closedSimplex n] y, t₀ ∈ nodeInterval z j :=
      nhdsWithin_le_nhds (eventually_mem_nodeInterval_of_ne_nodes hy ht₀ fun i heq ↦ ht₀_ne
        (sumOfTranslates_eq_bot_iff.mpr (Or.inr ⟨i, by rw [heq, sub_self, hK.zero_eq_bot]⟩)))
    have hcont_sum : ContinuousWithinAt (fun z ↦ sumOfTranslates K J r z t₀)
        (closedSimplex n) y :=
      (continuousWithinAt_const.add (continuousOn_pureSumOfTranslates_fst hK.toIsKernelFunction
        hr (nodeInterval_subset_Icc hy j ht₀) y hy)).congr
        (fun z _ ↦ (sumOfTranslates_def K J r z t₀).symm)
        (sumOfTranslates_def K J r y t₀).symm
    filter_upwards [self_mem_nhdsWithin, hev_mem,
      hcont_sum.eventually (Ioi_mem_nhds hat₀)] with z hz ht₀z haz
    exact haz.trans_le (le_intervalMax hK.toIsKernelFunction hJ hr0 hz ht₀z)
  · cases b with
    | bot => exact absurd hb not_lt_bot
    | coe B =>
      obtain ⟨B', hmB', hB'B⟩ :
          ∃ B' : ℝ, intervalMax K J r y j < (B' : WithBot ℝ) ∧ B' < B := by
        cases hm : intervalMax K J r y j with
        | bot => exact ⟨B - 1, WithBot.bot_lt_coe _, by linarith⟩
        | coe m =>
          have hmB : m < B := WithBot.coe_lt_coe.mp (hm ▸ hb)
          exact ⟨(m + B) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
      have hloc : ∀ x : Set.Icc (0 : ℝ) 1,
          ∃ (U : Set (Fin n → ℝ)) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ x.1 ∈ V ∧
            ∀ z ∈ U ∩ closedSimplex n, ∀ s ∈ V ∩ nodeInterval z j,
              sumOfTranslates K J r z s ≤ (B' : WithBot ℝ) := fun x ↦ by
        by_cases hxj : x.1 ∈ nodeInterval y j
        · by_cases hbot : ∃ i₀ : Fin n, K (x.1 - y i₀) = ⊥
          · exact let ⟨i₀, hi₀⟩ := hbot
              local_upper_bound_kernel_eq_bot hK.toIsKernelFunction hJ hr hy j x.2 hi₀
          · push Not at hbot; exact local_upper_bound_regular_point hK hJ hr hy j hxj hbot hmB'
        · exact local_upper_bound_notMem_nodeInterval hxj
      choose U V hU_open hV_open hyU hxV hUV_le using hloc
      obtain ⟨F, hcover⟩ := isCompact_Icc.elim_finite_subcover
        (fun x : Set.Icc (0 : ℝ) 1 ↦ V x) hV_open
        fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxV ⟨t, ht⟩⟩
      have hU_nhds : (⋂ x ∈ F, U x) ∈ 𝓝 y :=
        (isOpen_biInter_finset fun x _ ↦ hU_open x).mem_nhds
          (Set.mem_iInter₂.mpr fun x _ ↦ hyU x)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU_nhds] with z hz hzU
      refine (intervalMax_le fun s hs ↦ ?_).trans_lt (WithBot.coe_lt_coe.mpr hB'B)
      obtain ⟨x, hxF, hsVx⟩ := Set.mem_iUnion₂.mp (hcover (nodeInterval_subset_Icc hz j hs))
      exact hUV_le x z ⟨Set.mem_iInter₂.mp hzU x hxF, hz⟩ s ⟨hsVx, hs⟩

/-- Continuity of $\mathbf{m} : \overline{S}_n \to \underline{\mathbb{R}}^{n+1}$ on
$\overline{S}_n$. -/
theorem continuousOn_intervalMaxVec (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : ContinuousOn (intervalMaxVec K J r) (closedSimplex n) :=
  continuousOn_pi.mpr fun j ↦ continuousOn_intervalMax hK hJ hr j

private lemma continuousOn_finset_sup'_withBot {α ι : Type*} [TopologicalSpace α] {A : Set α}
    (s : Finset ι) (hs : s.Nonempty) {g : ι → α → WithBot ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) A) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ g i x)) A ∧
      ContinuousOn (fun x ↦ s.inf' hs (fun i ↦ g i x)) A := by
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨by simpa using hg a (Finset.mem_cons_self a ∅),
        by simpa using hg a (Finset.mem_cons_self a ∅)⟩
    · obtain ⟨ih1, ih2⟩ := ih ht fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
      have ha_cont := hg a (Finset.mem_cons_self a t)
      exact ⟨(ha_cont.sup ih1).congr fun x _ ↦ Finset.sup'_cons ht (fun i ↦ g i x),
        (ha_cont.inf ih2).congr fun x _ ↦ Finset.inf'_cons ht (fun i ↦ g i x)⟩

/-- Continuity of $\overline{m} : \overline{S}_n \to \underline{\mathbb{R}}$ for singular $K$. -/
theorem continuousOn_maxIntervalMax (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : ContinuousOn (maxIntervalMax K J r) (closedSimplex n) :=
  ((continuousOn_finset_sup'_withBot Finset.univ Finset.univ_nonempty
    fun j _ ↦ continuousOn_intervalMax hK hJ hr j).1).congr fun y _ ↦ maxIntervalMax_def K J r y

/-- Continuity of $\underline{m} : \overline{S}_n \to \underline{\mathbb{R}}$ for singular $K$. -/
theorem continuousOn_minIntervalMax (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : ContinuousOn (minIntervalMax K J r) (closedSimplex n) :=
  ((continuousOn_finset_sup'_withBot Finset.univ Finset.univ_nonempty
    fun j _ ↦ continuousOn_intervalMax hK hJ hr j).2).congr fun y _ ↦ minIntervalMax_def K J r y

/-- Real-valued continuity of $\overline{m} : \overline{S}_n \to \mathbb{R}$ for singular $K$. -/
theorem continuousOn_maxIntervalMaxReal (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : ContinuousOn (maxIntervalMaxReal K J r) (closedSimplex n) := fun y hy ↦
  (WithBot.tendsto_unbotD 0 (maxIntervalMax_ne_bot hK.toIsKernelFunction hJ
    (fun i ↦ (hr i).le) hy)).comp (continuousOn_maxIntervalMax hK hJ hr y hy)

/-- Continuity of the difference map $\Phi : Y \to \mathbb{R}^n$ for singular kernels. -/
theorem continuousOn_diffMap (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : ContinuousOn (diffMap K J r) (regularitySet K J r) := by
  have hsub : regularitySet K J r ⊆ closedSimplex n :=
    fun _ h ↦ openSimplex_subset_closedSimplex n h.1
  have hreal : ∀ j : Fin (n + 1),
      ContinuousOn (fun y ↦ realVal (intervalMax K J r y j)) (regularitySet K J r) :=
    fun j y hy ↦ (WithBot.tendsto_unbotD 0 ((mem_regularitySet_iff.mp hy).2 j)).comp
      ((continuousOn_intervalMax hK hJ hr j).mono hsub y hy)
  exact continuousOn_pi.mpr fun k ↦
    ((hreal k.succ).sub (hreal k.castSucc)).congr fun y _ ↦ diffMap_apply K J r y k

/-- Existence of a minimax node system $\mathbf{w} \in \overline{S}_n$ attaining
$M(\overline{S}_n)$ for singular kernels. -/
theorem exists_isMinOn_maxIntervalMax_closedSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    ∃ w ∈ closedSimplex n, IsMinOn (maxIntervalMax K J r) (closedSimplex n) w ∧
      maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  obtain ⟨w, hw, hminR⟩ := (isCompact_closedSimplex n).exists_isMinOn
    (nonempty_closedSimplex n) (continuousOn_maxIntervalMaxReal hK hJ hr)
  have hmin : IsMinOn (maxIntervalMax K J r) (closedSimplex n) w := fun y hy ↦ by
    change maxIntervalMax K J r w ≤ maxIntervalMax K J r y
    rw [← coe_maxIntervalMaxReal hK.toIsKernelFunction hJ hr0 hw,
      ← coe_maxIntervalMaxReal hK.toIsKernelFunction hJ hr0 hy, WithBot.coe_le_coe]
    exact hminR hy
  refine ⟨w, hw, hmin, le_antisymm (le_csInf ((nonempty_closedSimplex n).image _) ?_)
    (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hw))⟩
  rintro _ ⟨y, hy, rfl⟩; exact hmin hy

/-- Existence of a maximin node system $\mathbf{y} \in \overline{S}_n$ attaining
$m(\overline{S}_n)$ for singular kernels. -/
theorem exists_isMaxOn_minIntervalMax_closedSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    ∃ y ∈ closedSimplex n, IsMaxOn (minIntervalMax K J r) (closedSimplex n) y ∧
      minIntervalMax K J r y = maximinVal K J r (closedSimplex n) := by
  obtain ⟨y, hy, hmax⟩ :=
    (continuousOn_minIntervalMax hK hJ hr).upperSemicontinuousOn.exists_isMaxOn
      (nonempty_closedSimplex n) (isCompact_closedSimplex n)
  refine ⟨y, hy, hmax, le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩ (Set.mem_image_of_mem _ hy)) ?_⟩
  rw [maximinVal_def]; exact csSup_le' (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz)

/-- Minimax identity $M(S_n) = M(\overline{S}_n)$ for singular kernels and arbitrary $n$-fields. -/
theorem minimaxVal_openSimplex_eq_closedSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    minimaxVal K J r (openSimplex n) = minimaxVal K J r (closedSimplex n) := by
  refine le_antisymm (le_csInf ((nonempty_closedSimplex n).image _) ?_)
    (le_csInf ((nonempty_openSimplex n).image _) ?_)
  · rintro _ ⟨y, hy, rfl⟩
    have hne : (𝓝[openSimplex n] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_openSimplex_eq_closedSimplex n ▸ hy)
    refine ge_of_tendsto ((continuousOn_maxIntervalMax hK hJ hr y hy).mono
      (openSimplex_subset_closedSimplex n)) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact csInf_le (OrderBot.bddBelow _)
      (Set.mem_image_of_mem _ (openSimplex_subset_closedSimplex n hz))

/-- Whenever a minimax point on $\overline{S}_n$ lies in $Y$, $M(Y) = M(S_n)$. -/
theorem minimaxVal_regularitySet_eq_openSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i)
    (hex : ∃ w ∈ regularitySet K J r,
      maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n)) :
    minimaxVal K J r (regularitySet K J r) = minimaxVal K J r (openSimplex n) := by
  rcases hex with ⟨w, hwY, hw_eq⟩; rw [minimaxVal_openSimplex_eq_closedSimplex hK hJ hr]
  refine le_antisymm (hw_eq ▸ csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hwY))
    (le_csInf ⟨maxIntervalMax K J r w, Set.mem_image_of_mem _ hwY⟩ ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact csInf_le (OrderBot.bddBelow _)
    (Set.mem_image_of_mem _ (openSimplex_subset_closedSimplex n hz.1))

/-- Equioscillation is equivalent to every interval maximum equaling $\overline{m}(\mathbf{w})$. -/
theorem isEquioscillationPoint_iff_eq_maxIntervalMax :
    IsEquioscillationPoint K J r w ↔
      ∀ j : Fin (n + 1), intervalMax K J r w j = maxIntervalMax K J r w := by
  rw [isEquioscillationPoint_def]
  refine ⟨fun h j ↦ le_antisymm (intervalMax_le_maxIntervalMax K J r w j) ?_,
    fun h i j ↦ (h i).trans (h j).symm⟩
  rw [maxIntervalMax_def]; exact Finset.sup'_le _ _ fun i _ ↦ (h i j).le

/-- Equioscillation is equivalent to every interval maximum equaling $\underline{m}(\mathbf{w})$. -/
theorem isEquioscillationPoint_iff_eq_minIntervalMax :
    IsEquioscillationPoint K J r w ↔
      ∀ j : Fin (n + 1), intervalMax K J r w j = minIntervalMax K J r w := by
  rw [isEquioscillationPoint_def]
  refine ⟨fun h j ↦ le_antisymm ?_ (minIntervalMax_le_intervalMax K J r w j),
    fun h i j ↦ (h i).trans (h j).symm⟩
  rw [minIntervalMax_def]; exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (h j i).le

/-- Equioscillation is equivalent to $\underline{m}(\mathbf{w}) = \overline{m}(\mathbf{w})$. -/
theorem isEquioscillationPoint_iff_min_eq_max :
    IsEquioscillationPoint K J r w ↔ minIntervalMax K J r w = maxIntervalMax K J r w := by
  refine ⟨fun h ↦ ?_, fun heq ↦ isEquioscillationPoint_iff_eq_maxIntervalMax.mpr fun j ↦ ?_⟩
  · rw [← isEquioscillationPoint_iff_eq_minIntervalMax.mp h 0,
      isEquioscillationPoint_iff_eq_maxIntervalMax.mp h 0]
  · exact le_antisymm (intervalMax_le_maxIntervalMax K J r w j)
      (heq ▸ minIntervalMax_le_intervalMax K J r w j)

/-- For a singular kernel, every equioscillation point in $\overline{S}_n$ belongs to $Y$. -/
theorem mem_regularitySet_of_isEquioscillationPoint (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) (hw : w ∈ closedSimplex n)
    (heq : IsEquioscillationPoint K J r w) : w ∈ regularitySet K J r := by
  have hne : ∀ j : Fin (n + 1), intervalMax K J r w j ≠ ⊥ := fun j ↦
    isEquioscillationPoint_iff_eq_maxIntervalMax.mp heq j ▸
      maxIntervalMax_ne_bot hK.toIsKernelFunction hJ hr hw
  refine mem_regularitySet_iff.mpr ⟨?_, hne⟩; by_contra hnot
  obtain ⟨j, hj⟩ := hK.exists_intervalMax_eq_bot_of_mem_degenerateSimplex J r
    (mem_degenerateSimplex_iff.mpr ⟨hw, hnot⟩)
  exact hne j hj

private lemma fin_const_shift_of_succ_sub_eq (u v : Fin (n + 1) → ℝ)
    (h : ∀ k : Fin n, u k.succ - u k.castSucc = v k.succ - v k.castSucc) :
    ∀ j : Fin (n + 1), u j = v j + (u 0 - v 0) :=
  Fin.induction (by ring) fun k _ ↦ by linarith [h k]

/-- On $Y$, $\Phi(\mathbf{w}) = 0$ iff $\mathbf{w}$ is an equioscillation point. -/
theorem diffMap_eq_zero_iff (hw : w ∈ regularitySet K J r) :
    diffMap K J r w = 0 ↔ IsEquioscillationPoint K J r w := by
  have hne := (mem_regularitySet_iff.mp hw).2
  refine ⟨fun h0 ↦ (isEquioscillationPoint_def K J r w).mpr fun i j ↦ ?_, fun heq ↦ ?_⟩
  · have hall := fin_const_shift_of_succ_sub_eq
      (fun m ↦ realVal (intervalMax K J r w m)) (fun _ ↦ 0) fun k ↦ by
        simpa [diffMap_apply] using congr_fun h0 k
    rw [← coe_realVal_of_ne_bot (hne i), ← coe_realVal_of_ne_bot (hne j), hall i, hall j]
  · ext k; rw [diffMap_apply, Pi.zero_apply,
      (isEquioscillationPoint_def K J r w).mp heq k.succ k.castSucc, sub_self]

/-- For singular $K$ and $\mathbf{w} \in \overline{S}_n$, equioscillation is equivalent to
$\mathbf{w} \in Y \wedge \Phi(\mathbf{w}) = 0$. -/
theorem mem_regularitySet_and_diffMap_eq_zero_iff (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) (hw : w ∈ closedSimplex n) :
    (w ∈ regularitySet K J r ∧ diffMap K J r w = 0) ↔ IsEquioscillationPoint K J r w :=
  ⟨fun ⟨hwY, h0⟩ ↦ (diffMap_eq_zero_iff hwY).mp h0, fun heq ↦
    let hwY := mem_regularitySet_of_isEquioscillationPoint hK hJ hr hw heq
    ⟨hwY, (diffMap_eq_zero_iff hwY).mpr heq⟩⟩

/-- Two regular node systems $\mathbf{x}, \mathbf{y} \in Y$ satisfy $\Phi(\mathbf{x}) =
\Phi(\mathbf{y})$ iff their interval maxima vectors differ by a uniform real constant shift. -/
theorem diffMap_eq_iff_exists_const_shift {x y : Fin n → ℝ} (hx : x ∈ regularitySet K J r)
    (hy : y ∈ regularitySet K J r) :
    diffMap K J r x = diffMap K J r y ↔
      ∃ c : ℝ, ∀ j : Fin (n + 1),
        intervalMax K J r x j = intervalMax K J r y j + (c : WithBot ℝ) := by
  have hnex := (mem_regularitySet_iff.mp hx).2; have hney := (mem_regularitySet_iff.mp hy).2
  refine ⟨fun heq ↦ ⟨realVal (intervalMax K J r x 0) - realVal (intervalMax K J r y 0),
    fun j ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hall := fin_const_shift_of_succ_sub_eq
      (fun m ↦ realVal (intervalMax K J r x m)) (fun m ↦ realVal (intervalMax K J r y m))
      fun k ↦ by simpa only [diffMap_apply] using congr_fun heq k
    rw [← coe_realVal_of_ne_bot (hnex j), ← coe_realVal_of_ne_bot (hney j),
      ← WithBot.coe_add, hall j]
  · have hreal : ∀ j : Fin (n + 1),
        realVal (intervalMax K J r x j) = realVal (intervalMax K J r y j) + c := fun j ↦ by
      have hj := hc j; rw [← coe_realVal_of_ne_bot (hney j), ← WithBot.coe_add] at hj
      rw [hj, realVal_coe]
    ext k; rw [diffMap_apply, diffMap_apply, hreal k.succ, hreal k.castSucc]; ring

end ContinuityAndEnvelope


end Papers.arxiv_2112_10169
end
