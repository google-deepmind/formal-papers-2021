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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2112_10169.SumOfTranslates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2112_10169.Equioscillation
import Papers.arxiv_2112_10169.Intertwining

/-!
# Weighted Bojanov–Chebyshev Polynomials and Interval Preliminaries

Interval simplices, real and complex generalized algebraic polynomials (GAPs), weighted uniform
supremum norms, restricted and unrestricted Bojanov–Chebyshev constants, endpoint-weighted
positivity counts, log-concavity, regular node systems, and the exponential-logarithmic bridge
comparing weighted GAP norms on $[a, b]$ with sum-of-translates interval maxima on $[0, 1]$ for
`arXiv:2112.10169v3`.

## Main declarations

- **Interval simplices & partition subintervals**:
  `Papers.arxiv_2112_10169.closedIntervalSimplex`,
  `Papers.arxiv_2112_10169.openIntervalSimplex`, `Papers.arxiv_2112_10169.extIntervalNode`,
  `Papers.arxiv_2112_10169.intervalNodeSubinterval`.
- **GAPs, weighted norms & Chebyshev constants**: `Papers.arxiv_2112_10169.genAlgPoly`,
  `Papers.arxiv_2112_10169.complexGenAlgPoly`, `Papers.arxiv_2112_10169.weightedSupNorm`,
  `Papers.arxiv_2112_10169.restrictedBojanovConst`,
  `Papers.arxiv_2112_10169.unrestrictedBojanovConst`,
  `Papers.arxiv_2112_10169.bddAbove_weightedSupNorm_image`,
  `Papers.arxiv_2112_10169.exists_isMaxOn_weightedSupNorm`,
  `Papers.arxiv_2112_10169.le_weightedSupNorm`,
  `Papers.arxiv_2112_10169.weightedSupNorm_nonneg`.
- **Weight conditions & regular node systems**: `Papers.arxiv_2112_10169.weightedPosCount`,
  `Papers.arxiv_2112_10169.IsLogConcaveWeightOn`,
  `Papers.arxiv_2112_10169.regularIntervalNodes`,
  `Papers.arxiv_2112_10169.two_mul_lt_weightedPosCount_iff_encard`.
- **Affine & exponential-logarithmic bridge (`[a, b] ↔ [0, 1]`)**:
  `Papers.arxiv_2112_10169.expWithBot`, `Papers.arxiv_2112_10169.weightField`,
  `Papers.arxiv_2112_10169.affineMapIcc`,
  `Papers.arxiv_2112_10169.toUnitNodes`, `Papers.arxiv_2112_10169.fromUnitNodes`,
  `Papers.arxiv_2112_10169.scaleFactor`,
  `Papers.arxiv_2112_10169.weightedSupNorm_subinterval_eq_scale_expWithBot`,
  `Papers.arxiv_2112_10169.weightedSupNorm_Icc_eq_sup'_subintervals`,
  `Papers.arxiv_2112_10169.weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax`,
  `Papers.arxiv_2112_10169.inf'_weightedSupNorm_subinterval_eq_scale_expWithBot_minIntervalMax`,
  `Papers.arxiv_2112_10169.mem_regularIntervalNodes_iff_regularitySet`,
  `Papers.arxiv_2112_10169.weightedPointCount_finitenessSet_eq_weightedPosCount`,
  `Papers.arxiv_2112_10169.projIccRoots`, `Papers.arxiv_2112_10169.genAlgPoly_projIccRoots_le`,
  `Papers.arxiv_2112_10169.finset_prod_lt_prod_of_one_lt`,
  `Papers.arxiv_2112_10169.genAlgPoly_projIccRoots_lt`,
  `Papers.arxiv_2112_10169.unrestricted_le_restricted_of_nonempty`.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 1 (lines 169–256) and Section 6 (`\label{sec:applicationsI}`, lines 1346–1498).

## Formalization Notes

None in this foundational interval-bridge module; see
`Papers.arxiv_2112_10169.BojanovApplications` and `Papers.arxiv_2112_10169.UnionOfIntervals`
for the Section 6.1 display typo note and the Section 6.2 empty-index witness.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2112_10169

/-! ### 1. Ordered Interval Simplices and Partition Subintervals on `[a, b]` -/

/-- The closed ordered $n$-simplex on $[a, b]$:
$\{\mathbf{x} \in [a, b]^n : a \le x_0 \le \dots \le x_{n-1} \le b\}$. -/
def closedIntervalSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, a ≤ x i ∧ x i ≤ b) ∧ Monotone x}

theorem closedIntervalSimplex_def (n : ℕ) (a b : ℝ) :
    closedIntervalSimplex n a b = {x | (∀ i, a ≤ x i ∧ x i ≤ b) ∧ Monotone x} := by rfl

@[simp, grind =]
theorem mem_closedIntervalSimplex_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ closedIntervalSimplex n a b ↔ (∀ i, a ≤ x i ∧ x i ≤ b) ∧ Monotone x := by rfl

/-- Monotonicity of nodes in `closedIntervalSimplex`. -/
theorem closedIntervalSimplex.monotone {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ closedIntervalSimplex n a b) : Monotone x :=
  ((mem_closedIntervalSimplex_iff).mp hx).2

/-- Endpoint bounds for nodes in `closedIntervalSimplex`. -/
theorem closedIntervalSimplex.mem_Icc {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ closedIntervalSimplex n a b) (i : Fin n) : x i ∈ Set.Icc a b :=
  ((mem_closedIntervalSimplex_iff).mp hx).1 i

/-- The open ordered $n$-simplex on $(a, b)$:
$\{\mathbf{x} \in (a, b)^n : a < x_0 < \dots < x_{n-1} < b\}$. -/
def openIntervalSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, a < x i ∧ x i < b) ∧ StrictMono x}

theorem openIntervalSimplex_def (n : ℕ) (a b : ℝ) :
    openIntervalSimplex n a b = {x | (∀ i, a < x i ∧ x i < b) ∧ StrictMono x} := by rfl

@[simp, grind =]
theorem mem_openIntervalSimplex_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ openIntervalSimplex n a b ↔ (∀ i, a < x i ∧ x i < b) ∧ StrictMono x := by rfl

/-- Strict monotonicity of nodes in `openIntervalSimplex`. -/
theorem openIntervalSimplex.strictMono {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ openIntervalSimplex n a b) : StrictMono x :=
  ((mem_openIntervalSimplex_iff).mp hx).2

/-- Open-interval bounds for nodes in `openIntervalSimplex`. -/
theorem openIntervalSimplex.mem_Ioo {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ openIntervalSimplex n a b) (i : Fin n) : x i ∈ Set.Ioo a b :=
  ((mem_openIntervalSimplex_iff).mp hx).1 i

/-- Every open-simplex node tuple on $(a, b)$ belongs to the closed simplex on $[a, b]$. -/
theorem openIntervalSimplex_subset_closedIntervalSimplex (n : ℕ) (a b : ℝ) :
    openIntervalSimplex n a b ⊆ closedIntervalSimplex n a b :=
  fun _ hx ↦ ⟨fun i ↦ ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩, hx.2.monotone⟩

/-- Extended node tuple $(a, x_0, \dots, x_{n-1}, b)$ on $[a, b]$ indexed by `Fin (n + 2)`. -/
def extIntervalNode {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  Fin.cases a (Fin.lastCases b x) k

theorem extIntervalNode_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (k : Fin (n + 2)) :
    extIntervalNode a b x k = Fin.cases a (Fin.lastCases b x) k := by rfl

@[simp, grind =]
theorem extIntervalNode_zero {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    extIntervalNode a b x 0 = a := by
  simp [extIntervalNode_def]

@[simp, grind =]
theorem extIntervalNode_last {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    extIntervalNode a b x (Fin.last (n + 1)) = b := by
  rw [← Fin.succ_last, extIntervalNode_def, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extIntervalNode_castSucc_succ {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    extIntervalNode a b x i.castSucc.succ = x i := by
  rw [extIntervalNode_def, Fin.cases_succ, Fin.lastCases_castSucc]

/-- Evaluation of `extIntervalNode` at `i.succ.castSucc` agrees with `x i`. -/
theorem extIntervalNode_succ_castSucc {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    extIntervalNode a b x i.succ.castSucc = x i := by
  rw [← Fin.succ_castSucc, extIntervalNode_castSucc_succ]

/-- The $j$-th partition subinterval $[x_j, x_{j+1}]$ of $[a, b]$ induced by $\mathbf{x}$. -/
def intervalNodeSubinterval {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  Set.Icc (extIntervalNode a b x j.castSucc) (extIntervalNode a b x j.succ)

theorem intervalNodeSubinterval_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) :
    intervalNodeSubinterval a b x j =
      Set.Icc (extIntervalNode a b x j.castSucc) (extIntervalNode a b x j.succ) := by rfl

@[simp, grind =]
theorem mem_intervalNodeSubinterval_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {j : Fin (n + 1)}
    {t : ℝ} :
    t ∈ intervalNodeSubinterval a b x j ↔
      extIntervalNode a b x j.castSucc ≤ t ∧ t ≤ extIntervalNode a b x j.succ := by rfl

/-- Compactness of every partition subinterval `intervalNodeSubinterval a b x j`. -/
theorem isCompact_intervalNodeSubinterval {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) :
    IsCompact (intervalNodeSubinterval a b x j) := by
  rw [intervalNodeSubinterval_def]
  exact isCompact_Icc

/-! ### 2. Generalized Algebraic Polynomials, Weighted Norms, and Chebyshev Constants -/

/-- Monic real-root generalized algebraic polynomial (GAP)
$P(t) = \prod_{j=0}^{n-1} |t - x_j|^{r_j}$. -/
noncomputable def genAlgPoly {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ j : Fin n, |t - x j| ^ (r j)

theorem genAlgPoly_def {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) :
    genAlgPoly r x t = ∏ j : Fin n, |t - x j| ^ (r j) := by rfl

@[simp, grind =]
theorem genAlgPoly_apply {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) :
    genAlgPoly r x t = ∏ j : Fin n, |t - x j| ^ (r j) := by rfl

/-- Every real-root GAP takes nonnegative values everywhere on $\mathbb{R}$. -/
theorem genAlgPoly_nonneg {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) : 0 ≤ genAlgPoly r x t :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (t - x j)) (r j)

/-- For nonnegative exponents $r_j \ge 0$, `genAlgPoly r x` is continuous on $\mathbb{R}$. -/
theorem continuous_genAlgPoly {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 ≤ r j)
    (x : Fin n → ℝ) : Continuous (genAlgPoly r x) := by
  unfold genAlgPoly
  have hcont : ∀ j : Fin n, Continuous (fun t : ℝ ↦ |t - x j| ^ (r j)) := fun j ↦
    (Real.continuous_rpow_const (hr j)).comp (continuous_id.sub continuous_const).abs
  classical
  have : ∀ s : Finset (Fin n), Continuous (fun t : ℝ ↦ ∏ j ∈ s, |t - x j| ^ (r j)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hcont a).mul ih
  exact this Finset.univ

/-- Monic complex-root generalized algebraic polynomial
$P(t) = \prod_{j=0}^{n-1} \|(t : \mathbb{C}) - z_j\|^{r_j}$ evaluated at $t \in \mathbb{R}$. -/
noncomputable def complexGenAlgPoly {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  ∏ j : Fin n, ‖(t : ℂ) - z j‖ ^ (r j)

theorem complexGenAlgPoly_def {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    complexGenAlgPoly r z t = ∏ j : Fin n, ‖(t : ℂ) - z j‖ ^ (r j) := by rfl

@[simp, grind =]
theorem complexGenAlgPoly_apply {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    complexGenAlgPoly r z t = ∏ j : Fin n, ‖(t : ℂ) - z j‖ ^ (r j) := by rfl

/-- Every complex-root GAP takes nonnegative real values on $\mathbb{R}$. -/
theorem complexGenAlgPoly_nonneg {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    0 ≤ complexGenAlgPoly r z t :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (r j)

@[simp]
theorem complexGenAlgPoly_ofReal {n : ℕ} (r x : Fin n → ℝ) :
    complexGenAlgPoly r (fun j ↦ (x j : ℂ)) = genAlgPoly r x := by
  ext t
  simp only [complexGenAlgPoly_apply, genAlgPoly_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- For nonnegative exponents $r_j \ge 0$, `complexGenAlgPoly r z` is continuous on $\mathbb{R}$. -/
theorem continuous_complexGenAlgPoly {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 ≤ r j)
    (z : Fin n → ℂ) : Continuous (complexGenAlgPoly r z) := by
  unfold complexGenAlgPoly
  have hcont : ∀ j : Fin n, Continuous (fun t : ℝ ↦ ‖(t : ℂ) - z j‖ ^ (r j)) := fun j ↦
    (Real.continuous_rpow_const (hr j)).comp (Complex.continuous_ofReal.sub continuous_const).norm
  classical
  have : ∀ s : Finset (Fin n), Continuous (fun t : ℝ ↦ ∏ j ∈ s, ‖(t : ℂ) - z j‖ ^ (r j)) :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hcont a).mul ih
  exact this Finset.univ

/-- Weighted uniform supremum norm $\|f\|_{w, E} = \sup_{t \in E} |f(t)|\, w(t)$ on $E$. -/
noncomputable def weightedSupNorm (E : Set ℝ) (w f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t| * w t) '' E)

theorem weightedSupNorm_def (E : Set ℝ) (w f : ℝ → ℝ) :
    weightedSupNorm E w f = sSup ((fun t ↦ |f t| * w t) '' E) := by rfl

private lemma upperSemicontinuousOn_nonneg_mul {E : Set ℝ} {g w : ℝ → ℝ}
    (hg_cont : ContinuousOn g E) (hg_nonneg : ∀ t ∈ E, 0 ≤ g t)
    (hw_usc : UpperSemicontinuousOn w E) (hw_nonneg : ∀ t ∈ E, 0 ≤ w t) :
    UpperSemicontinuousOn (fun t ↦ g t * w t) E := by
  intro t₀ ht₀ c hc
  dsimp only at hc
  set ε : ℝ := c - g t₀ * w t₀
  have hε : 0 < ε := sub_pos.mpr hc
  have hg₀ : 0 ≤ g t₀ := hg_nonneg t₀ ht₀
  have hw₀ : 0 ≤ w t₀ := hw_nonneg t₀ ht₀
  set δ₁ : ℝ := ε / (2 * (g t₀ + 1))
  have hδ₁ : 0 < δ₁ := div_pos hε (by linarith)
  set δ₂ : ℝ := ε / (2 * (w t₀ + δ₁ + 1))
  have hδ₂ : 0 < δ₂ := div_pos hε (by linarith)
  have hev_w : ∀ᶠ t in 𝓝[E] t₀, w t < w t₀ + δ₁ := hw_usc t₀ ht₀ (w t₀ + δ₁) (by linarith)
  have hev_g : ∀ᶠ t in 𝓝[E] t₀, g t < g t₀ + δ₂ :=
    (hg_cont t₀ ht₀).eventually (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hev_w, hev_g] with t htE hwt hgt
  have hprod : g t * w t ≤ (g t₀ + δ₂) * (w t₀ + δ₁) :=
    mul_le_mul hgt.le hwt.le (hw_nonneg t htE) (by linarith)
  have h1 : g t₀ * δ₁ < ε / 2 := by
    have hlt : g t₀ < g t₀ + 1 := by linarith
    calc
      g t₀ * δ₁ < (g t₀ + 1) * (ε / (2 * (g t₀ + 1))) := mul_lt_mul_of_pos_right hlt hδ₁
      _ = ε / 2 := by field_simp
  have h2 : δ₂ * (w t₀ + δ₁) < ε / 2 := by
    have hlt : w t₀ + δ₁ < w t₀ + δ₁ + 1 := by linarith
    calc
      δ₂ * (w t₀ + δ₁) < (ε / (2 * (w t₀ + δ₁ + 1))) * (w t₀ + δ₁ + 1) :=
        mul_lt_mul_of_pos_left hlt hδ₂
      _ = ε / 2 := by field_simp
  linarith

/-- On a compact set $E$, if $f$ is continuous on $E$ and $w \ge 0$ is upper semicontinuous on $E$,
then $\{|f(t)|\, w(t) : t \in E\}$ is bounded above. -/
theorem bddAbove_weightedSupNorm_image {E : Set ℝ} {w f : ℝ → ℝ}
    (hE : IsCompact E) (hf : ContinuousOn f E) (hw_usc : UpperSemicontinuousOn w E)
    (hw_nonneg : ∀ t ∈ E, 0 ≤ w t) :
    BddAbove ((fun t ↦ |f t| * w t) '' E) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · have husc := upperSemicontinuousOn_nonneg_mul hf.abs (fun _ _ ↦ abs_nonneg _) hw_usc hw_nonneg
    obtain ⟨t₀, _, ht₀⟩ := husc.exists_isMaxOn hne hE
    exact ⟨|f t₀| * w t₀, by rintro _ ⟨t, ht, rfl⟩; exact ht₀ ht⟩

/-- On a nonempty compact set $E$, if $f$ is continuous on $E$ and $w \ge 0$ is upper
semicontinuous on $E$, then $t \mapsto |f(t)|\, w(t)$ attains `weightedSupNorm E w f` on $E$. -/
theorem exists_isMaxOn_weightedSupNorm {E : Set ℝ} {w f : ℝ → ℝ}
    (hE : IsCompact E) (hne : E.Nonempty) (hf : ContinuousOn f E)
    (hw_usc : UpperSemicontinuousOn w E) (hw_nonneg : ∀ t ∈ E, 0 ≤ w t) :
    ∃ t₀ ∈ E, IsMaxOn (fun t ↦ |f t| * w t) E t₀ ∧ |f t₀| * w t₀ = weightedSupNorm E w f := by
  have husc := upperSemicontinuousOn_nonneg_mul hf.abs (fun _ _ ↦ abs_nonneg _) hw_usc hw_nonneg
  obtain ⟨t₀, ht₀, hmax⟩ := husc.exists_isMaxOn hne hE
  refine ⟨t₀, ht₀, hmax, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨|f t₀| * w t₀, by rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩
      (Set.mem_image_of_mem _ ht₀)
  · exact csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)

/-- Pointwise evaluation bound $|f(t)|\, w(t) \le \|f\|_{w, E}$ when the weighted image is bounded
above. -/
theorem le_weightedSupNorm {E : Set ℝ} {w f : ℝ → ℝ} {t : ℝ} (ht : t ∈ E)
    (hbdd : BddAbove ((fun s ↦ |f s| * w s) '' E)) :
    |f t| * w t ≤ weightedSupNorm E w f :=
  le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Nonnegativity of `weightedSupNorm E w f` when $E$ is nonempty and $w \ge 0$ on $E$. -/
theorem weightedSupNorm_nonneg {E : Set ℝ} {w f : ℝ → ℝ} (hne : E.Nonempty)
    (hw_nonneg : ∀ t ∈ E, 0 ≤ w t) : 0 ≤ weightedSupNorm E w f := by
  by_cases hbdd : BddAbove ((fun s ↦ |f s| * w s) '' E)
  · obtain ⟨t₀, ht₀⟩ := hne
    exact (mul_nonneg (abs_nonneg (f t₀)) (hw_nonneg t₀ ht₀)).trans (le_weightedSupNorm ht₀ hbdd)
  · rw [weightedSupNorm_def, Real.sSup_of_not_bddAbove hbdd]

/-- Restricted Bojanov–Chebyshev constant
$R_{\mathbf{r}}^w(E) = \inf \{\|Q\|_{w, E} : Q = \prod_j |\cdot - x_j|^{r_j},\;
x_j \in E,\; x_0 \le \dots \le x_{n-1}\}$. -/
noncomputable def restrictedBojanovConst {n : ℕ} (r : Fin n → ℝ) (w : ℝ → ℝ) (E : Set ℝ) : ℝ :=
  sInf ((fun x ↦ weightedSupNorm E w (genAlgPoly r x)) ''
    {x : Fin n → ℝ | (∀ j, x j ∈ E) ∧ Monotone x})

theorem restrictedBojanovConst_def {n : ℕ} (r : Fin n → ℝ) (w : ℝ → ℝ) (E : Set ℝ) :
    restrictedBojanovConst r w E =
      sInf ((fun x ↦ weightedSupNorm E w (genAlgPoly r x)) ''
        {x : Fin n → ℝ | (∀ j, x j ∈ E) ∧ Monotone x}) := by rfl

/-- On a closed interval $[a, b]$, the restricted root domain coincides with
`closedIntervalSimplex n a b`. -/
theorem restrictedBojanovConst_Icc_eq {n : ℕ} (r : Fin n → ℝ) (w : ℝ → ℝ) (a b : ℝ) :
    restrictedBojanovConst r w (Set.Icc a b) =
      sInf ((fun x ↦ weightedSupNorm (Set.Icc a b) w (genAlgPoly r x)) ''
        closedIntervalSimplex n a b) := by rfl

/-- Unrestricted Bojanov–Chebyshev constant
$C_{\mathbf{r}}^w(E) = \inf \{\|Q\|_{w, E} : Q(t) = \prod_j \|t - z_j\|^{r_j},\;
\mathrm{Re}(z_0) \le \dots \le \mathrm{Re}(z_{n-1})\}$. -/
noncomputable def unrestrictedBojanovConst {n : ℕ} (r : Fin n → ℝ) (w : ℝ → ℝ) (E : Set ℝ) : ℝ :=
  sInf ((fun z ↦ weightedSupNorm E w (complexGenAlgPoly r z)) ''
    {z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)})

theorem unrestrictedBojanovConst_def {n : ℕ} (r : Fin n → ℝ) (w : ℝ → ℝ) (E : Set ℝ) :
    unrestrictedBojanovConst r w E =
      sInf ((fun z ↦ weightedSupNorm E w (complexGenAlgPoly r z)) ''
        {z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)}) := by rfl

/-- Twice the endpoint-weighted positivity count of $w$ on $[a, b]$ in $\mathbb{N}_\infty$,
assigning weight $1$ (representing $1/2$) to each endpoint $a, b$ where $w > 0$ and weight $2$
(representing $1$) to each interior point of $(a, b)$ where $w > 0$. -/
noncomputable def weightedPosCount (a b : ℝ) (w : ℝ → ℝ) : ℕ∞ :=
  (if 0 < w a then 1 else 0) + (if 0 < w b then 1 else 0) +
    2 * Set.encard {t ∈ Set.Ioo a b | 0 < w t}

theorem weightedPosCount_def (a b : ℝ) (w : ℝ → ℝ) :
    weightedPosCount a b w =
      (if 0 < w a then 1 else 0) + (if 0 < w b then 1 else 0) +
        2 * Set.encard {t ∈ Set.Ioo a b | 0 < w t} := by rfl

/-- Log-concavity of a nonnegative weight $w$ on $[a, b]$:
$w(u)^p w(v)^q \le w(p u + q v)$ for all $u, v \in [a, b]$ and $p, q \ge 0$ with $p + q = 1$. -/
def IsLogConcaveWeightOn (a b : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, ∀ p q : ℝ,
    0 ≤ p → 0 ≤ q → p + q = 1 → (w u) ^ p * (w v) ^ q ≤ w (p * u + q * v)

theorem isLogConcaveWeightOn_def (a b : ℝ) (w : ℝ → ℝ) :
    IsLogConcaveWeightOn a b w ↔
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, ∀ p q : ℝ,
        0 ≤ p → 0 ≤ q → p + q = 1 → (w u) ^ p * (w v) ^ q ≤ w (p * u + q * v) := by rfl

/-- Pointwise evaluation of `IsLogConcaveWeightOn`. -/
theorem IsLogConcaveWeightOn.ineq {a b : ℝ} {w : ℝ → ℝ} (hw : IsLogConcaveWeightOn a b w)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q = 1) : (w u) ^ p * (w v) ^ q ≤ w (p * u + q * v) :=
  ((isLogConcaveWeightOn_def a b w).mp hw) u hu v hv p q hp hq hpq

/-- Admissible regular interval node systems on $[a, b]$: node tuples in
`openIntervalSimplex n a b` on each of whose $n + 1$ partition subintervals the weighted GAP norm
is strictly positive. -/
def regularIntervalNodes {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) (w : ℝ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ openIntervalSimplex n a b |
    ∀ j : Fin (n + 1), 0 < weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x)}

theorem regularIntervalNodes_def {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) (w : ℝ → ℝ) :
    regularIntervalNodes a b r w =
      {x ∈ openIntervalSimplex n a b |
        ∀ j : Fin (n + 1),
          0 < weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x)} := by rfl

@[simp, grind =]
theorem mem_regularIntervalNodes_iff {n : ℕ} {a b : ℝ} {r : Fin n → ℝ} {w : ℝ → ℝ}
    {x : Fin n → ℝ} :
    x ∈ regularIntervalNodes a b r w ↔
      x ∈ openIntervalSimplex n a b ∧
        ∀ j : Fin (n + 1),
          0 < weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x) := by rfl

/-- Open-simplex membership extracted from `regularIntervalNodes`. -/
theorem regularIntervalNodes.mem_openIntervalSimplex {n : ℕ} {a b : ℝ} {r : Fin n → ℝ}
    {w : ℝ → ℝ} {x : Fin n → ℝ} (hx : x ∈ regularIntervalNodes a b r w) :
    x ∈ openIntervalSimplex n a b :=
  ((mem_regularIntervalNodes_iff).mp hx).1

/-! ### 3. Exponential-Logarithmic Bridge, Affine Scaling, and Complex Root Projection -/

/-- Exponential lift from `WithBot ℝ` to $\mathbb{R}$ sending $\bot \mapsto 0$ and
$c \mapsto \exp c$. -/
noncomputable def expWithBot (u : WithBot ℝ) : ℝ :=
  WithBot.recBotCoe 0 Real.exp u

theorem expWithBot_def (u : WithBot ℝ) : expWithBot u = WithBot.recBotCoe 0 Real.exp u := by rfl

@[simp] theorem expWithBot_bot : expWithBot ⊥ = 0 := by rfl

@[simp] theorem expWithBot_coe (c : ℝ) : expWithBot (c : WithBot ℝ) = Real.exp c := by rfl

/-- Strict monotonicity of the extended exponential map `expWithBot`. -/
theorem expWithBot_strictMono : StrictMono expWithBot := fun u v huv ↦ by
  cases u with
  | bot =>
    cases v with
    | bot => exact absurd huv (lt_irrefl ⊥)
    | coe b => exact Real.exp_pos b
  | coe a =>
    cases v with
    | bot => exact absurd huv not_lt_bot
    | coe b => exact Real.exp_lt_exp.mpr (WithBot.coe_lt_coe.mp huv)

/-- `expWithBot u` is strictly positive if and only if $u \ne \bot$. -/
theorem expWithBot_pos_iff {u : WithBot ℝ} : 0 < expWithBot u ↔ u ≠ ⊥ := by
  cases u with
  | bot => simp [expWithBot_bot]
  | coe c => simp [expWithBot_coe, Real.exp_pos]

/-- `expWithBot` converts addition in `WithBot ℝ` into real multiplication. -/
theorem expWithBot_add (u v : WithBot ℝ) :
    expWithBot (u + v) = expWithBot u * expWithBot v := by
  cases u with
  | bot => simp [expWithBot_bot]
  | coe a =>
    cases v with
    | bot => simp [expWithBot_bot]
    | coe b => rw [← WithBot.coe_add, expWithBot_coe, expWithBot_coe, expWithBot_coe, Real.exp_add]

/-- `expWithBot` converts finite sums in `WithBot ℝ` into finite real products. -/
theorem expWithBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expWithBot (∑ i ∈ s, f i) = ∏ i ∈ s, expWithBot (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => change Real.exp 0 = 1; exact Real.exp_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, expWithBot_add, ih, Finset.prod_insert ha]

/-- Exponentiating $r \cdot \log |d|$ in `WithBot ℝ` for $r > 0$ yields $|d|^r$. -/
theorem expWithBot_posMul_logKernel {r : ℝ} (hr : 0 < r) (d : ℝ) :
    expWithBot (posMulWithBot r (logKernel d)) = |d| ^ r := by
  by_cases hd : d = 0
  · rw [hd, logKernel_zero, posMulWithBot_bot, expWithBot_bot, abs_zero, Real.zero_rpow hr.ne']
  · rw [logKernel_of_ne_zero hd, posMulWithBot_coe, expWithBot_coe,
      Real.rpow_def_of_pos (abs_pos.mpr hd), mul_comm]

/-- Logarithmic external field $J(s) = \log w_0(s)$ on $[0, 1]$ (with $\bot$ where $w_0(s) \le 0$).
-/
noncomputable def weightField (w₀ : ℝ → ℝ) (s : ℝ) : WithBot ℝ :=
  if 0 < w₀ s then (Real.log (w₀ s) : WithBot ℝ) else ⊥

theorem weightField_def (w₀ : ℝ → ℝ) (s : ℝ) :
    weightField w₀ s = if 0 < w₀ s then (Real.log (w₀ s) : WithBot ℝ) else ⊥ := by rfl

/-- At points where $w_0(s) > 0$, `weightField w₀ s` equals $\log w_0(s)$. -/
theorem weightField_of_pos {w₀ : ℝ → ℝ} {s : ℝ} (h : 0 < w₀ s) :
    weightField w₀ s = (Real.log (w₀ s) : WithBot ℝ) := ite_eq_left h

/-- At points where $w_0(s) \le 0$, `weightField w₀ s` equals $\bot$. -/
theorem weightField_of_nonpos {w₀ : ℝ → ℝ} {s : ℝ} (h : w₀ s ≤ 0) :
    weightField w₀ s = ⊥ := ite_eq_right (not_lt.mpr h)

/-- Exponentiating `weightField w₀ s` recovers any nonnegative weight value $w_0(s) \ge 0$. -/
theorem expWithBot_weightField {w₀ : ℝ → ℝ} {s : ℝ} (hw₀ : 0 ≤ w₀ s) :
    expWithBot (weightField w₀ s) = w₀ s := by
  dsimp only [weightField]
  split_ifs with h
  · rw [expWithBot_coe, Real.exp_log h]
  · rw [expWithBot_bot]
    linarith

/-- Upper semicontinuity of $w_0$ on $A$ implies upper semicontinuity of `weightField w₀` on $A$. -/
theorem upperSemicontinuousOn_weightField {A : Set ℝ} {w₀ : ℝ → ℝ}
    (hw₀_usc : UpperSemicontinuousOn w₀ A) : UpperSemicontinuousOn (weightField w₀) A := by
  intro s₀ hs₀ c_wb hc
  cases c_wb with
  | bot => exact absurd hc not_lt_bot
  | coe c =>
    have hw_lt : w₀ s₀ < Real.exp c := by
      dsimp only [weightField] at hc
      split_ifs at hc with h
      · exact (Real.log_lt_iff_lt_exp h).mp (WithBot.coe_lt_coe.mp hc)
      · exact (not_lt.mp h).trans_lt (Real.exp_pos c)
    filter_upwards [hw₀_usc s₀ hs₀ (Real.exp c) hw_lt] with s hs
    dsimp only [weightField]
    split_ifs with h'
    · exact WithBot.coe_lt_coe.mpr ((Real.log_lt_iff_lt_exp h').mpr hs)
    · exact WithBot.bot_lt_coe c

/-- Pointwise identity $\exp(F(\mathbf{y}, s)) = P_{\mathbf{y}}(s)\, w_0(s)$ for `logKernel` and
`weightField w₀`. -/
theorem expWithBot_sumOfTranslates_logKernel {n : ℕ} {w₀ : ℝ → ℝ} {r y : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) {s : ℝ} (hw₀ : 0 ≤ w₀ s) :
    expWithBot (sumOfTranslates logKernel (weightField w₀) r y s) =
      genAlgPoly r y s * w₀ s := by
  rw [sumOfTranslates_def, pureSumOfTranslates_def, expWithBot_add, expWithBot_weightField
  hw₀,
    expWithBot_sum, mul_comm]
  congr 1
  rw [genAlgPoly_def]
  exact Finset.prod_congr rfl fun j _ ↦ expWithBot_posMul_logKernel (hr j) (s - y j)

/-- Interval-maximum identity $\exp(m_j(\mathbf{y})) = \|P_{\mathbf{y}}\|_{w_0, I_j(\mathbf{y})}$
on $[0, 1]$ for `logKernel` and upper semicontinuous $w_0 \ge 0$. -/
theorem expWithBot_intervalMax_logKernel {n : ℕ} {w₀ : ℝ → ℝ} {r y : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hw₀_usc : UpperSemicontinuousOn w₀ (Set.Icc (0 : ℝ) 1))
    (hw₀_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w₀ s) (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) :
    expWithBot (intervalMax logKernel (weightField w₀) r y j) =
      weightedSupNorm (nodeInterval y j) w₀ (genAlgPoly r y) := by
  obtain ⟨s₀, hs₀, hmax, hs₀_eq⟩ := exists_isMaxOn_nodeInterval isKernelFunction_logKernel hr
    (upperSemicontinuousOn_weightField hw₀_usc) hy j
  have hsub := nodeInterval_subset_Icc hy j
  have hval : ∀ s ∈ nodeInterval y j,
      |genAlgPoly r y s| * w₀ s =
        expWithBot (sumOfTranslates logKernel (weightField w₀) r y s) := fun s hs ↦ by
    rw [abs_of_nonneg (genAlgPoly_nonneg r y s),
      expWithBot_sumOfTranslates_logKernel hr (hw₀_nonneg s (hsub hs))]
  have hne := nonempty_nodeInterval_of_mem_closedSimplex hy j
  rw [← hs₀_eq, ← hval s₀ hs₀, weightedSupNorm_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨|genAlgPoly r y s₀| * w₀ s₀, ?_⟩ (Set.mem_image_of_mem _ hs₀)
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hval s hs, hval s₀ hs₀]
    exact expWithBot_strictMono.monotone (hmax hs)
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hval s hs, hval s₀ hs₀]
    exact expWithBot_strictMono.monotone (hmax hs)

private lemma monotone_map_finset_sup' {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (s : Finset ι) (hs : s.Nonempty) (g : ι → α) :
    f (s.sup' hs g) = s.sup' hs (fun i ↦ f (g i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hit hne ih =>
    simp only [Finset.sup'_cons hne, ← ih]
    exact hf.map_max

private lemma monotone_map_finset_inf' {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (s : Finset ι) (hs : s.Nonempty) (g : ι → α) :
    f (s.inf' hs g) = s.inf' hs (fun i ↦ f (g i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hit hne ih =>
    simp only [Finset.inf'_cons hne, ← ih]
    exact hf.map_min

/-- Orientation-preserving affine map $[0, 1] \to [a, b]$ given by $s \mapsto a + (b - a) s$. -/
def affineMapIcc (a b s : ℝ) : ℝ := a + (b - a) * s

theorem affineMapIcc_def (a b s : ℝ) : affineMapIcc a b s = a + (b - a) * s := by rfl

/-- Inverse affine map $[a, b] \to [0, 1]$ given by $t \mapsto (t - a) / (b - a)$. -/
noncomputable def invAffineMapIcc (a b t : ℝ) : ℝ := (t - a) / (b - a)

theorem invAffineMapIcc_def (a b t : ℝ) : invAffineMapIcc a b t = (t - a) / (b - a) := by rfl

@[simp]
theorem affineMapIcc_invAffineMapIcc {a b : ℝ} (hab : a < b) (t : ℝ) :
    affineMapIcc a b (invAffineMapIcc a b t) = t := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [affineMapIcc, invAffineMapIcc]
  rw [mul_div_cancel₀ _ hne, add_sub_cancel]

@[simp]
theorem invAffineMapIcc_affineMapIcc {a b : ℝ} (hab : a < b) (s : ℝ) :
    invAffineMapIcc a b (affineMapIcc a b s) = s := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [affineMapIcc, invAffineMapIcc]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]

/-- Strict monotonicity of `affineMapIcc a b` when $a < b$. -/
theorem affineMapIcc_strictMono {a b : ℝ} (hab : a < b) :
    StrictMono (affineMapIcc a b) := fun s₁ s₂ hs ↦ by
  dsimp only [affineMapIcc]
  linarith [mul_lt_mul_of_pos_left hs (sub_pos.mpr hab)]

/-- Strict monotonicity of `invAffineMapIcc a b` when $a < b$. -/
theorem invAffineMapIcc_strictMono {a b : ℝ} (hab : a < b) :
    StrictMono (invAffineMapIcc a b) := fun t₁ t₂ ht ↦ by
  dsimp only [invAffineMapIcc]
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hab)

/-- Continuity of the affine rescaling `affineMapIcc a b`. -/
theorem affineMapIcc_continuous (a b : ℝ) : Continuous (affineMapIcc a b) :=
  continuous_const.add (continuous_const.mul continuous_id)

/-- `affineMapIcc a b` maps $[0, 1]$ into $[a, b]$ whenever $a \le b$. -/
theorem affineMapIcc_mem_Icc {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    affineMapIcc a b s ∈ Set.Icc a b := by
  dsimp only [affineMapIcc]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact ⟨by linarith [mul_nonneg hba hs.1], by nlinarith [hs.2]⟩

/-- `invAffineMapIcc a b` maps $[a, b]$ into $[0, 1]$ whenever $a < b$. -/
theorem invAffineMapIcc_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    invAffineMapIcc a b t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [invAffineMapIcc]
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le,
    (div_le_one hba).mpr (by linarith [ht.2])⟩

/-- For $a < b$, the image of $[0, 1]$ under `affineMapIcc a b` is $[a, b]$. -/
theorem affineMapIcc_image_Icc {a b : ℝ} (hab : a < b) :
    affineMapIcc a b '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨invAffineMapIcc a b t, invAffineMapIcc_mem_Icc hab ht,
    affineMapIcc_invAffineMapIcc hab t⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact affineMapIcc_mem_Icc hab.le hs

/-- Maps a node tuple on $[a, b]$ to $[0, 1]$ via `invAffineMapIcc a b`. -/
noncomputable def toUnitNodes {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ invAffineMapIcc a b (x i)

theorem toUnitNodes_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    toUnitNodes a b x = fun i ↦ invAffineMapIcc a b (x i) := by rfl

@[simp]
theorem toUnitNodes_apply {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toUnitNodes a b x i = invAffineMapIcc a b (x i) := by rfl

/-- Maps a node tuple on $[0, 1]$ to $[a, b]$ via `affineMapIcc a b`. -/
def fromUnitNodes {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ affineMapIcc a b (y i)

theorem fromUnitNodes_def {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) :
    fromUnitNodes a b y = fun i ↦ affineMapIcc a b (y i) := by rfl

@[simp]
theorem fromUnitNodes_apply {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    fromUnitNodes a b y i = affineMapIcc a b (y i) := by rfl

@[simp]
theorem fromUnitNodes_toUnitNodes {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ) :
    fromUnitNodes a b (toUnitNodes a b x) = x :=
  funext fun i ↦ affineMapIcc_invAffineMapIcc hab (x i)

@[simp]
theorem toUnitNodes_fromUnitNodes {n : ℕ} {a b : ℝ} (hab : a < b) (y : Fin n → ℝ) :
    toUnitNodes a b (fromUnitNodes a b y) = y :=
  funext fun i ↦ invAffineMapIcc_affineMapIcc hab (y i)

/-- Injectivity of `toUnitNodes a b` when $a < b$. -/
theorem toUnitNodes_injective {n : ℕ} {a b : ℝ} (hab : a < b) :
    Function.Injective (toUnitNodes (n := n) a b) := fun x₁ x₂ h ↦ by
  rw [← fromUnitNodes_toUnitNodes hab x₁, ← fromUnitNodes_toUnitNodes hab x₂, h]

/-- `toUnitNodes a b` maps `closedIntervalSimplex n a b` onto `closedSimplex n` when $a < b$. -/
theorem mem_closedIntervalSimplex_iff_toUnitNodes {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} :
    x ∈ closedIntervalSimplex n a b ↔ toUnitNodes a b x ∈ closedSimplex n := by
  rw [mem_closedIntervalSimplex_iff, mem_closedSimplex_iff]
  refine ⟨fun ⟨hbnd, hmono⟩ ↦ ⟨fun i ↦ invAffineMapIcc_mem_Icc hab (hbnd i),
    (invAffineMapIcc_strictMono hab).monotone.comp hmono⟩,
    fun ⟨hbnd, hmono⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [← affineMapIcc_invAffineMapIcc hab (x i)]
    exact affineMapIcc_mem_Icc hab.le (hbnd i)
  · rw [← affineMapIcc_invAffineMapIcc hab (x i), ← affineMapIcc_invAffineMapIcc hab (x j)]
    exact (affineMapIcc_strictMono hab).monotone (hmono hij)

/-- `toUnitNodes a b` maps `openIntervalSimplex n a b` onto `openSimplex n` when $a < b$. -/
theorem mem_openIntervalSimplex_iff_toUnitNodes {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} :
    x ∈ openIntervalSimplex n a b ↔ toUnitNodes a b x ∈ openSimplex n := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [mem_openIntervalSimplex_iff, mem_openSimplex_iff]
  refine ⟨fun ⟨hbnd, hmono⟩ ↦ ⟨fun i ↦ ?_, (invAffineMapIcc_strictMono hab).comp hmono⟩,
    fun ⟨hbnd, hmono⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · dsimp only [toUnitNodes, invAffineMapIcc]
    exact ⟨div_pos (sub_pos.mpr (hbnd i).1) hba, (div_lt_one hba).mpr (by linarith [(hbnd i).2])⟩
  · have hi := hbnd i
    have h1 := affineMapIcc_strictMono hab hi.1
    have h2 := affineMapIcc_strictMono hab hi.2
    dsimp only [toUnitNodes] at h1 h2
    rw [affineMapIcc_invAffineMapIcc hab (x i)] at h1 h2
    exact ⟨by simpa [affineMapIcc] using h1, by simpa [affineMapIcc] using h2⟩
  · rw [← affineMapIcc_invAffineMapIcc hab (x i), ← affineMapIcc_invAffineMapIcc hab (x j)]
    exact affineMapIcc_strictMono hab (hmono hij)

/-- Compatibility of `extIntervalNode` with `extNode` under `affineMapIcc a b`. -/
theorem extIntervalNode_eq_affineMapIcc {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ)
    (k : Fin (n + 2)) :
    extIntervalNode a b x k = affineMapIcc a b (extNode (toUnitNodes a b x) k) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
  · simp [affineMapIcc]
  · rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
    · simp [affineMapIcc_invAffineMapIcc hab]
    · rw [Fin.succ_last, extIntervalNode_last, extNode_last]
      dsimp only [affineMapIcc]
      ring

/-- Each partition subinterval on $[a, b]$ is the image under `affineMapIcc a b` of the
corresponding unit-interval subinterval. -/
theorem intervalNodeSubinterval_eq_image {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ)
    (j : Fin (n + 1)) :
    intervalNodeSubinterval a b x j =
      affineMapIcc a b '' nodeInterval (toUnitNodes a b x) j := by
  rw [intervalNodeSubinterval_def, nodeInterval_def,
    extIntervalNode_eq_affineMapIcc hab x j.castSucc,
    extIntervalNode_eq_affineMapIcc hab x j.succ]
  ext t
  refine ⟨fun ht ↦ ⟨invAffineMapIcc a b t, ?_, affineMapIcc_invAffineMapIcc hab t⟩, ?_⟩
  · exact ⟨(affineMapIcc_strictMono hab).le_iff_le.mp
      (by simpa [affineMapIcc_invAffineMapIcc hab] using ht.1),
      (affineMapIcc_strictMono hab).le_iff_le.mp
      (by simpa [affineMapIcc_invAffineMapIcc hab] using ht.2)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(affineMapIcc_strictMono hab).monotone hs.1,
      (affineMapIcc_strictMono hab).monotone hs.2⟩

/-- Rescaling constant $(b - a)^{\sum_j r_j}$ relating $[0, 1]$ and $[a, b]$ GAP norms. -/
noncomputable def scaleFactor {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) : ℝ :=
  (b - a) ^ (∑ j : Fin n, r j)

theorem scaleFactor_def {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) :
    scaleFactor a b r = (b - a) ^ (∑ j : Fin n, r j) := by rfl

/-- Strict positivity of `scaleFactor a b r` when $a < b$. -/
theorem scaleFactor_pos {n : ℕ} {a b : ℝ} (hab : a < b) (r : Fin n → ℝ) :
    0 < scaleFactor a b r :=
  Real.rpow_pos_of_pos (sub_pos.mpr hab) _

private lemma rpow_finset_sum_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (s : Finset ι)
    (f : ι → ℝ) : c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Real.rpow_add hc, ih, Finset.prod_insert hi]

/-- Rescaling identity $P_{\mathbf{x}}(a + (b - a) s) = (b - a)^{\sum_j r_j}
P_{\mathrm{toUnitNodes}(\mathbf{x})}(s)$ for $a < b$. -/
theorem genAlgPoly_affineMapIcc {n : ℕ} {a b : ℝ} (hab : a < b) (r x : Fin n → ℝ)
    (s : ℝ) :
    genAlgPoly r x (affineMapIcc a b s) =
      scaleFactor a b r * genAlgPoly r (toUnitNodes a b x) s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [genAlgPoly_def, genAlgPoly_def, scaleFactor, rpow_finset_sum_of_pos hba,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsub : affineMapIcc a b s - x j = (b - a) * (s - toUnitNodes a b x j) := by
    conv_lhs => rw [← affineMapIcc_invAffineMapIcc hab (x j)]
    dsimp only [affineMapIcc, toUnitNodes]
    ring
  rw [hsub, abs_mul, abs_of_pos hba, Real.mul_rpow hba.le (abs_nonneg _)]

private lemma sSup_mul_pos_image {c : ℝ} (hc : 0 < c) {U : Set ℝ} (hU : U.Nonempty)
    (hbdd : BddAbove U) : sSup ((fun u ↦ c * u) '' U) = c * sSup U := by
  rcases hbdd with ⟨B, hB⟩
  have hbdd' : BddAbove ((fun u ↦ c * u) '' U) :=
    ⟨c * B, by rintro _ ⟨u, hu, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hu) hc.le⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hU.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ hu) hc.le
  · rw [← le_div_iff₀' hc]
    refine csSup_le hU fun u hu ↦ ?_
    rw [le_div_iff₀' hc]
    exact le_csSup hbdd' (Set.mem_image_of_mem _ hu)

/-- Weighted GAP supremum norm over `affineMapIcc a b '' S` rescales by `scaleFactor a b r`. -/
theorem weightedSupNorm_affineMapIcc_image {n : ℕ} {a b : ℝ} (hab : a < b)
    {r x : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (hS_sub : S ⊆ Set.Icc (0 : ℝ) 1) :
    weightedSupNorm (affineMapIcc a b '' S) w (genAlgPoly r x) =
      scaleFactor a b r *
        weightedSupNorm S (fun s ↦ w (affineMapIcc a b s)) (genAlgPoly r (toUnitNodes a b x)) := by
  let w₀ : ℝ → ℝ := fun s ↦ w (affineMapIcc a b s)
  have hc : 0 < scaleFactor a b r := scaleFactor_pos hab r
  have hw₀_usc : UpperSemicontinuousOn w₀ S :=
    hw_usc.comp (affineMapIcc_continuous a b).continuousOn
      fun s hs ↦ affineMapIcc_mem_Icc hab.le (hS_sub hs)
  have hw₀_nonneg : ∀ s ∈ S, 0 ≤ w₀ s :=
    fun s hs ↦ hw_nonneg _ (affineMapIcc_mem_Icc hab.le (hS_sub hs))
  have hbdd := bddAbove_weightedSupNorm_image hS_comp
    (continuous_genAlgPoly hr (toUnitNodes a b x)).continuousOn hw₀_usc hw₀_nonneg
  have himg : ((fun t ↦ |genAlgPoly r x t| * w t) '' (affineMapIcc a b '' S)) =
      (fun u ↦ scaleFactor a b r * u) ''
        ((fun s ↦ |genAlgPoly r (toUnitNodes a b x) s| * w₀ s) '' S) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨|genAlgPoly r (toUnitNodes a b x) s| * w₀ s, ⟨s, hs, rfl⟩, ?_⟩
      rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _), abs_of_nonneg (genAlgPoly_nonneg _ _ _),
        genAlgPoly_affineMapIcc hab, mul_assoc]
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨affineMapIcc a b s, ⟨s, hs, rfl⟩, ?_⟩
      rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _), abs_of_nonneg (genAlgPoly_nonneg _ _ _),
        genAlgPoly_affineMapIcc hab, mul_assoc]
  rw [weightedSupNorm_def, weightedSupNorm_def, himg, sSup_mul_pos_image hc (hS_ne.image _) hbdd]

/-- Expresses the $j$-th subinterval weighted GAP norm on $[a, b]$ as `scaleFactor a b r` times
`expWithBot` of the unit-interval sum-of-translates maximum $m_j$. -/
theorem weightedSupNorm_subinterval_eq_scale_expWithBot {n : ℕ} {a b : ℝ} (hab : a < b)
    {r x : Fin n → ℝ} (hr : ∀ j, 0 < r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hx : x ∈ closedIntervalSimplex n a b)
    (j : Fin (n + 1)) :
    weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x) =
      scaleFactor a b r *
        expWithBot (intervalMax logKernel (weightField (fun s ↦ w (affineMapIcc a b s)))
          r (toUnitNodes a b x) j) := by
  have hy : toUnitNodes a b x ∈ closedSimplex n :=
    (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
  have hw₀_usc : UpperSemicontinuousOn (fun s ↦ w (affineMapIcc a b s)) (Set.Icc (0 : ℝ) 1) :=
    hw_usc.comp (affineMapIcc_continuous a b).continuousOn
      fun _ hs ↦ affineMapIcc_mem_Icc hab.le hs
  have hw₀_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w (affineMapIcc a b s) :=
    fun _ hs ↦ hw_nonneg _ (affineMapIcc_mem_Icc hab.le hs)
  rw [intervalNodeSubinterval_eq_image hab,
    weightedSupNorm_affineMapIcc_image hab (fun i ↦ (hr i).le) hw_usc hw_nonneg
      (isCompact_nodeInterval _ j) (nonempty_nodeInterval_of_mem_closedSimplex hy j)
      (nodeInterval_subset_Icc hy j),
    expWithBot_intervalMax_logKernel hr hw₀_usc hw₀_nonneg hy j]

/-- Decomposes the weighted GAP supremum norm over $[a, b]$ into the maximum across the $n + 1$
partition subintervals induced by $\mathbf{x} \in \overline{S}_n[a, b]$. -/
theorem weightedSupNorm_Icc_eq_sup'_subintervals {n : ℕ} {a b : ℝ} (hab : a < b)
    {r x : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hx : x ∈ closedIntervalSimplex n a b) :
    weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (n + 1) ↦
          weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x)) := by
  have hy : toUnitNodes a b x ∈ closedSimplex n :=
    (mem_closedIntervalSimplex_iff_toUnitNodes hab).mp hx
  have hcov : (⋃ j : Fin (n + 1), intervalNodeSubinterval a b x j) = Set.Icc a b := by
    calc
      (⋃ j : Fin (n + 1), intervalNodeSubinterval a b x j) =
          ⋃ j : Fin (n + 1), affineMapIcc a b '' nodeInterval (toUnitNodes a b x) j := by
        simp only [intervalNodeSubinterval_eq_image hab]
      _ = affineMapIcc a b '' ⋃ j : Fin (n + 1), nodeInterval (toUnitNodes a b x) j :=
        (Set.image_iUnion).symm
      _ = affineMapIcc a b '' Set.Icc (0 : ℝ) 1 := by rw [iUnion_nodeInterval_eq_Icc hy]
      _ = Set.Icc a b := affineMapIcc_image_Icc hab
  have hbdd_all := bddAbove_weightedSupNorm_image isCompact_Icc
    (continuous_genAlgPoly hr x).continuousOn hw_usc hw_nonneg
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [← hcov, Set.mem_iUnion] at ht
    obtain ⟨j, htj⟩ := ht
    have hsub : intervalNodeSubinterval a b x j ⊆ Set.Icc a b := by
      rw [← hcov]; exact Set.subset_iUnion _ j
    have hbdd_j : BddAbove ((fun s ↦ |genAlgPoly r x s| * w s) ''
        intervalNodeSubinterval a b x j) := hbdd_all.mono (Set.image_mono hsub)
    exact (le_weightedSupNorm htj hbdd_j).trans
      (Finset.le_sup' (fun k : Fin (n + 1) ↦
        weightedSupNorm (intervalNodeSubinterval a b x k) w (genAlgPoly r x)) (Finset.mem_univ j))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hne_j : (intervalNodeSubinterval a b x j).Nonempty := by
      rw [intervalNodeSubinterval_eq_image hab]
      exact (nonempty_nodeInterval_of_mem_closedSimplex hy j).image _
    have hsub : intervalNodeSubinterval a b x j ⊆ Set.Icc a b := by
      rw [← hcov]; exact Set.subset_iUnion _ j
    refine csSup_le (hne_j.image _) ?_
    rintro _ ⟨t, htj, rfl⟩
    exact le_weightedSupNorm (hsub htj) hbdd_all

/-- Expresses the full-interval weighted GAP norm on $[a, b]$ as `scaleFactor a b r` times
`expWithBot` of $\overline{m}$ on $[0, 1]$. -/
theorem weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax {n : ℕ} {a b : ℝ}
    (hab : a < b) {r x : Fin n → ℝ} (hr : ∀ j, 0 < r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hx : x ∈ closedIntervalSimplex n a b) :
    weightedSupNorm (Set.Icc a b) w (genAlgPoly r x) =
      scaleFactor a b r *
        expWithBot (maxIntervalMax logKernel (weightField (fun s ↦ w (affineMapIcc a b s)))
          r (toUnitNodes a b x)) := by
  have hc : 0 ≤ scaleFactor a b r := (scaleFactor_pos hab r).le
  have hmul_mono : Monotone (fun u : ℝ ↦ scaleFactor a b r * u) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  rw [weightedSupNorm_Icc_eq_sup'_subintervals hab (fun i ↦ (hr i).le) hw_usc hw_nonneg hx,
    maxIntervalMax_def, monotone_map_finset_sup' expWithBot_strictMono.monotone,
    monotone_map_finset_sup' hmul_mono]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦
    weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx j

/-- Expresses the minimum subinterval weighted GAP norm on $[a, b]$ as `scaleFactor a b r` times
`expWithBot` of $\underline{m}$ on $[0, 1]$. -/
theorem inf'_weightedSupNorm_subinterval_eq_scale_expWithBot_minIntervalMax {n : ℕ}
    {a b : ℝ} (hab : a < b) {r x : Fin n → ℝ} (hr : ∀ j, 0 < r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hx : x ∈ closedIntervalSimplex n a b) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦
        weightedSupNorm (intervalNodeSubinterval a b x j) w (genAlgPoly r x)) =
      scaleFactor a b r *
        expWithBot (minIntervalMax logKernel (weightField (fun s ↦ w (affineMapIcc a b s)))
          r (toUnitNodes a b x)) := by
  have hc : 0 ≤ scaleFactor a b r := (scaleFactor_pos hab r).le
  have hmul_mono : Monotone (fun u : ℝ ↦ scaleFactor a b r * u) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  rw [minIntervalMax_def, monotone_map_finset_inf' expWithBot_strictMono.monotone,
    monotone_map_finset_inf' hmul_mono]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦
    weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx j

/-- Equivalence between `regularIntervalNodes a b r w` and the unit-interval `regularitySet` under
`toUnitNodes a b`. -/
theorem mem_regularIntervalNodes_iff_regularitySet {n : ℕ} {a b : ℝ} (hab : a < b)
    {r x : Fin n → ℝ} (hr : ∀ j, 0 < r j) {w : ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) :
    x ∈ regularIntervalNodes a b r w ↔
      toUnitNodes a b x ∈
        regularitySet logKernel (weightField (fun s ↦ w (affineMapIcc a b s))) r := by
  rw [mem_regularIntervalNodes_iff, mem_regularitySet_iff,
    mem_openIntervalSimplex_iff_toUnitNodes hab]
  refine and_congr_right fun hx_open ↦ forall_congr' fun j ↦ ?_
  have hx_cl : x ∈ closedIntervalSimplex n a b :=
    openIntervalSimplex_subset_closedIntervalSimplex n a b
      ((mem_openIntervalSimplex_iff_toUnitNodes hab).mpr hx_open)
  rw [weightedSupNorm_subinterval_eq_scale_expWithBot hab hr hw_usc hw_nonneg hx_cl j,
    mul_pos_iff_of_pos_left (scaleFactor_pos hab r), expWithBot_pos_iff]

/-- Invariance of the endpoint-weighted positivity count under affine rescaling to $[0, 1]$. -/
theorem weightedPointCount_finitenessSet_eq_weightedPosCount {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) :
    weightedPointCount (finitenessSet (weightField (fun s ↦ w (affineMapIcc a b s)))) =
      weightedPosCount a b w := by
  let w₀ : ℝ → ℝ := fun s ↦ w (affineMapIcc a b s)
  have h0_eq : ((0 : ℝ) ∈ finitenessSet (weightField w₀)) ↔ 0 < w a := by
    rw [mem_finitenessSet_iff]
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ha0 : affineMapIcc a b 0 = a := by simp [affineMapIcc]
    simp [h0Icc, weightField, w₀, ha0]
  have h1_eq : ((1 : ℝ) ∈ finitenessSet (weightField w₀)) ↔ 0 < w b := by
    rw [mem_finitenessSet_iff]
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hb1 : affineMapIcc a b 1 = b := by dsimp [affineMapIcc]; ring
    simp [h1Icc, weightField, w₀, hb1]
  have hint : finitenessSet (weightField w₀) ∩ Set.Ioo (0 : ℝ) 1 =
      invAffineMapIcc a b '' {t ∈ Set.Ioo a b | 0 < w t} := by
    ext s
    simp only [Set.mem_inter_iff, mem_finitenessSet_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨_, hne⟩, hsIoo⟩
      have hw_pos : 0 < w (affineMapIcc a b s) := by
        by_contra hnot
        exact hne (by simp [weightField, w₀, hnot])
      refine ⟨affineMapIcc a b s, ⟨⟨?_, ?_⟩, hw_pos⟩, invAffineMapIcc_affineMapIcc hab s⟩
      · have h := affineMapIcc_strictMono hab hsIoo.1
        simpa [affineMapIcc] using h
      · have h := affineMapIcc_strictMono hab hsIoo.2
        have hb1 : affineMapIcc a b 1 = b := by dsimp [affineMapIcc]; ring
        rwa [hb1] at h
    · rintro ⟨t, ⟨htIoo, hwt⟩, rfl⟩
      have hba : 0 < b - a := sub_pos.mpr hab
      have hsIoo : invAffineMapIcc a b t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr htIoo.1) hba, (div_lt_one hba).mpr (by linarith [htIoo.2])⟩
      refine ⟨⟨Set.Ioo_subset_Icc_self hsIoo, ?_⟩, hsIoo⟩
      have hw₀_pos : 0 < w₀ (invAffineMapIcc a b t) := by
        dsimp only [w₀]; rw [affineMapIcc_invAffineMapIcc hab t]; exact hwt
      dsimp only [weightField]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hw₀_pos)]
      exact WithBot.coe_ne_bot
  rw [weightedPointCount_def, weightedPosCount_def, hint,
    (invAffineMapIcc_strictMono hab).injective.encard_image]
  classical
  have h0_ite : (if (0 : ℝ) ∈ finitenessSet (weightField w₀) then (1 : ℕ∞) else 0) =
      if 0 < w a then 1 else 0 := by
    by_cases ha : 0 < w a
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (h0_eq.mpr ha))),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ha))]
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ False.elim (ha (h0_eq.mp hmem))),
        ite_eq_right_iff.mpr (fun hlt ↦ False.elim (ha hlt))]
  have h1_ite : (if (1 : ℝ) ∈ finitenessSet (weightField w₀) then (1 : ℕ∞) else 0) =
      if 0 < w b then 1 else 0 := by
    by_cases hb : 0 < w b
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (h1_eq.mpr hb))),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hb (h1_eq.mp hmem))),
        ite_eq_right_iff.mpr (fun hlt ↦ False.elim (hb hlt))]
  change ((if (0 : ℝ) ∈ finitenessSet (weightField w₀) then (1 : ℕ∞) else 0) +
      (if (1 : ℝ) ∈ finitenessSet (weightField w₀) then (1 : ℕ∞) else 0)) +
      2 * {t ∈ Set.Ioo a b | 0 < w t}.encard =
    (if 0 < w a then 1 else 0) + (if 0 < w b then 1 else 0) +
      2 * {t ∈ Set.Ioo a b | 0 < w t}.encard
  rw [h0_ite, h1_ite]

/-- Equivalence between `2 * n < weightedPosCount a b w` and the cardinal formulation requiring at
least $n$ interior points where $w \ne 0$ together with at least $n + 1$ points in $[a, b]$ where
$w \ne 0$. -/
theorem two_mul_lt_weightedPosCount_iff_encard {n : ℕ} {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t) :
    2 * (n : ℕ∞) < weightedPosCount a b w ↔
      (n : ℕ∞) ≤ Set.encard {t ∈ Set.Ioo a b | w t ≠ 0} ∧
        (n : ℕ∞) + 1 ≤ Set.encard {t ∈ Set.Icc a b | w t ≠ 0} := by
  let S_int : Set ℝ := {t ∈ Set.Ioo a b | w t ≠ 0}
  let S_end : Set ℝ := {t ∈ ({a, b} : Set ℝ) | w t ≠ 0}
  have hint_eq : {t ∈ Set.Ioo a b | 0 < w t} = S_int := by
    ext t
    simp only [Set.mem_ofPred_eq, S_int]
    exact and_congr_right fun ht ↦
      ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hw_nonneg t (Set.Ioo_subset_Icc_self ht)) h.symm⟩
  have hunion : {t ∈ Set.Icc a b | w t ≠ 0} = S_int ∪ S_end := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, S_int, S_end, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hta, htb⟩, hwt⟩
      rcases eq_or_lt_of_le hta with rfl | hta'
      · exact Or.inr ⟨Or.inl rfl, hwt⟩
      · rcases eq_or_lt_of_le htb with rfl | htb'
        · exact Or.inr ⟨Or.inr rfl, hwt⟩
        · exact Or.inl ⟨⟨hta', htb'⟩, hwt⟩
    · rintro (⟨htIoo, hwt⟩ | ⟨rfl | rfl, hwt⟩)
      · exact ⟨Set.Ioo_subset_Icc_self htIoo, hwt⟩
      · exact ⟨⟨le_rfl, hab.le⟩, hwt⟩
      · exact ⟨⟨hab.le, le_rfl⟩, hwt⟩
  have hdisj : Disjoint S_int S_end := by
    rw [Set.disjoint_left]
    rintro t ⟨htIoo, _⟩ ⟨htab, _⟩
    rcases htab with rfl | rfl
    · exact lt_irrefl _ htIoo.1
    · exact lt_irrefl _ htIoo.2
  have hend_pos_iff : 1 ≤ S_end.encard ↔ (0 < w a ∨ 0 < w b) := by
    rw [Set.one_le_encard_iff_nonempty]
    simp only [Set.Nonempty, S_end, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl | rfl, hwt⟩
      · exact Or.inl (lt_of_le_of_ne (hw_nonneg t ⟨le_rfl, hab.le⟩) hwt.symm)
      · exact Or.inr (lt_of_le_of_ne (hw_nonneg t ⟨hab.le, le_rfl⟩) hwt.symm)
    · rintro (hwa | hwb)
      · exact ⟨a, Or.inl rfl, hwa.ne'⟩
      · exact ⟨b, Or.inr rfl, hwb.ne'⟩
  rw [weightedPosCount_def, hint_eq, hunion, Set.encard_union_eq hdisj]
  generalize S_int.encard = k
  cases k with
  | top =>
    simp only [ENat.mul_top (OfNat.ofNat_ne_zero 2), add_top, top_add, le_top, and_self, iff_true]
    exact_mod_cast ENat.natCast_lt_top (2 * n)
  | coe m =>
    have hLHS : 2 * (n : ℕ∞) <
        (if 0 < w a then 1 else 0) + (if 0 < w b then 1 else 0) + 2 * (m : ℕ∞) ↔
        n < m ∨ (m = n ∧ (0 < w a ∨ 0 < w b)) := by
      by_cases ha : 0 < w a <;> by_cases hb : 0 < w b
      · simp only [ha, hb, ↓reduceIte, or_self, and_true]
        exact_mod_cast (by omega : 2 * n < 1 + 1 + 2 * m ↔ n < m ∨ m = n)
      · simp only [ha, hb, ↓reduceIte, or_false, and_true]
        exact_mod_cast (by omega : 2 * n < 1 + 0 + 2 * m ↔ n < m ∨ m = n)
      · simp only [ha, hb, ↓reduceIte, false_or, and_true]
        exact_mod_cast (by omega : 2 * n < 0 + 1 + 2 * m ↔ n < m ∨ m = n)
      · simp only [ha, hb, ↓reduceIte, or_self, and_false, or_false]
        exact_mod_cast (by omega : 2 * n < 0 + 0 + 2 * m ↔ n < m)
    rw [hLHS, ← hend_pos_iff]
    generalize S_end.encard = e
    cases e with
    | top =>
      have htop : (1 : ℕ∞) ≤ ⊤ := le_top
      simp only [add_top, le_top, and_true, htop]
      constructor
      · intro h
        rcases h with hlt | heq
        · exact_mod_cast hlt.le
        · exact_mod_cast (Nat.le_of_eq (Eq.symm heq))
      · intro h
        have hm : n ≤ m := by exact_mod_cast h
        rcases eq_or_lt_of_le hm with h_eq | hlt
        · exact Or.inr (Eq.symm h_eq)
        · exact Or.inl hlt
    | coe d =>
      constructor
      · rintro (hlt | ⟨heq, hd⟩)
        · exact ⟨by exact_mod_cast hlt.le, by exact_mod_cast (by omega : n + 1 ≤ m + d)⟩
        · have hd' : 1 ≤ d := by exact_mod_cast hd
          exact ⟨by exact_mod_cast heq.symm.le, by exact_mod_cast (by omega : n + 1 ≤ m + d)⟩
      · rintro ⟨hnm, hnd⟩
        have hnm' : n ≤ m := by exact_mod_cast hnm
        have hnd' : n + 1 ≤ m + d := by exact_mod_cast hnd
        rcases eq_or_lt_of_le hnm' with h_eq | hlt
        · exact Or.inr ⟨h_eq.symm, by exact_mod_cast (by omega : 1 ≤ d)⟩
        · exact Or.inl hlt

/-- Coordinatewise projection of the real parts of complex roots onto $[a, b]$. -/
def projIccRoots {n : ℕ} (a b : ℝ) (z : Fin n → ℂ) : Fin n → ℝ :=
  fun j ↦ max a (min b (z j).re)

theorem projIccRoots_def {n : ℕ} (a b : ℝ) (z : Fin n → ℂ) :
    projIccRoots a b z = fun j ↦ max a (min b (z j).re) := by rfl

@[simp]
theorem projIccRoots_apply {n : ℕ} (a b : ℝ) (z : Fin n → ℂ) (j : Fin n) :
    projIccRoots a b z j = max a (min b (z j).re) := by rfl

/-- Projecting complex roots with monotone real parts onto $[a, b]$ ($a \le b$) produces a node
tuple in `closedIntervalSimplex n a b`. -/
theorem projIccRoots_mem_closedIntervalSimplex {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {z : Fin n → ℂ} (hz : Monotone (fun j ↦ (z j).re)) :
    projIccRoots a b z ∈ closedIntervalSimplex n a b := by
  refine ⟨fun j ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun i j hij ↦ ?_⟩
  exact max_le_max_left a (min_le_min_left b (hz hij))

private lemma abs_sub_proj_le_abs_re {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc a b) (ζ : ℂ) :
    |t - max a (min b ζ.re)| ≤ |t - ζ.re| := by
  by_cases hlt : ζ.re < a
  · rw [min_eq_right (hlt.le.trans hab), max_eq_left hlt.le, abs_of_nonneg (by linarith [ht.1]),
      abs_of_nonneg (by linarith [ht.1])]
    linarith
  · push Not at hlt
    by_cases hgt : b < ζ.re
    · rw [min_eq_left hgt.le, max_eq_right hab, abs_of_nonpos (by linarith [ht.2]),
        abs_of_nonpos (by linarith [ht.2])]
      linarith
    · push Not at hgt
      rw [min_eq_right hgt, max_eq_right hlt]

private lemma abs_sub_proj_le_norm {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc a b) (ζ : ℂ) :
    |t - max a (min b ζ.re)| ≤ ‖(t : ℂ) - ζ‖ := by
  have hre : ((t : ℂ) - ζ).re = t - ζ.re := by simp
  exact (abs_sub_proj_le_abs_re hab ht ζ).trans (hre ▸ Complex.abs_re_le_norm ((t : ℂ) - ζ))

private lemma abs_sub_proj_lt_norm {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc a b) (ζ : ℂ)
    (hstrict : ζ.im ≠ 0 ∨ ζ.re ∉ Set.Icc a b) :
    |t - max a (min b ζ.re)| < ‖(t : ℂ) - ζ‖ := by
  rcases hstrict with him | hre_out
  · have hsq : ‖(t : ℂ) - ζ‖ ^ 2 = (t - ζ.re) * (t - ζ.re) + (-ζ.im) * (-ζ.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp
    have him_pos : 0 < (-ζ.im) * (-ζ.im) := mul_self_pos.mpr (neg_ne_zero.mpr him)
    have habs_sq : |t - ζ.re| * |t - ζ.re| = (t - ζ.re) * (t - ζ.re) := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (t - ζ.re))]
    have hlt_norm : |t - ζ.re| < ‖(t : ℂ) - ζ‖ := by
      nlinarith [norm_nonneg ((t : ℂ) - ζ), abs_nonneg (t - ζ.re)]
    exact (abs_sub_proj_le_abs_re hab ht ζ).trans_lt hlt_norm
  · have hproj_lt : |t - max a (min b ζ.re)| < |t - ζ.re| := by
      by_cases hlt : ζ.re < a
      · rw [min_eq_right (hlt.le.trans hab), max_eq_left hlt.le,
          abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1])]
        linarith
      · push Not at hlt
        have hgt : b < ζ.re := by
          by_contra hle
          push Not at hle
          exact hre_out ⟨hlt, hle⟩
        rw [min_eq_left hgt.le, max_eq_right hab, abs_of_nonpos (by linarith [ht.2]),
          abs_of_nonpos (by linarith [ht.2])]
        linarith
    have hre : ((t : ℂ) - ζ).re = t - ζ.re := by simp
    exact hproj_lt.trans_le (hre ▸ Complex.abs_re_le_norm ((t : ℂ) - ζ))

/-- Pointwise on $[a, b]$ ($a \le b$), projecting complex roots onto $[a, b]$ does not increase
the GAP value when $r_j \ge 0$. -/
theorem genAlgPoly_projIccRoots_le {n : ℕ} {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (z : Fin n → ℂ) :
    genAlgPoly r (projIccRoots a b z) t ≤ complexGenAlgPoly r z t := by
  rw [genAlgPoly_def, complexGenAlgPoly_def]
  exact Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) (r j))
    (fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_sub_proj_le_norm hab ht (z j)) (hr j))

/-- A finite product of strictly positive real factors strictly increases whenever all factors are
nondecreasing and at least one factor strictly increases. -/
theorem finset_prod_lt_prod_of_one_lt {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} (hf_pos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i₀ ∈ s, f i₀ < g i₀) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i₀, hi₀, hi₀_lt⟩ := hlt
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hP_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hf_pos i (Finset.mem_of_mem_erase hi)
  have hP_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos i (Finset.mem_of_mem_erase hi)).le)
      (fun i hi ↦ hle i (Finset.mem_of_mem_erase hi))
  have hg₀_pos : 0 < g i₀ := (hf_pos i₀ hi₀).trans hi₀_lt
  calc
    f i₀ * ∏ i ∈ s.erase i₀, f i < g i₀ * ∏ i ∈ s.erase i₀, f i :=
      mul_lt_mul_of_pos_right hi₀_lt hP_pos
    _ ≤ g i₀ * ∏ i ∈ s.erase i₀, g i :=
      mul_le_mul_of_nonneg_left hP_le hg₀_pos.le

/-- Pointwise on $[a, b]$ where the projected GAP is nonzero and $r_j > 0$, projecting complex
roots strictly decreases the GAP value whenever at least one root has $\mathrm{Im}(z_{j_0}) \ne 0$
or $\mathrm{Re}(z_{j_0}) \notin [a, b]$. -/
theorem genAlgPoly_projIccRoots_lt {n : ℕ} {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) {z : Fin n → ℂ}
    (hpos : 0 < genAlgPoly r (projIccRoots a b z) t)
    (hstrict : ∃ j₀ : Fin n, (z j₀).im ≠ 0 ∨ (z j₀).re ∉ Set.Icc a b) :
    genAlgPoly r (projIccRoots a b z) t < complexGenAlgPoly r z t := by
  obtain ⟨j₀, hj₀⟩ := hstrict
  have hf_pos : ∀ j : Fin n, 0 < |t - projIccRoots a b z j| ^ (r j) := fun j ↦ by
    by_contra hle
    have h0 : |t - projIccRoots a b z j| ^ (r j) = 0 :=
      le_antisymm (not_lt.mp hle) (Real.rpow_nonneg (abs_nonneg _) _)
    have hprod0 : genAlgPoly r (projIccRoots a b z) t = 0 := by
      rw [genAlgPoly_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    exact hpos.ne' hprod0
  have hd_pos : 0 < |t - projIccRoots a b z j₀| := by
    by_contra hle
    have h0 : |t - projIccRoots a b z j₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    exact (hf_pos j₀).ne' (by rw [h0, Real.zero_rpow (hr j₀).ne'])
  rw [genAlgPoly_def, complexGenAlgPoly_def]
  exact finset_prod_lt_prod_of_one_lt (fun j _ ↦ hf_pos j)
    (fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_sub_proj_le_norm hab ht (z j)) (hr j).le)
    ⟨j₀, Finset.mem_univ j₀,
      Real.rpow_lt_rpow hd_pos.le (abs_sub_proj_lt_norm hab ht (z j₀) hj₀) (hr j₀)⟩

/-- On any nonempty set $E$ with nonnegative weight $w \ge 0$, the unrestricted Bojanov–Chebyshev
constant is at most the restricted Bojanov–Chebyshev constant. -/
theorem unrestricted_le_restricted_of_nonempty {n : ℕ} {r : Fin n → ℝ}
    {E : Set ℝ} (hE_ne : E.Nonempty) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ E, 0 ≤ w t) :
    unrestrictedBojanovConst r w E ≤ restrictedBojanovConst r w E := by
  obtain ⟨e₀, he₀⟩ := hE_ne
  have hres_ne : ({x : Fin n → ℝ | (∀ j, x j ∈ E) ∧ Monotone x}).Nonempty :=
    ⟨fun _ ↦ e₀, fun _ ↦ he₀, monotone_const⟩
  have hbdd_unres : BddBelow ((fun z ↦ weightedSupNorm E w (complexGenAlgPoly r z)) ''
      {z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)}) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact weightedSupNorm_nonneg ⟨e₀, he₀⟩ hw_nonneg⟩
  rw [restrictedBojanovConst_def, unrestrictedBojanovConst_def]
  refine le_csInf (hres_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz_mem : (fun j ↦ (x j : ℂ)) ∈ {z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)} := by
    simpa using hx.2
  dsimp only
  rw [← complexGenAlgPoly_ofReal r x]
  exact csInf_le hbdd_unres (Set.mem_image_of_mem _ hz_mem)

end Papers.arxiv_2112_10169
