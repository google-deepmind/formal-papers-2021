module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal Taş, Hülya Aytimur, Şaban Güvenç,
   "New Fixed Figure Results with the Notion of $k$-Ellipse", arXiv:2112.10204,
   https://arxiv.org/abs/2112.10204, DOI: https://doi.org/10.5937/MatMor2301037A. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10204.Defs

/-!
# Fixed-$k$-Ellipse Existence, Uniqueness, and Identity-Exclusion Theorems

This module proves the main theoretical results of `arXiv:2112.10204`:
- Existence of self-mappings fixing any pair or finite family of $k$-ellipses
  (Proposition 2.1 and Remark 2.1(2)).
- The four fixed-$k$-ellipse theorems under Caristi/Kannan-, Chatterjea-, relaxed Caristi-,
  and Ćirić-type contraction conditions (Theorems 2.1, 2.2, 2.3, and 2.4), together with their
  $k = 1$ specializations to fixed circles, Banach-contraction variant, exterior/interior
  invariance, and converse properties (Remarks 2.2, 2.3, 2.4, and 2.6).
- Characterization of the identity mapping via condition $(I_k)$ (Theorem 2.5 and Remark 2.7).
- Concrete metric-space counterexamples illustrating the exact uniqueness boundary (empty vs.
  nonempty $k$-ellipses and sub-ellipses $E' \subsetneq E$) in Theorems 2.1–2.4.

## Main declarations

- `exists_isFixedKEllipse_pair`, `exists_isFixedKEllipse_family`: Proposition 2.1 and
  Remark 2.1(2).
- `isFixedKEllipse_of_ek`, `fixedPoints_eq_kEllipse_of_ek`,
  `subset_kEllipse_of_isFixedKEllipse_of_ek`: Theorem 2.1.
- `isFixedKEllipse_of_ekPrime`, `fixedPoints_eq_kEllipse_of_ekPrime`,
  `subset_kEllipse_of_isFixedKEllipse_of_ekPrime`: Theorem 2.2.
- `isFixedKEllipse_of_ekDoublePrime`, `fixedPoints_eq_kEllipse_of_ekDoublePrime`,
  `subset_kEllipse_of_isFixedKEllipse_of_ekDoublePrime`: Theorem 2.3.
- `isFixedKEllipse_of_ekTriplePrime`, `fixedPoints_eq_kEllipse_of_ekTriplePrime`,
  `subset_kEllipse_of_isFixedKEllipse_of_ekTriplePrime`: Theorem 2.4.
- `satisfiesIk_iff_eq_id`, `ne_id_of_not_satisfiesIk`: Theorem 2.5 and Remark 2.7.

## Source correspondence

- `fixed_k-ellipse.tex` (`arXiv:2112.10204`):
  - Proposition 2.1: `exists_isFixedKEllipse_pair`, `piecewisePairMap`,
    `exists_ne_id_isFixedKEllipse_pair`.
  - Remark 2.1: `exists_isFixedKEllipse_family`.
  - Theorem 2.1: `isFixedKEllipse_of_ek`, `fixedPoints_eq_kEllipse_of_ek`,
    `subset_kEllipse_of_isFixedKEllipse_of_ek`.
  - Remark 2.2: `isFixedCircle_of_ek_one`, `fixedPoints_eq_kEllipse_of_banach`,
    `mapsTo_kEllipse_of_ek1_ek2`.
  - Theorem 2.2: `isFixedKEllipse_of_ekPrime`,
    `fixedPoints_eq_kEllipse_of_ekPrime`, `subset_kEllipse_of_isFixedKEllipse_of_ekPrime`.
  - Remark 2.3: `isFixedCircle_of_ekPrime_one`,
    `mapsTo_kEllipse_of_ekPrime1_ekPrime2`.
  - Theorem 2.3: `isFixedKEllipse_of_ekDoublePrime`,
    `fixedPoints_eq_kEllipse_of_ekDoublePrime`,
    `subset_kEllipse_of_isFixedKEllipse_of_ekDoublePrime`.
  - Remark 2.4: `isFixedCircle_of_ekDoublePrime_one`.
  - Theorem 2.4: `isFixedKEllipse_of_ekTriplePrime`,
    `fixedPoints_eq_kEllipse_of_ekTriplePrime`,
    `subset_kEllipse_of_isFixedKEllipse_of_ekTriplePrime`.
  - Remark 2.6: `isFixedCircle_of_ekTriplePrime_one`,
    `ek1_ek2_of_isFixedKEllipse`, `ekPrime1_ekPrime2_of_isFixedKEllipse`,
    `ekDoublePrime2_of_isFixedKEllipse`.
  - Theorem 2.5: `satisfiesIk_iff_eq_id`.
  - Remark 2.7: `ne_id_of_not_satisfiesIk`.

## Formalization Notes

- In Theorems 2.1, 2.2, 2.3, and 2.4 (`fixed_k-ellipse.tex`, lines 477–498, 725–744, 830–842,
  913–960), the conclusion states that $E[x_1, \dots, x_k; r]$ is a unique fixed $k$-ellipse of
  $T$. Because conditions $(E_k 3)$, $(E_k' 3)$, and $(E_k''' 4)$ quantify over
  $x \in E[x_1, \dots, x_k; r]$ and $y \in X \setminus E[x_1, \dots, x_k; r]$, when
  $E[x_1, \dots, x_k; r]$ is nonempty they force $\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$ and
  hence $E' \subseteq E[x_1, \dots, x_k; r]$ for every fixed $k$-ellipse $E'$ (with set equality
  when $E'$ is nonempty and $E[x_1, \dots, x_k; r]$ is a singleton, which Theorem 2.4 enforces
  automatically for $k \ge 2$), whereas empty $k$-ellipses, proper sub-ellipses
  $E' \subsetneq E$ (even in Theorem 2.4 for $k = 1$), or alternate focal tuples generating the
  same point set can still be fixed by $T$. Counterexamples are provided in
  `threePt_exists_proper_sub_fixedKEllipse`, `fourPt_exists_proper_sub_fixedKEllipse_ekTriplePrime`,
  `threePt_exists_alt_foci_fixedKEllipse`, and `empty_kEllipse_id_satisfies_all`.
-/

public section

namespace Papers.arxiv_2112_10204

section PiecewiseMap

variable {X : Type*}

/-- Piecewise self-mapping fixing $E_1 \cup E_2$ and sending $X \setminus (E_1 \cup E_2)$ to
$\alpha$. -/
noncomputable def piecewisePairMap (E₁ E₂ : Set X) (α : X) (x : X) : X :=
  by
    classical
    exact if x ∈ E₁ ∪ E₂ then x else α

lemma piecewisePairMap_def (E₁ E₂ : Set X) (α : X) :
    piecewisePairMap E₁ E₂ α = fun x ↦ by
      classical
      exact if x ∈ E₁ ∪ E₂ then x else α := by
  unfold piecewisePairMap; rfl

lemma piecewisePairMap_of_mem {E₁ E₂ : Set X} {α x : X} (hx : x ∈ E₁ ∪ E₂) :
    piecewisePairMap E₁ E₂ α x = x := by
  classical
  unfold piecewisePairMap
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

lemma piecewisePairMap_of_not_mem {E₁ E₂ : Set X} {α x : X} (hx : x ∉ E₁ ∪ E₂) :
    piecewisePairMap E₁ E₂ α x = α := by
  classical
  unfold piecewisePairMap
  exact ite_eq_right_iff.mpr fun hmem ↦ (hx hmem).elim

end PiecewiseMap

section ExistencePair

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

/-- Proposition 2.1 (constructive non-identity witness): if $\alpha \notin E_1 \cup E_2$ and
there exists $\beta \notin E_1 \cup E_2$ with $\beta \neq \alpha$, then `piecewisePairMap` is
distinct from `id`, maps $\beta$ outside $E_1 \cup E_2$, and fixes both $k$-ellipses. -/
theorem exists_ne_id_isFixedKEllipse_pair (foci₁ foci₂ : Fin k → X) (r₁ r₂ : ℝ)
    {α β : X} (hα : α ∉ kEllipse foci₁ r₁ ∪ kEllipse foci₂ r₂)
    (hβ : β ∉ kEllipse foci₁ r₁ ∪ kEllipse foci₂ r₂) (hαβ : α ≠ β) :
    ∃ T : X → X, T ≠ id ∧ T β ∉ kEllipse foci₁ r₁ ∪ kEllipse foci₂ r₂ ∧
      IsFixedKEllipse T foci₁ r₁ ∧ IsFixedKEllipse T foci₂ r₂ := by
  refine ⟨piecewisePairMap (kEllipse foci₁ r₁) (kEllipse foci₂ r₂) α, ?_, ?_, ?_, ?_⟩
  · intro hT
    have hval := congrFun hT β
    rw [piecewisePairMap_of_not_mem hβ, id_eq] at hval
    exact hαβ hval
  · rwa [piecewisePairMap_of_not_mem hβ]
  · rw [isFixedKEllipse_iff]
    intro x hx
    exact piecewisePairMap_of_mem (Or.inl hx)
  · rw [isFixedKEllipse_iff]
    intro x hx
    exact piecewisePairMap_of_mem (Or.inr hx)

/-- Proposition 2.1: for any two $k$-ellipses on a metric space, there exists a self-mapping
fixing both of them. -/
theorem exists_isFixedKEllipse_pair (foci₁ foci₂ : Fin k → X) (r₁ r₂ : ℝ) :
    ∃ T : X → X, IsFixedKEllipse T foci₁ r₁ ∧ IsFixedKEllipse T foci₂ r₂ :=
  ⟨id, isFixedKEllipse_id foci₁ r₁, isFixedKEllipse_id foci₂ r₂⟩

/-- Remark 2.1(2): for any family of $n$ $k$-ellipses on a metric space, there exists a
self-mapping fixing all $n$ of them simultaneously. -/
theorem exists_isFixedKEllipse_family {n : ℕ} (foci : Fin n → Fin k → X) (r : Fin n → ℝ) :
    ∃ T : X → X, ∀ j : Fin n, IsFixedKEllipse T (foci j) (r j) :=
  ⟨id, fun j ↦ isFixedKEllipse_id (foci j) (r j)⟩

end ExistencePair

section Theorem1

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- Remark 2.2(5): $(E_k 1)$ implies $Tx$ is not in the exterior of $E$ ($\xi(Tx) \le r$), and
$(E_k 2)$ implies $Tx$ is not in the interior of $E$ ($\xi(Tx) \ge r$), so $T(E) \subseteq E$. -/
theorem mapsTo_kEllipse_of_ek1_ek2 {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r) :
    Set.MapsTo T (kEllipse foci r) (kEllipse foci r) := by
  rw [satisfiesEk1_iff] at h1
  rw [satisfiesEk2_iff] at h2
  intro x hx
  have hle1 : dist x (T x) ≤ r - focusDistSum foci (T x) := by
    have := h1 x hx
    rwa [focusDistSum_eq_of_mem hx] at this
  have hle2 : r ≤ focusDistSum foci (T x) := h2 x hx
  have hd : 0 ≤ dist x (T x) := dist_nonneg
  rw [mem_kEllipse_iff_focusDistSum]
  linarith

/-- Theorem 2.1 (existence part): if $T : X \to X$ satisfies $(E_k 1)$ and $(E_k 2)$, then
$E[x_1, \dots, x_k; r]$ is a fixed $k$-ellipse of $T$. -/
theorem isFixedKEllipse_of_ek {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r) :
    IsFixedKEllipse T foci r := by
  rw [satisfiesEk1_iff] at h1
  rw [satisfiesEk2_iff] at h2
  rw [isFixedKEllipse_iff]
  intro x hx
  have hle1 : dist x (T x) ≤ r - focusDistSum foci (T x) := by
    have := h1 x hx
    rwa [focusDistSum_eq_of_mem hx] at this
  have hle2 : r ≤ focusDistSum foci (T x) := h2 x hx
  have hd : dist x (T x) ≤ 0 := by linarith
  exact (dist_le_zero.mp hd).symm

/-- Under the hypotheses of Theorem 2.1, no point outside $E[x_1, \dots, x_k; r]$ can be fixed
by $T$ whenever $E[x_1, \dots, x_k; r]$ is nonempty. -/
theorem not_isFixedPt_of_not_mem_kEllipse_of_ek {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r) (h3 : SatisfiesEk3 T foci r)
    {x₀ y : X} (hx₀ : x₀ ∈ kEllipse foci r) (hy : y ∉ kEllipse foci r) :
    T y ≠ y := by
  intro hTy
  have hfix : IsFixedKEllipse T foci r := isFixedKEllipse_of_ek h1 h2
  have hTx₀ : T x₀ = x₀ := hfix.apply_eq hx₀
  rw [satisfiesEk3_iff] at h3
  rcases h3 with ⟨h, _, h3_bound⟩
  have hbound := h3_bound x₀ hx₀ y hy
  rw [hTx₀, hTy, dist_self, dist_self, add_zero, mul_zero, dist_le_zero] at hbound
  exact hy (hbound ▸ hx₀)

/-- Theorem 2.1 (fixed-point set characterization): when $E[x_1, \dots, x_k; r]$ is nonempty,
$\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$. -/
theorem fixedPoints_eq_kEllipse_of_ek {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r) (h3 : SatisfiesEk3 T foci r)
    (hne : (kEllipse foci r).Nonempty) :
    Function.fixedPoints T = kEllipse foci r := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isFixedKEllipse_of_ek h1 h2).apply_eq hy⟩
  by_contra hnot
  rcases hne with ⟨x₀, hx₀⟩
  exact not_isFixedPt_of_not_mem_kEllipse_of_ek h1 h2 h3 hx₀ hnot hy

/-- Theorem 2.1 (uniqueness inclusion): if $E[x_1, \dots, x_k; r]$ is nonempty, every fixed
$k$-ellipse $E[x_1', \dots, x_k'; r']$ of $T$ is contained in $E[x_1, \dots, x_k; r]$. -/
theorem subset_kEllipse_of_isFixedKEllipse_of_ek {T : X → X} {foci foci' : Fin k → X} {r r' : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r) (h3 : SatisfiesEk3 T foci r)
    (hne : (kEllipse foci r).Nonempty) (hfix' : IsFixedKEllipse T foci' r') :
    kEllipse foci' r' ⊆ kEllipse foci r := by
  rw [← fixedPoints_eq_kEllipse_of_ek h1 h2 h3 hne]
  exact isFixedKEllipse_iff_subset_fixedPoints.mp hfix'

/-- Remark 2.2(1): for $k = 1$, Theorem 2.1 yields a fixed circle `Metric.sphere x₁ r`. -/
theorem isFixedCircle_of_ek_one {T : X → X} {x₁ : X} {r : ℝ}
    (h1 : SatisfiesEk1 T ![x₁] r) (h2 : SatisfiesEk2 T ![x₁] r) :
    Function.IsFixedCircle T x₁ r :=
  isFixedKEllipse_one_iff_isFixedCircle.mp (isFixedKEllipse_of_ek h1 h2)

/-- Remark 2.2(3): replacing $(E_k 3)$ with a Banach-type contraction
$d(Tx, Ty) \le h \, d(x, y)$ ($h \in (0, 1)$) for $x \in E, y \notin E$ also forces
$\mathrm{Fix}(T) = E$ when $E$ is nonempty. -/
theorem fixedPoints_eq_kEllipse_of_banach {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEk2 T foci r)
    (hbanach : ∃ h ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
      dist (T x) (T y) ≤ h * dist x y)
    (hne : (kEllipse foci r).Nonempty) :
    Function.fixedPoints T = kEllipse foci r := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isFixedKEllipse_of_ek h1 h2).apply_eq hy⟩
  by_contra hnot
  rcases hne with ⟨x₀, hx₀⟩
  rcases hbanach with ⟨h, ⟨_, hh1⟩, hb⟩
  have hTx₀ : T x₀ = x₀ := (isFixedKEllipse_of_ek h1 h2).apply_eq hx₀
  have hbound := hb x₀ hx₀ y hnot
  rw [hTx₀, hy] at hbound
  have hpos : 0 < dist x₀ y := dist_pos.mpr fun heq ↦ hnot (heq ▸ hx₀)
  nlinarith

end Theorem1

section Theorem2

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- Remark 2.3(5): $(E_k' 1)$ and $(E_k' 2)$ imply $T(E) \subseteq E$. -/
theorem mapsTo_kEllipse_of_ekPrime1_ekPrime2 {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEkPrime1 T foci r) (h2 : SatisfiesEkPrime2 T foci r) :
    Set.MapsTo T (kEllipse foci r) (kEllipse foci r) := by
  rw [satisfiesEkPrime1_iff] at h1
  rw [satisfiesEkPrime2_iff] at h2
  intro x hx
  have hle1 : dist x (T x) ≤ r + focusDistSum foci (T x) - 2 * r := by
    have := h1 x hx
    rwa [focusDistSum_eq_of_mem hx] at this
  have hle2 : focusDistSum foci (T x) ≤ r := h2 x hx
  have hd : 0 ≤ dist x (T x) := dist_nonneg
  rw [mem_kEllipse_iff_focusDistSum]
  linarith

/-- Theorem 2.2 (existence part): if $T : X \to X$ satisfies $(E_k' 1)$ and $(E_k' 2)$, then
$E[x_1, \dots, x_k; r]$ is a fixed $k$-ellipse of $T$. -/
theorem isFixedKEllipse_of_ekPrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEkPrime1 T foci r) (h2 : SatisfiesEkPrime2 T foci r) :
    IsFixedKEllipse T foci r := by
  rw [satisfiesEkPrime1_iff] at h1
  rw [satisfiesEkPrime2_iff] at h2
  rw [isFixedKEllipse_iff]
  intro x hx
  have hle1 : dist x (T x) ≤ r + focusDistSum foci (T x) - 2 * r := by
    have := h1 x hx
    rwa [focusDistSum_eq_of_mem hx] at this
  have hle2 : focusDistSum foci (T x) ≤ r := h2 x hx
  have hd : dist x (T x) ≤ 0 := by linarith
  exact (dist_le_zero.mp hd).symm

/-- Theorem 2.2 (fixed-point set characterization): when $E[x_1, \dots, x_k; r]$ is nonempty,
$\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$. -/
theorem fixedPoints_eq_kEllipse_of_ekPrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEkPrime1 T foci r) (h2 : SatisfiesEkPrime2 T foci r)
    (h3 : SatisfiesEkPrime3 T foci r) (hne : (kEllipse foci r).Nonempty) :
    Function.fixedPoints T = kEllipse foci r := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isFixedKEllipse_of_ekPrime h1 h2).apply_eq hy⟩
  by_contra hnot
  rcases hne with ⟨x₀, hx₀⟩
  rw [satisfiesEkPrime3_iff] at h3
  rcases h3 with ⟨h, ⟨_, hh1⟩, h3_bound⟩
  have hTx₀ : T x₀ = x₀ := (isFixedKEllipse_of_ekPrime h1 h2).apply_eq hx₀
  have hbound := h3_bound x₀ hx₀ y hnot
  rw [hTx₀, hy, dist_comm y x₀] at hbound
  have hpos : 0 < dist x₀ y := dist_pos.mpr fun heq ↦ hnot (heq ▸ hx₀)
  nlinarith

/-- Theorem 2.2 (uniqueness inclusion): if $E[x_1, \dots, x_k; r]$ is nonempty, every fixed
$k$-ellipse $E[x_1', \dots, x_k'; r']$ of $T$ is contained in $E[x_1, \dots, x_k; r]$. -/
theorem subset_kEllipse_of_isFixedKEllipse_of_ekPrime {T : X → X} {foci foci' : Fin k → X}
    {r r' : ℝ} (h1 : SatisfiesEkPrime1 T foci r) (h2 : SatisfiesEkPrime2 T foci r)
    (h3 : SatisfiesEkPrime3 T foci r) (hne : (kEllipse foci r).Nonempty)
    (hfix' : IsFixedKEllipse T foci' r') :
    kEllipse foci' r' ⊆ kEllipse foci r := by
  rw [← fixedPoints_eq_kEllipse_of_ekPrime h1 h2 h3 hne]
  exact isFixedKEllipse_iff_subset_fixedPoints.mp hfix'

/-- Remark 2.3(1): for $k = 1$, Theorem 2.2 yields a fixed circle `Metric.sphere x₁ r`. -/
theorem isFixedCircle_of_ekPrime_one {T : X → X} {x₁ : X} {r : ℝ}
    (h1 : SatisfiesEkPrime1 T ![x₁] r) (h2 : SatisfiesEkPrime2 T ![x₁] r) :
    Function.IsFixedCircle T x₁ r :=
  isFixedKEllipse_one_iff_isFixedCircle.mp (isFixedKEllipse_of_ekPrime h1 h2)

end Theorem2

section Theorem3

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- Theorem 2.3 (existence part): if $T : X \to X$ satisfies $(E_k 1)$ and $(E_k'' 2)$, then
$E[x_1, \dots, x_k; r]$ is a fixed $k$-ellipse of $T$. -/
theorem isFixedKEllipse_of_ekDoublePrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEkDoublePrime2 T foci r) :
    IsFixedKEllipse T foci r := by
  rw [satisfiesEk1_iff] at h1
  rw [satisfiesEkDoublePrime2_iff] at h2
  rcases h2 with ⟨μ, ⟨_, hμ1⟩, h2_bound⟩
  rw [isFixedKEllipse_iff]
  intro x hx
  have hle1 : dist x (T x) ≤ r - focusDistSum foci (T x) := by
    have := h1 x hx
    rwa [focusDistSum_eq_of_mem hx] at this
  have hle2 : r ≤ μ * dist x (T x) + focusDistSum foci (T x) := h2_bound x hx
  have hd : 0 ≤ dist x (T x) := dist_nonneg
  have hd0 : dist x (T x) ≤ 0 := by nlinarith
  exact (dist_le_zero.mp hd0).symm

/-- Theorem 2.3 (fixed-point set characterization): when $E[x_1, \dots, x_k; r]$ is nonempty,
$\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$. -/
theorem fixedPoints_eq_kEllipse_of_ekDoublePrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEkDoublePrime2 T foci r)
    (h3 : SatisfiesEk3 T foci r) (hne : (kEllipse foci r).Nonempty) :
    Function.fixedPoints T = kEllipse foci r := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isFixedKEllipse_of_ekDoublePrime h1 h2).apply_eq hy⟩
  by_contra hnot
  rcases hne with ⟨x₀, hx₀⟩
  rw [satisfiesEk3_iff] at h3
  rcases h3 with ⟨h, _, h3_bound⟩
  have hTx₀ : T x₀ = x₀ := (isFixedKEllipse_of_ekDoublePrime h1 h2).apply_eq hx₀
  have hbound := h3_bound x₀ hx₀ y hnot
  rw [hTx₀, hy, dist_self, dist_self, add_zero, mul_zero, dist_le_zero] at hbound
  exact hnot (hbound ▸ hx₀)

/-- Theorem 2.3 (uniqueness inclusion): if $E[x_1, \dots, x_k; r]$ is nonempty, every fixed
$k$-ellipse $E[x_1', \dots, x_k'; r']$ of $T$ is contained in $E[x_1, \dots, x_k; r]$. -/
theorem subset_kEllipse_of_isFixedKEllipse_of_ekDoublePrime {T : X → X} {foci foci' : Fin k → X}
    {r r' : ℝ} (h1 : SatisfiesEk1 T foci r) (h2 : SatisfiesEkDoublePrime2 T foci r)
    (h3 : SatisfiesEk3 T foci r) (hne : (kEllipse foci r).Nonempty)
    (hfix' : IsFixedKEllipse T foci' r') :
    kEllipse foci' r' ⊆ kEllipse foci r := by
  rw [← fixedPoints_eq_kEllipse_of_ekDoublePrime h1 h2 h3 hne]
  exact isFixedKEllipse_iff_subset_fixedPoints.mp hfix'

/-- Remark 2.4(1): for $k = 1$, Theorem 2.3 yields a fixed circle `Metric.sphere x₁ r`. -/
theorem isFixedCircle_of_ekDoublePrime_one {T : X → X} {x₁ : X} {r : ℝ}
    (h1 : SatisfiesEk1 T ![x₁] r) (h2 : SatisfiesEkDoublePrime2 T ![x₁] r) :
    Function.IsFixedCircle T x₁ r :=
  isFixedKEllipse_one_iff_isFixedCircle.mp (isFixedKEllipse_of_ekDoublePrime h1 h2)

end Theorem3

section Theorem4

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- Theorem 2.4 (existence part): if $T : X \to X$ satisfies $(E_k''' 1)$, $(E_k''' 2)$, and
$(E_k''' 3)$, then $E[x_1, \dots, x_k; r]$ is a fixed $k$-ellipse of $T$. -/
theorem isFixedKEllipse_of_ekTriplePrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEkTriplePrime1 T foci r) (h2 : SatisfiesEkTriplePrime2 T foci r)
    (h3 : SatisfiesEkTriplePrime3 T foci r) :
    IsFixedKEllipse T foci r := by
  rw [satisfiesEkTriplePrime1_iff] at h1
  rw [satisfiesEkTriplePrime2_iff] at h2
  rw [satisfiesEkTriplePrime3_iff] at h3
  rw [isFixedKEllipse_iff]
  intro x hx
  by_contra hne
  have hTx : T x ∈ kEllipse foci r := mem_kEllipse_iff_focusDistSum.mpr (h1 x hx)
  have hgt : r < dist (T x) (T (T x)) := h2 x hx (T x) hTx (Ne.symm hne)
  have hdpos : 0 < dist x (T x) := dist_pos.mpr (Ne.symm hne)
  have hle : dist (T x) (T (T x)) ≤ dist x (T x) - psiThreshold r (dist x (T x)) :=
    h3 x hx (T x) hTx
  rw [psiThreshold_of_pos hdpos] at hle
  linarith

/-- Theorem 2.4 (fixed-point set characterization): when $E[x_1, \dots, x_k; r]$ is nonempty,
$\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$. -/
theorem fixedPoints_eq_kEllipse_of_ekTriplePrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h1 : SatisfiesEkTriplePrime1 T foci r) (h2 : SatisfiesEkTriplePrime2 T foci r)
    (h3 : SatisfiesEkTriplePrime3 T foci r) (h4 : SatisfiesEkTriplePrime4 T foci r)
    (hne : (kEllipse foci r).Nonempty) :
    Function.fixedPoints T = kEllipse foci r := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isFixedKEllipse_of_ekTriplePrime h1 h2 h3).apply_eq hy⟩
  by_contra hnot
  rcases hne with ⟨x₀, hx₀⟩
  rw [satisfiesEkTriplePrime4_iff] at h4
  rcases h4 with ⟨h, ⟨_, hh1⟩, h4_bound⟩
  have hTx₀ : T x₀ = x₀ := (isFixedKEllipse_of_ekTriplePrime h1 h2 h3).apply_eq hx₀
  have hbound := h4_bound x₀ hx₀ y hnot
  rw [hTx₀, hy, dist_self, dist_self, dist_comm y x₀] at hbound
  have hmax : max (0 : ℝ) (max 0 (max (dist x₀ y) (max (dist x₀ y) (dist x₀ y)))) = dist x₀ y := by
    simp [dist_nonneg]
  rw [hmax] at hbound
  have hpos : 0 < dist x₀ y := dist_pos.mpr fun heq ↦ hnot (heq ▸ hx₀)
  nlinarith

/-- Theorem 2.4 (uniqueness inclusion): if $E[x_1, \dots, x_k; r]$ is nonempty, every fixed
$k$-ellipse $E[x_1', \dots, x_k'; r']$ of $T$ is contained in $E[x_1, \dots, x_k; r]$. -/
theorem subset_kEllipse_of_isFixedKEllipse_of_ekTriplePrime {T : X → X} {foci foci' : Fin k → X}
    {r r' : ℝ} (h1 : SatisfiesEkTriplePrime1 T foci r) (h2 : SatisfiesEkTriplePrime2 T foci r)
    (h3 : SatisfiesEkTriplePrime3 T foci r) (h4 : SatisfiesEkTriplePrime4 T foci r)
    (hne : (kEllipse foci r).Nonempty) (hfix' : IsFixedKEllipse T foci' r') :
    kEllipse foci' r' ⊆ kEllipse foci r := by
  rw [← fixedPoints_eq_kEllipse_of_ekTriplePrime h1 h2 h3 h4 hne]
  exact isFixedKEllipse_iff_subset_fixedPoints.mp hfix'

/-- Theorem 2.4 (subsingleton property for $k \ge 2$): $(E_k''' 1)$–$(E_k''' 3)$ together with
$k \ge 2$ force $E[x_1, \dots, x_k; r]$ to contain at most one point, since
$k \cdot d(x, y) \le \sum_{i=1}^k (d(x, x_i) + d(y, x_i)) = 2r$ contradicts $d(x, y) > r$. -/
theorem subsingleton_kEllipse_of_ekTriplePrime {T : X → X} {foci : Fin k → X} {r : ℝ}
    (hk : 2 ≤ k) (h1 : SatisfiesEkTriplePrime1 T foci r)
    (h2 : SatisfiesEkTriplePrime2 T foci r) (h3 : SatisfiesEkTriplePrime3 T foci r) :
    (kEllipse foci r).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hfix : IsFixedKEllipse T foci r := isFixedKEllipse_of_ekTriplePrime h1 h2 h3
  rw [satisfiesEkTriplePrime2_iff] at h2
  have hgt : r < dist x y := by
    have := h2 x hx y hy hne
    rwa [hfix.apply_eq hx, hfix.apply_eq hy] at this
  have hsum : (k : ℝ) * dist x y ≤ 2 * r := by
    calc
      (k : ℝ) * dist x y
        = ∑ _i : Fin k, dist x y := by simp
      _ ≤ ∑ i : Fin k, (dist x (foci i) + dist y (foci i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [dist_comm y (foci i)] using dist_triangle x (foci i) y
      _ = (∑ i : Fin k, dist x (foci i)) + (∑ i : Fin k, dist y (foci i)) :=
          Finset.sum_add_distrib
      _ = 2 * r := by
          rw [mem_kEllipse_iff.mp hx, mem_kEllipse_iff.mp hy]
          ring
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd0 : 0 ≤ dist x y := dist_nonneg
  nlinarith

/-- Theorem 2.4 (sharp set-equality uniqueness for $k \ge 2$): when $k \ge 2$ and
$E[x_1, \dots, x_k; r]$ is nonempty, every nonempty fixed $k$-ellipse $E[x_1', \dots, x_k'; r']$
of $T$ equals $E[x_1, \dots, x_k; r]$ as a set. -/
theorem eq_kEllipse_of_isFixedKEllipse_of_ekTriplePrime {T : X → X} {foci foci' : Fin k → X}
    {r r' : ℝ} (hk : 2 ≤ k) (h1 : SatisfiesEkTriplePrime1 T foci r)
    (h2 : SatisfiesEkTriplePrime2 T foci r) (h3 : SatisfiesEkTriplePrime3 T foci r)
    (h4 : SatisfiesEkTriplePrime4 T foci r) (hne : (kEllipse foci r).Nonempty)
    (hne' : (kEllipse foci' r').Nonempty) (hfix' : IsFixedKEllipse T foci' r') :
    kEllipse foci' r' = kEllipse foci r := by
  have hsub := subset_kEllipse_of_isFixedKEllipse_of_ekTriplePrime h1 h2 h3 h4 hne hfix'
  have hsing := subsingleton_kEllipse_of_ekTriplePrime hk h1 h2 h3
  ext x
  refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
  rcases hne' with ⟨y, hy⟩
  rwa [hsing hx (hsub hy)]

/-- Remark 2.6(1): for $k = 1$, Theorem 2.4 yields a fixed circle `Metric.sphere x₁ r`. -/
theorem isFixedCircle_of_ekTriplePrime_one {T : X → X} {x₁ : X} {r : ℝ}
    (h1 : SatisfiesEkTriplePrime1 T ![x₁] r) (h2 : SatisfiesEkTriplePrime2 T ![x₁] r)
    (h3 : SatisfiesEkTriplePrime3 T ![x₁] r) :
    Function.IsFixedCircle T x₁ r :=
  isFixedKEllipse_one_iff_isFixedCircle.mp (isFixedKEllipse_of_ekTriplePrime h1 h2 h3)

/-- Remark 2.6(4) (converse part for Theorem 2.1): if $T$ fixes $E[x_1, \dots, x_k; r]$, then
$(E_k 1)$ and $(E_k 2)$ hold automatically. -/
theorem ek1_ek2_of_isFixedKEllipse {T : X → X} {foci : Fin k → X} {r : ℝ}
    (hfix : IsFixedKEllipse T foci r) :
    SatisfiesEk1 T foci r ∧ SatisfiesEk2 T foci r := by
  rw [satisfiesEk1_iff, satisfiesEk2_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hfix.apply_eq hx, dist_self, sub_self]
  · rw [hfix.apply_eq hx, focusDistSum_eq_of_mem hx]

/-- Remark 2.6(4) (converse part for Theorem 2.2): if $T$ fixes $E[x_1, \dots, x_k; r]$, then
$(E_k' 1)$ and $(E_k' 2)$ hold automatically. -/
theorem ekPrime1_ekPrime2_of_isFixedKEllipse {T : X → X} {foci : Fin k → X} {r : ℝ}
    (hfix : IsFixedKEllipse T foci r) :
    SatisfiesEkPrime1 T foci r ∧ SatisfiesEkPrime2 T foci r := by
  rw [satisfiesEkPrime1_iff, satisfiesEkPrime2_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hfix.apply_eq hx, dist_self, focusDistSum_eq_of_mem hx]
    linarith
  · rw [hfix.apply_eq hx, focusDistSum_eq_of_mem hx]

/-- Remark 2.6(4) (converse part for Theorem 2.3): if $T$ fixes $E[x_1, \dots, x_k; r]$, then
$(E_k'' 2)$ holds automatically (with $\mu = 0$). -/
theorem ekDoublePrime2_of_isFixedKEllipse {T : X → X} {foci : Fin k → X} {r : ℝ}
    (hfix : IsFixedKEllipse T foci r) :
    SatisfiesEkDoublePrime2 T foci r := by
  rw [satisfiesEkDoublePrime2_iff]
  refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun x hx ↦ ?_⟩
  rw [hfix.apply_eq hx, dist_self, mul_zero, zero_add, focusDistSum_eq_of_mem hx]

end Theorem4

section Theorem5

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- Theorem 2.5: $T : X \to X$ satisfies $(I_k)$,
$d(x, Tx) \le \frac{\xi(x) - \xi(Tx)}{k + 1}$ for all $x \in X$, if and only if
$T = \mathrm{id}_X$. -/
theorem satisfiesIk_iff_eq_id {T : X → X} {foci : Fin k → X} :
    SatisfiesIk T foci ↔ T = id := by
  rw [satisfiesIk_iff]
  refine ⟨fun hIk ↦ ?_, fun hT ↦ ?_⟩
  · ext x
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 :
        dist x (T x) * ((k : ℝ) + 1) ≤ focusDistSum foci x - focusDistSum foci (T x) :=
      (le_div_iff₀ hkpos).mp (hIk x)
    have h2 : focusDistSum foci x - focusDistSum foci (T x) ≤ (k : ℝ) * dist x (T x) :=
      focusDistSum_sub_le foci x (T x)
    have hd : dist x (T x) ≤ 0 := by linarith
    exact (dist_le_zero.mp hd).symm
  · subst hT
    intro x
    simp

/-- Remark 2.7: if $T : X \to X$ fails $(I_k)$, then $T \neq \mathrm{id}_X$, excluding the
identity map from Theorems 2.1–2.4. -/
theorem ne_id_of_not_satisfiesIk {T : X → X} {foci : Fin k → X}
    (hnot : ¬ SatisfiesIk T foci) : T ≠ id :=
  fun hT ↦ hnot (satisfiesIk_iff_eq_id.mpr hT)

end Theorem5

section UniquenessCounterexamples

/-- Three-point metric subspace $\{-3, 3, 100\} \subset \mathbb{R}$ with the induced Euclidean
metric. -/
abbrev ThreePtSet : Set ℝ := {-3, 3, 100}

private noncomputable def threePtCollapse (x : ThreePtSet) : ThreePtSet :=
  if x.1 = 100 then ⟨3, by simp [ThreePtSet]⟩ else x

/-- Counterexample for Theorems 2.1–2.3: on $\{-3, 3, 100\} \subset \mathbb{R}$, the map fixing
$-3$ and $3$ and sending $100 \mapsto 3$ satisfies all conditions of Theorems 2.1, 2.2, and 2.3
for the $2$-ellipse $E[-3, 3; 6] = \{-3, 3\}$, yet $E[3, 100; 109] = \{-3\} \subsetneq \{-3, 3\}$
is a distinct nonempty fixed $2$-ellipse (with injective focal tuples, positive radii, and
$T \neq \mathrm{id}$). -/
theorem threePt_exists_proper_sub_fixedKEllipse :
    ∃ (foci foci' : Fin 2 → ThreePtSet) (r r' : ℝ) (T : ThreePtSet → ThreePtSet),
      Function.Injective foci ∧ Function.Injective foci' ∧ 0 < r ∧ 0 < r' ∧ T ≠ id ∧
      SatisfiesEk1 T foci r ∧ SatisfiesEk2 T foci r ∧ SatisfiesEk3 T foci r ∧
      SatisfiesEkPrime1 T foci r ∧ SatisfiesEkPrime2 T foci r ∧ SatisfiesEkPrime3 T foci r ∧
      SatisfiesEkDoublePrime2 T foci r ∧
      IsFixedKEllipse T foci r ∧ IsFixedKEllipse T foci' r' ∧
      (kEllipse foci' r').Nonempty ∧ kEllipse foci' r' ⊂ kEllipse foci r := by
  let a : ThreePtSet := ⟨-3, by simp [ThreePtSet]⟩
  let b : ThreePtSet := ⟨3, by simp [ThreePtSet]⟩
  let c : ThreePtSet := ⟨100, by simp [ThreePtSet]⟩
  refine ⟨![a, b], ![b, c], 6, 109, threePtCollapse,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a, b] at hij ⊢ <;> norm_num at hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b, c] at hij ⊢
  · intro hT
    have hc := congrFun hT c
    simp [threePtCollapse, c] at hc
  · rw [satisfiesEk1_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [satisfiesEk2_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [satisfiesEk3_iff]
    refine ⟨1 / 3, by norm_num, ?_⟩
    rintro ⟨x, hxX⟩ hx ⟨y, hyX⟩ hy
    rcases hxX with rfl | rfl | rfl <;> rcases hyX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx hy ⊢ <;> norm_num at *
  · rw [satisfiesEkPrime1_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [satisfiesEkPrime2_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [satisfiesEkPrime3_iff]
    refine ⟨1 / 3, by norm_num, ?_⟩
    rintro ⟨x, hxX⟩ hx ⟨y, hyX⟩ hy
    rcases hxX with rfl | rfl | rfl <;> rcases hyX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx hy ⊢ <;> norm_num at *
  · rw [satisfiesEkDoublePrime2_iff]
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, a, b] at hx ⊢ <;> norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, threePtCollapse, b, c] at hx ⊢ <;> norm_num at *
  · refine ⟨a, ?_⟩
    simp [Subtype.dist_eq, Real.dist_eq, a, b, c]
    norm_num
  · refine ⟨?_, ?_⟩
    · rintro ⟨x, hxX⟩ hx
      rcases hxX with rfl | rfl | rfl <;>
        simp [Subtype.dist_eq, Real.dist_eq, a, b, c] at hx ⊢ <;> norm_num at *
    · intro hsub
      have hmem : b ∈ kEllipse (![a, b] : Fin 2 → ThreePtSet) 6 := by
        simp [Subtype.dist_eq, Real.dist_eq, a, b]
        norm_num
      have hmem' := hsub hmem
      simp [Subtype.dist_eq, Real.dist_eq, b, c] at hmem'
      norm_num at hmem'

/-- Counterexample for Theorem 2.4: on $\{-3, 3, 100\} \subset \mathbb{R}$, the constant map
$S(x) = -3$ satisfies all four conditions $(E_k''' 1)$–$(E_k''' 4)$ for $E[3; 6] = \{-3\}$, yet
both the empty $1$-ellipse $E[3; 50] = \emptyset$ and the differently parametrized $1$-ellipse
$E[100; 103] = \{-3\} = E[3; 6]$ are also fixed by $S$ (with positive radii and
$S \neq \mathrm{id}$). -/
theorem threePt_exists_alt_foci_fixedKEllipse :
    ∃ (foci foci' foci'' : Fin 1 → ThreePtSet) (r r' r'' : ℝ) (S : ThreePtSet → ThreePtSet),
      0 < r ∧ 0 < r' ∧ 0 < r'' ∧ S ≠ id ∧
      SatisfiesEkTriplePrime1 S foci r ∧ SatisfiesEkTriplePrime2 S foci r ∧
      SatisfiesEkTriplePrime3 S foci r ∧ SatisfiesEkTriplePrime4 S foci r ∧
      IsFixedKEllipse S foci r ∧ IsFixedKEllipse S foci' r' ∧ IsFixedKEllipse S foci'' r'' ∧
      (kEllipse foci r).Nonempty ∧
      kEllipse foci' r' = ∅ ∧ kEllipse foci'' r'' = kEllipse foci r ∧
      (foci' ≠ foci ∨ r' ≠ r) ∧ (foci'' ≠ foci ∨ r'' ≠ r) := by
  let a : ThreePtSet := ⟨-3, by simp [ThreePtSet]⟩
  let b : ThreePtSet := ⟨3, by simp [ThreePtSet]⟩
  let c : ThreePtSet := ⟨100, by simp [ThreePtSet]⟩
  refine ⟨![b], ![b], ![c], 6, 50, 103, fun _ ↦ a,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    have hb := congrFun hS b
    simp [a, b] at hb
    norm_num at hb
  · rw [satisfiesEkTriplePrime1_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, a, b] at hx ⊢ <;> norm_num at *
  · rw [satisfiesEkTriplePrime2_iff]
    rintro ⟨x, hxX⟩ hx ⟨y, hyX⟩ hy hxy
    rcases hxX with rfl | rfl | rfl <;> rcases hyX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, b] at hx hy hxy <;> norm_num at *
  · rw [satisfiesEkTriplePrime3_iff]
    rintro ⟨x, hxX⟩ hx ⟨y, hyX⟩ hy
    rcases hxX with rfl | rfl | rfl <;> rcases hyX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, a, b] at hx hy ⊢ <;> norm_num at *
  · rw [satisfiesEkTriplePrime4_iff]
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨x, hxX⟩ hx ⟨y, hyX⟩ hy
    rcases hxX with rfl | rfl | rfl <;> rcases hyX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, a, b] at hx hy ⊢
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, a, b] at hx ⊢; norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, b] at hx <;> norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, a, c] at hx ⊢; norm_num at *
  · refine ⟨a, ?_⟩
    simp [Subtype.dist_eq, Real.dist_eq, a, b]
    norm_num
  · ext ⟨x, hxX⟩
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, b] <;> norm_num
  · ext ⟨x, hxX⟩
    rcases hxX with rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Real.dist_eq, b, c] <;> norm_num
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)

/-- Vacuity counterexample for Theorems 2.1–2.4: when $E[x_1, \dots, x_k; r] = \emptyset$, the
identity map `id` satisfies all hypotheses of Theorems 2.1–2.4 vacuously, yet fixes every
$k$-ellipse (including nonempty ones when $X$ is nonempty). -/
theorem empty_kEllipse_id_satisfies_all {X : Type*} [MetricSpace X] {k : ℕ}
    (foci : Fin k → X) {r : ℝ} (he : kEllipse foci r = ∅) :
    SatisfiesEk1 (id : X → X) foci r ∧ SatisfiesEk2 (id : X → X) foci r ∧
      SatisfiesEk3 (id : X → X) foci r ∧ SatisfiesEkPrime1 (id : X → X) foci r ∧
      SatisfiesEkPrime2 (id : X → X) foci r ∧ SatisfiesEkPrime3 (id : X → X) foci r ∧
      SatisfiesEkDoublePrime2 (id : X → X) foci r ∧
      SatisfiesEkTriplePrime1 (id : X → X) foci r ∧ SatisfiesEkTriplePrime2 (id : X → X) foci r ∧
      SatisfiesEkTriplePrime3 (id : X → X) foci r ∧
      SatisfiesEkTriplePrime4 (id : X → X) foci r := by
  have hempty : ∀ x : X, x ∉ kEllipse foci r := by simp [he]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesEk1_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEk2_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEk3_iff]; exact ⟨1 / 4, by norm_num, fun x hx ↦ (hempty x hx).elim⟩
  · rw [satisfiesEkPrime1_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEkPrime2_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEkPrime3_iff]; exact ⟨0, by norm_num, fun x hx ↦ (hempty x hx).elim⟩
  · rw [satisfiesEkDoublePrime2_iff]; exact ⟨0, by norm_num, fun x hx ↦ (hempty x hx).elim⟩
  · rw [satisfiesEkTriplePrime1_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEkTriplePrime2_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEkTriplePrime3_iff]; exact fun x hx ↦ (hempty x hx).elim
  · rw [satisfiesEkTriplePrime4_iff]; exact ⟨1 / 2, by norm_num, fun x hx ↦ (hempty x hx).elim⟩

/-- Four-point subspace $\{(-1, 0), (1, 0), (0, 1), (0, -10)\} \subset (\mathbb{R}^2, \ell^\infty)$.
-/
abbrev FourPtSet : Set (ℝ × ℝ) := {(-1, 0), (1, 0), (0, 1), (0, -10)}

private noncomputable def fourPtMap (p : FourPtSet) : FourPtSet :=
  if p.1 = (0, 1) then ⟨(0, -10), by simp [FourPtSet]⟩
  else if p.1 = (0, -10) then ⟨(-1, 0), by simp [FourPtSet]⟩
  else p

/-- Counterexample for Theorem 2.4 ($k = 1$, nonempty proper sub-ellipse): on `FourPtSet`
equipped with the $\ell^\infty$ metric, `fourPtMap` satisfies $(E_k''' 1)$–$(E_k''' 4)$ for
$E[(0, 1); 1] = \{(-1, 0), (1, 0)\}$, yet $E'[(-1, 0); 0] = \{(-1, 0)\} \subsetneq E$ is a
distinct nonempty fixed $1$-ellipse. -/
theorem fourPt_exists_proper_sub_fixedKEllipse_ekTriplePrime :
    ∃ (foci foci' : Fin 1 → FourPtSet) (r r' : ℝ) (T : FourPtSet → FourPtSet),
      SatisfiesEkTriplePrime1 T foci r ∧ SatisfiesEkTriplePrime2 T foci r ∧
      SatisfiesEkTriplePrime3 T foci r ∧ SatisfiesEkTriplePrime4 T foci r ∧
      IsFixedKEllipse T foci r ∧ IsFixedKEllipse T foci' r' ∧
      (kEllipse foci' r').Nonempty ∧ kEllipse foci' r' ⊂ kEllipse foci r := by
  let x₁ : FourPtSet := ⟨(-1, 0), by simp [FourPtSet]⟩
  let x₂ : FourPtSet := ⟨(1, 0), by simp [FourPtSet]⟩
  let z : FourPtSet := ⟨(0, 1), by simp [FourPtSet]⟩
  refine ⟨![z], ![x₁], 1, 0, fourPtMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesEkTriplePrime1_iff]
    rintro ⟨p, hpX⟩ hp
    rcases hpX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, z] at hp ⊢; norm_num at *
  · rw [satisfiesEkTriplePrime2_iff]
    rintro ⟨p, hpX⟩ hp ⟨q, hqX⟩ hq hpq
    rcases hpX with rfl | rfl | rfl | rfl <;> rcases hqX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, z] at hp hq hpq ⊢ <;>
      norm_num at *
  · rw [satisfiesEkTriplePrime3_iff]
    rintro ⟨p, hpX⟩ hp ⟨q, hqX⟩ hq
    rcases hpX with rfl | rfl | rfl | rfl <;> rcases hqX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, z] at hp hq ⊢ <;>
      norm_num at *
  · rw [satisfiesEkTriplePrime4_iff]
    refine ⟨21 / 22, by norm_num, ?_⟩
    rintro ⟨p, hpX⟩ hp ⟨q, hqX⟩ hq
    rcases hpX with rfl | rfl | rfl | rfl <;> rcases hqX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, z] at hp hq ⊢ <;>
      norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨p, hpX⟩ hp
    rcases hpX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, z] at hp ⊢; norm_num at *
  · rw [isFixedKEllipse_iff]
    rintro ⟨p, hpX⟩ hp
    rcases hpX with rfl | rfl | rfl | rfl <;>
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, fourPtMap, x₁] at hp ⊢
  · refine ⟨x₁, ?_⟩
    simp [x₁]
  · refine ⟨?_, ?_⟩
    · rintro ⟨p, hpX⟩ hp
      rcases hpX with rfl | rfl | rfl | rfl <;>
        simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, x₁, z] at hp ⊢
    · intro hsub
      have hx₂ : x₂ ∈ kEllipse (![z] : Fin 1 → FourPtSet) 1 := by
        simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, x₂, z]
      have hmem := hsub hx₂
      simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, x₁, x₂] at hmem

end UniquenessCounterexamples

end Papers.arxiv_2112_10204
