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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2112_10204.FixedKEllipse

/-!
# Illustrative Metric-Space Examples of $k$-Ellipses and Fixed-$k$-Ellipse Theorems

This module formalizes all thirteen illustrative examples (`sekil1`–`sekil6`, `exmp1`–`exmp7`) and
Remark 2.5 (`rmk5`) from Section 2 of `arXiv:2112.10204`:
- Examples 2.1–2.6 (`sekil1`–`sekil6`): explicit coordinate equations for $3$-ellipses and
  $4$-ellipses on $\mathbb{R}^2$ and $\mathbb{R}^3$ equipped with the $\ell^1$, Euclidean
  ($\ell^2$), $\ell^\infty$ (max), and $\ell^4$ metrics.
- Examples 2.7–2.9 (`exmp1`–`exmp3`): piecewise maps demonstrating the role of $(E_k 1)$,
  $(E_k 2)$, and $(E_k 3)$ in Theorem 2.1.
- Example 2.10 (`exmp4`) and Remark 2.5 (`rmk5`): explicit $4$-ellipse on
  $\{-4, -1, 0, 1, 2, 18\}$, verification of $(E_k' 1)$ and $(E_k' 2)$ and non-satisfaction of
  $(E_k' 3)$ at $y = -1$, and independence of conditions $(E_k' 1)$, $(E_k' 2)$, $(E_k' 3)$, and
  $(E_k'' 2)$.
- Examples 2.11–2.13 (`exmp5`–`exmp7`): explicit $3$-ellipses on $\{-1, 0, 1, 4, 12\}$,
  $\{-2, -1\} \cup [0, \infty)$, and $\mathbb{R}$ illustrating Theorem 2.4's conditions
  $(E_k''' 1)$–$(E_k''' 4)$.

## Main declarations

- `mem_example1Ellipse_iff`, `mem_example2Ellipse_iff`, `mem_example3Ellipse_iff`,
  `mem_example4Ellipse_iff`, `mem_example5Ellipse_iff`, `mem_example6Ellipse_iff`: coordinate
  formulas for Examples 2.1–2.6.
- `example7Map`, `example7_satisfiesEk123`: Example 2.7.
- `example8_fixes_both_not_ek3`: Example 2.8.
- `example9Ellipse_eq`, `example9MapT_ek1_not_ek2`, `example9MapS_ek2_not_ek1`,
  `remark5MapH_ekPrime1_not_ekPrime2`: Example 2.9 and Remark 2.5.
- `Exmp4Set`, `example10Ellipse_eq`, `example10Map_ekPrime12_unique_nonempty`,
  `not_satisfiesEkPrime3_exmp4`: Example 2.10.
- `Exmp5Set`, `example11Ellipse_eq`, `example11Map_ekTriplePrime`: Example 2.11.
- `Exmp6Set`, `example12Ellipse_eq`, `example12Map_ekTriplePrime123_not_4`: Example 2.12.
- `example13Ellipse_eq`, `example13Map_fixes_not_ekTriplePrime2`: Example 2.13.

## Source correspondence

- `fixed_k-ellipse.tex` (`arXiv:2112.10204`):
  - Example 2.1: `example1Foci`, `mem_example1Ellipse_iff`.
  - Example 2.2: `example2Foci`, `mem_example2Ellipse_iff`.
  - Example 2.3: `example3Foci`, `mem_example3Ellipse_iff`.
  - Example 2.4: `example4Foci`, `mem_example4Ellipse_iff`.
  - Example 2.5: `example5Foci`, `mem_example5Ellipse_iff`.
  - Example 2.6: `example6Foci`, `mem_example6Ellipse_iff`.
  - Example 2.7: `example7Map`, `example7_satisfiesEk123`.
  - Example 2.8: `example8_fixes_both_not_ek3`.
  - Example 2.9: `example9Ellipse_eq`, `example9MapT_ek1_not_ek2`,
    `example9MapS_ek2_not_ek1`.
  - Example 2.10: `Exmp4Set`, `example10Ellipse_eq`,
    `example10Map_ekPrime12_unique_nonempty`, `not_satisfiesEkPrime3_exmp4`.
  - Remark 2.5: `remark5MapH_ekPrime1_not_ekPrime2`.
  - Example 2.11: `Exmp5Set`, `example11Ellipse_eq`,
    `example11Map_ekTriplePrime`.
  - Example 2.12: `Exmp6Set`, `example12Ellipse_eq`,
    `example12Map_ekTriplePrime123_not_4`.
  - Example 2.13: `example13Ellipse_eq`,
    `example13Map_fixes_not_ekTriplePrime2`.

## Formalization Notes

- In Example 2.7 (lines 570–600), the source assumes the pointwise inequality
  $2 d(x, z) < d(y, z)$ for all $x \in E, y \in X \setminus E$. On infinite metric spaces this
  pointwise bound does not guarantee $(E_k 3)$ because the ratio $d(x, z) / d(y, z)$ can tend to
  $1/2$ (`example7_pointwise_not_suff_ek3` on $\{-1, 1\} \cup (3, \infty)$). Accordingly,
  `example7_satisfiesEk123` uses the sharp uniform bound
  $\exists h \in (0, 1/2), \forall x \in E, \forall y \notin E, d(x, z) \le h \, d(y, z)$.
- In Example 2.8 (lines 605–635), lines 611–612 print $x$ instead of $z$ in the off-ellipse
  condition for $z$, and the refutation of $(E_k 3)$ requires $E_1$ and $E_2 \setminus E_1$ to be
  nonempty (if $E_2 \subseteq E_1$, `piecewisePairMap` reduces to `example7Map` and can satisfy
  $(E_k 3)$, see `example8_degenerate_satisfiesEk3`). Thus `example8_fixes_both_not_ek3` takes
  explicit witnesses $x_0 \in E_1$ and $y_0 \in E_2 \setminus E_1$.
- In Example 2.10 (lines 824–825), the paper states that $T$ satisfies $(E_k' 3)$ with
  $h = \frac{4}{9}$ on $X = \{-4, -1, 0, 1, 2, 18\}$ for $E[-1, 0, 1, 2; 18] = \{-4\}$. At
  $x = -4 \in E$ and $y = -1 \notin E$, $d(T(-4), T(-1)) = d(-4, 0) = 4$ while
  $d(T(-4), -1) + d(T(-1), -4) = d(-4, -1) + d(0, -4) = 3 + 4 = 7$, so $(E_k' 3)$ fails for
  every $h < \frac{4}{7}$ and in particular for all $h \in [0, \frac{1}{2})$
  (`not_satisfiesEkPrime3_exmp4`). Nonetheless, $\mathrm{Fix}(T) = \{-4\}$, so
  $E[-1, 0, 1, 2; 18]$ remains the unique nonempty fixed $4$-ellipse of $T$
  (`example10Map_ekPrime12_unique_nonempty`).
- Minor display typos in Examples 2.2, 2.3, 2.12, and 2.13 (`(y - 1)^2` instead of `(y - 4)^2`
  for $x_3 = (0, 4)$, `+` instead of `,` in $\max$, `-2.-1` instead of `-2, -1`, and
  `E[-1, 0, 1; 27]` vs. `E[-2, 0, 2; 27]`, which both equal $\{-9, 9\}$, see
  `example13AltEllipse_eq`) are faithfully formalized; in `example13Map`, the branch
  `1 / (x + 1)` outside $\{-9, 9\}$ uses Lean's totalized division at $x = -1$ and is never
  evaluated in `example13Map_fixes_not_ekTriplePrime2`.
-/

public section

namespace Papers.arxiv_2112_10204

open scoped ENNReal

section GeometricExamples

/-- Example 2.1: foci $(1, 0), (0, 0), (0, 1)$ in $(\mathbb{R}^2, \ell^1)$. -/
noncomputable def example1Foci : Fin 3 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  ![WithLp.toLp 1 ![1, 0], WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![0, 1]]

/-- Example 2.1: $3$-ellipse equation on $(\mathbb{R}^2, \ell^1)$. -/
theorem mem_example1Ellipse_iff (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (r : ℝ) :
    p ∈ kEllipse example1Foci r ↔
      (|p 0 - 1| + |p 1|) + (|p 0| + |p 1|) + (|p 0| + |p 1 - 1|) = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_three]
  simp [PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, example1Foci, add_assoc]

/-- Example 2.2: foci $(3, 0), (0, 0), (0, 4)$ in Euclidean $\mathbb{R}^2$. -/
noncomputable def example2Foci : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 4]]

/-- Example 2.2: $3$-ellipse equation on Euclidean $\mathbb{R}^2$. -/
theorem mem_example2Ellipse_iff (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    p ∈ kEllipse example2Foci r ↔
      √((p 0 - 3) ^ 2 + (p 1) ^ 2) + √((p 0) ^ 2 + (p 1) ^ 2) +
        √((p 0) ^ 2 + (p 1 - 4) ^ 2) = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_three]
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, example2Foci, add_assoc]

/-- Example 2.3: foci $(1, 0), (0, 0), (0, 1)$ in
$(\mathbb{R}^2, \ell^\infty)$. -/
noncomputable def example3Foci : Fin 3 → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  ![WithLp.toLp ⊤ ![1, 0], WithLp.toLp ⊤ ![0, 0], WithLp.toLp ⊤ ![0, 1]]

private lemma piLp_top_fin2_dist (x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    dist x y = max |x 0 - y 0| |x 1 - y 1| := by
  rw [PiLp.dist_eq_iSup]
  have hrange : Set.range (fun i : Fin 2 ↦ dist (x i) (y i)) =
      {dist (x 0) (y 0), dist (x 1) (y 1)} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [iSup, hrange, csSup_pair, Real.dist_eq, Real.dist_eq]

/-- Example 2.3: $3$-ellipse equation on $(\mathbb{R}^2, \ell^\infty)$. -/
theorem mem_example3Ellipse_iff (p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (r : ℝ) :
    p ∈ kEllipse example3Foci r ↔
      max |p 0 - 1| |p 1| + max |p 0| |p 1| + max |p 0| |p 1 - 1| = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_three]
  simp [piLp_top_fin2_dist, example3Foci, add_assoc]

/-- Example 2.4: foci $(5, 0, 0), (0, 2, 0), (0, 0, 1)$ in Euclidean
$\mathbb{R}^3$. -/
noncomputable def example4Foci : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![5, 0, 0], WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![0, 0, 1]]

/-- Example 2.4: $3$-ellipse equation on Euclidean $\mathbb{R}^3$. -/
theorem mem_example4Ellipse_iff (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    p ∈ kEllipse example4Foci r ↔
      √((p 0 - 5) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) +
        √((p 0) ^ 2 + (p 1 - 2) ^ 2 + (p 2) ^ 2) +
        √((p 0) ^ 2 + (p 1) ^ 2 + (p 2 - 1) ^ 2) = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_three]
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, example4Foci, add_assoc]

local instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Example 2.5: foci $(-1, 0, 0), (1, 0, 0), (0, 1, 0)$ in
$(\mathbb{R}^3, \ell^4)$. -/
noncomputable def example5Foci : Fin 3 → PiLp 4 (fun _ : Fin 3 ↦ ℝ) :=
  ![WithLp.toLp 4 ![-1, 0, 0], WithLp.toLp 4 ![1, 0, 0], WithLp.toLp 4 ![0, 1, 0]]

private lemma piLp_four_fin3_dist (x y : PiLp 4 (fun _ : Fin 3 ↦ ℝ)) :
    dist x y = ((x 0 - y 0) ^ 4 + (x 1 - y 1) ^ 4 + (x 2 - y 2) ^ 4) ^ ((1 : ℝ) / 4) := by
  have htoReal : ((4 : ℝ≥0∞)).toReal = 4 := by simp
  have hp : (0 : ℝ) < ((4 : ℝ≥0∞)).toReal := by rw [htoReal]; norm_num
  rw [PiLp.dist_eq_sum hp, htoReal, Fin.sum_univ_three]
  simp only [Real.dist_eq, add_assoc]
  have hpow (a : ℝ) : |a| ^ (4 : ℝ) = a ^ (4 : ℕ) := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hpow, hpow, hpow]

/-- Example 2.5: $3$-ellipse equation on $(\mathbb{R}^3, \ell^4)$. -/
theorem mem_example5Ellipse_iff (p : PiLp 4 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) :
    p ∈ kEllipse example5Foci r ↔
      ((p 0 + 1) ^ 4 + (p 1) ^ 4 + (p 2) ^ 4) ^ ((1 : ℝ) / 4) +
        ((p 0 - 1) ^ 4 + (p 1) ^ 4 + (p 2) ^ 4) ^ ((1 : ℝ) / 4) +
        ((p 0) ^ 4 + (p 1 - 1) ^ 4 + (p 2) ^ 4) ^ ((1 : ℝ) / 4) = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_three]
  simp [piLp_four_fin3_dist, example5Foci, sub_neg_eq_add, add_assoc]

/-- Example 2.6: four foci $(2, 0), (0, 0), (0, 3), (-2, 0)$ in Euclidean
$\mathbb{R}^2$. -/
noncomputable def example6Foci : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![-2, 0]]

/-- Example 2.6: $4$-ellipse equation on Euclidean $\mathbb{R}^2$. -/
theorem mem_example6Ellipse_iff (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    p ∈ kEllipse example6Foci r ↔
      √((p 0 - 2) ^ 2 + (p 1) ^ 2) + √((p 0) ^ 2 + (p 1) ^ 2) +
        √((p 0) ^ 2 + (p 1 - 3) ^ 2) + √((p 0 + 2) ^ 2 + (p 1) ^ 2) = r := by
  rw [mem_kEllipse_iff, Fin.sum_univ_four]
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, example6Foci,
    sub_neg_eq_add, add_assoc]

end GeometricExamples

section Examples7To9

private lemma abs_three_foci_cases {a x r : ℝ} (ha : 0 ≤ a) :
    |x + a| + |x| + |x - a| = r ↔
      (x ≤ -a ∧ -3 * x = r) ∨ (-a < x ∧ x ≤ 0 ∧ 2 * a - x = r) ∨
        (0 < x ∧ x ≤ a ∧ 2 * a + x = r) ∨ (a < x ∧ 3 * x = r) := by
  by_cases h1 : x ≤ -a
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor
    · intro hsum; exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨_, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _⟩) <;> linarith
  · push Not at h1
    by_cases hx0 : x ≤ 0
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos hx0, abs_of_nonpos (by linarith)]
      constructor
      · intro hsum; exact Or.inr (Or.inl ⟨h1, hx0, by linarith⟩)
      · rintro (⟨hle, _⟩ | ⟨_, _, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _⟩) <;> linarith
    · push Not at hx0
      by_cases h2 : x ≤ a
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        constructor
        · intro hsum; exact Or.inr (Or.inr (Or.inl ⟨hx0, h2, by linarith⟩))
        · rintro (⟨hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, _, h⟩ | ⟨hlt, _⟩) <;> linarith
      · push Not at h2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        constructor
        · intro hsum; exact Or.inr (Or.inr (Or.inr ⟨h2, by linarith⟩))
        · rintro (⟨hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, h⟩) <;> linarith

/-- Example 2.7: piecewise self-mapping $Tx = x$ on $E$ and $Tx = z$ on
$X \setminus E$. -/
noncomputable def example7Map {X : Type*} (E : Set X) (z : X) (x : X) : X :=
  by
    classical
    exact if x ∈ E then x else z

/-- Example 2.7 & Remark 2.5: `example7Map` satisfies $(E_k 1)$, $(E_k 2)$,
$(E_k'' 2)$, fixes $E$, and satisfies $(E_k 3)$ whenever $d(x, z) \le h \, d(y, z)$ for all
$x \in E, y \notin E$ and some $h \in (0, 1/2)$. -/
theorem example7_satisfiesEk123 {X : Type*} [MetricSpace X] {k : ℕ}
    (foci : Fin k → X) (r : ℝ) (z : X)
    (hsep : ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r, dist x z ≤ h * dist y z) :
    SatisfiesEk1 (example7Map (kEllipse foci r) z) foci r ∧
      SatisfiesEk2 (example7Map (kEllipse foci r) z) foci r ∧
      SatisfiesEk3 (example7Map (kEllipse foci r) z) foci r ∧
      SatisfiesEkDoublePrime2 (example7Map (kEllipse foci r) z) foci r ∧
      IsFixedKEllipse (example7Map (kEllipse foci r) z) foci r := by
  have hfix : IsFixedKEllipse (example7Map (kEllipse foci r) z) foci r := by
    rw [isFixedKEllipse_iff]
    intro x hx
    classical
    unfold example7Map
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim
  obtain ⟨h1, h2⟩ := ek1_ek2_of_isFixedKEllipse hfix
  refine ⟨h1, h2, ?_, ekDoublePrime2_of_isFixedKEllipse hfix, hfix⟩
  rw [satisfiesEk3_iff]
  rcases hsep with ⟨h, hh, hbound⟩
  refine ⟨h, hh, fun x hx y hy ↦ ?_⟩
  have hTx : example7Map (kEllipse foci r) z x = x := hfix.apply_eq hx
  have hTy : example7Map (kEllipse foci r) z y = z := by
    classical
    unfold example7Map
    exact ite_eq_right_iff.mpr fun hmem ↦ (hy hmem).elim
  rw [hTx, hTy, dist_self, zero_add, dist_comm z y]
  exact hbound x hx y hy

/-- Subspace $\{-1, 1\} \cup (3, \infty) \subset \mathbb{R}$ showing that the pointwise
condition $2 d(x, z) < d(y, z)$ in Example 2.7 does not suffice for $(E_k 3)$. -/
abbrev Exmp7CounterSet : Set ℝ := {-1, 1} ∪ Set.Ioi 3

/-- Foci $(-1, 1)$ in `Exmp7CounterSet`. -/
noncomputable def exmp7CounterFoci : Fin 2 → Exmp7CounterSet :=
  ![⟨-1, by simp [Exmp7CounterSet]⟩, ⟨1, by simp [Exmp7CounterSet]⟩]

/-- Witness point $z = -1$ in `Exmp7CounterSet`. -/
noncomputable def exmp7CounterZ : Exmp7CounterSet :=
  ⟨-1, by simp [Exmp7CounterSet]⟩

/-- Counterexample for Example 2.7: on `Exmp7CounterSet` with $E[-1, 1; 2] = \{-1, 1\}$ and
$z = -1$, the pointwise inequality $2 d(x, z) < d(y, z)$ holds for all $x \in E$ and
$y \in X \setminus E$, yet `example7Map` fails $(E_k 3)$ (no uniform $h < 1/2$ exists). -/
theorem example7_pointwise_not_suff_ek3 :
    (∀ x ∈ kEllipse exmp7CounterFoci 2, ∀ y ∉ kEllipse exmp7CounterFoci 2,
      2 * dist x exmp7CounterZ < dist y exmp7CounterZ) ∧
      ¬ SatisfiesEk3 (example7Map (kEllipse exmp7CounterFoci 2) exmp7CounterZ)
        exmp7CounterFoci 2 := by
  have hE :
      kEllipse exmp7CounterFoci 2 =
        {⟨-1, by simp [Exmp7CounterSet]⟩, ⟨1, by simp [Exmp7CounterSet]⟩} := by
    ext ⟨x, hxX⟩
    rw [exmp7CounterFoci, kEllipse_two_iff]
    simp only [Subtype.dist_eq, Real.dist_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.mk.injEq]
    simp only [Exmp7CounterSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ioi] at hxX
    rcases hxX with (hx | hx) | hx3
    · subst hx; norm_num
    · subst hx; norm_num
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      refine ⟨fun h ↦ by linarith, ?_⟩
      rintro (rfl | rfl) <;> linarith
  refine ⟨?_, ?_⟩
  · rw [hE]
    rintro x (rfl | rfl) ⟨y, hyX⟩ hy
    · simp only [Subtype.dist_eq, Real.dist_eq, sub_self, abs_zero, mul_zero, exmp7CounterZ]
      exact abs_pos.mpr fun hEq ↦ hy (by left; exact Subtype.ext (by linarith))
    · simp only [Exmp7CounterSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Ioi] at hyX
      rcases hyX with (hy' | hy') | hy3
      · exfalso; apply hy; left; exact Subtype.ext hy'
      · exfalso; apply hy; right; exact Subtype.ext hy'
      · simp only [Subtype.dist_eq, Real.dist_eq, exmp7CounterZ]
        rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
        linarith
  · rw [satisfiesEk3_iff, hE]
    rintro ⟨h, ⟨hh0, hhhalf⟩, hbound⟩
    have hyval : 3 < 1 + 1 / h := by
      have : (2 : ℝ) < 1 / h := (lt_div_iff₀ hh0).mpr (by linarith)
      linarith
    let x₁ : Exmp7CounterSet := ⟨1, by simp [Exmp7CounterSet]⟩
    let y₀ : Exmp7CounterSet := ⟨1 + 1 / h, Or.inr hyval⟩
    have hy₀ : y₀ ∉ ({⟨-1, by simp [Exmp7CounterSet]⟩, x₁} : Set Exmp7CounterSet) := by
      rintro (h1 | h1) <;>
        have hval := congrArg Subtype.val h1 <;> dsimp [y₀, x₁] at hval <;> linarith
    have hle := hbound x₁ (by simp [x₁]) y₀ hy₀
    have hTx₁ : example7Map ({⟨-1, by simp [Exmp7CounterSet]⟩, x₁}) exmp7CounterZ x₁ = x₁ := by
      unfold example7Map
      split_ifs with hm
      · rfl
      · exact (hm (by simp [x₁])).elim
    have hTy₀ :
        example7Map ({⟨-1, by simp [Exmp7CounterSet]⟩, x₁}) exmp7CounterZ y₀ =
          exmp7CounterZ := by
      unfold example7Map
      split_ifs
      rfl
    rw [hTx₁, hTy₀, dist_self, zero_add] at hle
    simp only [Subtype.dist_eq, Real.dist_eq, x₁, y₀, exmp7CounterZ] at hle
    rw [abs_of_nonneg (by norm_num), abs_of_neg (by linarith)] at hle
    have hmul : h * (1 / h) = 1 := mul_one_div_cancel (ne_of_gt hh0)
    nlinarith

/-- Example 2.8 & Remark 2.5: `piecewisePairMap` on $E_1 \cup E_2$ satisfies
$(E_k 1)$, $(E_k 2)$, $(E_k' 1)$, $(E_k' 2)$, $(E_k'' 2)$ for both $E_1$ and $E_2$, fixes both,
and fails $(E_k 3)$ and $(E_k' 3)$ when $E_2 \setminus E_1$ is nonempty and $E_1$ is nonempty. -/
theorem example8_fixes_both_not_ek3 {X : Type*} [MetricSpace X] {k : ℕ}
    (foci₁ foci₂ : Fin k → X) (r₁ r₂ : ℝ) (z : X)
    {x₀ y₀ : X} (hx₀ : x₀ ∈ kEllipse foci₁ r₁)
    (hy₀ : y₀ ∈ kEllipse foci₂ r₂ \ kEllipse foci₁ r₁) :
    let T := piecewisePairMap (kEllipse foci₁ r₁) (kEllipse foci₂ r₂) z
    SatisfiesEk1 T foci₁ r₁ ∧ SatisfiesEk2 T foci₁ r₁ ∧
    SatisfiesEkPrime1 T foci₁ r₁ ∧ SatisfiesEkPrime2 T foci₁ r₁ ∧
    SatisfiesEkDoublePrime2 T foci₁ r₁ ∧
    SatisfiesEk1 T foci₂ r₂ ∧ SatisfiesEk2 T foci₂ r₂ ∧
    SatisfiesEkPrime1 T foci₂ r₂ ∧ SatisfiesEkPrime2 T foci₂ r₂ ∧
    SatisfiesEkDoublePrime2 T foci₂ r₂ ∧
    IsFixedKEllipse T foci₁ r₁ ∧ IsFixedKEllipse T foci₂ r₂ ∧
    ¬ SatisfiesEk3 T foci₁ r₁ ∧ ¬ SatisfiesEkPrime3 T foci₁ r₁ := by
  intro T
  have hfix₁ : IsFixedKEllipse T foci₁ r₁ := by
    rw [isFixedKEllipse_iff]
    exact fun x hx ↦ piecewisePairMap_of_mem (Or.inl hx)
  have hfix₂ : IsFixedKEllipse T foci₂ r₂ := by
    rw [isFixedKEllipse_iff]
    exact fun x hx ↦ piecewisePairMap_of_mem (Or.inr hx)
  obtain ⟨h1, h2⟩ := ek1_ek2_of_isFixedKEllipse hfix₁
  obtain ⟨hp1, hp2⟩ := ekPrime1_ekPrime2_of_isFixedKEllipse hfix₁
  obtain ⟨h1', h2'⟩ := ek1_ek2_of_isFixedKEllipse hfix₂
  obtain ⟨hp1', hp2'⟩ := ekPrime1_ekPrime2_of_isFixedKEllipse hfix₂
  refine ⟨h1, h2, hp1, hp2, ekDoublePrime2_of_isFixedKEllipse hfix₁,
    h1', h2', hp1', hp2', ekDoublePrime2_of_isFixedKEllipse hfix₂, hfix₁, hfix₂, ?_, ?_⟩
  · rw [satisfiesEk3_iff]
    rintro ⟨h, _, hbound⟩
    have hle := hbound x₀ hx₀ y₀ hy₀.2
    rw [hfix₁.apply_eq hx₀, hfix₂.apply_eq hy₀.1, dist_self, dist_self, add_zero, mul_zero,
      dist_le_zero] at hle
    exact hy₀.2 (hle ▸ hx₀)
  · rw [satisfiesEkPrime3_iff]
    rintro ⟨h, ⟨_, hh1⟩, hbound⟩
    have hle := hbound x₀ hx₀ y₀ hy₀.2
    rw [hfix₁.apply_eq hx₀, hfix₂.apply_eq hy₀.1, dist_comm y₀ x₀] at hle
    have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun heq ↦ hy₀.2 (heq ▸ hx₀)
    nlinarith

/-- Sharpness of `hy₀` in Example 2.8: when $E_2 \subseteq E_1$, `piecewisePairMap` coincides
with `example7Map E₁ z` and therefore still satisfies $(E_k 3)$ under `hsep`. -/
theorem example8_degenerate_satisfiesEk3 {X : Type*} [MetricSpace X] {k : ℕ}
    (foci₁ foci₂ : Fin k → X) (r₁ r₂ : ℝ) (z : X)
    (hsub : kEllipse foci₂ r₂ ⊆ kEllipse foci₁ r₁)
    (hsep : ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ x ∈ kEllipse foci₁ r₁, ∀ y ∉ kEllipse foci₁ r₁, dist x z ≤ h * dist y z) :
    SatisfiesEk3 (piecewisePairMap (kEllipse foci₁ r₁) (kEllipse foci₂ r₂) z) foci₁ r₁ := by
  have heq : piecewisePairMap (kEllipse foci₁ r₁) (kEllipse foci₂ r₂) z =
      example7Map (kEllipse foci₁ r₁) z := by
    ext x
    classical
    unfold example7Map
    by_cases hx : x ∈ kEllipse foci₁ r₁
    · rw [piecewisePairMap_of_mem (Or.inl hx), ite_eq_left_iff.mpr (fun hnot ↦ (hnot hx).elim)]
    · have hxnot : x ∉ kEllipse foci₁ r₁ ∪ kEllipse foci₂ r₂ := by
        rintro (h1 | h2)
        · exact hx h1
        · exact hx (hsub h2)
      rw [piecewisePairMap_of_not_mem hxnot, ite_eq_right_iff.mpr (fun hmem ↦ (hx hmem).elim)]
  rw [heq]
  exact (example7_satisfiesEk123 foci₁ r₁ z hsep).2.2.1

/-- Helper evaluating the $3$-ellipse $E[-1, 0, 1; 9] = \{-3, 3\}$ on $\mathbb{R}$. -/
theorem example9Ellipse_eq :
    kEllipse (![(-1 : ℝ), 0, 1]) 9 = {-3, 3} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_three_foci_cases (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; constructor <;> norm_num
    · right; right; right; constructor <;> norm_num

/-- Example 2.9 (map $T$): $Tx = 0$ on $\{-3, 3\}$ and $Tx = -3$ otherwise. -/
noncomputable def example9MapT (x : ℝ) : ℝ :=
  if x ∈ ({-3, 3} : Set ℝ) then 0 else -3

/-- Example 2.9 (map $S$): $Sx = 5$ on $\{-3, 3\}$ and $Sx = 0$ otherwise. -/
noncomputable def example9MapS (x : ℝ) : ℝ :=
  if x ∈ ({-3, 3} : Set ℝ) then 5 else 0

/-- Remark 2.5 (map $H$): $Hx = 10$ on $\{-3, 3\}$ and $Hx = 0$ otherwise. -/
noncomputable def remark5MapH (x : ℝ) : ℝ :=
  if x ∈ ({-3, 3} : Set ℝ) then 10 else 0

/-- Example 2.9 & Remark 2.5: `example9MapT` satisfies $(E_k 1)$ and
$(E_k' 2)$, fails $(E_k 2)$ and $(E_k' 1)$, and does not fix $E[-1, 0, 1; 9]$. -/
theorem example9MapT_ek1_not_ek2 :
    SatisfiesEk1 example9MapT (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ SatisfiesEk2 example9MapT (![(-1 : ℝ), 0, 1]) 9 ∧
      SatisfiesEkPrime2 example9MapT (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ SatisfiesEkPrime1 example9MapT (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ IsFixedKEllipse example9MapT (![(-1 : ℝ), 0, 1]) 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesEk1_iff, example9Ellipse_eq]
    rintro x (rfl | rfl) <;>
      simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapT] <;> norm_num
  · rw [satisfiesEk2_iff, example9Ellipse_eq]
    intro h2
    have hle := h2 3 (by simp)
    simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapT] at hle
    norm_num at hle
  · rw [satisfiesEkPrime2_iff, example9Ellipse_eq]
    rintro x (rfl | rfl) <;>
      simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapT] <;> norm_num
  · rw [satisfiesEkPrime1_iff, example9Ellipse_eq]
    intro hp1
    have hle := hp1 3 (by simp)
    simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapT] at hle
    norm_num at hle
  · rw [isFixedKEllipse_iff, example9Ellipse_eq]
    intro hfix
    have h3 := hfix 3 (by simp)
    simp [example9MapT] at h3

/-- Example 2.9 (map $S$): `example9MapS` satisfies $(E_k 2)$, fails
$(E_k 1)$, and does not fix $E[-1, 0, 1; 9]$. -/
theorem example9MapS_ek2_not_ek1 :
    SatisfiesEk2 example9MapS (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ SatisfiesEk1 example9MapS (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ IsFixedKEllipse example9MapS (![(-1 : ℝ), 0, 1]) 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesEk2_iff, example9Ellipse_eq]
    rintro x (rfl | rfl) <;>
      simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapS] <;> norm_num
  · rw [satisfiesEk1_iff, example9Ellipse_eq]
    intro h1
    have hle := h1 3 (by simp)
    simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, example9MapS] at hle
    norm_num at hle
  · rw [isFixedKEllipse_iff, example9Ellipse_eq]
    intro hfix
    have h3 := hfix 3 (by simp)
    simp [example9MapS] at h3

/-- Remark 2.5 (map $H$): `remark5MapH` satisfies $(E_k' 1)$ and fails
$(E_k' 2)$ for $E[-1, 0, 1; 9]$. -/
theorem remark5MapH_ekPrime1_not_ekPrime2 :
    SatisfiesEkPrime1 remark5MapH (![(-1 : ℝ), 0, 1]) 9 ∧
      ¬ SatisfiesEkPrime2 remark5MapH (![(-1 : ℝ), 0, 1]) 9 := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesEkPrime1_iff, example9Ellipse_eq]
    rintro x (rfl | rfl) <;>
      simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, remark5MapH] <;> norm_num
  · rw [satisfiesEkPrime2_iff, example9Ellipse_eq]
    intro hp2
    have hle := hp2 3 (by simp)
    simp [focusDistSum_apply, Fin.sum_univ_three, Real.dist_eq, remark5MapH] at hle
    norm_num at hle

end Examples7To9

section Examples10To13

/-- Example 2.10: six-point metric space $\{-4, -1, 0, 1, 2, 18\} \subset
\mathbb{R}$. -/
abbrev Exmp4Set : Set ℝ := {-4, -1, 0, 1, 2, 18}

/-- Foci $(-1, 0, 1, 2)$ in `Exmp4Set`. -/
noncomputable def exmp4Foci : Fin 4 → Exmp4Set :=
  ![⟨-1, by simp [Exmp4Set]⟩, ⟨0, by simp [Exmp4Set]⟩,
    ⟨1, by simp [Exmp4Set]⟩, ⟨2, by simp [Exmp4Set]⟩]

/-- Self-mapping $T$ in Example 2.10. -/
noncomputable def exmp4Map (x : Exmp4Set) : Exmp4Set :=
  if x.1 = -1 then ⟨0, by simp [Exmp4Set]⟩ else ⟨-4, by simp [Exmp4Set]⟩

/-- Example 2.10: $E[-1, 0, 1, 2; 18] = \{-4\}$ in $\{-4, -1, 0, 1, 2, 18\}$. -/
theorem example10Ellipse_eq :
    kEllipse exmp4Foci 18 = {⟨-4, by simp [Exmp4Set]⟩} := by
  ext ⟨x, hxX⟩
  rw [exmp4Foci, kEllipse_four_iff]
  simp only [Subtype.dist_eq, Real.dist_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  simp only [Exmp4Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hxX
  rcases hxX with hx | hx | hx | hx | hx | hx <;> subst hx <;> norm_num

/-- Example 2.10: `exmp4Map` satisfies $(E_k' 1)$ and $(E_k' 2)$, fixes
$E[-1, 0, 1, 2; 18] = \{-4\}$, and has $\mathrm{Fix}(T) = \{-4\}$ (so $E[-1, 0, 1, 2; 18]$ is
its unique nonempty fixed $4$-ellipse). -/
theorem example10Map_ekPrime12_unique_nonempty :
    SatisfiesEkPrime1 exmp4Map exmp4Foci 18 ∧
      SatisfiesEkPrime2 exmp4Map exmp4Foci 18 ∧
      IsFixedKEllipse exmp4Map exmp4Foci 18 ∧
      Function.fixedPoints exmp4Map = kEllipse exmp4Foci 18 := by
  have hfix : IsFixedKEllipse exmp4Map exmp4Foci 18 := by
    rw [isFixedKEllipse_iff, example10Ellipse_eq]
    rintro x rfl
    simp [exmp4Map]
  obtain ⟨hp1, hp2⟩ := ekPrime1_ekPrime2_of_isFixedKEllipse hfix
  refine ⟨hp1, hp2, hfix, ?_⟩
  rw [example10Ellipse_eq]
  ext ⟨x, hxX⟩
  simp only [Function.mem_fixedPoints_iff, exmp4Map, Set.mem_singleton_iff, Subtype.mk.injEq]
  simp only [Exmp4Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hxX
  rcases hxX with hx | hx | hx | hx | hx | hx <;> subst hx <;> norm_num

/-- Example 2.10: disproof of $(E_k' 3)$ at $x = -4 \in E, y = -1 \notin E$,
where $d(T(-4), T(-1)) = 4 > \frac{1}{2}(d(T(-4), -1) + d(T(-1), -4)) = \frac{7}{2}$. -/
theorem not_satisfiesEkPrime3_exmp4 :
    ¬ SatisfiesEkPrime3 exmp4Map exmp4Foci 18 := by
  rw [satisfiesEkPrime3_iff, example10Ellipse_eq]
  rintro ⟨h, ⟨_, hh1⟩, hbound⟩
  let x₀ : Exmp4Set := ⟨-4, by simp [Exmp4Set]⟩
  let y₀ : Exmp4Set := ⟨-1, by simp [Exmp4Set]⟩
  have hy₀ : y₀ ∉ ({x₀} : Set Exmp4Set) := by simp [x₀, y₀]
  have hle := hbound x₀ rfl y₀ hy₀
  simp only [Subtype.dist_eq, Real.dist_eq, exmp4Map, x₀, y₀] at hle
  norm_num at hle
  nlinarith

/-- Example 2.11: five-point metric space $\{-1, 0, 1, 4, 12\} \subset
\mathbb{R}$. -/
abbrev Exmp5Set : Set ℝ := {-1, 0, 1, 4, 12}

/-- Foci $(-1, 0, 1)$ in `Exmp5Set`. -/
noncomputable def exmp5Foci : Fin 3 → Exmp5Set :=
  ![⟨-1, by simp [Exmp5Set]⟩, ⟨0, by simp [Exmp5Set]⟩, ⟨1, by simp [Exmp5Set]⟩]

/-- Constant map $Tx = 4$ in Example 2.11. -/
noncomputable def exmp5Map (_ : Exmp5Set) : Exmp5Set :=
  ⟨4, by simp [Exmp5Set]⟩

/-- Example 2.11: $E[-1, 0, 1; 12] = \{4\}$ in $\{-1, 0, 1, 4, 12\}$. -/
theorem example11Ellipse_eq :
    kEllipse exmp5Foci 12 = {⟨4, by simp [Exmp5Set]⟩} := by
  ext ⟨x, hxX⟩
  rw [exmp5Foci, kEllipse_three_iff]
  simp only [Subtype.dist_eq, Real.dist_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  simp only [Exmp5Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hxX
  rcases hxX with hx | hx | hx | hx | hx <;> subst hx <;> norm_num

/-- Example 2.11: constant map $Tx = 4$ satisfies $(E_k''' 1)$–$(E_k''' 4)$
and has $\mathrm{Fix}(T) = E[-1, 0, 1; 12] = \{4\}$. -/
theorem example11Map_ekTriplePrime :
    SatisfiesEkTriplePrime1 exmp5Map exmp5Foci 12 ∧
      SatisfiesEkTriplePrime2 exmp5Map exmp5Foci 12 ∧
      SatisfiesEkTriplePrime3 exmp5Map exmp5Foci 12 ∧
      SatisfiesEkTriplePrime4 exmp5Map exmp5Foci 12 ∧
      IsFixedKEllipse exmp5Map exmp5Foci 12 ∧
      Function.fixedPoints exmp5Map = kEllipse exmp5Foci 12 := by
  have h1 : SatisfiesEkTriplePrime1 exmp5Map exmp5Foci 12 := by
    rw [satisfiesEkTriplePrime1_iff, example11Ellipse_eq]
    rintro x rfl
    simp [focusDistSum_apply, Fin.sum_univ_three, Subtype.dist_eq, Real.dist_eq,
      exmp5Foci, exmp5Map]
    norm_num
  have h2 : SatisfiesEkTriplePrime2 exmp5Map exmp5Foci 12 := by
    rw [satisfiesEkTriplePrime2_iff, example11Ellipse_eq]
    rintro x rfl y rfl hne
    exact (hne rfl).elim
  have h3 : SatisfiesEkTriplePrime3 exmp5Map exmp5Foci 12 := by
    rw [satisfiesEkTriplePrime3_iff, example11Ellipse_eq]
    rintro x rfl y rfl
    simp [exmp5Map]
  have h4 : SatisfiesEkTriplePrime4 exmp5Map exmp5Foci 12 := by
    rw [satisfiesEkTriplePrime4_iff, example11Ellipse_eq]
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro x rfl y _
    simp [Subtype.dist_eq, Real.dist_eq, exmp5Map]
  refine ⟨h1, h2, h3, h4, isFixedKEllipse_of_ekTriplePrime h1 h2 h3, ?_⟩
  exact fixedPoints_eq_kEllipse_of_ekTriplePrime h1 h2 h3 h4
    ⟨⟨4, by simp [Exmp5Set]⟩, by simp [example11Ellipse_eq]⟩

/-- Example 2.12: metric subspace $\{-2, -1\} \cup [0, \infty) \subset
\mathbb{R}$. -/
abbrev Exmp6Set : Set ℝ := {-2, -1} ∪ Set.Ici 0

/-- Foci $(-2, 0, 2)$ in `Exmp6Set`. -/
noncomputable def exmp6Foci : Fin 3 → Exmp6Set :=
  ![⟨-2, by simp [Exmp6Set]⟩, ⟨0, by simp [Exmp6Set]⟩, ⟨2, by simp [Exmp6Set]⟩]

/-- Alternate foci $(-1, 0, 1)$ in `Exmp6Set`. -/
noncomputable def exmp6AltFoci : Fin 3 → Exmp6Set :=
  ![⟨-1, by simp [Exmp6Set]⟩, ⟨0, by simp [Exmp6Set]⟩, ⟨1, by simp [Exmp6Set]⟩]

/-- Self-mapping $T$ in Example 2.12. -/
noncomputable def exmp6Map (x : Exmp6Set) : Exmp6Set :=
  if 0 ≤ x.1 then x else ⟨0, by simp [Exmp6Set]⟩

/-- Example 2.12: $E[-2, 0, 2; 21] = \{7\}$ in $\{-2, -1\} \cup [0, \infty)$. -/
theorem example12Ellipse_eq :
    kEllipse exmp6Foci 21 = {⟨7, by simp [Exmp6Set]⟩} := by
  ext ⟨x, hxX⟩
  rw [exmp6Foci, kEllipse_three_iff]
  simp only [Subtype.dist_eq, Real.dist_eq, sub_neg_eq_add, sub_zero,
    Set.mem_singleton_iff, Subtype.mk.injEq]
  simp only [Exmp6Set, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici] at hxX
  rcases hxX with (hx | hx) | hx0
  · subst hx; norm_num
  · subst hx; norm_num
  · have ha1 : |x + 2| = x + 2 := abs_of_nonneg (by linarith)
    have ha2 : |x| = x := abs_of_nonneg hx0
    rw [ha1, ha2]
    by_cases hx2 : x ≤ 2
    · rw [abs_of_nonpos (by linarith)]
      constructor <;> intro h <;> linarith
    · push Not at hx2
      rw [abs_of_nonneg (by linarith)]
      constructor <;> intro h <;> linarith

/-- Example 2.12: `exmp6Map` satisfies $(E_k''' 1)$–$(E_k''' 3)$, fixes
both $E[-2, 0, 2; 21]$ and $E[-1, 0, 1; 21]$, and fails $(E_k''' 4)$. -/
theorem example12Map_ekTriplePrime123_not_4 :
    SatisfiesEkTriplePrime1 exmp6Map exmp6Foci 21 ∧
      SatisfiesEkTriplePrime2 exmp6Map exmp6Foci 21 ∧
      SatisfiesEkTriplePrime3 exmp6Map exmp6Foci 21 ∧
      ¬ SatisfiesEkTriplePrime4 exmp6Map exmp6Foci 21 ∧
      IsFixedKEllipse exmp6Map exmp6Foci 21 ∧
      IsFixedKEllipse exmp6Map exmp6AltFoci 21 := by
  have h1 : SatisfiesEkTriplePrime1 exmp6Map exmp6Foci 21 := by
    rw [satisfiesEkTriplePrime1_iff, example12Ellipse_eq]
    rintro x rfl
    simp [focusDistSum_apply, Fin.sum_univ_three, Subtype.dist_eq, Real.dist_eq,
      exmp6Foci, exmp6Map]
    norm_num
  have h2 : SatisfiesEkTriplePrime2 exmp6Map exmp6Foci 21 := by
    rw [satisfiesEkTriplePrime2_iff, example12Ellipse_eq]
    rintro x rfl y rfl hne
    exact (hne rfl).elim
  have h3 : SatisfiesEkTriplePrime3 exmp6Map exmp6Foci 21 := by
    rw [satisfiesEkTriplePrime3_iff, example12Ellipse_eq]
    rintro x rfl y rfl
    simp [exmp6Map]
  refine ⟨h1, h2, h3, ?_, isFixedKEllipse_of_ekTriplePrime h1 h2 h3, ?_⟩
  · rw [satisfiesEkTriplePrime4_iff, example12Ellipse_eq]
    rintro ⟨h, ⟨_, hh1⟩, hbound⟩
    let x₇ : Exmp6Set := ⟨7, by simp [Exmp6Set]⟩
    let y₀ : Exmp6Set := ⟨0, by simp [Exmp6Set]⟩
    have hy₀ : y₀ ∉ ({x₇} : Set Exmp6Set) := by simp [x₇, y₀]
    have hle := hbound x₇ rfl y₀ hy₀
    simp [Subtype.dist_eq, Real.dist_eq, exmp6Map, x₇, y₀] at hle
    linarith
  · rw [isFixedKEllipse_iff]
    rintro ⟨x, hxX⟩ hx
    rw [exmp6AltFoci, kEllipse_three_iff] at hx
    simp only [Exmp6Set, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ici] at hxX
    rcases hxX with (hx' | hx') | hx0
    · subst hx'; simp [Subtype.dist_eq, Real.dist_eq] at hx; norm_num at hx
    · subst hx'; simp [Subtype.dist_eq, Real.dist_eq] at hx; norm_num at hx
    · simp [exmp6Map, hx0]

/-- Example 2.13: $E[-2, 0, 2; 27] = \{-9, 9\}$ on $\mathbb{R}$. -/
theorem example13Ellipse_eq :
    kEllipse (![(-2 : ℝ), 0, 2]) 27 = {-9, 9} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_three_foci_cases (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; constructor <;> norm_num
    · right; right; right; constructor <;> norm_num

/-- Example 2.13 (prose variant): $E[-1, 0, 1; 27] = \{-9, 9\}$ on $\mathbb{R}$. -/
theorem example13AltEllipse_eq :
    kEllipse (![(-1 : ℝ), 0, 1]) 27 = {-9, 9} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_three_foci_cases (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; constructor <;> norm_num
    · right; right; right; constructor <;> norm_num

/-- Example 2.13: $Tx = x$ on $\{-9, 9\}$ and $Tx = \frac{1}{x + 1}$
otherwise. -/
noncomputable def example13Map (x : ℝ) : ℝ :=
  if x ∈ ({-9, 9} : Set ℝ) then x else 1 / (x + 1)

/-- Example 2.13: `example13Map` fixes $E[-2, 0, 2; 27] = \{-9, 9\}$ and
fails $(E_k''' 2)$. -/
theorem example13Map_fixes_not_ekTriplePrime2 :
    IsFixedKEllipse example13Map (![(-2 : ℝ), 0, 2]) 27 ∧
      ¬ SatisfiesEkTriplePrime2 example13Map (![(-2 : ℝ), 0, 2]) 27 := by
  refine ⟨?_, ?_⟩
  · rw [isFixedKEllipse_iff, example13Ellipse_eq]
    rintro x (rfl | rfl) <;> simp [example13Map]
  · rw [satisfiesEkTriplePrime2_iff, example13Ellipse_eq]
    intro h2
    have hgt := h2 (-9) (by simp) 9 (by simp) (by norm_num)
    simp [Real.dist_eq, example13Map] at hgt
    norm_num at hgt

end Examples10To13

end Papers.arxiv_2112_10204
