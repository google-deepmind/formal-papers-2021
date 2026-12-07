module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Other special cases of a
   square problem", arXiv:2111.02888 (v2), https://arxiv.org/abs/2111.02888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.RationalDistanceSquare
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Preliminary Divisibility Properties, Diagonal Avoidance, and Midline Impossibility (Lemma 2)

This module formalizes Section 1 (*Preliminary knowledge*) and the foundational parity,
divisibility, and midline properties of Section 2 (*Our researches*) of Yasushi Ieno,
*Other special cases of a square problem* (`arXiv:2111.02888v2`,
`square_problem_02.tex`, lines 52–100):

1. **Euclidean-to-integer reformulation (Section 1)**: a point $P \in [0, 1]^2 \subset \mathbb{R}^2$
   with four rational Euclidean distances to $(0, 0), (0, 1), (1, 1), (1, 0)$ necessarily has
   rational coordinates $(P_0, P_1) \in \mathbb{Q}^2$ and is equivalent to
   `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint`,
   `PaperLib.Diophantine.IsRationalDistanceSquare`, and
   `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`.
2. **Parity, diagonal avoidance, and modulo-$4$, modulo-$3$, and modulo-$12$ divisibility**:
   - In any right triangle with integer sides $a^2 + b^2 = c^2$, $a$ and $b$ cannot both be odd; if
     $a$ is odd, then $4 \mid b$; and at least one of $a$ or $b$ is divisible by $3$.
   - For any primitive solution $(x, y, z)$, $z$ is even and one of $x, y$ is odd while the other is
     even; in particular $P(x, y)$ cannot lie on the diagonals $x = y$ or $x = z - y$.
   - Under the standing parity normalization $x \equiv 1 \pmod{2}$ (`square_problem_02.tex:67–99`),
     $y$ and $z - y$ are multiples of $4$, $x$ and $z - x$ are odd integers, $4 \mid z$, $3 \mid z$,
     and hence $12 \mid z$.
   - Scaled Euclid parametrization $x = k(u^2 - v^2)$, $y = 2 k u v$ (with $k > 0$ odd,
     $0 < v < u$, $\gcd(u, v) = 1$, and $u, v$ of opposite parity) for all four corner triangles.
3. **Lemma 2** (`lemma2_not_on_midline`, `rationalDistanceSquareSideRatioConjecture_two`,
   `square_problem_02.tex:75–78`): on the midlines of a square with integer side-width ($2 x = z$ or
   $2 y = z$), no point has four integer distances to the vertices.

## Main declarations

- `Papers.arxiv_2111_02888.exists_euclidean_unitSquare_rational_distances_iff`,
  `Papers.arxiv_2111_02888.exists_euclidean_unitSquare_rational_distances_iff_primitive`:
  equivalence between Euclidean $[0, 1]^2 \subset \mathbb{R}^2$ rational-distance points and
  rational/primitive-integer square configurations.
- `Papers.arxiv_2111_02888.not_both_odd_of_isSquare_sq_add_sq`,
  `Papers.arxiv_2111_02888.four_dvd_of_odd_of_isSquare_sq_add_sq`,
  `Papers.arxiv_2111_02888.three_dvd_or_three_dvd_of_isSquare_sq_add_sq`:
  modulo-$4$, modulo-$8$, and modulo-$3$ leg divisibility for integral right triangles.
- `Papers.arxiv_2111_02888.even_z_and_odd_even_of_isPrimitive`,
  `Papers.arxiv_2111_02888.four_dvd_y_of_odd_x`,
  `Papers.arxiv_2111_02888.four_dvd_sub_y_of_odd_x`,
  `Papers.arxiv_2111_02888.four_dvd_z_of_odd_x`,
  `Papers.arxiv_2111_02888.three_dvd_z_of_isRationalDistanceSquare`,
  `Papers.arxiv_2111_02888.three_dvd_z_of_isPrimitive`,
  `Papers.arxiv_2111_02888.twelve_dvd_z_of_isPrimitive_of_odd_x`,
  `Papers.arxiv_2111_02888.exists_scaled_euclid_of_odd_leg`:
  Section 2 parity, modulo-$12$ divisibility of $z$, and scaled Euclid parametrization.
- `Papers.arxiv_2111_02888.not_on_diagonal`,
  `Papers.arxiv_2111_02888.lemma2_not_on_midline`,
  `Papers.arxiv_2111_02888.rationalDistanceSquareSideRatioConjecture_two`:
  diagonal and midline impossibility (Lemma 2).

## Source correspondence

- `square_problem_02.tex`:
  - Section 1 (`lines 52–62`): `exists_euclidean_unitSquare_rational_distances_iff`,
    `exists_euclidean_unitSquare_rational_distances_iff_primitive`,
    `PaperLib.Diophantine.IsRationalDistanceSquare`,
    `PaperLib.Diophantine.IsPrimitiveRationalDistanceSquare`,
    `PaperLib.Diophantine.exists_isRationalDistanceSquare_iff_exists_primitive`.
  - Section 2 preamble (`lines 65–70, 84–99`):
    `not_both_odd_of_isSquare_sq_add_sq`, `four_dvd_of_odd_of_isSquare_sq_add_sq`,
    `three_dvd_or_three_dvd_of_isSquare_sq_add_sq`, `not_on_diagonal`,
    `even_z_and_odd_even_of_isPrimitive`, `four_dvd_y_of_odd_x`, `four_dvd_sub_y_of_odd_x`,
    `four_dvd_z_of_odd_x`, `three_dvd_z_of_isRationalDistanceSquare`,
    `three_dvd_z_of_isPrimitive`, `twelve_dvd_z_of_isPrimitive_of_odd_x`,
    `exists_scaled_euclid_of_odd_leg`.
  - **Lemma 2** (`lines 75–78`): `lemma2_not_on_midline`,
    `rationalDistanceSquareSideRatioConjecture_two`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

/-! ### Section 1: Euclidean unit-square equivalence -/

private lemma r2_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- **Section 1 Euclidean unit-square equivalence** (`square_problem_02.tex:30, 46, 54–61`):
there exists a point $P \in [0, 1]^2 \subset \mathbb{R}^2$ whose Euclidean distances to the four
vertices $(0, 0), (0, 1), (1, 1), (1, 0)$ are all rational if and only if there exists a rational
unit-square point `PaperLib.Diophantine.IsUnitSquareRationalDistancePoint x y`. -/
theorem exists_euclidean_unitSquare_rational_distances_iff :
    (∃ P : EuclideanSpace ℝ (Fin 2),
      0 ≤ P 0 ∧ P 0 ≤ 1 ∧ 0 ≤ P 1 ∧ P 1 ≤ 1 ∧
        (∃ d₁ : ℚ, dist P !₂[0, 0] = (d₁ : ℝ)) ∧
        (∃ d₂ : ℚ, dist P !₂[0, 1] = (d₂ : ℝ)) ∧
        (∃ d₃ : ℚ, dist P !₂[1, 1] = (d₃ : ℝ)) ∧
        (∃ d₄ : ℚ, dist P !₂[1, 0] = (d₄ : ℝ))) ↔
      ∃ x y : ℚ, IsUnitSquareRationalDistancePoint x y := by
  constructor
  · rintro ⟨P, h0l, h0u, h1l, h1u, ⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, ⟨d₃, hd₃⟩, ⟨d₄, hd₄⟩⟩
    have hsq₁ : P 0 ^ 2 + P 1 ^ 2 = (d₁ : ℝ) ^ 2 := by
      have := r2_dist_sq P !₂[0, 0]
      rw [hd₁] at this
      simpa using this.symm
    have hsq₂ : P 0 ^ 2 + (1 - P 1) ^ 2 = (d₂ : ℝ) ^ 2 := by
      have := r2_dist_sq P !₂[0, 1]
      rw [hd₂] at this
      have hsub : (P 1 - 1) ^ 2 = (1 - P 1) ^ 2 := by ring
      simpa [hsub] using this.symm
    have hsq₃ : (1 - P 0) ^ 2 + (1 - P 1) ^ 2 = (d₃ : ℝ) ^ 2 := by
      have := r2_dist_sq P !₂[1, 1]
      rw [hd₃] at this
      have hsub0 : (P 0 - 1) ^ 2 = (1 - P 0) ^ 2 := by ring
      have hsub1 : (P 1 - 1) ^ 2 = (1 - P 1) ^ 2 := by ring
      simpa [hsub0, hsub1] using this.symm
    have hsq₄ : (1 - P 0) ^ 2 + P 1 ^ 2 = (d₄ : ℝ) ^ 2 := by
      have := r2_dist_sq P !₂[1, 0]
      rw [hd₄] at this
      have hsub0 : (P 0 - 1) ^ 2 = (1 - P 0) ^ 2 := by ring
      simpa [hsub0] using this.symm
    let x : ℚ := (1 + d₁ ^ 2 - d₄ ^ 2) / 2
    let y : ℚ := (1 + d₁ ^ 2 - d₂ ^ 2) / 2
    have hx_eq : (x : ℝ) = P 0 := by
      dsimp only [x]
      push_cast
      linarith [hsq₁, hsq₄]
    have hy_eq : (y : ℝ) = P 1 := by
      dsimp only [y]
      push_cast
      linarith [hsq₁, hsq₂]
    have cast_sq : ∀ (a b : ℚ), (a : ℝ) = (b : ℝ) → a = b := fun a b h ↦ Rat.cast_injective h
    refine ⟨x, y, ?_⟩
    rw [isUnitSquareRationalDistancePoint_iff]
    refine ⟨by exact_mod_cast hx_eq ▸ h0l, by exact_mod_cast hx_eq ▸ h0u,
      by exact_mod_cast hy_eq ▸ h1l, by exact_mod_cast hy_eq ▸ h1u,
      ⟨d₁, ?_⟩, ⟨d₂, ?_⟩, ⟨d₃, ?_⟩, ⟨d₄, ?_⟩⟩
    · apply cast_sq; push_cast; rw [hx_eq, hy_eq, hsq₁]; ring
    · apply cast_sq; push_cast; rw [hx_eq, hy_eq, hsq₂]; ring
    · apply cast_sq; push_cast; rw [hx_eq, hy_eq, hsq₃]; ring
    · apply cast_sq; push_cast; rw [hx_eq, hy_eq, hsq₄]; ring
  · rintro ⟨x, y, hxy⟩
    rw [isUnitSquareRationalDistancePoint_iff] at hxy
    rcases hxy with ⟨hx0, hx1, hy0, hy1, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩, ⟨r₄, hr₄⟩⟩
    let P : EuclideanSpace ℝ (Fin 2) := !₂[(x : ℝ), (y : ℝ)]
    have hP0 : P 0 = (x : ℝ) := by simp [P]
    have hP1 : P 1 = (y : ℝ) := by simp [P]
    have dist_eq_abs : ∀ (a b : ℝ) (r : ℚ),
        ((x : ℝ) - a) ^ 2 + ((y : ℝ) - b) ^ 2 = ((r : ℝ)) ^ 2 →
        dist P !₂[a, b] = ((|r| : ℚ) : ℝ) := by
      intro a b r hr_eq
      have hsq : dist P !₂[a, b] ^ 2 = (((|r| : ℚ) : ℝ)) ^ 2 := by
        rw [r2_dist_sq]
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hr_eq]
        push_cast
        rw [sq_abs]
      have hnonneg : 0 ≤ (((|r| : ℚ) : ℝ)) := by exact_mod_cast abs_nonneg r
      exact (sq_eq_sq₀ dist_nonneg hnonneg).mp hsq
    have hd₁ : dist P !₂[0, 0] = ((|r₁| : ℚ) : ℝ) := dist_eq_abs 0 0 r₁ (by
      have h1 : x ^ 2 + y ^ 2 = r₁ ^ 2 := by linarith [sq r₁]
      have h2 := congrArg ((↑) : ℚ → ℝ) h1
      push_cast at h2
      linarith)
    have hd₂ : dist P !₂[0, 1] = ((|r₂| : ℚ) : ℝ) := dist_eq_abs 0 1 r₂ (by
      have h1 : x ^ 2 + (1 - y) ^ 2 = r₂ ^ 2 := by linarith [sq r₂]
      have h2 := congrArg ((↑) : ℚ → ℝ) h1
      push_cast at h2
      linarith)
    have hd₃ : dist P !₂[1, 1] = ((|r₃| : ℚ) : ℝ) := dist_eq_abs 1 1 r₃ (by
      have h1 : (1 - x) ^ 2 + (1 - y) ^ 2 = r₃ ^ 2 := by linarith [sq r₃]
      have h2 := congrArg ((↑) : ℚ → ℝ) h1
      push_cast at h2
      linarith)
    have hd₄ : dist P !₂[1, 0] = ((|r₄| : ℚ) : ℝ) := dist_eq_abs 1 0 r₄ (by
      have h1 : (1 - x) ^ 2 + y ^ 2 = r₄ ^ 2 := by linarith [sq r₄]
      have h2 := congrArg ((↑) : ℚ → ℝ) h1
      push_cast at h2
      linarith)
    refine ⟨P, ?_, ?_, ?_, ?_, ⟨|r₁|, hd₁⟩, ⟨|r₂|, hd₂⟩, ⟨|r₃|, hd₃⟩, ⟨|r₄|, hd₄⟩⟩
    · rw [hP0]; exact_mod_cast hx0
    · rw [hP0]; exact_mod_cast hx1
    · rw [hP1]; exact_mod_cast hy0
    · rw [hP1]; exact_mod_cast hy1

/-- **Section 1 Euclidean-to-primitive-integer equivalence** (`square_problem_02.tex:54–62`):
there exists a point $P \in [0, 1]^2 \subset \mathbb{R}^2$ with four rational Euclidean distances
to the four vertices if and only if there exists a primitive rational-distance square
configuration $(x, y, z) \in \mathbb{Z}^3$. -/
theorem exists_euclidean_unitSquare_rational_distances_iff_primitive :
    (∃ P : EuclideanSpace ℝ (Fin 2),
      0 ≤ P 0 ∧ P 0 ≤ 1 ∧ 0 ≤ P 1 ∧ P 1 ≤ 1 ∧
        (∃ d₁ : ℚ, dist P !₂[0, 0] = (d₁ : ℝ)) ∧
        (∃ d₂ : ℚ, dist P !₂[0, 1] = (d₂ : ℝ)) ∧
        (∃ d₃ : ℚ, dist P !₂[1, 1] = (d₃ : ℝ)) ∧
        (∃ d₄ : ℚ, dist P !₂[1, 0] = (d₄ : ℝ))) ↔
      ∃ x y z : ℤ, IsPrimitiveRationalDistanceSquare x y z :=
  exists_euclidean_unitSquare_rational_distances_iff.trans
    exists_unitSquareRationalDistancePoint_iff_exists_primitive

/-! ### Section 2 modular arithmetic lemmas for right-triangle legs -/

private lemma sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_four_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_eight_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_eight (a : ℤ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_three (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_three_of_not_dvd {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) : a ^ 2 % 3 = 1 := by
  have h : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

/-- If $a^2 + b^2$ is a square in $\mathbb{Z}$, then $a$ and $b$ cannot both be odd. -/
theorem not_both_odd_of_isSquare_sq_add_sq {a b : ℤ} (h : IsSquare (a ^ 2 + b ^ 2)) :
    ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
  rintro ⟨ha, hb⟩
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have ha4 := sq_emod_four_of_odd ha
  have hb4 := sq_emod_four_of_odd hb
  have hr4 := sq_emod_four r
  omega

/-- If $a^2 + b^2$ is a square in $\mathbb{Z}$ and $a$ is odd, then $4 \mid b$
(`square_problem_02.tex:67, 86`). -/
theorem four_dvd_of_odd_of_isSquare_sq_add_sq {a b : ℤ}
    (h : IsSquare (a ^ 2 + b ^ 2)) (ha : a % 2 = 1) : (4 : ℤ) ∣ b := by
  have hb_even : b % 2 = 0 := by
    have := not_both_odd_of_isSquare_sq_add_sq h
    omega
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have ha8 := sq_emod_eight_of_odd ha
  have hr8 := sq_emod_eight r
  by_contra hnot
  have hb4 : b % 4 = 2 := by omega
  have hb8 : b % 8 = 2 ∨ b % 8 = 6 := by omega
  have hb2_8 : b ^ 2 % 8 = 4 := by
    rcases hb8 with h8 | h8 <;>
    · rw [sq, Int.mul_emod, h8]; decide
  omega

/-- If $a^2 + b^2$ is a square in $\mathbb{Z}$, then $3 \mid a$ or $3 \mid b$
(`square_problem_02.tex:97`). -/
theorem three_dvd_or_three_dvd_of_isSquare_sq_add_sq {a b : ℤ}
    (h : IsSquare (a ^ 2 + b ^ 2)) : (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have ha3 := sq_emod_three_of_not_dvd ha
  have hb3 := sq_emod_three_of_not_dvd hb
  have hr3 := sq_emod_three r
  omega

/-- Scaled Euclid parametrization of an integer right triangle with positive odd leg $x$ and
positive even leg $y$ (`square_problem_02.tex:86, 153`): there exist positive integers $k, u, v$
with $k$ odd, $0 < v < u$, $\gcd(u, v) = 1$, and $u + v$ odd such that
$x = k(u^2 - v^2)$ and $y = 2 k u v$. -/
theorem exists_scaled_euclid_of_odd_leg {x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hx_odd : x % 2 = 1) (hsq : IsSquare (x ^ 2 + y ^ 2)) :
    ∃ k u v : ℤ, 0 < k ∧ k % 2 = 1 ∧ 0 < v ∧ v < u ∧ Int.gcd u v = 1 ∧ (u + v) % 2 = 1 ∧
      x = k * (u ^ 2 - v ^ 2) ∧ y = 2 * k * u * v := by
  obtain ⟨r, hr⟩ := hsq
  let c := |r|
  have hc_sq : x * x + y * y = c * c := by
    calc x * x + y * y = x ^ 2 + y ^ 2 := by ring
      _ = r * r := hr
      _ = c * c := (abs_mul_abs_self r).symm
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hr_ne : r ≠ 0 := by rintro rfl; linarith
  have hc_pos : 0 < c := abs_pos.mpr hr_ne
  have hpt : PythagoreanTriple x y c := hc_sq
  obtain ⟨k, u, v, hk_pos, hk_odd, hv_pos, hvu, huv_cop, huv_par, hx_eq, hy_eq, _⟩ :=
    PythagoreanTriple.exists_scaled_euclid_of_odd_left hpt hx hy hc_pos hx_odd
  exact ⟨k, u, v, hk_pos, hk_odd, hv_pos, hvu, huv_cop, huv_par, hx_eq, by linarith⟩

/-! ### Section 2 parity, modulo-$4$, modulo-$3$, and modulo-$12$ divisibility -/

/-- For any primitive rational-distance square configuration $(x, y, z)$, $z$ is even and
exactly one of $x$ and $y$ is odd while the other is even (`square_problem_02.tex:67, 84`). -/
theorem even_z_and_odd_even_of_isPrimitive {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) :
    z % 2 = 0 ∧ ((x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1)) := by
  have hsq := h.isRationalDistanceSquare
  have h1 := not_both_odd_of_isSquare_sq_add_sq hsq.isSquare_origin
  have h2 := not_both_odd_of_isSquare_sq_add_sq hsq.isSquare_topLeft
  have h3 := not_both_odd_of_isSquare_sq_add_sq hsq.isSquare_topRight
  have h4 := not_both_odd_of_isSquare_sq_add_sq hsq.isSquare_bottomRight
  have hnot_all_even : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
    rintro ⟨hx, hy, hz⟩
    have h2x : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
    have h2y : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy
    have h2z : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hz
    have h2xy : (2 : ℤ) ∣ (Int.gcd x y : ℤ) := Int.natCast_dvd.mpr (Int.dvd_gcd h2x h2y)
    have h2xyz : 2 ∣ Int.gcd (Int.gcd x y) z := Int.dvd_gcd h2xy h2z
    rw [h.gcd_eq_one] at h2xyz
    revert h2xyz; decide
  omega

/-- If $x$ is odd in a rational-distance square configuration $(x, y, z)$, then $4 \mid y$
(`square_problem_02.tex:67, 99`). -/
theorem four_dvd_y_of_odd_x {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) (hx : x % 2 = 1) : (4 : ℤ) ∣ y :=
  four_dvd_of_odd_of_isSquare_sq_add_sq h.isSquare_origin hx

/-- If $x$ is odd in a rational-distance square configuration $(x, y, z)$, then $4 \mid (z - y)$
(`square_problem_02.tex:86`). -/
theorem four_dvd_sub_y_of_odd_x {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) (hx : x % 2 = 1) : (4 : ℤ) ∣ z - y :=
  four_dvd_of_odd_of_isSquare_sq_add_sq h.isSquare_topLeft hx

/-- If $x$ is odd in a rational-distance square configuration $(x, y, z)$, then $4 \mid z$
(`square_problem_02.tex:86`). -/
theorem four_dvd_z_of_odd_x {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) (hx : x % 2 = 1) : (4 : ℤ) ∣ z := by
  have h1 := four_dvd_y_of_odd_x h hx
  have h2 := four_dvd_sub_y_of_odd_x h hx
  convert dvd_add h1 h2 using 1; ring

/-- In every rational-distance square configuration $(x, y, z)$, $3 \mid z$
(`square_problem_02.tex:97`). -/
theorem three_dvd_z_of_isRationalDistanceSquare {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) : (3 : ℤ) ∣ z := by
  rcases three_dvd_or_three_dvd_of_isSquare_sq_add_sq h.isSquare_origin with hx | hy
  · rcases three_dvd_or_three_dvd_of_isSquare_sq_add_sq h.isSquare_bottomRight with hzx | hy
    · convert dvd_add hx hzx using 1; ring
    · rcases three_dvd_or_three_dvd_of_isSquare_sq_add_sq h.isSquare_topRight with hzx | hzy
      · convert dvd_add hx hzx using 1; ring
      · convert dvd_add hy hzy using 1; ring
  · rcases three_dvd_or_three_dvd_of_isSquare_sq_add_sq h.isSquare_topLeft with hx | hzy
    · rcases three_dvd_or_three_dvd_of_isSquare_sq_add_sq h.isSquare_topRight with hzx | hzy
      · convert dvd_add hx hzx using 1; ring
      · convert dvd_add hy hzy using 1; ring
    · convert dvd_add hy hzy using 1; ring

/-- In every primitive rational-distance square configuration $(x, y, z)$, $3 \mid z$
(`square_problem_02.tex:97`). -/
theorem three_dvd_z_of_isPrimitive {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) : (3 : ℤ) ∣ z :=
  three_dvd_z_of_isRationalDistanceSquare h.isRationalDistanceSquare

/-- Under the standing parity normalization $x \equiv 1 \pmod{2}$, $12 \mid z$
(`square_problem_02.tex:97–99`). -/
theorem twelve_dvd_z_of_isPrimitive_of_odd_x {x y z : ℤ}
    (h : IsPrimitiveRationalDistanceSquare x y z) (hx : x % 2 = 1) : (12 : ℤ) ∣ z := by
  have h3 := three_dvd_z_of_isPrimitive h
  have h4 := four_dvd_z_of_odd_x h.isRationalDistanceSquare hx
  have hcop : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by decide⟩
  exact hcop.mul_dvd h3 h4

/-! ### Diagonal and midline impossibility (Lemma 2) -/

/-- No rational-distance square configuration lies on either diagonal $x = y$ or $x = z - y$
(`square_problem_02.tex:48, 67`). -/
theorem not_on_diagonal {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    x ≠ y ∧ x ≠ z - y := by
  have hnot_eq : ∀ {a b : ℤ}, IsRationalDistanceSquare a b z → a ≠ b := by
    intro a b hab heq
    subst heq
    rcases eq_or_lt_of_le hab.nonneg_x with rfl | ha_pos
    · have hz_pos : 0 < z := hab.pos_z
      have hsq : IsSquare (z ^ 2 * 2) := by
        convert hab.isSquare_topRight using 1; ring
      exact Int.not_isSquare_two (Int.isSquare_of_mul_sq_left hz_pos.ne' hsq)
    · have hsq : IsSquare (a ^ 2 * 2) := by
        convert hab.isSquare_origin using 1; ring
      exact Int.not_isSquare_two (Int.isSquare_of_mul_sq_left ha_pos.ne' hsq)
  exact ⟨hnot_eq h, fun hxy ↦ hnot_eq h.reflect_y hxy⟩

private lemma not_isSquare_pow_four_add_four_mul_pow_four {u v : ℤ}
    (hu : 0 < u) (hv : 0 < v) : ¬ IsSquare (u ^ 4 + 4 * v ^ 4) := by
  rintro ⟨w, hw⟩
  let g : ℤ := (Int.gcd u v : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu.ne'))
  obtain ⟨u₀, hu₀⟩ := Int.gcd_dvd_left u v
  obtain ⟨v₀, hv₀⟩ := Int.gcd_dvd_right u v
  have hu₀_pos : 0 < u₀ := pos_of_mul_pos_right (hu₀ ▸ hu) hg_pos.le
  have hv₀_pos : 0 < v₀ := pos_of_mul_pos_right (hv₀ ▸ hv) hg_pos.le
  have hcop : Int.gcd u₀ v₀ = 1 := by
    have h1 := Int.gcd_mul_left g u₀ v₀
    rw [← hu₀, ← hv₀, Int.natAbs_natCast] at h1
    have hd_pos : 0 < Int.gcd u v := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu.ne')
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
  have hsq₀ : IsSquare (u₀ ^ 4 + 4 * v₀ ^ 4) := by
    apply Int.isSquare_of_mul_sq_left (a := g ^ 2) (pow_ne_zero 2 hg_pos.ne')
    refine ⟨w, ?_⟩
    calc (g ^ 2) ^ 2 * (u₀ ^ 4 + 4 * v₀ ^ 4)
        = (g * u₀) ^ 4 + 4 * (g * v₀) ^ 4 := by ring
      _ = u ^ 4 + 4 * v ^ 4 := by rw [← hu₀, ← hv₀]
      _ = w * w := hw
  have h_odd_case : ∀ {a b : ℤ}, 0 < a → 0 < b → Int.gcd a b = 1 → a % 2 = 1 →
      ¬ IsSquare (a ^ 4 + 4 * b ^ 4) := by
    intro a b ha hb hab ha_odd ⟨c0, hc0⟩
    let c := |c0|
    have hc_eq : (a ^ 2) * (a ^ 2) + (2 * b ^ 2) * (2 * b ^ 2) = c * c := by
      calc (a ^ 2) * (a ^ 2) + (2 * b ^ 2) * (2 * b ^ 2)
          = a ^ 4 + 4 * b ^ 4 := by ring
        _ = c0 * c0 := hc0
        _ = c * c := (abs_mul_abs_self c0).symm
    have hpos : 0 < a ^ 4 + 4 * b ^ 4 := by positivity
    have hc0_ne : c0 ≠ 0 := by rintro rfl; linarith
    have hc_pos : 0 < c := abs_pos.mpr hc0_ne
    have hcop_legs : Int.gcd (a ^ 2) (2 * b ^ 2) = 1 := by
      have h1 : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
      have ha2 : IsCoprime a 2 := ⟨1, -(a / 2), by omega⟩
      exact Int.isCoprime_iff_gcd_eq_one.mp ((ha2.pow_left).mul_right (h1.pow))
    have hprim : PythagoreanTriple.IsPosPrimitive (a ^ 2) (2 * b ^ 2) c :=
      ⟨hc_eq, by positivity, by positivity, hc_pos, hcop_legs⟩
    have ha2_odd : a ^ 2 % 2 = 1 := by
      have := sq_emod_four_of_odd ha_odd; omega
    obtain ⟨p, q, hq_pos, hqp, hpq_cop, _, ha2_eq, hb2_eq, _⟩ :=
      hprim.exists_euclid_of_odd_left ha2_odd
    have hp_pos : 0 < p := by linarith
    have hpq_sq : IsSquare (p * q) := ⟨b, by linarith⟩
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ :=
      Int.isSquare_and_isSquare_of_gcd_eq_one hp_pos.le hq_pos.le hpq_cop hpq_sq
    have hr_ne : r ≠ 0 := by rintro rfl; linarith
    have hs_ne : s ≠ 0 := by rintro rfl; linarith
    apply Int.not_pow_four_sub_pow_four_eq_sq hr_ne hs_ne ha.ne'
    have hpr : p = r ^ 2 := by linarith
    have hqs : q = s ^ 2 := by linarith
    rw [hpr, hqs] at ha2_eq
    linear_combination -ha2_eq
  rcases Int.emod_two_eq_zero_or_one u₀ with hu2 | hu2
  · have hv2 : v₀ % 2 = 1 := by
      by_contra hne
      have hv_even : (2 : ℤ) ∣ v₀ := Int.dvd_of_emod_eq_zero (by omega)
      have hu_even : (2 : ℤ) ∣ u₀ := Int.dvd_of_emod_eq_zero hu2
      have h2 : 2 ∣ Int.gcd u₀ v₀ := Int.dvd_gcd hu_even hv_even
      rw [hcop] at h2
      revert h2; decide
    obtain ⟨u₁, rfl⟩ := Int.dvd_of_emod_eq_zero hu2
    have hu₁_pos : 0 < u₁ := by linarith
    have hcop₁ : Int.gcd v₀ u₁ = 1 := by
      rw [Int.gcd_comm] at hcop
      exact Int.isCoprime_iff_gcd_eq_one.mp
        ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_right)
    have hsq₁ : IsSquare (v₀ ^ 4 + 4 * u₁ ^ 4) := by
      apply Int.isSquare_of_mul_sq_left (a := 2) (by decide)
      convert hsq₀ using 1; ring
    exact h_odd_case hv₀_pos hu₁_pos hcop₁ hv2 hsq₁
  · exact h_odd_case hu₀_pos hv₀_pos hcop hu2 hsq₀

/-- **Lemma 2** (`square_problem_02.tex:75–78`): on the midlines of a square with integer
side-width ($2 x = z$ or $2 y = z$), no point has four integer distances to the vertices. -/
theorem lemma2_not_on_midline {x y z : ℤ}
    (hmid : 2 * x = z ∨ 2 * y = z) : ¬ IsRationalDistanceSquare x y z := by
  have h_y : ∀ {a b c : ℤ}, 2 * b = c → ¬ IsRationalDistanceSquare a b c := by
    intro a b c hbc hsq
    have hc_pos : 0 < c := hsq.pos_z
    have hb_pos : 0 < b := by omega
    have hne : a ≠ b := (not_on_diagonal hsq).1
    have hu_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hprod : IsSquare (|a - b| ^ 4 + 4 * b ^ 4) := by
      have h1 : IsSquare ((a ^ 2 + b ^ 2) * ((c - a) ^ 2 + b ^ 2)) :=
        hsq.isSquare_origin.mul hsq.isSquare_bottomRight
      have hid : (a ^ 2 + b ^ 2) * ((c - a) ^ 2 + b ^ 2) = |a - b| ^ 4 + 4 * b ^ 4 := by
        have hab4 : |a - b| ^ 4 = (a - b) ^ 4 := by
          calc |a - b| ^ 4 = (|a - b| ^ 2) ^ 2 := by ring
            _ = ((a - b) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (a - b) ^ 4 := by ring
        rw [hab4, ← hbc]; ring
      rwa [hid] at h1
    exact not_isSquare_pow_four_add_four_mul_pow_four hu_pos hb_pos hprod
  rcases hmid with hx | hy
  · intro hsq
    exact h_y hx hsq.swap_xy
  · exact h_y hy

/-- **Lemma 2 (conjecture slice form)**:
`PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture 2`
holds unconditionally under standard Lean axioms. -/
theorem rationalDistanceSquareSideRatioConjecture_two :
    RationalDistanceSquareSideRatioConjecture 2 := by
  rw [rationalDistanceSquareSideRatioConjecture_iff]
  intro x y z hratio hsq
  apply lemma2_not_on_midline (x := x) (y := y) (z := z) _ hsq
  rcases hratio with h | h | h | h <;> omega

end Papers.arxiv_2111_02888

end
