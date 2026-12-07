module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FermatTorricelli.SpecialTriangles

/-!
# Fermat--Torricelli Points and Steiner Tripods

Planar Fermat--Torricelli optimality, Steiner equilateral triangle construction, complex Torricelli
length and argument identities, and boundary and orientation witnesses for triangles in `ℂ`.

## Main declarations

- `Papers.arxiv_2111_01891.TorusTripod.exists_isStrictFermatPoint_of_im_ne_zero`,
  `Papers.arxiv_2111_01891.TorusTripod.exists_isStrictFermatPoint_iff_allAnglesLt_of_im_ne_zero`,
  `Papers.arxiv_2111_01891.TorusTripod.exists_strictFermat_unique_minimizer_of_im_ne_zero`:
  orientation-free planar characterization of strict Fermat points and unique global minimization
  for non-collinear triangles.
- `Papers.arxiv_2111_01891.TorusTripod.fermatSteiner_positive_construction`,
  `Papers.arxiv_2111_01891.TorusTripod.fermatSteiner_negative_construction`,
  `Papers.arxiv_2111_01891.TorusTripod.torricelliFermatPoint_mem_segments_iff_allAnglesLe`:
  full Steiner equilateral apex construction, opposite-side signed-area and open-interior
  disjointness, segment concurrence, unique global minimization, and equal segment and tripod
  lengths.
- `Papers.arxiv_2111_01891.TorusTripod.normSq_torricelliPoint_coords`,
  `Papers.arxiv_2111_01891.TorusTripod.fermatLength_eq_norm_torricelliPoint`,
  `Papers.arxiv_2111_01891.TorusTripod.fermatPoint_strict_and_arg_eq`,
  `Papers.arxiv_2111_01891.TorusTripod.triangleLength`: complex tripod norm-squared coordinate
  expansion, length identity, strict-angle argument identity, and triangle perimeter length.
- `Papers.arxiv_2111_01891.TorusTripod.boundary_two_pi_div_three_arg_ne`,
  `Papers.arxiv_2111_01891.TorusTripod.negativelyOriented_arg_lt_arg_length_ne`: boundary
  `2π / 3` sharpness and negative-orientation witnesses.

## Source correspondence

Corresponds to Section 2 (`\label{sec:fermat}`, `\label{sec:inscribed}`,
`\label{thm:tripod-triangle}`, `\label{lemma:length}`, `\eqref{eq:tripodlength}`,
`\eqref{eq:tripod-arg}`) of `Tripods_on_the_Torus_v7.tex`
(`Tripods_on_the_Torus_v7.tex`, `arXiv:2111.01891v1`).

## Source notes

Two statement discrepancies in Section 2 of `arXiv:2111.01891v1` (`Tripods_on_the_Torus_v7.tex`):
1. In `\label{thm:tripod-triangle}` (lines 301–322) and `\label{lemma:length}`
   (`\eqref{eq:tripod-arg}`, lines 325–342), allowing an angle equal to `2π / 3` collapses the
   Fermat minimizer to the `2π / 3` vertex, so no strict tripod with `2π / 3` ray angles exists
   and `\eqref{eq:tripod-arg}` fails at `Δ(0, 1, e^{2πi/3})`
   (`TorusTripod.boundary_two_pi_div_three_arg_ne`).
2. In the setup to `\label{lemma:length}` (lines 325–327), the hypothesis `arg(z) < arg(w)`
   without the positive-orientation condition `arg(w) < arg(z) + π` (equivalently
   `0 < Im(\bar{z} w)`) is insufficient: at `(z, w) = (-i, -1)`, `arg(z) < arg(w)` and all angles
   are strictly less than `2π / 3`, yet `Im(\bar{z} w) < 0` and `\eqref{eq:tripodlength}` fails
   (`TorusTripod.negativelyOriented_arg_lt_arg_length_ne`).
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate

namespace Papers.arxiv_2111_01891

namespace TorusTripod

open EuclideanGeometry

section OrientationAndHelpers

private lemma im_conj_mul_swap (z w : ℂ) :
    (starRingEnd ℂ w * z).im = -(starRingEnd ℂ z * w).im := by
  rw [Complex.mul_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma im_conj_mul_cycle_fst (A B C : ℂ) :
    (starRingEnd ℂ (C - B) * (A - B)).im = (starRingEnd ℂ (B - A) * (C - A)).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma im_conj_mul_cycle_snd (A B C : ℂ) :
    (starRingEnd ℂ (A - C) * (B - C)).im = (starRingEnd ℂ (B - A) * (C - A)).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma ne_of_im_conj_mul_ne_zero {A B C : ℂ}
    (h : (starRingEnd ℂ (B - A) * (C - A)).im ≠ 0) :
    A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp at h
  · rintro rfl
    apply h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  · rintro rfl; simp at h

private lemma allAnglesLt_swap_right {A B C : ℂ} (h : AllAnglesLtTwoPiDivThree A B C) :
    AllAnglesLtTwoPiDivThree A C B := by
  rw [allAnglesLtTwoPiDivThree_def] at h ⊢
  exact ⟨h.2.2.1, h.2.1.symm, h.1, by rw [angle_comm]; exact h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

private lemma allAnglesLe_swap_right {A B C : ℂ} (h : AllAnglesLeTwoPiDivThree A B C) :
    AllAnglesLeTwoPiDivThree A C B := by
  rw [allAnglesLeTwoPiDivThree_def] at h ⊢
  exact ⟨by rw [angle_comm]; exact h.1, h.2.2, h.2.1⟩

private lemma allAnglesLe_of_zero_sub {A B C : ℂ} (h : AllAnglesLeTwoPiDivThree 0 (B - A) (C - A)) :
    AllAnglesLeTwoPiDivThree A B C := by
  rw [allAnglesLeTwoPiDivThree_def] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← sub_self A, angle_sub_const] using h.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.2

private lemma im_conj_mul_apexAB_sub {A B : ℂ} (hAB : A ≠ B) :
    (starRingEnd ℂ (B - A) * (torricelliApexAB A B - A)).im < 0 := by
  have hsub : torricelliApexAB A B - A = starRingEnd ℂ torricelliRoot * (B - A) := by
    rw [torricelliApexAB_def]
    calc torricelliRoot * A + starRingEnd ℂ torricelliRoot * B - A
        = torricelliRoot * A + starRingEnd ℂ torricelliRoot * B -
            (torricelliRoot + starRingEnd ℂ torricelliRoot) * A := by
          rw [torricelliRoot_add_conj, one_mul]
      _ = starRingEnd ℂ torricelliRoot * (B - A) := by ring
  have him : starRingEnd ℂ (B - A) * (torricelliApexAB A B - A) =
      starRingEnd ℂ torricelliRoot * ((‖B - A‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsub, ← mul_assoc, mul_comm (starRingEnd ℂ (B - A)) (starRingEnd ℂ torricelliRoot),
      mul_assoc, mul_comm (starRingEnd ℂ (B - A)) (B - A), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.conj_im, torricelliRoot_im]
  have hnorm_pos : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm))
  have hsqrt3 : 0 < √3 / 2 := by positivity
  nlinarith

private lemma real_affine_im_comb {X Y Q₁ Q₂ : ℂ} {a b : ℝ} (hab : a + b = 1) :
    (starRingEnd ℂ (Y - X) * ((a • Q₁ + b • Q₂) - X)).im =
      a * (starRingEnd ℂ (Y - X) * (Q₁ - X)).im +
        b * (starRingEnd ℂ (Y - X) * (Q₂ - X)).im := by
  have hdiff : (a • Q₁ + b • Q₂) - X =
      ((a : ℂ) * (Q₁ - X) + (b : ℂ) * (Q₂ - X)) := by
    have hX : X = (a : ℂ) * X + (b : ℂ) * X := by
      calc X = (1 : ℂ) * X := (one_mul X).symm
        _ = ((a + b : ℝ) : ℂ) * X := by rw [hab, Complex.ofReal_one]
        _ = (a : ℂ) * X + (b : ℂ) * X := by push_cast; ring
    rw [Complex.real_smul, Complex.real_smul]
    nth_rw 1 [hX]
    ring
  rw [hdiff, mul_add, Complex.add_im, ← mul_assoc, ← mul_assoc,
    mul_comm (starRingEnd ℂ (Y - X)) (a : ℂ), mul_comm (starRingEnd ℂ (Y - X)) (b : ℂ),
    mul_assoc, mul_assoc]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma disjoint_interior_convexHull_of_opposite_im {X Y Z W : ℂ}
    (hZ : 0 < (starRingEnd ℂ (Y - X) * (Z - X)).im)
    (hW : (starRingEnd ℂ (Y - X) * (W - X)).im < 0) :
    Disjoint (interior (convexHull ℝ ({X, Y, W} : Set ℂ))) (convexHull ℝ ({X, Y, Z} : Set ℂ)) := by
  let L : ℂ → ℝ := fun Q ↦ (starRingEnd ℂ (Y - X) * (Q - X)).im
  have hLX : L X = 0 := by simp [L]
  have hLY : L Y = 0 := by
    simp only [L, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hconv_nonneg : Convex ℝ {Q : ℂ | 0 ≤ L Q} := by
    intro Q₁ h₁ Q₂ h₂ a b ha hb hab
    change 0 ≤ L (a • Q₁ + b • Q₂)
    dsimp only [L] at h₁ h₂ ⊢
    rw [real_affine_im_comb hab]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have hconv_nonpos : Convex ℝ {Q : ℂ | L Q ≤ 0} := by
    intro Q₁ h₁ Q₂ h₂ a b ha hb hab
    change L (a • Q₁ + b • Q₂) ≤ 0
    dsimp only [L] at h₁ h₂ ⊢
    rw [real_affine_im_comb hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h₁) (mul_nonpos_of_nonneg_of_nonpos hb h₂)
  have hsub_Z : convexHull ℝ ({X, Y, Z} : Set ℂ) ⊆ {Q : ℂ | 0 ≤ L Q} := by
    refine convexHull_min ?_ hconv_nonneg
    intro Q hQ
    rcases hQ with rfl | rfl | rfl
    · exact hLX.ge
    · exact hLY.ge
    · exact hZ.le
  have hsub_W : convexHull ℝ ({X, Y, W} : Set ℂ) ⊆ {Q : ℂ | L Q ≤ 0} := by
    refine convexHull_min ?_ hconv_nonpos
    intro Q hQ
    rcases hQ with rfl | rfl | rfl
    · exact hLX.le
    · exact hLY.le
    · exact hW.le
  refine Set.disjoint_left.mpr fun Q hQ_int hQ_Z ↦ ?_
  have hWX : W - X ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Complex.zero_im] at hW
    exact lt_irrefl 0 hW
  have hnorm : 0 < ‖W - X‖ := norm_pos_iff.mpr hWX
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hQ_int)
  let t : ℝ := r / (2 * ‖W - X‖)
  have ht_pos : 0 < t := div_pos hr_pos (mul_pos zero_lt_two hnorm)
  let Q' : ℂ := Q - t • (W - X)
  have hQ'_ball : Q' ∈ Metric.ball Q r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : Q' - Q = (-t) • (W - X) := by
      simp only [Q', neg_smul]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    calc t * ‖W - X‖ = r / 2 := by
          dsimp only [t]
          field_simp [hnorm.ne']
      _ < r := half_lt_self hr_pos
  have hLQ' : L Q' ≤ 0 := hsub_W (hr_ball hQ'_ball)
  have hLQ'_eq : L Q' = L Q - t * L W := by
    have hsub : Q' - X = (Q - X) - (t : ℂ) * (W - X) := by
      simp only [Q', Complex.real_smul]
      ring
    dsimp only [L]
    rw [hsub, mul_sub, Complex.sub_im, ← mul_assoc, mul_comm (starRingEnd ℂ (Y - X)) (t : ℂ),
      mul_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hLQ_neg : L Q < 0 := by
    have htw : t * L W < 0 := mul_neg_of_pos_of_neg ht_pos hW
    linarith
  have hLQ_nonneg : 0 ≤ L Q := hsub_Z hQ_Z
  linarith

end OrientationAndHelpers

section FermatSteinerTheorems

/-- **Orientation-free planar Fermat--Torricelli existence**: for any three non-collinear points
`A, B, C ∈ ℂ` (meaning `Im(\overline{B - A} (C - A)) ≠ 0`) whose triangle angles are all strictly
less than `2π / 3`, there exists a strict Fermat point `P₀` meeting `A, B, C` at pairwise angles
`2π / 3`. -/
theorem exists_isStrictFermatPoint_of_im_ne_zero {A B C : ℂ}
    (hABC : (starRingEnd ℂ (B - A) * (C - A)).im ≠ 0)
    (hAng : AllAnglesLtTwoPiDivThree A B C) :
    ∃ P₀ : ℂ, IsStrictFermatPoint A B C P₀ := by
  rcases lt_or_gt_of_ne hABC with hneg | hpos
  · have hpos' : 0 < (starRingEnd ℂ (C - A) * (B - A)).im := by
      rw [im_conj_mul_swap]
      linarith
    exact ⟨torricelliFermatPoint A C B,
      (isStrictFermatPoint_torricelliFermatPoint hpos' (allAnglesLt_swap_right hAng)).swap_right⟩
  · exact ⟨torricelliFermatPoint A B C, isStrictFermatPoint_torricelliFermatPoint hpos hAng⟩

/-- **Orientation-free planar Fermat--Torricelli equivalence**: for any three non-collinear points
`A, B, C ∈ ℂ`, a strict Fermat point exists if and only if all three interior angles are strictly
less than `2π / 3`. -/
theorem exists_isStrictFermatPoint_iff_allAnglesLt_of_im_ne_zero {A B C : ℂ}
    (hABC : (starRingEnd ℂ (B - A) * (C - A)).im ≠ 0) :
    (∃ P₀ : ℂ, IsStrictFermatPoint A B C P₀) ↔ AllAnglesLtTwoPiDivThree A B C := by
  refine ⟨fun h ↦ ?_, fun h ↦ exists_isStrictFermatPoint_of_im_ne_zero hABC h⟩
  by_contra hnot
  exact not_isStrictFermatPoint_of_not_allAnglesLt hnot h

private lemma eq_of_fermatObj_le_minimizer {A B C P Q : ℂ}
    (hABC : (starRingEnd ℂ (B - A) * (C - A)).im ≠ 0)
    (hP : ∀ R : ℂ, fermatObj A B C P ≤ fermatObj A B C R)
    (hQ : fermatObj A B C Q ≤ fermatObj A B C P) :
    Q = P := by
  by_cases hlt : AllAnglesLtTwoPiDivThree A B C
  · obtain ⟨S, hS⟩ := exists_isStrictFermatPoint_of_im_ne_zero hABC hlt
    have hPS : P = S := eq_of_fermatObj_le_of_isStrictFermatPoint hS (hP S)
    have hQS : Q = S := eq_of_fermatObj_le_of_isStrictFermatPoint hS (hQ.trans (hP S))
    exact hQS.trans hPS.symm
  · obtain ⟨hAB, hBC, hAC⟩ := ne_of_im_conj_mul_ne_zero hABC
    have hCases : 2 * π / 3 ≤ ∠ B A C ∨ 2 * π / 3 ≤ ∠ A B C ∨ 2 * π / 3 ≤ ∠ A C B := by
      by_contra! hnot
      exact hlt ⟨hAB, hBC, hAC, hnot.1, hnot.2.1, hnot.2.2⟩
    rcases hCases with hA | hB | hC
    · have hPA : P = A := eq_vertex_of_fermatObj_le_of_two_pi_div_three_le
        (Or.inr (Or.inr hA)) (hP A)
      have hQA : Q = A := eq_vertex_of_fermatObj_le_of_two_pi_div_three_le
        (Or.inr (Or.inr hA)) (hQ.trans (hP A))
      exact hQA.trans hPA.symm
    · have hB' : 2 * π / 3 ≤ ∠ C B A := by rwa [angle_comm]
      have hPB : P = B := by
        refine eq_vertex_of_fermatObj_le_of_two_pi_div_three_le (Or.inr (Or.inr hB')) ?_
        simpa only [fermatObj_cycle] using hP B
      have hQB : Q = B := by
        refine eq_vertex_of_fermatObj_le_of_two_pi_div_three_le (Or.inr (Or.inr hB')) ?_
        simpa only [fermatObj_cycle] using hQ.trans (hP B)
      exact hQB.trans hPB.symm
    · have hPC : P = C := by
        refine eq_vertex_of_fermatObj_le_of_two_pi_div_three_le (Or.inr (Or.inr hC)) ?_
        simpa only [fermatObj_cycle] using hP C
      have hQC : Q = C := by
        refine eq_vertex_of_fermatObj_le_of_two_pi_div_three_le (Or.inr (Or.inr hC)) ?_
        simpa only [fermatObj_cycle] using hQ.trans (hP C)
      exact hQC.trans hPC.symm

/-- **Unique strict Fermat minimizer**: whenever `A, B, C ∈ ℂ` are non-collinear and have all
interior angles strictly less than `2π / 3`, there exists a strict Fermat point `P₀` which is the
unique global minimizer of `fermatObj A B C`. -/
theorem exists_strictFermat_unique_minimizer_of_im_ne_zero {A B C : ℂ}
    (hABC : (starRingEnd ℂ (B - A) * (C - A)).im ≠ 0)
    (hAng : AllAnglesLtTwoPiDivThree A B C) :
    ∃ P₀ : ℂ, IsStrictFermatPoint A B C P₀ ∧
      (∀ Q : ℂ, fermatObj A B C P₀ ≤ fermatObj A B C Q) ∧
      (∀ Q : ℂ, fermatObj A B C Q ≤ fermatObj A B C P₀ → Q = P₀) := by
  obtain ⟨P₀, hP₀⟩ := exists_isStrictFermatPoint_of_im_ne_zero hABC hAng
  exact ⟨P₀, hP₀, fun Q ↦ fermatObj_le_of_isStrictFermatPoint hP₀ Q,
    fun Q hQ ↦ eq_of_fermatObj_le_of_isStrictFermatPoint hP₀ hQ⟩

/-- **Positively oriented Steiner--Torricelli construction**: for any positively oriented triangle
`Δ(A, B, C)` in `ℂ` (`0 < Im(\overline{B - A} (C - A))`) with all angles at most `2π / 3`,
the external equilateral apices `D = torricelliApexAB A B`, `E = torricelliApexCA A C`,
`F = torricelliApexBC B C`, and Fermat point `P = torricelliFermatPoint A B C` satisfy:
1. `(A, B, D)`, `(A, C, E)`, and `(B, C, F)` are equilateral triangles;
2. `D, E, F` lie on the opposite sides of lines `AB`, `CA`, `BC` from `C, B, A` respectively, and
   the open interiors of the three outer equilateral triangles are disjoint from `Δ(A, B, C)`;
3. `P` lies on all three segments `[A, F]`, `[C, D]`, and `[B, E]`;
4. `P` is the unique global minimizer of `fermatObj A B C`;
5. `fermatObj A B C P = dist D C = dist B E = dist A F = ‖torricelliPoint (B - A) (C - A)‖`. -/
theorem fermatSteiner_positive_construction {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLeTwoPiDivThree A B C) :
    let D := torricelliApexAB A B
    let E := torricelliApexCA A C
    let F := torricelliApexBC B C
    let P := torricelliFermatPoint A B C
    (dist A D = dist A B ∧ dist B D = dist A B ∧
      dist A E = dist A C ∧ dist C E = dist A C ∧
      dist B F = dist B C ∧ dist C F = dist B C) ∧
      ((starRingEnd ℂ (B - A) * (D - A)).im < 0 ∧
        0 < (starRingEnd ℂ (B - A) * (C - A)).im ∧
        (starRingEnd ℂ (A - C) * (E - C)).im < 0 ∧
        0 < (starRingEnd ℂ (A - C) * (B - C)).im ∧
        (starRingEnd ℂ (C - B) * (F - B)).im < 0 ∧
        0 < (starRingEnd ℂ (C - B) * (A - B)).im) ∧
      (Disjoint (interior (convexHull ℝ ({A, B, D} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ)) ∧
        Disjoint (interior (convexHull ℝ ({A, C, E} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ)) ∧
        Disjoint (interior (convexHull ℝ ({B, C, F} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ))) ∧
      (P ∈ segment ℝ A F ∧ P ∈ segment ℝ C D ∧ P ∈ segment ℝ B E) ∧
      ((∀ Q : ℂ, fermatObj A B C P ≤ fermatObj A B C Q) ∧
        (∀ Q : ℂ, fermatObj A B C Q ≤ fermatObj A B C P → Q = P)) ∧
      (fermatObj A B C P = dist D C ∧ dist D C = dist B E ∧
        dist B E = dist A F ∧ dist A F = ‖torricelliPoint (B - A) (C - A)‖) := by
  dsimp only
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_im_conj_mul_ne_zero hABC.ne'
  have hC_pos : 0 < (starRingEnd ℂ (B - A) * (C - A)).im := hABC
  have hB_pos : 0 < (starRingEnd ℂ (A - C) * (B - C)).im := by
    rwa [im_conj_mul_cycle_snd]
  have hA_pos : 0 < (starRingEnd ℂ (C - B) * (A - B)).im := by
    rwa [im_conj_mul_cycle_fst]
  have hD_neg : (starRingEnd ℂ (B - A) * (torricelliApexAB A B - A)).im < 0 :=
    im_conj_mul_apexAB_sub hAB
  have hE_neg : (starRingEnd ℂ (A - C) * (torricelliApexCA A C - C)).im < 0 := by
    rw [torricelliApexCA_def, ← torricelliApexAB_def]
    exact im_conj_mul_apexAB_sub hAC.symm
  have hF_neg : (starRingEnd ℂ (C - B) * (torricelliApexBC B C - B)).im < 0 := by
    rw [torricelliApexBC_def, ← torricelliApexAB_def]
    exact im_conj_mul_apexAB_sub hBC
  have hDisjD := disjoint_interior_convexHull_of_opposite_im hC_pos hD_neg
  have hDisjE : Disjoint (interior (convexHull ℝ ({A, C, torricelliApexCA A C} : Set ℂ)))
      (convexHull ℝ ({A, B, C} : Set ℂ)) := by
    have hset1 : ({A, C, torricelliApexCA A C} : Set ℂ) = {C, A, torricelliApexCA A C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hset2 : ({A, B, C} : Set ℂ) = {C, A, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset1, hset2]
    exact disjoint_interior_convexHull_of_opposite_im hB_pos hE_neg
  have hDisjF : Disjoint (interior (convexHull ℝ ({B, C, torricelliApexBC B C} : Set ℂ)))
      (convexHull ℝ ({A, B, C} : Set ℂ)) := by
    have hset : ({A, B, C} : Set ℂ) = {B, C, A} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact disjoint_interior_convexHull_of_opposite_im hA_pos hF_neg
  have hMin : ∀ Q : ℂ, fermatObj A B C (torricelliFermatPoint A B C) ≤ fermatObj A B C Q :=
    fermatObj_le_of_allAnglesLeTwoPiDivThree hABC hAng
  have hUniq : ∀ Q : ℂ, fermatObj A B C Q ≤ fermatObj A B C (torricelliFermatPoint A B C) →
      Q = torricelliFermatPoint A B C :=
    fun Q hQ ↦ eq_of_fermatObj_le_minimizer hABC.ne' hMin hQ
  obtain ⟨hDC, hBE, hAF⟩ := dist_torricelliSegments_eq A B C
  have hLen := fermatObj_torricelliFermatPoint_eq_norm hABC hAng
  refine ⟨⟨(dist_torricelliApexAB A B).1, (dist_torricelliApexAB A B).2,
      (dist_torricelliApexCA A C).1, (dist_torricelliApexCA A C).2,
      (dist_torricelliApexBC B C).1, (dist_torricelliApexBC B C).2⟩,
    ⟨hD_neg, hC_pos, hE_neg, hB_pos, hF_neg, hA_pos⟩,
    ⟨hDisjD, hDisjE, hDisjF⟩,
    torricelliFermatPoint_mem_segments hABC hAng,
    ⟨hMin, hUniq⟩,
    ⟨hLen.trans hDC.symm, hDC.trans hBE.symm, hBE.trans hAF.symm, hAF⟩⟩

/-- **Negatively oriented Steiner--Torricelli construction**: for any negatively oriented triangle
`Δ(A, B, C)` in `ℂ` (`Im(\overline{B - A} (C - A)) < 0`) with all angles at most `2π / 3`,
swapping `B` and `C` produces the positively oriented triple `(A, C, B)` with outer equilateral
apices `D' = torricelliApexAB A C`, `E' = torricelliApexCA A B`, `F' = torricelliApexBC C B`, and
unique Fermat minimizer `P = torricelliFermatPoint A C B`. -/
theorem fermatSteiner_negative_construction {A B C : ℂ}
    (hABC : (starRingEnd ℂ (B - A) * (C - A)).im < 0)
    (hAng : AllAnglesLeTwoPiDivThree A B C) :
    let D' := torricelliApexAB A C
    let E' := torricelliApexCA A B
    let F' := torricelliApexBC C B
    let P := torricelliFermatPoint A C B
    (dist A D' = dist A C ∧ dist C D' = dist A C ∧
      dist A E' = dist A B ∧ dist B E' = dist A B ∧
      dist C F' = dist C B ∧ dist B F' = dist C B) ∧
      ((starRingEnd ℂ (C - A) * (D' - A)).im < 0 ∧
        0 < (starRingEnd ℂ (C - A) * (B - A)).im ∧
        (starRingEnd ℂ (A - B) * (E' - B)).im < 0 ∧
        0 < (starRingEnd ℂ (A - B) * (C - B)).im ∧
        (starRingEnd ℂ (B - C) * (F' - C)).im < 0 ∧
        0 < (starRingEnd ℂ (B - C) * (A - C)).im) ∧
      (Disjoint (interior (convexHull ℝ ({A, C, D'} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ)) ∧
        Disjoint (interior (convexHull ℝ ({A, B, E'} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ)) ∧
        Disjoint (interior (convexHull ℝ ({C, B, F'} : Set ℂ)))
          (convexHull ℝ ({A, B, C} : Set ℂ))) ∧
      (P ∈ segment ℝ A F' ∧ P ∈ segment ℝ B D' ∧ P ∈ segment ℝ C E') ∧
      ((∀ Q : ℂ, fermatObj A B C P ≤ fermatObj A B C Q) ∧
        (∀ Q : ℂ, fermatObj A B C Q ≤ fermatObj A B C P → Q = P)) ∧
      (fermatObj A B C P = dist D' B ∧ dist D' B = dist C E' ∧
        dist C E' = dist A F' ∧ dist A F' = ‖torricelliPoint (C - A) (B - A)‖) := by
  dsimp only
  have hACB : 0 < (starRingEnd ℂ (C - A) * (B - A)).im := by
    rw [im_conj_mul_swap]
    linarith
  have hMain := fermatSteiner_positive_construction hACB (allAnglesLe_swap_right hAng)
  dsimp only at hMain
  have hset : ({A, C, B} : Set ℂ) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset] at hMain
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, ?_, ?_⟩
  · refine ⟨fun Q ↦ ?_, fun Q hQ ↦ ?_⟩
    · simpa only [fermatObj_swap_right] using hMain.2.2.2.2.1.1 Q
    · rw [← fermatObj_swap_right A B C Q,
        ← fermatObj_swap_right A B C (torricelliFermatPoint A C B)] at hQ
      exact hMain.2.2.2.2.1.2 Q hQ
  · simpa only [fermatObj_swap_right] using hMain.2.2.2.2.2

/-- **Segment concurrence characterizes the `2π / 3` angle condition**: for a positively oriented
triangle `Δ(A, B, C)` in `ℂ`, `torricelliFermatPoint A B C` lies simultaneously on `[A, F]`,
`[C, D]`, and `[B, E]` if and only if `AllAnglesLeTwoPiDivThree A B C`. -/
theorem torricelliFermatPoint_mem_segments_iff_allAnglesLe {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im) :
    let P := torricelliFermatPoint A B C
    (P ∈ segment ℝ A (torricelliApexBC B C) ∧
      P ∈ segment ℝ C (torricelliApexAB A B) ∧
      P ∈ segment ℝ B (torricelliApexCA A C)) ↔ AllAnglesLeTwoPiDivThree A B C := by
  dsimp only
  refine ⟨fun ⟨hAF, hCD, hBE⟩ ↦ ?_, fun hAng ↦ torricelliFermatPoint_mem_segments hABC hAng⟩
  have hu : torricelliPoint (B - A) (C - A) ≠ 0 := torricelliPoint_ne_zero_of_im_pos hABC
  have hFA := torricelliApexBC_sub_eq A B C
  obtain ⟨hDC, hEB⟩ := torricelliSegments_rotation A B C
  obtain ⟨_, hBP, hCP⟩ := torricelliFermatPoint_legs hABC
  have hs : 0 ≤ torricelliCoordS (B - A) (C - A) := by
    rw [segment_eq_image_lineMap] at hAF
    rcases hAF with ⟨r, hr, hreq⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hFA, Complex.real_smul,
      add_comm, torricelliFermatPoint_def] at hreq
    have hmul : ((r : ℂ) - (torricelliCoordS (B - A) (C - A) : ℂ)) *
        torricelliPoint (B - A) (C - A) = 0 := by
      linear_combination hreq
    rcases mul_eq_zero.mp hmul with hdiff | hu0
    · have hreal : r = torricelliCoordS (B - A) (C - A) :=
        Complex.ofReal_inj.mp (sub_eq_zero.mp hdiff)
      exact hreal ▸ hr.1
    · exact absurd hu0 hu
  have ht2 : 0 ≤ torricelliCoordT2 (B - A) (C - A) := by
    rw [segment_eq_image_lineMap] at hCD
    rcases hCD with ⟨r, hr, hreq⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Complex.real_smul, hDC, hFA,
      conj_torricelliRoot_sq] at hreq
    have hPeq : torricelliFermatPoint A B C - C =
        (-(torricelliCoordT2 (B - A) (C - A) : ℂ)) *
          (torricelliRoot * torricelliPoint (B - A) (C - A)) := by
      calc torricelliFermatPoint A B C - C = -(C - torricelliFermatPoint A B C) := by ring
        _ = -((torricelliCoordT2 (B - A) (C - A) : ℂ) *
              (torricelliRoot * torricelliPoint (B - A) (C - A))) := by rw [hCP]
        _ = (-(torricelliCoordT2 (B - A) (C - A) : ℂ)) *
              (torricelliRoot * torricelliPoint (B - A) (C - A)) := by ring
    have hmul : ((torricelliCoordT2 (B - A) (C - A) : ℂ) - (r : ℂ)) *
        (torricelliRoot * torricelliPoint (B - A) (C - A)) = 0 := by
      calc ((torricelliCoordT2 (B - A) (C - A) : ℂ) - (r : ℂ)) *
              (torricelliRoot * torricelliPoint (B - A) (C - A))
          = ((r : ℂ) * (-torricelliRoot * torricelliPoint (B - A) (C - A)) + C - C) -
              (torricelliFermatPoint A B C - C) := by rw [hPeq]; ring
        _ = 0 := by rw [hreq]; ring
    rcases mul_eq_zero.mp hmul with hdiff | hru0
    · have hreal : torricelliCoordT2 (B - A) (C - A) = r :=
        Complex.ofReal_inj.mp (sub_eq_zero.mp hdiff)
      exact hreal ▸ hr.1
    · rcases mul_eq_zero.mp hru0 with hr0 | hu0
      · exact absurd (congrArg norm hr0) (by simp)
      · exact absurd hu0 hu
  have ht1 : 0 ≤ torricelliCoordT1 (B - A) (C - A) := by
    rw [segment_eq_image_lineMap] at hBE
    rcases hBE with ⟨r, hr, hreq⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Complex.real_smul, hEB, hFA,
      torricelliRoot_sq] at hreq
    have hPeq : torricelliFermatPoint A B C - B =
        (-(torricelliCoordT1 (B - A) (C - A) : ℂ)) *
          (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) := by
      calc torricelliFermatPoint A B C - B = -(B - torricelliFermatPoint A B C) := by ring
        _ = -((torricelliCoordT1 (B - A) (C - A) : ℂ) *
              (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A))) := by rw [hBP]
        _ = (-(torricelliCoordT1 (B - A) (C - A) : ℂ)) *
              (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) := by ring
    have hmul : ((torricelliCoordT1 (B - A) (C - A) : ℂ) - (r : ℂ)) *
        (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) = 0 := by
      calc ((torricelliCoordT1 (B - A) (C - A) : ℂ) - (r : ℂ)) *
              (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A))
          = ((r : ℂ) * (-starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) + B - B) -
              (torricelliFermatPoint A B C - B) := by rw [hPeq]; ring
        _ = 0 := by rw [hreq]; ring
    rcases mul_eq_zero.mp hmul with hdiff | hru0
    · have hreal : torricelliCoordT1 (B - A) (C - A) = r :=
        Complex.ofReal_inj.mp (sub_eq_zero.mp hdiff)
      exact hreal ▸ hr.1
    · rcases mul_eq_zero.mp hru0 with hr0 | hu0
      · exact absurd (congrArg norm hr0) (by simp)
      · exact absurd hu0 hu
  exact allAnglesLe_of_zero_sub
    ((allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords hABC).mpr ⟨hs, ht1, ht2⟩)

end FermatSteinerTheorems

section ComplexLengthAndWitnesses

/-- **Coordinate norm-squared formula**: expands `‖torricelliPoint z w‖ ^ 2` in terms of `‖z‖ ^ 2`,
`‖w‖ ^ 2`, and the real and imaginary parts of `z` and `w`. -/
theorem normSq_torricelliPoint_coords (z w : ℂ) :
    ‖torricelliPoint z w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 - (z.re * w.re + z.im * w.im) + √3 * (z.re * w.im - z.im * w.re) := by
  rw [normSq_torricelliPoint]
  have hre : ⟪z, w⟫ = z.re * w.re + z.im * w.im := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : (starRingEnd ℂ z * w).im = z.re * w.im - z.im * w.re := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre, him]

/-- **Complex tripod length identity**: for a positively oriented triangle `Δ(0, z, w)` with all
angles at most `2π / 3`, the Fermat objective at `torricelliFermatPoint 0 z w` equals
`‖torricelliPoint z w‖`. -/
theorem fermatLength_eq_norm_torricelliPoint {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLeTwoPiDivThree 0 z w) :
    fermatObj 0 z w (torricelliFermatPoint 0 z w) = ‖torricelliPoint z w‖ := by
  have hzw' : 0 < (starRingEnd ℂ (z - 0) * (w - 0)).im := by rwa [sub_zero, sub_zero]
  simpa only [sub_zero] using fermatObj_torricelliFermatPoint_eq_norm hzw' hAng

/-- **Strict tripod point and argument identity**: for a positively oriented triangle `Δ(0, z, w)`
with all angles strictly less than `2π / 3`, `torricelliFermatPoint 0 z w` is a strict Fermat point
whose complex argument agrees with `Complex.arg (torricelliPoint z w)`. -/
theorem fermatPoint_strict_and_arg_eq {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 z w) :
    IsStrictFermatPoint 0 z w (torricelliFermatPoint 0 z w) ∧
      Complex.arg (torricelliFermatPoint 0 z w) = Complex.arg (torricelliPoint z w) := by
  have hzw' : 0 < (starRingEnd ℂ (z - 0) * (w - 0)).im := by rwa [sub_zero, sub_zero]
  refine ⟨isStrictFermatPoint_torricelliFermatPoint hzw' hAng, ?_⟩
  simpa only [sub_zero] using arg_torricelliFermatPoint_sub_eq_arg_of_allAnglesLt hzw' hAng

/-- **Boundary `2π / 3` sharpness witness**: at `(z, w) = (1, torricelliRoot ^ 2)`, the pair is
positively oriented with all angles at most `2π / 3`, yet `torricelliFermatPoint 0 z w = 0`, no
strict Fermat point exists, and `Complex.arg (torricelliFermatPoint 0 z w) ≠
Complex.arg (torricelliPoint z w)`. -/
theorem boundary_two_pi_div_three_arg_ne :
    0 < (starRingEnd ℂ (1 : ℂ) * (torricelliRoot ^ 2)).im ∧
      AllAnglesLeTwoPiDivThree 0 1 (torricelliRoot ^ 2) ∧
      torricelliFermatPoint 0 1 (torricelliRoot ^ 2) = 0 ∧
      ¬ (∃ P₀ : ℂ, IsStrictFermatPoint 0 1 (torricelliRoot ^ 2) P₀) ∧
      Complex.arg (torricelliFermatPoint 0 1 (torricelliRoot ^ 2)) ≠
        Complex.arg (torricelliPoint 1 (torricelliRoot ^ 2)) := by
  obtain ⟨him, hle, hp0, hno⟩ := not_isStrictFermatPoint_boundaryHex
  exact ⟨him, hle, hp0, hno, arg_boundaryHex_ne_arg_torricelliPoint.2.2⟩

/-- **Negative-orientation witness**: at `(z, w) = (-Complex.I, -1)`, `Complex.arg z <
Complex.arg w` and `AllAnglesLtTwoPiDivThree 0 z w`, yet `(starRingEnd ℂ z * w).im < 0` and
`‖torricelliPoint z w‖ < fermatObj 0 z w (torricelliFermatPoint 0 (-1) (-Complex.I))`. -/
theorem negativelyOriented_arg_lt_arg_length_ne :
    Complex.arg (-Complex.I) < Complex.arg (-1 : ℂ) ∧
      AllAnglesLtTwoPiDivThree 0 (-Complex.I) (-1) ∧
      (starRingEnd ℂ (-Complex.I) * (-1 : ℂ)).im < 0 ∧
      ‖torricelliPoint (-Complex.I) (-1)‖ <
        fermatObj 0 (-Complex.I) (-1) (torricelliFermatPoint 0 (-1) (-Complex.I)) := by
  have harg : Complex.arg (-Complex.I) < Complex.arg (-1 : ℂ) := by
    rw [Complex.arg_neg_I, Complex.arg_neg_one]
    linarith [Real.pi_pos]
  have him_pos : 0 < (starRingEnd ℂ (-1 : ℂ) * (-Complex.I)).im := by simp
  have him_neg : (starRingEnd ℂ (-Complex.I) * (-1 : ℂ)).im < 0 := by simp
  have hcoords : AllAnglesLtTwoPiDivThree 0 (-1) (-Complex.I) := by
    rw [allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him_pos]
    have hsq : ‖torricelliPoint (-1) (-Complex.I)‖ ^ 2 = 2 + √3 := by
      rw [normSq_torricelliPoint_coords]
      simp
      ring
    have hu2pos : 0 < ‖torricelliPoint (-1) (-Complex.I)‖ ^ 2 := by rw [hsq]; positivity
    refine ⟨div_pos ?_ hu2pos, div_pos ?_ hu2pos, div_pos ?_ hu2pos⟩
    · have hre : ⟪(-1 : ℂ), -Complex.I⟫ = 0 := by simp [Complex.inner]
      rw [hre, zero_add]
      exact div_pos (by simp) (by positivity)
    · have hre : ⟪-(-1 : ℂ), -Complex.I - (-1)⟫ = 1 := by simp [Complex.inner]
      rw [hre]
      positivity
    · have hre : ⟪-(-Complex.I), (-1 : ℂ) - (-Complex.I)⟫ = 1 := by simp [Complex.inner]
      rw [hre]
      positivity
  have hAng : AllAnglesLtTwoPiDivThree 0 (-Complex.I) (-1) := allAnglesLt_swap_right hcoords
  have hlt : ‖torricelliPoint (-Complex.I) (-1)‖ <
      fermatObj 0 (-Complex.I) (-1) (torricelliFermatPoint 0 (-1) (-Complex.I)) := by
    rw [← fermatObj_swap_right 0 (-Complex.I) (-1),
      fermatLength_eq_norm_torricelliPoint him_pos hcoords.le]
    have hsq1 : ‖torricelliPoint (-Complex.I) (-1)‖ ^ 2 = 2 - √3 := by
      rw [normSq_torricelliPoint_coords]
      simp
      ring
    have hsq2 : ‖torricelliPoint (-1) (-Complex.I)‖ ^ 2 = 2 + √3 := by
      rw [normSq_torricelliPoint_coords]
      simp
      ring
    have hsqrt3_pos : (0 : ℝ) < √3 := by positivity
    have hsq_lt : ‖torricelliPoint (-Complex.I) (-1)‖ ^ 2 <
        ‖torricelliPoint (-1) (-Complex.I)‖ ^ 2 := by
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt
  exact ⟨harg, hAng, him_neg, hlt⟩

/-- The *triangle length* `ℓ_Δ(A, B, C) = |A - B| + |A - C| + |B - C|` of an inscribed tripod
(`Tripods_on_the_Torus_v7.tex`, lines 371–373). -/
noncomputable def triangleLength (A B C : ℂ) : ℝ :=
  dist A B + dist A C + dist B C

/-- Definitional formula for `triangleLength`. -/
@[simp, grind =]
theorem triangleLength_def (A B C : ℂ) :
    triangleLength A B C = dist A B + dist A C + dist B C :=
  rfl

/-- By the triangle inequality, twice the Fermat length of `Δ(A, B, C)` exceeds its triangle
perimeter `triangleLength A B C` at most up to `triangleLength A B C < 2 * fermatObj A B C Q`
when `Q` is non-collinear, and in general `triangleLength A B C ≤ 2 * fermatObj A B C Q`. -/
theorem triangleLength_le_two_mul_fermatObj (A B C Q : ℂ) :
    triangleLength A B C ≤ 2 * fermatObj A B C Q := by
  simp only [triangleLength_def, fermatObj_def]
  linarith [dist_triangle A Q B, dist_triangle A Q C, dist_triangle B Q C,
    dist_comm Q B, dist_comm Q C]

end ComplexLengthAndWitnesses

end TorusTripod

end Papers.arxiv_2111_01891
