module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07604.RealCubicHomeo
public import Papers.arxiv_2108_07604.RealCubicUniformization
public import Papers.arxiv_2108_07604.SpecialOrbits

/-!
# Nontriviality on Elliptic Curves and Orbit Exit from `convexOctaRegion`

Formalizes the group projection `projToIdComp : W_λ(ℝ) →+ W_λ^0`, proves that every point of
`convexOctaRegion` (`\Psi ≠ 0`) projects into `W_λ^{0,+}`, establishes the algebraic translation
law for `T_3` on `W_λ(ℝ)` (`convCubicPt_t3Map`), proves Lemma 3.1 (`antiDiag_not_both_fixed`,
`lemma_3_1_not_id`) and Lemma 3.2 (`lemma_3_2_nontriv_translation`, ``), and
deduces forward and backward orbit exit from `convexOctaRegion` whenever `\Psi ≠ 0`
(`3proof.tex:214-275, 318-338`).

## Main declarations

* `Papers.arxiv_2108_07604.projToIdComp`: homomorphism `W_λ(ℝ) →+ identityComponentSubgroup`.
* `Papers.arxiv_2108_07604.antiDiag_not_both_fixed_by_t3Map_sq`: `T_3^2` cannot fix two
  distinct nonzero points of `E_λ ∩ {y = -x}` (`3proof.tex:229-247`).
* `Papers.arxiv_2108_07604.lemma_3_1_not_id`,
  `Papers.arxiv_2108_07604.lemma_3_2_nontriv_translation`: Lemma 3.1 and Lemma 3.2
  (``, `3proof.tex:224-274`).
* `Papers.arxiv_2108_07604.forward_orbit_exits_convexOctaRegion_of_psi_ne_zero`,
  `Papers.arxiv_2108_07604.backward_orbit_exits_convexOctaRegion_of_psi_ne_zero`: orbit exit
  for all `(x, y) ∈ convexOctaRegion` with `\Psi(x, y) ≠ 0`.

## Source correspondence

* `3proof.tex` lines 214–275 (``), 318–338
  (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Complex WeierstrassCurve
open scoped LinearAlgebra.Projectivization Topology

/-! ### 1. Group Projection `W_λ(ℝ) →+ W_λ^0` and Positivity on `convexOctaRegion` -/

/-- Canonical group homomorphism `W_λ(ℝ) →+ W_λ^0` sending `P ∈ W_λ^0` to `P` and `P ∈ W_λ^1`
to `P + T₀`. -/
noncomputable def projToIdComp {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toProjective.Point →+ identityComponentSubgroup h0 h2 hm2 where
  toFun P := @dite _ (IsIdentityComponentPoint lam P) (Classical.propDecidable _)
    (fun hP ↦ ⟨P, (mem_identityComponentSubgroup_iff h0 h2 hm2 P).mpr hP⟩)
    (fun hP ↦ ⟨P + octaRealTZero h0 h2 hm2,
      (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr
        ((add_octaRealTZero_mem_iff h0 h2 hm2 P).2.mp
          ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).not_left.mp hP))⟩)
  map_zero' := by
    have h0' : IsIdentityComponentPoint lam 0 := isIdentityComponentPoint_zero lam
    change @dite _ (IsIdentityComponentPoint lam 0) (Classical.propDecidable _) _ _ = 0
    rw [dite_eq_left_of_eq_true (eq_true h0')]
    rfl
  map_add' P Q := by
    let G := identityComponentSubgroup h0 h2 hm2
    have hT2 : octaRealTZero h0 h2 hm2 + octaRealTZero h0 h2 hm2 = 0 :=
      octaRealTZero_add_self h0 h2 hm2
    by_cases hP : IsIdentityComponentPoint lam P <;>
      by_cases hQ : IsIdentityComponentPoint lam Q
    · have hPQ : IsIdentityComponentPoint lam (P + Q) :=
        (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
          (G.add_mem ((mem_identityComponentSubgroup_iff h0 h2 hm2 P).mpr hP)
            ((mem_identityComponentSubgroup_iff h0 h2 hm2 Q).mpr hQ))
      change @dite _ (IsIdentityComponentPoint lam (P + Q)) (Classical.propDecidable _) _ _ =
        @dite _ (IsIdentityComponentPoint lam P) (Classical.propDecidable _) _ _ +
          @dite _ (IsIdentityComponentPoint lam Q) (Classical.propDecidable _) _ _
      rw [dite_eq_left_of_eq_true (eq_true hPQ), dite_eq_left_of_eq_true (eq_true hP),
        dite_eq_left_of_eq_true (eq_true hQ)]
      rfl
    · have hQT : IsIdentityComponentPoint lam (Q + octaRealTZero h0 h2 hm2) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 Q).2.mp
          ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 Q).not_left.mp hQ)
      have hPQ_T : IsIdentityComponentPoint lam ((P + Q) + octaRealTZero h0 h2 hm2) := by
        rw [add_assoc]
        exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
          (G.add_mem ((mem_identityComponentSubgroup_iff h0 h2 hm2 P).mpr hP)
            ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr hQT))
      have hPQ_oval : IsBoundedOvalPoint lam (P + Q) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 (P + Q)).2.mpr hPQ_T
      have hPQ : ¬ IsIdentityComponentPoint lam (P + Q) :=
        fun h ↦ (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 (P + Q)).mp h hPQ_oval
      change @dite _ (IsIdentityComponentPoint lam (P + Q)) (Classical.propDecidable _) _ _ =
        @dite _ (IsIdentityComponentPoint lam P) (Classical.propDecidable _) _ _ +
          @dite _ (IsIdentityComponentPoint lam Q) (Classical.propDecidable _) _ _
      rw [dite_eq_right_of_eq_false (eq_false hPQ), dite_eq_left_of_eq_true (eq_true hP),
        dite_eq_right_of_eq_false (eq_false hQ)]
      exact Subtype.ext (add_assoc P Q (octaRealTZero h0 h2 hm2))
    · have hPT : IsIdentityComponentPoint lam (P + octaRealTZero h0 h2 hm2) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 P).2.mp
          ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).not_left.mp hP)
      have hPQ_T : IsIdentityComponentPoint lam ((P + Q) + octaRealTZero h0 h2 hm2) := by
        have hid : (P + Q) + octaRealTZero h0 h2 hm2 = (P + octaRealTZero h0 h2 hm2) + Q := by
          abel
        rw [hid]
        exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
          (G.add_mem ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr hPT)
            ((mem_identityComponentSubgroup_iff h0 h2 hm2 Q).mpr hQ))
      have hPQ_oval : IsBoundedOvalPoint lam (P + Q) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 (P + Q)).2.mpr hPQ_T
      have hPQ : ¬ IsIdentityComponentPoint lam (P + Q) :=
        fun h ↦ (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 (P + Q)).mp h hPQ_oval
      change @dite _ (IsIdentityComponentPoint lam (P + Q)) (Classical.propDecidable _) _ _ =
        @dite _ (IsIdentityComponentPoint lam P) (Classical.propDecidable _) _ _ +
          @dite _ (IsIdentityComponentPoint lam Q) (Classical.propDecidable _) _ _
      rw [dite_eq_right_of_eq_false (eq_false hPQ), dite_eq_right_of_eq_false (eq_false hP),
        dite_eq_left_of_eq_true (eq_true hQ)]
      exact Subtype.ext (show (P + Q) + octaRealTZero h0 h2 hm2 =
        (P + octaRealTZero h0 h2 hm2) + Q by abel)
    · have hPT : IsIdentityComponentPoint lam (P + octaRealTZero h0 h2 hm2) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 P).2.mp
          ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).not_left.mp hP)
      have hQT : IsIdentityComponentPoint lam (Q + octaRealTZero h0 h2 hm2) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 Q).2.mp
          ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 Q).not_left.mp hQ)
      have hPQ : IsIdentityComponentPoint lam (P + Q) := by
        have hid : P + Q = (P + octaRealTZero h0 h2 hm2) + (Q + octaRealTZero h0 h2 hm2) := by
          calc P + Q = P + Q + (octaRealTZero h0 h2 hm2 + octaRealTZero h0 h2 hm2) := by
                rw [hT2, add_zero]
            _ = _ := by abel
        rw [hid]
        exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
          (G.add_mem ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr hPT)
            ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr hQT))
      change @dite _ (IsIdentityComponentPoint lam (P + Q)) (Classical.propDecidable _) _ _ =
        @dite _ (IsIdentityComponentPoint lam P) (Classical.propDecidable _) _ _ +
          @dite _ (IsIdentityComponentPoint lam Q) (Classical.propDecidable _) _ _
      rw [dite_eq_left_of_eq_true (eq_true hPQ), dite_eq_right_of_eq_false (eq_false hP),
        dite_eq_right_of_eq_false (eq_false hQ)]
      exact Subtype.ext (by
        change P + Q = (P + octaRealTZero h0 h2 hm2) + (Q + octaRealTZero h0 h2 hm2)
        calc P + Q = P + Q + (octaRealTZero h0 h2 hm2 + octaRealTZero h0 h2 hm2) := by
              rw [hT2, add_zero]
          _ = _ := by abel)

theorem projToIdComp_of_isIdentityComponentPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsIdentityComponentPoint lam P) :
    (projToIdComp h0 h2 hm2 P : (octaWeierstrassReal lam).toProjective.Point) = P := by
  dsimp only [projToIdComp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [dite_eq_left_of_eq_true (eq_true hP)]

theorem projToIdComp_of_isBoundedOvalPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsBoundedOvalPoint lam P) :
    (projToIdComp h0 h2 hm2 P : (octaWeierstrassReal lam).toProjective.Point) =
      P + octaRealTZero h0 h2 hm2 := by
  have hnot : ¬ IsIdentityComponentPoint lam P := fun h ↦
    (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mp h hP
  dsimp only [projToIdComp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

theorem projToIdComp_two_smul_octaRealShiftPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    (projToIdComp h0 h2 hm2 (2 • octaRealShiftPoint h0 h2 hm2) :
        (octaWeierstrassReal lam).toProjective.Point) =
      2 • octaRealShiftPoint h0 h2 hm2 := by
  apply projToIdComp_of_isIdentityComponentPoint h0 h2 hm2
  rw [two_nsmul]
  exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
    (two_smul_octaRealShiftPoint_mem_identityComponentSubgroup h0 h2 hm2)

theorem cubicVReal_of_psi_eq {x y lam : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpsi : psi x y = lam) : cubicVReal lam x y 1 = 0 :=
  (cubicVReal_eq_zero_iff_cubicV lam x y 1).mpr
    (by simpa using cubicV_real_of_psi_eq (mul_ne_zero hx hy) hpsi)

/-- Point in `realCubicSet (psi p.1 p.2)` corresponding to `p ∈ convexOctaRegion`. -/
noncomputable def convCubicPt {p : ℝ × ℝ} (hp : p ∈ convexOctaRegion) :
    realCubicSet (psi p.1 p.2) :=
  ⟨affineToRP2XY p.1 p.2, mem_realCubicSet_affineToRP2XY.mpr
    (cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
      (convexOctaRegion_pos hp).2.ne' rfl)⟩

@[simp]
theorem coe_convCubicPt {p : ℝ × ℝ} (hp : p ∈ convexOctaRegion) :
    (convCubicPt hp : ℙ ℝ (Fin 3 → ℝ)) = affineToRP2XY p.1 p.2 := by
  unfold convCubicPt; rfl

private lemma convCubicPt_weierstrass_eq {x y lam : ℝ} (hp : (x, y) ∈ convexOctaRegion)
    (hlam : psi x y = lam) (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular
      (-4 * lam / (x - y))
      (2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2)) :
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    ((wToEHomeo h0 h2 hm2).symm
      ⟨affineToRP2XY x y, mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
          (convexOctaRegion_pos hp).2.ne' hlam)⟩) =
      WeierstrassCurve.Projective.Point.fromAffine
        (.some (-4 * lam / (x - y))
          (2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2) hXY) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have hxy_ne : x ≠ y := by
    intro rfl
    apply h0
    rw [← hlam, psi_def]
    ring
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
  have hX8 : -4 * lam / (x - y) ≠ -8 := by
    intro hEq
    have hlin : 2 * (x - y) = lam := by rw [div_eq_iff hd] at hEq; linarith
    have hV : cubicVReal lam x y 1 = 0 :=
      cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
        (convexOctaRegion_pos hp).2.ne' hlam
    have hy' : y = x - lam / 2 := by linarith
    rw [hy', cubicVReal_def] at hV
    have hfac : lam * (lam - 2) * (lam + 2) = 0 := by linear_combination 8 * hV
    rcases mul_eq_zero.mp hfac with h1 | hm2'
    · rcases mul_eq_zero.mp h1 with rfl | h2'
      · exact h0 rfl
      · exact h2 (sub_eq_zero.mp h2')
    · exact hm2 (add_eq_zero_iff_eq_neg.mp hm2')
  set X := -4 * lam / (x - y)
  set Y := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2
  have hX0 : X ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h0) hd
  have h8 : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
  have hden : -X * (X + 8) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hX0) h8
  have hw1 : (weierstrassToAffineReal lam X Y).1 = x := by
    simp only [weierstrassToAffineReal_def]
    rw [div_eq_iff hden]
    dsimp only [X, Y]
    field_simp [hd]
    ring
  have hw2 : (weierstrassToAffineReal lam X Y).2 = y := by
    simp only [weierstrassToAffineReal_def]
    rw [div_eq_iff hden]
    dsimp only [X, Y]
    field_simp [hd]
    ring
  set Q := WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)
  apply (wToEHomeo h0 h2 hm2).injective
  apply Subtype.ext
  rw [(wToEHomeo h0 h2 hm2).apply_symm_apply, coe_wToEHomeo_apply,
    wToEPoint_fromAffine_some h0 h2 hm2 hXY hX8, hw1, hw2]

private lemma nonsingular_affineToWeierstrassReal {x y lam : ℝ} (hp : (x, y) ∈ convexOctaRegion)
    (hlam : psi x y = lam) (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (octaWeierstrassReal lam).toAffine.Nonsingular
      (-4 * lam / (x - y))
      (2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have hxy_ne : x ≠ y := by
    intro rfl
    apply h0
    rw [← hlam, psi_def]
    ring
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
  have hV : cubicVReal lam x y 1 = 0 :=
    cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
      (convexOctaRegion_pos hp).2.ne' hlam
  rw [cubicVReal_def] at hV
  refine (octaWeierstrassReal lam).toAffine.equation_iff_nonsingular.mp ?_
  rw [octaWeierstrassReal_affine_equation_iff]
  field_simp [hd]
  linear_combination 64 * (2 * (x - y) - lam) * hV

/-- Every `(x, y) ∈ convexOctaRegion` with `λ = Ψ(x, y) ≠ 0` projects under `projToIdComp` into
the open upper half `W_λ^{0,+}` (`3proof.tex:318-334`). -/
theorem isIdCompPosY_projToIdComp_convex_of_eq {x y lam : ℝ} (hp : (x, y) ∈ convexOctaRegion)
    (hlam : psi x y = lam) (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    IsIdCompPosY lam
      (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm
        ⟨affineToRP2XY x y, mem_realCubicSet_affineToRP2XY.mpr
          (cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
            (convexOctaRegion_pos hp).2.ne' hlam)⟩)).1 := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have hXY := nonsingular_affineToWeierstrassReal hp hlam h0 h2 hm2
  set X := -4 * lam / (x - y)
  set Y := 2 * lam * (2 * lam - 4 * (x - y)) * (x + y) / (x - y) ^ 2
  set Q := WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)
  have hQ_eq : (wToEHomeo h0 h2 hm2).symm
      ⟨affineToRP2XY x y, mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
          (convexOctaRegion_pos hp).2.ne' hlam)⟩ = Q :=
    convCubicPt_weierstrass_eq hp hlam h0 h2 hm2 hXY
  rw [hQ_eq]
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos hp
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp hp
  have hxy_pos : 0 < x * y := mul_pos hx hy
  have hxy_ne : x ≠ y := by
    intro rfl; apply h0; rw [← hlam, psi_def]; ring
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
  have hdiff_lt : (x - y) ^ 2 < 1 := by
    have hid : (x - y) ^ 2 + (x + y - 1) ^ 2 = 2 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := by ring
    nlinarith [sq_nonneg (x + y - 1)]
  have hX_simp : X = -4 * (x ^ 2 + y ^ 2 - 1) / (x * y) := by
    simp only [X, ← hlam, psi_def]
    field_simp [hd, hx.ne', hy.ne']
  have hY_simp : Y = 4 * (x ^ 2 + y ^ 2 - 1) * ((x - y) ^ 2 - 1) * (x + y) / (x ^ 2 * y ^ 2) := by
    simp only [Y, ← hlam, psi_def]
    field_simp [hd, hx.ne', hy.ne']
    ring
  have hrad_ne : x ^ 2 + y ^ 2 - 1 ≠ 0 := by
    intro hr0
    apply h0
    rw [← hlam, psi_def, hr0, mul_zero, zero_div]
  rcases lt_or_gt_of_ne hrad_ne with hlt | hgt
  · have hX_pos : 0 < X := by
      rw [hX_simp]
      exact div_pos (by linarith) hxy_pos
    have hY_pos : 0 < Y := by
      rw [hY_simp]
      have hnum : 0 < 4 * (x ^ 2 + y ^ 2 - 1) * ((x - y) ^ 2 - 1) * (x + y) :=
        mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      exact div_pos hnum (by positivity)
    have hQ_id : IsIdentityComponentPoint lam Q :=
      (isIdentityComponentPoint_fromAffine_some h0 h2 hm2 hXY).mpr hX_pos
    rw [projToIdComp_of_isIdentityComponentPoint h0 h2 hm2 hQ_id]
    exact (isIdCompPosY_fromAffine_some h0 h2 hm2 hXY).mpr ⟨hX_pos, hY_pos⟩
  · have hX_neg : X < 0 := by
      rw [hX_simp]
      exact div_neg_of_neg_of_pos (by linarith) hxy_pos
    have hY_neg : Y < 0 := by
      rw [hY_simp]
      have hnum : 4 * (x ^ 2 + y ^ 2 - 1) * ((x - y) ^ 2 - 1) * (x + y) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hX8 : X ≠ -8 := by
      intro hEq
      have hlin : 2 * (x - y) = lam := by
        dsimp only [X] at hEq
        rw [div_eq_iff hd] at hEq
        linarith
      have hV := cubicVReal_of_psi_eq hx.ne' hy.ne' hlam
      have hy' : y = x - lam / 2 := by linear_combination -(1 / 2 : ℝ) * hlin
      rw [hy', cubicVReal_def] at hV
      have hfac : lam * (lam - 2) * (lam + 2) = 0 := by linear_combination 8 * hV
      rcases mul_eq_zero.mp hfac with h1 | hm2'
      · rcases mul_eq_zero.mp h1 with h0' | h2'
        · exact h0 h0'
        · exact h2 (sub_eq_zero.mp h2')
      · exact hm2 (add_eq_zero_iff_eq_neg.mp hm2')
    have hQ_oval : IsBoundedOvalPoint lam Q :=
      (isBoundedOvalPoint_fromAffine_some h0 h2 hm2 hXY).mpr hX_neg
    rw [projToIdComp_of_isBoundedOvalPoint h0 h2 hm2 hQ_oval]
    obtain ⟨h', hadd⟩ := add_octaRealTZero_coords h0 h2 hm2 hXY hX8
    rw [hadd]
    have hQT_id : IsIdentityComponentPoint lam
        (WeierstrassCurve.Projective.Point.fromAffine
          (.some (-8 * (X + 2 * lam ^ 2) / (X + 8))
            (16 * Y * (lam ^ 2 - 4) / (X + 8) ^ 2) h')) := by
      rw [← hadd]
      exact (add_octaRealTZero_mem_iff h0 h2 hm2 Q).2.mp hQ_oval
    have hX'_pos : 0 < -8 * (X + 2 * lam ^ 2) / (X + 8) :=
      (isIdentityComponentPoint_fromAffine_some h0 h2 hm2 h').mp hQT_id
    obtain ⟨hlam_lo, hlam_hi⟩ := psi_mem_Ioo_neg_two_two_of_mem_convexOctaRegion hp
    rw [hlam] at hlam_lo hlam_hi
    have hlam4_neg : lam ^ 2 - 4 < 0 := by nlinarith
    have h8_ne : X + 8 ≠ 0 := fun h ↦ hX8 (by linarith)
    have hY'_pos : 0 < 16 * Y * (lam ^ 2 - 4) / (X + 8) ^ 2 :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) hlam4_neg) (sq_pos_of_ne_zero h8_ne)
    exact (isIdCompPosY_fromAffine_some h0 h2 hm2 h').mpr ⟨hX'_pos, hY'_pos⟩

theorem isIdCompPosY_projToIdComp_convex {x y : ℝ} (hp : (x, y) ∈ convexOctaRegion)
    (h0 : psi x y ≠ 0) :
    let hpm := psi_ne_pm_two_of_mem_convexOctaRegion hp
    IsIdCompPosY (psi x y)
      (projToIdComp h0 hpm.1 hpm.2 ((wToEHomeo h0 hpm.1 hpm.2).symm (convCubicPt hp))).1 := by
  intro hpm
  exact isIdCompPosY_projToIdComp_convex_of_eq hp rfl h0 hpm.1 hpm.2

/-! ### 2. Real Translation Law for `T_3` on `W_λ(ℝ)` -/

private lemma t3DenomComplex_ofReal (x y : ℝ) :
    t3DenomComplex (x : ℂ) (y : ℂ) = ((t3Denom x y : ℝ) : ℂ) := by
  have hDC : t3DenomComplex (x : ℂ) (y : ℂ) =
      (1 + (x : ℂ) + (y : ℂ)) * (((x : ℂ) - (y : ℂ)) ^ 2 +
        2 * ((x : ℂ) + (y : ℂ)) * ((x : ℂ) - (y : ℂ)) ^ 2 +
        ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ^ 2) := rfl
  rw [hDC, t3Denom_factor]
  push_cast
  ring

private lemma t3MapComplex_ofReal (x y : ℝ) :
    t3MapComplex ((x : ℂ), (y : ℂ)) = (((t3Map (x, y)).1 : ℂ), ((t3Map (x, y)).2 : ℂ)) := by
  have hMC : t3MapComplex ((x : ℂ), (y : ℂ)) =
      let A := ((x : ℂ) + (y : ℂ) + (x : ℂ) ^ 2 + (y : ℂ) ^ 2) / t3DenomComplex (x : ℂ) (y : ℂ)
      let B := ((x : ℂ) - (y : ℂ)) * (1 + 2 * (x : ℂ) + 2 * (y : ℂ) + (x : ℂ) ^ 2 + (y : ℂ) ^ 2)
      (-A * (x : ℂ) * (B - 2 * (x : ℂ) * (y : ℂ)),
        A * (y : ℂ) * (B + 2 * (x : ℂ) * (y : ℂ))) := rfl
  rw [hMC, t3DenomComplex_ofReal]
  simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def]
  push_cast
  exact Prod.ext (by ring) (by ring)

/-- Algebraic translation law on `W_λ(ℝ)` along any step `p ↦ T_3(p)` staying in
`convexOctaRegion` (`psi p.1 p.2 ≠ 0`). -/
theorem wToEHomeo_symm_t3Map {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {p : ℝ × ℝ} (hp : p ∈ convexOctaRegion) (htp : t3Map p ∈ convexOctaRegion)
    (hpsi : psi p.1 p.2 = lam) :
    let hp_pt : realCubicSet lam :=
      ⟨affineToRP2XY p.1 p.2, mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos hp).1.ne'
          (convexOctaRegion_pos hp).2.ne' hpsi)⟩
    let hpsi' : psi (t3Map p).1 (t3Map p).2 = lam := by
      rw [psi_t3Map (convexOctaRegion_pos hp).1.ne' (convexOctaRegion_pos hp).2.ne'
        (convexOctaRegion_pos htp).1.ne' (convexOctaRegion_pos htp).2.ne', hpsi]
    let htp_pt : realCubicSet lam :=
      ⟨affineToRP2XY (t3Map p).1 (t3Map p).2, mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos htp).1.ne'
          (convexOctaRegion_pos htp).2.ne' hpsi')⟩
    (wToEHomeo h0 h2 hm2).symm htp_pt =
      (wToEHomeo h0 h2 hm2).symm hp_pt + octaRealShiftPoint h0 h2 hm2 := by
  intro hp_pt hpsi' htp_pt
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  have hEll : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  have hp_pos := convexOctaRegion_pos hp
  have htp_pos := convexOctaRegion_pos htp
  have hxy : p.1 ≠ p.2 := by
    intro heq; apply h0; rw [← hpsi, psi_def, heq]; ring
  have hxy' : (t3Map p).1 ≠ (t3Map p).2 := by
    intro heq; apply h0; rw [← hpsi', psi_def, heq]; ring
  have htp' : ((t3Map p).1, (t3Map p).2) ∈ convexOctaRegion := htp
  have hXY := nonsingular_affineToWeierstrassReal hp hpsi h0 h2 hm2
  have hXY' := nonsingular_affineToWeierstrassReal htp' hpsi' h0 h2 hm2
  have hp_w : (wToEHomeo h0 h2 hm2).symm hp_pt =
      WeierstrassCurve.Projective.Point.fromAffine
        (.some (-4 * lam / (p.1 - p.2))
          (2 * lam * (2 * lam - 4 * (p.1 - p.2)) * (p.1 + p.2) / (p.1 - p.2) ^ 2) hXY) :=
    convCubicPt_weierstrass_eq hp hpsi h0 h2 hm2 hXY
  have htp_w : (wToEHomeo h0 h2 hm2).symm htp_pt =
      WeierstrassCurve.Projective.Point.fromAffine
        (.some (-4 * lam / ((t3Map p).1 - (t3Map p).2))
          (2 * lam * (2 * lam - 4 * ((t3Map p).1 - (t3Map p).2)) *
            ((t3Map p).1 + (t3Map p).2) / ((t3Map p).1 - (t3Map p).2) ^ 2) hXY') :=
    convCubicPt_weierstrass_eq htp' hpsi' h0 h2 hm2 hXY'
  rw [hp_w, htp_w]
  apply realToComplexPoint_injective h0 h2 hm2
  rw [map_add, realToComplexPoint_octaRealShiftPoint h0 h2 hm2 hEll]
  have hVc : cubicV (lam : ℂ) (p.1 : ℂ) (p.2 : ℂ) 1 = 0 :=
    cubicV_real_of_psi_eq (mul_ne_zero hp_pos.1.ne' hp_pos.2.ne') hpsi
  have hVc' : cubicV (lam : ℂ) ((t3Map p).1 : ℂ) ((t3Map p).2 : ℂ) 1 = 0 :=
    cubicV_real_of_psi_eq (mul_ne_zero htp_pos.1.ne' htp_pos.2.ne') hpsi'
  have hxyc : (p.1 : ℂ) ≠ (p.2 : ℂ) := by exact_mod_cast hxy
  have hxyc' : ((t3Map p).1 : ℂ) ≠ ((t3Map p).2 : ℂ) := by exact_mod_cast hxy'
  have hDc : t3DenomComplex (p.1 : ℂ) (p.2 : ℂ) ≠ 0 := by
    rw [t3DenomComplex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (t3Denom_pos_of_pos hp_pos.1 hp_pos.2).ne'
  have hXYC : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular
      ((-4 * lam / (p.1 - p.2) : ℝ) : ℂ)
      ((2 * lam * (2 * lam - 4 * (p.1 - p.2)) * (p.1 + p.2) / (p.1 - p.2) ^ 2 : ℝ) : ℂ) :=
    octaWeierstrass_real_nonsingular_ofReal hXY
  have hXYC' : (octaWeierstrass (lam : ℂ)).toAffine.Nonsingular
      ((-4 * lam / ((t3Map p).1 - (t3Map p).2) : ℝ) : ℂ)
      ((2 * lam * (2 * lam - 4 * ((t3Map p).1 - (t3Map p).2)) * ((t3Map p).1 + (t3Map p).2) /
        ((t3Map p).1 - (t3Map p).2) ^ 2 : ℝ) : ℂ) :=
    octaWeierstrass_real_nonsingular_ofReal hXY'
  rw [realToComplexPoint_fromAffine_some h0 h2 hm2 hXY hXYC,
    realToComplexPoint_fromAffine_some h0 h2 hm2 hXY' hXYC']
  have hcast1 :
      WeierstrassCurve.Projective.Point.fromAffine (.some
        ((-4 * lam / (p.1 - p.2) : ℝ) : ℂ)
        ((2 * lam * (2 * lam - 4 * (p.1 - p.2)) * (p.1 + p.2) / (p.1 - p.2) ^ 2 : ℝ) : ℂ)
        hXYC) =
      affineToWeierstrass hEll hVc hxyc := by
    apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
    have hdef : affineToWeierstrass hEll hVc hxyc =
        WeierstrassCurve.Projective.Point.fromAffine (.some _ _
          ((octaWeierstrass (lam : ℂ)).toAffine.equation_iff_nonsingular.mp
            (octaWeierstrass_equation_affineToWeierstrassCoords hVc hxyc))) := rfl
    rw [hdef]
    simp only [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
    rw [toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hAW : affineToWeierstrassCoords (lam : ℂ) (p.1 : ℂ) (p.2 : ℂ) =
        (-4 * (lam : ℂ) / ((p.1 : ℂ) - (p.2 : ℂ)),
          2 * (lam : ℂ) * (2 * (lam : ℂ) - 4 * ((p.1 : ℂ) - (p.2 : ℂ))) *
            ((p.1 : ℂ) + (p.2 : ℂ)) / ((p.1 : ℂ) - (p.2 : ℂ)) ^ 2) := rfl
    rw [hAW]
    push_cast
    exact ⟨rfl, rfl⟩
  have hVc'' : cubicV (lam : ℂ) (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1
      (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2 1 = 0 := by
    rw [t3MapComplex_ofReal]; exact hVc'
  have hxyc'' : (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1 ≠
      (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2 := by
    rw [t3MapComplex_ofReal]; exact hxyc'
  have hcast2 :
      WeierstrassCurve.Projective.Point.fromAffine (.some
        ((-4 * lam / ((t3Map p).1 - (t3Map p).2) : ℝ) : ℂ)
        ((2 * lam * (2 * lam - 4 * ((t3Map p).1 - (t3Map p).2)) * ((t3Map p).1 + (t3Map p).2) /
          ((t3Map p).1 - (t3Map p).2) ^ 2 : ℝ) : ℂ)
        hXYC') =
      affineToWeierstrass hEll hVc'' hxyc'' := by
    apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
    have hdef : affineToWeierstrass hEll hVc'' hxyc'' =
        WeierstrassCurve.Projective.Point.fromAffine (.some _ _
          ((octaWeierstrass (lam : ℂ)).toAffine.equation_iff_nonsingular.mp
            (octaWeierstrass_equation_affineToWeierstrassCoords hVc'' hxyc''))) := rfl
    rw [hdef]
    simp only [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply]
    rw [toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hAW : affineToWeierstrassCoords (lam : ℂ) (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1
          (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2 =
        (-4 * (lam : ℂ) / ((t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1 -
            (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2),
          2 * (lam : ℂ) * (2 * (lam : ℂ) - 4 * ((t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1 -
            (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2)) *
            ((t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1 + (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2) /
            ((t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).1 -
              (t3MapComplex ((p.1 : ℂ), (p.2 : ℂ))).2) ^ 2) := rfl
    rw [hAW, t3MapComplex_ofReal]
    push_cast
    exact ⟨rfl, rfl⟩
  rw [hcast1, hcast2]
  exact affineToWeierstrass_t3MapComplex hEll (Complex.ofReal_ne_zero.mpr h0)
    hVc hxyc hDc hVc'' hxyc''

/-! ### 3. Lemma 3.1, Lemma 3.2 (``), and Orbit Exit -/

private lemma t3Map_sq_antiDiag_denom_zero {x : ℝ} (hx : x ≠ 0) (h4 : 4 * x ^ 4 + x ^ 2 - 1 = 0) :
    (t3Map^[2]) (x, -x) = (0, 0) := by
  have hden1 : t3Denom x (-x) = 4 * x ^ 2 * (1 + x ^ 2) := by
    rw [t3Denom_factor]; ring
  have hsq1 : 1 + x ^ 2 ≠ 0 := by positivity
  have hstep1 : t3Map (x, -x) =
      (-x ^ 2 * (1 + x + 2 * x ^ 2) / (1 + x ^ 2),
        -x ^ 2 * (1 - x + 2 * x ^ 2) / (1 + x ^ 2)) := by
    simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden1, Prod.mk.injEq]
    constructor <;> · field_simp [hx, hsq1]; ring
  set u := t3Map (x, -x)
  have hu_sum : 1 + u.1 + u.2 = 0 := by
    rw [hstep1]
    field_simp [hsq1]
    linear_combination -h4
  have hu_den : t3Denom u.1 u.2 = 0 := by
    rw [t3Denom_factor, hu_sum, zero_mul]
  rw [Function.iterate_succ_apply', Function.iterate_one]
  change t3Map u = (0, 0)
  simp only [t3Map_def, t3A_def, hu_den, div_zero, neg_zero, zero_mul]

/-- **Lemma 3.1 (anti-diagonal obstruction, `3proof.tex:229-247`)**: `T_3^2` cannot fix two
distinct nonzero points `(x₁, -x₁)` and `(x₂, -x₂)` of the same curve `E_λ`. -/
theorem antiDiag_not_both_fixed_by_t3Map_sq {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hne : x₁ ≠ x₂) (hpsi : psi x₁ (-x₁) = psi x₂ (-x₂)) :
    ¬ ((t3Map^[2]) (x₁, -x₁) = (x₁, -x₁) ∧ (t3Map^[2]) (x₂, -x₂) = (x₂, -x₂)) := by
  have hroot : ∀ x : ℝ, x ≠ 0 → (t3Map^[2]) (x, -x) = (x, -x) →
      x = (1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2) ∨
        x = -((1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)) := by
    intro x hx hfix
    have h4 : 4 * x ^ 4 + x ^ 2 - 1 ≠ 0 := by
      intro h4
      rw [t3Map_sq_antiDiag_denom_zero hx h4] at hfix
      exact hx (congrArg Prod.fst hfix).symm
    have hden_pos : 0 < 1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8 := by
      have hid : 1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8 =
          (1 - x ^ 2) ^ 2 + 24 * x ^ 6 + 16 * x ^ 8 := by ring
      rw [hid]; positivity
    have hsum0 : ((t3Map^[2]) (x, -x)).1 + ((t3Map^[2]) (x, -x)).2 = 0 := by
      rw [hfix]; simp
    rw [t3Map_sq_antiDiag_sum hx, div_eq_zero_iff] at hsum0
    have hpoly : antiDiagFixedPoly x = 0 := by
      rcases hsum0 with hnum | hden
      · exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
      · exact absurd hden (mul_ne_zero h4 hden_pos.ne')
    exact (antiDiagFixedPoly_eq_zero_iff x).mp hpoly
  rintro ⟨hfix₁, hfix₂⟩
  obtain ⟨hanti, hnz⟩ := psi_antiDiagFixed_antisymm
  set r₀ := (1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)
  rcases hroot x₁ hx₁ hfix₁ with rfl | rfl <;>
    rcases hroot x₂ hx₂ hfix₂ with rfl | rfl
  · exact hne rfl
  · exact hnz (by linarith [hanti, hpsi])
  · exact hnz (by linarith [hanti, hpsi])
  · exact hne rfl

/-- Induced action of `f = T_3^2` on `realCubicSet lam` (`P ↦ P + 2 • Q_λ` on `W_λ(ℝ)`). -/
noncomputable def cubicSqOnCurve {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (p : realCubicSet lam) : realCubicSet lam :=
  wToEHomeo h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm p + 2 • octaRealShiftPoint h0 h2 hm2)

theorem cubicSqOnCurve_preserves_comp0 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {p : realCubicSet lam} (hp : p.1 ∈ realCubicComp0 h0 h2 hm2) :
    (cubicSqOnCurve h0 h2 hm2 p).1 ∈ realCubicComp0 h0 h2 hm2 := by
  obtain ⟨P, hP, hPeq⟩ := (mem_realCubicComp0_iff h0 h2 hm2).mp hp
  have hsymm : (wToEHomeo h0 h2 hm2).symm p = P := by
    apply (wToEHomeo h0 h2 hm2).injective
    apply Subtype.ext
    rw [(wToEHomeo h0 h2 hm2).apply_symm_apply, hPeq]
  refine (mem_realCubicComp0_iff h0 h2 hm2).mpr
    ⟨P + 2 • octaRealShiftPoint h0 h2 hm2, ?_, ?_⟩
  · rw [two_nsmul]
    exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
      ((identityComponentSubgroup h0 h2 hm2).add_mem
        ((mem_identityComponentSubgroup_iff h0 h2 hm2 P).mpr hP)
        (two_smul_octaRealShiftPoint_mem_identityComponentSubgroup h0 h2 hm2))
  · simp only [cubicSqOnCurve, hsymm]

theorem cubicSqOnCurve_preserves_comp1 {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {p : realCubicSet lam} (hp : p.1 ∈ realCubicComp1 h0 h2 hm2) :
    (cubicSqOnCurve h0 h2 hm2 p).1 ∈ realCubicComp1 h0 h2 hm2 := by
  obtain ⟨P, hP, hPeq⟩ := (mem_realCubicComp1_iff h0 h2 hm2).mp hp
  have hsymm : (wToEHomeo h0 h2 hm2).symm p = P := by
    apply (wToEHomeo h0 h2 hm2).injective
    apply Subtype.ext
    rw [(wToEHomeo h0 h2 hm2).apply_symm_apply, hPeq]
  refine (mem_realCubicComp1_iff h0 h2 hm2).mpr
    ⟨P + 2 • octaRealShiftPoint h0 h2 hm2, ?_, ?_⟩
  · have hPT : IsIdentityComponentPoint lam (P + octaRealTZero h0 h2 hm2) :=
      (add_octaRealTZero_mem_iff h0 h2 hm2 P).2.mp hP
    have hsum_id : IsIdentityComponentPoint lam
        ((P + 2 • octaRealShiftPoint h0 h2 hm2) + octaRealTZero h0 h2 hm2) := by
      have hid : (P + 2 • octaRealShiftPoint h0 h2 hm2) + octaRealTZero h0 h2 hm2 =
          (P + octaRealTZero h0 h2 hm2) +
            (octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2) := by
        rw [two_nsmul]; abel
      rw [hid]
      exact (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp
        ((identityComponentSubgroup h0 h2 hm2).add_mem
          ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr hPT)
          (two_smul_octaRealShiftPoint_mem_identityComponentSubgroup h0 h2 hm2))
    exact (add_octaRealTZero_mem_iff h0 h2 hm2 _).2.mpr hsum_id
  · simp only [cubicSqOnCurve, hsymm]

/-- **Lemma 3.1 (`3proof.tex:224-226`)**: `f = T_3^2` cannot be the identity on either real
component `C₀` or `C₁` of `E_λ ∩ ℝℙ²`. -/
theorem lemma_3_1_not_id {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    (∃ p : realCubicSet lam, p.1 ∈ realCubicComp0 h0 h2 hm2 ∧ cubicSqOnCurve h0 h2 hm2 p ≠ p) ∧
    (∃ p : realCubicSet lam, p.1 ∈ realCubicComp1 h0 h2 hm2 ∧ cubicSqOnCurve h0 h2 hm2 p ≠ p) := by
  have h2Q : 2 • octaRealShiftPoint h0 h2 hm2 ≠ 0 := by
    rw [two_nsmul]; exact octaRealShiftPoint_add_self_ne_zero h0 h2 hm2
  have hne : ∀ P : (octaWeierstrassReal lam).toProjective.Point,
      cubicSqOnCurve h0 h2 hm2 (wToEHomeo h0 h2 hm2 P) ≠ wToEHomeo h0 h2 hm2 P := by
    intro P heq
    apply h2Q
    have heq' := (wToEHomeo h0 h2 hm2).injective heq
    rw [(wToEHomeo h0 h2 hm2).symm_apply_apply] at heq'
    exact add_left_cancel (a := P) (by simpa [add_zero] using heq')
  exact ⟨⟨wToEHomeo h0 h2 hm2 0,
      (mem_realCubicComp0_iff h0 h2 hm2).mpr ⟨0, isIdentityComponentPoint_zero lam, rfl⟩,
      hne 0⟩,
    ⟨wToEHomeo h0 h2 hm2 (octaRealTZero h0 h2 hm2),
      (mem_realCubicComp1_iff h0 h2 hm2).mpr
        ⟨octaRealTZero h0 h2 hm2, octaRealTZero_isBoundedOvalPoint h0 h2 hm2, rfl⟩,
      hne (octaRealTZero h0 h2 hm2)⟩⟩

/-- Flat coordinate chart `realCubicSet lam → UnitAddCircle` combining `wToEHomeo.symm`,
`projToIdComp`, and `identityComponentEquivUnitAddCircle`. -/
noncomputable def realCubicFlatCoord {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (p : realCubicSet lam) : UnitAddCircle :=
  identityComponentEquivUnitAddCircle h0 h2 hm2
    (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm p))

/-- **Lemma 3.2 (``, `3proof.tex:258-261`)**: `f = T_3^2` acts on each component
`C₀` and `C₁` of `E_λ ∩ ℝℙ²` as a nontrivial translation `θ ↦ θ + α` (`α ≠ 0`) under a flat
circle homeomorphism `Υ ≃ₜ UnitAddCircle`. -/
theorem lemma_3_2_nontriv_translation {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    ∃ α : UnitAddCircle, α ≠ 0 ∧
      (∀ p : realCubicSet lam,
        realCubicFlatCoord h0 h2 hm2 (cubicSqOnCurve h0 h2 hm2 p) =
          realCubicFlatCoord h0 h2 hm2 p + α) ∧
      (∃ φ₀ : {p : realCubicSet lam // p.1 ∈ realCubicComp0 h0 h2 hm2} ≃ₜ UnitAddCircle,
        ∀ p, φ₀ p = realCubicFlatCoord h0 h2 hm2 p.1) ∧
      (∃ φ₁ : {p : realCubicSet lam // p.1 ∈ realCubicComp1 h0 h2 hm2} ≃ₜ UnitAddCircle,
        ∀ p, φ₁ p = realCubicFlatCoord h0 h2 hm2 p.1) := by
  let e := identityComponentEquivUnitAddCircle h0 h2 hm2
  let step : identityComponentSubgroup h0 h2 hm2 :=
    projToIdComp h0 h2 hm2 (2 • octaRealShiftPoint h0 h2 hm2)
  have hstep_ne : step ≠ 0 := by
    intro h0'
    apply octaRealShiftPoint_add_self_ne_zero h0 h2 hm2
    have hval := congrArg Subtype.val h0'
    rw [projToIdComp_two_smul_octaRealShiftPoint, two_nsmul] at hval
    exact hval
  refine ⟨e step, fun h ↦ hstep_ne (e.injective (h.trans (map_zero e).symm)), ?_, ?_, ?_⟩
  · intro p
    dsimp only [step, e, realCubicFlatCoord, cubicSqOnCurve]
    rw [(wToEHomeo h0 h2 hm2).symm_apply_apply, map_add, map_add]
  · let toF : {p : realCubicSet lam // p.1 ∈ realCubicComp0 h0 h2 hm2} → UnitAddCircle :=
      fun p ↦ realCubicFlatCoord h0 h2 hm2 p.1
    let invF : UnitAddCircle → {p : realCubicSet lam // p.1 ∈ realCubicComp0 h0 h2 hm2} :=
      fun θ ↦ ⟨wToEHomeo h0 h2 hm2 (e.symm θ).1,
        (mem_realCubicComp0_iff h0 h2 hm2).mpr
          ⟨(e.symm θ).1, (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp (e.symm θ).2, rfl⟩⟩
    have hleft : Function.LeftInverse invF toF := by
      rintro ⟨p, hp⟩
      obtain ⟨P, hP, hPeq⟩ := (mem_realCubicComp0_iff h0 h2 hm2).mp hp
      apply Subtype.ext; apply Subtype.ext
      have hsymm : (wToEHomeo h0 h2 hm2).symm p = P := by
        apply (wToEHomeo h0 h2 hm2).injective; apply Subtype.ext
        rw [(wToEHomeo h0 h2 hm2).apply_symm_apply, hPeq]
      dsimp only [invF, toF, realCubicFlatCoord, e]
      rw [hsymm, e.symm_apply_apply, projToIdComp_of_isIdentityComponentPoint h0 h2 hm2 hP,
        ← hPeq]
    have hright : Function.RightInverse invF toF := by
      intro θ
      dsimp only [invF, toF, realCubicFlatCoord, e]
      rw [(wToEHomeo h0 h2 hm2).symm_apply_apply]
      have hpr : projToIdComp h0 h2 hm2 (e.symm θ).1 = e.symm θ :=
        Subtype.ext (projToIdComp_of_isIdentityComponentPoint h0 h2 hm2
          ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp (e.symm θ).2))
      rw [hpr, e.apply_symm_apply]
    have hinv_cont : Continuous invF :=
      Continuous.subtype_mk
        ((wToEHomeo h0 h2 hm2).continuous.comp (continuous_subtype_val.comp e.symm.continuous)) _
    let e_symm := hinv_cont.homeoOfEquivCompactToT2
      (f := ⟨invF, toF, hright, hleft⟩)
    refine ⟨e_symm.symm, fun p ↦ ?_⟩
    have hfn : ∀ θ : UnitAddCircle, e_symm θ = invF θ := fun θ ↦
      congrArg (fun q : UnitAddCircle ≃ {p : realCubicSet lam // p.1 ∈ realCubicComp0 h0 h2 hm2} ↦
        q θ) (hinv_cont.toEquiv_homeoOfEquivCompactToT2 (f := ⟨invF, toF, hright, hleft⟩))
    apply hright.injective
    have h1 : e_symm (e_symm.symm p) = p := e_symm.apply_symm_apply p
    rw [hfn] at h1
    rw [h1]
    exact (hleft p).symm
  · let toF : {p : realCubicSet lam // p.1 ∈ realCubicComp1 h0 h2 hm2} → UnitAddCircle :=
      fun p ↦ realCubicFlatCoord h0 h2 hm2 p.1
    let invF : UnitAddCircle → {p : realCubicSet lam // p.1 ∈ realCubicComp1 h0 h2 hm2} :=
      fun θ ↦ ⟨wToEHomeo h0 h2 hm2 ((e.symm θ).1 + octaRealTZero h0 h2 hm2),
        (mem_realCubicComp1_iff h0 h2 hm2).mpr
          ⟨(e.symm θ).1 + octaRealTZero h0 h2 hm2,
            (add_octaRealTZero_mem_iff h0 h2 hm2 (e.symm θ).1).1.mp
              ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp (e.symm θ).2), rfl⟩⟩
    have hleft : Function.LeftInverse invF toF := by
      rintro ⟨p, hp⟩
      obtain ⟨P, hP, hPeq⟩ := (mem_realCubicComp1_iff h0 h2 hm2).mp hp
      apply Subtype.ext; apply Subtype.ext
      have hsymm : (wToEHomeo h0 h2 hm2).symm p = P := by
        apply (wToEHomeo h0 h2 hm2).injective; apply Subtype.ext
        rw [(wToEHomeo h0 h2 hm2).apply_symm_apply, hPeq]
      dsimp only [invF, toF, realCubicFlatCoord, e]
      rw [hsymm, e.symm_apply_apply, projToIdComp_of_isBoundedOvalPoint h0 h2 hm2 hP,
        add_assoc, octaRealTZero_add_self, add_zero, ← hPeq]
    have hright : Function.RightInverse invF toF := by
      intro θ
      dsimp only [invF, toF, realCubicFlatCoord, e]
      rw [(wToEHomeo h0 h2 hm2).symm_apply_apply]
      have hoval : IsBoundedOvalPoint lam ((e.symm θ).1 + octaRealTZero h0 h2 hm2) :=
        (add_octaRealTZero_mem_iff h0 h2 hm2 _).1.mp
          ((mem_identityComponentSubgroup_iff h0 h2 hm2 _).mp (e.symm θ).2)
      have hpr : projToIdComp h0 h2 hm2 ((e.symm θ).1 + octaRealTZero h0 h2 hm2) = e.symm θ := by
        apply Subtype.ext
        rw [projToIdComp_of_isBoundedOvalPoint h0 h2 hm2 hoval, add_assoc,
          octaRealTZero_add_self, add_zero]
      rw [hpr, e.apply_symm_apply]
    have hinv_cont : Continuous invF := by
      let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
      exact Continuous.subtype_mk
        ((wToEHomeo h0 h2 hm2).continuous.comp
          ((continuous_subtype_val.comp e.symm.continuous).add continuous_const)) _
    let e_symm := hinv_cont.homeoOfEquivCompactToT2
      (f := ⟨invF, toF, hright, hleft⟩)
    refine ⟨e_symm.symm, fun p ↦ ?_⟩
    have hfn : ∀ θ : UnitAddCircle, e_symm θ = invF θ := fun θ ↦
      congrArg (fun q : UnitAddCircle ≃ {p : realCubicSet lam // p.1 ∈ realCubicComp1 h0 h2 hm2} ↦
        q θ) (hinv_cont.toEquiv_homeoOfEquivCompactToT2 (f := ⟨invF, toF, hright, hleft⟩))
    apply hright.injective
    have h1 : e_symm (e_symm.symm p) = p := e_symm.apply_symm_apply p
    rw [hfn] at h1
    rw [h1]
    exact (hleft p).symm

/-- Every forward `T_3`-orbit starting in `convexOctaRegion` with `\Psi(p) ≠ 0` eventually exits
`convexOctaRegion`. -/
theorem forward_orbit_exits_convexOctaRegion_of_psi_ne_zero {p : ℝ × ℝ}
    (hp : p ∈ convexOctaRegion) (h0 : psi p.1 p.2 ≠ 0) :
    ∃ j : ℕ, (t3Map^[j]) p ∉ convexOctaRegion := by
  by_contra hall
  push Not at hall
  set lam := psi p.1 p.2
  obtain ⟨h2, hm2⟩ := psi_ne_pm_two_of_mem_convexOctaRegion hp
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let e := identityComponentEquivUnitAddCircle h0 h2 hm2
  let S : Set UnitAddCircle :=
    e '' {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1}
  have hS_minor : IsMinorUnitCircle S := isMinorUnitCircle_idCompPosY h0 h2 hm2
  have hpsi_iter : ∀ n : ℕ, psi ((t3Map^[n]) p).1 ((t3Map^[n]) p).2 = lam := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnext : (t3Map^[n + 1]) p = t3Map ((t3Map^[n]) p) :=
        Function.iterate_succ_apply' t3Map n p
      have hn := convexOctaRegion_pos (hall n)
      have hn1 : 0 < (t3Map ((t3Map^[n]) p)).1 ∧ 0 < (t3Map ((t3Map^[n]) p)).2 := by
        rw [← hnext]
        exact convexOctaRegion_pos (hall (n + 1))
      rw [hnext, psi_t3Map hn.1.ne' hn.2.ne' hn1.1.ne' hn1.2.ne', ih]
  let seq : ℕ → realCubicSet lam := fun n ↦
    ⟨affineToRP2XY ((t3Map^[n]) p).1 ((t3Map^[n]) p).2,
      mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos (hall n)).1.ne'
          (convexOctaRegion_pos (hall n)).2.ne' (hpsi_iter n))⟩
  have hstep : ∀ n : ℕ, (wToEHomeo h0 h2 hm2).symm (seq (n + 1)) =
      (wToEHomeo h0 h2 hm2).symm (seq n) + octaRealShiftPoint h0 h2 hm2 := by
    intro n
    have hnext : (t3Map^[n + 1]) p = t3Map ((t3Map^[n]) p) :=
      Function.iterate_succ_apply' t3Map n p
    have hlaw := wToEHomeo_symm_t3Map h0 h2 hm2 (hall n)
      (by rw [← hnext]; exact hall (n + 1)) (hpsi_iter n)
    convert hlaw using 2
    apply Subtype.ext
    change affineToRP2XY ((t3Map^[n + 1]) p).1 ((t3Map^[n + 1]) p).2 =
      affineToRP2XY (t3Map ((t3Map^[n]) p)).1 (t3Map ((t3Map^[n]) p)).2
    rw [hnext]
  let θ : ℕ → UnitAddCircle :=
    fun k ↦ e (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * k))))
  let α : UnitAddCircle :=
    e (projToIdComp h0 h2 hm2 (2 • octaRealShiftPoint h0 h2 hm2))
  have hα : α ≠ 0 := by
    intro h0'
    apply octaRealShiftPoint_add_self_ne_zero h0 h2 hm2
    have hval := congrArg Subtype.val (e.injective (h0'.trans (map_zero e).symm))
    rwa [projToIdComp_two_smul_octaRealShiftPoint, two_nsmul] at hval
  have hθ_step : ∀ k : ℕ, θ k = θ 0 + k • α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : (wToEHomeo h0 h2 hm2).symm (seq (2 * (k + 1))) =
          (wToEHomeo h0 h2 hm2).symm (seq (2 * k)) + 2 • octaRealShiftPoint h0 h2 hm2 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hstep (2 * k + 1), hstep (2 * k),
          two_nsmul, add_assoc]
      change e (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * (k + 1))))) =
        θ 0 + (k + 1) • α
      rw [h2k, map_add, map_add]
      change θ k + α = θ 0 + (k + 1) • α
      rw [ih, succ_nsmul, add_assoc]
  have hθ_mem : ∀ k : ℕ, θ k ∈ S := by
    intro k
    have hk_mem := hall (2 * k)
    have hpos_y := isIdCompPosY_projToIdComp_convex_of_eq hk_mem (hpsi_iter (2 * k)) h0 h2 hm2
    exact ⟨_, hpos_y, rfl⟩
  obtain ⟨k, _, hk_out⟩ := minor_orbit_exits_unitAddCircle hS_minor (hθ_mem 0) hα
  exact hk_out (by rw [← hθ_step k]; exact hθ_mem k)

/-- Every backward `T_3^{-1}`-orbit starting in `convexOctaRegion` with `\Psi(p) ≠ 0` eventually
exits `convexOctaRegion`. -/
theorem backward_orbit_exits_convexOctaRegion_of_psi_ne_zero {p : ℝ × ℝ}
    (hp : p ∈ convexOctaRegion) (h0 : psi p.1 p.2 ≠ 0) :
    ∃ j : ℕ, (t3InvMap^[j]) p ∉ convexOctaRegion := by
  by_contra hall
  push Not at hall
  set lam := psi p.1 p.2
  obtain ⟨h2, hm2⟩ := psi_ne_pm_two_of_mem_convexOctaRegion hp
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let e := identityComponentEquivUnitAddCircle h0 h2 hm2
  let S : Set UnitAddCircle :=
    e '' {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1}
  have hS_minor : IsMinorUnitCircle S := isMinorUnitCircle_idCompPosY h0 h2 hm2
  have hpsi_iter : ∀ n : ℕ, psi ((t3InvMap^[n]) p).1 ((t3InvMap^[n]) p).2 = lam := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn := convexOctaRegion_pos (hall n)
      have hn1 := convexOctaRegion_pos (hall (n + 1))
      have hmap_back : t3Map ((t3InvMap^[n + 1]) p) = (t3InvMap^[n]) p := by
        rw [Function.iterate_succ_apply']
        exact t3Map_t3InvMap_of_mem_convexOctaRegion (hall n)
      rw [← hmap_back] at hn
      rw [← ih, ← hmap_back]
      exact (psi_t3Map hn1.1.ne' hn1.2.ne' hn.1.ne' hn.2.ne').symm
  let seq : ℕ → realCubicSet lam := fun n ↦
    ⟨affineToRP2XY ((t3InvMap^[n]) p).1 ((t3InvMap^[n]) p).2,
      mem_realCubicSet_affineToRP2XY.mpr
        (cubicVReal_of_psi_eq (convexOctaRegion_pos (hall n)).1.ne'
          (convexOctaRegion_pos (hall n)).2.ne' (hpsi_iter n))⟩
  have hstep : ∀ n : ℕ, (wToEHomeo h0 h2 hm2).symm (seq n) =
      (wToEHomeo h0 h2 hm2).symm (seq (n + 1)) + octaRealShiftPoint h0 h2 hm2 := by
    intro n
    have hmap_back : t3Map ((t3InvMap^[n + 1]) p) = (t3InvMap^[n]) p := by
      rw [Function.iterate_succ_apply']
      exact t3Map_t3InvMap_of_mem_convexOctaRegion (hall n)
    have hlaw := wToEHomeo_symm_t3Map h0 h2 hm2 (hall (n + 1))
      (by rw [hmap_back]; exact hall n) (hpsi_iter (n + 1))
    convert hlaw using 2
    apply Subtype.ext
    change affineToRP2XY ((t3InvMap^[n]) p).1 ((t3InvMap^[n]) p).2 =
      affineToRP2XY (t3Map ((t3InvMap^[n + 1]) p)).1 (t3Map ((t3InvMap^[n + 1]) p)).2
    rw [hmap_back]
  let θ : ℕ → UnitAddCircle :=
    fun k ↦ e (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * k))))
  let α : UnitAddCircle :=
    e (projToIdComp h0 h2 hm2 (2 • octaRealShiftPoint h0 h2 hm2))
  have hα : -α ≠ 0 := by
    intro h0'
    apply octaRealShiftPoint_add_self_ne_zero h0 h2 hm2
    have h0'' : α = 0 := neg_eq_zero.mp h0'
    have hval := congrArg Subtype.val (e.injective (h0''.trans (map_zero e).symm))
    rwa [projToIdComp_two_smul_octaRealShiftPoint, two_nsmul] at hval
  have hθ_step : ∀ k : ℕ, θ k = θ 0 + k • (-α) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : (wToEHomeo h0 h2 hm2).symm (seq (2 * k)) =
          (wToEHomeo h0 h2 hm2).symm (seq (2 * (k + 1))) + 2 • octaRealShiftPoint h0 h2 hm2 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hstep (2 * k), hstep (2 * k + 1),
          two_nsmul, add_assoc]
      have hsub : projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * (k + 1)))) =
          projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * k))) -
            projToIdComp h0 h2 hm2 (2 • octaRealShiftPoint h0 h2 hm2) := by
        apply eq_sub_of_add_eq
        rw [← map_add, ← h2k]
      change e (projToIdComp h0 h2 hm2 ((wToEHomeo h0 h2 hm2).symm (seq (2 * (k + 1))))) =
        θ 0 + (k + 1) • (-α)
      rw [hsub, map_sub, sub_eq_add_neg]
      change θ k + (-α) = θ 0 + (k + 1) • (-α)
      rw [ih, succ_nsmul, add_assoc]
  have hθ_mem : ∀ k : ℕ, θ k ∈ S := by
    intro k
    have hk_mem := hall (2 * k)
    have hpos_y := isIdCompPosY_projToIdComp_convex_of_eq hk_mem (hpsi_iter (2 * k)) h0 h2 hm2
    exact ⟨_, hpos_y, rfl⟩
  obtain ⟨k, _, hk_out⟩ := minor_orbit_exits_unitAddCircle hS_minor (hθ_mem 0) hα
  exact hk_out (by rw [← hθ_step k]; exact hθ_mem k)

end Papers.arxiv_2108_07604
