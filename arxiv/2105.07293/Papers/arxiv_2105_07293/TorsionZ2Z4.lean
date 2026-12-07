module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.Descent

/-!
# Torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$

This module formalizes Section 3 of `arXiv:2105.07293v1` on elliptic curves induced by rational
Diophantine quadruples with torsion subgroup $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$:

1. **Order-$4$ point criterion for $d = -1/a$ and $8$-torsion exclusion**:
   when $ad + 1 = 0$, the canonical point $Q$ equals $A = (0, 0)$, so `halfPointQ` has order $4$
   and $B, R$ generate an injective subgroup $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}
   \hookrightarrow E(\mathbb{Q})$. Together with a general $2$-descent criterion
   (`no_order_eight_of_two_nsmul_eq_pointA`), this certifies
   $E(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$
   whenever $x(R) > 0$, $p_1, p_2 > 0$, and $x(R) + p_1$ is not a square in $\mathbb{Q}$.
2. **Regular two-parameter family (`sec3A`, `sec3B`, `sec3C1`, `sec3D`) and infinite family**:
   verification of regularity and `IsRationalDiophantineQuadruple` for the two-parameter family
   from `[D-glas, Section 4]`, construction of the explicit order-$4$ point `sec3PointR`, exact
   torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ whenever $(u^2 + 1)(t^2 + 1)$
   is not a rational square, and specialization $u = 2$, $t = 3n + 6$ yielding infinitely many
   rational Diophantine quadruples with torsion
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
3. **Second family (`sec3C2FromABC`, `sec3C2`) and high-rank examples**:
   proof that `sec3C2` matches the `[D-quin, Proposition 3]` extension formula and yields rational
   Diophantine quadruples, verification of `rank6Quad1Eval`, `rank6Quad1Paper`, and `rank6Quad2`,
   proof of exact torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (with exact
   Mordell–Weil rank $6$ proved in `RanksZ2Z4`), and the exact discrepancy theorem
   `sec3_3_1_12_ne_paper_quadruple`.

## Source correspondence

* `arXiv:2105.07293v1`, Abstract, Section 1 (main result for $k = 4$), and Section 3
  (`[D-glas, Section 4]`, `[D-quin, Proposition 3]`).

## Formalization notes

* In `arXiv:2105.07293v1`, Section 3, the parameter specialization $(t, u) = (3, 1/12)$ is stated
  as producing $\{32/7, 15/14, 4808055945/27887662112, -7/32\}$ (`rank6Quad1Paper`), whereas
  evaluating `(sec3A, sec3B, sec3C2, sec3D)` at $(3, 1/12)$ yields
  `{3/7, 48/175, -625153729200/363378690481, -7/3}` (`rank6Quad1Eval`). Both quadruples are
  verified to be valid rational Diophantine quadruples, and `sec3_3_1_12_ne_paper_quadruple`
  proves they are distinct.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Computational and 2-descent helper certificates -/

section Helpers

private lemma not_isSquare_rat_of_not_isSquare_zmod (p : ℕ) (hp : p.Prime) {m : ℤ}
    (hm : ¬ IsSquare (m : ZMod p)) : ¬ IsSquare (m : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨q, hq⟩
  have hmul : (m : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
    have hq' : (m : ℚ) = q ^ 2 := by linear_combination hq
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [(Rat.num_div_den q).symm, div_pow] at hq'
    exact_mod_cast (show (m : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 by
      rw [hq', div_mul_cancel₀ _ (pow_ne_zero 2 hd0)])
  have hdvd_den : ¬ p ∣ q.den := fun hd ↦ by
    have h1 : (p : ℤ) ∣ q.num ^ 2 :=
      hmul ▸ dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hd) (by decide)) _
    have h2 : p ∣ q.num.natAbs := Int.natCast_dvd.mp (Int.Prime.dvd_pow' hp h1)
    exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd h2 hd)
  have hden_zmod : ((q.den : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hdvd_den
  have hmod : (m : ZMod p) * ((q.den : ℤ) : ZMod p) ^ 2 = ((q.num : ℤ) : ZMod p) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hmul
    push_cast at h ⊢; exact h
  apply hm
  refine ⟨((q.num : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹, ?_⟩
  have hinv : ((q.den : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hden_zmod)
  calc (m : ZMod p)
      = (m : ZMod p) * (((q.den : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹) ^ 2 := by
          rw [hinv, one_pow, mul_one]
    _ = ((m : ZMod p) * ((q.den : ℤ) : ZMod p) ^ 2) * ((q.den : ℤ) : ZMod p)⁻¹ ^ 2 := by ring
    _ = _ := by rw [hmod]; ring

private lemma padicValRat_eq_of_split {p : ℕ} (hp : p.Prime) {q : ℚ} (e : ℤ)
    (m : ℤ) (n : ℕ) (hm : m.natAbs % p ≠ 0) (hn : n % p ≠ 0)
    (hq : q = (p : ℚ) ^ e * (m / n)) : padicValRat p q = e := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (by simp [h])
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hn (by simp [h])
  have hmval : padicValRat p (m : ℚ) = 0 := by
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd
      (fun hd ↦ hm (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd)))
  have hnval : padicValRat p (n : ℚ) = 0 := by
    rw [← Int.cast_natCast, padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd
      (fun hd ↦ hn (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd)))
  rw [hq, padicValRat.mul (zpow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)) (div_ne_zero hmq hnq),
    padicValRat.zpow, padicValRat.self hp.one_lt, padicValRat.div hmq hnq, hmval, hnval]
  ring

private lemma not_isSquare_of_odd_padicValRat {p : ℕ} (hp : p.Prime) {q : ℚ}
    (e : ℤ) (he : e % 2 ≠ 0) (hval : padicValRat p q = e) : ¬ IsSquare q := by
  intro hsq
  obtain ⟨_, h⟩ := Rat.isSquare_iff_even_factorization.mp hsq
  obtain ⟨k, hk⟩ := hval ▸ h p hp
  omega

private lemma inducedCurve_diffs_ne {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic) :
    a ≠ b ∧ c ≠ d ∧ (b - a) * (d - c) ≠ 0 ∧
      (b - a) * (d - c) - (c - a) * (d - b) ≠ 0 ∧ (b - a) * (c - a) * (d - a) ≠ 0 := by
  have hΔ : 16 * (b - a) ^ 2 * (d - c) ^ 2 * (c - a) ^ 2 * (d - b) ^ 2 *
      (b - c) ^ 2 * (d - a) ^ 2 ≠ 0 :=
    inducedCurve_Δ a b c d ▸ isUnit_iff_ne_zero.mp ((isElliptic_iff _).mp hE)
  refine ⟨fun h ↦ hΔ (by simp [h]), fun h ↦ hΔ (by simp [h]), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hΔ <| by
      linear_combination
        16 * (c - a) ^ 2 * (d - b) ^ 2 * (b - c) ^ 2 * (d - a) ^ 2 * ((b - a) * (d - c)) * h
  · exact hΔ <| by
      linear_combination
        16 * (b - a) ^ 2 * (d - c) ^ 2 * (c - a) ^ 2 * (d - b) ^ 2 * ((b - c) * (d - a)) * h
  · exact hΔ <| by
      linear_combination
        16 * (d - c) ^ 2 * (d - b) ^ 2 * (b - c) ^ 2 * ((b - a) * (c - a) * (d - a)) * h

private def zmodAddHom {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n] (P : M) (hP : n • P = 0) :
    ZMod n →+ M where
  toFun z := z.val • P
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add]
    conv_rhs =>
      rw [← add_nsmul, ← Nat.div_add_mod (x.val + y.val) n, add_nsmul, mul_nsmul, hP,
        nsmul_zero, zero_add]

private lemma two_nsmul_some_eq_pointA_of_sq {a b c d x y : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hns : (inducedCurve a b c d).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hx : x ^ 2 = (b - a) * (d - c) * ((c - a) * (d - b))) :
    2 • (Point.some x y hns : (inducedCurve a b c d).toAffine.Point) = pointA a b c d hE := by
  obtain ⟨x₂, y₂, hns₂, h2R, hx₂, _, _⟩ := two_nsmul_some_squares hns hy
  have hx₂0 : x₂ = 0 := by rw [hx₂, hx, sub_self, zero_div, zero_pow two_ne_zero]
  have hy₂0 : y₂ = 0 := by
    have heq := (inducedCurve_equation_iff a b c d x₂ y₂).mp hns₂.left
    rw [hx₂0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
  rw [h2R, pointA_def, Point.some.injEq]; exact ⟨hx₂0, hy₂0⟩

end Helpers

/-! ### Order-4 point when `d = -1/a` and general `ZMod 2 × ZMod 4` criteria -/

section OrderFourCriterion

/-- If `2 • R = T`, `T ≠ 0`, and `2 • T = 0`, then `addOrderOf R = 4`. -/
theorem addOrderOf_eq_four_of_two_nsmul_eq {E : WeierstrassCurve ℚ} {R T : E.toAffine.Point}
    (h2R : 2 • R = T) (hT : T ≠ 0) (h2T : 2 • T = 0) : addOrderOf R = 4 := by
  have h4R : 4 • R = 0 := by rw [show (4 : ℕ) • R = 2 • (2 • R) from by rw [← mul_nsmul], h2R, h2T]
  rw [addOrderOf_eq_iff (by decide)]
  refine ⟨h4R, fun m hm hm0 hmR ↦ ?_⟩
  match m with
  | 0 => exact absurd hm0 (lt_irrefl 0)
  | 1 => rw [one_nsmul] at hmR; exact hT (by rw [← h2R, hmR, nsmul_zero])
  | 2 => exact hT (by rw [← h2R, hmR])
  | 3 =>
    have hR : R = -T := eq_neg_of_add_eq_zero_left (by
      have : R + T = 3 • R := by rw [← h2R]; module
      rw [this, hmR])
    exact hT (by rw [← h2R, hR, two_nsmul, ← neg_add, ← two_nsmul, h2T, neg_zero])
  | _ + 4 => exact absurd hm (by omega)

/-- When `a * d + 1 = 0` (i.e. `d = -1 / a`), `pointQ` equals `pointA = (0, 0)`
(`arXiv:2105.07293v1`, Section 3). -/
theorem pointQ_eq_pointA_of_mul_add_one_eq_zero {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1)
    (had1 : a * d + 1 = 0) :
    pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
      pointA a b c d hE := by
  have hrad : r_ad = 0 := sq_eq_zero_iff.mp (had.trans had1)
  rw [pointQ_def, pointA_def, Point.some.injEq]
  exact ⟨by rw [had1, zero_mul], by rw [hrad]; ring⟩

/-- When `a, b, c, d` are pairwise distinct and `a * d + 1 = 0` (`d = -1/a`), the explicit halving
point `halfPointQ` doubles to `pointA = (0, 0)` (`arXiv:2105.07293v1`, Section 3). -/
theorem two_nsmul_halfPointQ_eq_pointA {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1)
    (had1 : a * d + 1 = 0) :
    2 • halfPointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
      pointA a b c d hE := by
  have hrad : r_ad = 0 := sq_eq_zero_iff.mp (had.trans had1)
  set u₀ := r_ad * r_bc; set u₁ := r_ac * r_bd; set u₂ := r_ab * r_cd
  have hu₀ : u₀ = 0 := by dsimp only [u₀]; rw [hrad, zero_mul]
  have hu₁ : u₁ ^ 2 = (b - a) * (d - c) := by
    dsimp only [u₁]; rw [mul_pow, hac, hbd]; linear_combination (b * c + 1) * had1
  have hu₂ : u₂ ^ 2 = (c - a) * (d - b) := by
    dsimp only [u₂]; rw [mul_pow, hab, hcd]; linear_combination (b * c + 1) * had1
  have hp₁ : (b - a) * (d - c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab_ne.symm) (sub_ne_zero.mpr hcd_ne.symm)
  have hp₂ : (c - a) * (d - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hac_ne.symm) (sub_ne_zero.mpr hbd_ne.symm)
  have hp₁₂ : (b - a) * (d - c) - (c - a) * (d - b) ≠ 0 := by
    have hfac : (b - a) * (d - c) - (c - a) * (d - b) = (b - c) * (d - a) := by ring
    rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr hbc_ne) (sub_ne_zero.mpr had_ne.symm)
  have h01 : u₀ + u₁ ≠ 0 := fun h ↦ hp₁ (by
    rw [hu₀, zero_add] at h; rw [← hu₁, h, zero_pow two_ne_zero])
  have h02 : u₀ + u₂ ≠ 0 := fun h ↦ hp₂ (by
    rw [hu₀, zero_add] at h; rw [← hu₂, h, zero_pow two_ne_zero])
  have h12 : u₁ + u₂ ≠ 0 := fun h ↦ hp₁₂ (by
    rw [← hu₁, ← hu₂]; linear_combination (u₁ - u₂) * h)
  rw [two_nsmul_halfPointQ hE hab hac had hbc hbd hcd (mul_ne_zero (mul_ne_zero h01 h02) h12)]
  exact pointQ_eq_pointA_of_mul_add_one_eq_zero hE hab hac had hbc hbd hcd had1

/-- When `a, b, c, d` are pairwise distinct and `a * d + 1 = 0` (`d = -1/a`), `halfPointQ` has
order `4` (`arXiv:2105.07293v1`, Section 3). -/
theorem addOrderOf_halfPointQ_eq_four {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1)
    (had1 : a * d + 1 = 0) :
    addOrderOf (halfPointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd) =
      4 :=
  addOrderOf_eq_four_of_two_nsmul_eq
    (two_nsmul_halfPointQ_eq_pointA hE hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
      hab hac had hbc hbd hcd had1)
    (pointA_ne_zero a b c d hE) (two_nsmul_pointA a b c d hE)

/-- Group homomorphism `ZMod 2 × ZMod 4 →+ (inducedCurve a b c d).toAffine.Point` sending
`(1, 0) ↦ pointB` and `(0, 1) ↦ R` whenever `2 • R = pointA`. -/
def z2ProdZ4Hom (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic)
    (R : (inducedCurve a b c d).toAffine.Point) (h2R : 2 • R = pointA a b c d hE) :
    ZMod 2 × ZMod 4 →+ (inducedCurve a b c d).toAffine.Point :=
  (zmodAddHom 2 (pointB a b c d hE) (two_nsmul_pointB a b c d hE)).comp
      (AddMonoidHom.fst (ZMod 2) (ZMod 4)) +
    (zmodAddHom 4 R (by
      rw [show (4 : ℕ) • R = 2 • (2 • R) from by rw [← mul_nsmul], h2R, two_nsmul_pointA])).comp
      (AddMonoidHom.snd (ZMod 2) (ZMod 4))

@[simp]
theorem z2ProdZ4Hom_apply (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic)
    (R : (inducedCurve a b c d).toAffine.Point) (h2R : 2 • R = pointA a b c d hE)
    (p : ZMod 2 × ZMod 4) :
    z2ProdZ4Hom a b c d hE R h2R p = p.1.val • pointB a b c d hE + p.2.val • R := by
  simp only [z2ProdZ4Hom, zmodAddHom]; rfl

/-- When `a ≠ b`, `c ≠ d`, and `2 • R = pointA`, `z2ProdZ4Hom` embeds `ZMod 2 × ZMod 4` injectively
into `E(ℚ)` (`arXiv:2105.07293v1`, Section 3). -/
theorem z2ProdZ4Hom_injective {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hcd : c ≠ d)
    {R : (inducedCurve a b c d).toAffine.Point} (h2R : 2 • R = pointA a b c d hE) :
    Function.Injective (z2ProdZ4Hom a b c d hE R h2R) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  rw [z2ProdZ4Hom_apply] at hxy
  have h2xy : 2 • (x.val • pointB a b c d hE + y.val • R) = 0 := by rw [hxy, nsmul_zero]
  rw [nsmul_add, ← mul_nsmul, mul_comm x.val 2, mul_nsmul, two_nsmul_pointB, nsmul_zero, zero_add,
    ← mul_nsmul, mul_comm y.val 2, mul_nsmul, h2R] at h2xy
  have h3A : 3 • pointA a b c d hE = pointA a b c d hE := by
    calc 3 • pointA a b c d hE = 2 • pointA a b c d hE + pointA a b c d hE := by module
      _ = pointA a b c d hE := by rw [two_nsmul_pointA, zero_add]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hz2 x with rfl | rfl <;> rcases hz4 y with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; rw [show (1 : ZMod 4).val = 1 from rfl, one_nsmul] at h2xy
    exact pointA_ne_zero a b c d hE h2xy
  · exfalso; dsimp only at hxy
    rw [ZMod.val_zero, zero_nsmul, zero_add, show (2 : ZMod 4).val = 2 from rfl, h2R] at hxy
    exact pointA_ne_zero a b c d hE hxy
  · exfalso; rw [show (3 : ZMod 4).val = 3 from rfl, h3A] at h2xy
    exact pointA_ne_zero a b c d hE h2xy
  · exfalso; dsimp only at hxy
    rw [ZMod.val_one, one_nsmul, ZMod.val_zero, zero_nsmul, add_zero] at hxy
    exact pointB_ne_zero a b c d hE hxy
  · exfalso; rw [show (1 : ZMod 4).val = 1 from rfl, one_nsmul] at h2xy
    exact pointA_ne_zero a b c d hE h2xy
  · exfalso; dsimp only at hxy
    rw [ZMod.val_one, one_nsmul, show (2 : ZMod 4).val = 2 from rfl, h2R, add_comm,
      pointA_add_pointB hE hab hcd] at hxy
    exact pointC_ne_zero a b c d hE hxy
  · exfalso; rw [show (3 : ZMod 4).val = 3 from rfl, h3A] at h2xy
    exact pointA_ne_zero a b c d hE h2xy

/-- If `R = .some xR yR hnsR` satisfies `2 • R = pointA`, then `xR + (b - a)(d - c) ≠ 0` and
`R + pointB = .some (-xR) yRB hnsRB`. -/
theorem add_pointB_eq_some_neg_x {a b c d xR yR : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hnsR : (inducedCurve a b c d).toAffine.Nonsingular xR yR)
    (h2R : 2 • (Point.some xR yR hnsR : (inducedCurve a b c d).toAffine.Point) =
      pointA a b c d hE) :
    ∃ (yRB : ℚ) (hnsRB : (inducedCurve a b c d).toAffine.Nonsingular (-xR) yRB),
      (Point.some xR yR hnsR : (inducedCurve a b c d).toAffine.Point) + pointB a b c d hE =
        .some (-xR) yRB hnsRB := by
  have hyR : yR ≠ 0 := fun h0 ↦ by
    subst h0
    have hy_eq : (0 : ℚ) = (inducedCurve a b c d).toAffine.negY xR 0 := by simp [negY]
    rw [two_nsmul, Point.add_self_of_Y_eq hy_eq] at h2R
    exact pointA_ne_zero a b c d hE h2R.symm
  have hxp₁ : xR + (b - a) * (d - c) ≠ 0 := fun h0 ↦ by
    have heq := (inducedCurve_equation_iff a b c d xR yR).mp hnsR.left
    rw [h0, mul_zero, zero_mul] at heq; exact hyR (sq_eq_zero_iff.mp heq)
  have hne : xR ≠ -((b - a) * (d - c)) := fun h ↦ hxp₁ (by linear_combination h)
  obtain ⟨x₂, y₂, hns₂, h2R', hx₂, _, _⟩ := two_nsmul_some_squares hnsR hyR
  rw [h2R', pointA_def, Point.some.injEq] at h2R
  have hxR_sq : xR ^ 2 = (b - a) * (d - c) * ((c - a) * (d - b)) := by
    have h0 : ((xR ^ 2 - (b - a) * (d - c) * ((c - a) * (d - b))) / (2 * yR)) ^ 2 = 0 :=
      hx₂ ▸ h2R.1
    have hnum := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h0)).resolve_right
      (mul_ne_zero two_ne_zero hyR)
    linear_combination hnum
  have heqR := (inducedCurve_equation_iff a b c d xR yR).mp hnsR.left
  have hnsB : (inducedCurve a b c d).toAffine.Nonsingular (-((b - a) * (d - c))) 0 :=
    inducedCurve_nonsingular_of_equation hE (by ring)
  set p₁ := (b - a) * (d - c)
  set sl := (inducedCurve a b c d).toAffine.slope xR (-p₁) yR 0
  have haddX : (inducedCurve a b c d).toAffine.addX xR (-p₁) sl = -xR := by
    have hsl : sl = yR / (xR + p₁) := by
      dsimp only [sl]; rw [Affine.slope_of_X_ne hne]
      rw [show xR - -p₁ = xR + p₁ by ring]; field_simp [hxp₁]; ring
    have hsl2 : sl ^ 2 = xR * (xR + (c - a) * (d - b)) / (xR + p₁) := by
      rw [hsl, div_pow, heqR]; dsimp only [p₁]; field_simp [hxp₁]
    simp only [addX, hsl2, inducedCurve_a₁, inducedCurve_a₂]
    dsimp only [p₁] at hxp₁ hxR_sq ⊢
    field_simp [hxp₁]; linear_combination hxR_sq
  have hns_add := Affine.nonsingular_add hnsR hnsB (fun hxy ↦ hne hxy.1)
  have hnsRB : (inducedCurve a b c d).toAffine.Nonsingular (-xR)
      ((inducedCurve a b c d).toAffine.addY xR (-p₁) yR sl) := by rwa [← haddX]
  refine ⟨_, hnsRB, ?_⟩
  rw [pointB_def, Point.add_of_X_ne hne, Point.some.injEq]
  exact ⟨haddX, rfl⟩

/-- General $2$-descent criterion excluding rational points of order $8$: if $2R = A = (0, 0)$
with $x(R) > 0$, $p_1 = (b - a)(d - c) > 0$, $p_2 = (c - a)(d - b) > 0$, and $x(R) + p_1$ is not a
square in $\mathbb{Q}$, then `inducedCurve a b c d` has no rational point of order `8`
(`arXiv:2105.07293v1`, Section 3). -/
theorem no_order_eight_of_two_nsmul_eq_pointA {a b c d xR yR : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp₁ : 0 < (b - a) * (d - c)) (hp₂ : 0 < (c - a) * (d - b))
    (hnsR : (inducedCurve a b c d).toAffine.Nonsingular xR yR)
    (h2R : 2 • (Point.some xR yR hnsR : (inducedCurve a b c d).toAffine.Point) =
      pointA a b c d hE)
    (hxR_pos : 0 < xR) (hnsq : ¬ IsSquare (xR + (b - a) * (d - c))) :
    ∀ S : (inducedCurve a b c d).toAffine.Point, addOrderOf S ≠ 8 := by
  set R : (inducedCurve a b c d).toAffine.Point := .some xR yR hnsR
  obtain ⟨yRB, hnsRB, hRB⟩ := add_pointB_eq_some_neg_x hE hnsR h2R
  have h4R : 4 • R = 0 := by
    rw [show (4 : ℕ) • R = 2 • (2 • R) from by rw [← mul_nsmul], h2R, two_nsmul_pointA]
  intro S hS
  set T := 2 • S
  have h4T : 4 • T = 0 := by
    rw [show 4 • T = 8 • S from by dsimp only [T]; rw [← mul_nsmul], ← hS,
      addOrderOf_nsmul_eq_zero]
  have h2T_ne : 2 • T ≠ 0 := fun h0 ↦ by
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero
      (show 4 • S = 0 by rw [show (4 : ℕ) • S = 2 • T from by dsimp only [T]; rw [← mul_nsmul], h0])
    rw [hS] at hdvd; exact absurd hdvd (by decide)
  have h2_2T : 2 • (2 • T) = 0 := by
    rw [show 2 • (2 • T) = 4 • T from by rw [← mul_nsmul], h4T]
  rcases eq_zero_or_pointA_or_pointB_or_pointC_of_two_nsmul_eq_zero hE h2_2T with
    h0 | hptA | hptB | hptC
  · exact h2T_ne h0
  · have h2TR : 2 • (T - R) = 0 := by rw [nsmul_sub, hptA, h2R, sub_self]
    rcases eq_zero_or_pointA_or_pointB_or_pointC_of_two_nsmul_eq_zero hE h2TR with
      hd0 | hdA | hdB | hdC
    · exact hnsq (exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd hnsR |>.mp
        ⟨S, sub_eq_zero.mp hd0⟩).2.1
    · have hT : T = R + pointA a b c d hE := eq_add_of_sub_eq' hdA
      have h2nS : 2 • (-S) = R := by
        rw [two_nsmul, ← neg_add, ← two_nsmul]
        exact neg_eq_of_add_eq_zero_right (by
          calc T + R = (R + 2 • R) + R := by rw [hT, h2R]
            _ = 4 • R := by module
            _ = 0 := h4R)
      exact hnsq (exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd hnsR |>.mp ⟨-S, h2nS⟩).2.1
    · have hTR : T = .some (-xR) yRB hnsRB := by rw [← hRB]; exact eq_add_of_sub_eq' hdB
      obtain ⟨s, hs⟩ := (exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd hnsRB |>.mp
        ⟨S, hTR⟩).1
      linarith [mul_self_nonneg s]
    · have hT : T = R + pointC a b c d hE := eq_add_of_sub_eq' hdC
      have h2nS : 2 • (-S) = .some (-xR) yRB hnsRB := by
        rw [two_nsmul, ← neg_add, ← two_nsmul, ← hRB]
        exact neg_eq_of_add_eq_zero_right (by
          calc T + (R + pointB a b c d hE)
              = (R + (pointA a b c d hE + pointB a b c d hE)) + (R + pointB a b c d hE) := by
                rw [hT, pointA_add_pointB hE hab hcd]
            _ = (2 • R + pointA a b c d hE) + 2 • pointB a b c d hE := by module
            _ = 2 • pointA a b c d hE + 2 • pointB a b c d hE := by
                rw [h2R, ← two_nsmul (pointA a b c d hE)]
            _ = 0 := by rw [two_nsmul_pointA, two_nsmul_pointB, zero_add])
      obtain ⟨s, hs⟩ := (exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd hnsRB |>.mp
        ⟨-S, h2nS⟩).1
      linarith [mul_self_nonneg s]
  · obtain ⟨s, hs⟩ := exists_two_nsmul_eq_pointB_imp hE hab hac had hbc hbd hcd ⟨T, hptB⟩
    linarith [mul_self_nonneg s]
  · obtain ⟨s, hs⟩ := exists_two_nsmul_eq_pointC_imp hE hab hac had hbc hbd hcd ⟨T, hptC⟩
    linarith [mul_self_nonneg s]

/-- Combining `2 • R = pointA`, `x(R) > 0`, `p₁, p₂ > 0`, and `¬ IsSquare (x(R) + p₁)` yields
`AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 4`. -/
theorem torsion_addEquiv_z2_prod_z4_of_two_nsmul_eq_pointA {a b c d xR yR : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp₁ : 0 < (b - a) * (d - c)) (hp₂ : 0 < (c - a) * (d - b))
    (hnsR : (inducedCurve a b c d).toAffine.Nonsingular xR yR)
    (h2R : 2 • (Point.some xR yR hnsR : (inducedCurve a b c d).toAffine.Point) =
      pointA a b c d (inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd))
    (hxR_pos : 0 < xR) (hnsq : ¬ IsSquare (xR + (b - a) * (d - c))) :
    Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  let hE := inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd
  torsion_addEquiv_z2_prod_z4_of_order_four_no_order_eight
    (exists_k_mem_two_four_six_eight_torsion_addEquiv hab hac had hbc hbd hcd)
    (addOrderOf_eq_four_of_two_nsmul_eq h2R (pointA_ne_zero a b c d hE)
      (two_nsmul_pointA a b c d hE))
    (no_order_eight_of_two_nsmul_eq_pointA hE hab hac had hbc hbd hcd hp₁ hp₂ hnsR h2R
      hxR_pos hnsq)

/-- If `(b - a)(d - c) = r₁^2` and `(c - a)(d - b) = r₂^2` with `r₁, r₂ > 0` and
`¬ IsSquare (r₁ * (r₁ + r₂))`, then `E(ℚ)_tors ≃+ ZMod 2 × ZMod 4`. -/
theorem torsion_addEquiv_z2_prod_z4_of_p_sq {a b c d r₁ r₂ : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hp₁ : (b - a) * (d - c) = r₁ ^ 2) (hp₂ : (c - a) * (d - b) = r₂ ^ 2)
    (hnsq : ¬ IsSquare (r₁ * (r₁ + r₂))) :
    Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  have hE := inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd
  have hy_ne : r₁ * r₂ * (r₁ + r₂) ≠ 0 := by positivity
  have hnsR : (inducedCurve a b c d).toAffine.Nonsingular (r₁ * r₂) (r₁ * r₂ * (r₁ + r₂)) :=
    inducedCurve_nonsingular_of_equation hE (by rw [hp₁, hp₂]; ring)
  have h2R : 2 • (Point.some (r₁ * r₂) (r₁ * r₂ * (r₁ + r₂)) hnsR :
      (inducedCurve a b c d).toAffine.Point) = pointA a b c d hE :=
    two_nsmul_some_eq_pointA_of_sq hE hnsR hy_ne (by rw [hp₁, hp₂]; ring)
  refine torsion_addEquiv_z2_prod_z4_of_two_nsmul_eq_pointA hab hac had hbc hbd hcd
    (hp₁ ▸ sq_pos_of_ne_zero hr₁.ne') (hp₂ ▸ sq_pos_of_ne_zero hr₂.ne') hnsR h2R
    (mul_pos hr₁ hr₂) ?_
  rwa [hp₁, show r₁ * r₂ + r₁ ^ 2 = r₁ * (r₁ + r₂) by ring]

end OrderFourCriterion

/-! ### Two-parameter regular family (`[D-glas, Section 4]`) and infinite family -/

section Sec3Family

/-- First parameter `a(t, u) = (u * t + 1) / (t - u)` of the Section 3 family
(`arXiv:2105.07293v1`, Section 3). -/
def sec3A (t u : ℚ) : ℚ := (u * t + 1) / (t - u)

theorem sec3A_def (t u : ℚ) : sec3A t u = (u * t + 1) / (t - u) := by rw [sec3A]

/-- Second parameter `b(t, u) = 4 * t * u / ((t * u + 1) * (t - u))` of the Section 3 family
(`arXiv:2105.07293v1`, Section 3). -/
def sec3B (t u : ℚ) : ℚ := 4 * t * u / ((t * u + 1) * (t - u))

theorem sec3B_def (t u : ℚ) : sec3B t u = 4 * t * u / ((t * u + 1) * (t - u)) := by rw [sec3B]

/-- Regular fourth element `c₁(t, u) = (u - 1)(u + 1)(t - 1)(t + 1) / ((u * t + 1) * (t - u))`
of the Section 3 family (`arXiv:2105.07293v1`, Section 3). -/
def sec3C1 (t u : ℚ) : ℚ := (u - 1) * (u + 1) * (t - 1) * (t + 1) / ((u * t + 1) * (t - u))

theorem sec3C1_def (t u : ℚ) :
    sec3C1 t u = (u - 1) * (u + 1) * (t - 1) * (t + 1) / ((u * t + 1) * (t - u)) := by
  rw [sec3C1]

/-- Fourth parameter `d(t, u) = -1 / sec3A t u` of the Section 3 family
(`arXiv:2105.07293v1`, Section 3). -/
def sec3D (t u : ℚ) : ℚ := -1 / sec3A t u

theorem sec3D_def (t u : ℚ) : sec3D t u = -1 / sec3A t u := by rw [sec3D]

/-- Unconditionally in `ℚ`, `sec3D t u = -(t - u) / (u * t + 1)`. -/
theorem sec3D_eq_neg_div (t u : ℚ) : sec3D t u = -(t - u) / (u * t + 1) := by
  rw [sec3D_def, sec3A_def, neg_div, one_div, inv_div]; ring

/-- `b = (((t + u) / (t - u))^2 - 1) / a` in the Section 3 family. -/
theorem sec3B_eq_sub_one_div_sec3A {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    (((t + u) / (t - u)) ^ 2 - 1) / sec3A t u = sec3B t u := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3A_def, sec3B_def]; field_simp [h1, h2, htu1]; ring

/-- `sec3A t u * sec3D t u + 1 = 0` whenever `t ≠ u` and `t * u + 1 ≠ 0`. -/
theorem sec3A_mul_sec3D_add_one {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    sec3A t u * sec3D t u + 1 = 0 := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3A_def, sec3D_eq_neg_div]; field_simp [h1, h2]; ring

/-- The two-parameter family `(sec3A, sec3B, sec3C1, sec3D)` is regular
(`arXiv:2105.07293v1`, Section 3). -/
theorem sec3Family_isRegularQuadruple {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    IsRegularQuadruple (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [isRegularQuadruple_def, sec3A_def, sec3B_def, sec3C1_def, sec3D_eq_neg_div]
  field_simp [h1, h2, htu1]; ring

private lemma sec3_pairwise_ne {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0) :
    sec3A t u ≠ sec3B t u ∧ sec3A t u ≠ sec3D t u ∧ sec3B t u ≠ sec3D t u := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  have hne : ∀ {x y : ℚ} (num : ℚ), x - y = num / ((t - u) * (t * u + 1)) → num ≠ 0 → x ≠ y :=
    fun _ hsub hnum hxy ↦ hnum <| (div_eq_zero_iff.mp (hsub.symm.trans (sub_eq_zero.mpr hxy))).elim
      id (fun hd ↦ absurd hd (mul_ne_zero h1 htu1))
  refine ⟨hne ((t * u - 1) ^ 2)
      (by rw [sec3A_def, sec3B_def]; field_simp [h1, h2, htu1]; ring)
      (pow_ne_zero 2 (sub_ne_zero.mpr htu_m1)),
    hne ((t ^ 2 + 1) * (u ^ 2 + 1))
      (by rw [sec3A_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring)
      (by positivity),
    hne ((t + u) ^ 2)
      (by rw [sec3B_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring)
      (pow_ne_zero 2 htu_p0)⟩

/-- Whenever the exact denominator, nonzero, and distinctness conditions hold,
`(sec3A t u, sec3B t u, sec3C1 t u, sec3D t u)` is a rational Diophantine quadruple
(`arXiv:2105.07293v1`, Section 3). -/
theorem sec3Family_isRationalDiophantineQuadruple {t u : ℚ}
    (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (ht1 : t ^ 2 ≠ 1) (hu1 : u ^ 2 ≠ 1) (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0)
    (hf1 : t * u - t - u - 1 ≠ 0) (hf2 : t * u + t + u - 1 ≠ 0) :
    IsRationalDiophantineQuadruple (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  have hne : ∀ {x y : ℚ} (num : ℚ), x - y = num / ((t - u) * (t * u + 1)) → num ≠ 0 → x ≠ y :=
    fun _ hsub hnum hxy ↦ hnum <| (div_eq_zero_iff.mp (hsub.symm.trans (sub_eq_zero.mpr hxy))).elim
      id (fun hd ↦ absurd hd (mul_ne_zero h1 htu1))
  obtain ⟨hab_ne, had_ne, hbd_ne⟩ := sec3_pairwise_ne htu htu1 htu_m1 htu_p0
  have ha : sec3A t u ≠ 0 := by rw [sec3A_def]; exact div_ne_zero h2 h1
  have hb : sec3B t u ≠ 0 := by
    rw [sec3B_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0) hu0) (mul_ne_zero htu1 h1)
  have hc : sec3C1 t u ≠ 0 := by
    rw [sec3C1_def]
    have hfac : (u - 1) * (u + 1) * (t - 1) * (t + 1) = (u ^ 2 - 1) * (t ^ 2 - 1) := by ring
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu1) (sub_ne_zero.mpr ht1))
      (mul_ne_zero h2 h1)
  have hd : sec3D t u ≠ 0 := by rw [sec3D_eq_neg_div]; exact div_ne_zero (neg_ne_zero.mpr h1) h2
  refine isRationalDiophantineQuadruple_of_witnesses ha hb hc hd hab_ne
    (hne ((t + u) ^ 2) (by rw [sec3A_def, sec3C1_def]; field_simp [h1, h2, htu1]; ring)
      (pow_ne_zero 2 htu_p0))
    had_ne
    (hne (-(t * u - t - u - 1) * (t * u + t + u - 1))
      (by rw [sec3B_def, sec3C1_def]; field_simp [h1, h2, htu1]; ring)
      (mul_ne_zero (neg_ne_zero.mpr hf1) hf2))
    hbd_ne
    (hne ((t * u - 1) ^ 2)
      (by rw [sec3C1_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring)
      (pow_ne_zero 2 (sub_ne_zero.mpr htu_m1)))
    (r_ab := (t + u) / (t - u)) (r_ac := (t * u - 1) / (t - u)) (r_ad := 0)
    (r_bc := (t + u) * (t * u - 1) / ((t - u) * (t * u + 1)))
    (r_bd := (t * u - 1) / (t * u + 1)) (r_cd := (t + u) / (t * u + 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sec3A_def, sec3B_def]; field_simp [h1, h2, htu1]; ring
  · rw [sec3A_def, sec3C1_def]; field_simp [h1, h2, htu1]; ring
  · rw [sec3A_mul_sec3D_add_one htu htu1]; ring
  · rw [sec3B_def, sec3C1_def]; field_simp [h1, h2, htu1]; ring
  · rw [sec3B_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring
  · rw [sec3C1_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring

/-- Explicit `x`-coordinate of the order-$4$ point `sec3PointR` in the Section 3 family. -/
def sec3PointRx (t u : ℚ) : ℚ := ((u + t) * (u * t - 1) / ((u * t + 1) * (t - u))) ^ 2

theorem sec3PointRx_def (t u : ℚ) :
    sec3PointRx t u = ((u + t) * (u * t - 1) / ((u * t + 1) * (t - u))) ^ 2 := by
  rw [sec3PointRx]

/-- Explicit `y`-coordinate of the order-$4$ point `sec3PointR` in the Section 3 family. -/
def sec3PointRy (t u : ℚ) : ℚ :=
  (u ^ 2 + 1) * (t ^ 2 + 1) * (u + t) ^ 2 * (u * t - 1) ^ 2 / ((u * t + 1) ^ 3 * (t - u) ^ 3)

theorem sec3PointRy_def (t u : ℚ) :
    sec3PointRy t u = (u ^ 2 + 1) * (t ^ 2 + 1) * (u + t) ^ 2 * (u * t - 1) ^ 2 /
      ((u * t + 1) ^ 3 * (t - u) ^ 3) := by rw [sec3PointRy]

/-- `(sec3PointRx t u, sec3PointRy t u)` lies on the Section 3 induced curve. -/
theorem sec3PointR_equation {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).toAffine.Equation
      (sec3PointRx t u) (sec3PointRy t u) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [inducedCurve_equation_iff, sec3PointRx_def, sec3PointRy_def, sec3A_def, sec3B_def,
    sec3C1_def, sec3D_eq_neg_div]
  field_simp [h1, h2, htu1]; ring

/-- Explicit point $R$ of order $4$ on the induced curve of the Section 3 family
(`arXiv:2105.07293v1`, Section 3). -/
def sec3PointR {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (hE : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).IsElliptic) :
    (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).toAffine.Point :=
  .some (sec3PointRx t u) (sec3PointRy t u)
    (Affine.equation_iff_nonsingular.mp (sec3PointR_equation htu htu1))

theorem sec3PointR_def {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (hE : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).IsElliptic) :
    sec3PointR htu htu1 hE = .some (sec3PointRx t u) (sec3PointRy t u)
      (Affine.equation_iff_nonsingular.mp (sec3PointR_equation htu htu1)) := by rw [sec3PointR]

/-- Explicit factorization of `p₁ = (b - a)(d - c₁)` in the Section 3 family. -/
theorem sec3Family_p1_eq {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    (sec3B t u - sec3A t u) * (sec3D t u - sec3C1 t u) =
      (t * u - 1) ^ 4 / ((t - u) ^ 2 * (t * u + 1) ^ 2) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3A_def, sec3B_def, sec3C1_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring

/-- Explicit factorization of `p₂ = (c₁ - a)(d - b)` in the Section 3 family. -/
theorem sec3Family_p2_eq {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    (sec3C1 t u - sec3A t u) * (sec3D t u - sec3B t u) =
      (t + u) ^ 4 / ((t - u) ^ 2 * (t * u + 1) ^ 2) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3A_def, sec3B_def, sec3C1_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring

/-- Explicit factorization of `x(R) + p₁` in the Section 3 family. -/
theorem sec3PointRx_add_p1 {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    sec3PointRx t u + (sec3B t u - sec3A t u) * (sec3D t u - sec3C1 t u) =
      (u ^ 2 + 1) * (t ^ 2 + 1) * ((t * u - 1) / ((t - u) * (t * u + 1))) ^ 2 := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3PointRx_def, sec3Family_p1_eq htu htu1]; field_simp [h1, h2, htu1]; ring

/-- `2 • sec3PointR = pointA` whenever `sec3PointRy t u ≠ 0`. -/
theorem two_nsmul_sec3PointR_eq_pointA {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0)
    (hE : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).IsElliptic) :
    2 • sec3PointR htu htu1 hE = pointA (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u) hE := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  have hy_ne : sec3PointRy t u ≠ 0 := by
    rw [sec3PointRy_def]
    have hpos : 0 < (u ^ 2 + 1) * (t ^ 2 + 1) := by positivity
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hpos.ne' (pow_ne_zero 2 (by rwa [add_comm])))
        (pow_ne_zero 2 fun h0 ↦ htu_m1 (by linear_combination h0)))
      (mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h1))
  rw [sec3PointR_def]
  refine two_nsmul_some_eq_pointA_of_sq hE _ hy_ne ?_
  rw [sec3PointRx_def, sec3Family_p1_eq htu htu1, sec3Family_p2_eq htu htu1]
  field_simp [h1, h2, htu1]; ring

/-- `sec3PointR` has order `4` (`arXiv:2105.07293v1`, Section 3). -/
theorem addOrderOf_sec3PointR_eq_four {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0)
    (hE : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).IsElliptic) :
    addOrderOf (sec3PointR htu htu1 hE) = 4 :=
  addOrderOf_eq_four_of_two_nsmul_eq (two_nsmul_sec3PointR_eq_pointA htu htu1 htu_m1 htu_p0 hE)
    (pointA_ne_zero _ _ _ _ hE) (two_nsmul_pointA _ _ _ _ hE)

/-- `sec3PointR + pointB` has `x`-coordinate `-sec3PointRx t u < 0`. -/
theorem sec3PointR_add_pointB_x {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0)
    (hE : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).IsElliptic) :
    ∃ (yRB : ℚ) (hnsRB : (inducedCurve (sec3A t u) (sec3B t u) (sec3C1 t u)
      (sec3D t u)).toAffine.Nonsingular (-sec3PointRx t u) yRB),
      sec3PointR htu htu1 hE + pointB (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u) hE =
        .some (-sec3PointRx t u) yRB hnsRB ∧ -sec3PointRx t u < 0 := by
  have hx_pos : 0 < sec3PointRx t u := by
    rw [sec3PointRx_def]
    exact sq_pos_of_ne_zero (div_ne_zero
      (mul_ne_zero (by rwa [add_comm]) fun h ↦ htu_m1 (by linear_combination h))
      (mul_ne_zero (by rwa [mul_comm]) (sub_ne_zero.mpr htu)))
  have h2R := two_nsmul_sec3PointR_eq_pointA htu htu1 htu_m1 htu_p0 hE
  rw [sec3PointR_def] at h2R ⊢
  obtain ⟨yRB, hnsRB, hRB⟩ := add_pointB_eq_some_neg_x hE _ h2R
  exact ⟨yRB, hnsRB, hRB, neg_lt_zero.mpr hx_pos⟩

/-- Whenever `(u ^ 2 + 1) * (t ^ 2 + 1)` is not a square in `ℚ`, the induced curve of the Section 3
family has rational torsion subgroup isomorphic to `ZMod 2 × ZMod 4`
(`arXiv:2105.07293v1`, Section 3). -/
theorem sec3Family_torsion {t u : ℚ}
    (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (ht1 : t ^ 2 ≠ 1) (hu1 : u ^ 2 ≠ 1) (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0)
    (hf1 : t * u - t - u - 1 ≠ 0) (hf2 : t * u + t + u - 1 ≠ 0)
    (hnsq : ¬ IsSquare ((u ^ 2 + 1) * (t ^ 2 + 1))) :
    Nonempty (AddCommGroup.torsion (inducedCurve
      (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  have hq := sec3Family_isRationalDiophantineQuadruple
    htu htu1 ht0 hu0 ht1 hu1 htu_m1 htu_p0 hf1 hf2
  rw [isRationalDiophantineQuadruple_def] at hq
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := hq
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have hfac_ne : (t * u - 1) / ((t - u) * (t * u + 1)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr htu_m1) (mul_ne_zero h1 htu1)
  have h4pos : ∀ r : ℚ, r ≠ 0 → 0 < r ^ 4 := fun r hr ↦ by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact sq_pos_of_ne_zero (pow_ne_zero 2 hr)
  have hp₁ : 0 < (sec3B t u - sec3A t u) * (sec3D t u - sec3C1 t u) := by
    rw [sec3Family_p1_eq htu htu1]
    exact div_pos (h4pos _ (sub_ne_zero.mpr htu_m1))
      (mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero htu1))
  have hp₂ : 0 < (sec3C1 t u - sec3A t u) * (sec3D t u - sec3B t u) := by
    rw [sec3Family_p2_eq htu htu1]
    exact div_pos (h4pos _ htu_p0) (mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero htu1))
  have hxR_pos : 0 < sec3PointRx t u := by
    rw [sec3PointRx_def]
    exact sq_pos_of_ne_zero (div_ne_zero
      (mul_ne_zero (by rwa [add_comm]) fun h ↦ htu_m1 (by linear_combination h))
      (mul_ne_zero (by rwa [mul_comm]) h1))
  have hnsq_xp : ¬ IsSquare (sec3PointRx t u +
      (sec3B t u - sec3A t u) * (sec3D t u - sec3C1 t u)) := by
    rw [sec3PointRx_add_p1 htu htu1]
    rintro ⟨s, hs⟩
    apply hnsq
    refine ⟨s / ((t * u - 1) / ((t - u) * (t * u + 1))), ?_⟩
    have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
    have hut1 : u * t - 1 ≠ 0 := fun h ↦ htu_m1 (by linear_combination h)
    rw [← sq (s / _), div_pow, sq s, ← hs]; field_simp [hfac_ne, h2, hut1]
  have hE := inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd
  have h2R := two_nsmul_sec3PointR_eq_pointA htu htu1 htu_m1 htu_p0 hE
  rw [sec3PointR_def] at h2R
  exact torsion_addEquiv_z2_prod_z4_of_two_nsmul_eq_pointA hab hac had hbc hbd hcd hp₁ hp₂
    _ h2R hxR_pos hnsq_xp

private lemma sec3Inf_not_isSquare (n : ℕ) :
    ¬ IsSquare (((2 : ℚ) ^ 2 + 1) * ((3 * (n : ℚ) + 6) ^ 2 + 1)) := by
  let m : ℤ := 5 * ((3 * (n : ℤ) + 6) ^ 2 + 1)
  have hm : (m : ℚ) = ((2 : ℚ) ^ 2 + 1) * ((3 * (n : ℚ) + 6) ^ 2 + 1) := by
    dsimp only [m]; push_cast; ring
  rw [← hm]
  refine not_isSquare_rat_of_not_isSquare_zmod 3 (by decide) ?_
  have hm3 : (m : ZMod 3) = 2 := by
    dsimp only [m]; push_cast
    rw [show (3 : ZMod 3) = 0 from by decide, show (6 : ZMod 3) = 0 from by decide,
      show (5 : ZMod 3) = 2 from by decide]; ring
  rw [hm3]; decide

/-- For every `n : ℕ`, specializing `u = 2`, `t = 3 * n + 6` in the Section 3 family yields a
rational Diophantine quadruple whose induced elliptic curve has torsion subgroup isomorphic to
`ZMod 2 × ZMod 4` (`arXiv:2105.07293v1`, Section 3). -/
theorem sec3Inf_quadruple_and_torsion (n : ℕ) :
    let t : ℚ := 3 * (n : ℚ) + 6
    let u : ℚ := 2
    IsRationalDiophantineQuadruple (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u) ∧
      Nonempty (AddCommGroup.torsion (inducedCurve
        (sec3A t u) (sec3B t u) (sec3C1 t u) (sec3D t u)).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  dsimp only
  set t : ℚ := 3 * (n : ℚ) + 6
  have ht6 : (6 : ℚ) ≤ t := by dsimp only [t]; linarith
  exact ⟨sec3Family_isRationalDiophantineQuadruple (by linarith) (by linarith) (by linarith)
      (by norm_num) (by nlinarith) (by norm_num) (by linarith) (by linarith) (by linarith)
      (by linarith),
    sec3Family_torsion (by linarith) (by linarith) (by linarith) (by norm_num) (by nlinarith)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
      (sec3Inf_not_isSquare n)⟩

/-- There exist infinitely many rational Diophantine quadruples whose induced elliptic curve has
rational torsion subgroup isomorphic to `ℤ/2ℤ × ℤ/4ℤ` (`arXiv:2105.07293v1`, Abstract, Section 1,
and Section 3). -/
theorem infinite_quadrupleFinset_torsion_z2_prod_z4 :
    Set.Infinite {S : Finset ℚ | ∃ a b c d : ℚ,
      S = quadrupleFinset a b c d ∧ IsRationalDiophantineQuadruple a b c d ∧
      Nonempty (AddCommGroup.torsion
        (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 4)} := by
  let tSeq : ℕ → ℚ := fun n ↦ 3 * (n : ℚ) + 6
  let aSeq : ℕ → ℚ := fun n ↦ sec3A (tSeq n) 2
  let bSeq : ℕ → ℚ := fun n ↦ sec3B (tSeq n) 2
  let cSeq : ℕ → ℚ := fun n ↦ sec3C1 (tSeq n) 2
  let dSeq : ℕ → ℚ := fun n ↦ sec3D (tSeq n) 2
  have hmax : ∀ n : ℕ, bSeq n < aSeq n ∧ cSeq n < aSeq n ∧ dSeq n < aSeq n := fun n ↦ by
    have ht6 : (6 : ℚ) ≤ tSeq n := by dsimp only [tSeq]; linarith
    have hden : 0 < (tSeq n - 2) * (tSeq n * 2 + 1) := mul_pos (by linarith) (by linarith)
    have h1 : tSeq n - 2 ≠ 0 := by linarith
    have h2 : 2 * tSeq n + 1 ≠ 0 := by linarith
    have htu1 : tSeq n * 2 + 1 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_pos, show aSeq n - bSeq n =
          (tSeq n * 2 - 1) ^ 2 / ((tSeq n - 2) * (tSeq n * 2 + 1)) from by
        dsimp only [aSeq, bSeq]; rw [sec3A_def, sec3B_def]; field_simp [h1, h2, htu1]; ring]
      exact div_pos (sq_pos_of_ne_zero (by linarith)) hden
    · rw [← sub_pos, show aSeq n - cSeq n =
          (tSeq n + 2) ^ 2 / ((tSeq n - 2) * (tSeq n * 2 + 1)) from by
        dsimp only [aSeq, cSeq]; rw [sec3A_def, sec3C1_def]; field_simp [h1, h2, htu1]; ring]
      exact div_pos (sq_pos_of_ne_zero (by linarith)) hden
    · rw [← sub_pos, show aSeq n - dSeq n =
          (tSeq n ^ 2 + 1) * (2 ^ 2 + 1) / ((tSeq n - 2) * (tSeq n * 2 + 1)) from by
        dsimp only [aSeq, dSeq]; rw [sec3A_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring]
      exact div_pos (by positivity) hden
  have ha_anti : StrictAnti aSeq := fun m n hmn ↦ by
    have hmnq : (m : ℚ) < (n : ℚ) := by exact_mod_cast hmn
    have hm6 : (6 : ℚ) ≤ tSeq m := by dsimp only [tSeq]; linarith
    have hlt : tSeq m < tSeq n := by dsimp only [tSeq]; linarith
    dsimp only [aSeq]; rw [sec3A_def, sec3A_def, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine Set.infinite_of_injective_forall_mem
    (quadrupleFinset_injective_of_strict_max hmax ha_anti.injective) fun n ↦ ?_
  obtain ⟨hq, htor⟩ := sec3Inf_quadruple_and_torsion n
  exact ⟨aSeq n, bSeq n, cSeq n, dSeq n, rfl, hq, htor⟩

end Sec3Family

/-! ### Second family (`[D-quin, Proposition 3]`) and Section 3 rank-6 examples -/

section Sec3SecondFamilyAndRank6

/-- Fourth element extension formula from `[D-quin, Proposition 3]` applied to `{a, b, d}`:
`8 * (d - a - b) * (a + d - b) * (b + d - a) / (a ^ 2 + b ^ 2 + d ^ 2 - 2ab - 2ad - 2bd) ^ 2`
(`arXiv:2105.07293v1`, Section 3). -/
def sec3C2FromABC (a b d : ℚ) : ℚ :=
  8 * (d - a - b) * (a + d - b) * (b + d - a) /
    (a ^ 2 + b ^ 2 + d ^ 2 - 2 * a * b - 2 * a * d - 2 * b * d) ^ 2

theorem sec3C2FromABC_def (a b d : ℚ) :
    sec3C2FromABC a b d = 8 * (d - a - b) * (a + d - b) * (b + d - a) /
      (a ^ 2 + b ^ 2 + d ^ 2 - 2 * a * b - 2 * a * d - 2 * b * d) ^ 2 := by rw [sec3C2FromABC]

/-- Degree-8 denominator polynomial appearing in `sec3C2 t u` (`arXiv:2105.07293v1`, Section 3). -/
def sec3C2Den (t u : ℚ) : ℚ :=
  1 - 8 * u * t - 12 * u ^ 2 * t ^ 2 + 2 * u ^ 2 + 2 * t ^ 2 - 8 * u ^ 3 * t ^ 3 +
    u ^ 4 * t ^ 4 + 8 * u * t ^ 3 + t ^ 4 + u ^ 4 + 8 * t * u ^ 3 + 2 * u ^ 2 * t ^ 4 +
    2 * u ^ 4 * t ^ 2

theorem sec3C2Den_def (t u : ℚ) :
    sec3C2Den t u = 1 - 8 * u * t - 12 * u ^ 2 * t ^ 2 + 2 * u ^ 2 + 2 * t ^ 2 -
      8 * u ^ 3 * t ^ 3 + u ^ 4 * t ^ 4 + 8 * u * t ^ 3 + t ^ 4 + u ^ 4 + 8 * t * u ^ 3 +
      2 * u ^ 2 * t ^ 4 + 2 * u ^ 4 * t ^ 2 := by rw [sec3C2Den]

/-- Explicit two-parameter second fourth element `c₂(t, u)` (`arXiv:2105.07293v1`, Section 3). -/
def sec3C2 (t u : ℚ) : ℚ :=
  8 * (t - u) * (u * t + 1) * (-4 * u * t + t ^ 2 + u ^ 2 + u ^ 2 * t ^ 2 + 1) *
    (u - 1) * (u + 1) * (t - 1) * (t + 1) * (t ^ 2 + 4 * u * t + u ^ 2 + u ^ 2 * t ^ 2 + 1) /
    (sec3C2Den t u) ^ 2

theorem sec3C2_def (t u : ℚ) :
    sec3C2 t u = 8 * (t - u) * (u * t + 1) * (-4 * u * t + t ^ 2 + u ^ 2 + u ^ 2 * t ^ 2 + 1) *
      (u - 1) * (u + 1) * (t - 1) * (t + 1) * (t ^ 2 + 4 * u * t + u ^ 2 + u ^ 2 * t ^ 2 + 1) /
      (sec3C2Den t u) ^ 2 := by rw [sec3C2]

/-- `sec3C2FromABC (sec3A t u) (sec3B t u) (sec3D t u) = sec3C2 t u` when `t ≠ u` and
`t * u + 1 ≠ 0` (`arXiv:2105.07293v1`, Section 3). -/
theorem sec3C2FromABC_eq_sec3C2 {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) :
    sec3C2FromABC (sec3A t u) (sec3B t u) (sec3D t u) = sec3C2 t u := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  have hnum :
      8 * (sec3D t u - sec3A t u - sec3B t u) * (sec3A t u + sec3D t u - sec3B t u) *
        (sec3B t u + sec3D t u - sec3A t u) =
      8 * (t - u) * (u * t + 1) * (-4 * u * t + t ^ 2 + u ^ 2 + u ^ 2 * t ^ 2 + 1) *
        (u - 1) * (u + 1) * (t - 1) * (t + 1) * (t ^ 2 + 4 * u * t + u ^ 2 + u ^ 2 * t ^ 2 + 1) /
        ((t - u) ^ 4 * (u * t + 1) ^ 4) := by
    rw [sec3A_def, sec3B_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring
  have hden :
      sec3A t u ^ 2 + sec3B t u ^ 2 + sec3D t u ^ 2 - 2 * sec3A t u * sec3B t u -
        2 * sec3A t u * sec3D t u - 2 * sec3B t u * sec3D t u =
      sec3C2Den t u / ((t - u) ^ 2 * (u * t + 1) ^ 2) := by
    rw [sec3A_def, sec3B_def, sec3D_eq_neg_div, sec3C2Den_def]; field_simp [h1, h2, htu1]; ring
  rw [sec3C2FromABC_def, sec3C2_def, hnum, hden]
  by_cases hden0 : sec3C2Den t u = 0
  · simp [hden0]
  · field_simp [h1, h2, hden0]

/-- General `[D-quin, Proposition 3]` criterion: extending a rational Diophantine triple `{a, b, d}`
by `c = sec3C2FromABC a b d` yields a rational Diophantine quadruple whenever `c ≠ 0, a, b, d` and
the denominator is nonzero. -/
theorem sec3C2FromABC_isRationalDiophantineQuadruple {a b d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hsab : IsSquare (a * b + 1)) (hsad : IsSquare (a * d + 1)) (hsbd : IsSquare (b * d + 1))
    (hden : a ^ 2 + b ^ 2 + d ^ 2 - 2 * a * b - 2 * a * d - 2 * b * d ≠ 0)
    (hc : sec3C2FromABC a b d ≠ 0) (hac : a ≠ sec3C2FromABC a b d)
    (hbc : b ≠ sec3C2FromABC a b d) (hcd : sec3C2FromABC a b d ≠ d) :
    IsRationalDiophantineQuadruple a b (sec3C2FromABC a b d) d := by
  set num := 8 * (d - a - b) * (a + d - b) * (b + d - a)
  set den := a ^ 2 + b ^ 2 + d ^ 2 - 2 * a * b - 2 * a * d - 2 * b * d
  have hden2 : den ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hsq : ∀ x r : ℚ, r ^ 2 = x * num + den ^ 2 → IsSquare (x * sec3C2FromABC a b d + 1) :=
    fun x r hr ↦ ⟨r / den, by
      rw [sec3C2FromABC_def]; change x * (num / den ^ 2) + 1 = (r / den) * (r / den)
      rw [← sq, div_pow, hr, add_div, div_self hden2, mul_div_assoc']⟩
  have hscd : IsSquare (sec3C2FromABC a b d * d + 1) := by
    rw [mul_comm]; exact hsq d (a ^ 2 + b ^ 2 - 3 * d ^ 2 - 2 * a * b + 2 * a * d + 2 * b * d)
      (by dsimp only [num, den]; ring)
  rw [isRationalDiophantineQuadruple_def]
  exact ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hsab,
    hsq a (3 * a ^ 2 - b ^ 2 - d ^ 2 - 2 * a * b - 2 * a * d + 2 * b * d)
      (by dsimp only [num, den]; ring),
    hsad,
    hsq b (a ^ 2 - 3 * b ^ 2 + d ^ 2 + 2 * a * b - 2 * a * d + 2 * b * d)
      (by dsimp only [num, den]; ring),
    hsbd, hscd⟩

/-- Whenever the denominator, nonzero, and distinctness conditions hold,
`(sec3A t u, sec3B t u, sec3C2 t u, sec3D t u)` is a rational Diophantine quadruple
(`arXiv:2105.07293v1`, Section 3). -/
theorem sec3C2_isRationalDiophantineQuadruple {t u : ℚ}
    (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0) (hden : sec3C2Den t u ≠ 0)
    (hc : sec3C2 t u ≠ 0) (hac : sec3A t u ≠ sec3C2 t u)
    (hbc : sec3B t u ≠ sec3C2 t u) (hcd : sec3C2 t u ≠ sec3D t u) :
    IsRationalDiophantineQuadruple (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
  rw [← sec3C2FromABC_eq_sec3C2 htu htu1] at hc hac hbc hcd ⊢
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  obtain ⟨hab_ne, had_ne, hbd_ne⟩ := sec3_pairwise_ne htu htu1 htu_m1 htu_p0
  have hden_abc :
      sec3A t u ^ 2 + sec3B t u ^ 2 + sec3D t u ^ 2 - 2 * sec3A t u * sec3B t u -
        2 * sec3A t u * sec3D t u - 2 * sec3B t u * sec3D t u ≠ 0 := by
    rw [show sec3A t u ^ 2 + sec3B t u ^ 2 + sec3D t u ^ 2 - 2 * sec3A t u * sec3B t u -
        2 * sec3A t u * sec3D t u - 2 * sec3B t u * sec3D t u =
        sec3C2Den t u / ((t - u) ^ 2 * (u * t + 1) ^ 2) by
      rw [sec3A_def, sec3B_def, sec3D_eq_neg_div, sec3C2Den_def]; field_simp [h1, h2, htu1]; ring]
    exact div_ne_zero hden (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
  have ha : sec3A t u ≠ 0 := by rw [sec3A_def]; exact div_ne_zero h2 h1
  have hb : sec3B t u ≠ 0 := by
    rw [sec3B_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0) hu0) (mul_ne_zero htu1 h1)
  have hd : sec3D t u ≠ 0 := by rw [sec3D_eq_neg_div]; exact div_ne_zero (neg_ne_zero.mpr h1) h2
  exact sec3C2FromABC_isRationalDiophantineQuadruple ha hb hd
    hab_ne had_ne hbd_ne
    ⟨(t + u) / (t - u), by rw [sec3A_def, sec3B_def]; field_simp [h1, h2, htu1]; ring⟩
    (by rw [sec3A_mul_sec3D_add_one htu htu1]; exact IsSquare.zero)
    ⟨(t * u - 1) / (t * u + 1), by
      rw [sec3B_def, sec3D_eq_neg_div]; field_simp [h1, h2, htu1]; ring⟩
    hden_abc hc hac hbc hcd

/-- Positive square root `|r₁₀(t, u)|` of `p₁ = (b - a)(d - c₂)` in the Section 3 second family. -/
def sec3C2R1 (t u : ℚ) : ℚ :=
  |(t * u - 1) * (t ^ 2 * u ^ 2 + t ^ 2 + u ^ 2 - 3) * (3 * t ^ 2 * u ^ 2 - t ^ 2 - u ^ 2 - 1) /
    ((t * u + 1) * sec3C2Den t u)|

theorem sec3C2R1_def (t u : ℚ) :
    sec3C2R1 t u =
      |(t * u - 1) * (t ^ 2 * u ^ 2 + t ^ 2 + u ^ 2 - 3) * (3 * t ^ 2 * u ^ 2 - t ^ 2 - u ^ 2 - 1) /
        ((t * u + 1) * sec3C2Den t u)| := by rw [sec3C2R1]

/-- Positive square root `|r₂₀(t, u)|` of `p₂ = (c₂ - a)(d - b)` in the Section 3 second family. -/
def sec3C2R2 (t u : ℚ) : ℚ :=
  |(t + u) * (t ^ 2 * u ^ 2 - 3 * t ^ 2 + u ^ 2 + 1) * (t ^ 2 * u ^ 2 + t ^ 2 - 3 * u ^ 2 + 1) /
    ((t - u) * sec3C2Den t u)|

theorem sec3C2R2_def (t u : ℚ) :
    sec3C2R2 t u =
      |(t + u) * (t ^ 2 * u ^ 2 - 3 * t ^ 2 + u ^ 2 + 1) * (t ^ 2 * u ^ 2 + t ^ 2 - 3 * u ^ 2 + 1) /
        ((t - u) * sec3C2Den t u)| := by rw [sec3C2R2]

theorem sec3C2R1_sq {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (hden : sec3C2Den t u ≠ 0) :
    sec3C2R1 t u ^ 2 = (sec3B t u - sec3A t u) * (sec3D t u - sec3C2 t u) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3C2R1_def, sq_abs, sec3A_def, sec3B_def, sec3C2_def, sec3D_eq_neg_div]
  field_simp [h1, h2, htu1, hden]; rw [sec3C2Den_def]; ring

theorem sec3C2R2_sq {t u : ℚ} (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (hden : sec3C2Den t u ≠ 0) :
    sec3C2R2 t u ^ 2 = (sec3C2 t u - sec3A t u) * (sec3D t u - sec3B t u) := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have h2 : u * t + 1 ≠ 0 := by rwa [mul_comm]
  rw [sec3C2R2_def, sq_abs, sec3A_def, sec3B_def, sec3C2_def, sec3D_eq_neg_div]
  field_simp [h1, h2, htu1, hden]; rw [sec3C2Den_def]; ring

/-- Whenever the denominator, distinctness, and non-square conditions hold, the induced curve of
the second Section 3 family `(sec3A t u, sec3B t u, sec3C2 t u, sec3D t u)` has rational torsion
subgroup isomorphic to `ZMod 2 × ZMod 4` (`arXiv:2105.07293v1`, Section 3). -/
theorem sec3C2Family_torsion {t u : ℚ}
    (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0) (hden : sec3C2Den t u ≠ 0)
    (hc : sec3C2 t u ≠ 0) (hac : sec3A t u ≠ sec3C2 t u)
    (hbc : sec3B t u ≠ sec3C2 t u) (hcd : sec3C2 t u ≠ sec3D t u)
    (hnsq : ¬ IsSquare (sec3C2R1 t u * (sec3C2R1 t u + sec3C2R2 t u))) :
    Nonempty (AddCommGroup.torsion (inducedCurve
      (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u)).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  have hq := sec3C2_isRationalDiophantineQuadruple
    htu htu1 ht0 hu0 htu_m1 htu_p0 hden hc hac hbc hcd
  obtain ⟨_, _, _, _, hab, hac', had, hbc', hbd, hcd', _⟩ :=
    (isRationalDiophantineQuadruple_def _ _ _ _).mp hq
  have hp1_sq := (sec3C2R1_sq htu htu1 hden).symm
  have hp2_sq := (sec3C2R2_sq htu htu1 hden).symm
  have hr1_ne : sec3C2R1 t u ≠ 0 := fun h0 ↦ by
    have hmul : (sec3B t u - sec3A t u) * (sec3D t u - sec3C2 t u) = 0 := by
      rw [hp1_sq, h0, zero_pow two_ne_zero]
    rcases mul_eq_zero.mp hmul with h | h
    · exact hab (sub_eq_zero.mp h).symm
    · exact hcd' (sub_eq_zero.mp h).symm
  have hr2_ne : sec3C2R2 t u ≠ 0 := fun h0 ↦ by
    have hmul : (sec3C2 t u - sec3A t u) * (sec3D t u - sec3B t u) = 0 := by
      rw [hp2_sq, h0, zero_pow two_ne_zero]
    rcases mul_eq_zero.mp hmul with h | h
    · exact hac' (sub_eq_zero.mp h).symm
    · exact hbd (sub_eq_zero.mp h).symm
  have hr1_pos : 0 < sec3C2R1 t u :=
    lt_of_le_of_ne (by rw [sec3C2R1_def]; exact abs_nonneg _) hr1_ne.symm
  have hr2_pos : 0 < sec3C2R2 t u :=
    lt_of_le_of_ne (by rw [sec3C2R2_def]; exact abs_nonneg _) hr2_ne.symm
  exact torsion_addEquiv_z2_prod_z4_of_p_sq hab hac' had hbc' hbd hcd' hr1_pos hr2_pos
    hp1_sq hp2_sq hnsq

/-- Actual evaluation of `(sec3A, sec3B, sec3C2, sec3D)` at `(t, u) = (3, 1/12)`. -/
def rank6Quad1Eval : ℚ × ℚ × ℚ × ℚ :=
  (3 / 7, 48 / 175, -625153729200 / 363378690481, -7 / 3)

theorem rank6Quad1Eval_def :
    rank6Quad1Eval = (3 / 7, 48 / 175, -625153729200 / 363378690481, -7 / 3) := by
  rw [rank6Quad1Eval]

/-- `rank6Quad1Eval` equals `(sec3A 3 (1/12), sec3B 3 (1/12), sec3C2 3 (1/12), sec3D 3 (1/12))`. -/
theorem rank6Quad1Eval_eq_sec3 :
    rank6Quad1Eval =
      (sec3A 3 (1 / 12), sec3B 3 (1 / 12), sec3C2 3 (1 / 12), sec3D 3 (1 / 12)) := by
  rw [rank6Quad1Eval_def, sec3A_def, sec3B_def, sec3C2_def, sec3C2Den_def, sec3D_def, sec3A_def]
  norm_num

private lemma sec3C2_valid_of {t u : ℚ}
    (htu : t ≠ u) (htu1 : t * u + 1 ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (htu_m1 : t * u ≠ 1) (htu_p0 : t + u ≠ 0) (hden : sec3C2Den t u ≠ 0)
    (hc : sec3C2 t u ≠ 0) (hac : sec3A t u ≠ sec3C2 t u)
    (hbc : sec3B t u ≠ sec3C2 t u) (hcd : sec3C2 t u ≠ sec3D t u)
    (hnsq : ¬ IsSquare (sec3C2R1 t u * (sec3C2R1 t u + sec3C2R2 t u))) :
    IsRationalDiophantineQuadruple (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) ∧
      Nonempty (AddCommGroup.torsion (inducedCurve
        (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u)).toAffine.Point ≃+
        ZMod 2 × ZMod 4) :=
  ⟨sec3C2_isRationalDiophantineQuadruple htu htu1 ht0 hu0 htu_m1 htu_p0 hden hc hac hbc hcd,
   sec3C2Family_torsion htu htu1 ht0 hu0 htu_m1 htu_p0 hden hc hac hbc hcd hnsq⟩

private lemma rank6Quad1Eval_pair :
    IsRationalDiophantineQuadruple rank6Quad1Eval.1 rank6Quad1Eval.2.1
      rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2 ∧
      Nonempty (AddCommGroup.torsion (inducedCurve rank6Quad1Eval.1 rank6Quad1Eval.2.1
        rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  rw [rank6Quad1Eval_eq_sec3]
  refine sec3C2_valid_of
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sec3C2Den_def]; norm_num)
    (by rw [sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3A_def, sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3B_def, sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3C2_def, sec3C2Den_def, sec3D_def, sec3A_def]; norm_num) ?_
  have hp2 : Nat.Prime 2 := by decide
  have hv2 : padicValRat 2 (sec3C2R1 3 (1 / 12) *
      (sec3C2R1 3 (1 / 12) + sec3C2R2 3 (1 / 12))) = 7 :=
    padicValRat_eq_of_split hp2 7 58376964447 9084467262025 (by norm_num) (by norm_num) (by
      rw [sec3C2R1_def, sec3C2R2_def, sec3C2Den_def]; norm_num)
  exact not_isSquare_of_odd_padicValRat hp2 7 (by norm_num) hv2

/-- `rank6Quad1Eval` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_rank6Quad1Eval :
    IsRationalDiophantineQuadruple rank6Quad1Eval.1 rank6Quad1Eval.2.1
      rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2 :=
  rank6Quad1Eval_pair.1

/-- The elliptic curve induced by `rank6Quad1Eval` (evaluating `sec3C2` at `(3, 1/12)`) has
rational torsion subgroup isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem rank6Quad1Eval_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve rank6Quad1Eval.1 rank6Quad1Eval.2.1
      rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  rank6Quad1Eval_pair.2

/-- First rank-$6$ quadruple displayed in Section 3 of `arXiv:2105.07293v1`. -/
def rank6Quad1Paper : ℚ × ℚ × ℚ × ℚ :=
  (32 / 7, 15 / 14, 4808055945 / 27887662112, -7 / 32)

theorem rank6Quad1Paper_def :
    rank6Quad1Paper = (32 / 7, 15 / 14, 4808055945 / 27887662112, -7 / 32) := by
  rw [rank6Quad1Paper]

/-- `rank6Quad1Paper` is a rational Diophantine quadruple (`arXiv:2105.07293v1`, Section 3). -/
theorem isRationalDiophantineQuadruple_rank6Quad1Paper :
    IsRationalDiophantineQuadruple rank6Quad1Paper.1 rank6Quad1Paper.2.1
      rank6Quad1Paper.2.2.1 rank6Quad1Paper.2.2.2 := by
  rw [rank6Quad1Paper_def]
  exact isRationalDiophantineQuadruple_of_witnesses
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r_ab := 17 / 7) (r_ac := 39476 / 29521) (r_ad := 0)
    (r_bc := 257057 / 236168) (r_bd := 7 / 8) (r_cd := 926687 / 944672)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Specialization discrepancy counterexample: evaluating `(sec3A, sec3B, sec3C2, sec3D)` (and
likewise `(sec3A, sec3B, sec3C1, sec3D)`) at `(t, u) = (3, 1/12)` does not yield
`rank6Quad1Paper = {32/7, 15/14, 4808055945/27887662112, -7/32}`, even as an unordered
`Finset ℚ` (`arXiv:2105.07293v1`, Section 3; see `README.md` under `Formalization Notes`). -/
theorem sec3_3_1_12_ne_paper_quadruple :
    sec3A 3 (1 / 12) ≠ 32 / 7 ∧
    sec3B 3 (1 / 12) ≠ 15 / 14 ∧
    sec3C2 3 (1 / 12) ≠ 4808055945 / 27887662112 ∧
    sec3C1 3 (1 / 12) ≠ 4808055945 / 27887662112 ∧
    sec3D 3 (1 / 12) ≠ -7 / 32 ∧
    quadrupleFinset (sec3A 3 (1 / 12)) (sec3B 3 (1 / 12)) (sec3C2 3 (1 / 12))
      (sec3D 3 (1 / 12)) ≠
      quadrupleFinset (32 / 7) (15 / 14) (4808055945 / 27887662112) (-7 / 32) := by
  refine ⟨by rw [sec3A_def]; norm_num, by rw [sec3B_def]; norm_num,
    by rw [sec3C2_def, sec3C2Den_def]; norm_num, by rw [sec3C1_def]; norm_num,
    by rw [sec3D_def, sec3A_def]; norm_num, fun h ↦ ?_⟩
  have hmem : sec3D 3 (1 / 12) ∈
      quadrupleFinset (32 / 7) (15 / 14) (4808055945 / 27887662112) (-7 / 32) := by
    rw [← h, quadrupleFinset_def]; simp
  rw [quadrupleFinset_def, sec3D_def, sec3A_def] at hmem; norm_num at hmem

/-- Evaluating `[D-quin, Proposition 3]` (`sec3C2FromABC`) on `{32/7, 15/14, -7/32}` yields
`599988480 / 228644641 ≠ 4808055945 / 27887662112`. -/
theorem sec3C2FromABC_32_7_ne_paper :
    sec3C2FromABC (32 / 7) (15 / 14) (-7 / 32) = 599988480 / 228644641 ∧
    sec3C2FromABC (32 / 7) (15 / 14) (-7 / 32) ≠ 4808055945 / 27887662112 := by
  rw [sec3C2FromABC_def]
  constructor <;> norm_num

/-- `rank6Quad1Paper` does not lie in the `sec3C2` two-parameter family for any rational `(t, u)`
even up to permutation of entries (`arXiv:2105.07293v1`, Section 3; see `README.md` under
`Formalization Notes`). -/
theorem rank6Quad1Paper_not_mem_sec3C2 (t u : ℚ) :
    quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) ≠
      quadrupleFinset (32 / 7) (15 / 14) (4808055945 / 27887662112) (-7 / 32) := by
  intro hset
  set S := quadrupleFinset (32 / 7) (15 / 14) (4808055945 / 27887662112) (-7 / 32)
  have hmem : ∀ z ∈ quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u),
      z = 32 / 7 ∨ z = 15 / 14 ∨ z = 4808055945 / 27887662112 ∨ z = -7 / 32 := by
    intro z hz
    rw [hset] at hz
    simpa only [S, quadrupleFinset_def, Finset.mem_insert, Finset.mem_singleton] using hz
  have hA : sec3A t u ∈ quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [quadrupleFinset_def]; simp
  have hB : sec3B t u ∈ quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [quadrupleFinset_def]; simp
  have hC : sec3C2 t u ∈ quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [quadrupleFinset_def]; simp
  have hD : sec3D t u ∈ quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [quadrupleFinset_def]; simp
  have htu : t ≠ u := by
    intro heq
    have ha0 : sec3A t u = 0 := by rw [sec3A_def, heq, sub_self, div_zero]
    rcases hmem _ hA with h | h | h | h <;> rw [ha0] at h <;> norm_num at h
  have htu1 : t * u + 1 ≠ 0 := by
    intro heq
    have ha0 : sec3A t u = 0 := by rw [sec3A_def, show u * t + 1 = 0 by linear_combination heq,
      zero_div]
    rcases hmem _ hA with h | h | h | h <;> rw [ha0] at h <;> norm_num at h
  have had1 : sec3A t u * sec3D t u + 1 = 0 := sec3A_mul_sec3D_add_one htu htu1
  have hc_eq : sec3C2FromABC (sec3A t u) (sec3B t u) (sec3D t u) = sec3C2 t u :=
    sec3C2FromABC_eq_sec3C2 htu htu1
  have hAD_cases : (sec3A t u = 32 / 7 ∧ sec3D t u = -7 / 32) ∨
      (sec3A t u = -7 / 32 ∧ sec3D t u = 32 / 7) := by
    rcases hmem _ hA with hA1 | hA1 | hA1 | hA1 <;>
      rcases hmem _ hD with hD1 | hD1 | hD1 | hD1 <;>
      rw [hA1, hD1] at had1
    all_goals first
      | exact Or.inl ⟨hA1, hD1⟩
      | exact Or.inr ⟨hA1, hD1⟩
      | norm_num at had1
  have h15_mem : (15 / 14 : ℚ) ∈
      quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [hset]; dsimp only [S]; rw [quadrupleFinset_def]; simp
  have h48_mem : (4808055945 / 27887662112 : ℚ) ∈
      quadrupleFinset (sec3A t u) (sec3B t u) (sec3C2 t u) (sec3D t u) := by
    rw [hset]; dsimp only [S]; rw [quadrupleFinset_def]; simp
  rw [quadrupleFinset_def] at h15_mem h48_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at h15_mem h48_mem
  have hBC_cases : (sec3B t u = 15 / 14 ∧ sec3C2 t u = 4808055945 / 27887662112) ∨
      (sec3B t u = 4808055945 / 27887662112 ∧ sec3C2 t u = 15 / 14) := by
    rcases hAD_cases with ⟨hA0, hD0⟩ | ⟨hA0, hD0⟩ <;> rw [hA0, hD0] at h15_mem h48_mem <;>
      rcases h15_mem with h15 | h15 | h15 | h15 <;>
      rcases h48_mem with h48 | h48 | h48 | h48
    all_goals first
      | exact Or.inl ⟨h15.symm, h48.symm⟩
      | exact Or.inr ⟨h48.symm, h15.symm⟩
      | exact absurd (h15.trans h48.symm) (by norm_num)
      | solve | norm_num at h15
      | solve | norm_num at h48
  rcases hAD_cases with ⟨hA0, hD0⟩ | ⟨hA0, hD0⟩ <;>
    rcases hBC_cases with ⟨hB0, hC0⟩ | ⟨hB0, hC0⟩ <;>
    rw [hA0, hB0, hC0, hD0, sec3C2FromABC_def] at hc_eq <;>
    norm_num at hc_eq

/-- Second rank-$6$ quadruple from Section 3 (`(t, u) = (25/2, 31/8)`, `arXiv:2105.07293v1`,
Section 3). -/
def rank6Quad2 : ℚ × ℚ × ℚ × ℚ :=
  (791 / 138, 24800 / 54579, 14188099227120 / 9044268302161, -138 / 791)

theorem rank6Quad2_def :
    rank6Quad2 = (791 / 138, 24800 / 54579, 14188099227120 / 9044268302161, -138 / 791) := by
  rw [rank6Quad2]

/-- `rank6Quad2` matches `(sec3A, sec3B, sec3C2, sec3D)` at `(25/2, 31/8)`. -/
theorem rank6Quad2_eq_sec3 :
    rank6Quad2 =
      (sec3A (25 / 2) (31 / 8), sec3B (25 / 2) (31 / 8),
        sec3C2 (25 / 2) (31 / 8), sec3D (25 / 2) (31 / 8)) := by
  rw [rank6Quad2_def, sec3A_def, sec3B_def, sec3C2_def, sec3C2Den_def, sec3D_def, sec3A_def]
  norm_num

private lemma rank6Quad2_pair :
    IsRationalDiophantineQuadruple rank6Quad2.1 rank6Quad2.2.1
      rank6Quad2.2.2.1 rank6Quad2.2.2.2 ∧
      Nonempty (AddCommGroup.torsion (inducedCurve rank6Quad2.1 rank6Quad2.2.1
        rank6Quad2.2.2.1 rank6Quad2.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  rw [rank6Quad2_eq_sec3]
  refine sec3C2_valid_of
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sec3C2Den_def]; norm_num)
    (by rw [sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3A_def, sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3B_def, sec3C2_def, sec3C2Den_def]; norm_num)
    (by rw [sec3C2_def, sec3C2Den_def, sec3D_def, sec3A_def]; norm_num) ?_
  have hp2 : Nat.Prime 2 := by decide
  have hv2 : padicValRat 2 (sec3C2R1 (25 / 2) (31 / 8) *
      (sec3C2R1 (25 / 2) (31 / 8) + sec3C2R2 (25 / 2) (31 / 8))) = 1 :=
    padicValRat_eq_of_split hp2 1 39915600426446168831 5658826835564396641
      (by norm_num) (by norm_num) (by rw [sec3C2R1_def, sec3C2R2_def, sec3C2Den_def]; norm_num)
  exact not_isSquare_of_odd_padicValRat hp2 1 (by norm_num) hv2

/-- `rank6Quad2` is a rational Diophantine quadruple (`arXiv:2105.07293v1`, Section 3). -/
theorem isRationalDiophantineQuadruple_rank6Quad2 :
    IsRationalDiophantineQuadruple
      rank6Quad2.1 rank6Quad2.2.1 rank6Quad2.2.2.1 rank6Quad2.2.2.2 :=
  rank6Quad2_pair.1

private lemma rank6Quad1Paper_order4_witness :
    let a : ℚ := 32 / 7; let b : ℚ := 15 / 14
    let c : ℚ := 4808055945 / 27887662112; let d : ℚ := -7 / 32
    have hE : (inducedCurve a b c d).IsElliptic := inducedCurve_isElliptic_of_pairwise_ne
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let xR : ℚ := 155473058051 / 55775324224
    let yR : ℚ := 3652213719849589725 / 368825709597341696
    ∃ (hnsR : (inducedCurve a b c d).toAffine.Nonsingular xR yR),
      2 • (Point.some xR yR hnsR : (inducedCurve a b c d).toAffine.Point) =
        pointA a b c d hE := by
  intro a b c d hE xR yR
  have hnsR : (inducedCurve a b c d).toAffine.Nonsingular xR yR :=
    inducedCurve_nonsingular_of_equation hE (by norm_num [xR, yR, a, b, c, d])
  exact ⟨hnsR, two_nsmul_some_eq_pointA_of_sq hE hnsR (by norm_num [yR])
    (by norm_num [xR, a, b, c, d])⟩

/-- The elliptic curve induced by `rank6Quad1Paper` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem rank6Quad1Paper_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve rank6Quad1Paper.1 rank6Quad1Paper.2.1
      rank6Quad1Paper.2.2.1 rank6Quad1Paper.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  rw [rank6Quad1Paper_def]
  set a : ℚ := 32 / 7; set b : ℚ := 15 / 14
  set c : ℚ := 4808055945 / 27887662112; set d : ℚ := -7 / 32
  set xR : ℚ := 155473058051 / 55775324224
  obtain ⟨hnsR, h2R⟩ := rank6Quad1Paper_order4_witness
  have hp3 : Nat.Prime 3 := by decide
  have hv3 : padicValRat 3 (xR + (b - a) * (d - c)) = 1 :=
    padicValRat_eq_of_split hp3 1 77277477425 55775324224
      (by norm_num) (by norm_num) (by norm_num [xR, a, b, c, d])
  exact torsion_addEquiv_z2_prod_z4_of_two_nsmul_eq_pointA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hnsR h2R (by norm_num [xR])
    (not_isSquare_of_odd_padicValRat hp3 1 (by norm_num) hv3)

/-- The elliptic curve induced by `rank6Quad2` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem rank6Quad2_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve rank6Quad2.1 rank6Quad2.2.1
      rank6Quad2.2.2.1 rank6Quad2.2.2.2).toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  rank6Quad2_pair.2

end Sec3SecondFamilyAndRank6

end Papers.arxiv_2105_07293

end
