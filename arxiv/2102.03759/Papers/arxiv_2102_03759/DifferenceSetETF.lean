module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Royee Yosibash and Ram Zamir,
"Frame Codes For Distributed Coded Computation", arXiv:2102.03759 (v2),
https://arxiv.org/abs/2102.03759. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Papers.arxiv_2102_03759.CodingModel
public import Papers.arxiv_2102_03759.FrameTheory
public import Papers.arxiv_2102_03759.PolynomialCodes

/-!
# Cyclic Difference Sets and Harmonic Equiangular Tight Frame Polynomial Codes

This module formalizes Section V-D and Section V-E (Definition 4 and Lemma 1) of Royee Yosibash
and Ram Zamir, *Frame Codes For Distributed Coded Computation* (`arXiv:2102.03759v2`), on
canonical `PaperLib` carriers (`Finset.IsDifferenceSet`, `Matrix.IsTightFrameMatrix`,
`Matrix.IsETF`, `FiniteFrame.IsUnitNorm`, `FiniteFrame.IsTight`, `FiniteFrame.IsETF`, and
`FiniteFrame.welchBound`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_03759.powerFinset`,
  `Papers.arxiv_2102_03759.injective_of_card_powerFinset`: the image finset of a polynomial power
  sequence in `ZMod n` and injectivity from cardinality.
* `Papers.arxiv_2102_03759.isUnitNorm_frameCol_harmonicPolyFrame`,
  `Papers.arxiv_2102_03759.isUnitNorm_frameCol_uspcFrame`,
  `Papers.arxiv_2102_03759.normalizeFrameColumns_polyCodeFrame_uspcSample`,
  `Papers.arxiv_2102_03759.normalizeFrameColumns_polyCodeFrame_uspcSample_consecutivePowers`,
  `Papers.arxiv_2102_03759.harmonicPolyFrame_mul_conjTranspose`,
  `Papers.arxiv_2102_03759.isTightFrameMatrix_harmonicPolyFrame`,
  `Papers.arxiv_2102_03759.isTight_frameCol_harmonicPolyFrame`,
  `Papers.arxiv_2102_03759.isTightFrameMatrix_uspcFrame`: unit-norm, column-normalization, and
  tight-frame properties of harmonic polynomial code frames and USPC frames.
* `Papers.arxiv_2102_03759.noiseAmplification_harmonicPolyFrame`: the full-frame noise
  amplification of a harmonic polynomial code equals $\gamma = m / n$.
* `Papers.arxiv_2102_03759.isETF_harmonicPolyFrame_of_isDifferenceSet`,
  `Papers.arxiv_2102_03759.isETF_harmonicPolyFrame_welch_of_isDifferenceSet`,
  `Papers.arxiv_2102_03759.finiteFrame_isETF_harmonicPolyFrame_of_isDifferenceSet`,
  `Papers.arxiv_2102_03759.isDifferenceSet_of_isETF_harmonicPolyFrame`: Lemma 1 (citing Xia,
  Zhou, and Giannakis 2005) proving that a harmonic polynomial code with difference-set powers is
  an equiangular tight frame achieving the Welch bound, together with its converse.
* `Papers.arxiv_2102_03759.fanoDifferenceSetPowers`,
  `Papers.arxiv_2102_03759.isETF_harmonicPolyFrame_fano`,
  `Papers.arxiv_2102_03759.finiteFrame_isETF_harmonicPolyFrame_fano`,
  `Papers.arxiv_2102_03759.not_shiftPowersMod_consecutivePowers_fano`,
  `Papers.arxiv_2102_03759.singerDifferenceSetPowers13`,
  `Papers.arxiv_2102_03759.isETF_harmonicPolyFrame_singer13`,
  `Papers.arxiv_2102_03759.not_shiftPowersMod_consecutivePowers_singer13`,
  `Papers.arxiv_2102_03759.not_isETF_uspcFrame_seven_three`: concrete $(7, 3, 1)$ Fano and
  $(13, 4, 1)$ Singer difference-set ETF instances, certificates of non-consecutiveness modulo $n$,
  and a negative non-ETF witness for $(7, 3)$ consecutive USPC.

## Source correspondence

* Section V-D (``, lines 311–312): `isUnitNorm_frameCol_harmonicPolyFrame`,
  `harmonicPolyFrame_mul_conjTranspose`, `isTightFrameMatrix_harmonicPolyFrame`,
  `isTight_frameCol_harmonicPolyFrame`, `noiseAmplification_harmonicPolyFrame`.
* Section V-E Definition 2 (``, lines 371–386): `isUnitNorm_frameCol_uspcFrame`,
  `normalizeFrameColumns_polyCodeFrame_uspcSample_consecutivePowers`,
  `isTightFrameMatrix_uspcFrame`.
* Section V-E Definition 4 (``) and Lemma 1 (lines 403–415): `powerFinset`,
  `injective_of_card_powerFinset`, `normalizeFrameColumns_polyCodeFrame_uspcSample`,
  `isETF_harmonicPolyFrame_of_isDifferenceSet`, `isETF_harmonicPolyFrame_welch_of_isDifferenceSet`,
  `finiteFrame_isETF_harmonicPolyFrame_of_isDifferenceSet`,
  `isDifferenceSet_of_isETF_harmonicPolyFrame`, `fanoDifferenceSetPowers`,
  `powerFinset_fanoDifferenceSetPowers`, `isDifferenceSet_fanoDifferenceSetPowers`,
  `isETF_harmonicPolyFrame_fano`, `finiteFrame_isETF_harmonicPolyFrame_fano`,
  `not_shiftPowersMod_consecutivePowers_fano`, `singerDifferenceSetPowers13`,
  `isDifferenceSet_singerDifferenceSetPowers13`, `isETF_harmonicPolyFrame_singer13`,
  `not_shiftPowersMod_consecutivePowers_singer13`, `not_isETF_uspcFrame_seven_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_03759

open Matrix PaperLib
open scoped BigOperators InnerProductSpace

/-! ### Power Finsets and Root-of-Unity Orthogonality Helpers -/

/-- The finset of polynomial powers $\{z_r \bmod n : r \in \mathrm{Fin}\, m\} \subseteq
\mathrm{ZMod}\, n$. -/
def powerFinset (n : ℕ) {m : ℕ} (z : Fin m → ℕ) : Finset (ZMod n) :=
  Finset.univ.image (fun r : Fin m ↦ (z r : ZMod n))

/-- Definitional equation for `powerFinset`. -/
theorem powerFinset_def (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    powerFinset n z = Finset.univ.image (fun r : Fin m ↦ (z r : ZMod n)) := by rfl

/-- Membership characterization for `powerFinset`. -/
@[simp]
theorem mem_powerFinset_iff (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (x : ZMod n) :
    x ∈ powerFinset n z ↔ ∃ r : Fin m, (z r : ZMod n) = x := by
  simp [powerFinset_def]

/-- If the image finset `powerFinset n z` has full cardinality $m$, then the polynomial powers are
pairwise distinct modulo $n$. -/
theorem injective_of_card_powerFinset {n m : ℕ} {z : Fin m → ℕ}
    (hcard : (powerFinset n z).card = m) :
    Function.Injective (fun r : Fin m ↦ (z r : ZMod n)) := by
  have hinj :
      Set.InjOn (fun r : Fin m ↦ (z r : ZMod n)) (Finset.univ : Finset (Fin m)) := by
    rw [← Finset.card_image_iff]
    simpa [powerFinset_def] using hcard
  intro r₁ r₂ h
  exact hinj (Finset.mem_univ r₁) (Finset.mem_univ r₂) h

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := (j.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv j := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt])
  right_inv x := by simp

private lemma unitCircleRoot_pow_zmod_cast {n : ℕ} [NeZero n] (k : ℕ) :
    (unitCircleRoot n) ^ (k : ZMod n).val = (unitCircleRoot n) ^ k := by
  rw [ZMod.val_natCast, unitCircleRoot_pow_mod (NeZero.pos n)]

private lemma unitCircleRoot_pow_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    (unitCircleRoot n) ^ (a + b).val =
      (unitCircleRoot n) ^ a.val * (unitCircleRoot n) ^ b.val := by
  rw [← show ((a.val + b.val : ℕ) : ZMod n) = a + b by push_cast; simp,
    unitCircleRoot_pow_zmod_cast, pow_add]

private lemma unitCircleRoot_pow_zmod_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    (unitCircleRoot n) ^ (a * b).val = ((unitCircleRoot n) ^ a.val) ^ b.val := by
  rw [← show ((a.val * b.val : ℕ) : ZMod n) = a * b by push_cast; simp,
    unitCircleRoot_pow_zmod_cast, pow_mul]

private lemma star_unitCircleRoot_pow_val {n : ℕ} [NeZero n] (a : ZMod n) :
    star ((unitCircleRoot n) ^ a.val) = (unitCircleRoot n) ^ (-a).val := by
  have hmul : (unitCircleRoot n) ^ (-a).val * (unitCircleRoot n) ^ a.val = 1 := by
    rw [← unitCircleRoot_pow_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  have hstar : star ((unitCircleRoot n) ^ a.val) * (unitCircleRoot n) ^ a.val = 1 := by
    rw [star_unitCircleRoot_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (unitCircleRoot_ne_zero n))]
  exact mul_right_cancel₀ (pow_ne_zero _ (unitCircleRoot_ne_zero n)) (hstar.trans hmul.symm)

private lemma unitCircleRoot_pow_zmod_mul_star {n : ℕ} [NeZero n] (a b : ZMod n) :
    (unitCircleRoot n) ^ a.val * star ((unitCircleRoot n) ^ b.val) =
      (unitCircleRoot n) ^ (a - b).val := by
  rw [star_unitCircleRoot_pow_val, ← unitCircleRoot_pow_zmod_add, ← sub_eq_add_neg]

private lemma star_unitCircleRoot_pow_zmod_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    star ((unitCircleRoot n) ^ a.val) * (unitCircleRoot n) ^ b.val =
      (unitCircleRoot n) ^ (b - a).val := by
  rw [mul_comm, unitCircleRoot_pow_zmod_mul_star]

private lemma sum_fin_unitCircleRoot_pow_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    ∑ j : Fin n, ((unitCircleRoot n) ^ x.val) ^ j.val = if x = 0 then (n : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [ZMod.val_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, Fin.sum_univ_eq_sum_range]
    have hne : (unitCircleRoot n) ^ x.val ≠ 1 := fun h1 ↦ hx <| by
      have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt
        (((isPrimitiveRoot_unitCircleRoot (NeZero.pos n)).pow_eq_one_iff_dvd x.val).mp h1)
        x.val_lt
      rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
    rw [geom_sum_eq hne, pow_right_comm, unitCircleRoot_pow_self (NeZero.pos n),
      one_pow, sub_self, zero_div]

private lemma sum_fin_unitCircleRoot_pow_mul_star {n m : ℕ} [NeZero n] {z : Fin m → ℕ}
    (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) (r s : Fin m) :
    ∑ j : Fin n, ((unitCircleRoot n) ^ z r * star ((unitCircleRoot n) ^ z s)) ^ j.val =
      if r = s then (n : ℂ) else 0 := by
  rw [← unitCircleRoot_pow_zmod_cast (z r), ← unitCircleRoot_pow_zmod_cast (z s),
    unitCircleRoot_pow_zmod_mul_star, sum_fin_unitCircleRoot_pow_zmod]
  by_cases hrs : r = s <;> simp [hrs, sub_eq_zero, hz.eq_iff]

private lemma sum_zmod_unitCircleRoot_pow_mul {n : ℕ} [NeZero n] (x : ZMod n) :
    ∑ t : ZMod n, (unitCircleRoot n) ^ (x * t).val = if x = 0 then (n : ℂ) else 0 := by
  rw [← sum_fin_unitCircleRoot_pow_zmod x]
  symm
  refine Fintype.sum_equiv (finEquivZMod n) _ _ fun j ↦ ?_
  rw [unitCircleRoot_pow_zmod_mul]
  congr 2
  change j.val = (j.val : ZMod n).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]

private lemma sum_zmod_erase_zero_unitCircleRoot_pow_mul {n : ℕ} [NeZero n]
    {d : ZMod n} (hd : d ≠ 0) :
    ∑ t ∈ Finset.univ.erase (0 : ZMod n), (unitCircleRoot n) ^ (d * t).val = -1 := by
  have htot := sum_zmod_unitCircleRoot_pow_mul d
  rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)),
    mul_zero, ZMod.val_zero, pow_zero] at htot
  exact eq_neg_of_add_eq_zero_right htot

private lemma sum_zmod_erase_zero_star_unitCircleRoot_pow_mul {n : ℕ} [NeZero n]
    {d : ZMod n} (hd : d ≠ 0) :
    ∑ t ∈ Finset.univ.erase (0 : ZMod n), star ((unitCircleRoot n) ^ (d * t).val) = -1 := by
  have h := congrArg star (sum_zmod_erase_zero_unitCircleRoot_pow_mul hd)
  simpa [star_sum] using h

private lemma sum_zmod_unitCircleRoot_pow_mul_star {n : ℕ} [NeZero n] (g d : ZMod n) :
    ∑ t : ZMod n, (unitCircleRoot n) ^ (g * t).val *
        star ((unitCircleRoot n) ^ (d * t).val) = if g = d then (n : ℂ) else 0 := by
  simp_rw [unitCircleRoot_pow_zmod_mul_star, ← sub_mul, sum_zmod_unitCircleRoot_pow_mul,
    sub_eq_zero]

private lemma one_div_sqrt_mul_self (m : ℕ) :
    (1 / (Real.sqrt (m : ℝ) : ℂ)) * (1 / (Real.sqrt (m : ℝ) : ℂ)) =
      ((1 / (m : ℝ) : ℝ) : ℂ) := by
  rw [one_div_mul_one_div, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    Complex.ofReal_div, Complex.ofReal_one]

private lemma inner_frameCol_harmonicPolyFrame_eq {n m : ℕ} [NeZero n] {z : Fin m → ℕ}
    (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) (j₁ j₂ : Fin n) :
    ⟪Matrix.frameCol (harmonicPolyFrame n z) j₁,
        Matrix.frameCol (harmonicPolyFrame n z) j₂⟫_ℂ =
      ((1 / (m : ℝ) : ℝ) : ℂ) *
        ∑ x ∈ powerFinset n z,
          (unitCircleRoot n) ^ (x * ((j₂.val : ZMod n) - (j₁.val : ZMod n))).val := by
  have hsc : star (1 / (Real.sqrt (m : ℝ) : ℂ)) = 1 / (Real.sqrt (m : ℝ) : ℂ) := by simp
  have hcast (r : Fin m) (j : Fin n) :
      (unitCircleRoot n) ^ (z r * j.val) =
        (unitCircleRoot n) ^ ((z r : ZMod n) * (j.val : ZMod n)).val := by
    rw [← show ((z r * j.val : ℕ) : ZMod n) = (z r : ZMod n) * (j.val : ZMod n) by
          push_cast; rfl, unitCircleRoot_pow_zmod_cast]
  rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, harmonicPolyFrame_apply, star_mul', hsc]
  rw [Finset.sum_congr rfl fun r _ ↦ show
      (1 / (Real.sqrt (m : ℝ) : ℂ)) * star ((unitCircleRoot n) ^ (z r * j₁.val)) *
          ((1 / (Real.sqrt (m : ℝ) : ℂ)) * (unitCircleRoot n) ^ (z r * j₂.val)) =
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          (unitCircleRoot n) ^ ((z r : ZMod n) * ((j₂.val : ZMod n) - (j₁.val : ZMod n))).val by
      rw [mul_mul_mul_comm, one_div_sqrt_mul_self, hcast r j₁, hcast r j₂,
        star_unitCircleRoot_pow_zmod_mul, ← mul_sub],
    ← Finset.mul_sum, powerFinset_def, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hz h)]

private lemma norm_sq_sum_unitCircleRoot_pow_mul {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (t : ZMod n) :
    ((‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : ZMod n, (((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d).card : ℂ) *
        (unitCircleRoot n) ^ (d * t).val := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, unitCircleRoot_pow_zmod_mul_star, ← sub_mul]
  rw [← Finset.sum_product', ← Finset.sum_fiberwise (D ×ˢ D) (fun p ↦ p.1 - p.2)
    (fun p ↦ (unitCircleRoot n) ^ ((p.1 - p.2) * t).val)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
    Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_sub_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) :
    ((D ×ˢ D).filter fun p ↦ p.1 - p.2 = 0).card = D.card :=
  Finset.card_bij (fun p _ ↦ p.1)
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp₁ _ hp₂ h ↦ Prod.ext h ((sub_eq_zero.mp (Finset.mem_filter.mp hp₁).2).symm.trans
      (h.trans (sub_eq_zero.mp (Finset.mem_filter.mp hp₂).2))))
    (fun x hx ↦ ⟨(x, x),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩)

private lemma card_filter_sub_le {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G)
    (d : G) : ((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d).card ≤ D.card :=
  Finset.card_le_card_of_injOn Prod.fst
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    fun p₁ hp₁ _ hp₂ h ↦ Prod.ext h ((sub_right_inj (a := p₁.1)).mp
      ((Finset.mem_filter.mp hp₁).2.trans (h ▸ (Finset.mem_filter.mp hp₂).2.symm)))

/-! ### Unit-Norm, Tight-Frame, and Full-Frame Noise Amplification Properties -/

/-- Every harmonic polynomial code frame `harmonicPolyFrame n z` with $m > 0$ has unit-norm
columns. -/
theorem isUnitNorm_frameCol_harmonicPolyFrame (n : ℕ) {m : ℕ} (hm : 0 < m) (z : Fin m → ℕ) :
    FiniteFrame.IsUnitNorm (Matrix.frameCol (harmonicPolyFrame n z)) := by
  rw [FiniteFrame.isUnitNorm_iff]
  intro j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq : ‖Matrix.frameCol (harmonicPolyFrame n z) j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin m, ‖Matrix.frameCol (harmonicPolyFrame n z) j r‖ ^ 2 = 1 / (m : ℝ) := by
      intro r
      rw [Matrix.frameCol_apply, harmonicPolyFrame_apply, norm_mul, norm_pow, norm_unitCircleRoot,
        one_pow, mul_one, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hm_pos.le, one_div]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hm_pos.ne']
  have hnn : 0 ≤ ‖Matrix.frameCol (harmonicPolyFrame n z) j‖ := norm_nonneg _
  nlinarith

/-- The USPC frame `uspcFrame n m` with $m > 0$ has unit-norm columns. -/
theorem isUnitNorm_frameCol_uspcFrame (n : ℕ) {m : ℕ} (hm : 0 < m) :
    FiniteFrame.IsUnitNorm (Matrix.frameCol (uspcFrame n m)) := by
  rw [← harmonicPolyFrame_consecutivePowers]
  exact isUnitNorm_frameCol_harmonicPolyFrame n hm (consecutivePowers m)

/-- Column-normalizing the polynomial code frame evaluated at the uniform unit-circle sample points
`uspcSample n` with $m > 0$ yields the harmonic polynomial code frame `harmonicPolyFrame n z`. -/
theorem normalizeFrameColumns_polyCodeFrame_uspcSample {n m : ℕ} (hm : 0 < m) (z : Fin m → ℕ) :
    normalizeFrameColumns (polyCodeFrame (uspcSample n) z) = harmonicPolyFrame n z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnorm : ∀ j : Fin n,
      ‖Matrix.frameCol (polyCodeFrame (uspcSample n) z) j‖ = Real.sqrt (m : ℝ) := by
    intro j
    have hsq : ‖Matrix.frameCol (polyCodeFrame (uspcSample n) z) j‖ ^ 2 = (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ r : Fin m,
          ‖Matrix.frameCol (polyCodeFrame (uspcSample n) z) j r‖ ^ 2 = 1 := fun r ↦ by
        rw [Matrix.frameCol_apply, polyCodeFrame_apply, norm_pow, norm_uspcSample, one_pow, one_pow]
      simp_rw [hterm]
      simp
    exact ((Real.sqrt_eq_iff_eq_sq hm_pos.le (norm_nonneg _)).mpr hsq.symm).symm
  ext r j
  rw [normalizeFrameColumns_apply, hnorm j, polyCodeFrame_apply, harmonicPolyFrame_apply,
    uspcSample_def, ← pow_mul, mul_comm (j : ℕ) (z r), div_eq_inv_mul, one_div]
  simp

/-- Column-normalizing the consecutive-power polynomial code frame evaluated at `uspcSample n` with
$m > 0$ yields the unit-norm USPC frame `uspcFrame n m`. -/
theorem normalizeFrameColumns_polyCodeFrame_uspcSample_consecutivePowers {n m : ℕ} (hm : 0 < m) :
    normalizeFrameColumns (polyCodeFrame (uspcSample n) (consecutivePowers m)) = uspcFrame n m := by
  rw [normalizeFrameColumns_polyCodeFrame_uspcSample hm, harmonicPolyFrame_consecutivePowers]

/-- When the polynomial powers $z_0, \dots, z_{m-1}$ are distinct modulo $n$ (with $n, m > 0$),
the rows of `harmonicPolyFrame n z` are mutually orthogonal with squared norm $n / m$, so the
frame operator satisfies $F F^H = (n / m) I_m$. -/
theorem harmonicPolyFrame_mul_conjTranspose {n m : ℕ} (hn : 0 < n)
    {z : Fin m → ℕ} (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) :
    harmonicPolyFrame n z * (harmonicPolyFrame n z).conjTranspose =
      (((n : ℝ) / (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsc : star (1 / (Real.sqrt (m : ℝ) : ℂ)) = 1 / (Real.sqrt (m : ℝ) : ℂ) := by simp
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, harmonicPolyFrame_apply, star_mul',
    hsc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ show
      (1 / (Real.sqrt (m : ℝ) : ℂ)) * (unitCircleRoot n) ^ (z r * j.val) *
          ((1 / (Real.sqrt (m : ℝ) : ℂ)) * star ((unitCircleRoot n) ^ (z s * j.val))) =
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          ((unitCircleRoot n) ^ z r * star ((unitCircleRoot n) ^ z s)) ^ j.val by
      rw [mul_mul_mul_comm, one_div_sqrt_mul_self, pow_mul, pow_mul, star_pow, ← mul_pow],
    ← Finset.mul_sum, sum_fin_unitCircleRoot_pow_mul_star hz r s]
  by_cases hrs : r = s
  · subst hrs; simp [div_eq_inv_mul, mul_comm]
  · simp [hrs]

/-- When the polynomial powers are distinct modulo $n$ (with $n, m > 0$), `harmonicPolyFrame n z`
is a tight frame matrix with tight frame bound $n / m$. -/
theorem isTightFrameMatrix_harmonicPolyFrame {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {z : Fin m → ℕ} (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) :
    Matrix.IsTightFrameMatrix (harmonicPolyFrame n z) ((n : ℝ) / (m : ℝ)) :=
  Matrix.isTightFrameMatrix_iff.mpr
    ⟨div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm),
      harmonicPolyFrame_mul_conjTranspose hn hz⟩

/-- When the polynomial powers are distinct modulo $n$ (with $n, m > 0$), the column family of
`harmonicPolyFrame n z` is a `FiniteFrame.IsTight` frame with tight frame bound $n / m$. -/
theorem isTight_frameCol_harmonicPolyFrame {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {z : Fin m → ℕ} (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) :
    FiniteFrame.IsTight ℂ ((n : ℝ) / (m : ℝ)) (Matrix.frameCol (harmonicPolyFrame n z)) :=
  isTight_frameCol_iff_isTightFrameMatrix.mpr (isTightFrameMatrix_harmonicPolyFrame hn hm hz)

/-- For $0 < m \le n$, the USPC frame `uspcFrame n m` is a tight frame matrix with tight frame
bound $n / m$. -/
theorem isTightFrameMatrix_uspcFrame {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Matrix.IsTightFrameMatrix (uspcFrame n m) ((n : ℝ) / (m : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have : NeZero n := ⟨hn.ne'⟩
  rw [← harmonicPolyFrame_consecutivePowers]
  refine isTightFrameMatrix_harmonicPolyFrame hn hm ?_
  intro r₁ r₂ h
  have hval := congrArg ZMod.val h
  simp only [consecutivePowers_apply, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le r₁.isLt hmn),
    Nat.mod_eq_of_lt (lt_of_lt_of_le r₂.isLt hmn)] at hval
  exact Fin.ext hval

/-- When the polynomial powers are distinct modulo $n$ (with $n, m > 0$), the full-frame noise
amplification of `harmonicPolyFrame n z` equals the frame aspect ratio $\gamma = m / n$. -/
theorem noiseAmplification_harmonicPolyFrame {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {z : Fin m → ℕ} (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) :
    noiseAmplification (harmonicPolyFrame n z) = frameAspectRatio m n := by
  have hc : (n : ℝ) / (m : ℝ) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)).ne'
  rw [noiseAmplification_of_mul_conjTranspose_eq_smul_one (harmonicPolyFrame n z) hm hc
    (harmonicPolyFrame_mul_conjTranspose hn hz), inv_div, frameAspectRatio_def]

/-! ### Difference-Set Harmonic Polynomial Codes Are Equiangular Tight Frames -/

/-- A harmonic polynomial code with uniform unit-circle sample points and polynomial powers forming
an $(n, m, \lambda)$ difference set in `ZMod n` is an equiangular tight frame with tight frame
bound $n / m$, unit-norm columns, and coherence $\sqrt{m - \lambda} / m$. -/
theorem isETF_harmonicPolyFrame_of_isDifferenceSet
    {n m lam : ℕ} [NeZero n] (hm : 0 < m) {z : Fin m → ℕ}
    (hDS : (powerFinset n z).IsDifferenceSet n m lam) :
    Matrix.IsETF (harmonicPolyFrame n z) ((n : ℝ) / (m : ℝ)) 1
      (Real.sqrt ((m : ℝ) - (lam : ℝ)) / (m : ℝ)) := by
  have hn : 0 < n := NeZero.pos n
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard : (powerFinset n z).card = m := hDS.card
  have hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n)) :=
    injective_of_card_powerFinset hcard
  rw [Matrix.isETF_iff, Matrix.isEquiangular_iff]
  refine ⟨isTightFrameMatrix_harmonicPolyFrame hn hm hz, zero_lt_one,
    div_nonneg (Real.sqrt_nonneg _) hm_pos.le, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
  · rw [FiniteFrame.isUnitNorm_iff.mp (isUnitNorm_frameCol_harmonicPolyFrame n hm z) j, one_pow]
  · set t : ZMod n := (j₂.val : ZMod n) - (j₁.val : ZMod n)
    have ht : t ≠ 0 := fun h ↦ hne ((finEquivZMod n).injective (sub_eq_zero.mp h).symm)
    have hsq :
        ((‖∑ x ∈ powerFinset n z, (unitCircleRoot n) ^ (x * t).val‖ ^ 2 : ℝ) : ℂ) =
          (((m : ℝ) - (lam : ℝ) : ℝ) : ℂ) := by
      rw [norm_sq_sum_unitCircleRoot_pow_mul,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)),
        card_filter_sub_zero, hcard, zero_mul, ZMod.val_zero, pow_zero, mul_one]
      have hconst : ∀ d ∈ Finset.univ.erase (0 : ZMod n),
          ((((powerFinset n z ×ˢ powerFinset n z).filter fun p ↦ p.1 - p.2 = d).card : ℂ) *
            (unitCircleRoot n) ^ (d * t).val) =
          (lam : ℂ) * (unitCircleRoot n) ^ (t * d).val := fun d hd ↦ by
        rw [hDS.card_filter_sub_eq (Finset.mem_erase.mp hd).1, mul_comm d t]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
        sum_zmod_erase_zero_unitCircleRoot_pow_mul ht]
      push_cast
      ring
    have hnorm :
        ‖∑ x ∈ powerFinset n z, (unitCircleRoot n) ^ (x * t).val‖ =
          Real.sqrt ((m : ℝ) - (lam : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.ofReal_inj.mp hsq]
    rw [inner_frameCol_harmonicPolyFrame_eq hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr hm_pos.le), hnorm, one_div_mul_eq_div]

/-- Welch-bound form of the difference-set harmonic polynomial code ETF theorem: when the
polynomial powers $z$ form an $(n, m, \lambda)$ difference set in `ZMod n` with $m > 0$ and
$n > 1$, `harmonicPolyFrame n z` is a unit-norm ETF with tight frame bound $\gamma^{-1}$ and
coherence equal to the Welch bound `FiniteFrame.welchBound n m`. -/
theorem isETF_harmonicPolyFrame_welch_of_isDifferenceSet
    {n m lam : ℕ} [NeZero n] (hm : 0 < m) (hn : 1 < n) {z : Fin m → ℕ}
    (hDS : (powerFinset n z).IsDifferenceSet n m lam) :
    Matrix.IsETF (harmonicPolyFrame n z) (frameAspectRatio m n)⁻¹ 1
      (FiniteFrame.welchBound n m) := by
  have hETF := isETF_harmonicPolyFrame_of_isDifferenceSet hm hDS
  have hwelch := matrix_isETF_welchBound_of_isETF hm hn hETF
  have ha : (n : ℝ) / (m : ℝ) = (frameAspectRatio m n)⁻¹ := by
    rw [frameAspectRatio_def, inv_div]
  rwa [ha, hwelch] at hETF

/-- Column-family form of the difference-set harmonic polynomial code ETF theorem: when the
polynomial powers $z$ form an $(n, m, \lambda)$ difference set in `ZMod n` with $m > 0$, the
columns of `harmonicPolyFrame n z` form a `FiniteFrame.IsETF`. -/
theorem finiteFrame_isETF_harmonicPolyFrame_of_isDifferenceSet
    {n m lam : ℕ} [NeZero n] (hm : 0 < m) {z : Fin m → ℕ}
    (hDS : (powerFinset n z).IsDifferenceSet n m lam) :
    FiniteFrame.IsETF ℂ (Matrix.frameCol (harmonicPolyFrame n z)) :=
  finiteFrame_isETF_of_matrix_isETF (isETF_harmonicPolyFrame_of_isDifferenceSet hm hDS)

/-- Converse of the difference-set harmonic polynomial code ETF theorem: for $m > 0$, $n > 1$, and
powers $z$ pairwise distinct modulo $n$, if `harmonicPolyFrame n z` is a unit-norm ETF then its
power set `powerFinset n z` is an $(n, m, \lambda)$ difference set in `ZMod n` for some
$\lambda \le m$. -/
theorem isDifferenceSet_of_isETF_harmonicPolyFrame
    {n m : ℕ} [NeZero n] (hm : 0 < m) (hn : 1 < n) {z : Fin m → ℕ}
    (hz : Function.Injective (fun r : Fin m ↦ (z r : ZMod n))) {A c : ℝ}
    (hETF : Matrix.IsETF (harmonicPolyFrame n z) A 1 c) :
    ∃ lam ≤ m, (powerFinset n z).IsDifferenceSet n m lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set D : Finset (ZMod n) := powerFinset n z
  have hcard : D.card = m := by
    rw [show D = powerFinset n z from rfl, powerFinset_def, Finset.card_image_of_injective _ hz,
      Finset.card_univ, Fintype.card_fin]
  have hS0 :
      ((‖∑ x ∈ D, (unitCircleRoot n) ^ (x * (0 : ZMod n)).val‖ ^ 2 : ℝ) : ℂ) =
        ((m : ℝ) ^ 2 : ℂ) := by simp [hcard, ZMod.val_zero]
  have hSt {t : ZMod n} (ht : t ≠ 0) :
      ((‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖ ^ 2 : ℝ) : ℂ) =
        ((((m : ℝ) * c : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hdiff : (((finEquivZMod n).symm t).val : ZMod n) -
        (((finEquivZMod n).symm 0).val : ZMod n) = t := by
      change finEquivZMod n ((finEquivZMod n).symm t) -
        finEquivZMod n ((finEquivZMod n).symm 0) = t
      simp
    have hinner := hETF.isEquiangular.norm_inner_frameCol_of_ne
      ((finEquivZMod n).symm.injective.ne ht.symm)
    rw [inner_frameCol_harmonicPolyFrame_eq hz, hdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr hm_pos.le)] at hinner
    have hnorm : ‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖ = (m : ℝ) * c := by
      calc ‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖
          = (m : ℝ) * (1 / (m : ℝ) * ‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖) := by
            rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]
        _ = (m : ℝ) * c := congrArg ((m : ℝ) * ·) hinner
    rw [hnorm]
  have hinv {d : ZMod n} (hd : d ≠ 0) :
      (n : ℝ) * (((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d).card : ℝ) =
        (m : ℝ) ^ 2 - ((m : ℝ) * c) ^ 2 := by
    have hfourier :
        ∑ t : ZMod n,
            ((‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖ ^ 2 : ℝ) : ℂ) *
              star ((unitCircleRoot n) ^ (d * t).val) =
          (n : ℂ) * (((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d).card : ℂ) := by
      simp_rw [norm_sq_sum_unitCircleRoot_pow_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_zmod_unitCircleRoot_pow_mul_star]
      rw [Finset.sum_eq_single d (fun _ _ h ↦ by simp [h]) (by simp)]
      simp [mul_comm]
    have heval :
        ∑ t : ZMod n,
            ((‖∑ x ∈ D, (unitCircleRoot n) ^ (x * t).val‖ ^ 2 : ℝ) : ℂ) *
              star ((unitCircleRoot n) ^ (d * t).val) =
          (((m : ℝ) ^ 2 - ((m : ℝ) * c) ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), hS0, mul_zero,
        ZMod.val_zero, pow_zero, star_one, mul_one,
        Finset.sum_congr rfl fun t ht ↦ by rw [hSt (Finset.mem_erase.mp ht).1],
        ← Finset.mul_sum, sum_zmod_erase_zero_star_unitCircleRoot_pow_mul hd]
      push_cast; ring
    exact Complex.ofReal_inj.mp (by simpa using hfourier.symm.trans heval)
  obtain ⟨d₀, hd₀⟩ := Fintype.exists_ne_of_one_lt_card (by simpa [ZMod.card] using hn) (0 : ZMod n)
  refine ⟨((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d₀).card, hcard ▸ card_filter_sub_le D d₀, ?_⟩
  refine Finset.isDifferenceSet_iff.mpr ⟨ZMod.card n, hcard, fun d hd ↦ ?_⟩
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    ((hinv hd).trans (hinv hd₀).symm)

/-! ### Concrete Non-Consecutive Difference-Set ETFs and Negative USPC Witness -/

/-- The non-consecutive polynomial power sequence $z = (1, 2, 4)$ forming the $(7, 3, 1)$ Fano
difference set in `ZMod 7`. -/
def fanoDifferenceSetPowers : Fin 3 → ℕ :=
  ![1, 2, 4]

/-- Definitional equation for `fanoDifferenceSetPowers`. -/
theorem fanoDifferenceSetPowers_def :
    fanoDifferenceSetPowers = ![1, 2, 4] := by rfl

/-- The power finset of `fanoDifferenceSetPowers` in `ZMod 7` coincides with
`Finset.paleySevenDiffSet`. -/
theorem powerFinset_fanoDifferenceSetPowers :
    powerFinset 7 fanoDifferenceSetPowers = Finset.paleySevenDiffSet := by
  rw [powerFinset_def, fanoDifferenceSetPowers_def, Finset.paleySevenDiffSet_def]
  decide

/-- The image of `fanoDifferenceSetPowers` in `ZMod 7` is a $(7, 3, 1)$ difference set. -/
theorem isDifferenceSet_fanoDifferenceSetPowers :
    (powerFinset 7 fanoDifferenceSetPowers).IsDifferenceSet 7 3 1 := by
  rw [powerFinset_fanoDifferenceSetPowers]
  exact Finset.isDifferenceSet_paleySevenDiffSet

/-- The $3 \times 7$ harmonic polynomial code frame with non-consecutive Fano difference-set
powers $(1, 2, 4)$ is a unit-norm ETF with tight frame bound $7 / 3$ and coherence
$\sqrt{2} / 3$. -/
theorem isETF_harmonicPolyFrame_fano :
    Matrix.IsETF (harmonicPolyFrame 7 fanoDifferenceSetPowers) (7 / 3) 1 (Real.sqrt 2 / 3) := by
  have h := isETF_harmonicPolyFrame_of_isDifferenceSet (by decide : 0 < 3)
    isDifferenceSet_fanoDifferenceSetPowers
  have h1 : ((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 7 / 3 := by norm_num
  have h2 : Real.sqrt (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = Real.sqrt 2 / 3 := by
    norm_num
  rwa [h1, h2] at h

/-- Column-family ETF certificate for the $3 \times 7$ Fano difference-set harmonic polynomial
code frame. -/
theorem finiteFrame_isETF_harmonicPolyFrame_fano :
    FiniteFrame.IsETF ℂ (Matrix.frameCol (harmonicPolyFrame 7 fanoDifferenceSetPowers)) :=
  finiteFrame_isETF_of_matrix_isETF isETF_harmonicPolyFrame_fano

private lemma powerFinset_shiftPowersMod_mod (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) :
    powerFinset n (shiftPowersMod n z d) = powerFinset n (shiftPowersMod n z (d % n)) := by
  ext x
  simp only [mem_powerFinset_iff, shiftPowersMod_apply, Nat.add_mod_mod]

/-- Non-consecutiveness certificate: the $(7, 3, 1)$ Fano difference-set powers $(1, 2, 4)$ do not
coincide with any cyclic shift modulo $7$ of the consecutive powers $(0, 1, 2)$. -/
theorem not_shiftPowersMod_consecutivePowers_fano (d : ℕ) :
    powerFinset 7 fanoDifferenceSetPowers ≠
      powerFinset 7 (shiftPowersMod 7 (consecutivePowers 3) d) := by
  rw [powerFinset_shiftPowersMod_mod]
  have hlt : d % 7 < 7 := Nat.mod_lt d (by decide)
  generalize d % 7 = k at hlt
  have hfin : ∀ r : Fin 7,
      powerFinset 7 fanoDifferenceSetPowers ≠
        powerFinset 7 (shiftPowersMod 7 (consecutivePowers 3) r.val) := by
    simp only [powerFinset_def, fanoDifferenceSetPowers_def, shiftPowersMod_def,
      consecutivePowers_def]
    decide
  exact hfin ⟨k, hlt⟩

/-- The non-consecutive polynomial power sequence $z = (0, 1, 3, 9)$ forming a $(13, 4, 1)$ Singer
difference set in `ZMod 13`. -/
def singerDifferenceSetPowers13 : Fin 4 → ℕ :=
  ![0, 1, 3, 9]

/-- Definitional equation for `singerDifferenceSetPowers13`. -/
theorem singerDifferenceSetPowers13_def :
    singerDifferenceSetPowers13 = ![0, 1, 3, 9] := by rfl

/-- The image of `singerDifferenceSetPowers13` in `ZMod 13` is a $(13, 4, 1)$ difference set. -/
theorem isDifferenceSet_singerDifferenceSetPowers13 :
    (powerFinset 13 singerDifferenceSetPowers13).IsDifferenceSet 13 4 1 := by
  rw [Finset.isDifferenceSet_iff, powerFinset_def, singerDifferenceSetPowers13_def]
  decide

/-- The $4 \times 13$ harmonic polynomial code frame with non-consecutive Singer difference-set
powers $(0, 1, 3, 9)$ is a unit-norm ETF with tight frame bound $13 / 4$ and coherence
$\sqrt{3} / 4$. -/
theorem isETF_harmonicPolyFrame_singer13 :
    Matrix.IsETF (harmonicPolyFrame 13 singerDifferenceSetPowers13)
      (13 / 4) 1 (Real.sqrt 3 / 4) := by
  have h := isETF_harmonicPolyFrame_of_isDifferenceSet (by decide : 0 < 4)
    isDifferenceSet_singerDifferenceSetPowers13
  have h1 : ((13 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 13 / 4 := by norm_num
  have h2 : Real.sqrt (((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ) = Real.sqrt 3 / 4 := by
    norm_num
  rwa [h1, h2] at h

/-- Non-consecutiveness certificate: the $(13, 4, 1)$ Singer difference-set powers $(0, 1, 3, 9)$
do not coincide with any cyclic shift modulo $13$ of the consecutive powers $(0, 1, 2, 3)$. -/
theorem not_shiftPowersMod_consecutivePowers_singer13 (d : ℕ) :
    powerFinset 13 singerDifferenceSetPowers13 ≠
      powerFinset 13 (shiftPowersMod 13 (consecutivePowers 4) d) := by
  rw [powerFinset_shiftPowersMod_mod]
  have hlt : d % 13 < 13 := Nat.mod_lt d (by decide)
  generalize d % 13 = k at hlt
  have hfin : ∀ r : Fin 13,
      powerFinset 13 singerDifferenceSetPowers13 ≠
        powerFinset 13 (shiftPowersMod 13 (consecutivePowers 4) r.val) := by
    simp only [powerFinset_def, singerDifferenceSetPowers13_def, shiftPowersMod_def,
      consecutivePowers_def]
    decide
  exact hfin ⟨k, hlt⟩

/-- Negative witness: the consecutive-power USPC frame `uspcFrame 7 3` is not an equiangular tight
frame for any tight frame bound $A$ and coherence $c$, because $\{0, 1, 2\} \subseteq
\mathrm{ZMod}\, 7$ is not a difference set. -/
theorem not_isETF_uspcFrame_seven_three (A c : ℝ) :
    ¬ Matrix.IsETF (uspcFrame 7 3) A 1 c := by
  intro hETF
  rw [← harmonicPolyFrame_consecutivePowers] at hETF
  have hz : Function.Injective (fun r : Fin 3 ↦ (consecutivePowers 3 r : ZMod 7)) := by
    rw [consecutivePowers_def]
    decide
  obtain ⟨lam, -, hDS⟩ :=
    isDifferenceSet_of_isETF_harmonicPolyFrame (by decide : 0 < 3) (by decide : 1 < 7) hz hETF
  have hrel := hDS.mul_sub_one_eq
  have hlam : lam = 1 := by omega
  subst hlam
  have hset : powerFinset 7 (consecutivePowers 3) = ({0, 1, 2} : Finset (ZMod 7)) := by
    rw [powerFinset_def, consecutivePowers_def]
    decide
  rw [hset] at hDS
  exact Finset.not_isDifferenceSet_zero_one_two_zmod_seven hDS

end Papers.arxiv_2102_03759
