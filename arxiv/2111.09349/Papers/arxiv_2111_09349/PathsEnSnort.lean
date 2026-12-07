module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svenja Huntemann, Lexi A. Nash, "The
   Polynomial Profile of Distance Games on Paths and Cycles", arXiv:2111.09349,
   https://arxiv.org/abs/2111.09349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09349.GraphDist

/-!
# EnSnort(k) on Paths

Polynomial profiles, initial tables, formal disproofs of the literal formulas, and the repaired
generating function for `EnSnort(k)` played on path graphs `P_n`, following Section 3.2 of
*The Polynomial Profile of Distance Games on Paths and Cycles* (Svenja Huntemann and Lexi A. Nash,
`arXiv:2111.09349v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Power-Series Coefficient Helpers -/

section Helpers

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  split_ifs with h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, add_comm k d, PowerSeries.coeff_X_pow_mul, Nat.add_sub_cancel]
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h' ↦ by omega, zero_mul]

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (c : R) (k n : ℕ)
    (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul {R : Type*} [CommRing R] (c : R) (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + 1) (PowerSeries.C c * PowerSeries.X * f) =
      c * PowerSeries.coeff n f := by
  simpa using coeff_C_mul_X_pow_mul c 1 (n + 1) f

private lemma coeff_sub_X_mul_succ {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
  rw [sub_mul, one_mul, map_sub]
  simp

private lemma coeff_zero_sub_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X) * f) = PowerSeries.coeff 0 f := by
  simp

private lemma coeff_mul_succ_sum {R : Type*} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]

private lemma invOfUnit_one_eq {R : Type*} [CommRing R] :
    PowerSeries.invOfUnit (1 : PowerSeries R) 1 = 1 := by
  have h := PowerSeries.mul_invOfUnit (1 : PowerSeries R) 1 (by simp)
  simpa using h

private lemma constantCoeff_invOfUnit_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff (PowerSeries.invOfUnit f 1) = 1 := by
  have hm := congrArg PowerSeries.constantCoeff (PowerSeries.invOfUnit_mul f 1 (by simp [hf]))
  rw [map_mul, hf, mul_one, map_one] at hm
  exact hm

private lemma constantCoeff_one_sub_sum_C_mul_X_pow {R : Type*} [CommRing R] (k : ℕ) (c : R) :
    PowerSeries.constantCoeff
      (1 - ∑ i ∈ Finset.Icc 1 k, PowerSeries.C c * PowerSeries.X ^ i) = 1 := by
  rw [map_sub, map_one, map_sum, Finset.sum_eq_zero fun i hi ↦ ?_, sub_zero]
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]

end Helpers

/-! ### 2. EnSnort(k) on Paths (Section 3.2) -/

section PathsEnSnort

private lemma isLegalColoring_enSnort_path_cons_none (k n : ℕ) (g : Fin n → Option Player) :
    IsLegalColoring (enSnortGame k) (SimpleGraph.pathGraph (n + 1)) (Fin.cons none g) ↔
      IsLegalColoring (enSnortGame k) (SimpleGraph.pathGraph n) g := by
  simp only [isLegalColoring_enSnort_path_iff]
  refine ⟨fun h i j hij hle p q hi hj ↦
      h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (by simp only [Fin.val_succ]; omega)
        p q hi hj,
    fun h i j hij hle p q hi hj ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp at hi
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (Fin.not_lt_zero _)
    · exact h i' j' (Fin.succ_lt_succ_iff.mp hij)
        (by simp only [Fin.val_succ] at hle; omega) p q hi hj

private lemma sum_monoColorings {p : Player} :
    ∀ n : ℕ,
      (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option Player ↦ ∀ i, f i = none ∨ f i = some p),
        coloringWeight f) = (1 + colorWeight (some p)) ^ n
  | 0 => by
    have hs : Finset.univ.filter
        (fun f : Fin 0 → Option Player ↦ ∀ i, f i = none ∨ f i = some p) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ Fin.elim0 i⟩
    rw [hs, Finset.univ_unique, Finset.sum_singleton, coloringWeight_def, Fin.prod_univ_zero,
      pow_zero]
  | n + 1 => by
    classical
    let S := Finset.univ.filter
      (fun f : Fin (n + 1) → Option Player ↦ ∀ i, f i = none ∨ f i = some p)
    let T := Finset.univ.filter
      (fun g : Fin n → Option Player ↦ ∀ i, g i = none ∨ g i = some p)
    have hnone : ∑ f ∈ S.filter (fun f ↦ f 0 = none), coloringWeight f =
        colorWeight none * ∑ g ∈ T, coloringWeight g := by
      refine sum_filter_finCons_coloringWeight S T none fun g ↦ ?_
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i ↦ h i.succ, fun h i ↦ Fin.cases (Or.inl rfl) (fun j ↦ h j) i⟩
    have hp : ∑ f ∈ S.filter (fun f ↦ f 0 = some p), coloringWeight f =
        colorWeight (some p) * ∑ g ∈ T, coloringWeight g := by
      refine sum_filter_finCons_coloringWeight S T (some p) fun g ↦ ?_
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i ↦ h i.succ, fun h i ↦ Fin.cases (Or.inr rfl) (fun j ↦ h j) i⟩
    have hother : ∀ q : Player, q ≠ p → S.filter (fun f ↦ f 0 = some q) = ∅ := by
      intro q hqp
      rw [Finset.filter_eq_empty_iff]
      intro f hf hq
      rcases (Finset.mem_filter.mp hf).2 0 with h0 | h0
      · simp_all
      · exact hqp (Option.some.inj (hq.symm.trans h0))
    rw [sum_colorings_split_vertex S 0]
    cases p
    · rw [hnone, hp, hother .right (by decide), Finset.sum_empty, add_zero, colorWeight_none,
        one_mul, ← one_add_mul, sum_monoColorings n, pow_succ']
    · rw [hnone, hother .left (by decide), hp, Finset.sum_empty, add_zero, colorWeight_none,
        one_mul, ← one_add_mul, sum_monoColorings n, pow_succ']

/-- For `n ≤ k + 1`, every legal `EnSnort(k)` position on `P_n` is monochromatic (or empty), so
`P_{EnSnort(k), P_n}(x, y) = (1 + x)^n + (1 + y)^n - 1`. -/
theorem enSnort_path_profile_le {k n : ℕ} (hn : n ≤ k + 1) :
    polynomialProfile (enSnortGame k) (SimpleGraph.pathGraph n) =
      (1 + varX) ^ n + (1 + varY) ^ n - 1 := by
  classical
  let sL := Finset.univ.filter
    (fun f : Fin n → Option Player ↦ ∀ i, f i = none ∨ f i = some .left)
  let sR := Finset.univ.filter
    (fun f : Fin n → Option Player ↦ ∀ i, f i = none ∨ f i = some .right)
  have hleg : legalColorings (enSnortGame k) (SimpleGraph.pathGraph n) = sL ∪ sR := by
    ext f
    simp only [mem_legalColorings, isLegalColoring_enSnort_path_iff, Finset.mem_union, sL, sR,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun h i j _ _ p q hi hj ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot
      have hiR : f i = some .right := by cases hx : f i with
        | none => exact absurd hx hi.1 | some p => cases p with
          | left => exact absurd hx hi.2 | right => rfl
      have hjL : f j = some .left := by cases hx : f j with
        | none => exact absurd hx hj.1 | some p => cases p with
          | left => rfl | right => exact absurd hx hj.2
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd (h i j hij (by omega) .right .left hiR hjL) (by decide)
      · rw [hiR] at hjL; simp at hjL
      · exact absurd (h j i hji (by omega) .left .right hjL hiR) (by decide)
    · rcases h with h | h
      · rcases h i with hi0 | hiL <;> rcases h j with hj0 | hjL <;> simp_all
      · rcases h i with hi0 | hiR <;> rcases h j with hj0 | hjR <;> simp_all
  have hinter : sL ∩ sR = {fun _ ↦ none} := by
    ext f
    simp only [Finset.mem_inter, sL, sR, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun ⟨hL, hR⟩ ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
    rcases hL i with h0 | h1 <;> rcases hR i with h2 | h3
    · exact h0
    · exact h0
    · exact h2
    · rw [h1] at h3; simp at h3
  have hsum := Finset.sum_union_inter (s₁ := sL) (s₂ := sR) (f := coloringWeight)
  rw [← hleg, ← polynomialProfile_eq_sum_coloringWeight, hinter, Finset.sum_singleton,
    coloringWeight_const_none, sum_monoColorings, sum_monoColorings, colorWeight_left,
    colorWeight_right] at hsum
  exact eq_sub_of_add_eq hsum

/-- For `n ≤ k + 1`, `P_{EnSnort(k), P_n}(x) = 2 * (1 + x)^n - 1`. -/
theorem enSnort_path_univariate_le {k n : ℕ} (hn : n ≤ k + 1) :
    univariateProfile (enSnortGame k) (SimpleGraph.pathGraph n) =
      2 * (1 + Polynomial.X) ^ n - 1 := by
  rw [univariateProfile_eq_map, enSnort_path_profile_le hn]
  simp only [map_sub, map_add, map_one, map_pow, bivariateToUnivariate_varX,
    bivariateToUnivariate_varY]
  ring

/-- For `n ≤ k + 1`, `P_{EnSnort(k), P_n}(1) = 2 ^ (n + 1) - 1`. -/
theorem enSnort_path_total_le {k n : ℕ} (hn : n ≤ k + 1) :
    totalPositions (enSnortGame k) (SimpleGraph.pathGraph n) = 2 ^ (n + 1) - 1 := by
  have hz : (totalPositions (enSnortGame k) (SimpleGraph.pathGraph n) : ℤ) =
      ((2 ^ (n + 1) - 1 : ℕ) : ℤ) := by
    rw [totalPositions_eq_eval_one, enSnort_path_univariate_le hn]
    simp [pow_succ']
  exact Int.ofNat.inj hz

/-- Table `Tab:initialEnsnort`, row `n = 0`: bivariate profile. -/
theorem enSnort2_path_0_profile :
    polynomialProfile (enSnortGame 2) (SimpleGraph.pathGraph 0) = 1 := by simp

/-- Table `Tab:initialEnsnort`, row `n = 0`: univariate profile. -/
theorem enSnort2_path_0_univariate :
    univariateProfile (enSnortGame 2) (SimpleGraph.pathGraph 0) = 1 := by
  rw [enSnort_path_univariate_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 0`: total positions. -/
theorem enSnort2_path_0_total :
    totalPositions (enSnortGame 2) (SimpleGraph.pathGraph 0) = 1 := by simp

/-- Table `Tab:initialEnsnort`, row `n = 1`: bivariate profile. -/
theorem enSnort2_path_1_profile :
    polynomialProfile (enSnortGame 2) (SimpleGraph.pathGraph 1) = 1 + varX + varY := by simp

/-- Table `Tab:initialEnsnort`, row `n = 1`: univariate profile. -/
theorem enSnort2_path_1_univariate :
    univariateProfile (enSnortGame 2) (SimpleGraph.pathGraph 1) = 1 + 2 * Polynomial.X := by
  rw [enSnort_path_univariate_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 1`: total positions. -/
theorem enSnort2_path_1_total :
    totalPositions (enSnortGame 2) (SimpleGraph.pathGraph 1) = 3 := by simp

/-- Table `Tab:initialEnsnort`, row `n = 2`: bivariate profile. -/
theorem enSnort2_path_2_profile :
    polynomialProfile (enSnortGame 2) (SimpleGraph.pathGraph 2) =
      1 + 2 * varX + 2 * varY + varX ^ 2 + varY ^ 2 := by
  rw [enSnort_path_profile_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 2`: univariate profile. -/
theorem enSnort2_path_2_univariate :
    univariateProfile (enSnortGame 2) (SimpleGraph.pathGraph 2) =
      1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [enSnort_path_univariate_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 2`: total positions. -/
theorem enSnort2_path_2_total :
    totalPositions (enSnortGame 2) (SimpleGraph.pathGraph 2) = 7 := by
  rw [enSnort_path_total_le (by decide)]; decide

/-- Table `Tab:initialEnsnort`, row `n = 3`: bivariate profile. -/
theorem enSnort2_path_3_profile :
    polynomialProfile (enSnortGame 2) (SimpleGraph.pathGraph 3) =
      1 + 3 * varX + 3 * varY + 3 * varX ^ 2 + 3 * varY ^ 2 + varX ^ 3 + varY ^ 3 := by
  rw [enSnort_path_profile_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 3`: univariate profile. -/
theorem enSnort2_path_3_univariate :
    univariateProfile (enSnortGame 2) (SimpleGraph.pathGraph 3) =
      1 + 6 * Polynomial.X + 6 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  rw [enSnort_path_univariate_le (by decide)]; ring

/-- Table `Tab:initialEnsnort`, row `n = 3`: total positions. -/
theorem enSnort2_path_3_total :
    totalPositions (enSnortGame 2) (SimpleGraph.pathGraph 3) = 15 := by
  rw [enSnort_path_total_le (by decide)]; decide

private noncomputable def evalLeftOne : MvPolynomial Player ℤ →+* ℤ :=
  MvPolynomial.eval fun p ↦ match p with | .left => (1 : ℤ) | .right => 0

@[simp] private lemma evalLeftOne_varX : evalLeftOne varX = 1 := by
  rw [evalLeftOne, eval_varX]

@[simp] private lemma evalLeftOne_varY : evalLeftOne varY = 0 := by
  rw [evalLeftOne, eval_varY]

/-- Disproof of the literal `EnSnort(2)` generating function at `Paperv2.tex:431`,
where the missing `+` turns `(blockX + blockY)` into `blockX * blockY`, causing the `t^3`
coefficient to miss `x + y`. -/
theorem enSnort2_path_gf_literal_false :
    let sx := PowerSeries.C varX * PowerSeries.X + PowerSeries.C varX * PowerSeries.X ^ 2
    let sy := PowerSeries.C varY * PowerSeries.X + PowerSeries.C varY * PowerSeries.X ^ 2
    let bx := PowerSeries.C varX * PowerSeries.X * PowerSeries.invOfUnit (1 - sx) 1
    let by_ := PowerSeries.C varY * PowerSeries.X * PowerSeries.invOfUnit (1 - sy) 1
    let inv1T := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    let rhs := inv1T *
      PowerSeries.invOfUnit (1 - (bx * by_) * (PowerSeries.X ^ 2 * inv1T)) 1 *
      (sx * PowerSeries.invOfUnit (1 - sx) 1 + sy * PowerSeries.invOfUnit (1 - sy) 1 + 1)
    profileGF (enSnortGame 2) SimpleGraph.pathGraph ≠ rhs := by
  intro sx sy bx by_ inv1T rhs h
  have hm := congrArg (PowerSeries.map evalLeftOne) h
  have hsy : PowerSeries.map evalLeftOne sy = 0 := by
    simp [sy, PowerSeries.map_C, PowerSeries.map_X]
  have hby : PowerSeries.map evalLeftOne by_ = 0 := by
    simp [by_, PowerSeries.map_C, PowerSeries.map_X]
  have hsx : PowerSeries.map evalLeftOne sx = PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [sx, PowerSeries.map_C, PowerSeries.map_X]
  have hcsx : PowerSeries.constantCoeff (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) =
      1 := by simp [PowerSeries.constantCoeff_X]
  have hinv_sy : PowerSeries.map evalLeftOne (PowerSeries.invOfUnit (1 - sy) 1) = 1 := by
    rw [map_invOfUnit_one _
        (by simp [sy, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]),
      map_sub, map_one, hsy, sub_zero, invOfUnit_one_eq]
  have hinv_prod : PowerSeries.map evalLeftOne
      (PowerSeries.invOfUnit (1 - (bx * by_) * (PowerSeries.X ^ 2 * inv1T)) 1) = 1 := by
    rw [map_invOfUnit_one _
        (by simp [bx, by_, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]),
      map_sub, map_one, map_mul, map_mul, hby, mul_zero, zero_mul, sub_zero, invOfUnit_one_eq]
  have hinv_1T : PowerSeries.map evalLeftOne inv1T =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
    rw [map_invOfUnit_one _ (by simp [PowerSeries.constantCoeff_X])]; simp [PowerSeries.map_X]
  have hinv_sx : PowerSeries.map evalLeftOne (PowerSeries.invOfUnit (1 - sx) 1) =
      PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
    rw [map_invOfUnit_one _
        (by simp [sx, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]),
      map_sub, map_one, hsx, sub_add_eq_sub_sub]
  have h1x : (PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) *
      PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 + 1 =
      PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
    have hid : (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) *
        PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [hcsx])
    linear_combination -hid
  have hrhs_map : PowerSeries.map evalLeftOne rhs =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
        PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
    dsimp only [rhs]
    rw [map_mul, map_mul, map_add, map_add, map_mul, map_mul, hinv_1T, hinv_prod, hinv_sx,
      hinv_sy, hsx, hsy, zero_mul, add_zero, map_one, mul_one, h1x]
  have hmul : PowerSeries.map evalLeftOne (profileGF (enSnortGame 2) SimpleGraph.pathGraph) *
      ((1 - PowerSeries.X : PowerSeries ℤ) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) = 1 := by
    rw [hm, hrhs_map]
    have h1 := PowerSeries.invOfUnit_mul (1 - PowerSeries.X : PowerSeries ℤ) 1
      (by simp [PowerSeries.constantCoeff_X])
    have h2 := PowerSeries.invOfUnit_mul (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) 1
      (by simp [hcsx])
    calc
      _ = (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 * (1 - PowerSeries.X)) *
          (PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) 1 *
            (1 - PowerSeries.X - PowerSeries.X ^ 2)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff 3) hmul
  rw [show ((1 - PowerSeries.X : PowerSeries ℤ) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) =
      1 - PowerSeries.C (2 : ℤ) * PowerSeries.X + PowerSeries.X ^ 3 from by
    simp only [map_ofNat]; ring, mul_add, mul_sub, mul_one] at hcoeff
  have h0 : PowerSeries.coeff 0 (PowerSeries.map evalLeftOne
      (profileGF (enSnortGame 2) SimpleGraph.pathGraph)) = 1 := by
    rw [PowerSeries.coeff_map, coeff_profileGF, enSnort2_path_0_profile, map_one]
  have h2 : PowerSeries.coeff 2 (PowerSeries.map evalLeftOne
      (profileGF (enSnortGame 2) SimpleGraph.pathGraph)) = 4 := by
    rw [PowerSeries.coeff_map, coeff_profileGF, enSnort2_path_2_profile]; simp [map_ofNat]
  have h3 : PowerSeries.coeff 3 (PowerSeries.map evalLeftOne
      (profileGF (enSnortGame 2) SimpleGraph.pathGraph)) = 8 := by
    rw [PowerSeries.coeff_map, coeff_profileGF, enSnort2_path_3_profile]; simp [map_ofNat]
  have hc2 : PowerSeries.coeff 3 (PowerSeries.map evalLeftOne
      (profileGF (enSnortGame 2) SimpleGraph.pathGraph) *
        (PowerSeries.C (2 : ℤ) * PowerSeries.X)) = 8 := by
    rw [mul_comm, coeff_C_mul_X_mul, h2]; norm_num
  have hc3 : PowerSeries.coeff 3 (PowerSeries.map evalLeftOne
      (profileGF (enSnortGame 2) SimpleGraph.pathGraph) * PowerSeries.X ^ 3) = 1 := by
    rw [mul_comm, coeff_X_pow_mul_eq]; simp [h0]
  rw [map_add, map_sub, h3, hc2, hc3, PowerSeries.coeff_one] at hcoeff
  norm_num at hcoeff

private lemma coeff_one_tail {k : ℕ} (hk : 1 ≤ k) (c : MvPolynomial Player ℤ) :
    PowerSeries.coeff 1
      (∑ n ∈ Finset.Icc 1 k, PowerSeries.C c * PowerSeries.X ^ n *
        PowerSeries.invOfUnit
          (1 - ∑ i ∈ Finset.Icc 1 k, PowerSeries.C c * PowerSeries.X ^ i) 1) = c := by
  let s := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C c * PowerSeries.X ^ i
  have hinv0 : PowerSeries.constantCoeff (PowerSeries.invOfUnit (1 - s) 1) = 1 :=
    constantCoeff_invOfUnit_one (constantCoeff_one_sub_sum_C_mul_X_pow k c)
  rw [map_sum, Finset.sum_eq_single 1]
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hinv0] using
      coeff_C_mul_X_mul c 0 (PowerSeries.invOfUnit (1 - s) 1)
  · intro i hi _
    have hi2 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [coeff_C_mul_X_pow_mul, ite_eq_right_iff.mpr fun h' ↦ by omega]
  · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) hmem

/-- Disproof of the literal `EnSnort(k)` generating function at `Paperv2.tex:456`, where
omitting parentheses around `(blockX + blockY)` turns the denominator into `1 - blockX + blockY *
(t^k / (1 - t))`, giving `t^1` coefficient `1 + 2*x + y ≠ 1 + x + y` for every `k ≥ 1`. -/
theorem enSnort_path_gf_literal_false (k : ℕ) (hk : 1 ≤ k) :
    let sx := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C varX * PowerSeries.X ^ i
    let sy := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C varY * PowerSeries.X ^ i
    let bx := PowerSeries.C varX * PowerSeries.X * PowerSeries.invOfUnit (1 - sx) 1
    let by_ := PowerSeries.C varY * PowerSeries.X * PowerSeries.invOfUnit (1 - sy) 1
    let tailX := ∑ n ∈ Finset.Icc 1 k,
      PowerSeries.C varX * PowerSeries.X ^ n * PowerSeries.invOfUnit (1 - sx) 1
    let tailY := ∑ n ∈ Finset.Icc 1 k,
      PowerSeries.C varY * PowerSeries.X ^ n * PowerSeries.invOfUnit (1 - sy) 1
    let inv1T := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    let rhs := inv1T *
      PowerSeries.invOfUnit (1 - bx + by_ * (PowerSeries.X ^ k * inv1T)) 1 *
      (tailX + tailY + 1)
    profileGF (enSnortGame k) SimpleGraph.pathGraph ≠ rhs := by
  intro sx sy bx by_ tailX tailY inv1T rhs h
  have hinv_sx0 : PowerSeries.constantCoeff (PowerSeries.invOfUnit (1 - sx) 1) = 1 :=
    constantCoeff_invOfUnit_one (constantCoeff_one_sub_sum_C_mul_X_pow k varX)
  have hbx0 : PowerSeries.constantCoeff bx = 0 := by simp [bx, PowerSeries.constantCoeff_X]
  have hby0 : PowerSeries.constantCoeff by_ = 0 := by simp [by_, PowerSeries.constantCoeff_X]
  let den := 1 - bx + by_ * (PowerSeries.X ^ k * inv1T)
  have hden0 : PowerSeries.constantCoeff den = 1 := by simp [den, hbx0, hby0]
  have hmul : profileGF (enSnortGame k) SimpleGraph.pathGraph * (1 - PowerSeries.X) * den =
      tailX + tailY + 1 := by
    rw [h]
    have hid1 : inv1T * (1 - PowerSeries.X) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp [PowerSeries.constantCoeff_X])
    have hid2 : PowerSeries.invOfUnit den 1 * den = 1 :=
      PowerSeries.invOfUnit_mul den 1 (by simp [hden0])
    calc
      _ = (inv1T * (1 - PowerSeries.X)) * (PowerSeries.invOfUnit den 1 * den) *
            (tailX + tailY + 1) := by ring
      _ = tailX + tailY + 1 := by rw [hid1, hid2, one_mul, one_mul]
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  have hgf0 : PowerSeries.coeff 0 (profileGF (enSnortGame k) SimpleGraph.pathGraph) = 1 := by
    rw [coeff_profileGF, polynomialProfile_fin_zero]
  have h1X0 : PowerSeries.coeff 0 (profileGF (enSnortGame k) SimpleGraph.pathGraph *
      (1 - PowerSeries.X)) = 1 := by
    rw [mul_comm, coeff_zero_sub_X_mul, hgf0]
  have h1X1 : PowerSeries.coeff 1 (profileGF (enSnortGame k) SimpleGraph.pathGraph *
      (1 - PowerSeries.X)) = varX + varY := by
    rw [mul_comm, coeff_sub_X_mul_succ, coeff_profileGF, polynomialProfile_fin_one, hgf0]; ring
  have hbx1 : PowerSeries.coeff 1 bx = varX := by
    simpa [bx, PowerSeries.coeff_zero_eq_constantCoeff_apply, hinv_sx0] using
      coeff_C_mul_X_mul varX 0 (PowerSeries.invOfUnit (1 - sx) 1)
  have hbyTk : PowerSeries.coeff 1 (by_ * (PowerSeries.X ^ k * inv1T)) = 0 := by
    rw [coeff_mul_succ_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases (show i = 0 ∨ i = 1 by have := Finset.mem_range.mp hi; omega) with rfl | rfl
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hby0, zero_mul]
    · have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ k * inv1T) = 0 := by
        rw [coeff_X_pow_mul_eq, ite_eq_right_iff.mpr fun h' ↦ by omega]
      rw [Nat.sub_self, h0, mul_zero]
  have hden1 : PowerSeries.coeff 1 den = -varX := by
    dsimp only [den]; rw [map_add, map_sub]; simp [hbx1, hbyTk]
  have hlhs1 : PowerSeries.coeff 1 (profileGF (enSnortGame k) SimpleGraph.pathGraph *
      (1 - PowerSeries.X) * den) = varY := by
    rw [coeff_mul_succ_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h1X0, h1X1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hden0, hden1]
  have hrhs1 : PowerSeries.coeff 1 (tailX + tailY + 1) = varX + varY := by
    rw [map_add, map_add, coeff_one_tail hk varX, coeff_one_tail hk varY]; simp
  rw [hlhs1, hrhs1] at hc1
  have hev := congrArg evalLeftOne hc1
  simp at hev

private noncomputable def headEnSnort (k : ℕ) (c : Option Player) : ℕ → MvPolynomial Player ℤ
  | 0 => 0
  | n + 1 =>
    ∑ f ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = c), coloringWeight f

private noncomputable def headSeries (k : ℕ) (c : Option Player) :
    PowerSeries (MvPolynomial Player ℤ) :=
  PowerSeries.mk (headEnSnort k c)

private lemma coeff_headSeries (k : ℕ) (c : Option Player) (n : ℕ) :
    PowerSeries.coeff n (headSeries k c) = headEnSnort k c n :=
  PowerSeries.coeff_mk n (headEnSnort k c)

private lemma constantCoeff_headSeries (k : ℕ) (c : Option Player) :
    PowerSeries.constantCoeff (headSeries k c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_headSeries]; rfl

private lemma profileGF_enSnort_eq_heads (k : ℕ) :
    profileGF (enSnortGame k) SimpleGraph.pathGraph =
      1 + headSeries k none + headSeries k (some .left) + headSeries k (some .right) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_one,
      constantCoeff_headSeries, add_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_profileGF,
      polynomialProfile_fin_zero]
  | succ m =>
    rw [map_add, map_add, map_add, coeff_profileGF, coeff_headSeries, coeff_headSeries,
      coeff_headSeries, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), zero_add,
      polynomialProfile_eq_sum_coloringWeight, sum_colorings_split_vertex _ (0 : Fin (m + 1))]
    simp [headEnSnort]

private lemma headSeries_enSnort_none (k : ℕ) :
    headSeries k none = PowerSeries.X * profileGF (enSnortGame k) SimpleGraph.pathGraph := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_headSeries,
      map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ m =>
    have hx := coeff_C_mul_X_mul (1 : MvPolynomial Player ℤ) m
      (profileGF (enSnortGame k) SimpleGraph.pathGraph)
    simp only [map_one, one_mul] at hx
    rw [coeff_headSeries, headEnSnort, hx, coeff_profileGF,
      sum_filter_finCons_coloringWeight _ _ none fun g ↦ ?_,
      ← polynomialProfile_eq_sum_coloringWeight, colorWeight_none, one_mul]
    simp only [mem_legalColorings]
    exact isLegalColoring_enSnort_path_cons_none k m g

private lemma sum_enSnort_cast_eq {k a b : ℕ} (hab : a = b)
    {P : (Fin a → Option Player) → Prop} {Q : (Fin b → Option Player) → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ g : Fin b → Option Player, P (fun i ↦ g ⟨i.1, hab ▸ i.2⟩) ↔ Q g) :
    (∑ f ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph a)).filter P,
      coloringWeight f) =
    (∑ g ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph b)).filter Q,
      coloringWeight g) := by
  subst hab; congr 1; ext f; simp only [Finset.mem_filter, hPQ]

private lemma isLegalColoring_enSnort_append {k t r : ℕ} (htk : t ≤ k) (p : Player)
    (g : Fin r → Option Player) (hg : t < k → ∃ hr : 0 < r, g ⟨0, hr⟩ = some p) :
    IsLegalColoring (enSnortGame k) (SimpleGraph.pathGraph ((t + 1) + r))
        (Fin.append (Fin.cons (some p) (fun _ : Fin t ↦ none)) g) ↔
      IsLegalColoring (enSnortGame k) (SimpleGraph.pathGraph r) g := by
  simp only [isLegalColoring_enSnort_path_iff]
  refine ⟨fun h i j hij hle p' q' hi hj ↦ ?_, fun h a b hab hle p' q' ha hb ↦ ?_⟩
  · have h' := h (Fin.natAdd (t + 1) i) (Fin.natAdd (t + 1) j)
      (Fin.lt_def.mpr (by simpa using hij)) (by simp only [Fin.val_natAdd]; omega) p' q'
    simp only [Fin.append_right] at h'; exact h' hi hj
  · revert hab hle ha hb
    refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a <;>
      refine Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b
    · intro hab _ _ hb; simp only [Fin.append_left] at hb
      rcases Fin.eq_zero_or_eq_succ b₁ with rfl | ⟨_, rfl⟩
      · exact absurd hab (Fin.not_lt_zero _)
      · simp at hb
    · intro _ hle ha hb
      simp only [Fin.append_left] at ha; simp only [Fin.append_right] at hb
      rcases Fin.eq_zero_or_eq_succ a₁ with rfl | ⟨_, rfl⟩
      · have hp' : p' = p := by
          simp only [Fin.cons_zero, Option.some.injEq] at ha; exact ha.symm
        rcases eq_or_lt_of_le htk with rfl | hlt
        · simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at hle; omega
        · obtain ⟨hr, hg0⟩ := hg hlt
          by_cases hb0 : b₂.1 = 0
          · rw [show b₂ = ⟨0, hr⟩ from Fin.ext hb0, hg0, Option.some.injEq] at hb
            exact hp'.trans hb
          · have hlt' : (⟨0, hr⟩ : Fin r) < b₂ := Fin.lt_def.mpr (by simp; omega)
            have hle' : (b₂ : ℕ) - ((⟨0, hr⟩ : Fin r) : ℕ) ≤ k := by
              simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at hle; omega
            exact hp'.trans (h ⟨0, hr⟩ b₂ hlt' hle' p q' hg0 hb)
      · simp at ha
    · intro hab _ _ _; exfalso
      have hval : (Fin.natAdd (t + 1) a₂ : ℕ) < (Fin.castAdd r b₁ : ℕ) := Fin.lt_def.mp hab
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
    · intro hab hle ha hb; simp only [Fin.append_right] at ha hb
      exact h a₂ b₂ (Fin.lt_def.mp (by simpa using hab))
        (by simp only [Fin.val_natAdd] at hle; omega) p' q' ha hb

private lemma sum_enSnort_head_step {k n t : ℕ} (ht : t < min k n) (p : Player) :
    (∑ f ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = some p ∧
          (∀ j : Fin t, f ⟨j.1 + 1, by have := lt_of_lt_of_le ht (min_le_right _ _); omega⟩ =
            none) ∧
          f ⟨t + 1, by have := lt_of_lt_of_le ht (min_le_right _ _); omega⟩ ≠ none),
      coloringWeight f) =
      colorWeight (some p) * headEnSnort k (some p) (n - t) := by
  classical
  have htk : t < k := lt_of_lt_of_le ht (min_le_left _ _)
  have htn : t < n := lt_of_lt_of_le ht (min_le_right _ _)
  have hfilt : (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = some p ∧ (∀ j : Fin t, f ⟨j.1 + 1, by omega⟩ = none) ∧
          f ⟨t + 1, by omega⟩ ≠ none) =
      (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = some p ∧ (∀ j : Fin t, f ⟨j.1 + 1, by omega⟩ = none) ∧
          f ⟨t + 1, by omega⟩ = some p) := by
    ext f; simp only [Finset.mem_filter, mem_legalColorings]
    refine ⟨fun ⟨hf, hf0, hft, hne⟩ ↦ ⟨hf, hf0, hft, ?_⟩,
      fun ⟨hf, hf0, hft, heq⟩ ↦ ⟨hf, hf0, hft, by simp [heq]⟩⟩
    cases hfv : f ⟨t + 1, by omega⟩ with
    | none => exact absurd hfv hne
    | some q =>
      rw [isLegalColoring_enSnort_path_iff] at hf
      rw [hf 0 ⟨t + 1, by omega⟩ (Fin.lt_def.mpr (by simp)) (by simp; omega) p q hf0 hfv]
  rw [hfilt]
  let r := n - t - 1
  have hr : n - t = r + 1 := by omega
  have hab : n + 1 = (t + 1) + (r + 1) := by omega
  let u : Fin (t + 1) → Option Player := Fin.cons (some p) (fun _ ↦ none)
  rw [sum_enSnort_cast_eq hab (Q := fun g ↦
      (fun i : Fin (t + 1) ↦ g (Fin.castAdd (r + 1) i)) = u ∧
        g (Fin.natAdd (t + 1) 0) = some p)]
  · have hcomm : (legalColorings (enSnortGame k) (SimpleGraph.pathGraph ((t + 1) + (r + 1)))).filter
          (fun g ↦ (fun i : Fin (t + 1) ↦ g (Fin.castAdd (r + 1) i)) = u ∧
            g (Fin.natAdd (t + 1) 0) = some p) =
        ((legalColorings (enSnortGame k) (SimpleGraph.pathGraph ((t + 1) + (r + 1)))).filter
          (fun g ↦ g (Fin.natAdd (t + 1) 0) = some p)).filter
          (fun g ↦ (fun i : Fin (t + 1) ↦ g (Fin.castAdd (r + 1) i)) = u) := by
      ext g; simp only [Finset.mem_filter]; tauto
    rw [hcomm, sum_filter_finAppend_left_coloringWeight _
        ((legalColorings (enSnortGame k) (SimpleGraph.pathGraph (r + 1))).filter
          (fun h ↦ h 0 = some p)) u]
    · have hu : coloringWeight u = colorWeight (some p) := by simp [u]
      rw [hu, hr]; rfl
    · intro h; simp only [Finset.mem_filter, mem_legalColorings, Fin.append_right]
      exact ⟨fun ⟨hl, hh0⟩ ↦ ⟨(isLegalColoring_enSnort_append (le_of_lt htk) p h
          (fun _ ↦ ⟨Nat.succ_pos r, hh0⟩)).mp hl, hh0⟩,
        fun ⟨hl, hh0⟩ ↦ ⟨(isLegalColoring_enSnort_append (le_of_lt htk) p h
          (fun _ ↦ ⟨Nat.succ_pos r, hh0⟩)).mpr hl, hh0⟩⟩
  · intro g; dsimp only
    have h0 : (0 : Fin ((t + 1) + (r + 1))) = Fin.castAdd (r + 1) 0 := Fin.ext rfl
    have hj : ∀ j : Fin t,
        (⟨j.1 + 1, by omega⟩ : Fin ((t + 1) + (r + 1))) = Fin.castAdd (r + 1) j.succ :=
      fun _ ↦ Fin.ext rfl
    have ht1 : (⟨t + 1, by omega⟩ : Fin ((t + 1) + (r + 1))) = Fin.natAdd (t + 1) 0 :=
      Fin.ext (by simp)
    refine ⟨fun ⟨hg0, hgj, hgt⟩ ↦ ⟨funext fun i ↦ Fin.cases (by simpa [u, h0] using hg0)
        (fun j ↦ by simpa [u, hj j] using hgj j) i, by simpa [ht1] using hgt⟩,
      fun ⟨hgu, hgt⟩ ↦ ⟨by simpa [u, h0] using congrFun hgu 0,
        fun j ↦ by simpa [u, hj j] using congrFun hgu j.succ, by simpa [ht1] using hgt⟩⟩

private lemma sum_enSnort_head_split (k n : ℕ) (p : Player) :
    ∀ (t : ℕ) (ht : t ≤ min k n),
      headEnSnort k (some p) (n + 1) =
        (∑ d ∈ Finset.range t, colorWeight (some p) * headEnSnort k (some p) (n - d)) +
          ∑ f ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
            (fun f ↦ f 0 = some p ∧ ∀ j : Fin t,
              f ⟨j.1 + 1, by have := le_trans ht (min_le_right _ _); omega⟩ = none),
            coloringWeight f
  | 0, _ => by
    classical
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, headEnSnort]
    congr 1; ext f; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun j ↦ Fin.elim0 j⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  | t + 1, ht => by
    classical
    have htn : t < n := lt_of_lt_of_le ht (min_le_right _ _)
    rw [sum_enSnort_head_split k n p t (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
    congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = some p ∧ ∀ j : Fin t, f ⟨j.1 + 1, by omega⟩ = none))
      (fun f ↦ f ⟨t + 1, by omega⟩ ≠ none) coloringWeight
    rw [← hsplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.filter_filter]
      have heq : ((legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
            (fun f ↦ (f 0 = some p ∧ ∀ j : Fin t, f ⟨j.1 + 1, by omega⟩ = none) ∧
              f ⟨t + 1, by omega⟩ ≠ none)) =
          ((legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
            (fun f ↦ f 0 = some p ∧ (∀ j : Fin t, f ⟨j.1 + 1, by omega⟩ = none) ∧
              f ⟨t + 1, by omega⟩ ≠ none)) := by ext f; simp only [Finset.mem_filter, and_assoc]
      rw [heq]; exact sum_enSnort_head_step ht p
    · rw [Finset.filter_filter]; congr 1; ext f; simp only [Finset.mem_filter, not_not]
      refine ⟨fun ⟨hf, ⟨hf0, hft⟩, hft1⟩ ↦ ⟨hf, hf0, fun j ↦
          Fin.lastCases (by simpa using hft1) (fun j' ↦ hft j') j⟩,
        fun ⟨hf, hf0, hft1⟩ ↦ ⟨hf, ⟨hf0, fun j ↦ hft1 j.castSucc⟩, hft1 (Fin.last t)⟩⟩

private lemma sum_enSnort_head_rem (k n : ℕ) (p : Player) :
    (∑ f ∈ (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
        (fun f ↦ f 0 = some p ∧ ∀ j : Fin (min k n),
          f ⟨j.1 + 1, by have := min_le_right k n; omega⟩ = none),
      coloringWeight f) =
      if n < k then colorWeight (some p)
      else colorWeight (some p) *
        polynomialProfile (enSnortGame k) (SimpleGraph.pathGraph (n - k)) := by
  classical
  split_ifs with hnk
  · have hmin : min k n = n := Nat.min_eq_right (le_of_lt hnk)
    let u : Fin (n + 1) → Option Player := Fin.cons (some p) (fun _ ↦ none)
    have hset : (legalColorings (enSnortGame k) (SimpleGraph.pathGraph (n + 1))).filter
          (fun f ↦ f 0 = some p ∧ ∀ j : Fin (min k n), f ⟨j.1 + 1, by omega⟩ = none) = {u} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_singleton, mem_legalColorings]
      refine ⟨fun ⟨_, hf0, hfn⟩ ↦ funext fun i ↦ Fin.cases (by simpa [u] using hf0) (fun j ↦ ?_) i,
        fun hfu ↦ ?_⟩
      · have hj := hfn ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = j.succ from Fin.ext rfl] at hj
        simpa [u] using hj
      · subst hfu
        refine ⟨?_, by simp [u], fun j ↦ ?_⟩
        · rw [isLegalColoring_enSnort_path_iff]
          intro i j hij _ _ _ _ hj
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩
          · exact absurd hij (Fin.not_lt_zero _)
          · simp [u] at hj
        · rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = (⟨j.1, by omega⟩ : Fin n).succ from
            Fin.ext rfl]
          dsimp only [u]; exact Fin.cons_succ _ _ _
    rw [hset, Finset.sum_singleton]; simp [u]
  · have hkn : k ≤ n := Nat.le_of_not_lt hnk
    have hmin : min k n = k := Nat.min_eq_left hkn
    let r := n - k
    have hab : n + 1 = (k + 1) + r := by omega
    let u : Fin (k + 1) → Option Player := Fin.cons (some p) (fun _ ↦ none)
    rw [sum_enSnort_cast_eq hab (Q := fun g ↦ (fun i : Fin (k + 1) ↦ g (Fin.castAdd r i)) = u)]
    · rw [sum_filter_finAppend_left_coloringWeight _
          (legalColorings (enSnortGame k) (SimpleGraph.pathGraph r)) u (fun g ↦ by
        simp only [mem_legalColorings]
        exact isLegalColoring_enSnort_append le_rfl p g (fun h ↦ absurd h (lt_irrefl k))),
        ← polynomialProfile_eq_sum_coloringWeight]
      simp [u, r]
    · intro g; dsimp only
      have h0 : (0 : Fin ((k + 1) + r)) = Fin.castAdd r (0 : Fin (k + 1)) := Fin.ext rfl
      refine ⟨fun ⟨hg0, hgj⟩ ↦ funext fun i ↦
          Fin.cases (by simpa [u, h0] using hg0) (fun i' ↦ ?_) i,
        fun hgu ↦ ⟨by simpa [u, h0] using congrFun hgu 0, fun j ↦ ?_⟩⟩
      · have hi := hgj ⟨i'.1, by omega⟩
        rw [show (⟨(⟨i'.1, by omega⟩ : Fin (min k n)).1 + 1, by omega⟩ :
            Fin ((k + 1) + r)) = Fin.castAdd r i'.succ from Fin.ext rfl] at hi
        simpa [u] using hi
      · rw [show (⟨j.1 + 1, by omega⟩ : Fin ((k + 1) + r)) =
            Fin.castAdd r (⟨j.1, by omega⟩ : Fin k).succ from Fin.ext rfl]
        have hguj := congrFun hgu (⟨j.1, by omega⟩ : Fin k).succ
        dsimp only [u] at hguj; rwa [Fin.cons_succ] at hguj

private lemma headSeries_enSnort_some_mul (k : ℕ) (p : Player) :
    let cp := colorWeight (some p)
    let sp := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C cp * PowerSeries.X ^ i
    (1 - sp) * headSeries k (some p) =
      (∑ j ∈ Finset.Icc 1 k, PowerSeries.C cp * PowerSeries.X ^ j) +
        PowerSeries.C cp * PowerSeries.X ^ (k + 1) *
          profileGF (enSnortGame k) SimpleGraph.pathGraph := by
  intro cp sp
  refine PowerSeries.ext fun m ↦ ?_
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, map_add, map_sum]
  simp only [coeff_C_mul_X_pow_mul, coeff_headSeries, PowerSeries.coeff_C_mul_X_pow]
  cases m with
  | zero =>
    have hr0 : (∑ j ∈ Finset.Icc 1 k, if 0 = j then cp else 0) = 0 := Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Icc.mp hj).1; omega
    have hk0 : ¬ (k + 1 ≤ 0) := by omega
    simp [headEnSnort, hr0, hk0]
  | succ n =>
    have hsplit := sum_enSnort_head_split k n p (min k n) le_rfl
    rw [sum_enSnort_head_rem] at hsplit
    have hsum_eq : (∑ i ∈ Finset.Icc 1 k,
          if i ≤ n + 1 then cp * headEnSnort k (some p) (n + 1 - i) else 0) =
        ∑ d ∈ Finset.range (min k n), cp * headEnSnort k (some p) (n - d) := by
      have hite : ∀ i ∈ Finset.Icc 1 k,
          (if i ≤ n + 1 then cp * headEnSnort k (some p) (n + 1 - i) else 0) =
            if i ≤ min k n then cp * headEnSnort k (some p) (n + 1 - i) else 0 := by
        intro i hi; have hik := (Finset.mem_Icc.mp hi).2
        by_cases hin : i ≤ n
        · simp [show i ≤ n + 1 by omega, le_min hik hin]
        · by_cases heq : i = n + 1
          · subst heq; simp [show ¬ (n + 1 ≤ min k n) by omega, headEnSnort]
          · simp [show ¬ (i ≤ n + 1) by omega, show ¬ (i ≤ min k n) by omega]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter,
        show (Finset.Icc 1 k).filter (· ≤ min k n) = Finset.Icc 1 (min k n) from by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
        (fun d hd ↦ ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hd; omega⟩, by omega⟩)
        (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; rw [show n + 1 - i = n - (i - 1) by omega])
    have htail_sum : (∑ j ∈ Finset.Icc 1 k, if n + 1 = j then cp else 0) =
        if n < k then cp else 0 := by
      by_cases hnk : n < k
      · rw [Finset.sum_eq_single (n + 1)]
        · simp [hnk]
        · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · rw [Finset.sum_eq_zero]
        · simp [hnk]
        · intro j hj; exact ite_eq_right_iff.mpr fun h ↦ by
            have := (Finset.mem_Icc.mp hj).2; omega
    rw [hsum_eq, hsplit, add_sub_cancel_left, htail_sum, coeff_profileGF]
    by_cases hnk : n < k
    · simp [cp, hnk, show ¬ (k + 1 ≤ n + 1) by omega]
    · rw [show n + 1 - (k + 1) = n - k by omega]
      simp [cp, hnk, show k + 1 ≤ n + 1 by omega]

private lemma headSeries_enSnort_some_eq (k : ℕ) (p : Player) :
    let cp := colorWeight (some p)
    let sp := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C cp * PowerSeries.X ^ i
    let inv := PowerSeries.invOfUnit (1 - sp) 1
    headSeries k (some p) =
      (∑ n ∈ Finset.Icc 1 k, PowerSeries.C cp * PowerSeries.X ^ n * inv) +
        PowerSeries.C cp * PowerSeries.X * inv * PowerSeries.X ^ k *
          profileGF (enSnortGame k) SimpleGraph.pathGraph := by
  intro cp sp inv
  have hinv : inv * (1 - sp) = 1 := PowerSeries.invOfUnit_mul (1 - sp) 1
    (by dsimp only [sp]; rw [constantCoeff_one_sub_sum_C_mul_X_pow]; simp)
  have hmul := congrArg (inv * ·) (headSeries_enSnort_some_mul k p)
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [hmul, ← Finset.sum_mul, pow_succ']
  ring

/-- Sharp repaired generating function for `EnSnort(k)` on `P_n` (`Paperv2.tex:456`, restoring
parentheses around `(blockX + blockY)`). -/
theorem enSnort_path_gf (k : ℕ) :
    let sx := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C varX * PowerSeries.X ^ i
    let sy := ∑ i ∈ Finset.Icc 1 k, PowerSeries.C varY * PowerSeries.X ^ i
    let blockX := PowerSeries.C varX * PowerSeries.X * PowerSeries.invOfUnit (1 - sx) 1
    let blockY := PowerSeries.C varY * PowerSeries.X * PowerSeries.invOfUnit (1 - sy) 1
    let tailX := ∑ n ∈ Finset.Icc 1 k,
      PowerSeries.C varX * PowerSeries.X ^ n * PowerSeries.invOfUnit (1 - sx) 1
    let tailY := ∑ n ∈ Finset.Icc 1 k,
      PowerSeries.C varY * PowerSeries.X ^ n * PowerSeries.invOfUnit (1 - sy) 1
    let inv1T := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    profileGF (enSnortGame k) SimpleGraph.pathGraph =
      inv1T * PowerSeries.invOfUnit (1 - (blockX + blockY) * (PowerSeries.X ^ k * inv1T)) 1 *
        (tailX + tailY + 1) := by
  intro sx sy blockX blockY tailX tailY inv1T
  let P := profileGF (enSnortGame k) SimpleGraph.pathGraph
  have hden0 : PowerSeries.constantCoeff (1 - (blockX + blockY) * (PowerSeries.X ^ k * inv1T)) =
      1 := by simp [blockX, blockY, PowerSeries.constantCoeff_X]
  have hinv_1T : inv1T * (1 - PowerSeries.X) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp [PowerSeries.constantCoeff_X])
  have hL := headSeries_enSnort_some_eq k .left
  have hR := headSeries_enSnort_some_eq k .right
  rw [colorWeight_left] at hL; rw [colorWeight_right] at hR
  have hmain : (1 - PowerSeries.X) * P =
      (tailX + tailY + 1) + (blockX + blockY) * PowerSeries.X ^ k * P := by
    have hP := profileGF_enSnort_eq_heads k
    rw [headSeries_enSnort_none, hL, hR] at hP
    linear_combination hP
  have hmain2 := congrArg (inv1T * ·) hmain
  rw [← mul_assoc, hinv_1T, one_mul] at hmain2
  rw [mul_right_comm inv1T _ (tailX + tailY + 1), eq_mul_invOfUnit_one_iff hden0]
  linear_combination hmain2

/-- Sharp repaired generating function for `EnSnort(2)` on `P_n` (`Paperv2.tex:431`, restoring
`+` between `blockX` and `blockY` and replacing `\epsilon` with `1`). -/
theorem enSnort2_path_gf :
    let sx := PowerSeries.C varX * PowerSeries.X + PowerSeries.C varX * PowerSeries.X ^ 2
    let sy := PowerSeries.C varY * PowerSeries.X + PowerSeries.C varY * PowerSeries.X ^ 2
    let blockX := PowerSeries.C varX * PowerSeries.X * PowerSeries.invOfUnit (1 - sx) 1
    let blockY := PowerSeries.C varY * PowerSeries.X * PowerSeries.invOfUnit (1 - sy) 1
    let inv1T := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    profileGF (enSnortGame 2) SimpleGraph.pathGraph =
      inv1T * PowerSeries.invOfUnit (1 - (blockX + blockY) * (PowerSeries.X ^ 2 * inv1T)) 1 *
        (sx * PowerSeries.invOfUnit (1 - sx) 1 + sy * PowerSeries.invOfUnit (1 - sy) 1 + 1) := by
  intro sx sy blockX blockY inv1T
  have h := enSnort_path_gf 2
  dsimp only at h
  have hsum : ∀ c : MvPolynomial Player ℤ,
      (∑ i ∈ Finset.Icc 1 2, PowerSeries.C c * PowerSeries.X ^ i) =
        PowerSeries.C c * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := fun c ↦ by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, pow_one]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum varX, hsum varY] at h
  exact h

end PathsEnSnort

end Papers.arxiv_2111_09349
