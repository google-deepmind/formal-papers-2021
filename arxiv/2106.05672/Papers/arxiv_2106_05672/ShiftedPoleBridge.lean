module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.ShiftedPoleCheckpoints

/-!
# Checkpoint-to-CBall Bridge for Shifted-Pole Disk Enclosures

This internal helper module defines `extraTermBall`, `fTwoFullBall`, and `fThreeFullBall` and
lifts the `decide`-verified `FB` checkpoint certificates from
`Papers.arxiv_2106_05672.ShiftedPoleCheckpoints` to the `CBall` specifications (`deltaCpowBall`,
`extraTermBall`, `sumCBallRound`, `fFullBall`, `fTwoFullBall`, `fThreeFullBall`).
-/

public section

namespace Papers.arxiv_2106_05672

/-- Rational disk enclosing `(delta (n + 1)) ^ (-(k + thetaPole))` for `20 ≤ n < 100`. -/
def extraTermBall (n k : ℕ) : CBall :=
  let lLo : ℚ := 27725 / 10000 + (logDiv16Rat n).1
  let lHi : ℚ := 27726 / 10000 + (logDiv16Rat (n + 2)).2
  let c := cosSinModBall (extraKShift n) (-lHi * (6530 / 1000)) (-lLo * (6527 / 1000))
  (realIntervalBall (1 / ((n + 2 : ℕ) : ℚ) ^ k) (1 / (n : ℚ) ^ k)).mul c

/-- Definitional unfolding of `extraTermBall`. -/
lemma extraTermBall_def (n k : ℕ) :
    extraTermBall n k =
      let lLo : ℚ := 27725 / 10000 + (logDiv16Rat n).1
      let lHi : ℚ := 27726 / 10000 + (logDiv16Rat (n + 2)).2
      let c := cosSinModBall (extraKShift n) (-lHi * (6530 / 1000)) (-lLo * (6527 / 1000))
      (realIntervalBall (1 / ((n + 2 : ℕ) : ℚ) ^ k) (1 / (n : ℚ) ^ k)).mul c := by
  dsimp [extraTermBall]

/-- Agreement between `deltaCpowFB n k` and `deltaCpowBall n k` for `n < 20`. -/
lemma deltaCpowFB_toCBall {n k : ℕ} (hn : n < 20) :
    (deltaCpowFB n k).toCBall = deltaCpowBall n k := by
  rw [deltaCpowFB_def, deltaCpowBall_def]
  dsimp only
  obtain ⟨h1, h2, hn1, hn2⟩ := deltaFR_eq hn
  have hlo_v : ((⟨(deltaFR n).2.d, Int.natAbs (deltaFR n).2.n⟩ : FR).pow k).valid :=
    FR.pow_valid (FR.mk_valid (Int.natAbs_pos.mpr hn2.ne')) k
  have hhi_v : ((⟨(deltaFR n).1.d, Int.natAbs (deltaFR n).1.n⟩ : FR).pow k).valid :=
    FR.pow_valid (FR.mk_valid (Int.natAbs_pos.mpr hn1.ne')) k
  rw [FB.toCBall_mul (FB.realInterval_valid hlo_v hhi_v) (FB.ofMu_valid _),
    FB.toCBall_realInterval hlo_v hhi_v, ofMu_csBT_eq n hn]
  have hlo_r : ((⟨(deltaFR n).2.d, Int.natAbs (deltaFR n).2.n⟩ : FR).pow k).toRat =
      (deltaRat n).2⁻¹ ^ k := by
    rw [FR.toRat_pow]; congr 1
    rw [FR.toRat_mk]
    have hnat : ((Int.natAbs (deltaFR n).2.n : ℕ) : ℚ) = ((deltaFR n).2.n : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℚ)) (Int.natAbs_of_nonneg hn2.le)
    rw [hnat, ← h2, FR.toRat_def]
    push_cast
    rw [inv_div]
  have hhi_r : ((⟨(deltaFR n).1.d, Int.natAbs (deltaFR n).1.n⟩ : FR).pow k).toRat =
      (deltaRat n).1⁻¹ ^ k := by
    rw [FR.toRat_pow]; congr 1
    rw [FR.toRat_mk]
    have hnat : ((Int.natAbs (deltaFR n).1.n : ℕ) : ℚ) = ((deltaFR n).1.n : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℚ)) (Int.natAbs_of_nonneg hn1.le)
    rw [hnat, ← h1, FR.toRat_def]
    push_cast
    rw [inv_div]
  rw [hlo_r, hhi_r]

private lemma cosSinSmallFor_double8_eq (n : ℕ) :
    (FB.double4 (FB.double4 (csSmallFor n))).toCBall =
      let lLo : ℚ := 27725 / 10000 + (logDiv16Rat n).1
      let lHi : ℚ := 27726 / 10000 + (logDiv16Rat (n + 2)).2
      cosSinModBall (extraKShift n) (-lHi * (6530 / 1000)) (-lLo * (6527 / 1000)) := by
  rw [FB.toCBall_double4 (FB.double4_valid _), FB.toCBall_double4 (csSmallFor_valid n),
    csSmallFor_def, cosSinModBall_def]
  dsimp only
  have h1 := logDiv16FR_valid n
  have h2 := logDiv16FR_valid (n + 2)
  have hv1 : ((⟨27725, 10000⟩ : FR).add (logDiv16FR n).1).valid :=
    FR.add_valid (FR.mk_valid (by norm_num)) h1.1
  have hv2 : ((⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2).valid :=
    FR.add_valid (FR.mk_valid (by norm_num)) h2.2
  set lLoF := (⟨27725, 10000⟩ : FR).add (logDiv16FR n).1
  set lHiF := (⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2
  have hlLo : lLoF.toRat = 27725 / 10000 + (logDiv16Rat n).1 := by
    dsimp [lLoF]
    rw [FR.toRat_add (FR.mk_valid (by norm_num)) h1.1, FR.toRat_mk, (logDiv16FR_toRat n).1]
    norm_num
  have hlHi : lHiF.toRat = 27726 / 10000 + (logDiv16Rat (n + 2)).2 := by
    dsimp [lHiF]
    rw [FR.toRat_add (FR.mk_valid (by norm_num)) h2.2, FR.toRat_mk, (logDiv16FR_toRat (n + 2)).2]
    norm_num
  have htLoV : ((⟨-lHiF.n, lHiF.d⟩ : FR).mul ⟨6530, 1000⟩).valid :=
    FR.mul_valid hv2 (FR.mk_valid (by norm_num))
  have htHiV : ((⟨-lLoF.n, lLoF.d⟩ : FR).mul ⟨6527, 1000⟩).valid :=
    FR.mul_valid hv1 (FR.mk_valid (by norm_num))
  have hkLoV : ((⟨2 * extraKShift n, 1⟩ : FR).mul
      (if 0 ≤ extraKShift n then ⟨31415, 10000⟩ else ⟨31416, 10000⟩)).valid := by
    refine FR.mul_valid (FR.mk_valid (by norm_num)) ?_
    split_ifs <;> exact FR.mk_valid (by norm_num)
  have hkHiV : ((⟨2 * extraKShift n, 1⟩ : FR).mul
      (if 0 ≤ extraKShift n then ⟨31416, 10000⟩ else ⟨31415, 10000⟩)).valid := by
    refine FR.mul_valid (FR.mk_valid (by norm_num)) ?_
    split_ifs <;> exact FR.mk_valid (by norm_num)
  rw [FB.toCBall_cosSinSmall (FR.div_valid (FR.sub_valid htLoV hkHiV))
      (FR.div_valid (FR.sub_valid htHiV hkLoV)),
    FR.toRat_div (FR.sub_valid htLoV hkHiV) (FR.mk_valid (by norm_num)),
    FR.toRat_div (FR.sub_valid htHiV hkLoV) (FR.mk_valid (by norm_num)),
    FR.toRat_sub htLoV hkHiV, FR.toRat_sub htHiV hkLoV,
    FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul]
  have htLoR : (⟨-lHiF.n, lHiF.d⟩ : FR).toRat * (⟨6530, 1000⟩ : FR).toRat =
      -lHiF.toRat * (6530 / 1000) := by
    rw [FR.toRat_mk, FR.toRat_mk, FR.toRat_def]; push_cast; ring
  have htHiR : (⟨-lLoF.n, lLoF.d⟩ : FR).toRat * (⟨6527, 1000⟩ : FR).toRat =
      -lLoF.toRat * (6527 / 1000) := by
    rw [FR.toRat_mk, FR.toRat_mk, FR.toRat_def]; push_cast; ring
  have h256 : (⟨256, 1⟩ : FR).toRat = 256 := by rw [FR.toRat_mk]; norm_num
  have hsHiR : (⟨2 * extraKShift n, 1⟩ : FR).toRat *
      (if 0 ≤ extraKShift n then (⟨31416, 10000⟩ : FR) else ⟨31415, 10000⟩).toRat =
      if 0 ≤ extraKShift n then 2 * (extraKShift n : ℚ) * (31416 / 10000)
      else 2 * (extraKShift n : ℚ) * (31415 / 10000) := by
    split_ifs <;> (rw [FR.toRat_mk, FR.toRat_mk]; push_cast; ring)
  have hsLoR : (⟨2 * extraKShift n, 1⟩ : FR).toRat *
      (if 0 ≤ extraKShift n then (⟨31415, 10000⟩ : FR) else ⟨31416, 10000⟩).toRat =
      if 0 ≤ extraKShift n then 2 * (extraKShift n : ℚ) * (31415 / 10000)
      else 2 * (extraKShift n : ℚ) * (31416 / 10000) := by
    split_ifs <;> (rw [FR.toRat_mk, FR.toRat_mk]; push_cast; ring)
  rw [htLoR, htHiR, hlHi, hlLo, h256, hsHiR, hsLoR]

private lemma b8_toCBall {j : ℕ} (hj : j < 80) :
    (FB.ofMu (BT.get 7 b8BT j)).toCBall =
      let n := j + 20
      let lLo : ℚ := 27725 / 10000 + (logDiv16Rat n).1
      let lHi : ℚ := 27726 / 10000 + (logDiv16Rat (n + 2)).2
      cosSinModBall (extraKShift n) (-lHi * (6530 / 1000)) (-lLo * (6527 / 1000)) := by
  rw [← b8BT_toCBall hj, FB.toCBall_double4 (FB.ofMu_valid _), ← b4BT_toCBall hj,
    ← FB.toCBall_double4 (FB.double4_valid _), cosSinSmallFor_double8_eq]

private lemma extraTermFB_toCBall {n k : ℕ} (hn0 : 20 ≤ n) (hn1 : n < 100) :
    (extraTermFB n k).toCBall = extraTermBall n k := by
  rw [extraTermFB_def, extraTermBall_def]
  dsimp only
  have hv1 : (⟨1, (n + 2) ^ k⟩ : FR).valid := FR.mk_valid (by positivity)
  have hv2 : (⟨1, n ^ k⟩ : FR).valid := FR.mk_valid (by positivity)
  rw [FB.toCBall_mul (FB.realInterval_valid hv1 hv2) (FB.ofMu_valid _),
    FB.toCBall_realInterval hv1 hv2, b8_toCBall (j := n - 20) (by omega),
    show n - 20 + 20 = n by omega, FR.toRat_mk, FR.toRat_mk]
  push_cast; rfl

private lemma sumRoundFrom_toCBall (f : ℕ → FB) (g : ℕ → CBall) (hfv : ∀ j, (f j).valid) :
    ∀ k acc i, acc.valid → acc.toCBall = sumCBallRound g i →
      (∀ j, i ≤ j → j < i + k → (f j).toCBall = g j) →
      (sumRoundFrom f acc i k).toCBall = sumCBallRound g (i + k) := by
  intro k
  induction k with
  | zero => intro acc i _ hacc _; rw [sumRoundFrom_zero]; exact hacc
  | succ k ih =>
    intro acc i haccV haccE hfg
    rw [sumRoundFrom_succ, show i + (k + 1) = i + 1 + k by omega]
    refine ih ((acc.add (f i)).round) (i + 1) (FB.round_valid _) ?_
      (fun j hj1 hj2 ↦ hfg j (by omega) (by omega))
    rw [FB.toCBall_round (FB.add_valid haccV (hfv i)), FB.toCBall_add haccV (hfv i),
      haccE, hfg i (le_refl i) (by omega), ← sumCBallRound_succ]

/-- Verified `s2ExBT` checkpoint evaluation up to `i ≤ 20`. -/
lemma s2ExBT_toCBall (i : ℕ) (hi : i ≤ 20) :
    (FB.ofMu (BT.get 5 s2ExBT i)).toCBall =
      sumCBallRound (fun j ↦ extraTermBall (j + 20) 2) (4 * i) := by
  induction i with
  | zero =>
    rw [s2ExBT_0_eq, FB.toCBall_ofMu]; norm_num [sumCBallRound_zero]
  | succ i ih =>
    rw [← s2ExBT_step (by omega), sumRoundFrom_toCBall _ _ (fun _ ↦ extraTermFB_valid _ _)
      4 _ (4 * i) (FB.ofMu_valid _) (ih (by omega))
      (fun j hj1 hj2 ↦ extraTermFB_toCBall (by omega) (by omega))]
    congr 1

/-- Verified `s3ExBT` checkpoint evaluation up to `i ≤ 20`. -/
lemma s3ExBT_toCBall (i : ℕ) (hi : i ≤ 20) :
    (FB.ofMu (BT.get 5 s3ExBT i)).toCBall =
      sumCBallRound (fun j ↦ extraTermBall (j + 20) 3) (4 * i) := by
  induction i with
  | zero =>
    rw [s3ExBT_0_eq, FB.toCBall_ofMu]; norm_num [sumCBallRound_zero]
  | succ i ih =>
    rw [← s3ExBT_step (by omega), sumRoundFrom_toCBall _ _ (fun _ ↦ extraTermFB_valid _ _)
      4 _ (4 * i) (FB.ofMu_valid _) (ih (by omega))
      (fun j hj1 hj2 ↦ extraTermFB_toCBall (by omega) (by omega))]
    congr 1

private lemma sum20BT_toCBall {k : ℕ} (hk0 : 2 ≤ k) (hk1 : k < 26) :
    ∀ i : ℕ, i < 5 →
      (FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5 + i))).toCBall =
        sumCBallRound (fun n ↦ deltaCpowBall n k) (4 * (i + 1)) := by
  intro i hi
  induction i with
  | zero =>
    rw [Nat.add_zero, ← sum20BT_zero_step hk0 hk1,
      sumRoundFrom_toCBall _ (fun n ↦ deltaCpowBall n k) (fun n ↦ deltaCpowFB_valid n k)
        4 _ 0 (FB.ofMu_valid _) (by rw [FB.toCBall_ofMu]; norm_num [sumCBallRound_zero])
        (fun j hj1 hj2 ↦ deltaCpowFB_toCBall (by omega))]
  | succ i ih =>
    rw [← sum20BT_succ_step hk0 hk1 (by omega),
      sumRoundFrom_toCBall _ (fun n ↦ deltaCpowBall n k) (fun n ↦ deltaCpowFB_valid n k)
        4 _ (4 * (i + 1)) (FB.ofMu_valid _) (ih (by omega))
        (fun j hj1 hj2 ↦ deltaCpowFB_toCBall (by omega))]
    congr 1

private lemma truncRat_eq_self_of_mul {q : ℚ} (hq : ∃ c : ℤ, q * 1000000 = c) :
    truncRat q = q := by
  rcases hq with ⟨c, hc⟩
  rw [truncRat_def, floorRat_def, ceilRat_def]
  split_ifs
  · rw [hc, Int.floor_intCast]; linarith
  · rw [hc, Int.ceil_intCast]; linarith

private lemma ceilRat_eq_self_of_mul {q : ℚ} (hq : ∃ c : ℤ, q * 1000000 = c) :
    ceilRat q = q := by
  rcases hq with ⟨c, hc⟩
  rw [ceilRat_def, hc, Int.ceil_intCast]; linarith

private lemma round_eq_of_mul (b : CBall)
    (hr : ∃ c : ℤ, b.re * 1000000 = c)
    (hi : ∃ c : ℤ, b.im * 1000000 = c)
    (hd : ∃ c : ℤ, b.rad * 1000000 = c) :
    b.round = b := by
  rw [CBall.round_def]
  dsimp only
  rw [truncRat_eq_self_of_mul hr, truncRat_eq_self_of_mul hi, sub_self, sub_self]
  norm_num [ceilRat_eq_self_of_mul hd]

private lemma truncRat_mul_1e6 (q : ℚ) : ∃ c : ℤ, truncRat q * 1000000 = c := by
  rw [truncRat_def, floorRat_def, ceilRat_def]
  split_ifs
  · exact ⟨⌊q * 1000000⌋, by ring⟩
  · exact ⟨⌈q * 1000000⌉, by ring⟩

private lemma ceilRat_mul_1e6 (q : ℚ) : ∃ c : ℤ, ceilRat q * 1000000 = c := by
  rw [ceilRat_def]
  exact ⟨⌈q * 1000000⌉, by ring⟩

private lemma deltaCpowBall_zero_mul (k : ℕ) :
    ∃ k1 k2 k3 : ℤ,
      (deltaCpowBall 0 k).re * 1000000 = k1 ∧
      (deltaCpowBall 0 k).im * 1000000 = k2 ∧
      (deltaCpowBall 0 k).rad * 1000000 = k3 := by
  rw [deltaCpowBall_def, CBall.mul_def, CBall.round_def]
  dsimp only
  exact ⟨_, _, _, (truncRat_mul_1e6 _).choose_spec, (truncRat_mul_1e6 _).choose_spec,
    (ceilRat_mul_1e6 _).choose_spec⟩

private lemma truncRat_eq_zero_of_abs_lt {q : ℚ} (hq : |q| < 1 / 1000000) : truncRat q = 0 := by
  rw [truncRat_def, floorRat_def, ceilRat_def]
  rcases abs_lt.mp hq with ⟨h1, h2⟩
  split_ifs
  · have hf : ⌊q * 1000000⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hf]; norm_num
  · have hc : ⌈q * 1000000⌉ = 0 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hc]; norm_num

private lemma ceilRat_eq_one_millionth {q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000000) :
    ceilRat q = 1 / 1000000 := by
  rw [ceilRat_def]
  have hc : ⌈q * 1000000⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hc]; norm_num

private lemma sqrtUp_tiny_le {q : ℚ} (hq1 : q ≤ 1 / 1000000000000) :
    0 ≤ sqrtUp q ∧ sqrtUp q ≤ 1 / 1000000 := by
  rw [sqrtUp_def]
  by_cases h0 : q ≤ 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, hq1, ↓reduceIte]
    constructor <;> norm_num

private lemma csTable_norm_bound (n : ℕ) (hn : n < 20) :
    let b := csTable n
    |b.re| ≤ 1 ∧ |b.im| ≤ 1 ∧ 0 ≤ b.rad ∧ b.rad ≤ 1 / 20 ∧
      0 < sqrtUp (b.re ^ 2 + b.im ^ 2) ∧ sqrtUp (b.re ^ 2 + b.im ^ 2) ≤ 2 := by
  interval_cases n <;> simp only [csTable_def, cs0_eq, cs1_eq, cs2_eq, cs3_eq, cs4_eq, cs5_eq,
    cs6_eq, cs7_eq, cs8_eq, cs9_eq, cs10_eq, cs11_eq, cs12_eq, cs13_eq, cs14_eq, cs15_eq,
    cs16_eq, cs17_eq, cs18_eq, cs19_eq] <;>
    norm_num [sqrtUp_def, heronStep_def, sqrtSeed_def, ceilRat_def]

private lemma deltaRat_ordered (n : ℕ) (hn : n < 20) :
    0 < (deltaRat n).1 ∧ (deltaRat n).1 < (deltaRat n).2 := by
  interval_cases n <;> (rw [deltaRat_def]; norm_num)

private lemma deltaCpowBall_tiny_one_le {n k : ℕ} (hn1 : 1 ≤ n) (hn20 : n < 20) (hk : 26 ≤ k) :
    deltaCpowBall n k = ⟨0, 0, 1 / 1000000⟩ := by
  obtain ⟨hd1_pos, hd1_lt⟩ := deltaRat_ordered n hn20
  have hd2_pos : 0 < (deltaRat n).2 := hd1_pos.trans hd1_lt
  have hhi_le : (deltaRat n).1⁻¹ ^ k ≤ 1 / 10000000 := by
    have h1 : (deltaRat n).1⁻¹ ≤ (deltaRat 1).1⁻¹ := by
      interval_cases n <;> simp only [deltaRat_def] <;> norm_num
    have h0 : 0 ≤ (deltaRat n).1⁻¹ := inv_nonneg.mpr hd1_pos.le
    have h_pow26 : (deltaRat 1).1⁻¹ ^ k ≤ (deltaRat 1).1⁻¹ ^ 26 := by
      refine pow_le_pow_of_le_one (by rw [deltaRat_def]; norm_num) ?_ hk
      rw [deltaRat_def]; norm_num
    have h_le : (deltaRat 1).1⁻¹ ^ 26 ≤ 1 / 10000000 := by
      rw [deltaRat_def]; norm_num
    exact (pow_le_pow_left₀ h0 h1 k).trans (h_pow26.trans h_le)
  have hlo_lt_hi : (deltaRat n).2⁻¹ ^ k < (deltaRat n).1⁻¹ ^ k :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ hd2_pos hd1_pos).mpr hd1_lt)
      (inv_nonneg.mpr hd2_pos.le) (by omega)
  set lo := (deltaRat n).2⁻¹ ^ k
  set hi := (deltaRat n).1⁻¹ ^ k
  have ha_re0 : 0 < (lo + hi) / 2 := by
    have : 0 ≤ lo := pow_nonneg (inv_nonneg.mpr hd2_pos.le) k
    linarith
  have ha_re1 : (lo + hi) / 2 ≤ 1 / 10000000 := by linarith
  have ha_rad0 : 0 < (hi - lo) / 2 := by linarith
  have ha_rad1 : (hi - lo) / 2 ≤ 1 / 20000000 := by
    have : 0 ≤ lo := pow_nonneg (inv_nonneg.mpr hd2_pos.le) k
    linarith
  obtain ⟨hbre, hbim, hbrad0, hbrad1, hc20, hc21⟩ := csTable_norm_bound n hn20
  rw [deltaCpowBall_def]
  dsimp only
  rw [realIntervalBall_def, CBall.mul_def, CBall.round_def]
  dsimp only
  have hc1_bounds := sqrtUp_tiny_le (q := ((lo + hi) / 2) ^ 2 + (0 : ℚ) ^ 2) (by nlinarith)
  set b := csTable n
  have hre_abs : |((lo + hi) / 2) * b.re - 0 * b.im| < 1 / 1000000 := by
    rw [zero_mul, sub_zero, abs_mul, abs_of_pos ha_re0]
    nlinarith [abs_nonneg b.re]
  have him_abs : |((lo + hi) / 2) * b.im + 0 * b.re| < 1 / 1000000 := by
    rw [zero_mul, add_zero, abs_mul, abs_of_pos ha_re0]
    nlinarith [abs_nonneg b.im]
  rw [truncRat_eq_zero_of_abs_lt hre_abs, truncRat_eq_zero_of_abs_lt him_abs]
  have hrad_pos : 0 < sqrtUp (((lo + hi) / 2) ^ 2 + 0 ^ 2) * b.rad +
      sqrtUp (b.re ^ 2 + b.im ^ 2) * ((hi - lo) / 2) + ((hi - lo) / 2) * b.rad +
      (|(lo + hi) / 2 * b.re - 0 * b.im - 0| + |(lo + hi) / 2 * b.im + 0 * b.re - 0|) := by
    have h1 : 0 ≤ sqrtUp (((lo + hi) / 2) ^ 2 + 0 ^ 2) * b.rad := mul_nonneg hc1_bounds.1 hbrad0
    have h2 : 0 < sqrtUp (b.re ^ 2 + b.im ^ 2) * ((hi - lo) / 2) := mul_pos hc20 ha_rad0
    have h3 : 0 ≤ ((hi - lo) / 2) * b.rad := mul_nonneg ha_rad0.le hbrad0
    have h4 : 0 ≤ |(lo + hi) / 2 * b.re - 0 * b.im - 0| +
        |(lo + hi) / 2 * b.im + 0 * b.re - 0| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hrad_le : sqrtUp (((lo + hi) / 2) ^ 2 + 0 ^ 2) * b.rad +
      sqrtUp (b.re ^ 2 + b.im ^ 2) * ((hi - lo) / 2) + ((hi - lo) / 2) * b.rad +
      (|(lo + hi) / 2 * b.re - 0 * b.im - 0| + |(lo + hi) / 2 * b.im + 0 * b.re - 0|) ≤
      1 / 1000000 := by
    have h1 : sqrtUp (((lo + hi) / 2) ^ 2 + 0 ^ 2) * b.rad ≤ (1 / 1000000) * (1 / 20) :=
      mul_le_mul hc1_bounds.2 hbrad1 hbrad0 (by norm_num)
    have h2 : sqrtUp (b.re ^ 2 + b.im ^ 2) * ((hi - lo) / 2) ≤ 2 * (1 / 20000000) :=
      mul_le_mul hc21 ha_rad1 ha_rad0.le (by norm_num)
    have h3 : ((hi - lo) / 2) * b.rad ≤ (1 / 20000000) * (1 / 20) :=
      mul_le_mul ha_rad1 hbrad1 hbrad0 (by norm_num)
    have h4 : |(lo + hi) / 2 * b.re - 0 * b.im - 0| ≤ 1 / 10000000 := by
      rw [sub_zero, zero_mul, sub_zero, abs_mul, abs_of_pos ha_re0]; nlinarith
    have h5 : |(lo + hi) / 2 * b.im + 0 * b.re - 0| ≤ 1 / 10000000 := by
      rw [sub_zero, zero_mul, add_zero, abs_mul, abs_of_pos ha_re0]; nlinarith
    linarith
  rw [ceilRat_eq_one_millionth hrad_pos hrad_le]

private lemma sumCBallRound_tiny_tail {k : ℕ} (hk : 26 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 20 →
      sumCBallRound (fun n ↦ deltaCpowBall n k) m =
        ⟨(deltaCpowBall 0 k).re, (deltaCpowBall 0 k).im,
          (deltaCpowBall 0 k).rad + ((m - 1 : ℕ) : ℚ) / 1000000⟩ := by
  intro m hm1 hm20
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [sumCBallRound_succ, sumCBallRound_zero, CBall.add_def]
      dsimp only
      rw [zero_add, zero_add, zero_add]
      obtain ⟨k1, k2, k3, h1, h2, h3⟩ := deltaCpowBall_zero_mul k
      simpa using round_eq_of_mul (deltaCpowBall 0 k) ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩
    · have ih' := ih hmpos (by omega)
      rw [sumCBallRound_succ, ih', deltaCpowBall_tiny_one_le hmpos (by omega) hk, CBall.add_def]
      dsimp only
      rw [add_zero, add_zero]
      obtain ⟨k1, k2, k3, h1, h2, h3⟩ := deltaCpowBall_zero_mul k
      have hr : ∃ c : ℤ, ((deltaCpowBall 0 k).re) * 1000000 = c := ⟨k1, h1⟩
      have hi : ∃ c : ℤ, ((deltaCpowBall 0 k).im) * 1000000 = c := ⟨k2, h2⟩
      have hd : ∃ c : ℤ,
          ((deltaCpowBall 0 k).rad + ((m - 1 : ℕ) : ℚ) / 1000000 + 1 / 1000000) * 1000000 = c := by
        refine ⟨k3 + ((m - 1 : ℕ) : ℤ) + 1, ?_⟩
        push_cast; linarith
      rw [round_eq_of_mul
        ⟨(deltaCpowBall 0 k).re, (deltaCpowBall 0 k).im,
          (deltaCpowBall 0 k).rad + ((m - 1 : ℕ) : ℚ) / 1000000 + 1 / 1000000⟩ hr hi hd]
      have hcast : (((m - 1 : ℕ) : ℚ) / 1000000 + 1 / 1000000) = ((m : ℚ) / 1000000) := by
        have hsub : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel hmpos
        linarith
      rw [add_assoc, hcast]
      rfl

/-- Agreement between `(sum20At k).toCBall` and `sumCBallRound (deltaCpowBall · k) 20`
for `k ≥ 2`. -/
lemma sum20At_toCBall {k : ℕ} (hk : 2 ≤ k) :
    (sum20At k).toCBall = sumCBallRound (fun n ↦ deltaCpowBall n k) 20 := by
  by_cases h26 : k < 26
  · rw [sum20At_lt h26]
    exact sum20BT_toCBall hk h26 4 (by omega)
  · rw [sum20At_ge (not_lt.mp h26), sumCBallRound_tiny_tail (not_lt.mp h26) 20 (by omega) le_rfl,
      FB.toCBall_mk]
    have hd0 := deltaCpowFB_toCBall (n := 0) (k := k) (by omega)
    have hre : (deltaCpowFB 0 k).re.toRat = (deltaCpowBall 0 k).re := congrArg CBall.re hd0
    have him : (deltaCpowFB 0 k).im.toRat = (deltaCpowBall 0 k).im := congrArg CBall.im hd0
    have hrad : (deltaCpowFB 0 k).rad.toRat = (deltaCpowBall 0 k).rad := congrArg CBall.rad hd0
    rw [hre, him, FR.toRat_add (deltaCpowFB_valid 0 k).2.2 (FR.mk_valid (by norm_num)),
      hrad, FR.toRat_mk]
    congr 1

/-- Agreement between `(fFullFB k).toCBall` and `fFullBall k` for `k ≥ 2`. -/
lemma fFullFB_toCBall {k : ℕ} (hk : 2 ≤ k) : (fFullFB k).toCBall = fFullBall k := by
  rw [fFullFB_def, FB.toCBall_mk, fFullBall_def, CBall.add_def]
  have hs := sum20At_toCBall hk
  rw [FB.toCBall_def] at hs
  have h1 : (sum20At k).re.toRat = (sumCBallRound (fun n ↦ deltaCpowBall n k) 20).re :=
    congrArg CBall.re hs
  have h2 : (sum20At k).im.toRat = (sumCBallRound (fun n ↦ deltaCpowBall n k) 20).im :=
    congrArg CBall.im hs
  have h3 : (sum20At k).rad.toRat = (sumCBallRound (fun n ↦ deltaCpowBall n k) 20).rad :=
    congrArg CBall.rad hs
  have hv42 : (⟨42, 15 ^ k⟩ : FR).valid := FR.mk_valid (by positivity)
  rw [h1, h2, FR.toRat_add (sum20At_valid k).2.2 hv42, h3, FR.toRat_mk]
  have hr42 : ((42 : ℤ) : ℚ) / ((15 ^ k : ℕ) : ℚ) = 42 / (15 ^ k : ℚ) := by push_cast; rfl
  rw [hr42, add_zero, add_zero]

/-- Tight 100-term rational disk enclosing `dirichletF (2 + thetaPole)`. -/
def fTwoFullBall : CBall :=
  ((sumCBallRound (fun n ↦ deltaCpowBall n 2) 20).add
    (sumCBallRound (fun j ↦ extraTermBall (j + 20) 2) 80)).add ⟨0, 0, 1 / 99⟩

/-- Explicit decomposition of `fTwoFullBall`. -/
lemma fTwoFullBall_eq : fTwoFullBall =
    ((sumCBallRound (fun n ↦ deltaCpowBall n 2) 20).add
      (sumCBallRound (fun j ↦ extraTermBall (j + 20) 2) 80)).add ⟨0, 0, 1 / 99⟩ := by
  dsimp [fTwoFullBall]

/-- Exact rational disk value matching `fTwoFullBall`. -/
lemma fTwoFullBall_val : fTwoFullBall = f2FB_exact.toCBall := by
  rw [fTwoFullBall_eq, ← sum20At_toCBall (k := 2) (by omega), ← s2ExBT_toCBall 20 le_rfl,
    sum20At_lt (by omega), sum20BT_2_eq, s2ExBT_20_eq, FB.toCBall_ofMu, FB.toCBall_ofMu,
    f2FB_exact_toCBall]
  norm_num [CBall.add_def]

/-- Tight 100-term rational disk enclosing `dirichletF (3 + thetaPole)`. -/
def fThreeFullBall : CBall :=
  ((sumCBallRound (fun n ↦ deltaCpowBall n 3) 20).add
    (sumCBallRound (fun j ↦ extraTermBall (j + 20) 3) 80)).add ⟨0, 0, 1 / 10000⟩

/-- Explicit decomposition of `fThreeFullBall`. -/
lemma fThreeFullBall_eq : fThreeFullBall =
    ((sumCBallRound (fun n ↦ deltaCpowBall n 3) 20).add
      (sumCBallRound (fun j ↦ extraTermBall (j + 20) 3) 80)).add ⟨0, 0, 1 / 10000⟩ := by
  dsimp [fThreeFullBall]

/-- Exact rational disk value matching `fThreeFullBall`. -/
lemma fThreeFullBall_val : fThreeFullBall = f3FB_exact.toCBall := by
  rw [fThreeFullBall_eq, ← sum20At_toCBall (k := 3) (by omega), ← s3ExBT_toCBall 20 le_rfl,
    sum20At_lt (by omega), sum20BT_3_eq, s3ExBT_20_eq, FB.toCBall_ofMu, FB.toCBall_ofMu,
    f3FB_exact_toCBall]
  norm_num [CBall.add_def]

end Papers.arxiv_2106_05672

end
