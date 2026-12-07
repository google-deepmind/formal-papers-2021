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

public import Papers.arxiv_2106_05672.ShiftedPoleBridge

/-!
# Tight 100-Term Rational Disk Enclosures Along the Shifted Pole Tower

This internal helper module defines `fOneFullBall` and `rhsS1FullBall` along
`thetaPole = (π / log β) * i`, proves containment of `(delta (n + 1)) ^ (-(k + thetaPole))` in
`extraTermBall n k` for `20 ≤ n < 100` (`extraTermBall_spec`), and establishes the rational lower
bound `0 < rhsS1FullBall.im - rhsS1FullBall.rad` (`rhsS1FullBall_im_sub_rad_pos`) via the verified
checkpoint trees from `Papers.arxiv_2106_05672.ShiftedPoleBridge`.
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Real
open Complex

private lemma rpAt_toCBall (m : ℕ) : (rpAt m).toCBall = rPowBall m := by
  have h41 : ∀ n ≤ 41, (rpAt n).toCBall = rPowBall n := by
    intro n hn
    induction n with
    | zero =>
      rw [rpAt_lt (by omega), rpBT_0_eq, FB.toCBall_ofMu, rPowBall_zero]; norm_num
    | succ n ih =>
      rw [rpAt_lt (by omega), ← rpBT_step (by omega),
        FB.toCBall_mul (FB.ofMu_valid _) betaDivS5_valid, ← rpAt_lt (by omega), ih (by omega),
        betaDivS5_toCBall, rPowBall_succ]
  by_cases hm : m < 42
  · exact h41 m (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 41 ≤ m by omega)
    have htail : ∀ j, rPowBall (41 + j) = (FB.ofMu (0, 0, 3)).toCBall := by
      intro j
      induction j with
      | zero =>
        rw [Nat.add_zero, ← h41 41 le_rfl, rpAt_lt (by omega), rpBT_41_eq]
      | succ j ihj =>
        rw [show 41 + (j + 1) = (41 + j) + 1 by omega, rPowBall_succ, ihj,
          ← betaDivS5_toCBall, ← FB.toCBall_mul (FB.ofMu_valid _) betaDivS5_valid, rpBT_41_fix]
    rw [htail d, rpAt_ge (not_lt.mp hm)]

private lemma chStep_toCBall {z ch : FB} (hz : z.valid) (hch : ch.valid) (m : ℕ) :
    (chStep z ch m).toCBall =
      (ch.toCBall).mul ((z.toCBall.sub ⟨(m : ℚ), 0, 0⟩).smulRat (1 / ((m + 1 : ℕ) : ℚ))) := by
  rw [chStep_def]
  have hmV : (⟨(m : ℤ), 1⟩ : FR).valid := FR.mk_valid Nat.one_pos
  have hmFB : (⟨⟨(m : ℤ), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩ : FB).valid :=
    FB.mk_valid hmV Nat.one_pos Nat.one_pos
  have hnumV : (z.sub ⟨⟨(m : ℤ), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩).valid := FB.sub_valid hz hmFB
  have hm1V : (⟨1, m + 1⟩ : FR).valid := FR.mk_valid (Nat.succ_pos m)
  rw [FB.toCBall_mul hch (FB.smulRat_valid hm1V hnumV), FB.toCBall_smulRat,
    FB.toCBall_sub hz hmFB]
  have h1 : (⟨⟨(m : ℤ), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩ : FB).toCBall = ⟨(m : ℚ), 0, 0⟩ := by
    rw [FB.toCBall_mk, FR.toRat_mk, FR.toRat_mk]; norm_num
  have h2 : (⟨1, m + 1⟩ : FR).toRat = 1 / ((m + 1 : ℕ) : ℚ) := by
    rw [FR.toRat_mk, Int.cast_one]
  rw [h1, h2]

private lemma ch1BT_toCBall (m : ℕ) (hm : m ≤ 90) :
    (FB.ofMu (BT.get 7 ch1BT m)).toCBall =
      chooseBall ((⟨-1, 0, 0⟩ : CBall).sub thetaBall) m := by
  induction m with
  | zero =>
    rw [ch1BT_0_eq, FB.toCBall_ofMu, chooseBall_zero]; norm_num
  | succ m ih =>
    rw [← ch1BT_step (by omega), chStep_toCBall z1FB_valid (FB.ofMu_valid _) m,
      z1FB_toCBall, ih (by omega), ← chooseBall_succ]

private lemma ch0BT_toCBall (j : ℕ) (hj : j < 80) :
    (FB.ofMu (BT.get 7 ch0BT j)).toCBall =
      chooseBall ((⟨1, 0, 0⟩ : CBall).sub thetaBall) (j + 1) := by
  induction j with
  | zero =>
    rw [← ch0BT_zero_step, chStep_toCBall z0FB_valid (FB.ofMu_valid _) 0,
      z0FB_toCBall, chooseBall_succ, chooseBall_zero]
    congr 2; rw [FB.toCBall_ofMu]; norm_num
  | succ j ih =>
    rw [← ch0BT_succ_step (by omega), chStep_toCBall z0FB_valid (FB.ofMu_valid _) (j + 1),
      z0FB_toCBall, ih (by omega), ← chooseBall_succ]

private lemma fn1FB_toCBall (m : ℕ) :
    (fn1FB m).toCBall =
      if m = 0 then fTwoFullBall else if m = 1 then fThreeFullBall else fFullBall (m + 2) := by
  rw [fn1FB_def]
  split_ifs with h0 h1
  · exact fTwoFullBall_val.symm
  · exact fThreeFullBall_val.symm
  · exact fFullFB_toCBall (by omega)

private lemma fn0FB_toCBall {m : ℕ} (hm : 1 ≤ m) :
    (fn0FB m).toCBall =
      if m = 1 then f1FB_exact.toCBall else if m = 2 then fTwoFullBall else
        if m = 3 then fThreeFullBall else fFullBall m := by
  rw [fn0FB_def]
  split_ifs with h1 h2 h3
  · rfl
  · exact fTwoFullBall_val.symm
  · exact fThreeFullBall_val.symm
  · exact fFullFB_toCBall (by omega)

private lemma acc1aBT_toCBall (k : ℕ) (hk : k < 45) :
    (FB.ofMu (BT.get 6 acc1aBT k)).toCBall =
      sumCBallRound (fun j ↦
        ((rPowBall (j + 1)).mul
          (chooseBall ((⟨-1, 0, 0⟩ : CBall).sub thetaBall) (j + 1))).mul
          (if j = 0 then fTwoFullBall else if j = 1 then fThreeFullBall else fFullBall (j + 2)))
        (k + 1) := by
  induction k with
  | zero =>
    rw [← acc1aBT_zero_step,
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _),
      FB.toCBall_mul (FB.mul_valid _ _) (fn1FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch1BT_toCBall 1 (by omega), fn1FB_toCBall, FB.toCBall_ofMu]
    norm_num [sumCBallRound_succ, sumCBallRound_zero]
  | succ k ih =>
    rw [← acc1aBT_succ_step (by omega),
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _), ih (by omega),
      FB.toCBall_mul (FB.mul_valid _ _) (fn1FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch1BT_toCBall (k + 2) (by omega), fn1FB_toCBall]
    rfl

private lemma acc1bBT_toCBall (k : ℕ) (hk : k < 45) :
    (FB.ofMu (BT.get 6 acc1bBT k)).toCBall =
      sumCBallRound (fun j ↦
        ((rPowBall (45 + j + 1)).mul
          (chooseBall ((⟨-1, 0, 0⟩ : CBall).sub thetaBall) (45 + j + 1))).mul
          (if 45 + j = 0 then fTwoFullBall else if 45 + j = 1 then fThreeFullBall else
            fFullBall (45 + j + 2)))
        (k + 1) := by
  induction k with
  | zero =>
    rw [← acc1bBT_zero_step,
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _),
      FB.toCBall_mul (FB.mul_valid _ _) (fn1FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch1BT_toCBall (45 + 0 + 1) (by omega), fn1FB_toCBall, FB.toCBall_ofMu]
    norm_num [sumCBallRound_succ, sumCBallRound_zero]
  | succ k ih =>
    rw [← acc1bBT_succ_step (by omega),
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _), ih (by omega),
      FB.toCBall_mul (FB.mul_valid _ _) (fn1FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch1BT_toCBall (45 + (k + 1) + 1) (by omega), fn1FB_toCBall]
    simp only [show 45 + (k + 1) = 45 + k + 1 by omega]
    rfl

private lemma acc0aBT_toCBall (k : ℕ) (hk : k < 40) :
    (FB.ofMu (BT.get 6 acc0aBT k)).toCBall =
      sumCBallRound (fun j ↦
        ((rPowBall (1 + j + 1)).mul
          (chooseBall ((⟨1, 0, 0⟩ : CBall).sub thetaBall) (1 + j + 1))).mul
          (if 1 + j = 1 then f1FB_exact.toCBall else if 1 + j = 2 then fTwoFullBall else
            if 1 + j = 3 then fThreeFullBall else fFullBall (1 + j)))
        (k + 1) := by
  induction k with
  | zero =>
    rw [← acc0aBT_zero_step,
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _),
      FB.toCBall_mul (FB.mul_valid _ _) (fn0FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch0BT_toCBall 1 (by omega), fn0FB_toCBall (by omega), FB.toCBall_ofMu]
    norm_num [sumCBallRound_succ, sumCBallRound_zero]
  | succ k ih =>
    rw [← acc0aBT_succ_step (by omega),
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _), ih (by omega),
      FB.toCBall_mul (FB.mul_valid _ _) (fn0FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch0BT_toCBall (1 + (k + 1)) (by omega), fn0FB_toCBall (by omega)]
    simp only [show 1 + (k + 1) = 1 + k + 1 by omega]
    rfl

private lemma acc0bBT_toCBall (k : ℕ) (hk : k < 39) :
    (FB.ofMu (BT.get 6 acc0bBT k)).toCBall =
      sumCBallRound (fun j ↦
        ((rPowBall (41 + j + 1)).mul
          (chooseBall ((⟨1, 0, 0⟩ : CBall).sub thetaBall) (41 + j + 1))).mul
          (if 41 + j = 1 then f1FB_exact.toCBall else if 41 + j = 2 then fTwoFullBall else
            if 41 + j = 3 then fThreeFullBall else fFullBall (41 + j)))
        (k + 1) := by
  induction k with
  | zero =>
    rw [← acc0bBT_zero_step,
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _),
      FB.toCBall_mul (FB.mul_valid _ _) (fn0FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch0BT_toCBall 41 (by omega), fn0FB_toCBall (by omega), FB.toCBall_ofMu]
    norm_num [sumCBallRound_succ, sumCBallRound_zero]
  | succ k ih =>
    rw [← acc0bBT_succ_step (by omega),
      FB.toCBall_round (FB.add_valid (FB.ofMu_valid _) (FB.mul_valid _ _)),
      FB.toCBall_add (FB.ofMu_valid _) (FB.mul_valid _ _), ih (by omega),
      FB.toCBall_mul (FB.mul_valid _ _) (fn0FB_valid _),
      FB.toCBall_mul (rpAt_valid _) (FB.ofMu_valid _),
      rpAt_toCBall, ch0BT_toCBall (41 + (k + 1)) (by omega), fn0FB_toCBall (by omega)]
    simp only [show 41 + (k + 1) = 41 + k + 1 by omega]
    rfl

private lemma iterStepBallFrom_tuple_eq (start : ℕ) (z : CBall) (f : ℕ → CBall) (K : ℕ) :
    iterStepBallFrom start z f K =
      (sumCBallRound (fun k ↦
        ((rPowBall (start + k + 1)).mul (chooseBall z (start + k + 1))).mul (f (start + k))) K,
        rPowBall (start + K), chooseBall z (start + K)) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [iterStepBallFrom_succ, ih]
    dsimp only
    rw [sumCBallRound_succ, ← rPowBall_succ, ← chooseBall_succ]
    simp only [Nat.add_assoc]

private lemma iterStepBallFrom_fst_eq (start : ℕ) (z : CBall) (f : ℕ → CBall) (K : ℕ) :
    (iterStepBallFrom start z f K).1 =
      sumCBallRound (fun k ↦
        ((rPowBall (start + k + 1)).mul (chooseBall z (start + k + 1))).mul (f (start + k))) K := by
  rw [iterStepBallFrom_tuple_eq]

/-- Rational disk enclosing `meroF (1 + thetaPole)`. -/
def fOneFullBall : CBall :=
  let z1 : CBall := (⟨-1, 0, 0⟩ : CBall).sub thetaBall
  let pref : CBall := realIntervalBall (16180335 / 10000000 - 2) (1618034 / 1000000 - 2)
  let cTerm : CBall := (realIntervalBall (16180335 / 10000000 - 1) (1618034 / 1000000 - 1)).mul
    (deltaCpowBall 0 1)
  let fn := fun m ↦ if m = 0 then fTwoFullBall else if m = 1 then fThreeFullBall else
    fFullBall (m + 2)
  let sumM : CBall :=
    (iterStepBallFrom 0 z1 fn 45).1.add (iterStepBallFrom 45 z1 fn 45).1
  (((pref.mul sumM).add cTerm).smulRat (1 / 2)).add ⟨0, 0, 1 / 500⟩

/-- Explicit decomposition of `fOneFullBall`. -/
lemma fOneFullBall_eq : fOneFullBall =
    ((((realIntervalBall (16180335 / 10000000 - 2) (1618034 / 1000000 - 2)).mul
        ((iterStepBallFrom 0 ((⟨-1, 0, 0⟩ : CBall).sub thetaBall)
            (fun m ↦ if m = 0 then fTwoFullBall else if m = 1 then fThreeFullBall else
              fFullBall (m + 2)) 45).1.add
          (iterStepBallFrom 45 ((⟨-1, 0, 0⟩ : CBall).sub thetaBall)
            (fun m ↦ if m = 0 then fTwoFullBall else if m = 1 then fThreeFullBall else
              fFullBall (m + 2)) 45).1)).add
      ((realIntervalBall (16180335 / 10000000 - 1) (1618034 / 1000000 - 1)).mul
        (deltaCpowBall 0 1))).smulRat (1 / 2)).add
    ⟨0, 0, 1 / 500⟩ := by
  dsimp [fOneFullBall]

private lemma fOneFullBall_val : fOneFullBall = f1FB_exact.toCBall := by
  rw [fOneFullBall_eq, iterStepBallFrom_fst_eq, iterStepBallFrom_fst_eq]
  simp only [Nat.zero_add]
  rw [← acc1aBT_toCBall 44 (by omega), ← acc1bBT_toCBall 44 (by omega),
    acc1aBT_44_eq, acc1bBT_44_eq, FB.toCBall_ofMu, FB.toCBall_ofMu, f1FB_exact_toCBall]
  norm_num [deltaCpowBall_def, deltaRat_def, csTable_def, cs0_eq, realIntervalBall_def,
    CBall.add_def, CBall.sub_def, CBall.smulRat_def, CBall.mul_def, CBall.round_def,
    sqrtUp_def, heronStep_def, sqrtSeed_def, floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk enclosing `funcEqRhsF 80 (-1 + thetaPole)`. -/
def rhsS1FullBall : CBall :=
  let z0 : CBall := (⟨1, 0, 0⟩ : CBall).sub thetaBall
  let bSq : CBall := realIntervalBall (16180335 / 10000000 + 1) (1618034 / 1000000 + 1)
  let negBDelta1 : CBall :=
    (realIntervalBall (-(1618034 / 1000000)) (-(16180335 / 10000000))).mul
      (realIntervalBall (1170820 / 1000000) (1170821 / 1000000))
  let cTerm : CBall := negBDelta1.mul (deltaCpowBall 0 0)
  let fn := fun m ↦ if m = 1 then fOneFullBall else if m = 2 then fTwoFullBall else
    if m = 3 then fThreeFullBall else fFullBall m
  let sumM : CBall := (iterStepBallFrom 1 z0 fn 40).1.add (iterStepBallFrom 41 z0 fn 39).1
  ((bSq.mul sumM).add cTerm).add ⟨0, 0, 1 / 10⟩

/-- Explicit decomposition of `rhsS1FullBall`. -/
lemma rhsS1FullBall_eq : rhsS1FullBall =
    (((realIntervalBall (16180335 / 10000000 + 1) (1618034 / 1000000 + 1)).mul
        ((iterStepBallFrom 1 ((⟨1, 0, 0⟩ : CBall).sub thetaBall)
            (fun m ↦ if m = 1 then fOneFullBall else if m = 2 then fTwoFullBall else
              if m = 3 then fThreeFullBall else fFullBall m) 40).1.add
          (iterStepBallFrom 41 ((⟨1, 0, 0⟩ : CBall).sub thetaBall)
            (fun m ↦ if m = 1 then fOneFullBall else if m = 2 then fTwoFullBall else
              if m = 3 then fThreeFullBall else fFullBall m) 39).1)).add
      (((realIntervalBall (-(1618034 / 1000000)) (-(16180335 / 10000000))).mul
        (realIntervalBall (1170820 / 1000000) (1170821 / 1000000))).mul (deltaCpowBall 0 0))).add
    ⟨0, 0, 1 / 10⟩ := by
  dsimp [rhsS1FullBall]

/-- Positivity of `rhsS1FullBall.im - rhsS1FullBall.rad`, separating `rhsS1FullBall` from `0`. -/
theorem rhsS1FullBall_im_sub_rad_pos : (0 : ℚ) < rhsS1FullBall.im - rhsS1FullBall.rad := by
  rw [rhsS1FullBall_eq, fOneFullBall_val, iterStepBallFrom_fst_eq, iterStepBallFrom_fst_eq,
    ← acc0aBT_toCBall 39 (by omega), ← acc0bBT_toCBall 38 (by omega),
    acc0aBT_39_eq, acc0bBT_38_eq, FB.toCBall_ofMu, FB.toCBall_ofMu]
  norm_num [deltaCpowBall_def, deltaRat_def, csTable_def, cs0_eq, realIntervalBall_def,
    CBall.add_def, CBall.sub_def, CBall.smulRat_def, CBall.mul_def, CBall.round_def,
    sqrtUp_def, heronStep_def, sqrtSeed_def, floorRat_def, ceilRat_def, truncRat_def]

private def exp8HiNum (a : ℕ) : ℕ :=
  322560 * 4000 ^ 8 +
  322560 * 4000 ^ 7 * a +
  161280 * 4000 ^ 6 * a ^ 2 +
  53760 * 4000 ^ 5 * a ^ 3 +
  13440 * 4000 ^ 4 * a ^ 4 +
  2688 * 4000 ^ 3 * a ^ 5 +
  448 * 4000 ^ 2 * a ^ 6 +
  64 * 4000 * a ^ 7 +
  9 * a ^ 8

private def exp8LoNum (a : ℕ) : ℕ :=
  322560 * 4000 ^ 8 +
  322560 * 4000 ^ 7 * a +
  161280 * 4000 ^ 6 * a ^ 2 +
  53760 * 4000 ^ 5 * a ^ 3 +
  13440 * 4000 ^ 4 * a ^ 4 +
  2688 * 4000 ^ 3 * a ^ 5 +
  448 * 4000 ^ 2 * a ^ 6 +
  64 * 4000 * a ^ 7

private def checkLogDiv16One (m : ℕ) : Bool :=
  let p := logDiv16Nat m
  let d := 322560 * 4000 ^ 8
  decide (p.1 ≤ 3000 ∧ p.2 ≤ 3000 ∧
    16 * (exp8HiNum p.1) ^ 4 ≤ m * d ^ 4 ∧ m * d ^ 4 ≤ 16 * (exp8LoNum p.2) ^ 4)

private theorem checkLogDiv16_all :
    checkRangeSplit 20 7 (fun m ↦ if m < 102 then checkLogDiv16One m else true) = true := by
  decide

private lemma exp8HiNum_eq (a : ℕ) :
    ((exp8HiNum a : ℚ) / (322560 * 4000 ^ 8 : ℚ)) =
      (∑ k ∈ Finset.range 8, (((a : ℚ) / 4000) ^ k / (Nat.factorial k : ℚ))) +
        (((a : ℚ) / 4000) ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)) := by
  dsimp [exp8HiNum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

private lemma exp8LoNum_eq (a : ℕ) :
    ((exp8LoNum a : ℚ) / (322560 * 4000 ^ 8 : ℚ)) =
      ∑ k ∈ Finset.range 8, (((a : ℚ) / 4000) ^ k / (Nat.factorial k : ℚ)) := by
  dsimp [exp8LoNum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

private lemma log_bounds_of_exp8 (lo hi m : ℕ) (hm : 0 < m)
    (hlo : lo ≤ 3000) (hhi : hi ≤ 3000)
    (hpow_lo : 16 * (exp8HiNum lo) ^ 4 ≤ m * (322560 * 4000 ^ 8) ^ 4)
    (hpow_hi : m * (322560 * 4000 ^ 8) ^ 4 ≤ 16 * (exp8LoNum hi) ^ 4) :
    (((lo : ℚ) / 1000 : ℚ) : ℝ) ≤ Real.log ((m : ℝ) / 16) ∧
      Real.log ((m : ℝ) / 16) ≤ (((hi : ℚ) / 1000 : ℚ) : ℝ) := by
  let d : ℚ := 322560 * 4000 ^ 8
  have hd : (0 : ℚ) < d := by norm_num [d]
  have h1 : (0 : ℚ) ≤ (lo : ℚ) / 1000 := by positivity
  have h2 : (lo : ℚ) / 1000 ≤ 3 := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hlo
  have h3 : (0 : ℚ) ≤ (hi : ℚ) / 1000 := by positivity
  have h4 : (hi : ℚ) / 1000 ≤ 3 := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hhi
  have h5q :
      (∑ k ∈ Finset.range 8, (((lo : ℚ) / 1000 / 4) ^ k / (Nat.factorial k : ℚ)) +
        ((lo : ℚ) / 1000 / 4) ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)) ^ 4 ≤ (m : ℚ) / 16 := by
    have heq : (lo : ℚ) / 1000 / 4 = (lo : ℚ) / 4000 := by ring
    rw [heq, ← exp8HiNum_eq, div_pow, div_le_div_iff₀ (pow_pos hd 4) (by norm_num)]
    have hpow_lo' : (exp8HiNum lo : ℚ) ^ 4 * 16 ≤ (m : ℚ) * d ^ 4 := by
      dsimp [d]
      exact_mod_cast (by linarith : exp8HiNum lo ^ 4 * 16 ≤ m * (322560 * 4000 ^ 8) ^ 4)
    exact hpow_lo'
  have h6q :
      (m : ℚ) / 16 ≤
        (∑ k ∈ Finset.range 8, (((hi : ℚ) / 1000 / 4) ^ k / (Nat.factorial k : ℚ))) ^ 4 := by
    have heq : (hi : ℚ) / 1000 / 4 = (hi : ℚ) / 4000 := by ring
    rw [heq, ← exp8LoNum_eq, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hd 4)]
    have hpow_hi' : (m : ℚ) * d ^ 4 ≤ (exp8LoNum hi : ℚ) ^ 4 * 16 := by
      dsimp [d]
      exact_mod_cast (by linarith : m * (322560 * 4000 ^ 8) ^ 4 ≤ exp8LoNum hi ^ 4 * 16)
    exact hpow_hi'
  have hm_pos : (0 : ℝ) < (m : ℝ) / 16 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have h5r : (((((lo : ℚ) / 1000 / 4 : ℚ) |> fun u ↦
      (∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ) +
        u ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)) ^ 4) : ℚ) : ℝ) ≤ (m : ℝ) / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr h5q
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  have h6r : (m : ℝ) / 16 ≤ (((((hi : ℚ) / 1000 / 4 : ℚ) |> fun u ↦
      (∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)) ^ 4) : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr h6q
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  exact log_bounds_of_exp hm_pos h1 h2 h3 h4 h5r h6r

private lemma log_sixteen_bounds :
    ((27725 / 10000 : ℚ) : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ ((27726 / 10000 : ℚ) : ℝ) := by
  refine log_bounds_of_exp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_
  · norm_num [Finset.sum_range_succ, Nat.factorial]
  · norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_div_sixteen_bounds {m : ℕ} (hm0 : 20 ≤ m) (hm1 : m < 102) :
    ((logDiv16Rat m).1 : ℝ) ≤ Real.log ((m : ℝ) / 16) ∧
      Real.log ((m : ℝ) / 16) ≤ ((logDiv16Rat m).2 : ℝ) := by
  have hm_chk := checkRangeSplit_spec checkLogDiv16_all m hm0 (by omega)
  simp only [hm1, ↓reduceIte, checkLogDiv16One, decide_eq_true_eq] at hm_chk
  rw [logDiv16Rat_def]
  exact log_bounds_of_exp8 (logDiv16Nat m).1 (logDiv16Nat m).2 m (by omega)
    hm_chk.1 hm_chk.2.1 hm_chk.2.2.1 hm_chk.2.2.2

private lemma log_nat_bounds {m : ℕ} (hm0 : 20 ≤ m) (hm1 : m < 102) :
    (((27725 / 10000 + (logDiv16Rat m).1 : ℚ)) : ℝ) ≤ Real.log (m : ℝ) ∧
      Real.log (m : ℝ) ≤ (((27726 / 10000 + (logDiv16Rat m).2 : ℚ)) : ℝ) := by
  obtain ⟨h16lo, h16hi⟩ := log_sixteen_bounds
  obtain ⟨hdlo, hdhi⟩ := log_div_sixteen_bounds hm0 hm1
  have hlog : Real.log ((m : ℝ) / 16) = Real.log (m : ℝ) - Real.log 16 :=
    Real.log_div (by positivity) (by norm_num)
  push_cast at h16lo h16hi hdlo hdhi ⊢
  constructor <;> linarith

/-- Containment of `(delta (n + 1)) ^ (-(k + thetaPole))` in `extraTermBall n k` for
`20 ≤ n < 100`. -/
theorem extraTermBall_spec {n : ℕ} (hn0 : 20 ≤ n) (hn1 : n < 100) (k : ℕ) :
    (extraTermBall n k).mem ((delta (n + 1) : ℂ) ^ (-((k : ℂ) + thetaPole))) := by
  have hd_pos : 0 < delta (n + 1) := delta_succ_pos n
  have hd0 : (delta (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hsplit : -((k : ℂ) + thetaPole) = (-(k : ℂ)) + (-thetaPole) := by ring
  rw [hsplit, Complex.cpow_add _ _ hd0, Complex.cpow_neg, Complex.cpow_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hd0,
    ← Complex.ofReal_log hd_pos.le]
  have harg : (Real.log (delta (n + 1)) : ℂ) * (-thetaPole) =
      ((-Real.log (delta (n + 1)) * (Real.pi / Real.log beta) : ℝ) : ℂ) * Complex.I := by
    rw [thetaPole_def]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hbounds := sub_one_lt_delta_and_lt_add_one (by omega : 1 ≤ n + 1)
  have hd_lo : (n : ℝ) ≤ delta (n + 1) := by push_cast at hbounds; linarith [hbounds.1]
  have hd_hi : delta (n + 1) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast at hbounds ⊢; linarith [hbounds.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr1 : ((1 / ((n + 2 : ℕ) : ℚ) ^ k : ℚ) : ℝ) ≤ (delta (n + 1) ^ k)⁻¹ := by
    push_cast; rw [one_div]
    have hd_hi' : delta (n + 1) ≤ (n : ℝ) + 2 := by push_cast at hd_hi; exact hd_hi
    exact (inv_le_inv₀ (by positivity) (pow_pos hd_pos k)).mpr
      (pow_le_pow_left₀ hd_pos.le hd_hi' k)
  have hr2 : (delta (n + 1) ^ k)⁻¹ ≤ ((1 / (n : ℚ) ^ k : ℚ) : ℝ) := by
    push_cast; rw [one_div]
    exact (inv_le_inv₀ (pow_pos hd_pos k) (pow_pos hn_pos k)).mpr
      (pow_le_pow_left₀ hn_pos.le hd_lo k)
  have hlog_lo : (((27725 / 10000 + (logDiv16Rat n).1 : ℚ)) : ℝ) ≤ Real.log (delta (n + 1)) :=
    (log_nat_bounds hn0 (by omega)).1.trans (Real.log_le_log hn_pos hd_lo)
  have hlog_hi :
      Real.log (delta (n + 1)) ≤ (((27726 / 10000 + (logDiv16Rat (n + 2)).2 : ℚ)) : ℝ) :=
    (Real.log_le_log hd_pos hd_hi).trans (log_nat_bounds (by omega) (by omega)).2
  obtain ⟨hthlo, hthhi⟩ := theta_im_bounds
  have hlog_nn : (0 : ℝ) ≤ (((27725 / 10000 + (logDiv16Rat n).1 : ℚ)) : ℝ) := by
    rw [logDiv16Rat_def]; positivity
  have hth_nn : (0 : ℝ) ≤ ((6527 / 1000 : ℚ) : ℝ) := by norm_num
  have ht1 : (((-(27726 / 10000 + (logDiv16Rat (n + 2)).2) * (6530 / 1000) : ℚ)) : ℝ) ≤
      -Real.log (delta (n + 1)) * (Real.pi / Real.log beta) := by
    push_cast at hlog_lo hlog_hi hthlo hthhi hlog_nn hth_nn ⊢; nlinarith
  have ht2 : -Real.log (delta (n + 1)) * (Real.pi / Real.log beta) ≤
      (((-(27725 / 10000 + (logDiv16Rat n).1) * (6527 / 1000) : ℚ)) : ℝ) := by
    push_cast at hlog_lo hlog_hi hthlo hthhi hlog_nn hth_nn ⊢; nlinarith
  rw [extraTermBall_def]
  exact CBall.mem_mul (realIntervalBall_spec hr1 hr2) (cosSinModBall_spec ht1 ht2)

end Papers.arxiv_2106_05672

end
