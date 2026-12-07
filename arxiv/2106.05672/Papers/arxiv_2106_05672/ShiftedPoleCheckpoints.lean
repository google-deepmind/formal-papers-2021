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

public import Papers.arxiv_2106_05672.ShiftedPoleTrees

/-!
# Verified Checkpoint Transitions for Shifted-Pole Disk Enclosures

This internal helper module defines fast `FB` evaluators along `1 + thetaPole` and
`-1 + thetaPole` and proves `decide`-verified single-step transition certificates connecting
adjacent entries of the checkpoint trees in `Papers.arxiv_2106_05672.ShiftedPoleTrees`.
-/

public section

namespace Papers.arxiv_2106_05672

/-- Fast `FB` enclosure of `(delta (n + 1)) ^ (-(k + thetaPole))` for `n < 20`. -/
def deltaCpowFB (n k : ℕ) : FB :=
  let d := deltaFR n
  let lo := (⟨d.2.d, Int.natAbs d.2.n⟩ : FR).pow k
  let hi := (⟨d.1.d, Int.natAbs d.1.n⟩ : FR).pow k
  (FB.realInterval lo hi).mul (FB.ofMu (BT.get 5 csBT (min n 19)))

/-- Fast Taylor disk enclosure of the un-doubled cosine/sine factor for `20 ≤ n < 100`. -/
def csSmallFor (n : ℕ) : FB :=
  let lLo := (⟨27725, 10000⟩ : FR).add (logDiv16FR n).1
  let lHi := (⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2
  let tLo := (⟨-lHi.n, lHi.d⟩ : FR).mul ⟨6530, 1000⟩
  let tHi := (⟨-lLo.n, lLo.d⟩ : FR).mul ⟨6527, 1000⟩
  let k := extraKShift n
  let piLo : FR := ⟨31415, 10000⟩
  let piHi : FR := ⟨31416, 10000⟩
  let shiftLo := (⟨2 * k, 1⟩ : FR).mul (if 0 ≤ k then piLo else piHi)
  let shiftHi := (⟨2 * k, 1⟩ : FR).mul (if 0 ≤ k then piHi else piLo)
  let uLo := (tLo.sub shiftHi).div ⟨256, 1⟩
  let uHi := (tHi.sub shiftLo).div ⟨256, 1⟩
  FB.cosSinSmall uLo uHi

/-- Rounded accumulation of `k` fast disks starting at index `i` from `acc`. -/
def sumRoundFrom (f : ℕ → FB) (acc : FB) : ℕ → ℕ → FB
  | _, 0 => acc
  | i, k + 1 => sumRoundFrom f ((acc.add (f i)).round) (i + 1) k

/-- Fast `FB` enclosure of `(delta (n + 1)) ^ (-(k + thetaPole))` for `20 ≤ n < 100`. -/
def extraTermFB (n k : ℕ) : FB :=
  let c := FB.ofMu (BT.get 7 b8BT (n - 20))
  (FB.realInterval ⟨1, (n + 2) ^ k⟩ ⟨1, n ^ k⟩).mul c

/-- Fast `FB` enclosure of the 20-term sum `sumCBallRound (deltaCpowBall · k) 20`. -/
def sum20At (k : ℕ) : FB :=
  if k < 26 then
    FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5 + 4))
  else
    let d0 := deltaCpowFB 0 k
    ⟨d0.re, d0.im, d0.rad.add ⟨19, 1000000⟩⟩

/-- Fast `FB` enclosure of `fFullBall k`. -/
def fFullFB (k : ℕ) : FB :=
  let s := sum20At k
  ⟨s.re, s.im, s.rad.add ⟨42, 15 ^ k⟩⟩

/-- Fast `FB` enclosure of `beta / √5`. -/
def betaDivS5 : FB := FB.realInterval ⟨16180335, 22360680⟩ ⟨16180340, 22360670⟩

/-- Fast `FB` enclosure of `-1 - thetaPole`. -/
def z1FB : FB := FB.ofMu (-1000000, -6528500, 1500)

/-- Fast `FB` enclosure of `1 - thetaPole`. -/
def z0FB : FB := FB.ofMu (1000000, -6528500, 1500)

/-- Exact fast rational disk matching `fTwoFullBall`. -/
def f2FB_exact : FB := ⟨⟨120347, 500000⟩, ⟨-442447, 1000000⟩, ⟨1580387, 49500000⟩⟩

/-- Exact fast rational disk matching `fThreeFullBall`. -/
def f3FB_exact : FB := ⟨⟨125611, 500000⟩, ⟨-53763, 125000⟩, ⟨1323, 250000⟩⟩

/-- Exact fast rational disk matching `fOneFullBall`. -/
def f1FB_exact : FB := ⟨⟨8663, 50000⟩, ⟨-793037, 2000000⟩, ⟨70863, 500000⟩⟩

/-- Fast `FB` term lookup for the `1 + thetaPole` functional-equation sum. -/
def fn1FB (m : ℕ) : FB :=
  if m = 0 then f2FB_exact else if m = 1 then f3FB_exact else fFullFB (m + 2)

/-- Fast `FB` term lookup for the `-1 + thetaPole` functional-equation sum. -/
def fn0FB (m : ℕ) : FB :=
  if m = 1 then f1FB_exact else if m = 2 then f2FB_exact else if m = 3 then f3FB_exact
  else fFullFB m

/-- Fast `FB` lookup for `(beta / √5) ^ m`, clamped at `m ≥ 42`. -/
def rpAt (m : ℕ) : FB := if m < 42 then FB.ofMu (BT.get 6 rpBT m) else FB.ofMu (0, 0, 3)

/-- Single generalized binomial recurrence step on `FB`. -/
def chStep (z ch : FB) (m : ℕ) : FB :=
  let num := z.sub ⟨⟨(m : ℤ), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
  ch.mul (num.smulRat ⟨1, m + 1⟩)

lemma deltaCpowFB_def (n k : ℕ) :
    deltaCpowFB n k =
      let d := deltaFR n
      (FB.realInterval ((⟨d.2.d, Int.natAbs d.2.n⟩ : FR).pow k)
        ((⟨d.1.d, Int.natAbs d.1.n⟩ : FR).pow k)).mul
        (FB.ofMu (BT.get 5 csBT (min n 19))) := by
  dsimp [deltaCpowFB]

lemma csSmallFor_def (n : ℕ) :
    csSmallFor n =
      let lLo := (⟨27725, 10000⟩ : FR).add (logDiv16FR n).1
      let lHi := (⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2
      let tLo := (⟨-lHi.n, lHi.d⟩ : FR).mul ⟨6530, 1000⟩
      let tHi := (⟨-lLo.n, lLo.d⟩ : FR).mul ⟨6527, 1000⟩
      let k := extraKShift n
      let piLo : FR := ⟨31415, 10000⟩
      let piHi : FR := ⟨31416, 10000⟩
      let shiftLo := (⟨2 * k, 1⟩ : FR).mul (if 0 ≤ k then piLo else piHi)
      let shiftHi := (⟨2 * k, 1⟩ : FR).mul (if 0 ≤ k then piHi else piLo)
      let uLo := (tLo.sub shiftHi).div ⟨256, 1⟩
      let uHi := (tHi.sub shiftLo).div ⟨256, 1⟩
      FB.cosSinSmall uLo uHi := by
  dsimp [csSmallFor]

lemma sumRoundFrom_zero (f : ℕ → FB) (acc : FB) (i : ℕ) :
    sumRoundFrom f acc i 0 = acc := by
  dsimp [sumRoundFrom]

lemma sumRoundFrom_succ (f : ℕ → FB) (acc : FB) (i k : ℕ) :
    sumRoundFrom f acc i (k + 1) = sumRoundFrom f ((acc.add (f i)).round) (i + 1) k := by
  dsimp [sumRoundFrom]

lemma extraTermFB_def (n k : ℕ) :
    extraTermFB n k =
      (FB.realInterval ⟨1, (n + 2) ^ k⟩ ⟨1, n ^ k⟩).mul
        (FB.ofMu (BT.get 7 b8BT (n - 20))) := by
  dsimp [extraTermFB]

lemma sum20At_lt {k : ℕ} (hk : k < 26) :
    sum20At k = FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5 + 4)) := by
  dsimp [sum20At]; exact ite_eq_left hk

lemma sum20At_ge {k : ℕ} (hk : 26 ≤ k) :
    sum20At k = ⟨(deltaCpowFB 0 k).re, (deltaCpowFB 0 k).im,
      (deltaCpowFB 0 k).rad.add ⟨19, 1000000⟩⟩ := by
  dsimp [sum20At]; exact ite_eq_right (not_lt.mpr hk)

lemma fFullFB_def (k : ℕ) :
    fFullFB k =
      ⟨(sum20At k).re, (sum20At k).im, (sum20At k).rad.add ⟨42, 15 ^ k⟩⟩ := by
  dsimp [fFullFB]

lemma fn1FB_def (m : ℕ) :
    fn1FB m =
      if m = 0 then f2FB_exact else if m = 1 then f3FB_exact else fFullFB (m + 2) := by
  dsimp [fn1FB]

lemma fn0FB_def (m : ℕ) :
    fn0FB m =
      if m = 1 then f1FB_exact else if m = 2 then f2FB_exact else if m = 3 then f3FB_exact
      else fFullFB m := by
  dsimp [fn0FB]

lemma rpAt_lt {m : ℕ} (hm : m < 42) : rpAt m = FB.ofMu (BT.get 6 rpBT m) := by
  dsimp [rpAt]; exact ite_eq_left hm

lemma rpAt_ge {m : ℕ} (hm : 42 ≤ m) : rpAt m = FB.ofMu (0, 0, 3) := by
  dsimp [rpAt]; exact ite_eq_right (not_lt.mpr hm)

lemma chStep_def (z ch : FB) (m : ℕ) :
    chStep z ch m =
      ch.mul ((z.sub ⟨⟨(m : ℤ), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩).smulRat ⟨1, m + 1⟩) := by
  dsimp [chStep]

lemma betaDivS5_toCBall : betaDivS5.toCBall = betaDivSqrtFiveBall := by
  dsimp [betaDivS5]
  rw [betaDivSqrtFiveBall_def, FB.toCBall_realInterval (FR.mk_valid (by norm_num))
    (FR.mk_valid (by norm_num))]
  norm_num [FR.toRat_mk]

lemma z1FB_toCBall : z1FB.toCBall = (⟨-1, 0, 0⟩ : CBall).sub thetaBall := by
  dsimp [z1FB]; rw [FB.toCBall_ofMu, thetaBall_def, CBall.sub_def]; norm_num

lemma z0FB_toCBall : z0FB.toCBall = (⟨1, 0, 0⟩ : CBall).sub thetaBall := by
  dsimp [z0FB]; rw [FB.toCBall_ofMu, thetaBall_def, CBall.sub_def]; norm_num

lemma f2FB_exact_toCBall :
    f2FB_exact.toCBall = ⟨120347 / 500000, -442447 / 1000000, 1580387 / 49500000⟩ := by
  dsimp [f2FB_exact]; rw [FB.toCBall_mk, FR.toRat_mk, FR.toRat_mk, FR.toRat_mk]; norm_num

lemma f3FB_exact_toCBall :
    f3FB_exact.toCBall = ⟨125611 / 500000, -53763 / 125000, 1323 / 250000⟩ := by
  dsimp [f3FB_exact]; rw [FB.toCBall_mk, FR.toRat_mk, FR.toRat_mk, FR.toRat_mk]; norm_num

lemma f1FB_exact_toCBall :
    f1FB_exact.toCBall = ⟨8663 / 50000, -793037 / 2000000, 70863 / 500000⟩ := by
  dsimp [f1FB_exact]; rw [FB.toCBall_mk, FR.toRat_mk, FR.toRat_mk, FR.toRat_mk]; norm_num

lemma betaDivS5_valid : betaDivS5.valid :=
  FB.realInterval_valid (FR.mk_valid (by norm_num)) (FR.mk_valid (by norm_num))

lemma z1FB_valid : z1FB.valid := FB.ofMu_valid _
lemma z0FB_valid : z0FB.valid := FB.ofMu_valid _

lemma f2FB_exact_valid : f2FB_exact.valid := by
  dsimp [f2FB_exact]; exact FB.mk_valid (FR.mk_valid (by norm_num))
    (FR.mk_valid (by norm_num)) (FR.mk_valid (by norm_num))

lemma f3FB_exact_valid : f3FB_exact.valid := by
  dsimp [f3FB_exact]; exact FB.mk_valid (FR.mk_valid (by norm_num))
    (FR.mk_valid (by norm_num)) (FR.mk_valid (by norm_num))

lemma f1FB_exact_valid : f1FB_exact.valid := by
  dsimp [f1FB_exact]; exact FB.mk_valid (FR.mk_valid (by norm_num))
    (FR.mk_valid (by norm_num)) (FR.mk_valid (by norm_num))

lemma deltaCpowFB_valid (n k : ℕ) : (deltaCpowFB n k).valid := FB.mul_valid _ _

lemma csSmallFor_valid (n : ℕ) : (csSmallFor n).valid := by
  dsimp [csSmallFor]
  have h1 := logDiv16FR_valid n
  have h2 := logDiv16FR_valid (n + 2)
  have hlo : ((⟨27725, 10000⟩ : FR).add (logDiv16FR n).1).valid :=
    FR.add_valid (FR.mk_valid (by norm_num)) h1.1
  have hhi : ((⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2).valid :=
    FR.add_valid (FR.mk_valid (by norm_num)) h2.2
  have htLo : ((⟨-((⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2).n,
      ((⟨27726, 10000⟩ : FR).add (logDiv16FR (n + 2)).2).d⟩ : FR).mul ⟨6530, 1000⟩).valid :=
    FR.mul_valid hhi (FR.mk_valid (by norm_num))
  have htHi : ((⟨-((⟨27725, 10000⟩ : FR).add (logDiv16FR n).1).n,
      ((⟨27725, 10000⟩ : FR).add (logDiv16FR n).1).d⟩ : FR).mul ⟨6527, 1000⟩).valid :=
    FR.mul_valid hlo (FR.mk_valid (by norm_num))
  have hsLo : ((⟨2 * extraKShift n, 1⟩ : FR).mul
      (if 0 ≤ extraKShift n then ⟨31415, 10000⟩ else ⟨31416, 10000⟩)).valid := by
    refine FR.mul_valid (FR.mk_valid (by norm_num)) ?_
    split_ifs <;> exact FR.mk_valid (by norm_num)
  have hsHi : ((⟨2 * extraKShift n, 1⟩ : FR).mul
      (if 0 ≤ extraKShift n then ⟨31416, 10000⟩ else ⟨31415, 10000⟩)).valid := by
    refine FR.mul_valid (FR.mk_valid (by norm_num)) ?_
    split_ifs <;> exact FR.mk_valid (by norm_num)
  exact FB.cosSinSmall_valid (FR.div_valid (FR.sub_valid htLo hsHi))
    (FR.div_valid (FR.sub_valid htHi hsLo))

lemma extraTermFB_valid (n k : ℕ) : (extraTermFB n k).valid := FB.mul_valid _ _

lemma sumRoundFrom_valid (f : ℕ → FB) :
    ∀ k acc i, acc.valid → (sumRoundFrom f acc i k).valid := by
  intro k; induction k with
  | zero => intro acc i ha; exact ha
  | succ k ih => intro acc i _; exact ih _ _ (FB.round_valid _)

lemma sum20At_valid (k : ℕ) : (sum20At k).valid := by
  dsimp [sum20At]
  split_ifs
  · exact FB.ofMu_valid _
  · exact ⟨(deltaCpowFB_valid 0 k).1, (deltaCpowFB_valid 0 k).2.1,
      FR.add_valid (deltaCpowFB_valid 0 k).2.2 (FR.mk_valid (by norm_num))⟩

lemma fFullFB_valid (k : ℕ) : (fFullFB k).valid := by
  dsimp [fFullFB]
  exact ⟨(sum20At_valid k).1, (sum20At_valid k).2.1,
    FR.add_valid (sum20At_valid k).2.2 (FR.mk_valid (by positivity))⟩

lemma fn1FB_valid (m : ℕ) : (fn1FB m).valid := by
  dsimp [fn1FB]; split_ifs <;>
    [exact f2FB_exact_valid; exact f3FB_exact_valid; exact fFullFB_valid _]

lemma fn0FB_valid (m : ℕ) : (fn0FB m).valid := by
  dsimp [fn0FB]; split_ifs <;>
    [exact f1FB_exact_valid; exact f2FB_exact_valid; exact f3FB_exact_valid; exact fFullFB_valid _]

lemma rpAt_valid (m : ℕ) : (rpAt m).valid := by
  dsimp [rpAt]; split_ifs <;> exact FB.ofMu_valid _

lemma chStep_valid {z ch : FB} (m : ℕ) : (chStep z ch m).valid := FB.mul_valid _ _

private def csExpected (n : ℕ) : ℤ × ℤ × ℤ :=
  match n with
  | 0 => (515225, -856897, 3393) | 1 => (-514987, 856953, 11039)
  | 2 => (515330, -856825, 5062) | 3 => (-999793, 307, 23509)
  | 4 => (-514769, 857099, 13074) | 5 => (746635, 664949, 5641)
  | 6 => (999745, -641, 4739) | 7 => (514564, -857302, 7094)
  | 8 => (-341264, -939833, 12801) | 9 => (-746760, -664950, 35746)
  | 10 => (-999820, 179, 25318) | 11 => (-792484, 609644, 17928)
  | 12 => (-514872, 857021, 14666) | 13 => (22374, 999547, 10603)
  | 14 => (341130, 939888, 8780) | 15 => (746142, 665539, 7021)
  | 16 => (964119, 264806, 6411) | 17 => (999872, 0, 6027)
  | 18 => (915930, -400896, 6662) | _ => (792652, -609362, 7168)

private def checkB4 : Bool :=
  checkRangeSplit 0 7 fun j ↦
    if j < 80 then (FB.double4 (csSmallFor (j + 20))).eq (FB.ofMu (BT.get 7 b4BT j)) else true

private def checkB8 : Bool :=
  checkRangeSplit 0 7 fun j ↦
    if j < 80 then (FB.double4 (FB.ofMu (BT.get 7 b4BT j))).eq (FB.ofMu (BT.get 7 b8BT j))
    else true

private def checkS2Ex : Bool :=
  checkRangeSplit 0 5 fun i ↦
    if i < 20 then
      (sumRoundFrom (fun j ↦ extraTermFB (j + 20) 2)
        (FB.ofMu (BT.get 5 s2ExBT i)) (4 * i) 4).eq (FB.ofMu (BT.get 5 s2ExBT (i + 1)))
    else true

private def checkS3Ex : Bool :=
  checkRangeSplit 0 5 fun i ↦
    if i < 20 then
      (sumRoundFrom (fun j ↦ extraTermFB (j + 20) 3)
        (FB.ofMu (BT.get 5 s3ExBT i)) (4 * i) 4).eq (FB.ofMu (BT.get 5 s3ExBT (i + 1)))
    else true

private def checkSum20_k (k : ℕ) : Bool :=
  let base := (k - 2) * 5
  checkRangeSplit 0 3 fun i ↦
    if i < 5 then
      let start := if i = 0 then FB.ofMu (0, 0, 0) else FB.ofMu (BT.get 7 sum20BT (base + i - 1))
      (sumRoundFrom (fun n ↦ deltaCpowFB n k) start (4 * i) 4).eq
        (FB.ofMu (BT.get 7 sum20BT (base + i)))
    else true

private def checkSum20 : Bool :=
  checkRangeSplit 0 5 fun idx ↦ if idx < 24 then checkSum20_k (idx + 2) else true

private def checkRp : Bool :=
  checkRangeSplit 0 6 fun m ↦
    if m < 41 then ((FB.ofMu (BT.get 6 rpBT m)).mul betaDivS5).eq (FB.ofMu (BT.get 6 rpBT (m + 1)))
    else true

private def checkRp41Fix : Bool :=
  ((FB.ofMu (0, 0, 3)).mul betaDivS5).eq (FB.ofMu (0, 0, 3))

private def checkCh1 : Bool :=
  checkRangeSplit 0 7 fun m ↦
    if m < 90 then
      (chStep z1FB (FB.ofMu (BT.get 7 ch1BT m)) m).eq (FB.ofMu (BT.get 7 ch1BT (m + 1)))
    else true

private def checkCh0 : Bool :=
  (chStep z0FB (FB.ofMu (1000000, 0, 0)) 0).eq (FB.ofMu (BT.get 7 ch0BT 0)) &&
  checkRangeSplit 0 7 fun j ↦
    if j < 79 then
      (chStep z0FB (FB.ofMu (BT.get 7 ch0BT j)) (j + 1)).eq (FB.ofMu (BT.get 7 ch0BT (j + 1)))
    else true

private def checkAcc1a : Bool :=
  checkRangeSplit 0 6 fun k ↦
    if k < 45 then
      let acc := if k = 0 then FB.ofMu (0, 0, 0) else FB.ofMu (BT.get 6 acc1aBT (k - 1))
      let prod := ((rpAt (k + 1)).mul (FB.ofMu (BT.get 7 ch1BT (k + 1)))).mul (fn1FB k)
      ((acc.add prod).round).eq (FB.ofMu (BT.get 6 acc1aBT k))
    else true

private def checkAcc1b : Bool :=
  checkRangeSplit 0 6 fun k ↦
    if k < 45 then
      let acc := if k = 0 then FB.ofMu (0, 0, 0) else FB.ofMu (BT.get 6 acc1bBT (k - 1))
      let m := 45 + k
      let prod := ((rpAt (m + 1)).mul (FB.ofMu (BT.get 7 ch1BT (m + 1)))).mul (fn1FB m)
      ((acc.add prod).round).eq (FB.ofMu (BT.get 6 acc1bBT k))
    else true

private def checkAcc0a : Bool :=
  checkRangeSplit 0 6 fun k ↦
    if k < 40 then
      let acc := if k = 0 then FB.ofMu (0, 0, 0) else FB.ofMu (BT.get 6 acc0aBT (k - 1))
      let m := 1 + k
      let prod := ((rpAt (m + 1)).mul (FB.ofMu (BT.get 7 ch0BT m))).mul (fn0FB m)
      ((acc.add prod).round).eq (FB.ofMu (BT.get 6 acc0aBT k))
    else true

private def checkAcc0b : Bool :=
  checkRangeSplit 0 6 fun k ↦
    if k < 39 then
      let acc := if k = 0 then FB.ofMu (0, 0, 0) else FB.ofMu (BT.get 6 acc0bBT (k - 1))
      let m := 41 + k
      let prod := ((rpAt (m + 1)).mul (FB.ofMu (BT.get 7 ch0BT m))).mul (fn0FB m)
      ((acc.add prod).round).eq (FB.ofMu (BT.get 6 acc0bBT k))
    else true

private theorem t_cs :
    checkRangeSplit 0 5 (fun n ↦
      if n < 20 then decide (BT.get 5 csBT n = csExpected n) else true) = true := by
  decide

private theorem t_b4 : checkB4 = true := by decide
private theorem t_b8 : checkB8 = true := by decide
private theorem t_s2 : checkS2Ex = true := by decide
private theorem t_s3 : checkS3Ex = true := by decide
private theorem t_sum20 : checkSum20 = true := by decide
private theorem t_rp : checkRp = true := by decide
private theorem t_rp41 : checkRp41Fix = true := by decide
private theorem t_ch1 : checkCh1 = true := by decide
private theorem t_ch0 : checkCh0 = true := by decide
private theorem t_acc1a : checkAcc1a = true := by decide
private theorem t_acc1b : checkAcc1b = true := by decide
private theorem t_acc0a : checkAcc0a = true := by decide
private theorem t_acc0b : checkAcc0b = true := by decide

lemma ofMu_csBT_eq (n : ℕ) (hn : n < 20) :
    (FB.ofMu (BT.get 5 csBT (min n 19))).toCBall = csTable n := by
  have hc := checkRangeSplit_spec t_cs n (Nat.zero_le _) (by omega)
  simp only [hn, ↓reduceIte, decide_eq_true_eq] at hc
  rw [Nat.min_eq_left (by omega : n ≤ 19), hc, FB.toCBall_ofMu]
  interval_cases n <;>
    simp only [csTable_def, cs0_eq, cs1_eq, cs2_eq, cs3_eq, cs4_eq, cs5_eq, cs6_eq, cs7_eq,
      cs8_eq, cs9_eq, cs10_eq, cs11_eq, cs12_eq, cs13_eq, cs14_eq, cs15_eq, cs16_eq, cs17_eq,
      cs18_eq, cs19_eq, csExpected] <;>
    norm_num

lemma rpBT_0_eq : BT.get 6 rpBT 0 = (1000000, 0, 0) := by decide
lemma rpBT_41_eq : BT.get 6 rpBT 41 = (0, 0, 3) := by decide
lemma s2ExBT_0_eq : BT.get 5 s2ExBT 0 = (0, 0, 0) := by decide
lemma s2ExBT_20_eq : BT.get 5 s2ExBT 20 = (-6347, -5496, 12380) := by decide
lemma s3ExBT_0_eq : BT.get 5 s3ExBT 0 = (0, 0, 0) := by decide
lemma s3ExBT_20_eq : BT.get 5 s3ExBT 20 = (-191, -302, 678) := by decide
lemma sum20BT_2_eq : BT.get 7 sum20BT ((2 - 2) * 5 + 4) = (247041, -436951, 9446) := by decide
lemma sum20BT_3_eq : BT.get 7 sum20BT ((3 - 2) * 5 + 4) = (251413, -429802, 4514) := by decide
lemma ch1BT_0_eq : BT.get 7 ch1BT 0 = (1000000, 0, 0) := by decide
lemma acc1aBT_44_eq : BT.get 6 acc1aBT 44 = (-195182, 892000, 726604) := by decide
lemma acc1bBT_44_eq : BT.get 6 acc1bBT 44 = (0, 0, 304) := by decide
lemma acc0aBT_39_eq : BT.get 6 acc0aBT 39 = (2614428, 2041043, 2580977) := by decide
lemma acc0bBT_38_eq : BT.get 6 acc0bBT 38 = (0, 0, 39) := by decide

lemma b4BT_toCBall {j : ℕ} (hj : j < 80) :
    (FB.double4 (csSmallFor (j + 20))).toCBall = (FB.ofMu (BT.get 7 b4BT j)).toCBall := by
  have hc := checkRangeSplit_spec t_b4 j (Nat.zero_le _) (by omega)
  simp only [hj, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.double4_valid _) (FB.ofMu_valid _)).mp hc

lemma b8BT_toCBall {j : ℕ} (hj : j < 80) :
    (FB.double4 (FB.ofMu (BT.get 7 b4BT j))).toCBall = (FB.ofMu (BT.get 7 b8BT j)).toCBall := by
  have hc := checkRangeSplit_spec t_b8 j (Nat.zero_le _) (by omega)
  simp only [hj, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.double4_valid _) (FB.ofMu_valid _)).mp hc

lemma s2ExBT_step {i : ℕ} (hi : i < 20) :
    (sumRoundFrom (fun j ↦ extraTermFB (j + 20) 2)
      (FB.ofMu (BT.get 5 s2ExBT i)) (4 * i) 4).toCBall =
      (FB.ofMu (BT.get 5 s2ExBT (i + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_s2 i (Nat.zero_le _) (by omega)
  simp only [hi, ↓reduceIte] at hc
  exact (FB.eq_iff (sumRoundFrom_valid _ 4 _ _ (FB.ofMu_valid _)) (FB.ofMu_valid _)).mp hc

lemma s3ExBT_step {i : ℕ} (hi : i < 20) :
    (sumRoundFrom (fun j ↦ extraTermFB (j + 20) 3)
      (FB.ofMu (BT.get 5 s3ExBT i)) (4 * i) 4).toCBall =
      (FB.ofMu (BT.get 5 s3ExBT (i + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_s3 i (Nat.zero_le _) (by omega)
  simp only [hi, ↓reduceIte] at hc
  exact (FB.eq_iff (sumRoundFrom_valid _ 4 _ _ (FB.ofMu_valid _)) (FB.ofMu_valid _)).mp hc

lemma sum20BT_zero_step {k : ℕ} (hk0 : 2 ≤ k) (hk1 : k < 26) :
    (sumRoundFrom (fun n ↦ deltaCpowFB n k) (FB.ofMu (0, 0, 0)) 0 4).toCBall =
      (FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5))).toCBall := by
  have hsumk := checkRangeSplit_spec t_sum20 (k - 2) (Nat.zero_le _) (by omega)
  simp only [show k - 2 < 24 by omega, ↓reduceIte, show k - 2 + 2 = k by omega] at hsumk
  have hc := checkRangeSplit_spec hsumk 0 (Nat.zero_le _) (by omega)
  simp only [Nat.zero_lt_succ, ↓reduceIte] at hc
  exact (FB.eq_iff (sumRoundFrom_valid _ 4 _ _ (FB.ofMu_valid _)) (FB.ofMu_valid _)).mp hc

lemma sum20BT_succ_step {k i : ℕ} (hk0 : 2 ≤ k) (hk1 : k < 26) (hi : i < 4) :
    (sumRoundFrom (fun n ↦ deltaCpowFB n k)
      (FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5 + i))) (4 * (i + 1)) 4).toCBall =
      (FB.ofMu (BT.get 7 sum20BT ((k - 2) * 5 + (i + 1)))).toCBall := by
  have hsumk := checkRangeSplit_spec t_sum20 (k - 2) (Nat.zero_le _) (by omega)
  simp only [show k - 2 < 24 by omega, ↓reduceIte, show k - 2 + 2 = k by omega] at hsumk
  have hc := checkRangeSplit_spec hsumk (i + 1) (Nat.zero_le _) (by omega)
  simp only [show i + 1 < 5 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false] at hc
  have hidx : (k - 2) * 5 + (i + 1) - 1 = (k - 2) * 5 + i := by omega
  rw [hidx] at hc
  exact (FB.eq_iff (sumRoundFrom_valid _ 4 _ _ (FB.ofMu_valid _)) (FB.ofMu_valid _)).mp hc

lemma rpBT_step {m : ℕ} (hm : m < 41) :
    ((FB.ofMu (BT.get 6 rpBT m)).mul betaDivS5).toCBall =
      (FB.ofMu (BT.get 6 rpBT (m + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_rp m (Nat.zero_le _) (by omega)
  simp only [hm, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.mul_valid _ _) (FB.ofMu_valid _)).mp hc

lemma rpBT_41_fix :
    ((FB.ofMu (0, 0, 3)).mul betaDivS5).toCBall = (FB.ofMu (0, 0, 3)).toCBall :=
  (FB.eq_iff (FB.mul_valid _ _) (FB.ofMu_valid _)).mp t_rp41

lemma ch1BT_step {m : ℕ} (hm : m < 90) :
    (chStep z1FB (FB.ofMu (BT.get 7 ch1BT m)) m).toCBall =
      (FB.ofMu (BT.get 7 ch1BT (m + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_ch1 m (Nat.zero_le _) (by omega)
  simp only [hm, ↓reduceIte] at hc
  exact (FB.eq_iff (chStep_valid _) (FB.ofMu_valid _)).mp hc

lemma ch0BT_zero_step :
    (chStep z0FB (FB.ofMu (1000000, 0, 0)) 0).toCBall =
      (FB.ofMu (BT.get 7 ch0BT 0)).toCBall :=
  (FB.eq_iff (chStep_valid _) (FB.ofMu_valid _)).mp ((Bool.and_eq_true _ _).mp t_ch0).1

lemma ch0BT_succ_step {j : ℕ} (hj : j < 79) :
    (chStep z0FB (FB.ofMu (BT.get 7 ch0BT j)) (j + 1)).toCBall =
      (FB.ofMu (BT.get 7 ch0BT (j + 1))).toCBall := by
  have hc0 := ((Bool.and_eq_true _ _).mp t_ch0).2
  have hc := checkRangeSplit_spec hc0 j (Nat.zero_le _) (by omega)
  simp only [hj, ↓reduceIte] at hc
  exact (FB.eq_iff (chStep_valid _) (FB.ofMu_valid _)).mp hc

lemma acc1aBT_zero_step :
    (((FB.ofMu (0, 0, 0)).add
      (((rpAt 1).mul (FB.ofMu (BT.get 7 ch1BT 1))).mul (fn1FB 0))).round).toCBall =
      (FB.ofMu (BT.get 6 acc1aBT 0)).toCBall := by
  have hc := checkRangeSplit_spec t_acc1a 0 (Nat.zero_le _) (by omega)
  simp only [Nat.zero_lt_succ, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc1aBT_succ_step {k : ℕ} (hk : k < 44) :
    (((FB.ofMu (BT.get 6 acc1aBT k)).add
      (((rpAt (k + 2)).mul (FB.ofMu (BT.get 7 ch1BT (k + 2)))).mul
        (fn1FB (k + 1)))).round).toCBall =
      (FB.ofMu (BT.get 6 acc1aBT (k + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_acc1a (k + 1) (Nat.zero_le _) (by omega)
  simp only [show k + 1 < 45 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc1bBT_zero_step :
    (((FB.ofMu (0, 0, 0)).add
      (((rpAt 46).mul (FB.ofMu (BT.get 7 ch1BT 46))).mul (fn1FB 45))).round).toCBall =
      (FB.ofMu (BT.get 6 acc1bBT 0)).toCBall := by
  have hc := checkRangeSplit_spec t_acc1b 0 (Nat.zero_le _) (by omega)
  simp only [Nat.zero_lt_succ, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc1bBT_succ_step {k : ℕ} (hk : k < 44) :
    (((FB.ofMu (BT.get 6 acc1bBT k)).add
      (((rpAt (45 + (k + 1) + 1)).mul
        (FB.ofMu (BT.get 7 ch1BT (45 + (k + 1) + 1)))).mul (fn1FB (45 + (k + 1))))).round).toCBall =
      (FB.ofMu (BT.get 6 acc1bBT (k + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_acc1b (k + 1) (Nat.zero_le _) (by omega)
  simp only [show k + 1 < 45 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc0aBT_zero_step :
    (((FB.ofMu (0, 0, 0)).add
      (((rpAt 2).mul (FB.ofMu (BT.get 7 ch0BT 1))).mul (fn0FB 1))).round).toCBall =
      (FB.ofMu (BT.get 6 acc0aBT 0)).toCBall := by
  have hc := checkRangeSplit_spec t_acc0a 0 (Nat.zero_le _) (by omega)
  simp only [Nat.zero_lt_succ, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc0aBT_succ_step {k : ℕ} (hk : k < 39) :
    (((FB.ofMu (BT.get 6 acc0aBT k)).add
      (((rpAt (1 + (k + 1) + 1)).mul (FB.ofMu (BT.get 7 ch0BT (1 + (k + 1))))).mul
        (fn0FB (1 + (k + 1))))).round).toCBall =
      (FB.ofMu (BT.get 6 acc0aBT (k + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_acc0a (k + 1) (Nat.zero_le _) (by omega)
  simp only [show k + 1 < 40 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc0bBT_zero_step :
    (((FB.ofMu (0, 0, 0)).add
      (((rpAt 42).mul (FB.ofMu (BT.get 7 ch0BT 41))).mul (fn0FB 41))).round).toCBall =
      (FB.ofMu (BT.get 6 acc0bBT 0)).toCBall := by
  have hc := checkRangeSplit_spec t_acc0b 0 (Nat.zero_le _) (by omega)
  simp only [Nat.zero_lt_succ, ↓reduceIte] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

lemma acc0bBT_succ_step {k : ℕ} (hk : k < 38) :
    (((FB.ofMu (BT.get 6 acc0bBT k)).add
      (((rpAt (41 + (k + 1) + 1)).mul (FB.ofMu (BT.get 7 ch0BT (41 + (k + 1))))).mul
        (fn0FB (41 + (k + 1))))).round).toCBall =
      (FB.ofMu (BT.get 6 acc0bBT (k + 1))).toCBall := by
  have hc := checkRangeSplit_spec t_acc0b (k + 1) (Nat.zero_le _) (by omega)
  simp only [show k + 1 < 39 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] at hc
  exact (FB.eq_iff (FB.round_valid _) (FB.ofMu_valid _)).mp hc

end Papers.arxiv_2106_05672

end
