module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.RademacherPrawitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Verified Interval-Arithmetic Certifier for Rademacher Prawitz Bounds

This module implements a self-contained fixed-point integer interval arithmetic (`FIv`) and
second-order automatic differentiation (`Jet2`) midpoint integrator to certify rational lower
bounds on `ProbabilityTheory.rademacherPrawitzBound (1 / aInv) (xNum / xDen) (π * aInv) (1 / 2)`
under standard Lean axioms, using pure kernel `decide` reduction.
-/

public section

namespace Papers.arxiv_2104_10005

/-! ## Fixed-Point Integer Interval Arithmetic (`FIv`) -/

/-- Fixed-point scaling factor `10^9`. -/
@[expose] def fpScale : ℕ := 1000000000

/-- Fixed-point scaling factor as an integer. -/
@[expose] def fpScaleZ : ℤ := 1000000000

/-- Integer minimum without typeclass overhead in kernel reduction. -/
@[expose] def iMin (a b : ℤ) : ℤ := if a ≤ b then a else b

/-- Integer maximum without typeclass overhead in kernel reduction. -/
@[expose] def iMax (a b : ℤ) : ℤ := if a ≤ b then b else a

/-- Integer absolute value without typeclass overhead in kernel reduction. -/
@[expose] def iAbs (a : ℤ) : ℤ := if 0 ≤ a then a else -a

/-- Floor division `⌊num / den⌋` for `den > 0`. -/
@[expose] def fFloor (num den : ℤ) : ℤ := Int.ediv num den

/-- Ceiling division `⌈num / den⌉` for `den > 0`. -/
@[expose] def fCeil (num den : ℤ) : ℤ := Int.ediv (num + den - 1) den

/-- Fixed-point closed interval `[lo / 10^9, hi / 10^9]`. -/
structure FIv where
  /-- Lower endpoint in units of `10^{-9}`. -/
  lo : ℤ
  /-- Upper endpoint in units of `10^{-9}`. -/
  hi : ℤ

/-- Constant interval enclosing `n / d` for `d ≥ 1`. -/
@[expose] def fConst (n : ℤ) (d : ℕ) : FIv :=
  ⟨fFloor (n * fpScaleZ) (d : ℤ), fCeil (n * fpScaleZ) (d : ℤ)⟩

/-- Exact integer as a fixed-point interval. -/
@[expose] def fOfInt (k : ℤ) : FIv := ⟨k * fpScaleZ, k * fpScaleZ⟩

/-- Enclosing interval for `π`. -/
@[expose] def fPi : FIv := ⟨3141592653, 3141592654⟩

/-- Enclosing interval for `π / 2`. -/
@[expose] def fHalfPi : FIv := ⟨1570796326, 1570796327⟩

/-- Enclosing interval for `1 / π`. -/
@[expose] def fInvPi : FIv :=
  ⟨fFloor (fpScaleZ * fpScaleZ) 3141592654, fCeil (fpScaleZ * fpScaleZ) 3141592653⟩

/-- Interval addition. -/
@[expose] def fAdd (a b : FIv) : FIv := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval subtraction. -/
@[expose] def fSub (a b : FIv) : FIv := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Interval negation. -/
@[expose] def fNeg (a : FIv) : FIv := ⟨-a.hi, -a.lo⟩

/-- Interval division by a positive integer `k`. -/
@[expose] def fDivPos (a : FIv) (k : ℤ) : FIv := ⟨fFloor a.lo k, fCeil a.hi k⟩

/-- Outward-rounded interval multiplication. -/
@[expose] def fMul (a b : FIv) : FIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fFloor (iMin (iMin p1 p2) (iMin p3 p4)) fpScaleZ,
   fCeil (iMax (iMax p1 p2) (iMax p3 p4)) fpScaleZ⟩

/-- Outward-rounded multiplication of nonnegative intervals. -/
@[expose] def fMulNN (a b : FIv) : FIv :=
  ⟨fFloor (a.lo * b.lo) fpScaleZ, fCeil (a.hi * b.hi) fpScaleZ⟩

/-- Outward-rounded squaring of a nonnegative interval. -/
@[expose] def fSqNN (a : FIv) : FIv :=
  ⟨fFloor (a.lo * a.lo) fpScaleZ, fCeil (a.hi * a.hi) fpScaleZ⟩

/-- Outward-rounded reciprocal for an interval bounded away from zero. -/
@[expose] def fInv (a : FIv) : FIv :=
  if 0 < a.lo then
    ⟨fFloor (fpScaleZ * fpScaleZ) a.hi, fCeil (fpScaleZ * fpScaleZ) a.lo⟩
  else
    fNeg ⟨fFloor (fpScaleZ * fpScaleZ) (-a.lo), fCeil (fpScaleZ * fpScaleZ) (-a.hi)⟩

/-- Interval absolute value. -/
@[expose] def fAbs (a : FIv) : FIv :=
  if 0 ≤ a.lo then a
  else if a.hi ≤ 0 then ⟨-a.hi, -a.lo⟩
  else ⟨0, iMax (-a.lo) a.hi⟩

/-- Clamp lower endpoint of an interval up to `c` (valid when `c / 10^9 ≤ r`). -/
@[expose] def fClampLo (a : FIv) (c : ℤ) : FIv := ⟨iMax a.lo c, iMax a.hi c⟩

/-- Clamp upper endpoint of an interval down to `c` (valid when `r ≤ c / 10^9`). -/
@[expose] def fClampHi (a : FIv) (c : ℤ) : FIv := ⟨iMin a.lo c, iMin a.hi c⟩

/-- Natural power of a nonnegative interval. -/
@[expose] def fPowNN (a : FIv) : ℕ → FIv
  | 0 => ⟨fpScaleZ, fpScaleZ⟩
  | n + 1 => fMulNN (fPowNN a n) a

/-- Degree-8 alternating Taylor enclosure for `exp (-s / 10^9)` when `s ≥ 0`. -/
@[expose] def expNegSmall (s : ℤ) : FIv :=
  let x : FIv := ⟨s, s⟩
  let x2 := fMul x x
  let x3 := fMul x2 x
  let x4 := fMul x2 x2
  let x5 := fMul x4 x
  let x6 := fMul x4 x2
  let x7 := fMul x6 x
  let x8 := fMul x4 x4
  let loIv := fSub (fAdd (fSub (fAdd (fSub (fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ x)
    (fDivPos x2 2)) (fDivPos x3 6)) (fDivPos x4 24)) (fDivPos x5 120))
    (fDivPos x6 720)) (fDivPos x7 5040)
  let hiIv := fAdd loIv (fDivPos x8 40320)
  ⟨iMax 0 loIv.lo, iMax 0 hiIv.hi⟩

/-- Enclosure for `exp (-t / 10^9)` when `t ≥ 0`, via 64th-root reduction. -/
@[expose] def expNegPt (t : ℤ) : FIv :=
  if t ≤ 0 then ⟨fpScaleZ, fpScaleZ⟩
  else if 32 * fpScaleZ < t then ⟨0, 1⟩
  else
    let eLo := (expNegSmall (fCeil t 64)).lo
    let eHi := (expNegSmall (fFloor t 64)).hi
    let e1 : FIv := ⟨eLo, iMax eLo eHi⟩
    let e2 := fSqNN e1
    let e4 := fSqNN e2
    let e8 := fSqNN e4
    let e16 := fSqNN e8
    let e32 := fSqNN e16
    fSqNN e32

/-- Enclosure for `exp` on a nonpositive interval. -/
@[expose] def fExpNonpos (a : FIv) : FIv :=
  let c := fClampHi a 0
  let lo := (expNegPt (-c.lo)).lo
  let hi := (expNegPt (-c.hi)).hi
  ⟨lo, iMax lo hi⟩

/-- Degree-9 Taylor enclosure for `sin` on an interval `r`. -/
@[expose] def sinTaylorIv (r : FIv) : FIv :=
  let r2 := fMul r r
  let r3 := fMul r2 r
  let r5 := fMul r3 r2
  let r7 := fMul r5 r2
  let r9 := fMul r7 r2
  let p := fAdd (fSub (fAdd (fSub r (fDivPos r3 6)) (fDivPos r5 120))
    (fDivPos r7 5040)) (fDivPos r9 362880)
  let m := iMax (iAbs r.lo) (iAbs r.hi)
  let m2 := fCeil (m * m) fpScaleZ
  let m4 := fCeil (m2 * m2) fpScaleZ
  let m8 := fCeil (m4 * m4) fpScaleZ
  let m10 := fCeil (m8 * m2) fpScaleZ
  let m11 := fCeil (m10 * m) fpScaleZ
  let err := fCeil m11 39916800
  ⟨iMax (-fpScaleZ) (p.lo - err), iMin fpScaleZ (p.hi + err)⟩

/-- Degree-8 Taylor enclosure for `cos` on an interval `r`. -/
@[expose] def cosTaylorIv (r : FIv) : FIv :=
  let r2 := fMul r r
  let r4 := fMul r2 r2
  let r6 := fMul r4 r2
  let r8 := fMul r4 r4
  let p := fAdd (fSub (fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos r2 2))
    (fDivPos r4 24)) (fDivPos r6 720)) (fDivPos r8 40320)
  let m := iMax (iAbs r.lo) (iAbs r.hi)
  let m2 := fCeil (m * m) fpScaleZ
  let m4 := fCeil (m2 * m2) fpScaleZ
  let m8 := fCeil (m4 * m4) fpScaleZ
  let m10 := fCeil (m8 * m2) fpScaleZ
  let err := fCeil m10 3628800
  ⟨iMax (-fpScaleZ) (p.lo - err), iMin fpScaleZ (p.hi + err)⟩

/-- Point enclosure for `sin (mid / 10^9)` via quadrant reduction modulo `π / 2`. -/
@[expose] def fSinPt (mid : ℤ) : FIv :=
  let q := Int.ediv (mid + 785398163) 1570796327
  let r := fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)
  let rem := Int.emod q 4
  if rem = 0 then sinTaylorIv r
  else if rem = 1 then cosTaylorIv r
  else if rem = 2 then fNeg (sinTaylorIv r)
  else fNeg (cosTaylorIv r)

/-- Point enclosure for `cos (mid / 10^9)` via quadrant reduction modulo `π / 2`. -/
@[expose] def fCosPt (mid : ℤ) : FIv :=
  let q := Int.ediv (mid + 785398163) 1570796327
  let r := fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)
  let rem := Int.emod q 4
  if rem = 0 then cosTaylorIv r
  else if rem = 1 then fNeg (sinTaylorIv r)
  else if rem = 2 then fNeg (cosTaylorIv r)
  else sinTaylorIv r

/-- Interval enclosure for `sin` using midpoint evaluation plus 1-Lipschitz widening. -/
@[expose] def fSin (a : FIv) : FIv :=
  let mid := Int.ediv (a.lo + a.hi) 2
  let rad := iMax (mid - a.lo) (a.hi - mid)
  let iv := fSinPt mid
  ⟨iMax (-fpScaleZ) (iv.lo - rad), iMin fpScaleZ (iv.hi + rad)⟩

/-- Interval enclosure for `cos` using midpoint evaluation plus 1-Lipschitz widening. -/
@[expose] def fCos (a : FIv) : FIv :=
  let mid := Int.ediv (a.lo + a.hi) 2
  let rad := iMax (mid - a.lo) (a.hi - mid)
  let iv := fCosPt mid
  ⟨iMax (-fpScaleZ) (iv.lo - rad), iMin fpScaleZ (iv.hi + rad)⟩

/-! ## Second-Order Interval Automatic Differentiation (`Jet2`) -/

/-- Second-order interval jet enclosing `(f, f', f'')` on a subinterval. -/
structure Jet2 where
  /-- Enclosure of `f`. -/
  v : FIv
  /-- Enclosure of `f'`. -/
  d1 : FIv
  /-- Enclosure of `f''`. -/
  d2 : FIv

/-- Constant jet. -/
@[expose] def jConst (c : FIv) : Jet2 := ⟨c, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Identity variable jet `u ↦ u`. -/
@[expose] def jVar (u : FIv) : Jet2 := ⟨u, ⟨fpScaleZ, fpScaleZ⟩, ⟨0, 0⟩⟩

/-- Jet addition. -/
@[expose] def jAdd (a b : Jet2) : Jet2 :=
  ⟨fAdd a.v b.v, fAdd a.d1 b.d1, fAdd a.d2 b.d2⟩

/-- Jet subtraction. -/
@[expose] def jSub (a b : Jet2) : Jet2 :=
  ⟨fSub a.v b.v, fSub a.d1 b.d1, fSub a.d2 b.d2⟩

/-- Jet negation. -/
@[expose] def jNeg (a : Jet2) : Jet2 :=
  ⟨fNeg a.v, fNeg a.d1, fNeg a.d2⟩

/-- Jet scalar multiplication. -/
@[expose] def jScale (c : FIv) (a : Jet2) : Jet2 :=
  ⟨fMul c a.v, fMul c a.d1, fMul c a.d2⟩

/-- Jet product rule up to second order. -/
@[expose] def jMul (a b : Jet2) : Jet2 :=
  let t2 := fMul a.d1 b.d1
  ⟨fMul a.v b.v,
   fAdd (fMul a.d1 b.v) (fMul a.v b.d1),
   fAdd (fAdd (fMul a.d2 b.v) (fAdd t2 t2)) (fMul a.v b.d2)⟩

/-- Jet reciprocal rule up to second order (for `a.v` bounded away from zero). -/
@[expose] def jInv (a : Jet2) : Jet2 :=
  let inv1 := fInv a.v
  let inv2 := fMul inv1 inv1
  let inv3 := fMul inv2 inv1
  let f1sq := fMul a.d1 a.d1
  ⟨inv1,
   fNeg (fMul a.d1 inv2),
   fSub (fMul (fAdd f1sq f1sq) inv3) (fMul a.d2 inv2)⟩

/-- Jet sine composition. -/
@[expose] def jSin (a : Jet2) : Jet2 :=
  let s := fSin a.v
  let c := fCos a.v
  ⟨s, fMul c a.d1, fSub (fMul c a.d2) (fMul s (fMul a.d1 a.d1))⟩

/-- Jet cosine composition. -/
@[expose] def jCos (a : Jet2) : Jet2 :=
  let s := fSin a.v
  let c := fCos a.v
  ⟨c, fNeg (fMul s a.d1), fNeg (fAdd (fMul s a.d2) (fMul c (fMul a.d1 a.d1)))⟩

/-- Jet exponential composition on a nonpositive value enclosure. -/
@[expose] def jExpNonpos (a : Jet2) : Jet2 :=
  let e := fExpNonpos a.v
  ⟨e, fMul e a.d1, fMul e (fAdd a.d2 (fMul a.d1 a.d1))⟩

/-- Jet natural power on a nonnegative value enclosure. -/
@[expose] def jPowNN (a : Jet2) (n : ℕ) : Jet2 :=
  let v0 := fClampLo a.v 0
  match n with
  | 0 => ⟨⟨fpScaleZ, fpScaleZ⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 1 => ⟨v0, a.d1, a.d2⟩
  | k + 2 =>
    let pm2 := fPowNN v0 k
    let pm1 := fMulNN pm2 v0
    let p0 := fMulNN pm1 v0
    let ns := fOfInt (k + 2 : ℤ)
    let nm1s := fOfInt ((k + 2) * (k + 1) : ℤ)
    ⟨p0,
     fMul ns (fMul pm1 a.d1),
     fAdd (fMul ns (fMul pm1 a.d2)) (fMul nm1s (fMul pm2 (fMul a.d1 a.d1)))⟩

/-- Clamp value lower bound of a jet (valid when `c / 10^9 ≤ f u`). -/
@[expose] def jClampLo (a : Jet2) (c : ℤ) : Jet2 :=
  ⟨fClampLo a.v c, a.d1, a.d2⟩

/-- Jet for `u ↦ Real.sinc (c * u)` on `uIv`. -/
@[expose] def jSincLin (c uIv : FIv) : Jet2 :=
  let y := fMul c uIv
  let m := iMax (iAbs y.lo) (iAbs y.hi)
  if m ≤ 1200000000 then
    let y2 := fMul y y
    let y3 := fMul y2 y
    let y4 := fMul y2 y2
    let y5 := fMul y4 y
    let y6 := fMul y4 y2
    let s0Base := fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos y2 6)) (fDivPos y4 120)
    let s0 : FIv := ⟨s0Base.lo - fCeil (iMax 0 y6.hi) 5040, s0Base.hi⟩
    let m2 := fCeil (m * m) fpScaleZ
    let m4 := fCeil (m2 * m2) fpScaleZ
    let m6 := fCeil (m4 * m2) fpScaleZ
    let m7 := fCeil (m6 * m) fpScaleZ
    let s1Base := fSub (fAdd (fNeg (fDivPos y 3)) (fDivPos y3 30)) (fDivPos y5 840)
    let e1 := fCeil m7 45360
    let s1 : FIv := ⟨s1Base.lo - e1, s1Base.hi + e1⟩
    let s2Base := fSub (fAdd (fConst (-1) 3) (fDivPos y2 10)) (fDivPos y4 168)
    let s2 : FIv := ⟨s2Base.lo, s2Base.hi + fCeil (iMax 0 y6.hi) 6480⟩
    ⟨s0, fMul c s1, fMul (fMul c c) s2⟩
  else if 0 < y.lo || y.hi < 0 then
    let jy : Jet2 := ⟨y, c, ⟨0, 0⟩⟩
    jMul (jSin jy) (jInv jy)
  else
    let s0 : FIv := ⟨-fpScaleZ, fpScaleZ⟩
    let s1 : FIv := ⟨-500000000, 500000000⟩
    let s2 : FIv := ⟨-333333334, 333333334⟩
    ⟨s0, fMul c s1, fMul (fMul c c) s2⟩

/-! ## Prawitz Kernel Jets and Certified Lower Bound -/

/-- Second-order jet for `u ↦ prawitzKernel u x (π * aInv)` on `uIv ⊆ [0, 1/2]`. -/
@[expose] def prawitzKernelJet (aInv : ℕ) (xIv uIv : FIv) : Jet2 :=
  let aIv := fOfInt (aInv : ℤ)
  let tIv := fMul fPi aIv
  let txIv := fMul tIv xIv
  let axIv := fMul aIv xIv
  let jU := jVar uIv
  let j1mU := jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) jU
  let jTxU := jScale txIv jU
  let jPiU := jScale fPi jU
  let term1 := jMul j1mU (jCos jTxU)
  let jSincPi := jClampLo (jSincLin fPi uIv) 500000000
  let jSincTx := jSincLin txIv uIv
  let term2 := jMul (jMul (jMul j1mU (jCos jPiU)) (jInv jSincPi)) (jScale axIv jSincTx)
  let term3 := jScale fInvPi (jSin jTxU)
  jAdd (jAdd term1 term2) term3

/-- Second-order jet for `v ↦ prawitzKernel (1 - v) x (π * aInv)` on `vIv ⊆ [0, 1/2]`. -/
@[expose] def prawitzKernelRevJet (aInv : ℕ) (xIv vIv : FIv) : Jet2 :=
  let tIv := fMul fPi (fOfInt (aInv : ℤ))
  let txIv := fMul tIv xIv
  let jV := jVar vIv
  let j1mV := jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) jV
  let jArg := jScale txIv j1mV
  let jPiV := jScale fPi jV
  let term1 := jMul jV (jCos jArg)
  let jSincPi := jClampLo (jSincLin fPi vIv) 500000000
  let ratio := jMul (jCos jPiV) (jInv jSincPi)
  let term2 := jMul (jScale fInvPi (jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) ratio)) (jSin jArg)
  jAdd term1 term2

/-- Midpoint-rule upper bound `(h * f(m) + d2_hi * h^3 / 24)_hi`. -/
@[expose] def midUb (hIv fmIv : FIv) (d2Hi : ℤ) : ℤ :=
  let h3 := fMul (fMul hIv hIv) hIv
  (fAdd (fMul hIv fmIv) (fMul ⟨d2Hi, d2Hi⟩ (fDivPos h3 24))).hi

/-- Upper bound on `∫ |k(u)| * pos(u) du` over a subinterval using sign detection or box bound. -/
@[expose] def absMulUb (hIv : FIv) (jk : Jet2) (jkmV : FIv) (jPos : Jet2) (posM : FIv) : ℤ :=
  let rad := (fMul (fDivPos hIv 2) (fAbs jk.d1)).hi
  let kLo := iMax jk.v.lo (jkmV.lo - rad)
  let kHi := iMin jk.v.hi (jkmV.hi + rad)
  if 0 ≤ kLo then
    let jp := jMul jk jPos
    iMax 0 (midUb hIv (fMul jkmV posM) jp.d2.hi)
  else if kHi ≤ 0 then
    let jp := jNeg (jMul jk jPos)
    iMax 0 (midUb hIv (fNeg (fMul jkmV posM)) jp.d2.hi)
  else
    let kAbs := iMax (-kLo) kHi
    let intPos := iMax 0 (midUb hIv posM jPos.d2.hi)
    (fMul ⟨0, kAbs⟩ ⟨0, intPos⟩).hi

/-- Contribution of one subinterval `[i / den, (i + 1) / den] ⊆ [0, 1/2]` to `I₁ + I₃`. -/
@[expose] def zone1Sub (aInv : ℕ) (xIv t2hIv : FIv) (den i : ℕ) : ℤ :=
  let p := aInv * aInv
  let uIv : FIv := ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩
  let hIv := fConst 1 den
  let umIv := fConst (2 * (i : ℤ) + 1) (2 * den)
  let jk := prawitzKernelJet aInv xIv uIv
  let jkmV := (prawitzKernelJet aInv xIv umIv).v
  let jU := jVar uIv
  let jExp := jExpNonpos (jScale (fNeg t2hIv) (jMul jU jU))
  let em := fExpNonpos (fNeg (fMul t2hIv (fMul umIv umIv)))
  let t3 := midUb hIv (fMul jkmV em) (jMul jk jExp).d2.hi
  let jCosPi := jCos (jScale fPi jU)
  let jG := jSub jExp (jPowNN jCosPi p)
  let cm := fClampLo (fCos (fMul fPi umIv)) 0
  let gm := fSub em (fPowNN cm p)
  let t1 := absMulUb hIv jk jkmV jG gm
  t3 + t1

/-- Contribution of one subinterval `v ∈ [i / den, (i + 1) / den] ⊆ [0, 1/2]` to `I₂`. -/
@[expose] def zone2Sub (aInv : ℕ) (xIv t2hIv : FIv) (den i : ℕ) : ℤ :=
  let p := aInv * aInv
  let vIv : FIv := ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩
  let hIv := fConst 1 den
  let vmIv := fConst (2 * (i : ℤ) + 1) (2 * den)
  let jk2 := prawitzKernelRevJet aInv xIv vIv
  let jk2mV := (prawitzKernelRevJet aInv xIv vmIv).v
  let jV := jVar vIv
  let jCosV := jCos (jScale fPi jV)
  let jCPow := jPowNN jCosV p
  let cm := fClampLo (fCos (fMul fPi vmIv)) 0
  let cpowM := fPowNN cm p
  let tCPow := absMulUb hIv jk2 jk2mV jCPow cpowM
  let uLo := iMax 0 (fpScaleZ - vIv.hi)
  let eHi := (fExpNonpos (fNeg (fMul t2hIv (fMul ⟨uLo, uLo⟩ ⟨uLo, uLo⟩)))).hi
  let kAbs := (fAbs jk2.v).hi
  let tExp := (fMul hIv (fMul ⟨0, kAbs⟩ ⟨0, eHi⟩)).hi
  tCPow + tExp

/-- Structural sum `∑_{k=0}^{n-1} f (start + k)`. -/
@[expose] def sumRange (f : ℕ → ℤ) (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumRange f start n + f (start + n)

/-- Certified lower bound on `rademacherPrawitzBound (1 / aInv) (xNum / xDen) (π * aInv) (1 / 2)`
scaled by `scaleOut`. -/
@[expose] def prawitzLB (aInv : ℕ) (xNum : ℤ) (xDen : ℕ) (scaleOut : ℕ) : ℤ :=
  let xIv := fConst xNum xDen
  let tIv := fMul fPi (fOfInt (aInv : ℤ))
  let t2hIv := fDivPos (fMul tIv tIv) 2
  let s1a := sumRange (zone1Sub aInv xIv t2hIv 224) 0 28
  let s1b := sumRange (zone1Sub aInv xIv t2hIv 128) 16 16
  let s1c := sumRange (zone1Sub aInv xIv t2hIv 32) 8 8
  let s2a := sumRange (zone2Sub aInv xIv t2hIv 128) 0 16
  let s2b := sumRange (zone2Sub aInv xIv t2hIv 64) 8 8
  let s2c := sumRange (zone2Sub aInv xIv t2hIv 16) 4 4
  let tot := s1a + s1b + s1c + s2a + s2b + s2c
  fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ

/-- Smoke test 1: `a = 1/5`, `x = 0.35`. -/
theorem prawitzLB_smoke_1 : 290000 ≤ prawitzLB 5 84 240 1000000 := by decide +kernel

/-- Smoke test 2: `a = 1/5`, `x = 1.0`. -/
theorem prawitzLB_smoke_2 : 109000 ≤ prawitzLB 5 240 240 1000000 := by decide +kernel

/-- Smoke test 3: `a = 1/5`, `x = 1.4208...`. -/
theorem prawitzLB_smoke_3 : 45000 ≤ prawitzLB 5 341 240 1000000 := by decide +kernel

/-! ## Definitional API Lemmas -/

/-- Definitional equality for `fpScale`. -/
theorem fpScale_def : fpScale = 1000000000 := rfl

/-- Definitional equality for `fpScaleZ`. -/
theorem fpScaleZ_def : fpScaleZ = 1000000000 := rfl

/-- Definitional equality for `iMin`. -/
theorem iMin_def (a b : ℤ) : iMin a b = if a ≤ b then a else b := rfl

/-- Definitional equality for `iMax`. -/
theorem iMax_def (a b : ℤ) : iMax a b = if a ≤ b then b else a := rfl

/-- Definitional equality for `iAbs`. -/
theorem iAbs_def (a : ℤ) : iAbs a = if 0 ≤ a then a else -a := rfl

/-- Definitional equality for `fFloor`. -/
theorem fFloor_def (num den : ℤ) : fFloor num den = Int.ediv num den := rfl

/-- Definitional equality for `fCeil`. -/
theorem fCeil_def (num den : ℤ) : fCeil num den = Int.ediv (num + den - 1) den := rfl

/-- Definitional equality for `fConst`. -/
theorem fConst_def (n : ℤ) (d : ℕ) :
    fConst n d = ⟨fFloor (n * fpScaleZ) (d : ℤ), fCeil (n * fpScaleZ) (d : ℤ)⟩ := rfl

/-- Definitional equality for `fOfInt`. -/
theorem fOfInt_def (k : ℤ) : fOfInt k = ⟨k * fpScaleZ, k * fpScaleZ⟩ := rfl

/-- Definitional equality for `fPi`. -/
theorem fPi_def : fPi = ⟨3141592653, 3141592654⟩ := rfl

/-- Definitional equality for `fHalfPi`. -/
theorem fHalfPi_def : fHalfPi = ⟨1570796326, 1570796327⟩ := rfl

/-- Definitional equality for `fInvPi`. -/
theorem fInvPi_def :
    fInvPi = ⟨fFloor (fpScaleZ * fpScaleZ) 3141592654,
      fCeil (fpScaleZ * fpScaleZ) 3141592653⟩ := rfl

/-- Definitional equality for `fAdd`. -/
theorem fAdd_def (a b : FIv) : fAdd a b = ⟨a.lo + b.lo, a.hi + b.hi⟩ := rfl

/-- Definitional equality for `fSub`. -/
theorem fSub_def (a b : FIv) : fSub a b = ⟨a.lo - b.hi, a.hi - b.lo⟩ := rfl

/-- Definitional equality for `fNeg`. -/
theorem fNeg_def (a : FIv) : fNeg a = ⟨-a.hi, -a.lo⟩ := rfl

/-- Definitional equality for `fDivPos`. -/
theorem fDivPos_def (a : FIv) (k : ℤ) : fDivPos a k = ⟨fFloor a.lo k, fCeil a.hi k⟩ := rfl

/-- Definitional equality for `fMul`. -/
theorem fMul_def (a b : FIv) :
    fMul a b =
      let p1 := a.lo * b.lo
      let p2 := a.lo * b.hi
      let p3 := a.hi * b.lo
      let p4 := a.hi * b.hi
      ⟨fFloor (iMin (iMin p1 p2) (iMin p3 p4)) fpScaleZ,
       fCeil (iMax (iMax p1 p2) (iMax p3 p4)) fpScaleZ⟩ := rfl

/-- Definitional equality for `fMulNN`. -/
theorem fMulNN_def (a b : FIv) :
    fMulNN a b = ⟨fFloor (a.lo * b.lo) fpScaleZ, fCeil (a.hi * b.hi) fpScaleZ⟩ := rfl

/-- Definitional equality for `fSqNN`. -/
theorem fSqNN_def (a : FIv) :
    fSqNN a = ⟨fFloor (a.lo * a.lo) fpScaleZ, fCeil (a.hi * a.hi) fpScaleZ⟩ := rfl

/-- Definitional equality for `fInv`. -/
theorem fInv_def (a : FIv) :
    fInv a =
      if 0 < a.lo then
        ⟨fFloor (fpScaleZ * fpScaleZ) a.hi, fCeil (fpScaleZ * fpScaleZ) a.lo⟩
      else
        fNeg ⟨fFloor (fpScaleZ * fpScaleZ) (-a.lo), fCeil (fpScaleZ * fpScaleZ) (-a.hi)⟩ := rfl

/-- Definitional equality for `fAbs`. -/
theorem fAbs_def (a : FIv) :
    fAbs a =
      if 0 ≤ a.lo then a
      else if a.hi ≤ 0 then ⟨-a.hi, -a.lo⟩
      else ⟨0, iMax (-a.lo) a.hi⟩ := rfl

/-- Definitional equality for `fClampLo`. -/
theorem fClampLo_def (a : FIv) (c : ℤ) :
    fClampLo a c = ⟨iMax a.lo c, iMax a.hi c⟩ := rfl

/-- Definitional equality for `fClampHi`. -/
theorem fClampHi_def (a : FIv) (c : ℤ) :
    fClampHi a c = ⟨iMin a.lo c, iMin a.hi c⟩ := rfl

/-- Zero step of `fPowNN`. -/
theorem fPowNN_zero (a : FIv) : fPowNN a 0 = ⟨fpScaleZ, fpScaleZ⟩ := rfl

/-- Successor step of `fPowNN`. -/
theorem fPowNN_succ (a : FIv) (n : ℕ) : fPowNN a (n + 1) = fMulNN (fPowNN a n) a := rfl

/-- Definitional equality for `expNegSmall`. -/
theorem expNegSmall_def (s : ℤ) :
    expNegSmall s =
      let x : FIv := ⟨s, s⟩
      let x2 := fMul x x
      let x3 := fMul x2 x
      let x4 := fMul x2 x2
      let x5 := fMul x4 x
      let x6 := fMul x4 x2
      let x7 := fMul x6 x
      let x8 := fMul x4 x4
      let loIv := fSub (fAdd (fSub (fAdd (fSub (fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ x)
        (fDivPos x2 2)) (fDivPos x3 6)) (fDivPos x4 24)) (fDivPos x5 120))
        (fDivPos x6 720)) (fDivPos x7 5040)
      let hiIv := fAdd loIv (fDivPos x8 40320)
      ⟨iMax 0 loIv.lo, iMax 0 hiIv.hi⟩ := rfl

/-- Definitional equality for `expNegPt`. -/
theorem expNegPt_def (t : ℤ) :
    expNegPt t =
      if t ≤ 0 then ⟨fpScaleZ, fpScaleZ⟩
      else if 32 * fpScaleZ < t then ⟨0, 1⟩
      else
        let eLo := (expNegSmall (fCeil t 64)).lo
        let eHi := (expNegSmall (fFloor t 64)).hi
        let e1 : FIv := ⟨eLo, iMax eLo eHi⟩
        let e2 := fSqNN e1
        let e4 := fSqNN e2
        let e8 := fSqNN e4
        let e16 := fSqNN e8
        let e32 := fSqNN e16
        fSqNN e32 := rfl

/-- Definitional equality for `fExpNonpos`. -/
theorem fExpNonpos_def (a : FIv) :
    fExpNonpos a =
      let c := fClampHi a 0
      let lo := (expNegPt (-c.lo)).lo
      let hi := (expNegPt (-c.hi)).hi
      ⟨lo, iMax lo hi⟩ := rfl

/-- Definitional equality for `sinTaylorIv`. -/
theorem sinTaylorIv_def (r : FIv) :
    sinTaylorIv r =
      let r2 := fMul r r
      let r3 := fMul r2 r
      let r5 := fMul r3 r2
      let r7 := fMul r5 r2
      let r9 := fMul r7 r2
      let p := fAdd (fSub (fAdd (fSub r (fDivPos r3 6)) (fDivPos r5 120))
        (fDivPos r7 5040)) (fDivPos r9 362880)
      let m := iMax (iAbs r.lo) (iAbs r.hi)
      let m2 := fCeil (m * m) fpScaleZ
      let m4 := fCeil (m2 * m2) fpScaleZ
      let m8 := fCeil (m4 * m4) fpScaleZ
      let m10 := fCeil (m8 * m2) fpScaleZ
      let m11 := fCeil (m10 * m) fpScaleZ
      let err := fCeil m11 39916800
      ⟨iMax (-fpScaleZ) (p.lo - err), iMin fpScaleZ (p.hi + err)⟩ := rfl

/-- Definitional equality for `cosTaylorIv`. -/
theorem cosTaylorIv_def (r : FIv) :
    cosTaylorIv r =
      let r2 := fMul r r
      let r4 := fMul r2 r2
      let r6 := fMul r4 r2
      let r8 := fMul r4 r4
      let p := fAdd (fSub (fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos r2 2))
        (fDivPos r4 24)) (fDivPos r6 720)) (fDivPos r8 40320)
      let m := iMax (iAbs r.lo) (iAbs r.hi)
      let m2 := fCeil (m * m) fpScaleZ
      let m4 := fCeil (m2 * m2) fpScaleZ
      let m8 := fCeil (m4 * m4) fpScaleZ
      let m10 := fCeil (m8 * m2) fpScaleZ
      let err := fCeil m10 3628800
      ⟨iMax (-fpScaleZ) (p.lo - err), iMin fpScaleZ (p.hi + err)⟩ := rfl

/-- Definitional equality for `fSinPt`. -/
theorem fSinPt_def (mid : ℤ) :
    fSinPt mid =
      let q := Int.ediv (mid + 785398163) 1570796327
      let r := fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)
      let rem := Int.emod q 4
      if rem = 0 then sinTaylorIv r
      else if rem = 1 then cosTaylorIv r
      else if rem = 2 then fNeg (sinTaylorIv r)
      else fNeg (cosTaylorIv r) := rfl

/-- Definitional equality for `fCosPt`. -/
theorem fCosPt_def (mid : ℤ) :
    fCosPt mid =
      let q := Int.ediv (mid + 785398163) 1570796327
      let r := fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)
      let rem := Int.emod q 4
      if rem = 0 then cosTaylorIv r
      else if rem = 1 then fNeg (sinTaylorIv r)
      else if rem = 2 then fNeg (cosTaylorIv r)
      else sinTaylorIv r := rfl

/-- Definitional equality for `fSin`. -/
theorem fSin_def (a : FIv) :
    fSin a =
      let mid := Int.ediv (a.lo + a.hi) 2
      let rad := iMax (mid - a.lo) (a.hi - mid)
      let iv := fSinPt mid
      ⟨iMax (-fpScaleZ) (iv.lo - rad), iMin fpScaleZ (iv.hi + rad)⟩ := rfl

/-- Definitional equality for `fCos`. -/
theorem fCos_def (a : FIv) :
    fCos a =
      let mid := Int.ediv (a.lo + a.hi) 2
      let rad := iMax (mid - a.lo) (a.hi - mid)
      let iv := fCosPt mid
      ⟨iMax (-fpScaleZ) (iv.lo - rad), iMin fpScaleZ (iv.hi + rad)⟩ := rfl

/-- Definitional equality for `jPowNN`. -/
theorem jPowNN_def (a : Jet2) (n : ℕ) :
    jPowNN a n =
      let v0 := fClampLo a.v 0
      match n with
      | 0 => ⟨⟨fpScaleZ, fpScaleZ⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
      | 1 => ⟨v0, a.d1, a.d2⟩
      | k + 2 =>
        let pm2 := fPowNN v0 k
        let pm1 := fMulNN pm2 v0
        let p0 := fMulNN pm1 v0
        let ns := fOfInt (k + 2 : ℤ)
        let nm1s := fOfInt ((k + 2) * (k + 1) : ℤ)
        ⟨p0,
         fMul ns (fMul pm1 a.d1),
         fAdd (fMul ns (fMul pm1 a.d2))
           (fMul nm1s (fMul pm2 (fMul a.d1 a.d1)))⟩ := rfl

/-- Definitional equality for `jSincLin`. -/
theorem jSincLin_def (c uIv : FIv) :
    jSincLin c uIv =
      let y := fMul c uIv
      let m := iMax (iAbs y.lo) (iAbs y.hi)
      if m ≤ 1200000000 then
        let y2 := fMul y y
        let y3 := fMul y2 y
        let y4 := fMul y2 y2
        let y5 := fMul y4 y
        let y6 := fMul y4 y2
        let s0Base := fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos y2 6)) (fDivPos y4 120)
        let s0 : FIv := ⟨s0Base.lo - fCeil (iMax 0 y6.hi) 5040, s0Base.hi⟩
        let m2 := fCeil (m * m) fpScaleZ
        let m4 := fCeil (m2 * m2) fpScaleZ
        let m6 := fCeil (m4 * m2) fpScaleZ
        let m7 := fCeil (m6 * m) fpScaleZ
        let s1Base := fSub (fAdd (fNeg (fDivPos y 3)) (fDivPos y3 30)) (fDivPos y5 840)
        let e1 := fCeil m7 45360
        let s1 : FIv := ⟨s1Base.lo - e1, s1Base.hi + e1⟩
        let s2Base := fSub (fAdd (fConst (-1) 3) (fDivPos y2 10)) (fDivPos y4 168)
        let s2 : FIv := ⟨s2Base.lo, s2Base.hi + fCeil (iMax 0 y6.hi) 6480⟩
        ⟨s0, fMul c s1, fMul (fMul c c) s2⟩
      else if 0 < y.lo || y.hi < 0 then
        let jy : Jet2 := ⟨y, c, ⟨0, 0⟩⟩
        jMul (jSin jy) (jInv jy)
      else
        let s0 : FIv := ⟨-fpScaleZ, fpScaleZ⟩
        let s1 : FIv := ⟨-500000000, 500000000⟩
        let s2 : FIv := ⟨-333333334, 333333334⟩
        ⟨s0, fMul c s1, fMul (fMul c c) s2⟩ := rfl

/-- Definitional equality for `prawitzKernelJet`. -/
theorem prawitzKernelJet_def (aInv : ℕ) (xIv uIv : FIv) :
    prawitzKernelJet aInv xIv uIv =
      let aIv := fOfInt (aInv : ℤ)
      let tIv := fMul fPi aIv
      let txIv := fMul tIv xIv
      let axIv := fMul aIv xIv
      let jU := jVar uIv
      let j1mU := jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) jU
      let jTxU := jScale txIv jU
      let jPiU := jScale fPi jU
      let term1 := jMul j1mU (jCos jTxU)
      let jSincPi := jClampLo (jSincLin fPi uIv) 500000000
      let jSincTx := jSincLin txIv uIv
      let term2 := jMul (jMul (jMul j1mU (jCos jPiU)) (jInv jSincPi)) (jScale axIv jSincTx)
      let term3 := jScale fInvPi (jSin jTxU)
      jAdd (jAdd term1 term2) term3 := rfl

/-- Definitional equality for `prawitzKernelRevJet`. -/
theorem prawitzKernelRevJet_def (aInv : ℕ) (xIv vIv : FIv) :
    prawitzKernelRevJet aInv xIv vIv =
      let tIv := fMul fPi (fOfInt (aInv : ℤ))
      let txIv := fMul tIv xIv
      let jV := jVar vIv
      let j1mV := jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) jV
      let jArg := jScale txIv j1mV
      let jPiV := jScale fPi jV
      let term1 := jMul jV (jCos jArg)
      let jSincPi := jClampLo (jSincLin fPi vIv) 500000000
      let ratio := jMul (jCos jPiV) (jInv jSincPi)
      let term2 := jMul (jScale fInvPi (jSub (jConst ⟨fpScaleZ, fpScaleZ⟩) ratio)) (jSin jArg)
      jAdd term1 term2 := rfl

/-- Definitional equality for `midUb`. -/
theorem midUb_def (hIv fmIv : FIv) (d2Hi : ℤ) :
    midUb hIv fmIv d2Hi =
      let h3 := fMul (fMul hIv hIv) hIv
      (fAdd (fMul hIv fmIv) (fMul ⟨d2Hi, d2Hi⟩ (fDivPos h3 24))).hi := rfl

/-- Definitional equality for `absMulUb`. -/
theorem absMulUb_def (hIv : FIv) (jk : Jet2) (jkmV : FIv) (jPos : Jet2) (posM : FIv) :
    absMulUb hIv jk jkmV jPos posM =
      let rad := (fMul (fDivPos hIv 2) (fAbs jk.d1)).hi
      let kLo := iMax jk.v.lo (jkmV.lo - rad)
      let kHi := iMin jk.v.hi (jkmV.hi + rad)
      if 0 ≤ kLo then
        let jp := jMul jk jPos
        iMax 0 (midUb hIv (fMul jkmV posM) jp.d2.hi)
      else if kHi ≤ 0 then
        let jp := jNeg (jMul jk jPos)
        iMax 0 (midUb hIv (fNeg (fMul jkmV posM)) jp.d2.hi)
      else
        let kAbs := iMax (-kLo) kHi
        let intPos := iMax 0 (midUb hIv posM jPos.d2.hi)
        (fMul ⟨0, kAbs⟩ ⟨0, intPos⟩).hi := rfl

/-- Definitional equality for `zone1Sub`. -/
theorem zone1Sub_def (aInv : ℕ) (xIv t2hIv : FIv) (den i : ℕ) :
    zone1Sub aInv xIv t2hIv den i =
      let p := aInv * aInv
      let uIv : FIv := ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩
      let hIv := fConst 1 den
      let umIv := fConst (2 * (i : ℤ) + 1) (2 * den)
      let jk := prawitzKernelJet aInv xIv uIv
      let jkmV := (prawitzKernelJet aInv xIv umIv).v
      let jU := jVar uIv
      let jExp := jExpNonpos (jScale (fNeg t2hIv) (jMul jU jU))
      let em := fExpNonpos (fNeg (fMul t2hIv (fMul umIv umIv)))
      let t3 := midUb hIv (fMul jkmV em) (jMul jk jExp).d2.hi
      let jCosPi := jCos (jScale fPi jU)
      let jG := jSub jExp (jPowNN jCosPi p)
      let cm := fClampLo (fCos (fMul fPi umIv)) 0
      let gm := fSub em (fPowNN cm p)
      let t1 := absMulUb hIv jk jkmV jG gm
      t3 + t1 := rfl

/-- Definitional equality for `zone2Sub`. -/
theorem zone2Sub_def (aInv : ℕ) (xIv t2hIv : FIv) (den i : ℕ) :
    zone2Sub aInv xIv t2hIv den i =
      let p := aInv * aInv
      let vIv : FIv := ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩
      let hIv := fConst 1 den
      let vmIv := fConst (2 * (i : ℤ) + 1) (2 * den)
      let jk2 := prawitzKernelRevJet aInv xIv vIv
      let jk2mV := (prawitzKernelRevJet aInv xIv vmIv).v
      let jV := jVar vIv
      let jCosV := jCos (jScale fPi jV)
      let jCPow := jPowNN jCosV p
      let cm := fClampLo (fCos (fMul fPi vmIv)) 0
      let cpowM := fPowNN cm p
      let tCPow := absMulUb hIv jk2 jk2mV jCPow cpowM
      let uLo := iMax 0 (fpScaleZ - vIv.hi)
      let eHi := (fExpNonpos (fNeg (fMul t2hIv (fMul ⟨uLo, uLo⟩ ⟨uLo, uLo⟩)))).hi
      let kAbs := (fAbs jk2.v).hi
      let tExp := (fMul hIv (fMul ⟨0, kAbs⟩ ⟨0, eHi⟩)).hi
      tCPow + tExp := rfl

/-- Zero step of `sumRange`. -/
theorem sumRange_zero (f : ℕ → ℤ) (start : ℕ) : sumRange f start 0 = 0 := rfl

/-- Successor step of `sumRange`. -/
theorem sumRange_succ (f : ℕ → ℤ) (start n : ℕ) :
    sumRange f start (n + 1) = sumRange f start n + f (start + n) := rfl

/-- Definitional equality for `prawitzLB`. -/
theorem prawitzLB_def (aInv : ℕ) (xNum : ℤ) (xDen scaleOut : ℕ) :
    prawitzLB aInv xNum xDen scaleOut =
      let xIv := fConst xNum xDen
      let tIv := fMul fPi (fOfInt (aInv : ℤ))
      let t2hIv := fDivPos (fMul tIv tIv) 2
      let s1a := sumRange (zone1Sub aInv xIv t2hIv 224) 0 28
      let s1b := sumRange (zone1Sub aInv xIv t2hIv 128) 16 16
      let s1c := sumRange (zone1Sub aInv xIv t2hIv 32) 8 8
      let s2a := sumRange (zone2Sub aInv xIv t2hIv 128) 0 16
      let s2b := sumRange (zone2Sub aInv xIv t2hIv 64) 8 8
      let s2c := sumRange (zone2Sub aInv xIv t2hIv 16) 4 4
      let tot := s1a + s1b + s1c + s2a + s2b + s2c
      fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ := rfl

end Papers.arxiv_2104_10005
