module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Kernel-Reducible Computational Checks for Periodic BLUES Size Excess

Pure `Init`-only computational kernel for the exact rational and trigonometric-exponential
polynomial calculations in Section 5.2 of Berx and Indekeu (`arXiv:2103.08356v4`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `QFrac`, `qNorm`, `qAdd`, `qMul`, `qMulNat`, `qDivInt`: exact rational fraction arithmetic.
- `ExpPoly`, `epAdd`, `epScale`, `epMul`, `epDuhamel`, `epLimit`: exponential-polynomial algebra and
  Duhamel integration.
- `TrigPoly`, `tpDeriv`, `tpMul`, `tpSub`, `tpAdd`, `tpDuhamel`, `tpBluesStep1`, `u2Trig`,
  `u3Trig`: trigonometric-exponential polynomial engine for the periodic BLUES iteration.
- `epTermScaledCheck`, `epPairScaledCheck`, `c0u4ScaledAux`, `tpPosFrom`, `c0u4MasterD`:
  scaled integer-denominator check for the fourth-iterate size excess.

## Main results

- `u3_limit_check`, `u3_pos_check`, `c0u4_limit_check`: kernel-decidable identities verifying the
  exact rational values of the third and fourth periodic BLUES asymptotic size excess at
  $D = \alpha = 1, \beta = -1$.

## Source correspondence

- Section 5.2 (`sec:interface`, `eq:Delta`), line 820 in `BLUESPDE21JulyResub.tex`.
-/

namespace Papers.arxiv_2103_08356.SizeExcessKernel

public section

/-- Factorial function on natural numbers using only `Init`. -/
@[expose] def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Symmetric absolute difference $|p - q|$ on natural numbers. -/
@[expose] def natDiff (p q : Nat) : Nat := if p ≤ q then q - p else p - q

/-- Rational number encoded as numerator `Int` and shifted positive denominator `Nat` (`d - 1`). -/
abbrev QFrac := Int × Nat

/-- Constructs a `QFrac` representing `n / d` for positive `d`. -/
@[expose] def qf (n : Int) (d : Nat) : QFrac := (n, d - 1)

/-- Tests whether a `QFrac` has zero numerator. -/
@[expose] def qIsZero (q : QFrac) : Bool := q.1 == 0

/-- Decides equality of two rational values encoded as `QFrac`. -/
@[expose] def qEq (a b : QFrac) : Bool :=
  a.1 * ((b.2 + 1 : Nat) : Int) == b.1 * ((a.2 + 1 : Nat) : Int)

/-- Truncated toward-zero integer division by a natural number. -/
@[expose] def intDivNat : Int → Nat → Int
  | Int.ofNat k, g => Int.ofNat (k / g)
  | Int.negSucc k, g => -Int.ofNat ((k + 1) / g)

/-- Bounded two-step Euclidean algorithm returning a common divisor candidate. -/
@[expose] def fastGcdAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | _ + 1, 0, b => if b = 0 then 1 else b
  | k + 1, a, b =>
      let r := b % a
      if r = 0 then a else let r2 := a % r; if r2 = 0 then r else fastGcdAux k r2 r

/-- Normalizes `num / den` into a reduced `QFrac`, defaulting to `0` when `den = 0`. -/
@[expose] def qNorm (num : Int) (den : Nat) : QFrac :=
  if den = 0 then (0, 0)
  else
    let g0 := fastGcdAux 140 num.natAbs den
    let g := if g0 ≠ 0 ∧ num.natAbs % g0 = 0 ∧ den % g0 = 0 then g0 else 1
    (intDivNat num g, den / g - 1)

/-- Normalized sum of two `QFrac` values. -/
@[expose] def qAdd (a b : QFrac) : QFrac :=
  qNorm (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) ((a.2 + 1) * (b.2 + 1))

/-- Normalized product of two `QFrac` values. -/
@[expose] def qMul (a b : QFrac) : QFrac :=
  if a.1 == 0 || b.1 == 0 then (0, 0) else qNorm (a.1 * b.1) ((a.2 + 1) * (b.2 + 1))

/-- Normalized product of a `QFrac` with a natural number. -/
@[expose] def qMulNat (a : QFrac) (k : Nat) : QFrac :=
  if k == 0 || a.1 == 0 then (0, 0) else qNorm (a.1 * (k : Int)) (a.2 + 1)

/-- Normalized quotient of a `QFrac` by an integer (returning `0` when `k = 0`). -/
@[expose] def qDivInt (a : QFrac) (k : Int) : QFrac :=
  if k = 0 then (0, 0)
  else if 0 < k then qNorm a.1 ((a.2 + 1) * k.natAbs)
  else qNorm (-a.1) ((a.2 + 1) * k.natAbs)

/-- Exponential-polynomial represented as a list of `(m, j, c)` for $c t^j e^{-m t}$. -/
abbrev ExpPoly := List (Nat × Nat × QFrac)

/-- Sorted-merge helper for `epAdd`. -/
@[expose] def epAddAux (m1 j1 : Nat) (c1 : QFrac) (goR1 : ExpPoly → ExpPoly) :
    ExpPoly → ExpPoly
  | [] => (m1, j1, c1) :: goR1 []
  | (m2, j2, c2) :: r2 =>
      if m1 < m2 ∨ (m1 = m2 ∧ j1 < j2) then (m1, j1, c1) :: goR1 ((m2, j2, c2) :: r2)
      else if m2 < m1 ∨ (m2 = m1 ∧ j2 < j1) then (m2, j2, c2) :: epAddAux m1 j1 c1 goR1 r2
      else let c := qAdd c1 c2; if qIsZero c then goR1 r2 else (m1, j1, c) :: goR1 r2

/-- Adds two `ExpPoly` expressions by merging like `(m, j)` terms. -/
@[expose] def epAdd : ExpPoly → ExpPoly → ExpPoly
  | [], e2 => e2
  | (m1, j1, c1) :: r1, e2 => epAddAux m1 j1 c1 (epAdd r1) e2

/-- Scales an `ExpPoly` by a `QFrac` scalar. -/
@[expose] def epScale (q : QFrac) (e : ExpPoly) : ExpPoly :=
  if qIsZero q then [] else e.map fun (m, j, c) ↦ (m, j, qMul q c)

/-- Multiplies an `ExpPoly` by a single term `(m, j, c)`. -/
@[expose] def epMulTerm (m j : Nat) (c : QFrac) (e : ExpPoly) : ExpPoly :=
  if qIsZero c then [] else e.map fun (m', j', c') ↦ (m + m', j + j', qMul c c')

/-- Multiplies two `ExpPoly` expressions. -/
@[expose] def epMul (e1 e2 : ExpPoly) : ExpPoly :=
  e1.foldl (fun acc (m, j, c) ↦ epAdd acc (epMulTerm m j c e2)) []

/-- Duhamel integration of a single term when `m ≠ target`. -/
@[expose] def epDuhamelNeq (target m : Nat) : Nat → QFrac → ExpPoly
  | 0, c =>
      let a : Int := (target : Int) - (m : Int)
      if qIsZero c then []
      else let cq := qDivInt c a; epAdd [(m, 0, cq)] [(target, 0, (-cq.1, cq.2))]
  | j + 1, c =>
      let a : Int := (target : Int) - (m : Int)
      if qIsZero c then []
      else epAdd [(m, j + 1, qDivInt c a)]
        (epScale (-1, 0) (epDuhamelNeq target m j (qDivInt (qMulNat c (j + 1)) a)))

/-- Duhamel integration of a single term `(m, j, c)` against $e^{-\mathrm{target}(t - s)}$. -/
@[expose] def epDuhamelTerm (target m j : Nat) (c : QFrac) : ExpPoly :=
  if qIsZero c then []
  else if m = target then [(target, j + 1, qDivInt c ((j + 1 : Nat) : Int))]
  else epDuhamelNeq target m j c

/-- Duhamel integration of an `ExpPoly` against $e^{-\mathrm{target}(t - s)}$. -/
@[expose] def epDuhamel (target : Nat) (e : ExpPoly) : ExpPoly :=
  e.foldl (fun acc (m, j, c) ↦ epAdd acc (epDuhamelTerm target m j c)) []

/-- Checks that every term in an `ExpPoly` has finite limit as $t \to \infty$. -/
@[expose] def epAllLimitSafe (e : ExpPoly) : Bool :=
  e.all fun (m, j, _) ↦ decide (0 < m ∨ (m = 0 ∧ j = 0))

/-- Checks that every exponential rate $m$ in an `ExpPoly` is strictly positive. -/
@[expose] def epAllPosM (e : ExpPoly) : Bool := e.all fun (m, _, _) ↦ decide (0 < m)

/-- Extracts the constant limit of an `ExpPoly` as $t \to \infty$. -/
@[expose] def epLimit : ExpPoly → QFrac
  | [] => (0, 0)
  | (m, j, c) :: xs => qAdd (if m = 0 ∧ j = 0 then c else (0, 0)) (epLimit xs)

/-- List indexing with a default fallback value. -/
@[expose] def listGetD {α : Type _} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

/-- Helper for `listMapIdx` starting at index `i`. -/
@[expose] def listMapIdxAux {α β : Type _} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: listMapIdxAux f (i + 1) xs

/-- Maps a function with zero-based element index over a list. -/
@[expose] def listMapIdx {α β : Type _} (f : Nat → α → β) (l : List α) : List β :=
  listMapIdxAux f 0 l

/-- Trigonometric-exponential polynomial represented by `(cos_p, sin_p)` `ExpPoly` pairs. -/
abbrev TrigPoly := List (ExpPoly × ExpPoly)

/-- Spatial derivative $\partial_x$ on `TrigPoly`. -/
@[expose] def tpDeriv (U : TrigPoly) : TrigPoly :=
  listMapIdx (fun p (ap, bp) ↦ (epScale ((p : Int), 0) bp, epScale (-(p : Int), 0) ap)) U

/-- Single `(p, q)` harmonic product contribution to mode `r` in `tpMul`. -/
@[expose] def tpMulPair (U V : TrigPoly) (r p q : Nat) (acc2 : ExpPoly × ExpPoly) :
    ExpPoly × ExpPoly :=
  let (ap, bp) := listGetD U p ([], [])
  let (cq, dq) := listGetD V q ([], [])
  let acc3 := if p + q = r then
      (epAdd acc2.1 (epScale (1, 1) (epAdd (epMul ap cq) (epScale (-1, 0) (epMul bp dq)))),
       epAdd acc2.2 (epScale (1, 1) (epAdd (epMul ap dq) (epMul bp cq))))
    else acc2
  if natDiff p q = r then
    (epAdd acc3.1 (epScale (1, 1) (epAdd (epMul ap cq) (epMul bp dq))),
     epAdd acc3.2 (if q ≤ p then
         epScale (1, 1) (epAdd (epMul bp cq) (epScale (-1, 0) (epMul ap dq)))
       else epScale (1, 1) (epAdd (epMul ap dq) (epScale (-1, 0) (epMul bp cq)))))
  else acc3

/-- Product of two `TrigPoly` expressions. -/
@[expose] def tpMul (U V : TrigPoly) : TrigPoly :=
  let N1 := U.length - 1; let N2 := V.length - 1
  (List.range (N1 + N2 + 1)).map fun r ↦ (List.range (N1 + 1)).foldl
    (fun acc p ↦ (List.range (N2 + 1)).foldl (fun acc2 q ↦ tpMulPair U V r p q acc2) acc) ([], [])

/-- Difference of two `TrigPoly` expressions. -/
@[expose] def tpSub (U V : TrigPoly) : TrigPoly :=
  (List.range (max U.length V.length)).map fun p ↦
    let (a1, b1) := listGetD U p ([], []); let (a2, b2) := listGetD V p ([], [])
    (epAdd a1 (epScale (-1, 0) a2), epAdd b1 (epScale (-1, 0) b2))

/-- Sum of two `TrigPoly` expressions. -/
@[expose] def tpAdd (U V : TrigPoly) : TrigPoly :=
  (List.range (max U.length V.length)).map fun p ↦
    let (a1, b1) := listGetD U p ([], []); let (a2, b2) := listGetD V p ([], [])
    (epAdd a1 a2, epAdd b1 b2)

/-- Applies mode-by-mode Duhamel integration to a `TrigPoly`. -/
@[expose] def tpDuhamel (U : TrigPoly) : TrigPoly :=
  listMapIdx (fun p (ap, bp) ↦ (epDuhamel (p * p) ap, epDuhamel (p * p) bp)) U

/-- Zeroth periodic BLUES approximant $u^{(0)}(x, t) = e^{-t} \sin x$ at $D = 1$. -/
@[expose] def u0Trig : TrigPoly := [([], []), ([], [(1, 0, (1, 0))])]

/-- Second periodic BLUES approximant $u^{(2)}(x, t)$ at benchmark $D = \alpha = 1, \beta = -1$. -/
@[expose] def u2Trig : TrigPoly :=
  [ ([(0, 0, qf 25 96), (2, 0, qf (-1) 4), (4, 0, qf (-1) 16), (6, 0, qf 1 12),
      (8, 0, qf (-1) 32)], []),
    ([(1, 0, qf 1 32), (1, 1, qf (-1) 4), (3, 0, qf 1 16), (5, 0, qf (-3) 32)],
     [(1, 0, qf 27 32), (3, 0, qf 5 16), (5, 0, qf (-5) 32)]),
    ([(2, 0, qf 5 16), (4, 0, qf (-1) 4), (4, 1, qf (-1) 4), (6, 0, qf (-1) 16)],
     [(2, 0, qf (-3) 16), (4, 0, qf 1 4), (4, 1, qf (-1) 4), (6, 0, qf (-1) 16)]),
    ([(3, 0, qf (-7) 48), (5, 0, qf 7 32), (9, 0, qf (-7) 96)],
     [(3, 0, qf (-1) 48), (5, 0, qf 1 32), (9, 0, qf (-1) 96)]),
    ([(4, 0, qf 1 96), (6, 0, qf (-1) 40), (8, 0, qf 1 64), (16, 0, qf (-1) 960)],
     [(4, 0, qf 1 48), (6, 0, qf (-1) 20), (8, 0, qf 1 32), (16, 0, qf (-1) 480)]) ]

/-- One step of the Burgers-KPZ periodic BLUES iteration at $D = \alpha = 1, \beta = -1$. -/
@[expose] def tpBluesStep1 (U : TrigPoly) : TrigPoly :=
  let Ux := tpDeriv U; tpAdd u0Trig (tpDuhamel (tpSub (tpMul Ux Ux) (tpMul U Ux)))

/-- Third periodic BLUES approximant $u^{(3)}(x, t)$ at $D = \alpha = 1, \beta = -1$. -/
@[expose] def u3Trig : TrigPoly := tpBluesStep1 u2Trig

/-- Scaled integer check for the Laplace integral of
`(c1 * t ^ j1 * exp (-m1 * t)) * epEval e2 t`. -/
@[expose] def epTermScaledCheck (D m1 j1 : Nat) (c1 : QFrac) : ExpPoly → Bool × Int
  | [] => (true, 0)
  | (m2, j2, c2) :: tl =>
      let (ok, s) := epTermScaledCheck D m1 j1 c1 tl
      let den := (c1.2 + 1) * (c2.2 + 1) * (m1 + m2) ^ (j1 + j2 + 1)
      let num := c1.1 * c2.1 * ((natFact (j1 + j2) : Nat) : Int)
      (ok && (D % den == 0), s + num * ((D / den : Nat) : Int))

/-- Scaled integer check for the Laplace integral of `epEval e1 t * epEval e2 t`. -/
@[expose] def epPairScaledCheck (D : Nat) : ExpPoly → ExpPoly → Bool × Int
  | [], _ => (true, 0)
  | (m1, j1, c1) :: tl, e2 =>
      let (ok1, s1) := epTermScaledCheck D m1 j1 c1 e2
      let (ok2, s2) := epPairScaledCheck D tl e2
      (ok1 && ok2, s1 + s2)

/-- Scaled integer check for $\sum_{p \ge k, p \ne 0} p^2 \int_0^\infty (a_p^2 + b_p^2)\,ds$. -/
@[expose] def c0u4ScaledAux (D : Nat) : Nat → TrigPoly → Bool × Int
  | _, [] => (decide (0 < D), 0)
  | p, (ap, bp) :: tl =>
      let (okTl, sTl) := c0u4ScaledAux D (p + 1) tl
      if p = 0 then (okTl, sTl)
      else
        let (okA, sA) := epPairScaledCheck D ap ap
        let (okB, sB) := epPairScaledCheck D bp bp
        (okTl && okA && okB, sTl + ((p * p : Nat) : Int) * (sA + sB))

/-- Verifies that every mode $\ge k$ (except mode $0$) has strictly positive exponential decay. -/
@[expose] def tpPosFrom : Nat → TrigPoly → Bool
  | _, [] => true
  | k, (ap, bp) :: tl =>
      (if k = 0 then true else epAllPosM ap && epAllPosM bp) && tpPosFrom (k + 1) tl

/-- Common denominator multiplier for the exact rational check of $\Delta^{(4)}$. -/
@[expose] def c0u4MasterD : Nat := 4783835788413491501612668813724463963045888000000

/-- Kernel check for $\Delta^{(3)} = 9818293 / 40550400$. -/
theorem u3_limit_check :
    epAllLimitSafe (listGetD u3Trig 0 ([], [])).1 = true ∧
      qEq (epLimit (listGetD u3Trig 0 ([], [])).1) (qf 9818293 40550400) = true := by decide

/-- Kernel check that all oscillatory modes of `u3Trig` decay exponentially. -/
theorem u3_pos_check : tpPosFrom 0 u3Trig = true := by decide

/-- Kernel check for the exact rational value of $\Delta^{(4)}$. -/
theorem c0u4_limit_check :
    let res := c0u4ScaledAux c0u4MasterD 0 u3Trig
    res.1 = true ∧ res.2 * 3322108186398257987231020009530877752115200000 =
        2 * (c0u4MasterD : Int) * 783426724572559095135349494055765093820463409 := by decide

end

end Papers.arxiv_2103_08356.SizeExcessKernel
