module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Matrix-Power Certificate for Lemma E.2(2) Counterexample (`arXiv:2102.01567v4`)

Constructs the exact `8 × 8` rational second-moment transition matrix `mExact` for the 2-state,
1-action `TD(0)` counterexample chain, verifies an explicit 21-step squaring lower/upper bound
certificate in Lean's kernel, and exports algebraic helper identities for
`Counterexamples.TDLambdaLag`.

## Main declarations
* `bS`, `bI`, `bJ`, `lagBEquiv`, `stepNat`, `mExact`, `qCoeffReal`, `c0Real`, `lagMCoeff`,
  `lag_tdZero_step_arith`, `lagMCoeff_eq_zero_of_ne`, `lagMCoeff_eq_of_eq`, `lagMCoeff_stat_sum`,
  `lag_mExact_base_eq`, `lag_qCond_arith`, `lag_margin_mExact`.

## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{le:TDlambda1}` (2) (line 1840), `\label{thm:TDlambda}`
(line 707).
-/

public section
namespace Papers.arxiv_2102_01567
open Finset Matrix

section ExactNatMatrix

private def dScale : ℕ := 10 ^ 14
private def lDen : ℕ := 64000000000

private def qPos : List ℕ := [0, 0, 0, 19, 99, 36, 36, 0]
private def qNeg : List ℕ := [11, 4, 4, 0, 0, 0, 0, 171]
private def c0Num : List ℕ := [9, 9, 9, 9, 1, 1, 1, 1]

/-- State bit (`true` iff `4 ≤ r`) for `r : Fin 8`. -/
@[expose] def bS (r : Fin 8) : Bool := decide (4 ≤ r.1)

/-- First iterate bit for `r : Fin 8`. -/
@[expose] def bI (r : Fin 8) : Bool := decide ((r.1 / 2) % 2 = 1)

/-- Second iterate bit for `r : Fin 8`. -/
@[expose] def bJ (r : Fin 8) : Bool := decide (r.1 % 2 = 1)

/-- Equivalence between `Fin 8` and `Bool × Bool × Bool` via `(bS, bI, bJ)`. -/
@[expose] def lagBEquiv : Fin 8 ≃ Bool × Bool × Bool where
  toFun := fun c ↦ (bS c, bI c, bJ c)
  invFun := fun p ↦ ⟨4 * p.1.toNat + 2 * p.2.1.toNat + p.2.2.toNat, by
    rcases p with ⟨s, i, j⟩; cases s <;> cases i <;> cases j <;> decide⟩
  left_inv := fun c ↦ Fin.ext (by fin_cases c <;> decide)
  right_inv := fun p ↦ by
    rcases p with ⟨s, i, j⟩; cases s <;> cases i <;> cases j <;> decide

/-- Forward projection of `lagBEquiv`. -/
@[simp] theorem lagBEquiv_apply (c : Fin 8) : lagBEquiv c = (bS c, bI c, bJ c) := rfl

/-- First bit of `lagBEquiv.symm`. -/
@[simp] theorem lagBEquiv_symm_bS (s i j : Bool) :
    bS (lagBEquiv.symm (s, i, j)) = s := by
  cases s <;> cases i <;> cases j <;> decide

/-- Second bit of `lagBEquiv.symm`. -/
@[simp] theorem lagBEquiv_symm_bI (s i j : Bool) :
    bI (lagBEquiv.symm (s, i, j)) = i := by
  cases s <;> cases i <;> cases j <;> decide

/-- Third bit of `lagBEquiv.symm`. -/
@[simp] theorem lagBEquiv_symm_bJ (s i j : Bool) :
    bJ (lagBEquiv.symm (s, i, j)) = j := by
  cases s <;> cases i <;> cases j <;> decide

/-- Numerator of the `TD(0)` one-step update coefficient `(stepNat s s' i' i : ℝ) / 80000`. -/
@[expose] def stepNat (s s' i' i : Bool) : ℕ :=
  match s, s', i', i with
  | false, false, false, false => 79999
  | false, false, true, true => 80000
  | false, true, false, false => 79998
  | false, true, false, true => 1
  | false, true, true, true => 80000
  | true, false, false, false => 80000
  | true, false, true, false => 1
  | true, false, true, true => 79998
  | true, true, false, false => 80000
  | true, true, true, true => 79999
  | _, _, _, _ => 0

private def wNat (s' : Bool) : ℕ := if s' then 1 else 9

private def mNumFn (r c : Fin 8) : ℕ :=
  wNat (bS r) * stepNat (bS c) (bS r) (bI r) (bI c) * stepNat (bS c) (bS r) (bJ r) (bJ c)

private def mNumList : List (List ℕ) :=
  (List.finRange 8).map fun r ↦ (List.finRange 8).map fun c ↦ mNumFn r c

private def bLo0 : List (List ℕ) :=
  mNumList.map fun row ↦ row.map fun x ↦ (x * dScale) / lDen

private def bHi0 : List (List ℕ) :=
  mNumList.map fun row ↦ row.map fun x ↦ (x * dScale + lDen - 1) / lDen

private def dotNat : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotNat as bs
  | _, _ => 0

private def transposeNat (m : List (List ℕ)) : List (List ℕ) :=
  (List.finRange 8).map fun j ↦ m.map fun r ↦ r.getD j.1 0

private def mulDivLo (d : ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  let bt := transposeNat b
  a.map fun r ↦ bt.map fun c ↦ dotNat r c / d

private def mulDivHi (d : ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  let bt := transposeNat b
  a.map fun r ↦ bt.map fun c ↦ (dotNat r c + d - 1) / d

private def step3Lo (d : ℕ) (a : List (List ℕ)) : List (List ℕ) :=
  let p1 := mulDivLo d a a
  let p2 := mulDivLo d p1 p1
  mulDivLo d p2 p2

private def step3Hi (d : ℕ) (a : List (List ℕ)) : List (List ℕ) :=
  let p1 := mulDivHi d a a
  let p2 := mulDivHi d p1 p1
  mulDivHi d p2 p2

private def iterSqLo (d : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, a => a
  | n + 1, a => let p := iterSqLo d n a; mulDivLo d p p

private def iterSqHi (d : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, a => a
  | n + 1, a => let p := iterSqHi d n a; mulDivHi d p p

private def matVecDot (q : List ℕ) (a : List (List ℕ)) (c : List ℕ) : ℕ :=
  dotNat q (a.map fun r ↦ dotNat r c)

private def lo0 : List (List ℕ) :=
  [
    [89997750014062, 0, 0, 0,
     90000000000000, 0, 0, 0],
    [0, 89998875000000, 0, 0,
     1125000000, 89997750000000, 0, 0],
    [0, 0, 89998875000000, 0,
     1125000000, 0, 89997750000000, 0],
    [0, 0, 0, 90000000000000,
     14062, 1124971875, 1124971875, 89995500056250],
    [9999500006250, 124996875, 124996875, 1562,
     10000000000000, 0, 0, 0],
    [0, 9999750000000, 0, 125000000,
     0, 9999875000000, 0, 0],
    [0, 0, 9999750000000, 125000000,
     0, 0, 9999875000000, 0],
    [0, 0, 0, 10000000000000,
     0, 0, 0, 9999750001562]
  ]

private def lo3 : List (List ℕ) :=
  [
    [89982136648807, 719898977, 719898977, 12534,
     89984611226827, 607411915, 607411915, 9863],
    [719880980, 89989560548361, 12541, 719943691,
     1732300544, 89988660643278, 17461, 607427099],
    [719880980, 12541, 89989560548361, 719943691,
     1732300544, 17461, 89988660643278, 607427099],
    [12539, 719925695, 719925695, 89996985095844,
     39115, 1732366352, 1732366352, 89992710277385],
    [9997790228054, 192473024, 192473024, 4344,
     9998065177512, 179973618, 179973618, 3766],
    [67488524, 9998740071474, 1939, 192489960,
     179978118, 9998640084301, 3767, 179982898],
    [67488524, 1939, 9998740071474, 192489960,
     179978118, 3767, 9998640084301, 179982898],
    [1096, 67493587, 67493587, 9999690009070,
     3768, 179987399, 179987399, 9999215028085]
  ]

private def lo6 : List (List ℕ) :=
  [
    [89857507321746, 6382043916, 6382043916, 511653,
     89859978599788, 6269656027, 6269656027, 494805],
    [6381884375, 89915259858489, 511701, 6386017739,
     7393623756, 89914360753091, 573282, 6273324882],
    [6381884375, 511701, 89915259858489, 6386017739,
     7393623756, 573282, 89914360753091, 6273324882],
    [511684, 6385858117, 6385858117, 89973049832265,
     665757, 7397972846, 7397972846, 89968776136555],
    [9983942850777, 821493208, 821493208, 73963,
     9984217433577, 809004822, 809004822, 71810],
    [696611030, 9990484528119, 63695, 822017527,
     809025050, 9990384629799, 71818, 809490881],
    [696611030, 63695, 9990484528119, 822017527,
     809025050, 71818, 9990384629799, 809490881],
    [54983, 697053526, 697053526, 9997030527115,
     71821, 809511124, 809511124, 9996555670880]
  ]

private def lo9 : List (List ℕ) :=
  [
    [88866692329829, 51230335931, 51230335931, 30001129,
     88869137368978, 51118738425, 51118738425, 29870775],
    [51229055257, 89323084108681, 30000859, 51492409618,
     52235366209, 89322191376527, 30513539, 51378314380],
    [51229055257, 30000859, 89323084108681, 51492409618,
     52235366209, 30513539, 89322191376527, 51378314380],
    [30000091, 51491122549, 51491122549, 89781822354220,
     31169838, 52500634907, 52500634907, 89777557628971],
    [9873854885290, 5803784466, 5803784466, 3463259,
     9874126552710, 5791383907, 5791383907, 3448490],
    [5679717834, 9924687930722, 3390389, 5833549687,
     5791528705, 9924588740530, 3448630, 5820867234],
    [5679717834, 3390389, 9924687930722, 5833549687,
     5791528705, 3448630, 9924588740530, 5820867234],
    [3319024, 5708844343, 5708844343, 9975782963906,
     3448717, 5821012787, 5821012787, 9975309104392]
  ]

private def lo12 : List (List ℕ) :=
  [
    [81325037883270, 382447885166, 382447885166, 1802062307,
     81327282974994, 382342422602, 382342422602, 1801019843],
    [382438324611, 84725492532316, 1802019377, 398431306225,
     383402040204, 84724649265903, 1806003425, 398306476083],
    [382438324611, 1802019377, 84725492532316, 398431306225,
     383402040204, 1806003425, 84724649265903, 398306476083],
    [1801975740, 398421347319, 398421347319, 88268151173466,
     1811000105, 399410359592, 399410359592, 88263957479632],
    [9035912962403, 42599161606, 42599161606, 201221834,
     9036162413836, 42587442758, 42587442758, 201105695],
    [42481429405, 9413849918429, 200667042, 44380038132,
     42588507544, 9413756224349, 201110961, 44366163013],
    [42481429405, 200667042, 9413849918429, 44380038132,
     42588507544, 201110961, 9413756224349, 44366163013],
    [200113705, 44257381759, 44257381759, 9807596760329,
     201116147, 44367272403, 44367272403, 9807130793217]
  ]

private def lo15 : List (List ℕ) :=
  [
    [40057466818751, 1746414101753, 1746414101753, 76157144850,
     40058607717705, 1746347421187, 1746347421187, 76149161174],
    [1746370444644, 55581559582721, 76154735927, 2423182893635,
     1747044631071, 55581028834134, 76179050269, 2422998224185],
    [1746370444644, 76154735927, 55581559582721, 2423182893635,
     1747044631071, 76179050269, 55581028834134, 2422998224185],
    [76153356347, 2423122325765, 2423122325765, 77122088221002,
     76209980679, 2423965606711, 2423965606711, 77118418898640],
    [4450733868036, 194111216851, 194111216851, 8467773478,
     4450860633419, 194103807433, 194103807433, 8466885961],
    [194033751746, 6175669870455, 8464338914, 269336243957,
     194108660512, 6175610900043, 8467041544, 269315720749],
    [194033751746, 8464338914, 6175669870455, 269336243957,
     194108660512, 8467041544, 6175610900043, 269315720749],
    [8461020051, 269228756925, 269228756925, 8569141662682,
     8467311472, 269322455112, 269322455112, 8568733959229]
  ]

private def lo18 : List (List ℕ) :=
  [
    [174626743822, 224816345076, 224816345076, 289439305045,
     174636604648, 224817134711, 224817134711, 289424994787],
    [224810726347, 2172975181646, 289419119428, 2797486913378,
     224844611504, 2172984641626, 289447415271, 2797350956126],
    [224810726347, 289419119428, 2172975181646, 2797486913378,
     224844611504, 289447415271, 2172984641626, 2797350956126],
    [289424848743, 2797416990624, 2797416990624, 27040085683647,
     289495754166, 2797692849564, 2797692849564, 27038794298372],
    [19403096991, 24982109855, 24982109855, 32166193183,
     19404192699, 24982197638, 24982197638, 32164602850],
    [24979057329, 241442737958, 32160823918, 310862531021,
     24982822396, 241443789401, 32163968214, 310847423198],
    [24979057329, 32160823918, 241442737958, 310862531021,
     24982822396, 32163968214, 241443789401, 310847423198],
    [32158334474, 310824545118, 310824545118, 3004460698751,
     32166212865, 310855196182, 310855196182, 3004317211177]
  ]

private def lo21 : List (List ℕ) :=
  [
    [1066944, 9602345, 9602345, 86425039,
     1067190, 9603220, 9603220, 86420910],
    [9602105, 86417545, 86417541, 777793269,
     9604314, 86425418, 86425415, 777756108],
    [9602105, 86417541, 86417545, 777793269,
     9604314, 86425415, 86425418, 777756108],
    [86420722, 777773828, 777773828, 7000283006,
     86440599, 777844694, 777844694, 6999948552],
    [118570, 1067119, 1067119, 9604510,
     118598, 1067216, 1067216, 9604051],
    [1066997, 9602824, 9602823, 86429348,
     1067243, 9603699, 9603698, 86425219],
    [1066997, 9602823, 9602824, 86429348,
     1067243, 9603698, 9603699, 86425219],
    [9602323, 86419506, 86419506, 777810951,
     9604532, 86427380, 86427380, 777773789]
  ]

private def hi0 : List (List ℕ) :=
  [
    [89997750014063, 0, 0, 0,
     90000000000000, 0, 0, 0],
    [0, 89998875000000, 0, 0,
     1125000000, 89997750000000, 0, 0],
    [0, 0, 89998875000000, 0,
     1125000000, 0, 89997750000000, 0],
    [0, 0, 0, 90000000000000,
     14063, 1124971875, 1124971875, 89995500056250],
    [9999500006250, 124996875, 124996875, 1563,
     10000000000000, 0, 0, 0],
    [0, 9999750000000, 0, 125000000,
     0, 9999875000000, 0, 0],
    [0, 0, 9999750000000, 125000000,
     0, 0, 9999875000000, 0],
    [0, 0, 0, 10000000000000,
     0, 0, 0, 9999750001563]
  ]

private def hi3 : List (List ℕ) :=
  [
    [89982136648827, 719898985, 719898985, 12549,
     89984611226844, 607411923, 607411923, 9877],
    [719880988, 89989560548369, 12546, 719943700,
     1732300553, 89988660643286, 17468, 607427108],
    [719880988, 12546, 89989560548369, 719943700,
     1732300553, 17468, 89988660643286, 607427108],
    [12546, 719925702, 719925702, 89996985095854,
     39124, 1732366360, 1732366360, 89992710277396],
    [9997790228060, 192473028, 192473028, 4348,
     9998065177518, 179973622, 179973622, 3770],
    [67488527, 9998740071477, 1942, 192489965,
     179978121, 9998640084305, 3770, 179982903],
    [67488527, 1942, 9998740071477, 192489965,
     179978121, 3770, 9998640084305, 179982903],
    [1098, 67493589, 67493589, 9999690009074,
     3770, 179987402, 179987402, 9999215028089]
  ]

private def hi6 : List (List ℕ) :=
  [
    [89857507321940, 6382044008, 6382044008, 511797,
     89859978599978, 6269656118, 6269656118, 494949],
    [6381884461, 89915259858577, 511770, 6386017843,
     7393623843, 89914360753179, 573353, 6273324987],
    [6381884461, 511770, 89915259858577, 6386017843,
     7393623843, 573353, 89914360753179, 6273324987],
    [511756, 6385858191, 6385858191, 89973049832373,
     665831, 7397972922, 7397972922, 89968776136665],
    [9983942850805, 821493224, 821493224, 73984,
     9984217433604, 809004838, 809004838, 71831],
    [696611044, 9990484528133, 63708, 822017545,
     809025064, 9990384629813, 71831, 809490899],
    [696611044, 63708, 9990484528133, 822017545,
     809025064, 71831, 9990384629813, 809490899],
    [54994, 697053538, 697053538, 9997030527133,
     71833, 809511137, 809511137, 9996555670899]
  ]

private def hi9 : List (List ℕ) :=
  [
    [88866692331411, 51230336708, 51230336708, 30002314,
     88869137370556, 51118739200, 51118739200, 29871958],
    [51229055979, 89323084109419, 30001456, 51492410498,
     52235366932, 89322191377265, 30514136, 51378315262],
    [51229055979, 30001456, 89323084109419, 51492410498,
     52235366932, 30514136, 89322191377265, 51378315262],
    [30000695, 51491123169, 51491123169, 89781822355135,
     31170445, 52500635532, 52500635532, 89777557629889],
    [9873854885475, 5803784561, 5803784561, 3463398,
     9874126552894, 5791384002, 5791384002, 3448629],
    [5679717921, 9924687930810, 3390464, 5833549793,
     5791528793, 9924588740618, 3448705, 5820867340],
    [5679717921, 3390464, 9924687930810, 5833549793,
     5791528793, 3448705, 9924588740618, 5820867340],
    [3319096, 5708844418, 5708844418, 9975782964017,
     3448789, 5821012863, 5821012863, 9975309104503]
  ]

private def hi12 : List (List ℕ) :=
  [
    [81325037894954, 382447891080, 382447891080, 1802071405,
     81327282986676, 382342428515, 382342428515, 1801028940],
    [382438330100, 84725492538007, 1802024014, 398431313139,
     383402045694, 84724649271593, 1806008064, 398306482998],
    [382438330100, 1802024014, 84725492538007, 398431313139,
     383402045694, 1806008064, 84724649271593, 398306482998],
    [1801980405, 398421352204, 398421352204, 88268151180779,
     1811004776, 399410364483, 399410364483, 88263957486948],
    [9035912963712, 42599162274, 42599162274, 201222856,
     9036162415144, 42587443426, 42587443426, 201106717],
    [42481430024, 9413849919070, 200667568, 44380038910,
     42588508163, 9413756224990, 201111486, 44366163791],
    [42481430024, 200667568, 9413849919070, 44380038910,
     42588508163, 201111486, 9413756224990, 44366163791],
    [200114230, 44257382310, 44257382310, 9807596761153,
     201116673, 44367272955, 44367272955, 9807130794042]
  ]

private def hi15 : List (List ℕ) :=
  [
    [40057466866447, 1746414131240, 1746414131240, 76157195704,
     40058607765402, 1746347450675, 1746347450675, 76149212025],
    [1746370471803, 55581559614642, 76154762332, 2423182938251,
     1747044658233, 55581028866055, 76179076675, 2422998268801],
    [1746370471803, 76154762332, 55581559614642, 2423182938251,
     1747044658233, 76179076675, 55581028866055, 2422998268801],
    [76153383112, 2423122357672, 2423122357672, 77122088274625,
     76210007453, 2423965638622, 2423965638622, 77118418952264],
    [4450733873342, 194111220138, 194111220138, 8467779142,
     4450860638726, 194103810720, 194103810720, 8466891624],
    [194033754770, 6175669874010, 8464341857, 269336248926,
     194108663537, 6175610903598, 8467044487, 269315725718],
    [194033754770, 8464341857, 6175669874010, 269336248926,
     194108663537, 8467044487, 6175610903598, 269315725718],
    [8461023030, 269228760478, 269228760478, 8569141668653,
     8467314451, 269322458666, 269322458666, 8568733965200]
  ]

private def hi18 : List (List ℕ) :=
  [
    [174626747083, 224816354564, 224816354564, 289439351618,
     174636607908, 224817144200, 224817144200, 289425041358],
    [224810733952, 2172975200773, 289419137058, 2797486984697,
     224844619110, 2172984660754, 289447432901, 2797351027442],
    [224810733952, 289419137058, 2172975200773, 2797486984697,
     224844619110, 289447432901, 2172984660754, 2797351027442],
    [289424876413, 2797417046130, 2797417046130, 27040085862218,
     289495781841, 2797692905073, 2797692905073, 27038794476936],
    [19403097355, 24982110912, 24982110912, 32166198365,
     19404193062, 24982198694, 24982198694, 32164608032],
    [24979058175, 241442740085, 32160825879, 310862538951,
     24982823242, 241443791528, 32163970175, 310847431129],
    [24979058175, 32160825879, 241442740085, 310862538951,
     24982823242, 32163970175, 241443791528, 310847431129],
    [32158337549, 310824551287, 310824551287, 3004460718599,
     32166215941, 310855202352, 310855202352, 3004317231025]
  ]

private def hi21 : List (List ℕ) :=
  [
    [1066946, 9602348, 9602348, 86425057,
     1067191, 9603223, 9603223, 86420928],
    [9602108, 86417553, 86417550, 777793330,
     9604317, 86425427, 86425424, 777756169],
    [9602108, 86417550, 86417553, 777793330,
     9604317, 86425424, 86425427, 777756169],
    [86420735, 777773885, 777773885, 7000283414,
     86440613, 777844751, 777844751, 6999948959],
    [118571, 1067120, 1067120, 9604513,
     118599, 1067217, 1067217, 9604054],
    [1066999, 9602826, 9602825, 86429356,
     1067244, 9603701, 9603700, 86425226],
    [1066999, 9602825, 9602826, 86429356,
     1067244, 9603700, 9603701, 86425226],
    [9602326, 86419513, 86419513, 777810997,
     9604534, 86427387, 86427387, 777773835]
  ]

private lemma lo0_eq : bLo0 = lo0 := by decide

private lemma lo_step3_0 : step3Lo dScale lo0 = lo3 := by decide

private lemma lo_step3_3 : step3Lo dScale lo3 = lo6 := by decide

private lemma lo_step3_6 : step3Lo dScale lo6 = lo9 := by decide

private lemma lo_step3_9 : step3Lo dScale lo9 = lo12 := by decide

private lemma lo_step3_12 : step3Lo dScale lo12 = lo15 := by decide

private lemma lo_step3_15 : step3Lo dScale lo15 = lo18 := by decide

private lemma lo_step3_18 : step3Lo dScale lo18 = lo21 := by decide

private lemma hi0_eq : bHi0 = hi0 := by decide

private lemma hi_step3_0 : step3Hi dScale hi0 = hi3 := by decide

private lemma hi_step3_3 : step3Hi dScale hi3 = hi6 := by decide

private lemma hi_step3_6 : step3Hi dScale hi6 = hi9 := by decide

private lemma hi_step3_9 : step3Hi dScale hi9 = hi12 := by decide

private lemma hi_step3_12 : step3Hi dScale hi12 = hi15 := by decide

private lemma hi_step3_15 : step3Hi dScale hi15 = hi18 := by decide

private lemma hi_step3_18 : step3Hi dScale hi18 = hi21 := by decide

private lemma iterSqLo_add_three (n : ℕ) :
    iterSqLo dScale (n + 3) bLo0 = step3Lo dScale (iterSqLo dScale n bLo0) := rfl

private lemma iterSqHi_add_three (n : ℕ) :
    iterSqHi dScale (n + 3) bHi0 = step3Hi dScale (iterSqHi dScale n bHi0) := rfl

private lemma iterSqLo_21_eq : iterSqLo dScale 21 bLo0 = lo21 := by
  have h0 : iterSqLo dScale 0 bLo0 = lo0 := lo0_eq
  have h3 : iterSqLo dScale 3 bLo0 = lo3 := by rw [iterSqLo_add_three 0, h0]; exact lo_step3_0
  have h6 : iterSqLo dScale 6 bLo0 = lo6 := by rw [iterSqLo_add_three 3, h3]; exact lo_step3_3
  have h9 : iterSqLo dScale 9 bLo0 = lo9 := by rw [iterSqLo_add_three 6, h6]; exact lo_step3_6
  have h12 : iterSqLo dScale 12 bLo0 = lo12 := by rw [iterSqLo_add_three 9, h9]; exact lo_step3_9
  have h15 : iterSqLo dScale 15 bLo0 = lo15 := by
    rw [iterSqLo_add_three 12, h12]; exact lo_step3_12
  have h18 : iterSqLo dScale 18 bLo0 = lo18 := by
    rw [iterSqLo_add_three 15, h15]; exact lo_step3_15
  rw [iterSqLo_add_three 18, h18]; exact lo_step3_18

private lemma iterSqHi_21_eq : iterSqHi dScale 21 bHi0 = hi21 := by
  have h0 : iterSqHi dScale 0 bHi0 = hi0 := hi0_eq
  have h3 : iterSqHi dScale 3 bHi0 = hi3 := by rw [iterSqHi_add_three 0, h0]; exact hi_step3_0
  have h6 : iterSqHi dScale 6 bHi0 = hi6 := by rw [iterSqHi_add_three 3, h3]; exact hi_step3_3
  have h9 : iterSqHi dScale 9 bHi0 = hi9 := by rw [iterSqHi_add_three 6, h6]; exact hi_step3_6
  have h12 : iterSqHi dScale 12 bHi0 = hi12 := by rw [iterSqHi_add_three 9, h9]; exact hi_step3_9
  have h15 : iterSqHi dScale 15 bHi0 = hi15 := by
    rw [iterSqHi_add_three 12, h12]; exact hi_step3_12
  have h18 : iterSqHi dScale 18 bHi0 = hi18 := by
    rw [iterSqHi_add_three 15, h15]; exact hi_step3_15
  rw [iterSqHi_add_three 18, h18]; exact hi_step3_18

private theorem kernel_decide_margin :
    5000000 + matVecDot qNeg (iterSqHi dScale 21 bHi0) c0Num ≤
      matVecDot qPos (iterSqLo dScale 21 bLo0) c0Num := by
  rw [iterSqLo_21_eq, iterSqHi_21_eq]
  decide

private lemma dotNat_eq_sum : ∀ (n : ℕ) (as bs : List ℕ), as.length = n → bs.length = n →
    (dotNat as bs : ℝ) = ∑ k : Fin n, (as.getD k.1 0 : ℝ) * (bs.getD k.1 0 : ℝ)
  | 0, [], [], _, _ => by simp only [dotNat, Finset.univ_eq_empty, sum_empty, Nat.cast_zero]
  | n + 1, a :: as, b :: bs, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    rw [dotNat, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      dotNat_eq_sum n as bs ha hb]

private lemma list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) (d : α) : l.getD i d = l[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma length_mNumList : mNumList.length = 8 := by
  simp only [mNumList, List.length_map, List.length_finRange]

private lemma length_row_mNumList {r : List ℕ} (hr : r ∈ mNumList) : r.length = 8 := by
  simp only [mNumList, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp only [List.length_map, List.length_finRange]

private lemma length_bLo0 : bLo0.length = 8 := by
  simp only [bLo0, List.length_map, length_mNumList]

private lemma length_row_bLo0 {r : List ℕ} (hr : r ∈ bLo0) : r.length = 8 := by
  simp only [bLo0, List.mem_map] at hr
  rcases hr with ⟨row, hrow, rfl⟩
  simp only [List.length_map, length_row_mNumList hrow]

private lemma length_bHi0 : bHi0.length = 8 := by
  simp only [bHi0, List.length_map, length_mNumList]

private lemma length_row_bHi0 {r : List ℕ} (hr : r ∈ bHi0) : r.length = 8 := by
  simp only [bHi0, List.mem_map] at hr
  rcases hr with ⟨row, hrow, rfl⟩
  simp only [List.length_map, length_row_mNumList hrow]

private lemma length_iterSqLo (d : ℕ) (a : List (List ℕ)) (ha : a.length = 8)
    (hrow : ∀ r ∈ a, r.length = 8) :
    ∀ n : ℕ, (iterSqLo d n a).length = 8 ∧ ∀ r ∈ iterSqLo d n a, r.length = 8
  | 0 => ⟨ha, hrow⟩
  | n + 1 => by
    obtain ⟨ih1, _⟩ := length_iterSqLo d a ha hrow n
    simp only [iterSqLo, mulDivLo, List.length_map, ih1, true_and]
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp only [transposeNat, List.length_map, List.length_finRange]

private lemma length_iterSqHi (d : ℕ) (a : List (List ℕ)) (ha : a.length = 8)
    (hrow : ∀ r ∈ a, r.length = 8) :
    ∀ n : ℕ, (iterSqHi d n a).length = 8 ∧ ∀ r ∈ iterSqHi d n a, r.length = 8
  | 0 => ⟨ha, hrow⟩
  | n + 1 => by
    obtain ⟨ih1, _⟩ := length_iterSqHi d a ha hrow n
    simp only [iterSqHi, mulDivHi, List.length_map, ih1, true_and]
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp only [transposeNat, List.length_map, List.length_finRange]

private noncomputable def toRealMat (d : ℕ) (a : List (List ℕ)) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ ((a.getD i.1 []).getD j.1 0 : ℝ) / (d : ℝ)

private lemma toRealMat_nonneg (d : ℕ) (a : List (List ℕ)) (i j : Fin 8) :
    0 ≤ toRealMat d a i j := by
  dsimp [toRealMat]; positivity

private lemma nat_div_le_div (m d : ℕ) : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self m d

private lemma div_le_nat_div_ceil (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) ≤ (((m + d - 1) / d : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hpos]
  have hmod : (m + d - 1) % d ≤ d - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hd)
  have hdiv := Nat.div_add_mod (m + d - 1) d
  have hle : m ≤ ((m + d - 1) / d) * d := by rw [mul_comm]; omega
  exact_mod_cast hle

private lemma matrix_mul_mono_nonneg' {A A' B B' : Matrix (Fin 8) (Fin 8) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hB0 : ∀ i j, 0 ≤ B i j)
    (hAA : ∀ i j, A i j ≤ A' i j) (hBB : ∀ i j, B i j ≤ B' i j) (i j : Fin 8) :
    (A * B) i j ≤ (A' * B') i j := by
  simp only [Matrix.mul_apply]
  exact sum_le_sum fun k _ ↦ mul_le_mul (hAA i k) (hBB k j) (hB0 k j)
    ((hA0 i k).trans (hAA i k))

private lemma toRealMat_mulDivLo_le {d : ℕ} (hd : 0 < d) {a b : List (List ℕ)}
    (ha : a.length = 8) (har : ∀ r ∈ a, r.length = 8)
    (hb : b.length = 8) (_hbr : ∀ r ∈ b, r.length = 8) (i j : Fin 8) :
    toRealMat d (mulDivLo d a b) i j ≤ (toRealMat d a * toRealMat d b) i j := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hi : i.1 < a.length := by rw [ha]; exact i.2
  have hj : j.1 < (transposeNat b).length := by simp [transposeNat]
  have hget : ((mulDivLo d a b).getD i.1 []).getD j.1 0 =
      dotNat a[i.1] ((transposeNat b)[j.1]) / d := by
    simp [mulDivLo, hi, hj]
  have hr_len : a[i.1].length = 8 := har a[i.1] (List.getElem_mem hi)
  have hc_len : (transposeNat b)[j.1].length = 8 := by simp [transposeNat, hb]
  have hc_elem (k : Fin 8) : ((transposeNat b)[j.1]).getD k.1 0 = (b.getD k.1 []).getD j.1 0 := by
    have hk : k.1 < b.length := by rw [hb]; exact k.2
    simp [transposeNat, hk]
  have hsum : ((dotNat a[i.1] ((transposeNat b)[j.1]) : ℕ) : ℝ) / ((d : ℝ) * (d : ℝ)) =
      (toRealMat d a * toRealMat d b) i j := by
    rw [dotNat_eq_sum 8 _ _ hr_len hc_len, Matrix.mul_apply, Finset.sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [toRealMat, Matrix.of_apply, list_getD_eq_getElem, hi, hc_elem k]
    field_simp [hd0.ne']
  rw [toRealMat, Matrix.of_apply, hget]
  refine (div_le_div_of_nonneg_right (nat_div_le_div _ d) hd0.le).trans_eq ?_
  rw [div_div, hsum]

private lemma le_toRealMat_mulDivHi {d : ℕ} (hd : 0 < d) {a b : List (List ℕ)}
    (ha : a.length = 8) (har : ∀ r ∈ a, r.length = 8)
    (hb : b.length = 8) (_hbr : ∀ r ∈ b, r.length = 8) (i j : Fin 8) :
    (toRealMat d a * toRealMat d b) i j ≤ toRealMat d (mulDivHi d a b) i j := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hi : i.1 < a.length := by rw [ha]; exact i.2
  have hj : j.1 < (transposeNat b).length := by simp [transposeNat]
  have hget : ((mulDivHi d a b).getD i.1 []).getD j.1 0 =
      (dotNat a[i.1] ((transposeNat b)[j.1]) + d - 1) / d := by
    simp [mulDivHi, hi, hj]
  have hr_len : a[i.1].length = 8 := har a[i.1] (List.getElem_mem hi)
  have hc_len : (transposeNat b)[j.1].length = 8 := by simp [transposeNat, hb]
  have hc_elem (k : Fin 8) : ((transposeNat b)[j.1]).getD k.1 0 = (b.getD k.1 []).getD j.1 0 := by
    have hk : k.1 < b.length := by rw [hb]; exact k.2
    simp [transposeNat, hk]
  have hsum : ((dotNat a[i.1] ((transposeNat b)[j.1]) : ℕ) : ℝ) / ((d : ℝ) * (d : ℝ)) =
      (toRealMat d a * toRealMat d b) i j := by
    rw [dotNat_eq_sum 8 _ _ hr_len hc_len, Matrix.mul_apply, Finset.sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [toRealMat, Matrix.of_apply, list_getD_eq_getElem, hi, hc_elem k]
    field_simp [hd0.ne']
  rw [show toRealMat d (mulDivHi d a b) i j =
      (((mulDivHi d a b).getD i.1 []).getD j.1 0 : ℝ) / (d : ℝ) from rfl,
    hget, ← hsum, ← div_div]
  exact div_le_div_of_nonneg_right (div_le_nat_div_ceil _ d hd) hd0.le

/-- Exact `8 × 8` second-moment transition matrix for the `TD(0)` counterexample chain. -/
noncomputable def mExact : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ (mNumFn r c : ℝ) / (lDen : ℝ)

private lemma mExact_nonneg (r c : Fin 8) : 0 ≤ mExact r c := by dsimp [mExact]; positivity

private lemma mExact_pow_nonneg : ∀ (k : ℕ) (i j : Fin 8), 0 ≤ (mExact ^ k) i j
  | 0, i, j => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    exact sum_nonneg fun w _ ↦ mul_nonneg (mExact_nonneg i w) (mExact_pow_nonneg k w j)

private lemma bLo0_le_mExact (i j : Fin 8) : toRealMat dScale bLo0 i j ≤ mExact i j := by
  have hd : (0 : ℝ) < dScale := by norm_num [dScale]
  have hl : 0 < lDen := by norm_num [lDen]
  have hget : (bLo0.getD i.1 []).getD j.1 0 = (mNumFn i j * dScale) / lDen := by
    have hi : i.1 < bLo0.length := by rw [length_bLo0]; exact i.2
    rw [list_getD_eq_getElem bLo0 hi]
    have hj : j.1 < bLo0[i.1].length := by
      rw [length_row_bLo0 (List.getElem_mem hi)]; exact j.2
    rw [list_getD_eq_getElem _ hj]
    simp only [bLo0, mNumList, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [toRealMat, Matrix.of_apply, hget, mExact, Matrix.of_apply]
  refine (div_le_div_of_nonneg_right (nat_div_le_div _ lDen) hd.le).trans_eq ?_
  rw [Nat.cast_mul]; field_simp [hd.ne', (Nat.cast_pos.mpr hl).ne']

private lemma mExact_le_bHi0 (i j : Fin 8) : mExact i j ≤ toRealMat dScale bHi0 i j := by
  have hd : (0 : ℝ) < dScale := by norm_num [dScale]
  have hl : 0 < lDen := by norm_num [lDen]
  have hget : (bHi0.getD i.1 []).getD j.1 0 = (mNumFn i j * dScale + lDen - 1) / lDen := by
    have hi : i.1 < bHi0.length := by rw [length_bHi0]; exact i.2
    rw [list_getD_eq_getElem bHi0 hi]
    have hj : j.1 < bHi0[i.1].length := by
      rw [length_row_bHi0 (List.getElem_mem hi)]; exact j.2
    rw [list_getD_eq_getElem _ hj]
    simp only [bHi0, mNumList, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [toRealMat, Matrix.of_apply, hget, mExact, Matrix.of_apply]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (div_le_nat_div_ceil (mNumFn i j * dScale) lDen hl) hd.le)
  rw [Nat.cast_mul]; field_simp [hd.ne', (Nat.cast_pos.mpr hl).ne']

private lemma iterSqLo_le_pow (n : ℕ) (i j : Fin 8) :
    toRealMat dScale (iterSqLo dScale n bLo0) i j ≤ (mExact ^ (2 ^ n)) i j := by
  induction n generalizing i j with
  | zero => simpa [iterSqLo] using bLo0_le_mExact i j
  | succ n ih =>
    have hlen := length_iterSqLo dScale bLo0 length_bLo0 (fun _ ↦ length_row_bLo0) n
    have hd : 0 < dScale := by norm_num [dScale]
    have h1 := toRealMat_mulDivLo_le hd hlen.1 hlen.2 hlen.1 hlen.2 i j
    have h2 := matrix_mul_mono_nonneg' (toRealMat_nonneg dScale _) (toRealMat_nonneg dScale _)
      ih ih i j
    have hpow : mExact ^ (2 ^ (n + 1)) = mExact ^ (2 ^ n) * mExact ^ (2 ^ n) := by
      rw [pow_succ', two_mul, pow_add]
    exact (h1.trans h2).trans_eq (congrFun (congrFun hpow.symm i) j)

private lemma pow_le_iterSqHi (n : ℕ) (i j : Fin 8) :
    (mExact ^ (2 ^ n)) i j ≤ toRealMat dScale (iterSqHi dScale n bHi0) i j := by
  induction n generalizing i j with
  | zero => simpa [iterSqHi] using mExact_le_bHi0 i j
  | succ n ih =>
    have hlen := length_iterSqHi dScale bHi0 length_bHi0 (fun _ ↦ length_row_bHi0) n
    have hd : 0 < dScale := by norm_num [dScale]
    have h1 := le_toRealMat_mulDivHi hd hlen.1 hlen.2 hlen.1 hlen.2 i j
    have h2 := matrix_mul_mono_nonneg' (mExact_pow_nonneg (2 ^ n))
      (mExact_pow_nonneg (2 ^ n)) ih ih i j
    have hpow : mExact ^ (2 ^ (n + 1)) = mExact ^ (2 ^ n) * mExact ^ (2 ^ n) := by
      rw [pow_succ', two_mul, pow_add]
    exact (congrFun (congrFun hpow i) j).symm ▸ (h2.trans h1)

private lemma matVecDot_eq (q : List ℕ) (hq : q.length = 8) (a : List (List ℕ)) (ha : a.length = 8)
    (har : ∀ r ∈ a, r.length = 8) (c : List ℕ) (hc : c.length = 8) :
    ((matVecDot q a c : ℕ) : ℝ) / (dScale : ℝ) =
      ∑ r : Fin 8, (q.getD r.1 0 : ℝ) *
        ∑ col : Fin 8, toRealMat dScale a r col * (c.getD col.1 0 : ℝ) := by
  rw [matVecDot, dotNat_eq_sum 8 _ _ hq (by simp [ha]), Finset.sum_div]
  refine sum_congr rfl fun r _ ↦ ?_
  have hr : r.1 < a.length := by rw [ha]; exact r.2
  have hrow : a[r.1].length = 8 := har a[r.1] (List.getElem_mem hr)
  have hmap_len : r.1 < (a.map fun row ↦ dotNat row c).length := by simp [ha]
  rw [list_getD_eq_getElem _ hmap_len, List.getElem_map]
  rw [dotNat_eq_sum 8 _ _ hrow hc, mul_div_assoc, Finset.sum_div]
  refine congrArg _ (sum_congr rfl fun col _ ↦ ?_)
  simp only [toRealMat, Matrix.of_apply, list_getD_eq_getElem, hr]; ring

/-- Signed quadratic-form coefficient vector for `TD(0)` expected drift. -/
noncomputable def qCoeffReal (r : Fin 8) : ℝ :=
  (qPos.getD r.1 0 : ℝ) - (qNeg.getD r.1 0 : ℝ)

/-- Initial normalized coordinate vector for the `TD(0)` second-moment recursion. -/
noncomputable def c0Real (r : Fin 8) : ℝ := (c0Num.getD r.1 0 : ℝ)

/-- Verified lower bound `50 ≤ 10^9 * ∑ r, qCoeffReal r * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r`. -/
theorem lag_margin_mExact :
    (50 : ℝ) ≤ (10 ^ 9 : ℝ) * ∑ r : Fin 8, qCoeffReal r * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r := by
  have hlo := length_iterSqLo dScale bLo0 length_bLo0 (fun _ ↦ length_row_bLo0) 21
  have hhi := length_iterSqHi dScale bHi0 length_bHi0 (fun _ ↦ length_row_bHi0) 21
  have hdec : (5000000 : ℝ) / (dScale : ℝ) +
      ((matVecDot qNeg (iterSqHi dScale 21 bHi0) c0Num : ℕ) : ℝ) / (dScale : ℝ) ≤
      ((matVecDot qPos (iterSqLo dScale 21 bLo0) c0Num : ℕ) : ℝ) / (dScale : ℝ) := by
    have hnat : (5000000 : ℝ) +
        ((matVecDot qNeg (iterSqHi dScale 21 bHi0) c0Num : ℕ) : ℝ) ≤
        ((matVecDot qPos (iterSqLo dScale 21 bLo0) c0Num : ℕ) : ℝ) := by
      exact_mod_cast kernel_decide_margin
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnat (by positivity)
  have hpos_le : ((matVecDot qPos (iterSqLo dScale 21 bLo0) c0Num : ℕ) : ℝ) / (dScale : ℝ) ≤
      ∑ r : Fin 8, (qPos.getD r.1 0 : ℝ) * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r := by
    rw [matVecDot_eq qPos (by simp [qPos]) _ hlo.1 hlo.2 c0Num (by simp [c0Num])]
    refine sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [Matrix.mulVec, dotProduct, c0Real]
    exact sum_le_sum fun col _ ↦ mul_le_mul_of_nonneg_right (iterSqLo_le_pow 21 r col)
      (Nat.cast_nonneg _)
  have hle_neg : ∑ r : Fin 8, (qNeg.getD r.1 0 : ℝ) * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r ≤
      ((matVecDot qNeg (iterSqHi dScale 21 bHi0) c0Num : ℕ) : ℝ) / (dScale : ℝ) := by
    rw [matVecDot_eq qNeg (by simp [qNeg]) _ hhi.1 hhi.2 c0Num (by simp [c0Num])]
    refine sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [Matrix.mulVec, dotProduct, c0Real]
    exact sum_le_sum fun col _ ↦ mul_le_mul_of_nonneg_right (pow_le_iterSqHi 21 r col)
      (Nat.cast_nonneg _)
  have hsplit : ∑ r : Fin 8, qCoeffReal r * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r =
      (∑ r : Fin 8, (qPos.getD r.1 0 : ℝ) * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r) -
      (∑ r : Fin 8, (qNeg.getD r.1 0 : ℝ) * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r) := by
    simp_rw [qCoeffReal, sub_mul, sum_sub_distrib]
  have hmarg : (5000000 : ℝ) / (dScale : ℝ) ≤
      ∑ r : Fin 8, qCoeffReal r * ((mExact ^ (2 ^ 21)) *ᵥ c0Real) r := by
    rw [hsplit]
    exact (le_sub_iff_add_le.mpr hdec).trans (sub_le_sub hpos_le hle_neg)
  have hm1 := mul_le_mul_of_nonneg_left hmarg (by norm_num : (0 : ℝ) ≤ 10 ^ 9)
  rw [show (10 ^ 9 : ℝ) * ((5000000 : ℝ) / (dScale : ℝ)) = 50 by norm_num [dScale]] at hm1
  exact hm1

/-- Algebraic equivalence between one `TD(0)` step update and `stepNat` matrix action. -/
theorem lag_tdZero_step_arith (s s' i' : Bool) (u : Bool → ℝ) :
    (if s = i' then u i' + (1 / 40000 : ℝ) * ((1 / 2 : ℝ) * u s' - u s) else u i') =
      ∑ i : Bool, ((stepNat s s' i' i : ℝ) / 80000) * u i := by
  cases s <;> cases s' <;> cases i' <;> simp [stepNat] <;> ring

/-- Conditional transition coefficient `lagMCoeff` linking consecutive `quadProd` expectations. -/
noncomputable def lagMCoeff (r : Fin 8) (s' : Bool) (c : Fin 8) : ℝ :=
  if s' = bS r then (stepNat (bS c) s' (bI r) (bI c) : ℝ) *
    (stepNat (bS c) s' (bJ r) (bJ c) : ℝ) / 6400000000 else 0

/-- Vanishing of `lagMCoeff r s' c` when `s' ≠ bS r`. -/
theorem lagMCoeff_eq_zero_of_ne {r : Fin 8} {s' : Bool} (h : s' ≠ bS r) (c : Fin 8) :
    lagMCoeff r s' c = 0 := by
  simp [lagMCoeff, h]

/-- Explicit value of `lagMCoeff r s' c` when `s' = bS r`. -/
theorem lagMCoeff_eq_of_eq {r : Fin 8} {s' : Bool} (h : s' = bS r) (c : Fin 8) :
    lagMCoeff r s' c = (stepNat (bS c) (bS r) (bI r) (bI c) : ℝ) *
      (stepNat (bS c) (bS r) (bJ r) (bJ c) : ℝ) / 6400000000 := by
  subst h; simp [lagMCoeff]

/-- Stationary marginalization identity `∑ s', lagMCoeff r s' c * lagStat s' = mExact r c`. -/
theorem lagMCoeff_stat_sum (r c : Fin 8) :
    (∑ s' : Bool, lagMCoeff r s' c * (if s' then (1 / 10 : ℝ) else 9 / 10)) = mExact r c := by
  simp only [Fintype.sum_bool, lagMCoeff]
  cases hbr : bS r <;> simp [hbr, mExact, mNumFn, wNat, lDen] <;> ring

/-- Base-case matrix-vector evaluation at `m = 0` for the `quadProd` recursion. -/
theorem lag_mExact_base_eq (r : Fin 8) :
    (10 ^ 10 : ℝ) * (if bS r then (1 / 10 : ℝ) else 9 / 10) =
      ((mExact ^ 0) *ᵥ ((10 ^ 9 : ℝ) • c0Real)) r := by
  simp only [pow_zero, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, c0Real]
  fin_cases r <;> simp [bS, c0Num] <;> norm_num

/-- Exact quadratic-form representation of the expected `TD(0)` conditional drift. -/
theorem lag_qCond_arith (s₀ : Bool) (u : Bool → ℝ) :
    ∑ s' : Bool,
        (∑ s : Bool, u s *
          ((if s₀ = s then (1 / 2 : ℝ) * u s' - u s₀ else 0) -
            (if s then (9 / 200 : ℝ) * u false - (19 / 200 : ℝ) * u true
            else (-99 / 200 : ℝ) * u false + (9 / 200 : ℝ) * u true))) *
          (if s' then (1 / 10 : ℝ) else 9 / 10) =
      (1 / 200 : ℝ) * ∑ r : Fin 8, qCoeffReal r *
        ((if s₀ = bS r then (1 : ℝ) else 0) * u (bI r) * u (bJ r)) := by
  have hsum8 : ∀ f : Fin 8 → ℝ, (∑ r : Fin 8, f r) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
    intro f; simp only [Fin.sum_univ_eight]
  rw [hsum8]
  cases s₀ <;> simp [qCoeffReal, qPos, qNeg, bS, bI, bJ] <;> ring

end ExactNatMatrix
end Papers.arxiv_2102_01567
end
