module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.PerturbativeWKB
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# All-Orders Bohr–Sommerfeld Inversion and Triple-Well Alignment (arXiv:2111.05922v4)

Formalization of the perturbative Bohr–Sommerfeld inversion and level alignment in Section V.C of
Kamata–Misumi–Sueishi–Ünsal under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **All-orders formal Bohr–Sommerfeld inversion (§V.C)**: inverts $\bar{F}(E, \hbar)$ modulo
   $\hbar^5$ inside `PowerSeries (Polynomial (Polynomial ℚ))` to obtain $E_0(\bar{F}), \dots,
   E_4(\bar{F})$ (Eqs. (115)–(116)) and $E_0(k, p), \dots, E_4(k, p)$ (Eqs. (92)–(106)), proves
   uniqueness of formal series inversion (`eq_coeff_of_composeSeriesCoeff_eq`), and verifies
   compatibility with `Defs.lean` (`pertEnergy_zero_eq_harmonic`).
2. **Triple-well inner/outer scaling and all-orders alignment (Eq. (120))**: proves
   $E_{\mathrm{in}}(2\bar{F}, \hbar) = E_{\mathrm{out}}(\bar{F}, \hbar)$
   (`twEin_two_mul_eq_twEout`) and deduces all-orders perturbative degeneracy
   $E_{\mathrm{in}, n}(2k + q + 1, (2q+1)/3) = E_{\mathrm{out}, n}(k, (2q+1)/3)$ for every
   $n \in \mathbb{N}$ and $q \in \mathbb{Z}$ (`twPertEnergy_all_orders_align`,
   `twInnerPertEnergy_align`).

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, §V.C):
  - Eqs. (92)–(96): `dwEOfKPoly`, `dwEOfKPoly_eval`, `dwPertEnergy`.
  - Eqs. (97)–(101): `twEinOfKPoly`, `twEinOfKPoly_eval`, `twInnerPertEnergy`.
  - Eqs. (102)–(106): `twEoutOfKPoly`, `twEoutOfKPoly_eval`, `twOuterPertEnergy`.
  - Eqs. (115)–(116), (120): `dwEOfFbarPoly`, `twEinOfFbarPoly`, `twEoutOfFbarPoly`,
    `dwFbar_comp_dwE_mod`, `twFbarOut_comp_twEout_mod`, `twFbarIn_comp_twEin_mod`,
    `twEin_two_mul_eq_twEout`.

## Formalization Notes

* Eq. (97) `\eqref{pt-inner}`: prints $E_{\mathrm{in}, 0} = \frac{1}{2}(k + \frac{1}{2} - p)$,
  missing the factor $1/2$ on $p$; the genuine leading inner harmonic energy matching
  `\eqref{harmonic}`, Eq. (116), and Eq. (120) is $\frac{1}{2}(k + \frac{1-p}{2})$.
-/

public section

namespace Papers.arxiv_2111_05922

open scoped BigOperators Nat

/-- Evaluation of a bivariate polynomial `P : Polynomial (Polynomial ℚ)` at a formal power series
`E : PowerSeries (Polynomial (Polynomial ℚ))` over `ℚ[p]`, keeping the deformation parameter `p`
constant in `PowerSeries`. -/
noncomputable def evalSeriesPoly2 (E : PowerSeries (Polynomial (Polynomial ℚ))) :
    Polynomial (Polynomial ℚ) →+* PowerSeries (Polynomial (Polynomial ℚ)) :=
  Polynomial.eval₂RingHom
    ((PowerSeries.C : Polynomial (Polynomial ℚ) →+*
      PowerSeries (Polynomial (Polynomial ℚ))).comp Polynomial.C) E

/-- Definitional unfolding of `evalSeriesPoly2`. -/
theorem evalSeriesPoly2_def (E : PowerSeries (Polynomial (Polynomial ℚ))) :
    evalSeriesPoly2 E =
      Polynomial.eval₂RingHom
        ((PowerSeries.C : Polynomial (Polynomial ℚ) →+*
          PowerSeries (Polynomial (Polynomial ℚ))).comp Polynomial.C) E := (rfl)

@[simp, grind =]
theorem evalSeriesPoly2_C (E : PowerSeries (Polynomial (Polynomial ℚ))) (a : Polynomial ℚ) :
    evalSeriesPoly2 E (Polynomial.C a) = PowerSeries.C (Polynomial.C a) := by
  rw [evalSeriesPoly2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl

@[simp, grind =]
theorem evalSeriesPoly2_X (E : PowerSeries (Polynomial (Polynomial ℚ))) :
    evalSeriesPoly2 E Polynomial.X = E := by
  rw [evalSeriesPoly2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp]
theorem evalSeriesPoly2_smul_rat (E : PowerSeries (Polynomial (Polynomial ℚ))) (c : ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    evalSeriesPoly2 E (c • P) = c • evalSeriesPoly2 E P := by
  have h1 : c • P = Polynomial.C (c • (1 : Polynomial ℚ)) * P := by
    rw [← Polynomial.smul_C, Polynomial.C_1, smul_mul_assoc, one_mul]
  have h2 : c • evalSeriesPoly2 E P =
      PowerSeries.C (Polynomial.C (c • (1 : Polynomial ℚ))) * evalSeriesPoly2 E P := by
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, ← Polynomial.smul_C, Polynomial.C_1,
      smul_mul_assoc, one_mul]
  rw [h1, map_mul, evalSeriesPoly2_C, h2]

/-! ### Computable Integer-List Polynomial Reflection (Private) -/

section ComputableReflection

private abbrev ZP1 := List ℤ
private abbrev ZP2 := List ZP1
private abbrev ZP3 := List ZP2

private def zNorm : ZP1 → ZP1
  | [] => []
  | c :: cs =>
    let r := zNorm cs
    if r.isEmpty && c == 0 then [] else c :: r

private def zAdd : ZP1 → ZP1 → ZP1
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zAdd xs ys

private def zNeg (a : ZP1) : ZP1 := a.map Int.neg

private def zSmul (c : ℤ) (a : ZP1) : ZP1 :=
  if c == 0 then [] else a.map (c * ·)

private def zMul : ZP1 → ZP1 → ZP1
  | [], _ => []
  | c :: cs, b => zAdd (zSmul c b) (0 :: zMul cs b)

private def zp1Add : ZP2 → ZP2 → ZP2
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zAdd x y :: zp1Add xs ys

private def zp1Neg (a : ZP2) : ZP2 := a.map zNeg
private def zp1Sub (a b : ZP2) : ZP2 := zp1Add a (zp1Neg b)

private def zp1Smul (c : ZP1) (a : ZP2) : ZP2 :=
  if (zNorm c).isEmpty then [] else a.map (zMul c)

private def zp1SmulZ (c : ℤ) (a : ZP2) : ZP2 :=
  if c == 0 then [] else a.map (zSmul c)

private def zp1Mul : ZP2 → ZP2 → ZP2
  | [], _ => []
  | c :: cs, b => zp1Add (zp1Smul c b) ([] :: zp1Mul cs b)

private def zp1Comp (a q : ZP2) : ZP2 :=
  match a with
  | [] => []
  | c :: cs => zp1Add [c] (zp1Mul q (zp1Comp cs q))

private def zp1Norm : ZP2 → ZP2
  | [] => []
  | c :: cs =>
    let r := zp1Norm cs
    let cn := zNorm c
    if r.isEmpty && cn.isEmpty then [] else cn :: r

private def zp1IsZero (a : ZP2) : Bool := (zp1Norm a).isEmpty

private def zp2Add : ZP3 → ZP3 → ZP3
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zp1Add x y :: zp2Add xs ys

private def zp2Smul (c : ZP2) (a : ZP3) : ZP3 :=
  if zp1IsZero c then [] else a.map (zp1Mul c)

private def zp2MulTrunc (N : ℕ) (a b : ZP3) : ZP3 :=
  let rec go : ZP3 → ZP3
    | [] => []
    | c :: cs => (zp2Add (zp2Smul c b) ([] :: go cs)).take N
  go (a.take N)

private def zPow64 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 64 * zPow64 n

private def evalPoly2H5 (E : ZP3) (Fscaled : ZP2) : ZP3 :=
  let rec go (d : ℕ) (Epow : ZP3) : ZP2 → ZP3
    | [] => []
    | c :: cs =>
      let coeffF : ZP3 := [[zSmul (zPow64 (5 - d)) c]]
      let term := zp2MulTrunc 5 coeffF Epow
      zp2Add term (go (d + 1) (zp2MulTrunc 5 Epow E) cs)
  go 0 [[[1]]] Fscaled

private def composeScaled5 (FscaledList : List ZP2) (Escaled : ZP3) (n : ℕ) : ZP2 :=
  (List.range (n + 1)).foldl
    (fun acc j ↦ zp1Add acc ((evalPoly2H5 Escaled (FscaledList.getD j [])).getD (n - j) []))
    []

private def dwFbar64 : List ZP2 :=
  [ [[], [-64]],
    [[-16, 0, 16], [], [-192]],
    [[], [-400, 0, 240], [], [-2240]],
    [[-350, 0, 420, 0, -70], [], [-11760, 0, 5040], [], [-36960]],
    [[], [-31185, 0, 25410, 0, -3465], [], [-360360, 0, 120120], [], [-720720]] ]

private def twFbarOut64 : List ZP2 :=
  [ [[], [-64]],
    [[-24, 0, 24], [], [-384]],
    [[0, -24, 0, 24], [-960, 0, 576], [], [-7680]],
    [[-900, 0, 1080, 0, -180], [0, -960, 0, 960], [-47040, 0, 20160], [], [-215040]],
    [[0, -3150, 0, 3780, 0, -630], [-136080, 0, 110880, 0, -15120],
      [0, -40320, 0, 40320], [-2419200, 0, 806400], [], [-7096320]] ]

private def dwE64 : ZP3 :=
  [ [[], [-64]],
    [[-16, 0, 16], [], [-192]],
    [[], [304, 0, -144], [], [1088]],
    [[-262, 0, 284, 0, -22], [], [-7344, 0, 2064], [], [-12000]],
    [[], [22709, 0, -14778, 0, 909], [], [187240, 0, -35640], [], [171024]] ]

private def twEin64 : ZP3 :=
  [ [[], [-32]],
    [[-24, 0, 24], [], [-96]],
    [[0, -24, 0, 24], [336, 0, -144], [], [384]],
    [[-594, 0, 612, 0, -18], [0, 336, 0, -336], [-6576, 0, 1584], [], [-3360]],
    [[0, -2538, 0, 2700, 0, -162], [44928, 0, -26784, 0, 864],
      [0, -4896, 0, 4896], [136800, 0, -21600], [], [38592]] ]

private def twEout64 : ZP3 :=
  [ [[], [-64]],
    [[-24, 0, 24], [], [-384]],
    [[0, -24, 0, 24], [672, 0, -288], [], [3072]],
    [[-594, 0, 612, 0, -18], [0, 672, 0, -672], [-26304, 0, 6336], [], [-53760]],
    [[0, -2538, 0, 2700, 0, -162], [89856, 0, -53568, 0, 1728],
      [0, -19584, 0, 19584], [1094400, 0, -172800], [], [1234944]] ]

end ComputableReflection

noncomputable section

section ReflectionSoundness

private def zToPoly : ZP1 → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * zToPoly cs

private def zp1ToPoly : ZP2 → Polynomial (Polynomial ℚ)
  | [] => 0
  | c :: cs => Polynomial.C (zToPoly c) + Polynomial.X * zp1ToPoly cs

private def zp2ToPoly {R : Type*} [CommRing R] (f : ZP2 → R) : ZP3 → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (f c) + Polynomial.X * zp2ToPoly f cs

private theorem zToPoly_add (a b : ZP1) : zToPoly (zAdd a b) = zToPoly a + zToPoly b := by
  induction a generalizing b with
  | nil => simp [zAdd, zToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [zAdd, zToPoly]
    | cons y ys => simp [zAdd, zToPoly, ih]; ring

private theorem zToPoly_neg (a : ZP1) : zToPoly (zNeg a) = -zToPoly a := by
  induction a with
  | nil => simp [zNeg, zToPoly]
  | cons x xs ih =>
    simp only [zNeg, List.map_cons, zToPoly]
    change Polynomial.C ((-x : ℤ) : ℚ) + Polynomial.X * zToPoly (zNeg xs) =
      -(Polynomial.C (x : ℚ) + Polynomial.X * zToPoly xs)
    rw [Int.cast_neg, map_neg, ih]; ring

private theorem zToPoly_smul (c : ℤ) (a : ZP1) : zToPoly (zSmul c a) = (c : ℚ) • zToPoly a := by
  dsimp only [zSmul]
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, zToPoly]
  · induction a with
    | nil => simp [zToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zToPoly, Int.cast_mul] at ih ⊢
      rw [ih, Algebra.smul_def, Polynomial.C_eq_algebraMap, map_mul, smul_add,
        Algebra.smul_def, Algebra.smul_def, Polynomial.C_eq_algebraMap]
      ring

private theorem zToPoly_mul (a b : ZP1) : zToPoly (zMul a b) = zToPoly a * zToPoly b := by
  induction a with
  | nil => simp [zMul, zToPoly]
  | cons x xs ih =>
    simp only [zMul, zToPoly_add, zToPoly_smul, zToPoly, Int.cast_zero, map_zero, zero_add,
      Algebra.smul_def, Polynomial.C_eq_algebraMap, ih]
    ring

private theorem zToPoly_norm (a : ZP1) : zToPoly (zNorm a) = zToPoly a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [zNorm]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp [zToPoly, h.2, ← ih]
    · simp [zToPoly, ih]

private theorem zp1ToPoly_add (a b : ZP2) :
    zp1ToPoly (zp1Add a b) = zp1ToPoly a + zp1ToPoly b := by
  induction a generalizing b with
  | nil => simp [zp1Add, zp1ToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [zp1Add, zp1ToPoly]
    | cons y ys => simp [zp1Add, zp1ToPoly, zToPoly_add, ih]; ring

private theorem zp1ToPoly_neg (a : ZP2) : zp1ToPoly (zp1Neg a) = -zp1ToPoly a := by
  induction a with
  | nil => simp [zp1Neg, zp1ToPoly]
  | cons x xs ih =>
    simp only [zp1Neg, List.map_cons, zp1ToPoly]
    change Polynomial.C (zToPoly (zNeg x)) + Polynomial.X * zp1ToPoly (zp1Neg xs) = _
    rw [zToPoly_neg, ih, map_neg]; ring

private theorem zp1ToPoly_sub (a b : ZP2) :
    zp1ToPoly (zp1Sub a b) = zp1ToPoly a - zp1ToPoly b := by
  rw [zp1Sub, zp1ToPoly_add, zp1ToPoly_neg, sub_eq_add_neg]

private theorem zp1ToPoly_smul (c : ZP1) (a : ZP2) :
    zp1ToPoly (zp1Smul c a) = Polynomial.C (zToPoly c) * zp1ToPoly a := by
  dsimp only [zp1Smul]
  split_ifs with hc
  · simp only [List.isEmpty_iff] at hc
    have hc0 : zToPoly c = 0 := by rw [← zToPoly_norm, hc]; rfl
    simp [zp1ToPoly, hc0]
  · induction a with
    | nil => simp [zp1ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_mul, map_mul] at ih ⊢
      rw [ih]; ring

private theorem zp1ToPoly_smulZ (c : ℤ) (a : ZP2) :
    zp1ToPoly (zp1SmulZ c a) = (c : ℚ) • zp1ToPoly a := by
  dsimp only [zp1SmulZ]
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, zp1ToPoly]
  · induction a with
    | nil => simp [zp1ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_smul] at ih ⊢
      rw [ih, smul_add, Polynomial.smul_C, mul_smul_comm]

private theorem zp1ToPoly_mul (a b : ZP2) :
    zp1ToPoly (zp1Mul a b) = zp1ToPoly a * zp1ToPoly b := by
  induction a with
  | nil => simp [zp1Mul, zp1ToPoly]
  | cons x xs ih =>
    simp only [zp1Mul, zp1ToPoly_add, zp1ToPoly_smul, zp1ToPoly, zToPoly, map_zero, zero_add, ih]
    ring

private theorem zp1ToPoly_comp (a q : ZP2) :
    zp1ToPoly (zp1Comp a q) = (zp1ToPoly a).comp (zp1ToPoly q) := by
  induction a with
  | nil => simp [zp1Comp, zp1ToPoly]
  | cons c cs ih =>
    simp only [zp1Comp, zp1ToPoly_add, zp1ToPoly_mul, zp1ToPoly, mul_zero, add_zero, ih,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]

private theorem zp1ToPoly_norm (a : ZP2) : zp1ToPoly (zp1Norm a) = zp1ToPoly a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [zp1Norm]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hc0 : zToPoly c = 0 := by rw [← zToPoly_norm, h.2]; rfl
      rw [h.1] at ih
      simp [zp1ToPoly, hc0, ← ih]
    · simp [zp1ToPoly, zToPoly_norm, ih]

private theorem zp1IsZero_sound {a : ZP2} (ha : zp1IsZero a = true) : zp1ToPoly a = 0 := by
  simp only [zp1IsZero, List.isEmpty_iff] at ha
  rw [← zp1ToPoly_norm a, ha]; rfl

private theorem zp1ToPoly_eq_of_sub_zero {a b : ZP2} (h : zp1IsZero (zp1Sub a b) = true) :
    zp1ToPoly a = zp1ToPoly b := by
  have hz := zp1IsZero_sound h
  rw [zp1ToPoly_sub, sub_eq_zero] at hz
  exact hz

private theorem zp2Coeff_eq (a : ZP3) (k : ℕ) :
    zp1ToPoly (a.getD k []) = (zp2ToPoly zp1ToPoly a).coeff k := by
  induction a generalizing k with
  | nil => simp [zp2ToPoly, zp1ToPoly]
  | cons x xs ih =>
    cases k with
    | zero => simp [zp2ToPoly]
    | succ k => simp [zp2ToPoly, ← ih k]

private theorem coeff_zp2MulTrunc (N : ℕ) (a b : ZP3) {k : ℕ} (hk : k < N) :
    zp1ToPoly ((zp2MulTrunc N a b).getD k []) =
      (zp2ToPoly zp1ToPoly a * zp2ToPoly zp1ToPoly b).coeff k := by
  have htake : ∀ (L : ZP3) (k : ℕ), k < N → (L.take N).getD k [] = L.getD k [] := fun L k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hrec : ∀ (n : ℕ) (L : ZP3) (k : ℕ), k < N → n ≤ N →
      zp1ToPoly ((zp2MulTrunc.go N b (L.take n)).getD k []) =
        ∑ i ∈ Finset.range n,
          if i ≤ k then zp1ToPoly (L.getD i []) * zp1ToPoly (b.getD (k - i) []) else 0 := by
    intro n
    induction n with
    | zero => intro L k _ _; simp [zp2MulTrunc.go, zp1ToPoly]
    | succ n ihn =>
      intro L k hk hn
      cases L with
      | nil => simp [zp2MulTrunc.go, zp1ToPoly]
      | cons x xs =>
        rw [List.take_succ_cons, zp2MulTrunc.go, htake _ k hk]
        have hadd_getD : ∀ (u v : ZP3) (k : ℕ),
            zp1ToPoly ((zp2Add u v).getD k []) =
              zp1ToPoly (u.getD k []) + zp1ToPoly (v.getD k []) := by
          intro u
          induction u with
          | nil => intro v k; simp [zp2Add, zp1ToPoly]
          | cons u0 us ihu =>
            intro v k
            cases v with
            | nil => simp [zp2Add, zp1ToPoly]
            | cons v0 vs =>
              cases k with
              | zero => simp [zp2Add, zp1ToPoly_add]
              | succ k => exact ihu vs k
        rw [hadd_getD]
        have hsmul : zp1ToPoly ((zp2Smul x b).getD k []) =
            zp1ToPoly x * zp1ToPoly (b.getD k []) := by
          dsimp only [zp2Smul]
          split_ifs with hx
          · simp [zp1IsZero_sound hx, zp1ToPoly]
          · rcases lt_or_ge k b.length with hkb | hkb
            · simp [List.getD_eq_getElem?_getD, hkb, zp1ToPoly_mul]
            · simp [List.getD_eq_getElem?_getD, hkb, zp1ToPoly]
        rw [hsmul, Finset.sum_range_succ']
        cases k with
        | zero => simp [zp1ToPoly]
        | succ k =>
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.getD_cons_zero,
            List.getD_cons_succ, Nat.succ_le_succ_iff]
          rw [ihn xs k (by omega) (by omega), add_comm]
          simp_rw [Nat.succ_sub_succ]
  change zp1ToPoly ((zp2MulTrunc.go N b (a.take N)).getD k []) = _
  rw [hrec N a k hk le_rfl, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_filter, show (Finset.range N).filter (· ≤ k) = Finset.range (k + 1) by
      ext i; simp; omega]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zp2Coeff_eq a i, zp2Coeff_eq b (k - i)]

private theorem zPow64_eq (n : ℕ) : ((zPow64 n : ℤ) : ℚ) = (64 : ℚ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zPow64, pow_succ', ih]

private theorem evalZP2Poly_evalPoly2H5 (Escaled : ZP3)
    (E : PowerSeries (Polynomial (Polynomial ℚ)))
    (hE : ∀ k < 5, PowerSeries.coeff k E = (1 / 64 : ℚ) • zp1ToPoly (Escaled.getD k [])) :
    ∀ Fscaled : ZP2, Fscaled.length ≤ 6 → ∀ n < 5,
      (64 ^ 6 : ℚ) •
          PowerSeries.coeff n (evalSeriesPoly2 E ((1 / 64 : ℚ) • zp1ToPoly Fscaled)) =
        zp1ToPoly ((evalPoly2H5 Escaled Fscaled).getD n []) := by
  have hmul : ∀ (A B : PowerSeries (Polynomial (Polynomial ℚ))) (a b : ZP3) (ca cb : ℚ),
      (∀ k < 5, PowerSeries.coeff k A = ca • zp1ToPoly (a.getD k [])) →
      (∀ k < 5, PowerSeries.coeff k B = cb • zp1ToPoly (b.getD k [])) →
      ∀ k < 5, PowerSeries.coeff k (A * B) =
        (ca * cb) • zp1ToPoly ((zp2MulTrunc 5 a b).getD k []) := by
    intro A B a b ca cb ha hb k hk
    rw [PowerSeries.coeff_mul, coeff_zp2MulTrunc 5 a b hk, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    dsimp only
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [← zp2Coeff_eq a i, ← zp2Coeff_eq b (k - i), ha i (by omega), hb (k - i) (by omega),
      smul_mul_smul_comm]
  have hadd_getD : ∀ (u v : ZP3) (k : ℕ),
      zp1ToPoly ((zp2Add u v).getD k []) = zp1ToPoly (u.getD k []) + zp1ToPoly (v.getD k []) := by
    intro u
    induction u with
    | nil => intro v k; simp [zp2Add, zp1ToPoly]
    | cons u0 us ihu =>
      intro v k
      cases v with
      | nil => simp [zp2Add, zp1ToPoly]
      | cons v0 vs =>
        cases k with | zero => simp [zp2Add, zp1ToPoly_add] | succ k => exact ihu vs k
  have hgo : ∀ (d : ℕ) (Epow : PowerSeries (Polynomial (Polynomial ℚ))) (EpowZ : ZP3),
      (∀ k < 5, PowerSeries.coeff k Epow = ((1 / 64 : ℚ) ^ d) • zp1ToPoly (EpowZ.getD k [])) →
      ∀ cs : ZP2, cs.length + d ≤ 6 → ∀ k < 5,
        (64 ^ 6 : ℚ) • PowerSeries.coeff k
            (evalSeriesPoly2 E ((1 / 64 : ℚ) • zp1ToPoly cs) * Epow) =
          zp1ToPoly ((evalPoly2H5.go Escaled d EpowZ cs).getD k []) := by
    intro d Epow EpowZ hEpow cs
    induction cs generalizing d Epow EpowZ with
    | nil => intro _ k _; simp [zp1ToPoly, evalPoly2H5.go]
    | cons c cs ih =>
      intro hlen k hk
      have hd5 : d ≤ 5 := by simp at hlen; omega
      rw [zp1ToPoly, smul_add, map_add, add_mul, map_add, smul_add, evalPoly2H5.go, hadd_getD]
      congr 1
      · have hc_eq : evalSeriesPoly2 E ((1 / 64 : ℚ) • Polynomial.C (zToPoly c)) =
            PowerSeries.C (Polynomial.C ((1 / 64 : ℚ) • zToPoly c)) := by
          rw [Polynomial.smul_C, evalSeriesPoly2_C]
        rw [hc_eq]
        have hC : ∀ r < 5,
            PowerSeries.coeff r (PowerSeries.C (Polynomial.C ((1 / 64 : ℚ) • zToPoly c))) =
              ((1 / 64 : ℚ) * (64 ^ (5 - d) : ℚ)⁻¹) •
                zp1ToPoly ([[zSmul (zPow64 (5 - d)) c]].getD r []) := by
          intro r _
          cases r with
          | zero =>
            simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
              List.getD_cons_zero, zp1ToPoly, zToPoly_smul, zPow64_eq, mul_zero, add_zero]
            rw [Polynomial.smul_C, smul_smul]
            have hz : (1 / 64 : ℚ) * ((64 : ℚ) ^ (5 - d))⁻¹ * (64 : ℚ) ^ (5 - d) = 1 / 64 := by
              field_simp
            rw [hz]
          | succ r =>
            rw [PowerSeries.coeff_C, ite_eq_right (by omega), List.getD_cons_succ, List.getD_nil]
            simp [zp1ToPoly]
        rw [hmul _ Epow [[zSmul (zPow64 (5 - d)) c]] EpowZ
            ((1 / 64 : ℚ) * ((64 : ℚ) ^ (5 - d))⁻¹) ((1 / 64 : ℚ) ^ d) hC hEpow k hk,
          smul_smul]
        have hexp : (64 : ℚ) ^ 6 * (((1 / 64 : ℚ) * ((64 : ℚ) ^ (5 - d))⁻¹) * (1 / 64 : ℚ) ^ d) =
            1 := by
          have hpow : (64 : ℚ) ^ (5 - d) * (64 : ℚ) ^ d = (64 : ℚ) ^ 5 := by
            rw [← pow_add]; congr 1; omega
          calc
            (64 : ℚ) ^ 6 * (((1 / 64 : ℚ) * ((64 : ℚ) ^ (5 - d))⁻¹) * (1 / 64 : ℚ) ^ d)
              = (64 : ℚ) ^ 6 * (64 * ((64 : ℚ) ^ (5 - d) * (64 : ℚ) ^ d))⁻¹ := by
                  simp [one_div]; ring
            _ = (64 : ℚ) ^ 6 * ((64 : ℚ) ^ 6)⁻¹ := by rw [hpow]; ring_nf
            _ = 1 := mul_inv_cancel₀ (by positivity)
        rw [hexp, one_smul]
      · have hsplit : evalSeriesPoly2 E ((1 / 64 : ℚ) • (Polynomial.X * zp1ToPoly cs)) * Epow =
            evalSeriesPoly2 E ((1 / 64 : ℚ) • zp1ToPoly cs) * (Epow * E) := by
          rw [← mul_smul_comm, map_mul, evalSeriesPoly2_X]; ring
        rw [hsplit]
        refine ih (d + 1) (Epow * E) (zp2MulTrunc 5 EpowZ Escaled) ?_
          (by simp at hlen ⊢; omega) k hk
        intro r hr
        rw [hmul Epow E EpowZ Escaled ((1 / 64 : ℚ) ^ d) (1 / 64 : ℚ) hEpow hE r hr, pow_succ]
  intro Fscaled hlen n hn
  have hres := hgo 0 1 [[[1]]] (fun k _ ↦ by cases k <;> simp [zp1ToPoly, zToPoly])
    Fscaled hlen n hn
  simpa [mul_one, evalPoly2H5] using hres

private theorem rat_smul_X_mul_zp1 (c : ℚ) (y : Polynomial (Polynomial ℚ)) :
    c • (Polynomial.X * y) = Polynomial.X * (c • y) := (mul_smul_comm c _ y).symm

private theorem rat_smul_X_mul_z (c : ℚ) (y : Polynomial ℚ) :
    c • (Polynomial.X * y) = Polynomial.X * (c • y) := (mul_smul_comm c _ y).symm

end ReflectionSoundness

/-! ### §V.C Part 2: Bohr–Sommerfeld Inversion and All-Orders Level Alignment -/

section BohrSommerfeldInversion

private theorem dwFbar_eq_zp1 (j : ℕ) (hj : j < 5) :
    dwFbarPoly j = (1 / 64 : ℚ) • zp1ToPoly (dwFbar64.getD j []) := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp only [dwFbarPoly_def, dwFbar64, List.getD_cons_zero, zp1ToPoly, zToPoly, smul_add,
      Polynomial.smul_C, rat_smul_X_mul_zp1, smul_eq_mul, smul_zero, add_zero, mul_zero]
    norm_num
  · simp only [dwFbar64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwFbarPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwFbar64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwFbarPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwFbar64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwFbarPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwFbar64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwFbarPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · omega

private theorem twFbarOut_eq_zp1 (j : ℕ) (hj : j < 5) :
    twFbarOutPoly j = (1 / 64 : ℚ) • zp1ToPoly (twFbarOut64.getD j []) := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp only [twFbarOutPoly_def, twFbarOut64, List.getD_cons_zero, zp1ToPoly, zToPoly, smul_add,
      Polynomial.smul_C, rat_smul_X_mul_zp1, smul_eq_mul, smul_zero, add_zero, mul_zero]
    norm_num
  · simp only [twFbarOut64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twFbarOutPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twFbarOut64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twFbarOutPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twFbarOut64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twFbarOutPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twFbarOut64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twFbarOutPoly_def, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · omega

/-- Double-well perturbative energy coefficients `E_n(F̄)` (`0 ≤ n ≤ 4`, `0` for `n ≥ 5`) as
polynomials in `F̄` over `ℚ[p]` (Eq. (115)). -/
def dwEOfFbarPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => -Polynomial.X
  | 1 => Polynomial.C (Polynomial.C (-1 / 4 : ℚ) + Polynomial.C (1 / 4 : ℚ) * polyParamP ^ 2) +
      Polynomial.C (Polynomial.C (-3 : ℚ)) * Polynomial.X ^ 2
  | 2 => Polynomial.C (Polynomial.C (19 / 4 : ℚ) + Polynomial.C (-9 / 4 : ℚ) * polyParamP ^ 2) *
        Polynomial.X +
      Polynomial.C (Polynomial.C (17 : ℚ)) * Polynomial.X ^ 3
  | 3 => Polynomial.C (Polynomial.C (-131 / 32 : ℚ) +
        Polynomial.C (71 / 16 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-11 / 32 : ℚ) * polyParamP ^ 4) +
      Polynomial.C (Polynomial.C (-459 / 4 : ℚ) +
        Polynomial.C (129 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-375 / 2 : ℚ)) * Polynomial.X ^ 4
  | 4 => Polynomial.C (Polynomial.C (22709 / 64 : ℚ) +
        Polynomial.C (-7389 / 32 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (909 / 64 : ℚ) * polyParamP ^ 4) * Polynomial.X +
      Polynomial.C (Polynomial.C (23405 / 8 : ℚ) +
        Polynomial.C (-4455 / 8 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C (10689 / 4 : ℚ)) * Polynomial.X ^ 5
  | _ + 5 => 0

/-- Definitional unfolding of `dwEOfFbarPoly`. -/
theorem dwEOfFbarPoly_def (n : ℕ) :
    dwEOfFbarPoly n = match n with
      | 0 => -Polynomial.X
      | 1 => Polynomial.C (Polynomial.C (-1 / 4 : ℚ) +
            Polynomial.C (1 / 4 : ℚ) * polyParamP ^ 2) +
          Polynomial.C (Polynomial.C (-3 : ℚ)) * Polynomial.X ^ 2
      | 2 => Polynomial.C (Polynomial.C (19 / 4 : ℚ) +
            Polynomial.C (-9 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X +
          Polynomial.C (Polynomial.C (17 : ℚ)) * Polynomial.X ^ 3
      | 3 => Polynomial.C (Polynomial.C (-131 / 32 : ℚ) +
            Polynomial.C (71 / 16 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-11 / 32 : ℚ) * polyParamP ^ 4) +
          Polynomial.C (Polynomial.C (-459 / 4 : ℚ) +
            Polynomial.C (129 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-375 / 2 : ℚ)) * Polynomial.X ^ 4
      | 4 => Polynomial.C (Polynomial.C (22709 / 64 : ℚ) +
            Polynomial.C (-7389 / 32 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (909 / 64 : ℚ) * polyParamP ^ 4) * Polynomial.X +
          Polynomial.C (Polynomial.C (23405 / 8 : ℚ) +
            Polynomial.C (-4455 / 8 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (Polynomial.C (10689 / 4 : ℚ)) * Polynomial.X ^ 5
      | _ + 5 => 0 := by
  cases n with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | n <;> rfl

/-- Explicit evaluation of `dwEOfFbarPoly` over any `ℚ`-algebra `R` for `n < 5`. -/
theorem dwEOfFbarPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (Fbar p : R) (n : Fin 5) :
    evalPoly2 Fbar p (dwEOfFbarPoly n.1) = match n.1 with
      | 0 => -Fbar
      | 1 => -3 * Fbar ^ 2 + (1 / 4 : ℚ) • (p ^ 2 - 1)
      | 2 => 17 * Fbar ^ 3 + (-(9 / 4 : ℚ) • p ^ 2 + (19 / 4 : ℚ) • 1) * Fbar
      | 3 => -(375 / 2 : ℚ) • Fbar ^ 4 +
          ((129 / 4 : ℚ) • p ^ 2 - (459 / 4 : ℚ) • 1) * Fbar ^ 2 -
          (11 / 32 : ℚ) • p ^ 4 + (71 / 16 : ℚ) • p ^ 2 - (131 / 32 : ℚ) • 1
      | 4 => (10689 / 4 : ℚ) • Fbar ^ 5 +
          (-(4455 / 8 : ℚ) • p ^ 2 + (23405 / 8 : ℚ) • 1) * Fbar ^ 3 +
          ((909 / 64 : ℚ) • p ^ 4 - (7389 / 32 : ℚ) • p ^ 2 + (22709 / 64 : ℚ) • 1) * Fbar
      | _ => 0 := by
  fin_cases n <;>
    simp only [dwEOfFbarPoly, polyParamP_def, evalPoly2_apply, Algebra.smul_def,
      Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
      neg_div, map_neg, map_ofNat] <;>
    ring

/-- Triple-well inner perturbative energy coefficients `E_{in, n}(F̄)` (`0 ≤ n ≤ 4`, `0` for
`n ≥ 5`, Eq. (116)). -/
def twEinOfFbarPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => Polynomial.C (Polynomial.C (-1 / 2 : ℚ)) * Polynomial.X
  | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) + Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
      Polynomial.C (Polynomial.C (-3 / 2 : ℚ)) * Polynomial.X ^ 2
  | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
        Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
      Polynomial.C (Polynomial.C (21 / 4 : ℚ) + Polynomial.C (-9 / 4 : ℚ) * polyParamP ^ 2) *
        Polynomial.X +
      Polynomial.C (Polynomial.C (6 : ℚ)) * Polynomial.X ^ 3
  | 3 => Polynomial.C (Polynomial.C (-297 / 32 : ℚ) +
        Polynomial.C (153 / 16 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-9 / 32 : ℚ) * polyParamP ^ 4) +
      Polynomial.C (Polynomial.C (21 / 4 : ℚ) * polyParamP +
        Polynomial.C (-21 / 4 : ℚ) * polyParamP ^ 3) * Polynomial.X +
      Polynomial.C (Polynomial.C (-411 / 4 : ℚ) +
        Polynomial.C (99 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-105 / 2 : ℚ)) * Polynomial.X ^ 4
  | 4 => Polynomial.C (Polynomial.C (-1269 / 32 : ℚ) * polyParamP +
        Polynomial.C (675 / 16 : ℚ) * polyParamP ^ 3 +
        Polynomial.C (-81 / 32 : ℚ) * polyParamP ^ 5) +
      Polynomial.C (Polynomial.C (702 : ℚ) + Polynomial.C (-837 / 2 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (27 / 2 : ℚ) * polyParamP ^ 4) * Polynomial.X +
      Polynomial.C (Polynomial.C (-153 / 2 : ℚ) * polyParamP +
        Polynomial.C (153 / 2 : ℚ) * polyParamP ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (4275 / 2 : ℚ) +
        Polynomial.C (-675 / 2 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C (603 : ℚ)) * Polynomial.X ^ 5
  | _ + 5 => 0

/-- Definitional unfolding of `twEinOfFbarPoly`. -/
theorem twEinOfFbarPoly_def (n : ℕ) :
    twEinOfFbarPoly n = match n with
      | 0 => Polynomial.C (Polynomial.C (-1 / 2 : ℚ)) * Polynomial.X
      | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
          Polynomial.C (Polynomial.C (-3 / 2 : ℚ)) * Polynomial.X ^ 2
      | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
          Polynomial.C (Polynomial.C (21 / 4 : ℚ) +
            Polynomial.C (-9 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X +
          Polynomial.C (Polynomial.C (6 : ℚ)) * Polynomial.X ^ 3
      | 3 => Polynomial.C (Polynomial.C (-297 / 32 : ℚ) +
            Polynomial.C (153 / 16 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-9 / 32 : ℚ) * polyParamP ^ 4) +
          Polynomial.C (Polynomial.C (21 / 4 : ℚ) * polyParamP +
            Polynomial.C (-21 / 4 : ℚ) * polyParamP ^ 3) * Polynomial.X +
          Polynomial.C (Polynomial.C (-411 / 4 : ℚ) +
            Polynomial.C (99 / 4 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-105 / 2 : ℚ)) * Polynomial.X ^ 4
      | 4 => Polynomial.C (Polynomial.C (-1269 / 32 : ℚ) * polyParamP +
            Polynomial.C (675 / 16 : ℚ) * polyParamP ^ 3 +
            Polynomial.C (-81 / 32 : ℚ) * polyParamP ^ 5) +
          Polynomial.C (Polynomial.C (702 : ℚ) + Polynomial.C (-837 / 2 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (27 / 2 : ℚ) * polyParamP ^ 4) * Polynomial.X +
          Polynomial.C (Polynomial.C (-153 / 2 : ℚ) * polyParamP +
            Polynomial.C (153 / 2 : ℚ) * polyParamP ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (4275 / 2 : ℚ) +
            Polynomial.C (-675 / 2 : ℚ) * polyParamP ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (Polynomial.C (603 : ℚ)) * Polynomial.X ^ 5
      | _ + 5 => 0 := by
  cases n with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | n <;> rfl

/-- Triple-well outer perturbative energy coefficients `E_{out, n}(F̄)` (`0 ≤ n ≤ 4`, `0` for
`n ≥ 5`, Eq. (116)). -/
def twEoutOfFbarPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => -Polynomial.X
  | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) + Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
      Polynomial.C (Polynomial.C (-6 : ℚ)) * Polynomial.X ^ 2
  | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
        Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
      Polynomial.C (Polynomial.C (21 / 2 : ℚ) + Polynomial.C (-9 / 2 : ℚ) * polyParamP ^ 2) *
        Polynomial.X +
      Polynomial.C (Polynomial.C (48 : ℚ)) * Polynomial.X ^ 3
  | 3 => Polynomial.C (Polynomial.C (-297 / 32 : ℚ) +
        Polynomial.C (153 / 16 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (-9 / 32 : ℚ) * polyParamP ^ 4) +
      Polynomial.C (Polynomial.C (21 / 2 : ℚ) * polyParamP +
        Polynomial.C (-21 / 2 : ℚ) * polyParamP ^ 3) * Polynomial.X +
      Polynomial.C (Polynomial.C (-411 : ℚ) + Polynomial.C (99 : ℚ) * polyParamP ^ 2) *
        Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (-840 : ℚ)) * Polynomial.X ^ 4
  | 4 => Polynomial.C (Polynomial.C (-1269 / 32 : ℚ) * polyParamP +
        Polynomial.C (675 / 16 : ℚ) * polyParamP ^ 3 +
        Polynomial.C (-81 / 32 : ℚ) * polyParamP ^ 5) +
      Polynomial.C (Polynomial.C (1404 : ℚ) + Polynomial.C (-837 : ℚ) * polyParamP ^ 2 +
        Polynomial.C (27 : ℚ) * polyParamP ^ 4) * Polynomial.X +
      Polynomial.C (Polynomial.C (-306 : ℚ) * polyParamP +
        Polynomial.C (306 : ℚ) * polyParamP ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (17100 : ℚ) + Polynomial.C (-2700 : ℚ) * polyParamP ^ 2) *
        Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C (19296 : ℚ)) * Polynomial.X ^ 5
  | _ + 5 => 0

/-- Definitional unfolding of `twEoutOfFbarPoly`. -/
theorem twEoutOfFbarPoly_def (n : ℕ) :
    twEoutOfFbarPoly n = match n with
      | 0 => -Polynomial.X
      | 1 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 2) +
          Polynomial.C (Polynomial.C (-6 : ℚ)) * Polynomial.X ^ 2
      | 2 => Polynomial.C (Polynomial.C (-3 / 8 : ℚ) * polyParamP +
            Polynomial.C (3 / 8 : ℚ) * polyParamP ^ 3) +
          Polynomial.C (Polynomial.C (21 / 2 : ℚ) +
            Polynomial.C (-9 / 2 : ℚ) * polyParamP ^ 2) * Polynomial.X +
          Polynomial.C (Polynomial.C (48 : ℚ)) * Polynomial.X ^ 3
      | 3 => Polynomial.C (Polynomial.C (-297 / 32 : ℚ) +
            Polynomial.C (153 / 16 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (-9 / 32 : ℚ) * polyParamP ^ 4) +
          Polynomial.C (Polynomial.C (21 / 2 : ℚ) * polyParamP +
            Polynomial.C (-21 / 2 : ℚ) * polyParamP ^ 3) * Polynomial.X +
          Polynomial.C (Polynomial.C (-411 : ℚ) + Polynomial.C (99 : ℚ) * polyParamP ^ 2) *
            Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (-840 : ℚ)) * Polynomial.X ^ 4
      | 4 => Polynomial.C (Polynomial.C (-1269 / 32 : ℚ) * polyParamP +
            Polynomial.C (675 / 16 : ℚ) * polyParamP ^ 3 +
            Polynomial.C (-81 / 32 : ℚ) * polyParamP ^ 5) +
          Polynomial.C (Polynomial.C (1404 : ℚ) + Polynomial.C (-837 : ℚ) * polyParamP ^ 2 +
            Polynomial.C (27 : ℚ) * polyParamP ^ 4) * Polynomial.X +
          Polynomial.C (Polynomial.C (-306 : ℚ) * polyParamP +
            Polynomial.C (306 : ℚ) * polyParamP ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (Polynomial.C (17100 : ℚ) + Polynomial.C (-2700 : ℚ) * polyParamP ^ 2) *
            Polynomial.X ^ 3 +
          Polynomial.C (Polynomial.C (19296 : ℚ)) * Polynomial.X ^ 5
      | _ + 5 => 0 := by
  cases n with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | n <;> rfl

private theorem dwEOfFbarPoly_eq_zp1 (j : ℕ) :
    dwEOfFbarPoly j = (1 / 64 : ℚ) • zp1ToPoly (dwE64.getD j []) := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp only [dwEOfFbarPoly, dwE64, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1,
      smul_eq_mul, smul_zero, add_zero, mul_zero]
    norm_num
  · simp only [dwE64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwEOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwE64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwEOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwE64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwEOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [dwE64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [dwEOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · have h : dwE64.getD (j + 5) [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [dwE64])]
      rfl
    rw [h, dwEOfFbarPoly]; simp [zp1ToPoly]

private theorem twEinOfFbarPoly_eq_zp1 (j : ℕ) :
    twEinOfFbarPoly j = (1 / 64 : ℚ) • zp1ToPoly (twEin64.getD j []) := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp only [twEin64, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1,
      smul_eq_mul, smul_zero, add_zero, mul_zero]
    norm_num
    simp only [twEinOfFbarPoly, map_neg, neg_div]
    ring
  · simp only [twEin64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEinOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEin64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEinOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEin64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEinOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEin64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEinOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · have h : twEin64.getD (j + 5) [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [twEin64])]
      rfl
    rw [h, twEinOfFbarPoly]; simp [zp1ToPoly]

private theorem twEoutOfFbarPoly_eq_zp1 (j : ℕ) :
    twEoutOfFbarPoly j = (1 / 64 : ℚ) • zp1ToPoly (twEout64.getD j []) := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp only [twEoutOfFbarPoly, twEout64, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1,
      smul_eq_mul, smul_zero, add_zero, mul_zero]
    norm_num
  · simp only [twEout64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEoutOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEout64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEoutOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEout64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEoutOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · simp only [twEout64, List.getD_cons_succ, List.getD_cons_zero, zp1ToPoly, zToPoly,
      smul_add, Polynomial.smul_C, rat_smul_X_mul_zp1, rat_smul_X_mul_z,
      smul_eq_mul, smul_zero, add_zero, mul_zero, zero_add]
    norm_num
    simp only [twEoutOfFbarPoly, polyParamP_def, map_add, map_mul, map_pow, map_neg, neg_div]
    ring
  · have h : twEout64.getD (j + 5) [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [twEout64])]
      rfl
    rw [h, twEoutOfFbarPoly]; simp [zp1ToPoly]

/-- Double-well perturbative energy `E_n(k, p)` (`0 ≤ n ≤ 4`, Eqs. (92)–(96)). -/
def dwEOfKPoly (n : ℕ) : Polynomial (Polynomial ℚ) :=
  (dwEOfFbarPoly n).comp (-Polynomial.X +
    Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)))

/-- Definitional unfolding of `dwEOfKPoly`. -/
theorem dwEOfKPoly_def (n : ℕ) :
    dwEOfKPoly n = (dwEOfFbarPoly n).comp (-Polynomial.X +
      Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ))) := (rfl)

/-- Triple-well inner-vacuum perturbative energy `E_{in, n}(k, p)` (`0 ≤ n ≤ 4`, corrected
Eqs. (97)–(101)). -/
def twEinOfKPoly (n : ℕ) : Polynomial (Polynomial ℚ) :=
  (twEinOfFbarPoly n).comp (-Polynomial.X +
    Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)))

/-- Definitional unfolding of `twEinOfKPoly`. -/
theorem twEinOfKPoly_def (n : ℕ) :
    twEinOfKPoly n = (twEinOfFbarPoly n).comp (-Polynomial.X +
      Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ))) := (rfl)

/-- Triple-well outer-vacua perturbative energy `E_{out, n}(k, p)` (`0 ≤ n ≤ 4`, Eqs. (102)–(106)).
-/
def twEoutOfKPoly (n : ℕ) : Polynomial (Polynomial ℚ) :=
  (twEoutOfFbarPoly n).comp (-Polynomial.X +
    Polynomial.C (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)))

/-- Definitional unfolding of `twEoutOfKPoly`. -/
theorem twEoutOfKPoly_def (n : ℕ) :
    twEoutOfKPoly n = (twEoutOfFbarPoly n).comp (-Polynomial.X +
      Polynomial.C (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ))) := (rfl)

/-- Real double-well perturbative energy coefficient `E_n(k, p)` at level `k` and parameter `p`. -/
def dwPertEnergy (n : ℕ) (k : ℕ) (p : ℝ) : ℝ :=
  evalPoly2 (k : ℝ) p (dwEOfKPoly n)

/-- Definitional unfolding of `dwPertEnergy`. -/
theorem dwPertEnergy_def :
    dwPertEnergy = fun n (k : ℕ) p ↦ evalPoly2 (k : ℝ) p (dwEOfKPoly n) := (rfl)

@[simp, grind =]
theorem dwPertEnergy_apply (n : ℕ) (k : ℕ) (p : ℝ) :
    dwPertEnergy n k p = evalPoly2 (k : ℝ) p (dwEOfKPoly n) := (rfl)

/-- Real triple-well inner-vacuum perturbative energy coefficient `E_{in, n}(k, p)`. -/
def twInnerPertEnergy (n : ℕ) (k : ℕ) (p : ℝ) : ℝ :=
  evalPoly2 (k : ℝ) p (twEinOfKPoly n)

/-- Definitional unfolding of `twInnerPertEnergy`. -/
theorem twInnerPertEnergy_def :
    twInnerPertEnergy = fun n (k : ℕ) p ↦ evalPoly2 (k : ℝ) p (twEinOfKPoly n) := (rfl)

@[simp, grind =]
theorem twInnerPertEnergy_apply (n : ℕ) (k : ℕ) (p : ℝ) :
    twInnerPertEnergy n k p = evalPoly2 (k : ℝ) p (twEinOfKPoly n) := (rfl)

/-- Real triple-well outer-vacua perturbative energy coefficient `E_{out, n}(k, p)`. -/
def twOuterPertEnergy (n : ℕ) (k : ℕ) (p : ℝ) : ℝ :=
  evalPoly2 (k : ℝ) p (twEoutOfKPoly n)

/-- Definitional unfolding of `twOuterPertEnergy`. -/
theorem twOuterPertEnergy_def :
    twOuterPertEnergy = fun n (k : ℕ) p ↦ evalPoly2 (k : ℝ) p (twEoutOfKPoly n) := (rfl)

@[simp, grind =]
theorem twOuterPertEnergy_apply (n : ℕ) (k : ℕ) (p : ℝ) :
    twOuterPertEnergy n k p = evalPoly2 (k : ℝ) p (twEoutOfKPoly n) := (rfl)

/-- Coefficient of `ℏ ^ n` in the formal composition `∑_{j ≥ 0} F_j(E(F̄, ℏ)) ℏ ^ j`. -/
def composeSeriesCoeff (Fbar : ℕ → Polynomial (Polynomial ℚ))
    (E : PowerSeries (Polynomial (Polynomial ℚ))) (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (evalSeriesPoly2 E (Fbar j))

/-- Definitional unfolding of `composeSeriesCoeff`. -/
theorem composeSeriesCoeff_def :
    composeSeriesCoeff = fun Fbar E n ↦
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (evalSeriesPoly2 E (Fbar j)) := (rfl)

@[simp, grind =]
theorem composeSeriesCoeff_apply (Fbar : ℕ → Polynomial (Polynomial ℚ))
    (E : PowerSeries (Polynomial (Polynomial ℚ))) (n : ℕ) :
    composeSeriesCoeff Fbar E n =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (evalSeriesPoly2 E (Fbar j)) := (rfl)

private theorem coeff_evalSeries_zero_eq {F0 : Polynomial (Polynomial ℚ)} (c : ℚ)
    (hF0 : F0 = c • Polynomial.X) (E : PowerSeries (Polynomial (Polynomial ℚ))) (n : ℕ) :
    PowerSeries.coeff n (evalSeriesPoly2 E F0) = c • PowerSeries.coeff n E := by
  rw [hF0, evalSeriesPoly2_smul_rat, evalSeriesPoly2_X, PowerSeries.coeff_smul]

/-- Uniqueness of formal Bohr–Sommerfeld inversion: any two power series `E, E'` solving
`F̄(E(F̄, ℏ), ℏ) ≡ F̄ (mod ℏ ^ N)` agree modulo `ℏ ^ N` whenever `F̄_0(E) = c • E` with `c ≠ 0`. -/
theorem eq_coeff_of_composeSeriesCoeff_eq {Fbar : ℕ → Polynomial (Polynomial ℚ)} {c : ℚ}
    (hc : c ≠ 0) (hF0 : Fbar 0 = c • Polynomial.X)
    {E E' : PowerSeries (Polynomial (Polynomial ℚ))} {N : ℕ}
    (hE : ∀ n < N, composeSeriesCoeff Fbar E n = if n = 0 then Polynomial.X else 0)
    (hE' : ∀ n < N, composeSeriesCoeff Fbar E' n = if n = 0 then Polynomial.X else 0) :
    ∀ n < N, PowerSeries.coeff n E = PowerSeries.coeff n E' := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := hE n hn
    have h2 := hE' n hn
    rw [composeSeriesCoeff_apply, Finset.sum_range_succ'] at h1 h2
    simp only [Nat.sub_zero] at h1 h2
    have hrest :
        (∑ x ∈ Finset.range n,
          PowerSeries.coeff (n - (x + 1)) (evalSeriesPoly2 E (Fbar (x + 1)))) =
        (∑ x ∈ Finset.range n,
          PowerSeries.coeff (n - (x + 1)) (evalSeriesPoly2 E' (Fbar (x + 1)))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have htrunc : ∀ P : Polynomial (Polynomial ℚ),
          PowerSeries.coeff (n - (j + 1)) (evalSeriesPoly2 E P) =
          PowerSeries.coeff (n - (j + 1)) (evalSeriesPoly2 E' P) := by
        intro P
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ hp1 hp2 => simp [map_add, hp1, hp2]
        | monomial m a =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalSeriesPoly2_C,
            evalSeriesPoly2_X]
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          congr 1
          have hpow : ∀ k (d : ℕ), d ≤ n - (j + 1) →
              PowerSeries.coeff d (E ^ k) = PowerSeries.coeff d (E' ^ k) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              intro d hd
              rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
              dsimp only
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have him := Finset.mem_range.mp hi
              rw [ihk i (by omega), ih (d - i) (by omega) (by omega)]
          exact hpow m (n - (j + 1)) le_rfl
      exact htrunc (Fbar (j + 1))
    have hdiff : PowerSeries.coeff n (evalSeriesPoly2 E (Fbar 0)) =
        PowerSeries.coeff n (evalSeriesPoly2 E' (Fbar 0)) := by
      linear_combination h1 - h2 - hrest
    rw [coeff_evalSeries_zero_eq c hF0, coeff_evalSeries_zero_eq c hF0] at hdiff
    have hmul := congrArg (c⁻¹ • ·) hdiff
    simpa [smul_smul, inv_mul_cancel₀ hc] using hmul

private theorem composeScaled5_sound {Fbar : ℕ → Polynomial (Polynomial ℚ)}
    (FscaledList : List ZP2) (Escaled : ZP3)
    (hF : ∀ j < 5, Fbar j = (1 / 64 : ℚ) • zp1ToPoly (FscaledList.getD j []))
    (hlen : ∀ j < 5, (FscaledList.getD j []).length ≤ 6)
    (hdec : ∀ i : Fin 5,
      zp1IsZero (zp1Sub (composeScaled5 FscaledList Escaled i.1)
        (if i.1 = 0 then [[], [64 ^ 6]] else [])) = true)
    (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) :=
      PowerSeries.mk fun k ↦ (1 / 64 : ℚ) • zp1ToPoly (Escaled.getD k [])
    composeSeriesCoeff Fbar E n.1 = if n.1 = 0 then Polynomial.X else 0 := by
  intro E
  have hE : ∀ k < 5, PowerSeries.coeff k E = (1 / 64 : ℚ) • zp1ToPoly (Escaled.getD k []) :=
    fun k _ ↦ by simp [E]
  rw [composeSeriesCoeff_apply]
  have hfold : ∀ (L : List ℕ) (acc : ZP2), (∀ j ∈ L, j ≤ n.1) →
      zp1ToPoly (L.foldl (fun acc j ↦ zp1Add acc
        ((evalPoly2H5 Escaled (FscaledList.getD j [])).getD (n.1 - j) [])) acc) =
      zp1ToPoly acc + (64 ^ 6 : ℚ) •
        (L.map fun j ↦ PowerSeries.coeff (n.1 - j) (evalSeriesPoly2 E (Fbar j))).sum := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons j js ihL =>
      intro acc hj
      have hjle : j ≤ n.1 := hj j List.mem_cons_self
      simp only [List.foldl_cons, List.map_cons, List.sum_cons,
        ihL _ fun x hx ↦ hj x (List.mem_cons_of_mem j hx),
        zp1ToPoly_add, smul_add]
      rw [← evalZP2Poly_evalPoly2H5 Escaled E hE (FscaledList.getD j []) (hlen j (by omega))
          (n.1 - j) (by omega),
        ← hF j (by omega)]
      ring
  have hsum : ∀ m : ℕ,
      ((List.range m).map fun j ↦
        PowerSeries.coeff (n.1 - j) (evalSeriesPoly2 E (Fbar j))).sum =
      ∑ j ∈ Finset.range m, PowerSeries.coeff (n.1 - j) (evalSeriesPoly2 E (Fbar j)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => simp [List.range_succ, Finset.sum_range_succ, ihm]
  have hpoly := zp1ToPoly_eq_of_sub_zero (hdec n)
  change zp1ToPoly (composeScaled5 FscaledList Escaled n.1) = _ at hpoly
  dsimp only [composeScaled5] at hpoly
  have hfold0 := hfold (List.range (n.1 + 1)) [] (fun j hj ↦ by simp at hj; omega)
  simp only [zp1ToPoly, zero_add] at hfold0
  rw [hfold0, hsum (n.1 + 1)] at hpoly
  have hz64 : (64 ^ 6 : ℚ) ≠ 0 := by positivity
  have hsm := congrArg ((64 ^ 6 : ℚ)⁻¹ • ·) hpoly
  rw [smul_smul, inv_mul_cancel₀ hz64, one_smul] at hsm
  rw [hsm]
  fin_cases n
  · simp only [↓reduceIte, zp1ToPoly, zToPoly, map_zero, add_zero, zero_add, mul_zero]
    rw [rat_smul_X_mul_zp1, Polynomial.smul_C, Polynomial.smul_C, smul_eq_mul]
    norm_num
  all_goals simp [zp1ToPoly]

/-- **Double-well Bohr–Sommerfeld inversion (§V.C)**: substituting `dwEOfFbarPoly` into
`dwFbarPoly` reproduces `F̄` identically modulo `ℏ ^ 5`. -/
theorem dwFbar_comp_dwE_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk dwEOfFbarPoly
    composeSeriesCoeff dwFbarPoly E n.1 = if n.1 = 0 then Polynomial.X else 0 := by
  have hE : PowerSeries.mk dwEOfFbarPoly =
      PowerSeries.mk (fun k ↦ (1 / 64 : ℚ) • zp1ToPoly (dwE64.getD k [])) := by
    ext k; simp [dwEOfFbarPoly_eq_zp1 k]
  rw [show PowerSeries.mk dwEOfFbarPoly = _ from hE]
  exact composeScaled5_sound dwFbar64 dwE64 dwFbar_eq_zp1
    (fun j hj ↦ by interval_cases j <;> decide) (by decide) n

/-- **Triple-well outer Bohr–Sommerfeld inversion (§V.C)**: substituting `twEoutOfFbarPoly` into
`twFbarOutPoly` reproduces `F̄` identically modulo `ℏ ^ 5`. -/
theorem twFbarOut_comp_twEout_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk twEoutOfFbarPoly
    composeSeriesCoeff twFbarOutPoly E n.1 = if n.1 = 0 then Polynomial.X else 0 := by
  have hE : PowerSeries.mk twEoutOfFbarPoly =
      PowerSeries.mk (fun k ↦ (1 / 64 : ℚ) • zp1ToPoly (twEout64.getD k [])) := by
    ext k; simp [twEoutOfFbarPoly_eq_zp1 k]
  rw [show PowerSeries.mk twEoutOfFbarPoly = _ from hE]
  exact composeScaled5_sound twFbarOut64 twEout64 twFbarOut_eq_zp1
    (fun j hj ↦ by interval_cases j <;> decide) (by decide) n

/-- **Triple-well inner Bohr–Sommerfeld inversion (§V.C)**: substituting `twEinOfFbarPoly` into
`twFbarInPoly` reproduces `F̄` identically modulo `ℏ ^ 5`. -/
theorem twFbarIn_comp_twEin_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk twEinOfFbarPoly
    composeSeriesCoeff twFbarInPoly E n.1 = if n.1 = 0 then Polynomial.X else 0 := by
  have hE : PowerSeries.mk twEinOfFbarPoly =
      PowerSeries.mk (fun k ↦ (1 / 64 : ℚ) • zp1ToPoly (twEin64.getD k [])) := by
    ext k; simp [twEinOfFbarPoly_eq_zp1 k]
  rw [show PowerSeries.mk twEinOfFbarPoly = _ from hE]
  refine composeScaled5_sound (twFbarOut64.map (zp1SmulZ 2)) twEin64 ?_
    (fun j hj ↦ by interval_cases j <;> decide) (by decide) n
  intro j hj
  simp only [twFbarInPoly_apply, twFbarOut_eq_zp1 j hj]
  interval_cases j <;>
    simp [twFbarOut64, zp1ToPoly_smulZ, smul_smul] <;> ring_nf

private theorem alg_eq_smul_one {R : Type*} [CommRing R] [Algebra ℚ R] (q : ℚ) :
    algebraMap ℚ R q = q • (1 : R) := by
  rw [Algebra.smul_def, mul_one]

private theorem smul_eq_of_2048 {R : Type*} [CommRing R] [Algebra ℚ R] {x y : R}
    (h : (2048 : ℚ) • x = (2048 : ℚ) • y) : x = y := by
  have h' := congrArg ((1 / 2048 : ℚ) • ·) h
  simpa [smul_smul] using h'

private def evalPoly2Hom {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    Polynomial (Polynomial ℚ) →+* R where
  toFun P := evalPoly2 x pVal P
  map_one' := by simp [evalPoly2_apply]
  map_mul' _ _ := by simp [evalPoly2_apply]
  map_zero' := by simp [evalPoly2_apply]
  map_add' _ _ := by simp [evalPoly2_apply]

private theorem evalPoly2_eq_hom {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 x pVal P = evalPoly2Hom x pVal P := (rfl)

private theorem evalPoly2Hom_X {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal Polynomial.X = x := by
  simp [evalPoly2Hom, evalPoly2_apply]

private theorem evalPoly2Hom_C_polyParamP {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal (Polynomial.C polyParamP) = pVal := by
  simp [evalPoly2Hom, evalPoly2_apply, polyParamP_def]

private theorem evalPoly2Hom_C_C {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) (c : ℚ) :
    evalPoly2Hom x pVal (Polynomial.C (Polynomial.C c)) = algebraMap ℚ R c := by
  simp only [evalPoly2Hom, evalPoly2_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem evalPoly2_fbar_in_eq {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) :
    evalPoly2 k p (-Polynomial.X +
        Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ))) =
      -(k + (1 / 2 : ℚ) • (1 - p)) := by
  simp only [evalPoly2_apply, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Algebra.smul_def]
  ring

private theorem evalPoly2_fbar_out_eq {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) :
    evalPoly2 k p (-Polynomial.X +
        Polynomial.C (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ))) =
      -(k + (1 / 2 : ℚ) • (1 + p)) := by
  simp only [evalPoly2_apply, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_C, Polynomial.eval₂_X, Algebra.smul_def]
  ring

private theorem kPoly_eval_lo {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) (n : Fin 4) :
    (evalPoly2 k p (dwEOfKPoly n.1) = match n.1 with
      | 0 => k + (1 / 2 : ℚ) • (1 - p)
      | 1 => (1 / 2 : ℚ) • (-6 * k ^ 2 + 6 * k * p - 6 * k - p ^ 2 + 3 * p - 2)
      | 2 => -(1 / 4 : ℚ) • (2 * k - p + 1) *
          (34 * k ^ 2 - 34 * k * p + 34 * k + 4 * p ^ 2 - 17 * p + 18)
      | 3 => (1 / 4 : ℚ) • (-750 * k ^ 4 + 1500 * k ^ 3 * p - 1500 * k ^ 3 -
          996 * k ^ 2 * p ^ 2 + 2250 * k ^ 2 * p - 1584 * k ^ 2 + 246 * k * p ^ 3 -
          996 * k * p ^ 2 + 1584 * k * p - 834 * k - 16 * p ^ 4 + 123 * p ^ 3 - 346 * p ^ 2 +
          417 * p - 178)
      | _ => 0) ∧
    (evalPoly2 k p (twEinOfKPoly n.1) = match n.1 with
      | 0 => (1 / 2 : ℚ) • (k + (1 / 2 : ℚ) • (1 - p))
      | 1 => (-3 / 2 : ℚ) • k ^ 2 + (3 / 2 : ℚ) • (k * p) - (3 / 2 : ℚ) • k +
          (3 / 4 : ℚ) • p - (3 / 4 : ℚ) • 1
      | 2 => -6 * k ^ 3 + 9 * k ^ 2 * p - 9 * k ^ 2 - (9 / 4 : ℚ) • (k * p ^ 2) + 9 * k * p -
          (39 / 4 : ℚ) • k - (9 / 8 : ℚ) • p ^ 2 + (9 / 2 : ℚ) • p - (27 / 8 : ℚ) • 1
      | 3 => (-105 / 2 : ℚ) • k ^ 4 + 105 * k ^ 3 * p - 105 * k ^ 3 - 54 * k ^ 2 * p ^ 2 +
          (315 / 2 : ℚ) • (k ^ 2 * p) - (363 / 2 : ℚ) • k ^ 2 + (27 / 4 : ℚ) • (k * p ^ 3) -
          54 * k * p ^ 2 + (705 / 4 : ℚ) • (k * p) - 129 * k + (27 / 8 : ℚ) • p ^ 3 -
          27 * p ^ 2 + (495 / 8 : ℚ) • p - (153 / 4 : ℚ) • 1
      | _ => 0) ∧
    (evalPoly2 k p (twEoutOfKPoly n.1) = match n.1 with
      | 0 => k + (1 / 2 : ℚ) • (1 + p)
      | 1 => -6 * k ^ 2 - 6 * k * p - 6 * k - (9 / 8 : ℚ) • p ^ 2 - 3 * p - (15 / 8 : ℚ) • 1
      | 2 => -48 * k ^ 3 - 72 * k ^ 2 * p - 72 * k ^ 2 - (63 / 2 : ℚ) • (k * p ^ 2) -
          72 * k * p - (93 / 2 : ℚ) • k - (27 / 8 : ℚ) • p ^ 3 - (63 / 4 : ℚ) • p ^ 2 -
          (189 / 8 : ℚ) • p - (45 / 4 : ℚ) • 1
      | 3 => -840 * k ^ 4 - 1680 * k ^ 3 * p - 1680 * k ^ 3 - 1161 * k ^ 2 * p ^ 2 -
          2520 * k ^ 2 * p - 1671 * k ^ 2 - (621 / 2 : ℚ) • (k * p ^ 3) - 1161 * k * p ^ 2 -
          (3363 / 2 : ℚ) • (k * p) - 831 * k - (729 / 32 : ℚ) • p ^ 4 - (621 / 4 : ℚ) • p ^ 3 -
          (6219 / 16 : ℚ) • p ^ 2 - (1683 / 4 : ℚ) • p - (5265 / 32 : ℚ) • 1
      | _ => 0) := by
  simp only [dwEOfKPoly, twEinOfKPoly, twEoutOfKPoly, evalPoly2_comp,
    evalPoly2_fbar_in_eq, evalPoly2_fbar_out_eq]
  rw [evalPoly2_eq_hom, evalPoly2_eq_hom, evalPoly2_eq_hom]
  fin_cases n
  · refine ⟨?_, ?_, ?_⟩
    · simp only [dwEOfFbarPoly, map_neg, evalPoly2Hom_X]; ring
    · simp only [twEinOfFbarPoly, map_mul, evalPoly2Hom_C_C, evalPoly2Hom_X, Algebra.smul_def]
      rw [show (-1 / 2 : ℚ) = -(1 / 2) by norm_num, map_neg]; ring
    · simp only [twEoutOfFbarPoly, map_neg, evalPoly2Hom_X]; ring
  all_goals
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [dwEOfFbarPoly, twEinOfFbarPoly, twEoutOfFbarPoly, map_add, map_neg, map_mul,
        map_pow, evalPoly2Hom_C_C, evalPoly2Hom_C_polyParamP, evalPoly2Hom_X]
      refine smul_eq_of_2048 ?_
      simp only [Algebra.smul_def]; ring_nf
      simp only [alg_eq_smul_one, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, one_pow,
        one_mul, mul_one]; norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

private theorem kPoly_eval_4 {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) :
    (evalPoly2 k p (dwEOfKPoly 4) = -(1 / 16 : ℚ) • (2 * k - p + 1) *
        (21378 * k ^ 4 - 42756 * k ^ 3 * p + 42756 * k ^ 3 + 27612 * k ^ 2 * p ^ 2 -
        64134 * k ^ 2 * p + 55472 * k ^ 2 - 6234 * k * p ^ 3 + 27612 * k * p ^ 2 -
        55472 * k * p + 34094 * k + 336 * p ^ 4 - 3117 * p ^ 3 + 10907 * p ^ 2 - 17047 * p +
        10026)) ∧
    (evalPoly2 k p (twEinOfKPoly 4) = -603 * k ^ 5 + (3015 / 2 : ℚ) • (k ^ 4 * p) -
        (3015 / 2 : ℚ) • k ^ 4 - 1170 * k ^ 3 * p ^ 2 + 3015 * k ^ 3 * p - 3645 * k ^ 3 +
        324 * k ^ 2 * p ^ 3 - 1755 * k ^ 2 * p ^ 2 + 5391 * k ^ 2 * p - 3960 * k ^ 2 -
        (405 / 16 : ℚ) • (k * p ^ 4) + 324 * k * p ^ 3 - (15885 / 8 : ℚ) • (k * p ^ 2) +
        (7767 / 2 : ℚ) • (k * p) - (39897 / 16 : ℚ) • k - (405 / 32 : ℚ) • p ^ 4 +
        162 * p ^ 3 - (11205 / 16 : ℚ) • p ^ 2 + 1188 * p - (20385 / 32 : ℚ) • 1) ∧
    (evalPoly2 k p (twEoutOfKPoly 4) = -19296 * k ^ 5 - 48240 * k ^ 4 * p - 48240 * k ^ 4 -
        45540 * k ^ 3 * p ^ 2 - 96480 * k ^ 3 * p - 65340 * k ^ 3 - 19764 * k ^ 2 * p ^ 3 -
        68310 * k ^ 2 * p ^ 2 - 98316 * k ^ 2 * p - 49770 * k ^ 2 - 3726 * k * p ^ 4 -
        19764 * k * p ^ 3 - 46449 * k * p ^ 2 - 50076 * k * p - 20259 * k -
        (6561 / 32 : ℚ) • p ^ 5 - 1863 * p ^ 4 - (107109 / 16 : ℚ) • p ^ 3 -
        (23679 / 2 : ℚ) • p ^ 2 - (327861 / 32 : ℚ) • p - (6885 / 2 : ℚ) • 1) := by
  simp only [dwEOfKPoly, twEinOfKPoly, twEoutOfKPoly, evalPoly2_comp,
    evalPoly2_fbar_in_eq, evalPoly2_fbar_out_eq]
  rw [evalPoly2_eq_hom, evalPoly2_eq_hom, evalPoly2_eq_hom]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [dwEOfFbarPoly, twEinOfFbarPoly, twEoutOfFbarPoly, map_add, map_neg, map_mul,
      map_pow, evalPoly2Hom_C_C, evalPoly2Hom_C_polyParamP, evalPoly2Hom_X]
    refine smul_eq_of_2048 ?_
    simp only [Algebra.smul_def]; ring_nf
    simp only [alg_eq_smul_one, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, one_pow,
      one_mul, mul_one]; norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- Explicit polynomial evaluation of double-well `E_0(k, p), ..., E_4(k, p)` over any `ℚ`-algebra
(Eqs. (92)–(96)). -/
theorem dwEOfKPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) (n : Fin 5) :
    evalPoly2 k p (dwEOfKPoly n.1) = match n.1 with
      | 0 => k + (1 / 2 : ℚ) • (1 - p)
      | 1 => (1 / 2 : ℚ) • (-6 * k ^ 2 + 6 * k * p - 6 * k - p ^ 2 + 3 * p - 2)
      | 2 => -(1 / 4 : ℚ) • (2 * k - p + 1) *
          (34 * k ^ 2 - 34 * k * p + 34 * k + 4 * p ^ 2 - 17 * p + 18)
      | 3 => (1 / 4 : ℚ) • (-750 * k ^ 4 + 1500 * k ^ 3 * p - 1500 * k ^ 3 -
          996 * k ^ 2 * p ^ 2 + 2250 * k ^ 2 * p - 1584 * k ^ 2 + 246 * k * p ^ 3 -
          996 * k * p ^ 2 + 1584 * k * p - 834 * k - 16 * p ^ 4 + 123 * p ^ 3 - 346 * p ^ 2 +
          417 * p - 178)
      | 4 => -(1 / 16 : ℚ) • (2 * k - p + 1) *
          (21378 * k ^ 4 - 42756 * k ^ 3 * p + 42756 * k ^ 3 + 27612 * k ^ 2 * p ^ 2 -
          64134 * k ^ 2 * p + 55472 * k ^ 2 - 6234 * k * p ^ 3 + 27612 * k * p ^ 2 -
          55472 * k * p + 34094 * k + 336 * p ^ 4 - 3117 * p ^ 3 + 10907 * p ^ 2 - 17047 * p +
          10026)
      | _ => 0 := by
  rcases n with ⟨n, hn⟩
  interval_cases n
  · exact (kPoly_eval_lo k p ⟨0, by decide⟩).1
  · exact (kPoly_eval_lo k p ⟨1, by decide⟩).1
  · exact (kPoly_eval_lo k p ⟨2, by decide⟩).1
  · exact (kPoly_eval_lo k p ⟨3, by decide⟩).1
  · exact (kPoly_eval_4 k p).1

/-- Explicit polynomial evaluation of corrected triple-well inner-vacuum `E_{in, 0..4}(k, p)` over
any `ℚ`-algebra (Eqs. (97)–(101), fixing the missing factor `1 / 2` on `p` in Eq. (97)). -/
theorem twEinOfKPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) (n : Fin 5) :
    evalPoly2 k p (twEinOfKPoly n.1) = match n.1 with
      | 0 => (1 / 2 : ℚ) • (k + (1 / 2 : ℚ) • (1 - p))
      | 1 => (-3 / 2 : ℚ) • k ^ 2 + (3 / 2 : ℚ) • (k * p) - (3 / 2 : ℚ) • k +
          (3 / 4 : ℚ) • p - (3 / 4 : ℚ) • 1
      | 2 => -6 * k ^ 3 + 9 * k ^ 2 * p - 9 * k ^ 2 - (9 / 4 : ℚ) • (k * p ^ 2) + 9 * k * p -
          (39 / 4 : ℚ) • k - (9 / 8 : ℚ) • p ^ 2 + (9 / 2 : ℚ) • p - (27 / 8 : ℚ) • 1
      | 3 => (-105 / 2 : ℚ) • k ^ 4 + 105 * k ^ 3 * p - 105 * k ^ 3 - 54 * k ^ 2 * p ^ 2 +
          (315 / 2 : ℚ) • (k ^ 2 * p) - (363 / 2 : ℚ) • k ^ 2 + (27 / 4 : ℚ) • (k * p ^ 3) -
          54 * k * p ^ 2 + (705 / 4 : ℚ) • (k * p) - 129 * k + (27 / 8 : ℚ) • p ^ 3 -
          27 * p ^ 2 + (495 / 8 : ℚ) • p - (153 / 4 : ℚ) • 1
      | 4 => -603 * k ^ 5 + (3015 / 2 : ℚ) • (k ^ 4 * p) - (3015 / 2 : ℚ) • k ^ 4 -
          1170 * k ^ 3 * p ^ 2 + 3015 * k ^ 3 * p - 3645 * k ^ 3 + 324 * k ^ 2 * p ^ 3 -
          1755 * k ^ 2 * p ^ 2 + 5391 * k ^ 2 * p - 3960 * k ^ 2 -
          (405 / 16 : ℚ) • (k * p ^ 4) + 324 * k * p ^ 3 - (15885 / 8 : ℚ) • (k * p ^ 2) +
          (7767 / 2 : ℚ) • (k * p) - (39897 / 16 : ℚ) • k - (405 / 32 : ℚ) • p ^ 4 +
          162 * p ^ 3 - (11205 / 16 : ℚ) • p ^ 2 + 1188 * p - (20385 / 32 : ℚ) • 1
      | _ => 0 := by
  rcases n with ⟨n, hn⟩
  interval_cases n
  · exact (kPoly_eval_lo k p ⟨0, by decide⟩).2.1
  · exact (kPoly_eval_lo k p ⟨1, by decide⟩).2.1
  · exact (kPoly_eval_lo k p ⟨2, by decide⟩).2.1
  · exact (kPoly_eval_lo k p ⟨3, by decide⟩).2.1
  · exact (kPoly_eval_4 k p).2.1

/-- Explicit polynomial evaluation of triple-well outer-vacua `E_{out, 0..4}(k, p)` over any
`ℚ`-algebra (Eqs. (102)–(106)). -/
theorem twEoutOfKPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (k p : R) (n : Fin 5) :
    evalPoly2 k p (twEoutOfKPoly n.1) = match n.1 with
      | 0 => k + (1 / 2 : ℚ) • (1 + p)
      | 1 => -6 * k ^ 2 - 6 * k * p - 6 * k - (9 / 8 : ℚ) • p ^ 2 - 3 * p - (15 / 8 : ℚ) • 1
      | 2 => -48 * k ^ 3 - 72 * k ^ 2 * p - 72 * k ^ 2 - (63 / 2 : ℚ) • (k * p ^ 2) -
          72 * k * p - (93 / 2 : ℚ) • k - (27 / 8 : ℚ) • p ^ 3 - (63 / 4 : ℚ) • p ^ 2 -
          (189 / 8 : ℚ) • p - (45 / 4 : ℚ) • 1
      | 3 => -840 * k ^ 4 - 1680 * k ^ 3 * p - 1680 * k ^ 3 - 1161 * k ^ 2 * p ^ 2 -
          2520 * k ^ 2 * p - 1671 * k ^ 2 - (621 / 2 : ℚ) • (k * p ^ 3) - 1161 * k * p ^ 2 -
          (3363 / 2 : ℚ) • (k * p) - 831 * k - (729 / 32 : ℚ) • p ^ 4 - (621 / 4 : ℚ) • p ^ 3 -
          (6219 / 16 : ℚ) • p ^ 2 - (1683 / 4 : ℚ) • p - (5265 / 32 : ℚ) • 1
      | 4 => -19296 * k ^ 5 - 48240 * k ^ 4 * p - 48240 * k ^ 4 - 45540 * k ^ 3 * p ^ 2 -
          96480 * k ^ 3 * p - 65340 * k ^ 3 - 19764 * k ^ 2 * p ^ 3 - 68310 * k ^ 2 * p ^ 2 -
          98316 * k ^ 2 * p - 49770 * k ^ 2 - 3726 * k * p ^ 4 - 19764 * k * p ^ 3 -
          46449 * k * p ^ 2 - 50076 * k * p - 20259 * k - (6561 / 32 : ℚ) • p ^ 5 -
          1863 * p ^ 4 - (107109 / 16 : ℚ) • p ^ 3 - (23679 / 2 : ℚ) • p ^ 2 -
          (327861 / 32 : ℚ) • p - (6885 / 2 : ℚ) • 1
      | _ => 0 := by
  rcases n with ⟨n, hn⟩
  interval_cases n
  · exact (kPoly_eval_lo k p ⟨0, by decide⟩).2.2
  · exact (kPoly_eval_lo k p ⟨1, by decide⟩).2.2
  · exact (kPoly_eval_lo k p ⟨2, by decide⟩).2.2
  · exact (kPoly_eval_lo k p ⟨3, by decide⟩).2.2
  · exact (kPoly_eval_4 k p).2.2

/-- Compatibility of `dwPertEnergy 0`, `twInnerPertEnergy 0`, and `twOuterPertEnergy 0` with
`Defs.lean` (`dwHarmonicEnergyReal`, `twInnerHarmonicEnergyReal`, `twOuterHarmonicEnergyReal`). -/
theorem pertEnergy_zero_eq_harmonic (k : ℕ) (p : ℝ) :
    dwPertEnergy 0 k p = dwHarmonicEnergyReal true k p ∧
      twInnerPertEnergy 0 k p = twInnerHarmonicEnergyReal k p ∧
      twOuterPertEnergy 0 k p = twOuterHarmonicEnergyReal k p := by
  refine ⟨?_, ?_, ?_⟩
  · have h := dwEOfKPoly_eval (k : ℝ) p ⟨0, by decide⟩
    dsimp only at h
    rw [dwPertEnergy_apply, h, dwHarmonicEnergyReal_apply, Rat.smul_def]
    simp only [↓reduceIte]
    norm_num; ring
  · have h := twEinOfKPoly_eval (k : ℝ) p ⟨0, by decide⟩
    dsimp only at h
    rw [twInnerPertEnergy_apply, h, twInnerHarmonicEnergyReal_apply, Rat.smul_def, Rat.smul_def]
    norm_num; ring
  · have h := twEoutOfKPoly_eval (k : ℝ) p ⟨0, by decide⟩
    dsimp only at h
    rw [twOuterPertEnergy_apply, h, twOuterHarmonicEnergyReal_apply, Rat.smul_def]
    norm_num; ring

/-- **Triple-well inner/outer energy scaling relation (Eq. (120))**:
`E_{in, n}(2 F̄) = E_{out, n}(F̄)` for all `n`. -/
theorem twEin_two_mul_eq_twEout (n : ℕ) :
    (twEinOfFbarPoly n).comp ((2 : ℚ) • Polynomial.X) = twEoutOfFbarPoly n := by
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have h2 : ((2 : ℚ) • (Polynomial.X : Polynomial (Polynomial ℚ))) = zp1ToPoly [[], [2]] := by
      simp [zp1ToPoly, zToPoly, Algebra.smul_def]
    have hdec : ∀ i : Fin 5,
        zp1IsZero (zp1Sub (zp1Comp (twEin64.getD i.1 []) [[], [2]]) (twEout64.getD i.1 [])) =
          true := by decide
    have hpoly := zp1ToPoly_eq_of_sub_zero (hdec ⟨n, hn⟩)
    rw [zp1ToPoly_comp, ← h2] at hpoly
    rw [twEinOfFbarPoly_eq_zp1 n, twEoutOfFbarPoly_eq_zp1 n]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ)
        (Polynomial (Polynomial ℚ)), Polynomial.algebraMap_eq, Polynomial.mul_comp,
      Polynomial.C_comp, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← Algebra.smul_def, hpoly]
  · have h1 : twEin64.getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [twEin64]; omega)]; rfl
    have h2 : twEout64.getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [twEout64]; omega)]; rfl
    rw [twEinOfFbarPoly_eq_zp1 n, twEoutOfFbarPoly_eq_zp1 n, h1, h2, zp1ToPoly, smul_zero,
      Polynomial.zero_comp]

/-- **All-orders triple-well perturbative level alignment**: for ANY formal energy series
`Ein, Eout : ℕ → Polynomial (Polynomial ℚ)` satisfying `∀ n, (Ein n).comp (2 • X) = Eout n`,
whenever `0 ≤ 2 * k + q + 1`, substituting `p = (2q + 1) / 3` and `k_in = 2k + q + 1` makes
`E_{in, n}` and `E_{out, n}` agree at **every** perturbative order `n : ℕ`. -/
theorem twPertEnergy_all_orders_align {Ein Eout : ℕ → Polynomial (Polynomial ℚ)}
    (hrel : ∀ n : ℕ, (Ein n).comp ((2 : ℚ) • Polynomial.X) = Eout n)
    (k : ℕ) (q : ℤ) (hq : 0 ≤ 2 * (k : ℤ) + q + 1) (n : ℕ) :
    evalPoly2 (((2 * (k : ℤ) + q + 1).toNat : ℝ)) (twParamOfQReal q)
        ((Ein n).comp (-Polynomial.X +
          Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)))) =
      evalPoly2 (k : ℝ) (twParamOfQReal q)
        ((Eout n).comp (-Polynomial.X +
          Polynomial.C (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)))) := by
  rw [← hrel n, evalPoly2_comp, evalPoly2_comp, evalPoly2_comp]
  congr 1
  have hcast : ((2 * (k : ℤ) + q + 1).toNat : ℝ) = 2 * (k : ℝ) + q + 1 := by
    have hnat : ((2 * (k : ℤ) + q + 1).toNat : ℤ) = 2 * (k : ℤ) + q + 1 := Int.toNat_of_nonneg hq
    exact_mod_cast hnat
  simp only [evalPoly2_apply, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.eval_add,
    Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Algebra.smul_def, map_div₀, map_one, map_ofNat, twParamOfQReal_apply, hcast]
  ring

/-- Concrete `n = 0..4` specialization of all-orders triple-well perturbative level alignment at
`p = (2q + 1) / 3`. -/
theorem twInnerPertEnergy_align (n k : ℕ) (q : ℤ) (hq : 0 ≤ 2 * (k : ℤ) + q + 1) :
    twInnerPertEnergy n (2 * (k : ℤ) + q + 1).toNat (twParamOfQReal q) =
      twOuterPertEnergy n k (twParamOfQReal q) := by
  simp only [twInnerPertEnergy_apply, twOuterPertEnergy_apply, twEinOfKPoly, twEoutOfKPoly]
  exact twPertEnergy_all_orders_align twEin_two_mul_eq_twEout k q hq n

end BohrSommerfeldInversion

end

end Papers.arxiv_2111_05922
