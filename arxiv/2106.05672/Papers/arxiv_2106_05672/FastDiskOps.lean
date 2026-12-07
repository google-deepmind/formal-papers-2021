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

public import Papers.arxiv_2106_05672.ShiftedPoleTable

/-!
# Fast Integer-Arithmetic Rational Disk Operations

This internal helper module provides integer-backed rational arithmetic (`FR`), integer-backed
complex rational disks (`FB`), balanced binary lookup trees (`BT`), divide-and-conquer boolean range
checkers (`checkRangeSplit`), and the fast rational tables (`logDiv16Nat`, `logDiv16FR`,
`logDiv16Rat`, `deltaFR`, `extraKShift`) used to verify rational disk checkpoints via `decide`.
-/

@[expose] public section

namespace Papers.arxiv_2106_05672

/-- Fast rational number represented as an unreduced fraction `n / d`. -/
structure FR where
  /-- Integer numerator. -/
  n : ℤ
  /-- Natural-number denominator. -/
  d : ℕ
  deriving DecidableEq

/-- Value of a fast rational `FR` in `ℚ`. -/
def FR.toRat (x : FR) : ℚ := (x.n : ℚ) / (x.d : ℚ)

/-- Validity predicate requiring a strictly positive denominator. -/
def FR.valid (x : FR) : Prop := 0 < x.d

/-- Definitional unfolding of `FR.toRat`. -/
lemma FR.toRat_def (x : FR) : x.toRat = (x.n : ℚ) / (x.d : ℚ) := rfl

/-- Definitional unfolding of `FR.valid`. -/
lemma FR.valid_def (x : FR) : x.valid ↔ 0 < x.d := Iff.rfl

/-- Constructor validity lemma for `FR`. -/
lemma FR.mk_valid {n : ℤ} {d : ℕ} (hd : 0 < d) : (⟨n, d⟩ : FR).valid := hd

/-- Constructor evaluation lemma for `FR.toRat`. -/
lemma FR.toRat_mk (n : ℤ) (d : ℕ) : (⟨n, d⟩ : FR).toRat = (n : ℚ) / (d : ℚ) := rfl

/-- Decidable rational equality check on `FR`. -/
def FR.eq (x y : FR) : Bool := decide (x.n * (y.d : ℤ) = y.n * (x.d : ℤ))

/-- Addition of fast rationals. -/
def FR.add (x y : FR) : FR := ⟨x.n * (y.d : ℤ) + y.n * (x.d : ℤ), x.d * y.d⟩

/-- Subtraction of fast rationals. -/
def FR.sub (x y : FR) : FR := ⟨x.n * (y.d : ℤ) - y.n * (x.d : ℤ), x.d * y.d⟩

/-- Multiplication of fast rationals. -/
def FR.mul (x y : FR) : FR := ⟨x.n * y.n, x.d * y.d⟩

/-- Division of fast rationals (totalized at `0`). -/
def FR.div (x y : FR) : FR :=
  if y.n = 0 then ⟨0, 1⟩
  else if 0 < y.n then ⟨x.n * (y.d : ℤ), x.d * Int.natAbs y.n⟩
  else ⟨-(x.n * (y.d : ℤ)), x.d * Int.natAbs y.n⟩

/-- Absolute value of a fast rational. -/
def FR.abs (x : FR) : FR := ⟨Int.ofNat (Int.natAbs x.n), x.d⟩

/-- Decidable inequality check on `FR`. -/
def FR.le (x y : FR) : Bool := decide (x.n * (y.d : ℤ) ≤ y.n * (x.d : ℤ))

/-- Fast outward floor to denominator `10^6`. -/
def FR.floor1e6 (x : FR) : FR := ⟨(x.n * 1000000) / (x.d : ℤ), 1000000⟩

/-- Fast outward ceiling to denominator `10^6`. -/
def FR.ceil1e6 (x : FR) : FR := ⟨-(((-x.n) * 1000000) / (x.d : ℤ)), 1000000⟩

/-- Fast toward-zero truncation to denominator `10^6`. -/
def FR.trunc1e6 (x : FR) : FR := if decide (0 ≤ x.n) then x.floor1e6 else x.ceil1e6

/-- Natural-number power of a fast rational. -/
def FR.pow (x : FR) : ℕ → FR
  | 0 => ⟨1, 1⟩
  | k + 1 => x.mul (x.pow k)

/-- Single outward-rounded fast Heron step for `√q`. -/
def FR.heronStep (q s : FR) : FR := ((s.add (q.div s)).div ⟨2, 1⟩).ceil1e6

/-- Initial fast seed for `FR.sqrtUp`. -/
def FR.sqrtSeed (q : FR) : FR :=
  if q.le ⟨1, 16777216⟩ then ⟨1, 4096⟩
  else if q.le ⟨1, 1048576⟩ then ⟨1, 1024⟩
  else if q.le ⟨1, 65536⟩ then ⟨1, 256⟩
  else if q.le ⟨1, 4096⟩ then ⟨1, 64⟩
  else if q.le ⟨1, 256⟩ then ⟨1, 16⟩
  else if q.le ⟨1, 16⟩ then ⟨1, 4⟩
  else if q.le ⟨1, 4⟩ then ⟨1, 2⟩
  else if q.le ⟨1, 1⟩ then ⟨1, 1⟩
  else if q.le ⟨4, 1⟩ then ⟨2, 1⟩
  else if q.le ⟨16, 1⟩ then ⟨4, 1⟩
  else if q.le ⟨64, 1⟩ then ⟨8, 1⟩
  else ⟨32, 1⟩

/-- Fast outward rational upper bound on `√q`. -/
def FR.sqrtUp (q : FR) : FR :=
  if q.le ⟨0, 1⟩ then ⟨0, 1⟩
  else if q.le ⟨1, 1000000000000⟩ then ⟨1, 1000000⟩
  else FR.heronStep q (FR.heronStep q (FR.heronStep q (FR.heronStep q (FR.sqrtSeed q))))

lemma FR.eq_iff {x y : FR} (hx : x.valid) (hy : y.valid) :
    x.eq y = true ↔ x.toRat = y.toRat := by
  dsimp [FR.eq, FR.toRat]
  have hx0 : (x.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  rw [decide_eq_true_eq, div_eq_div_iff hx0 hy0]
  exact_mod_cast Iff.rfl

lemma FR.add_valid {x y : FR} (hx : x.valid) (hy : y.valid) : (x.add y).valid := Nat.mul_pos hx hy
lemma FR.sub_valid {x y : FR} (hx : x.valid) (hy : y.valid) : (x.sub y).valid := Nat.mul_pos hx hy
lemma FR.mul_valid {x y : FR} (hx : x.valid) (hy : y.valid) : (x.mul y).valid := Nat.mul_pos hx hy

lemma FR.div_valid {x y : FR} (hx : x.valid) : (x.div y).valid := by
  dsimp [FR.div]
  split_ifs with h0 h1
  · exact Nat.one_pos
  · exact Nat.mul_pos hx (Int.natAbs_pos.mpr h0)
  · exact Nat.mul_pos hx (Int.natAbs_pos.mpr h0)

lemma FR.abs_valid {x : FR} (hx : x.valid) : x.abs.valid := hx
lemma FR.floor1e6_valid (x : FR) : x.floor1e6.valid := by dsimp [FR.floor1e6, FR.valid]; norm_num
lemma FR.ceil1e6_valid (x : FR) : x.ceil1e6.valid := by dsimp [FR.ceil1e6, FR.valid]; norm_num

lemma FR.trunc1e6_valid (x : FR) : x.trunc1e6.valid := by
  dsimp [FR.trunc1e6]
  split_ifs <;> [exact FR.floor1e6_valid x; exact FR.ceil1e6_valid x]

lemma FR.pow_valid {x : FR} (hx : x.valid) : ∀ k, (x.pow k).valid
  | 0 => Nat.one_pos
  | k + 1 => FR.mul_valid hx (FR.pow_valid hx k)

lemma FR.heronStep_valid (q s : FR) : (FR.heronStep q s).valid := FR.ceil1e6_valid _

lemma FR.sqrtSeed_valid (q : FR) : (FR.sqrtSeed q).valid := by
  dsimp [FR.sqrtSeed, FR.valid]; split_ifs <;> norm_num

lemma FR.sqrtUp_valid (q : FR) : (FR.sqrtUp q).valid := by
  dsimp [FR.sqrtUp, FR.valid]
  split_ifs <;> [exact Nat.one_pos; norm_num; exact FR.ceil1e6_valid _]

lemma FR.toRat_add {x y : FR} (hx : x.valid) (hy : y.valid) :
    (x.add y).toRat = x.toRat + y.toRat := by
  have hx0 : (x.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  dsimp [FR.add, FR.toRat]; push_cast; field_simp

lemma FR.toRat_sub {x y : FR} (hx : x.valid) (hy : y.valid) :
    (x.sub y).toRat = x.toRat - y.toRat := by
  have hx0 : (x.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  dsimp [FR.sub, FR.toRat]; push_cast; field_simp

lemma FR.toRat_mul {x y : FR} : (x.mul y).toRat = x.toRat * y.toRat := by
  dsimp [FR.mul, FR.toRat]; push_cast; ring

lemma FR.toRat_div {x y : FR} (hx : x.valid) (hy : y.valid) :
    (x.div y).toRat = x.toRat / y.toRat := by
  dsimp only [FR.div]
  split_ifs with h0 h1
  · dsimp [FR.toRat]; simp [h0]
  · have hy_eq : ((Int.natAbs y.n : ℕ) : ℚ) = (y.n : ℚ) := by
      have hnat : (Int.natAbs y.n : ℤ) = y.n := Int.natAbs_of_nonneg h1.le
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) hnat
    dsimp [FR.toRat]; push_cast; rw [hy_eq]
    have hx0 : (x.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy0 : (y.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hyn : (y.n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
    field_simp
  · have hyle : y.n ≤ 0 := le_of_not_gt h1
    have hy_eq : ((Int.natAbs y.n : ℕ) : ℚ) = -(y.n : ℚ) := by
      have hnat : (Int.natAbs y.n : ℤ) = -y.n := Int.ofNat_natAbs_of_nonpos hyle
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := ℚ)) hnat
    dsimp [FR.toRat]; push_cast; rw [hy_eq]
    have hx0 : (x.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy0 : (y.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hyn : (y.n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
    field_simp

lemma FR.toRat_abs {x : FR} : x.abs.toRat = |x.toRat| := by
  dsimp [FR.abs, FR.toRat]
  have hd : (0 : ℚ) ≤ (x.d : ℚ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hd]
  congr 1; simp [Int.cast_abs]

lemma FR.le_iff {x y : FR} (hx : x.valid) (hy : y.valid) :
    x.le y = true ↔ x.toRat ≤ y.toRat := by
  dsimp [FR.le, FR.toRat]
  have hx0 : (0 : ℚ) < (x.d : ℚ) := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℚ) < (y.d : ℚ) := Nat.cast_pos.mpr hy
  rw [decide_eq_true_eq, div_le_div_iff₀ hx0 hy0]
  exact_mod_cast Iff.rfl

lemma FR.toRat_floor1e6 {x : FR} (hx : x.valid) :
    x.floor1e6.toRat = floorRat x.toRat := by
  dsimp [FR.floor1e6, FR.toRat]; rw [floorRat_def]; congr 1
  have h1 : (x.n : ℚ) / (x.d : ℚ) * 1000000 =
      ((x.n * 1000000 : ℤ) : ℚ) / ((x.d : ℤ) : ℚ) := by
    push_cast; ring
  have hfl : ⌊((x.n * 1000000 : ℤ) : ℚ) / ((x.d : ℤ) : ℚ)⌋ = (x.n * 1000000) / (x.d : ℤ) := by
    rw [Int.floor_eq_iff]
    have hd : (0 : ℤ) < (x.d : ℤ) := Int.natCast_pos.mpr hx
    have hdq : (0 : ℚ) < ((x.d : ℤ) : ℚ) := Int.cast_pos.mpr hd
    rw [le_div_iff₀ hdq, div_lt_iff₀ hdq]
    exact ⟨by exact_mod_cast Int.ediv_mul_le (x.n * 1000000) hd.ne',
      by exact_mod_cast Int.lt_ediv_add_one_mul_self (x.n * 1000000) hd⟩
  rw [h1, hfl]

lemma FR.toRat_ceil1e6 {x : FR} (hx : x.valid) :
    x.ceil1e6.toRat = ceilRat x.toRat := by
  dsimp [FR.ceil1e6, FR.toRat]; rw [ceilRat_def]; congr 1
  have h1 : (x.n : ℚ) / (x.d : ℚ) * 1000000 =
      ((x.n * 1000000 : ℤ) : ℚ) / ((x.d : ℤ) : ℚ) := by
    push_cast; ring
  have hce :
      ⌈((x.n * 1000000 : ℤ) : ℚ) / ((x.d : ℤ) : ℚ)⌉ = -(((-x.n) * 1000000) / (x.d : ℤ)) := by
    rw [Int.ceil_eq_iff]
    have hd : (0 : ℤ) < (x.d : ℤ) := Int.natCast_pos.mpr hx
    have hdq : (0 : ℚ) < ((x.d : ℤ) : ℚ) := Int.cast_pos.mpr hd
    rw [lt_div_iff₀ hdq, div_le_iff₀ hdq]
    constructor
    · have hltq : (((-x.n) * 1000000 : ℤ) : ℚ) <
          ((((-x.n) * 1000000) / (x.d : ℤ) + 1 : ℤ) : ℚ) * ((x.d : ℤ) : ℚ) := by
        exact_mod_cast Int.lt_ediv_add_one_mul_self ((-x.n) * 1000000) hd
      push_cast at hltq ⊢; linarith
    · have hleq : ((((-x.n) * 1000000) / (x.d : ℤ) : ℤ) : ℚ) * ((x.d : ℤ) : ℚ) ≤
          (((-x.n) * 1000000 : ℤ) : ℚ) := by
        exact_mod_cast Int.ediv_mul_le ((-x.n) * 1000000) hd.ne'
      push_cast at hleq ⊢; linarith
  rw [h1, hce, Int.cast_neg]

lemma FR.toRat_trunc1e6 {x : FR} (hx : x.valid) :
    x.trunc1e6.toRat = truncRat x.toRat := by
  dsimp [FR.trunc1e6]; rw [truncRat_def]
  have hx0 : 0 ≤ x.n ↔ 0 ≤ x.toRat := by
    dsimp [FR.toRat]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hx), zero_mul]
    exact_mod_cast Iff.rfl
  split_ifs with h1 h2 h3
  · exact FR.toRat_floor1e6 hx
  · exfalso; exact h2 (hx0.mp (decide_eq_true_eq.mp h1))
  · exfalso; exact h1 (decide_eq_true_eq.mpr (hx0.mpr h3))
  · exact FR.toRat_ceil1e6 hx

lemma FR.toRat_pow {x : FR} : ∀ k, (x.pow k).toRat = x.toRat ^ k
  | 0 => by dsimp [FR.pow, FR.toRat]; norm_num
  | k + 1 => by dsimp [FR.pow]; rw [FR.toRat_mul, FR.toRat_pow k, pow_succ']

lemma FR.toRat_heronStep {q s : FR} (hq : q.valid) (hs : s.valid) :
    (FR.heronStep q s).toRat =
      Papers.arxiv_2106_05672.heronStep q.toRat s.toRat := by
  dsimp [FR.heronStep]; rw [heronStep_def]
  have h1 : ((s.add (q.div s)).div ⟨2, 1⟩).valid := FR.div_valid (FR.add_valid hs (FR.div_valid hq))
  have h2 : (⟨2, 1⟩ : FR).valid := by dsimp [FR.valid]; norm_num
  have h2r : (⟨2, 1⟩ : FR).toRat = 2 := by dsimp [FR.toRat]; norm_num
  rw [FR.toRat_ceil1e6 h1, FR.toRat_div (FR.add_valid hs (FR.div_valid hq)) h2,
    FR.toRat_add hs (FR.div_valid hq), FR.toRat_div hq hs, h2r]

private lemma FR.toRat_step_if {q : FR} (hq : q.valid) (n : ℤ) (d : ℕ) [NeZero d]
    (a b : FR) (qa qb : ℚ) (ha : a.toRat = qa) (hb : b.toRat = qb) :
    (if q.le ⟨n, d⟩ then a else b).toRat =
      if q.toRat ≤ (n : ℚ) / (d : ℚ) then qa else qb := by
  have hle : q.le ⟨n, d⟩ = true ↔ q.toRat ≤ (n : ℚ) / (d : ℚ) := by
    simpa [FR.toRat] using FR.le_iff hq (y := ⟨n, d⟩) (NeZero.pos d)
  by_cases h : q.le ⟨n, d⟩ = true
  · have h' : q.toRat ≤ (n : ℚ) / (d : ℚ) := hle.mp h
    simp only [h, h', ↓reduceIte, ha]
  · have h' : ¬ q.toRat ≤ (n : ℚ) / (d : ℚ) := mt hle.mpr h
    have hf : (q.le ⟨n, d⟩) = false := Bool.eq_false_iff.mpr h
    simp only [hf, h', Bool.false_eq_true, ↓reduceIte, hb]

lemma FR.toRat_sqrtSeed {q : FR} (hq : q.valid) :
    (FR.sqrtSeed q).toRat = Papers.arxiv_2106_05672.sqrtSeed q.toRat := by
  dsimp [FR.sqrtSeed]; rw [sqrtSeed_def]
  have s11 := FR.toRat_step_if hq 64 1 ⟨8, 1⟩ ⟨32, 1⟩ 8 32
    (by dsimp [FR.toRat]; norm_num) (by dsimp [FR.toRat]; norm_num)
  have s10 := FR.toRat_step_if hq 16 1 ⟨4, 1⟩ _ 4 _ (by dsimp [FR.toRat]; norm_num) s11
  have s9 := FR.toRat_step_if hq 4 1 ⟨2, 1⟩ _ 2 _ (by dsimp [FR.toRat]; norm_num) s10
  have s8 := FR.toRat_step_if hq 1 1 ⟨1, 1⟩ _ 1 _ (by dsimp [FR.toRat]; norm_num) s9
  have s7 := FR.toRat_step_if hq 1 4 ⟨1, 2⟩ _ (1 / 2) _ (by dsimp [FR.toRat]) s8
  have s6 := FR.toRat_step_if hq 1 16 ⟨1, 4⟩ _ (1 / 4) _ (by dsimp [FR.toRat]) s7
  have s5 := FR.toRat_step_if hq 1 256 ⟨1, 16⟩ _ (1 / 16) _ (by dsimp [FR.toRat]) s6
  have s4 := FR.toRat_step_if hq 1 4096 ⟨1, 64⟩ _ (1 / 64) _ (by dsimp [FR.toRat]) s5
  have s3 := FR.toRat_step_if hq 1 65536 ⟨1, 256⟩ _ (1 / 256) _ (by dsimp [FR.toRat]) s4
  have s2 := FR.toRat_step_if hq 1 1048576 ⟨1, 1024⟩ _ (1 / 1024) _ (by dsimp [FR.toRat]) s3
  have s1 := FR.toRat_step_if hq 1 16777216 ⟨1, 4096⟩ _ (1 / 4096) _ (by dsimp [FR.toRat]) s2
  rw [s1]
  simp only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one, div_one]

lemma FR.toRat_sqrtUp {q : FR} (hq : q.valid) :
    (FR.sqrtUp q).toRat = Papers.arxiv_2106_05672.sqrtUp q.toRat := by
  dsimp [FR.sqrtUp]; rw [sqrtUp_def]
  have h0 := FR.sqrtSeed_valid q
  have h1 := FR.heronStep_valid q (FR.sqrtSeed q)
  have h2 := FR.heronStep_valid q (FR.heronStep q (FR.sqrtSeed q))
  have h3 := FR.heronStep_valid q (FR.heronStep q (FR.heronStep q (FR.sqrtSeed q)))
  have hstep :
      (FR.heronStep q (FR.heronStep q (FR.heronStep q (FR.heronStep q (FR.sqrtSeed q))))).toRat =
        Papers.arxiv_2106_05672.heronStep q.toRat
          (Papers.arxiv_2106_05672.heronStep q.toRat
            (Papers.arxiv_2106_05672.heronStep q.toRat
              (Papers.arxiv_2106_05672.heronStep q.toRat
                (Papers.arxiv_2106_05672.sqrtSeed q.toRat)))) := by
    rw [FR.toRat_heronStep hq h3, FR.toRat_heronStep hq h2, FR.toRat_heronStep hq h1,
      FR.toRat_heronStep hq h0, FR.toRat_sqrtSeed hq]
  have hf1 := FR.toRat_step_if hq 1 1000000000000 ⟨1, 1000000⟩ _ (1 / 1000000) _
    (by dsimp [FR.toRat]) hstep
  have hf2 := FR.toRat_step_if hq 0 1 ⟨0, 1⟩ _ 0 _
    (by dsimp [FR.toRat]; norm_num) hf1
  rw [hf2]
  simp only [Nat.cast_ofNat, Int.cast_one, Nat.cast_one, Int.cast_zero, div_one]

/-- Fast rational complex disk with `FR` components. -/
structure FB where
  /-- Real part of the disk center. -/
  re : FR
  /-- Imaginary part of the disk center. -/
  im : FR
  /-- Euclidean radius bound. -/
  rad : FR
  deriving DecidableEq

/-- Validity predicate requiring strictly positive denominators on all three `FR` fields. -/
def FB.valid (b : FB) : Prop := b.re.valid ∧ b.im.valid ∧ b.rad.valid

/-- Conversion of a fast complex disk `FB` to `CBall`. -/
def FB.toCBall (b : FB) : CBall := ⟨b.re.toRat, b.im.toRat, b.rad.toRat⟩

/-- Definitional unfolding of `FB.valid`. -/
lemma FB.valid_def (b : FB) : b.valid ↔ b.re.valid ∧ b.im.valid ∧ b.rad.valid := Iff.rfl

/-- Constructor validity lemma for `FB`. -/
lemma FB.mk_valid {r i d : FR} (hr : r.valid) (hi : i.valid) (hd : d.valid) :
    (⟨r, i, d⟩ : FB).valid := ⟨hr, hi, hd⟩

/-- Definitional unfolding of `FB.toCBall`. -/
lemma FB.toCBall_def (b : FB) : b.toCBall = ⟨b.re.toRat, b.im.toRat, b.rad.toRat⟩ := rfl

/-- Decidable equality check on `FB`. -/
def FB.eq (a b : FB) : Bool := a.re.eq b.re && a.im.eq b.im && a.rad.eq b.rad

/-- Construction of an `FB` from integer millionths `(re, im, rad)`. -/
def FB.ofMu (t : ℤ × ℤ × ℤ) : FB := ⟨⟨t.1, 1000000⟩, ⟨t.2.1, 1000000⟩, ⟨t.2.2, 1000000⟩⟩

/-- Outward rounding of a fast disk to denominator `10^6`. -/
def FB.round (b : FB) : FB :=
  let r2 := b.re.trunc1e6
  let i2 := b.im.trunc1e6
  let err := (b.re.sub r2).abs.add (b.im.sub i2).abs
  ⟨r2, i2, (b.rad.add err).ceil1e6⟩

/-- Fast Minkowski sum of two `FB` disks. -/
def FB.add (a b : FB) : FB := ⟨a.re.add b.re, a.im.add b.im, a.rad.add b.rad⟩

/-- Fast Minkowski difference of two `FB` disks. -/
def FB.sub (a b : FB) : FB := ⟨a.re.sub b.re, a.im.sub b.im, a.rad.add b.rad⟩

/-- Fast rational scaling of an `FB` disk. -/
def FB.smulRat (q : FR) (a : FB) : FB := ⟨q.mul a.re, q.mul a.im, q.abs.mul a.rad⟩

/-- Fast complex disk product of two `FB` disks. -/
def FB.mul (a b : FB) : FB :=
  let c1 := FR.sqrtUp ((a.re.mul a.re).add (a.im.mul a.im))
  let c2 := FR.sqrtUp ((b.re.mul b.re).add (b.im.mul b.im))
  FB.round ⟨(a.re.mul b.re).sub (a.im.mul b.im),
    (a.re.mul b.im).add (a.im.mul b.re),
    ((c1.mul b.rad).add (c2.mul a.rad)).add (a.rad.mul b.rad)⟩

/-- Fast complex disk enclosing a real interval `[lo, hi]`. -/
def FB.realInterval (lo hi : FR) : FB :=
  ⟨(lo.add hi).div ⟨2, 1⟩, ⟨0, 1⟩, (hi.sub lo).div ⟨2, 1⟩⟩

/-- Four iterated complex disk squarings (multiplying angles by `16`). -/
def FB.double4 (b : FB) : FB :=
  let b1 := b.mul b
  let b2 := b1.mul b1
  let b3 := b2.mul b2
  b3.mul b3

/-- Fast Taylor enclosure of `cos x + sin x * i` on `[xLo, xHi]`. -/
def FB.cosSinSmall (xLo xHi : FR) : FB :=
  let mid := (xLo.add xHi).div ⟨2, 1⟩
  let hw := (xHi.sub xLo).div ⟨2, 1⟩
  let m := mid.abs.add hw
  let m2 := m.mul m
  let m3 := m2.mul m
  ⟨(⟨1, 1⟩ : FR).sub ((mid.mul mid).div ⟨2, 1⟩), mid,
    (((hw.add (m2.div ⟨2, 1⟩)).add (hw.mul m)).add (m3.div ⟨6, 1⟩)).ceil1e6⟩

lemma FB.ofMu_valid (t : ℤ × ℤ × ℤ) : (FB.ofMu t).valid :=
  ⟨by dsimp [FB.ofMu, FR.valid]; norm_num, by dsimp [FB.ofMu, FR.valid]; norm_num,
    by dsimp [FB.ofMu, FR.valid]; norm_num⟩

lemma FB.toCBall_ofMu (t : ℤ × ℤ × ℤ) :
    (FB.ofMu t).toCBall =
      ⟨(t.1 : ℚ) / 1000000, (t.2.1 : ℚ) / 1000000, (t.2.2 : ℚ) / 1000000⟩ := rfl

lemma FB.eq_iff {a b : FB} (ha : a.valid) (hb : b.valid) :
    a.eq b = true ↔ a.toCBall = b.toCBall := by
  dsimp [FB.eq, FB.toCBall]
  rw [Bool.and_eq_true, Bool.and_eq_true, FR.eq_iff ha.1 hb.1, FR.eq_iff ha.2.1 hb.2.1,
    FR.eq_iff ha.2.2 hb.2.2, CBall.mk.injEq, and_assoc]

lemma FB.round_valid (b : FB) : b.round.valid :=
  ⟨FR.trunc1e6_valid _, FR.trunc1e6_valid _, FR.ceil1e6_valid _⟩

lemma FB.add_valid {a b : FB} (ha : a.valid) (hb : b.valid) : (a.add b).valid :=
  ⟨FR.add_valid ha.1 hb.1, FR.add_valid ha.2.1 hb.2.1, FR.add_valid ha.2.2 hb.2.2⟩

lemma FB.sub_valid {a b : FB} (ha : a.valid) (hb : b.valid) : (a.sub b).valid :=
  ⟨FR.sub_valid ha.1 hb.1, FR.sub_valid ha.2.1 hb.2.1, FR.add_valid ha.2.2 hb.2.2⟩

lemma FB.smulRat_valid {q : FR} {a : FB} (hq : q.valid) (ha : a.valid) :
    (a.smulRat q).valid :=
  ⟨FR.mul_valid hq ha.1, FR.mul_valid hq ha.2.1, FR.mul_valid hq ha.2.2⟩

lemma FB.mul_valid (a b : FB) : (a.mul b).valid := FB.round_valid _
lemma FB.double4_valid (b : FB) : (FB.double4 b).valid := FB.mul_valid _ _

lemma FB.realInterval_valid {lo hi : FR} (hlo : lo.valid) (hhi : hi.valid) :
    (FB.realInterval lo hi).valid :=
  ⟨FR.div_valid (FR.add_valid hlo hhi), Nat.one_pos, FR.div_valid (FR.sub_valid hhi hlo)⟩

lemma FB.cosSinSmall_valid {xLo xHi : FR} (hlo : xLo.valid) (hhi : xHi.valid) :
    (FB.cosSinSmall xLo xHi).valid := by
  dsimp [FB.cosSinSmall]
  exact ⟨FR.sub_valid Nat.one_pos (FR.div_valid (FR.mul_valid (FR.div_valid (FR.add_valid hlo hhi))
    (FR.div_valid (FR.add_valid hlo hhi)))), FR.div_valid (FR.add_valid hlo hhi),
    FR.ceil1e6_valid _⟩

lemma FB.toCBall_round {b : FB} (hb : b.valid) : b.round.toCBall = b.toCBall.round := by
  dsimp [FB.round, FB.toCBall]; rw [CBall.round_def]
  have hr2 := FR.trunc1e6_valid b.re
  have hi2 := FR.trunc1e6_valid b.im
  have herr : ((b.re.sub b.re.trunc1e6).abs.add (b.im.sub b.im.trunc1e6).abs).valid :=
    FR.add_valid (FR.abs_valid (FR.sub_valid hb.1 hr2)) (FR.abs_valid (FR.sub_valid hb.2.1 hi2))
  have h1 := FR.toRat_trunc1e6 hb.1
  have h2 := FR.toRat_trunc1e6 hb.2.1
  have h3 := FR.toRat_ceil1e6 (FR.add_valid hb.2.2 herr)
  rw [FR.toRat_add hb.2.2 herr,
    FR.toRat_add (FR.abs_valid (FR.sub_valid hb.1 hr2)) (FR.abs_valid (FR.sub_valid hb.2.1 hi2)),
    FR.toRat_abs, FR.toRat_abs, FR.toRat_sub hb.1 hr2, FR.toRat_sub hb.2.1 hi2] at h3
  rw [h1, h2] at h3 ⊢
  rw [h3]

lemma FB.toCBall_add {a b : FB} (ha : a.valid) (hb : b.valid) :
    (a.add b).toCBall = a.toCBall.add b.toCBall := by
  dsimp [FB.add, FB.toCBall]; rw [CBall.add_def]
  rw [FR.toRat_add ha.1 hb.1, FR.toRat_add ha.2.1 hb.2.1, FR.toRat_add ha.2.2 hb.2.2]

lemma FB.toCBall_sub {a b : FB} (ha : a.valid) (hb : b.valid) :
    (a.sub b).toCBall = a.toCBall.sub b.toCBall := by
  dsimp [FB.sub, FB.toCBall]; rw [CBall.sub_def]
  rw [FR.toRat_sub ha.1 hb.1, FR.toRat_sub ha.2.1 hb.2.1, FR.toRat_add ha.2.2 hb.2.2]

lemma FB.toCBall_smulRat {q : FR} {a : FB} :
    (a.smulRat q).toCBall = a.toCBall.smulRat q.toRat := by
  dsimp [FB.smulRat, FB.toCBall]; rw [CBall.smulRat_def]
  rw [FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_abs]

lemma FB.toCBall_mul {a b : FB} (ha : a.valid) (hb : b.valid) :
    (a.mul b).toCBall = a.toCBall.mul b.toCBall := by
  dsimp [FB.mul]; rw [CBall.mul_def]
  have haq : ((a.re.mul a.re).add (a.im.mul a.im)).valid :=
    FR.add_valid (FR.mul_valid ha.1 ha.1) (FR.mul_valid ha.2.1 ha.2.1)
  have hbq : ((b.re.mul b.re).add (b.im.mul b.im)).valid :=
    FR.add_valid (FR.mul_valid hb.1 hb.1) (FR.mul_valid hb.2.1 hb.2.1)
  have h1 : (⟨(a.re.mul b.re).sub (a.im.mul b.im),
      (a.re.mul b.im).add (a.im.mul b.re),
      (((FR.sqrtUp ((a.re.mul a.re).add (a.im.mul a.im))).mul b.rad).add
        ((FR.sqrtUp ((b.re.mul b.re).add (b.im.mul b.im))).mul a.rad)).add
        (a.rad.mul b.rad)⟩ : FB).valid :=
    ⟨FR.sub_valid (FR.mul_valid ha.1 hb.1) (FR.mul_valid ha.2.1 hb.2.1),
      FR.add_valid (FR.mul_valid ha.1 hb.2.1) (FR.mul_valid ha.2.1 hb.1),
      FR.add_valid (FR.add_valid (FR.mul_valid (FR.sqrtUp_valid _) hb.2.2)
        (FR.mul_valid (FR.sqrtUp_valid _) ha.2.2)) (FR.mul_valid ha.2.2 hb.2.2)⟩
  change (FB.round _).toCBall = _
  rw [FB.toCBall_round h1]
  dsimp [FB.toCBall]
  rw [FR.toRat_sub (FR.mul_valid ha.1 hb.1) (FR.mul_valid ha.2.1 hb.2.1),
    FR.toRat_add (FR.mul_valid ha.1 hb.2.1) (FR.mul_valid ha.2.1 hb.1),
    FR.toRat_add (FR.add_valid (FR.mul_valid (FR.sqrtUp_valid _) hb.2.2)
      (FR.mul_valid (FR.sqrtUp_valid _) ha.2.2)) (FR.mul_valid ha.2.2 hb.2.2),
    FR.toRat_add (FR.mul_valid (FR.sqrtUp_valid _) hb.2.2)
      (FR.mul_valid (FR.sqrtUp_valid _) ha.2.2),
    FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul,
    FR.toRat_mul, FR.toRat_sqrtUp haq, FR.toRat_sqrtUp hbq,
    FR.toRat_add (FR.mul_valid ha.1 ha.1) (FR.mul_valid ha.2.1 ha.2.1),
    FR.toRat_add (FR.mul_valid hb.1 hb.1) (FR.mul_valid hb.2.1 hb.2.1),
    FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul]
  ring_nf

lemma FB.toCBall_realInterval {lo hi : FR} (hlo : lo.valid) (hhi : hi.valid) :
    (FB.realInterval lo hi).toCBall = realIntervalBall lo.toRat hi.toRat := by
  dsimp [FB.realInterval, FB.toCBall]; rw [realIntervalBall_def]
  have h2 : (⟨2, 1⟩ : FR).valid := by dsimp [FR.valid]; norm_num
  rw [FR.toRat_div (FR.add_valid hlo hhi) h2, FR.toRat_add hlo hhi,
    FR.toRat_div (FR.sub_valid hhi hlo) h2, FR.toRat_sub hhi hlo]
  have h0 : (⟨0, 1⟩ : FR).toRat = 0 := by dsimp [FR.toRat]; norm_num
  have h2r : (⟨2, 1⟩ : FR).toRat = 2 := by dsimp [FR.toRat]; norm_num
  rw [h0, h2r]

lemma FB.toCBall_double4 {b : FB} (hb : b.valid) :
    (FB.double4 b).toCBall =
      doubleAngleBall (doubleAngleBall (doubleAngleBall (doubleAngleBall b.toCBall))) := by
  dsimp [FB.double4]
  simp only [doubleAngleBall_def]
  have hb1 : (b.mul b).valid := FB.mul_valid b b
  have hb2 : ((b.mul b).mul (b.mul b)).valid := FB.mul_valid _ _
  have hb3 : (((b.mul b).mul (b.mul b)).mul ((b.mul b).mul (b.mul b))).valid := FB.mul_valid _ _
  rw [FB.toCBall_mul hb3 hb3, FB.toCBall_mul hb2 hb2, FB.toCBall_mul hb1 hb1, FB.toCBall_mul hb hb]

lemma FB.toCBall_cosSinSmall {xLo xHi : FR} (hlo : xLo.valid) (hhi : xHi.valid) :
    (FB.cosSinSmall xLo xHi).toCBall = cosSinSmallBall xLo.toRat xHi.toRat := by
  dsimp [FB.cosSinSmall, FB.toCBall]; rw [cosSinSmallBall_def]
  have h1 : (⟨1, 1⟩ : FR).valid := by dsimp [FR.valid]; norm_num
  have h2 : (⟨2, 1⟩ : FR).valid := by dsimp [FR.valid]; norm_num
  have h6 : (⟨6, 1⟩ : FR).valid := by dsimp [FR.valid]; norm_num
  have hmid : ((xLo.add xHi).div ⟨2, 1⟩).valid := FR.div_valid (FR.add_valid hlo hhi)
  have hhw : ((xHi.sub xLo).div ⟨2, 1⟩).valid := FR.div_valid (FR.sub_valid hhi hlo)
  set mid := (xLo.add xHi).div ⟨2, 1⟩
  set hw := (xHi.sub xLo).div ⟨2, 1⟩
  set m := mid.abs.add hw
  have hm_v : m.valid := FR.add_valid (FR.abs_valid hmid) hhw
  have hm2_v : (m.mul m).valid := FR.mul_valid hm_v hm_v
  have hm3_v : ((m.mul m).mul m).valid := FR.mul_valid hm2_v hm_v
  have hrad_v : (((hw.add ((m.mul m).div ⟨2, 1⟩)).add (hw.mul m)).add
      (((m.mul m).mul m).div ⟨6, 1⟩)).valid :=
    FR.add_valid (FR.add_valid (FR.add_valid hhw (FR.div_valid hm2_v)) (FR.mul_valid hhw hm_v))
      (FR.div_valid hm3_v)
  have h2r : (⟨2, 1⟩ : FR).toRat = 2 := by dsimp [FR.toRat]; norm_num
  have h6r : (⟨6, 1⟩ : FR).toRat = 6 := by dsimp [FR.toRat]; norm_num
  have h1r : (⟨1, 1⟩ : FR).toRat = 1 := by dsimp [FR.toRat]; norm_num
  have hmid_rat : mid.toRat = (xLo.toRat + xHi.toRat) / 2 := by
    dsimp [mid]; rw [FR.toRat_div (FR.add_valid hlo hhi) h2, FR.toRat_add hlo hhi, h2r]
  have hhw_rat : hw.toRat = (xHi.toRat - xLo.toRat) / 2 := by
    dsimp [hw]; rw [FR.toRat_div (FR.sub_valid hhi hlo) h2, FR.toRat_sub hhi hlo, h2r]
  have hm_rat : m.toRat = |mid.toRat| + hw.toRat := by
    dsimp [m]; rw [FR.toRat_add (FR.abs_valid hmid) hhw, FR.toRat_abs]
  rw [FR.toRat_sub h1 (FR.div_valid (FR.mul_valid hmid hmid)),
    FR.toRat_div (FR.mul_valid hmid hmid) h2, FR.toRat_mul,
    FR.toRat_ceil1e6 hrad_v,
    FR.toRat_add (FR.add_valid (FR.add_valid hhw (FR.div_valid hm2_v)) (FR.mul_valid hhw hm_v))
      (FR.div_valid hm3_v),
    FR.toRat_add (FR.add_valid hhw (FR.div_valid hm2_v)) (FR.mul_valid hhw hm_v),
    FR.toRat_add hhw (FR.div_valid hm2_v),
    FR.toRat_div hm2_v h2, FR.toRat_div hm3_v h6,
    FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, FR.toRat_mul, h1r, h2r, h6r,
    hmid_rat, hhw_rat, hm_rat, hmid_rat, hhw_rat]
  ring_nf

/-- Balanced binary lookup tree of height `d` storing values of type `α`. -/
inductive BT (α : Type*) where
  /-- Leaf carrying a value. -/
  | l : α → BT α
  /-- Internal node joining left and right subtrees. -/
  | n : BT α → BT α → BT α

/-- Lookup in a balanced binary tree `t` of depth `d` at index `i`. -/
def BT.get {α : Type*} : ℕ → BT α → ℕ → α
  | _, .l v, _ => v
  | 0, .n left _, _ => BT.get 0 left 0
  | d + 1, .n left right, i =>
    let h := 2 ^ d
    if i < h then BT.get d left i else BT.get d right (i - h)

/-- Balanced divide-and-conquer boolean verifier over `[a, a + 2 ^ d)`. -/
def checkRangeSplit (a d : ℕ) (f : ℕ → Bool) : Bool :=
  match d with
  | 0 => f a
  | d + 1 => checkRangeSplit a d f && checkRangeSplit (a + 2 ^ d) d f

lemma checkRangeSplit_spec {a d : ℕ} {f : ℕ → Bool}
    (h : checkRangeSplit a d f = true) : ∀ m : ℕ, a ≤ m → m < a + 2 ^ d → f m = true := by
  induction d generalizing a with
  | zero =>
    intro m h1 h2
    have hm : m = a := by omega
    subst hm; exact h
  | succ d ih =>
    dsimp [checkRangeSplit] at h
    rw [Bool.and_eq_true] at h
    intro m h1 h2
    by_cases hmid : m < a + 2 ^ d
    · exact ih h.1 m h1 hmid
    · refine ih h.2 m (by omega) ?_
      rw [pow_succ, mul_two, ← add_assoc] at h2
      exact h2

/-- Integer thousandths table enclosing `Real.log (m / 16)` for `20 ≤ m ≤ 101`. -/
def logDiv16Nat (m : ℕ) : ℕ × ℕ :=
  match m with
  | 20 => (223, 224) | 21 => (271, 272)
  | 22 => (318, 319) | 23 => (362, 363)
  | 24 => (405, 406) | 25 => (446, 447)
  | 26 => (485, 486) | 27 => (523, 524)
  | 28 => (559, 560) | 29 => (594, 595)
  | 30 => (628, 629) | 31 => (661, 662)
  | 32 => (693, 694) | 33 => (723, 724)
  | 34 => (753, 754) | 35 => (782, 783)
  | 36 => (810, 811) | 37 => (838, 839)
  | 38 => (864, 865) | 39 => (890, 891)
  | 40 => (916, 917) | 41 => (940, 941)
  | 42 => (965, 966) | 43 => (988, 989)
  | 44 => (1011, 1012) | 45 => (1034, 1035)
  | 46 => (1056, 1057) | 47 => (1077, 1078)
  | 48 => (1098, 1099) | 49 => (1119, 1120)
  | 50 => (1139, 1140) | 51 => (1159, 1160)
  | 52 => (1178, 1179) | 53 => (1197, 1198)
  | 54 => (1216, 1217) | 55 => (1234, 1235)
  | 56 => (1252, 1253) | 57 => (1270, 1271)
  | 58 => (1287, 1288) | 59 => (1304, 1305)
  | 60 => (1321, 1322) | 61 => (1338, 1339)
  | 62 => (1354, 1355) | 63 => (1370, 1371)
  | 64 => (1386, 1387) | 65 => (1401, 1402)
  | 66 => (1417, 1418) | 67 => (1432, 1433)
  | 68 => (1446, 1447) | 69 => (1461, 1462)
  | 70 => (1475, 1476) | 71 => (1490, 1491)
  | 72 => (1504, 1505) | 73 => (1517, 1518)
  | 74 => (1531, 1532) | 75 => (1544, 1545)
  | 76 => (1558, 1559) | 77 => (1571, 1572)
  | 78 => (1584, 1585) | 79 => (1596, 1597)
  | 80 => (1609, 1610) | 81 => (1621, 1622)
  | 82 => (1634, 1635) | 83 => (1646, 1647)
  | 84 => (1658, 1659) | 85 => (1670, 1671)
  | 86 => (1681, 1682) | 87 => (1693, 1694)
  | 88 => (1704, 1705) | 89 => (1716, 1717)
  | 90 => (1727, 1728) | 91 => (1738, 1739)
  | 92 => (1749, 1750) | 93 => (1760, 1761)
  | 94 => (1770, 1771) | 95 => (1781, 1782)
  | 96 => (1791, 1792) | 97 => (1802, 1803)
  | 98 => (1812, 1813) | 99 => (1822, 1823)
  | 100 => (1832, 1833) | _ => (1842, 1843)

/-- Fast rational interval table enclosing `Real.log (m / 16)`. -/
def logDiv16FR (m : ℕ) : FR × FR :=
  let p := logDiv16Nat m
  (⟨p.1, 1000⟩, ⟨p.2, 1000⟩)

/-- Rational interval table for `Real.log (m / 16)` for `20 ≤ m ≤ 101`. -/
def logDiv16Rat (m : ℕ) : ℚ × ℚ :=
  let p := logDiv16Nat m
  ((p.1 : ℚ) / 1000, (p.2 : ℚ) / 1000)

/-- Definitional unfolding of `logDiv16FR`. -/
lemma logDiv16FR_def (m : ℕ) :
    logDiv16FR m = (⟨(logDiv16Nat m).1, 1000⟩, ⟨(logDiv16Nat m).2, 1000⟩) := rfl

/-- Definitional unfolding of `logDiv16Rat`. -/
lemma logDiv16Rat_def (m : ℕ) :
    logDiv16Rat m = (((logDiv16Nat m).1 : ℚ) / 1000, ((logDiv16Nat m).2 : ℚ) / 1000) := rfl

lemma logDiv16FR_valid (m : ℕ) :
    (logDiv16FR m).1.valid ∧ (logDiv16FR m).2.valid := by
  dsimp [logDiv16FR, FR.valid]; exact ⟨by norm_num, by norm_num⟩

lemma logDiv16FR_toRat (m : ℕ) :
    (logDiv16FR m).1.toRat = (logDiv16Rat m).1 ∧
      (logDiv16FR m).2.toRat = (logDiv16Rat m).2 := by
  dsimp [logDiv16FR, logDiv16Rat, FR.toRat]; exact ⟨rfl, rfl⟩

/-- Integer `2 π` shift index for `20 ≤ n < 100`. -/
def extraKShift (n : ℕ) : ℤ :=
  if n < 30 then -3 else if n < 77 then -4 else -5

/-- Fast rational interval table for `delta 1` through `delta 20`. -/
def deltaFR (n : ℕ) : FR × FR :=
  let p := match n with
    | 0 => (1170820, 1170821) | 1 => (1894427, 1894428)
    | 2 => (3065247, 3065248) | 3 => (4236067, 4236069)
    | 4 => (4959674, 4959675) | 5 => (6130495, 6130496)
    | 6 => (6854101, 6854103) | 7 => (8024922, 8024923)
    | 8 => (9195742, 9195743) | 9 => (9919349, 9919350)
    | 10 => (11090160, 11090180) | 11 => (12260980, 12261010)
    | 12 => (12984590, 12984610) | 13 => (14155410, 14155440)
    | 14 => (14879010, 14879050) | 15 => (16049830, 16049860)
    | 16 => (17220650, 17220690) | 17 => (17944250, 17944290)
    | 18 => (19115070, 19115120) | _ => (19838670, 19838740)
  (⟨p.1, 1000000⟩, ⟨p.2, 1000000⟩)

/-- Validity of `deltaFR n`. -/
lemma deltaFR_valid (n : ℕ) : (deltaFR n).1.valid ∧ (deltaFR n).2.valid := by
  dsimp [deltaFR, FR.valid]; exact ⟨by norm_num, by norm_num⟩

/-- Constructor evaluation lemma for `FB.toCBall`. -/
lemma FB.toCBall_mk (r i d : FR) :
    (⟨r, i, d⟩ : FB).toCBall = ⟨r.toRat, i.toRat, d.toRat⟩ := rfl

/-- Agreement between `deltaFR n` and `deltaRat n` for `n < 20`. -/
lemma deltaFR_eq {n : ℕ} (hn : n < 20) :
    (deltaFR n).1.toRat = (deltaRat n).1 ∧ (deltaFR n).2.toRat = (deltaRat n).2 ∧
    0 < (deltaFR n).1.n ∧ 0 < (deltaFR n).2.n := by
  interval_cases n <;> simp only [deltaFR, deltaRat_def, FR.toRat] <;> norm_num

end Papers.arxiv_2106_05672

end
