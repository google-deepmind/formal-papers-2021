module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03284.BirthDeathFinite
public import PaperLib.Analysis.OrthogonalPolynomials.HypergeometricDifference
public import PaperLib.Analysis.OrthogonalPolynomials.HypergeometricSummation

/-!
# Finite Exact-Solvable Birth-and-Death Processes: Dual Hahn and Racah

Formalization under standard Lean axioms of §§4.3 (`\label{dhah}`, `main.tex:787–812`) and
4.4 (`\label{rac}`, `main.tex:816–846`) of Ryu Sasaki, `arXiv:2106.03284v1`.

## Source correspondence and errata
* `main.tex:787–812`: literal `B(0)` (`791–792`) and `\phi_0(0)^2` (`803`) carry
  `(a + b - 1) / (a + b - 1)`, which is `0 / 0 = 0` at `a + b = 1`
  (`dualHahnB_zero_eq_zero_of_add_eq_one`, violating `0 < B(0)` for `1 ≤ N`); hence `a + b ≠ 1`.
* `main.tex:816–846`: `a ≥ b` (`828`) is redundant for `N ≥ 1`
  (`b < 1 + d ≤ N + d < a`) and unused for `N = 0`. At `\tilde d = 0` (permitted by `828`),
  literal `d_n^2` (`837–840`) divides by `\tilde d` (`0 / 0 = 0`); `racahDNorm` removes this pole
  via `racahWeightFactor` and matches `main.tex:837–840` when `\tilde d ≠ 0` (`racahDNorm_sq_eq`).
-/

public section
namespace Papers.arxiv_2106_03284

open Filter Finset Hypergeometric Polynomial
open scoped BigOperators Matrix Topology

private lemma ascPoch_neg_sign {a : ℝ} {k : ℕ} (ha : ∀ j < k, a + (j : ℝ) < 0) :
    0 < (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ascPochhammer_succ_eval]
    nlinarith [ih fun j hj ↦ ha j (Nat.lt_succ_of_lt hj), ha m (Nat.lt_succ_self m)]

private lemma ascPoch_neg_ne {a : ℝ} {k : ℕ} (ha : ∀ j < k, a + (j : ℝ) < 0) :
    (ascPochhammer ℝ k).eval a ≠ 0 := fun h0 ↦
  lt_irrefl 0 (by simpa [h0] using ascPoch_neg_sign ha)

private lemma nat_choose_succ_real (N k : ℕ) (hk : k < N) :
    (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
  simpa [Nat.cast_sub hk.le] using congrArg ((↑) : ℕ → ℝ) (Nat.choose_succ_right_eq N k)

private lemma racahWF_succ {k : ℕ} (t : ℝ) (hk : 1 ≤ k) : racahWeightFactor t (k + 1) *
    (2 * (k : ℝ) + t) = (2 * ((k : ℝ) + 1) + t) * ((k : ℝ) + t) * racahWeightFactor t k := by
  rcases k with _ | m; · omega
  rw [racahWeightFactor_of_one_le t (x := m + 2) (by omega), racahWeightFactor_of_one_le t
    (x := m + 1) (by omega), show m + 2 - 1 = m + 1 by rfl, Nat.add_sub_cancel,
    ascPochhammer_succ_eval]; push_cast; ring

private lemma ascPoch_two (z : ℝ) : (ascPochhammer ℝ 2).eval z = z * (z + 1) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
private lemma ascPoch_three (z : ℝ) : (ascPochhammer ℝ 3).eval z = z * (z + 1) * (z + 2) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, ascPochhammer_succ_eval, ascPoch_two]; norm_num
private lemma ascPoch_four (z : ℝ) : (ascPochhammer ℝ 4).eval z =
    z * (z + 1) * (z + 2) * (z + 3) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, ascPochhammer_succ_eval, ascPoch_three]; norm_num

/-! ### 1. Dual Hahn (`§4.3`, `main.tex:787–812`) -/
section DualHahn

/-- Dual Hahn birth rate `B(x) = (x + a)(x + a + b - 1)(N - x) / ((2x - 1 + a + b)(2x + a + b))`.
-/
noncomputable def dualHahnB (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ := ((x : ℝ) + a) *
  ((x : ℝ) + a + b - 1) * ((N : ℝ) - x) / ((2 * (x : ℝ) - 1 + a + b) * (2 * (x : ℝ) + a + b))
lemma dualHahnB_def (N : ℕ) (a b : ℝ) : dualHahnB N a b = fun x : ℕ ↦ ((x : ℝ) + a) *
    ((x : ℝ) + a + b - 1) * ((N : ℝ) - x) /
      ((2 * (x : ℝ) - 1 + a + b) * (2 * (x : ℝ) + a + b)) := by rfl
@[simp, grind =] lemma dualHahnB_apply (N : ℕ) (a b : ℝ) (x : ℕ) : dualHahnB N a b x =
    ((x : ℝ) + a) * ((x : ℝ) + a + b - 1) * ((N : ℝ) - x) /
      ((2 * (x : ℝ) - 1 + a + b) * (2 * (x : ℝ) + a + b)) := by rfl

/-- Dual Hahn death rate `D(x) = x(x+b-1)(x+a+b+N-1) / ((2x-2+a+b)(2x-1+a+b))`. -/
noncomputable def dualHahnD (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) + b - 1) *
  ((x : ℝ) + a + b + (N : ℝ) - 1) / ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b))
lemma dualHahnD_def (N : ℕ) (a b : ℝ) : dualHahnD N a b = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + b - 1) *
    ((x : ℝ) + a + b + (N : ℝ) - 1) /
      ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b)) := by rfl
@[simp, grind =] lemma dualHahnD_apply (N : ℕ) (a b : ℝ) (x : ℕ) : dualHahnD N a b x =
    (x : ℝ) * ((x : ℝ) + b - 1) * ((x : ℝ) + a + b + (N : ℝ) - 1) /
      ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b)) := by rfl
lemma dualHahnD_zero (N : ℕ) (a b : ℝ) : dualHahnD N a b 0 = 0 := by simp

private lemma dualHahnD_eq_ite (N : ℕ) (a b : ℝ) (x : ℕ) : dualHahnD N a b x = if x = 0 then
    (0 : ℝ) else (x : ℝ) * ((x : ℝ) + b - 1) * ((x : ℝ) + a + b + (N : ℝ) - 1) /
      ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b)) := by rcases x with _ | k <;> simp

/-- Dual Hahn linear energy spectrum `\mathcal E(n) = n`. -/
def dualHahnE (n : ℕ) : ℝ := (n : ℝ)
lemma dualHahnE_def : dualHahnE = fun n : ℕ ↦ (n : ℝ) := by rfl
@[simp, grind =] lemma dualHahnE_apply (n : ℕ) : dualHahnE n = (n : ℝ) := by rfl

/-- Dual Hahn quadratic sinusoidal coordinate `\eta(x) = x(x + a + b - 1)`. -/
def dualHahnEta (a b : ℝ) (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) + a + b - 1)
lemma dualHahnEta_def (a b : ℝ) :
    dualHahnEta a b = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + a + b - 1) := by rfl
@[simp, grind =] lemma dualHahnEta_apply (a b : ℝ) (x : ℕ) :
    dualHahnEta a b x = (x : ℝ) * ((x : ℝ) + a + b - 1) := by rfl

/-- Dual Hahn eigenpolynomial `\check P_n(x) = {}_3F_2(-n, x + a + b - 1, -x; a, -N; 1)`. -/
noncomputable def dualHahnP (N : ℕ) (a b : ℝ) (n x : ℕ) : ℝ := dualHahnHypergeom N a b n x
lemma dualHahnP_def (N : ℕ) (a b : ℝ) :
    dualHahnP N a b = fun n x ↦ dualHahnHypergeom N a b n x := by rfl
@[simp, grind =] lemma dualHahnP_apply (N : ℕ) (a b : ℝ) (n x : ℕ) :
    dualHahnP N a b n x = dualHahnHypergeom N a b n x := by rfl
lemma dualHahnP_zero_left (N : ℕ) (a b : ℝ) (x : ℕ) : dualHahnP N a b 0 x = 1 :=
  dualHahnHypergeom_zero_left N a b x
lemma dualHahnP_zero_right (N : ℕ) (a b : ℝ) (n : ℕ) : dualHahnP N a b n 0 = 1 :=
  dualHahnHypergeom_zero_right N a b n

/-- Dual Hahn normalization constant `d_n` matching `main.tex:805–807`. -/
noncomputable def dualHahnDNorm (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ := Real.sqrt (((N.choose n : ℝ) *
  (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (N - n)).eval b / (ascPochhammer ℝ N).eval b) *
  ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)))
lemma dualHahnDNorm_def (N : ℕ) (a b : ℝ) : dualHahnDNorm N a b = fun n ↦ Real.sqrt
    (((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (N - n)).eval b /
      (ascPochhammer ℝ N).eval b) * ((ascPochhammer ℝ N).eval b /
        (ascPochhammer ℝ N).eval (a + b))) := by rfl
@[simp, grind =] lemma dualHahnDNorm_apply (N : ℕ) (a b : ℝ) (n : ℕ) : dualHahnDNorm N a b n =
    Real.sqrt (((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ (N - n)).eval b / (ascPochhammer ℝ N).eval b) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b))) := by rfl

lemma dualHahnDNorm_pos {N n : ℕ} (hn : n ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < dualHahnDNorm N a b n := by
  rw [dualHahnDNorm_apply]; exact Real.sqrt_pos.mpr (mul_pos (div_pos (mul_pos (mul_pos
    (by exact_mod_cast Nat.choose_pos hn) (ascPochhammer_pos n a ha)) (ascPochhammer_pos (N - n)
    b hb)) (ascPochhammer_pos N b hb)) (div_pos (ascPochhammer_pos N b hb) (ascPochhammer_pos N
    (a + b) (add_pos ha hb))))

lemma dualHahnDNorm_sq {N n : ℕ} (hn : n ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (dualHahnDNorm N a b n) ^ 2 = ((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
        (ascPochhammer ℝ (N - n)).eval b / (ascPochhammer ℝ N).eval b) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)) := by
  have h := dualHahnDNorm_pos hn ha hb; rw [dualHahnDNorm_apply] at h ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp h).le

/-- Dual Hahn dual birth rate (Hahn birth rate) `\tilde B(n) = (n + a)(N - n)`. -/
def dualHahnDualB (N : ℕ) (a : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + a) * ((N : ℝ) - n)
lemma dualHahnDualB_def (N : ℕ) (a : ℝ) :
    dualHahnDualB N a = fun n : ℕ ↦ ((n : ℝ) + a) * ((N : ℝ) - n) := by rfl
@[simp, grind =] lemma dualHahnDualB_apply (N : ℕ) (a : ℝ) (n : ℕ) :
    dualHahnDualB N a n = ((n : ℝ) + a) * ((N : ℝ) - n) := by rfl

/-- Dual Hahn dual death rate (Hahn death rate) `\tilde D(n) = n (b + N - n)`. -/
def dualHahnDualD (N : ℕ) (b : ℝ) (n : ℕ) : ℝ := (n : ℝ) * (b + (N : ℝ) - n)
lemma dualHahnDualD_def (N : ℕ) (b : ℝ) :
    dualHahnDualD N b = fun n : ℕ ↦ (n : ℝ) * (b + (N : ℝ) - n) := by rfl
@[simp, grind =] lemma dualHahnDualD_apply (N : ℕ) (b : ℝ) (n : ℕ) :
    dualHahnDualD N b n = (n : ℝ) * (b + (N : ℝ) - n) := by rfl

/-- At `a + b = 1`, literal `B(0)` in `main.tex:791–792` evaluates to `0` (`0 / 0`), violating
`0 < B(0)` when `1 ≤ N`. -/
lemma dualHahnB_zero_eq_zero_of_add_eq_one (N : ℕ) {a b : ℝ} (hab : a + b = 1) :
    dualHahnB N a b 0 = 0 := by simp [hab]

private lemma dualHahn_denom_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1) (x : ℕ) :
    2 * (x : ℝ) - 1 + a + b ≠ 0 := by
  rcases x with _ | k; { exact fun h ↦ hab (by simp at h; linarith) }; push_cast; linarith

/-- Admissibility of the dual Hahn rates on `{0, ..., N}` under `a > 0, b > 0, a + b ≠ 1`. -/
theorem dualHahn_isFinContBDRates {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1) :
    IsFinContBDRates N (dualHahnB N a b) (dualHahnD N a b) := by
  refine isFinContBDRates_iff.mpr ⟨by simp, by simp, fun x hx ↦ ?_, fun x hx1 _ ↦ ?_⟩
  · rcases x with _ | k
    · have h0 : dualHahnB N a b 0 = a * (N : ℝ) / (a + b) := by
        rw [dualHahnB_apply]; simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero, zero_sub]
        rw [show -1 + a + b = a + b - 1 by ring]; field_simp [sub_ne_zero.mpr hab]
      rw [h0]; exact div_pos (mul_pos ha (by exact_mod_cast hx)) (add_pos ha hb)
    · have : (1 : ℝ) ≤ (k + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos k)
      have hkn : ((k + 1 : ℕ) : ℝ) < N := (by exact_mod_cast hx); rw [dualHahnB_apply]
      refine div_pos (mul_pos (mul_pos ?_ ?_) (sub_pos.mpr hkn)) (mul_pos ?_ ?_) <;> linarith
  · have : (1 : ℝ) ≤ x := (by exact_mod_cast hx1); rw [dualHahnD_apply]
    refine div_pos (mul_pos (mul_pos ?_ ?_) ?_) (mul_pos ?_ ?_) <;> linarith

private lemma dualHahnDual_isFinContBDRates {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFinContBDRates N (dualHahnDualB N a) (dualHahnDualD N b) := by
  refine isFinContBDRates_iff.mpr ⟨by simp, by simp, fun n hn ↦ ?_, fun n hn1 hnN ↦ ?_⟩
  · exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hn))
  · have : (n : ℝ) ≤ N := (by exact_mod_cast hnN)
    exact mul_pos (by exact_mod_cast hn1) (by linarith)

/-- Exact dual Hahn ground-state weight `\phi_0(x)^2` matching `main.tex:801–804`. -/
theorem dualHahn_finPhi0_sq {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    {x : ℕ} (hx : x ≤ N) : (finPhi0 (dualHahnB N a b) (dualHahnD N a b) x) ^ 2 =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a * (2 * (x : ℝ) + a + b - 1) *
          (ascPochhammer ℝ N).eval (a + b) /
        ((ascPochhammer ℝ x).eval b * (ascPochhammer ℝ (N + 1)).eval ((x : ℝ) + a + b - 1)) := by
  rw [(dualHahn_isFinContBDRates ha hb hab).finPhi0_sq hx]
  have hab1 : a + b - 1 ≠ 0 := sub_ne_zero.mpr hab
  have habN := (ascPochhammer_pos N (a + b) (add_pos ha hb)).ne'
  have h0 : (ascPochhammer ℝ (N + 1)).eval (a + b - 1) = (a + b - 1) *
      (ascPochhammer ℝ N).eval (a + b) := by simp [ascPochhammer_succ_left]
  induction x with
  | zero => simp [h0]; field_simp [hab1, habN]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hz : (k : ℝ) + a + b - 1 ≠ 0 := by
      rcases k with _ | m <;> [simpa using hab1; (push_cast; linarith)]
    have hP1 : (ascPochhammer ℝ (N + 1)).eval ((k : ℝ) + a + b - 1) ≠ 0 := by
      rcases k with _ | m <;> [simpa [h0] using mul_ne_zero hab1 habN;
        exact (ascPochhammer_pos (N + 1) _ (by push_cast; linarith)).ne']
    have hshift : (ascPochhammer ℝ (N + 1)).eval ((k : ℝ) + 1 + a + b - 1) =
        (ascPochhammer ℝ (N + 1)).eval ((k : ℝ) + a + b - 1) *
          ((k : ℝ) + 1 + a + b + (N : ℝ) - 1) / ((k : ℝ) + a + b - 1) :=
      eq_div_of_mul_eq hz (by rw [show (k : ℝ) + 1 + a + b - 1 = (k : ℝ) + a + b - 1 + 1 by ring,
        mul_comm _ ((k : ℝ) + a + b - 1), ascPochhammer_eval_succ]; push_cast; ring)
    rw [prod_range_succ, ih hk.le, dualHahnB_apply, dualHahnD_apply, Nat.cast_add, Nat.cast_one,
      eq_div_of_mul_eq (by positivity : (k : ℝ) + 1 ≠ 0) (nat_choose_succ_real N k hk), hshift]
    simp only [ascPochhammer_succ_eval]
    field_simp [(ascPochhammer_pos k b hb).ne', hP1, hz, dualHahn_denom_ne ha hb hab k,
      (by linarith : (k : ℝ) + 1 + b - 1 ≠ 0), (by linarith : 2 * ((k : ℝ) + 1) - 2 + a + b ≠ 0),
      (by linarith : (k : ℝ) + 1 + a + b + (N : ℝ) - 1 ≠ 0),
      (by linarith : 2 * ((k : ℝ) + 1) - 1 + a + b ≠ 0)]; ring

/-- Dual Hahn ground-state total mass `\sum_x \phi_0(x)^2 = (a + b)_N / (b)_N`. -/
theorem dualHahn_sum_finPhi0_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1) :
    (∑ x : Fin (N + 1), (finPhi0 (dualHahnB N a b) (dualHahnD N a b) x) ^ 2) =
      (ascPochhammer ℝ N).eval (a + b) / (ascPochhammer ℝ N).eval b := by
  rw [Fin.sum_univ_eq_sum_range fun x : ℕ ↦ (finPhi0 (dualHahnB N a b) (dualHahnD N a b) x) ^ 2,
    sum_congr rfl fun x hx ↦
      dualHahn_finPhi0_sq ha hb hab (Nat.lt_succ_iff.mp (mem_range.mp hx))]
  exact sum_dualHahn_weight (sub_ne_zero.mpr hab) (ascPochhammer_pos N b hb).ne'
    (ascPochhammer_pos (2 * N) (a + b) (add_pos ha hb)).ne'

/-- Dual Hahn stationary probability `\pi(x) = \phi_0(x)^2 d_0^2`. -/
theorem dualHahn_stationaryDist (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    (x : Fin (N + 1)) : finStationaryDist N (dualHahnB N a b) (dualHahnD N a b) x =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a * (2 * (x : ℝ) + a + b - 1) *
          (ascPochhammer ℝ N).eval b /
        ((ascPochhammer ℝ x).eval b * (ascPochhammer ℝ (N + 1)).eval ((x : ℝ) + a + b - 1)) := by
  rw [finStationaryDist_apply, dualHahn_finPhi0_sq ha hb hab (Nat.le_of_lt_succ x.isLt),
    dualHahn_sum_finPhi0_sq N ha hb hab]
  field_simp [(ascPochhammer_pos N b hb).ne', (ascPochhammer_pos N (a + b) (add_pos ha hb)).ne']

private lemma dualHahnDual_finPhi0_sq {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : n ≤ N) : (finPhi0 (dualHahnDualB N a) (dualHahnDualD N b) n) ^ 2 = (N.choose n : ℝ) *
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (N - n)).eval b /
        (ascPochhammer ℝ N).eval b := by
  rw [(dualHahnDual_isFinContBDRates (N := N) ha hb).finPhi0_sq hn]
  have hbN := (ascPochhammer_pos N b hb).ne'
  induction n with
  | zero => simp [hbN]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn; have hk1N : (k : ℝ) + 1 ≤ N := (by exact_mod_cast hn)
    have hPoch : (ascPochhammer ℝ (N - k)).eval b = (ascPochhammer ℝ (N - (k + 1))).eval b *
        (b + (N : ℝ) - ((k : ℝ) + 1)) := by
      conv_lhs => rw [show N - k = (N - (k + 1)) + 1 by omega, ascPochhammer_succ_eval]
      rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]; ring
    rw [prod_range_succ, ih hk.le, dualHahnDualB_apply, dualHahnDualD_apply, hPoch,
      ascPochhammer_succ_eval k a, eq_div_of_mul_eq (by positivity : (k : ℝ) + 1 ≠ 0)
      (nat_choose_succ_real N k hk), Nat.cast_add, Nat.cast_one]
    field_simp [hbN, (by linarith : b + (N : ℝ) - ((k : ℝ) + 1) ≠ 0)]; ring

/-- Complete finite BD eigensystem for the dual Hahn family (`a > 0, b > 0, a + b ≠ 1`). -/
theorem dualHahn_isFinBDEigensystem (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) : IsFinBDEigensystem N (dualHahnB N a b) (dualHahnD N a b)
      (dualHahnP N a b) dualHahnE (dualHahnDNorm N a b) := by
  refine finBD_exactSolvable_of_dualRates (η := dualHahnEta a b)
    (dualHahn_isFinContBDRates ha hb hab) (dualHahnDual_isFinContBDRates ha hb)
    (fun n _ ↦ dualHahnP_zero_right N a b n) (fun n hn x _ ↦ ?_) (fun n _ x hx ↦ ?_) (by simp)
    (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun n hn ↦ dualHahnDNorm_pos hn ha hb) ?_ ?_
  · simpa only [dualHahnB_apply, dualHahnD_eq_ite, dualHahnP_apply, dualHahnE_apply] using
      dualHahnHypergeom_diff_eq hn (ascPochhammer_pos n a ha).ne' x
        (dualHahn_denom_ne ha hb hab x) (by positivity)
        fun hx1 ↦ by have : (1 : ℝ) ≤ x := (by exact_mod_cast hx1); linarith
  · simpa only [dualHahnDualB_apply, dualHahnDualD_apply, dualHahnP_apply, dualHahnEta_apply] using
      dualHahnHypergeom_dual_diff_eq hx (ascPochhammer_pos x a ha).ne' n
  · rw [dualHahnDNorm_sq (Nat.zero_le N) ha hb, dualHahn_sum_finPhi0_sq N ha hb hab]
    simp [(ascPochhammer_pos N b hb).ne', (ascPochhammer_pos N (a + b) (add_pos ha hb)).ne']
  · intro n hn; rw [dualHahnDNorm_sq hn ha hb, dualHahnDNorm_sq (Nat.zero_le N) ha hb,
      dualHahnDual_finPhi0_sq ha hb hn]; simp [(ascPochhammer_pos N b hb).ne']

/-- Continuous-time dual Hahn IVP, transition kernel, and stationary relaxation. -/
theorem dualHahn_contBD_ivp_and_transition (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (p₀ : Fin (N + 1) → ℝ) : let B := dualHahnB N a b; let D := dualHahnD N a b
    let P := dualHahnP N a b; let E := dualHahnE; let d := dualHahnDNorm N a b
    finContBDSol N B D P E d p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀
      s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x, Tendsto
        (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
        HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y) (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧ ∀ x y, Tendsto
        (fun t ↦ finContBDTransition N B D P E d t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition (dualHahn_isFinBDEigensystem N ha hb hab) p₀

/-- Discrete-time dual Hahn `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem dualHahn_discreteBD_ivp_and_transition (N : ℕ) {a b t_S : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (dualHahnB N a b x + dualHahnD N a b x) < 1) (p₀ : Fin (N + 1) → ℝ) :
    let B := dualHahnB N a b; let D := dualHahnD N a b; let P := dualHahnP N a b
    let d := dualHahnDNorm N a b; let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * dualHahnE n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x *
      finPhiHat B D P d n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x *
        finPhiHat B D P d n x)) ∧ κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧ (∀ ℓ x y,
        (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ * ∑ n : Fin (N + 1),
          (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧ (IsFinProbDist p₀ →
        (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition (dualHahn_isFinBDEigensystem N ha hb hab) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the dual Hahn process. -/
theorem dualHahn_spectral_representations (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := dualHahnB N a b; let D := dualHahnD N a b; let P := dualHahnP N a b
    let d := dualHahnDNorm N a b; let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * dualHahnE n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), dualHahnE n * finPhiHat B D P d n x *
      finPhiHat B D P d n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P d 0 x *
      ∑ n : Fin (N + 1), dualHahnE n * finPhiHat B D P d n x * finPhiHat B D P d n y *
        (finPhiHat B D P d 0 y)⁻¹ ∧ finContBDMatrix N B D x y = -finStationaryDist N B D x *
      ∑ n : Fin (N + 1), dualHahnE n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧ L x y =
      finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), κ n * finPhiHat B D P d n x *
        finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧ L x y = finStationaryDist N B D x *
      ∑ n : Fin (N + 1), κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (dualHahn_isFinBDEigensystem N ha hb hab) t_S x y

/-- Concrete non-vacuity witness for §4.3 (`N = 2`, `a = 1 / 2`, `b = 3 / 2`). -/
theorem dualHahn_witness :
    IsFinBDEigensystem 2 (dualHahnB 2 (1 / 2) (3 / 2)) (dualHahnD 2 (1 / 2) (3 / 2))
      (dualHahnP 2 (1 / 2) (3 / 2)) dualHahnE (dualHahnDNorm 2 (1 / 2) (3 / 2)) ∧
      finStationaryDist 2 (dualHahnB 2 (1 / 2) (3 / 2)) (dualHahnD 2 (1 / 2) (3 / 2)) =
        ![5 / 8, 5 / 16, 1 / 16] ∧ ∑ n : Fin 3, (dualHahnDNorm 2 (1 / 2) (3 / 2) n) ^ 2 = 1 := by
  have hSys := dualHahn_isFinBDEigensystem 2 (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨hSys, ?_, hSys.sum_d_sq⟩
  ext x; rw [dualHahn_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num) x]
  fin_cases x <;> dsimp <;>
    norm_num [ascPoch_two, ascPoch_three, ascPochhammer_zero, ascPochhammer_one]

end DualHahn

/-! ### 2. Racah (`§4.4`, `main.tex:816–846`) -/
section Racah

/-- Racah dual parameter `\tilde d = a + b + c - d - 1` with `c = -N`. -/
def racahDTilde (N : ℕ) (a b d : ℝ) : ℝ := a + b + (-(N : ℝ)) - d - 1
lemma racahDTilde_def (N : ℕ) (a b d : ℝ) :
    racahDTilde N a b d = a + b + (-(N : ℝ)) - d - 1 := by rfl
@[simp, grind =] lemma racahDTilde_apply (N : ℕ) (a b d : ℝ) :
    racahDTilde N a b d = a + b + (-(N : ℝ)) - d - 1 := by rfl

/-- Racah birth rate `B(x) = -(x + a)(x + b)(x - N)(x + d) / ((2x + d)(2x + 1 + d))`. -/
noncomputable def racahB (N : ℕ) (a b d : ℝ) (x : ℕ) : ℝ := -(((x : ℝ) + a) * ((x : ℝ) + b) *
  ((x : ℝ) - N) * ((x : ℝ) + d)) / ((2 * (x : ℝ) + d) * (2 * (x : ℝ) + 1 + d))
lemma racahB_def (N : ℕ) (a b d : ℝ) : racahB N a b d = fun x : ℕ ↦ -(((x : ℝ) + a) *
    ((x : ℝ) + b) * ((x : ℝ) - N) * ((x : ℝ) + d)) /
      ((2 * (x : ℝ) + d) * (2 * (x : ℝ) + 1 + d)) := by rfl
@[simp, grind =] lemma racahB_apply (N : ℕ) (a b d : ℝ) (x : ℕ) : racahB N a b d x =
    -(((x : ℝ) + a) * ((x : ℝ) + b) * ((x : ℝ) - N) * ((x : ℝ) + d)) /
      ((2 * (x : ℝ) + d) * (2 * (x : ℝ) + 1 + d)) := by rfl

/-- Racah death rate `D(x) = -(x + d - a)(x + d - b)(x + d + N) x / ((2x - 1 + d)(2x + d))`. -/
noncomputable def racahD (N : ℕ) (a b d : ℝ) (x : ℕ) : ℝ := -(((x : ℝ) + d - a) *
  ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ)) / ((2 * (x : ℝ) - 1 + d) * (2 * (x : ℝ) + d))
lemma racahD_def (N : ℕ) (a b d : ℝ) : racahD N a b d = fun x : ℕ ↦ -(((x : ℝ) + d - a) *
    ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ)) /
      ((2 * (x : ℝ) - 1 + d) * (2 * (x : ℝ) + d)) := by rfl
@[simp, grind =] lemma racahD_apply (N : ℕ) (a b d : ℝ) (x : ℕ) : racahD N a b d x =
    -(((x : ℝ) + d - a) * ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ)) /
      ((2 * (x : ℝ) - 1 + d) * (2 * (x : ℝ) + d)) := by rfl
lemma racahD_zero (N : ℕ) (a b d : ℝ) : racahD N a b d 0 = 0 := by simp

private lemma racahD_eq_ite (N : ℕ) (a b d : ℝ) (x : ℕ) :
    racahD N a b d x = if x = 0 then (0 : ℝ) else -(((x : ℝ) + d - a) * ((x : ℝ) + d - b) *
      ((x : ℝ) + d - (-(N : ℝ))) * (x : ℝ)) / ((2 * (x : ℝ) - 1 + d) * (2 * (x : ℝ) + d)) := by
  rcases x with _ | k <;> [simp; (simp only [Nat.succ_ne_zero, ↓reduceIte, racahD_apply]; ring_nf)]

/-- Racah quadratic energy spectrum `\mathcal E(n) = n (n + \tilde d)`. -/
def racahE (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + racahDTilde N a b d)
lemma racahE_def (N : ℕ) (a b d : ℝ) :
    racahE N a b d = fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + racahDTilde N a b d) := by rfl
@[simp, grind =] lemma racahE_apply (N : ℕ) (a b d : ℝ) (n : ℕ) :
    racahE N a b d n = (n : ℝ) * ((n : ℝ) + racahDTilde N a b d) := by rfl

/-- Racah quadratic sinusoidal coordinate `\eta(x) = x(x + d)`. -/
def racahEta (d : ℝ) (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) + d)
lemma racahEta_def (d : ℝ) : racahEta d = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + d) := by rfl
@[simp, grind =] lemma racahEta_apply (d : ℝ) (x : ℕ) :
    racahEta d x = (x : ℝ) * ((x : ℝ) + d) := by rfl

/-- Racah eigenpolynomial `\check P_n(x) = {}_4F_3(-n, n + \tilde d, -x, x + d; a, b, -N; 1)`. -/
noncomputable def racahP (N : ℕ) (a b d : ℝ) (n x : ℕ) : ℝ :=
  terminating4F3One n ((n : ℝ) + racahDTilde N a b d) (-(x : ℝ)) ((x : ℝ) + d) a b (-(N : ℝ))
lemma racahP_def (N : ℕ) (a b d : ℝ) : racahP N a b d = fun n x : ℕ ↦ terminating4F3One n
    ((n : ℝ) + racahDTilde N a b d) (-(x : ℝ)) ((x : ℝ) + d) a b (-(N : ℝ)) := by rfl
@[simp, grind =] lemma racahP_apply (N : ℕ) (a b d : ℝ) (n x : ℕ) : racahP N a b d n x =
    terminating4F3One n ((n : ℝ) + racahDTilde N a b d) (-(x : ℝ)) ((x : ℝ) + d)
      a b (-(N : ℝ)) := by rfl
lemma racahP_zero_left (N : ℕ) (a b d : ℝ) (x : ℕ) : racahP N a b d 0 x = 1 :=
  terminating4F3One_zero _ _ _ _ _ _
lemma racahP_zero_right (N : ℕ) (a b d : ℝ) (n : ℕ) : racahP N a b d n 0 = 1 := by
  rw [racahP_apply, Nat.cast_zero, neg_zero, zero_add]
  exact terminating4F3One_zero_third n ((n : ℝ) + racahDTilde N a b d) d a b (-(N : ℝ))

/-- Ground-state normalization constant `d_0^2` in `main.tex:840`. -/
noncomputable def racahD0Sq (N : ℕ) (a b d : ℝ) : ℝ := ((-1 : ℝ) ^ N * (ascPochhammer ℝ N).eval
  (1 + d - a) * (ascPochhammer ℝ N).eval (1 + d - b) * (ascPochhammer ℝ N).eval (1 + d + N)) /
  ((ascPochhammer ℝ N).eval (racahDTilde N a b d + 1) * (ascPochhammer ℝ (2 * N)).eval (d + 1))
lemma racahD0Sq_def (N : ℕ) (a b d : ℝ) : racahD0Sq N a b d = ((-1 : ℝ) ^ N *
    (ascPochhammer ℝ N).eval (1 + d - a) * (ascPochhammer ℝ N).eval (1 + d - b) *
    (ascPochhammer ℝ N).eval (1 + d + N)) / ((ascPochhammer ℝ N).eval (racahDTilde N a b d + 1) *
      (ascPochhammer ℝ (2 * N)).eval (d + 1)) := by rfl
@[simp, grind =] lemma racahD0Sq_apply (N : ℕ) (a b d : ℝ) : racahD0Sq N a b d = ((-1 : ℝ) ^ N *
    (ascPochhammer ℝ N).eval (1 + d - a) * (ascPochhammer ℝ N).eval (1 + d - b) *
    (ascPochhammer ℝ N).eval (1 + d + N)) / ((ascPochhammer ℝ N).eval (racahDTilde N a b d + 1) *
      (ascPochhammer ℝ (2 * N)).eval (d + 1)) := by rfl

/-- Pole-free Racah normalization constant `d_n` valid for all `\tilde d > -1`. -/
noncomputable def racahDNorm (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ := Real.sqrt (((ascPochhammer ℝ n).eval
  a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval (-(N : ℝ)) * racahWeightFactor
  (racahDTilde N a b d) n / ((ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) *
  (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - b) * (ascPochhammer ℝ n).eval
  (1 + racahDTilde N a b d + N) * (ascPochhammer ℝ n).eval 1)) * racahD0Sq N a b d)
lemma racahDNorm_def (N : ℕ) (a b d : ℝ) : racahDNorm N a b d = fun n ↦ Real.sqrt
    (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval
      (-(N : ℝ)) * racahWeightFactor (racahDTilde N a b d) n / ((ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d - a) * (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - b) *
      (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d + N) * (ascPochhammer ℝ n).eval 1)) *
      racahD0Sq N a b d) := by rfl
@[simp, grind =] lemma racahDNorm_apply (N : ℕ) (a b d : ℝ) (n : ℕ) : racahDNorm N a b d n =
    Real.sqrt (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval
      (-(N : ℝ)) * racahWeightFactor (racahDTilde N a b d) n / ((ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d - a) * (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - b) *
      (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d + N) * (ascPochhammer ℝ n).eval 1)) *
      racahD0Sq N a b d) := by rfl

/-- Pole-free dual Racah birth rate `\tilde B(n)` (removes `\tilde d / \tilde d` at `n = 0`). -/
noncomputable def racahDualB (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ := if n = 0 then
    a * b * (N : ℝ) / (1 + racahDTilde N a b d) else -(((n : ℝ) + a) * ((n : ℝ) + b) *
      ((n : ℝ) - N) * ((n : ℝ) + racahDTilde N a b d)) / ((2 * (n : ℝ) + racahDTilde N a b d) *
        (2 * (n : ℝ) + 1 + racahDTilde N a b d))
lemma racahDualB_def (N : ℕ) (a b d : ℝ) : racahDualB N a b d = fun n : ℕ ↦ if n = 0 then
    a * b * (N : ℝ) / (1 + racahDTilde N a b d) else -(((n : ℝ) + a) * ((n : ℝ) + b) *
      ((n : ℝ) - N) * ((n : ℝ) + racahDTilde N a b d)) / ((2 * (n : ℝ) + racahDTilde N a b d) *
        (2 * (n : ℝ) + 1 + racahDTilde N a b d)) := by rfl
@[simp, grind =] lemma racahDualB_apply (N : ℕ) (a b d : ℝ) (n : ℕ) : racahDualB N a b d n =
    if n = 0 then a * b * (N : ℝ) / (1 + racahDTilde N a b d) else -(((n : ℝ) + a) *
      ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + racahDTilde N a b d)) /
        ((2 * (n : ℝ) + racahDTilde N a b d) * (2 * (n : ℝ) + 1 + racahDTilde N a b d)) := by rfl

/-- Dual Racah death rate `\tilde D(n)`. -/
noncomputable def racahDualD (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else
  -(((n : ℝ) + racahDTilde N a b d - a) * ((n : ℝ) + racahDTilde N a b d - b) *
    ((n : ℝ) + racahDTilde N a b d + N) * (n : ℝ)) / ((2 * (n : ℝ) - 1 + racahDTilde N a b d) *
      (2 * (n : ℝ) + racahDTilde N a b d))
lemma racahDualD_def (N : ℕ) (a b d : ℝ) : racahDualD N a b d = fun n : ℕ ↦ if n = 0 then 0 else
    -(((n : ℝ) + racahDTilde N a b d - a) * ((n : ℝ) + racahDTilde N a b d - b) *
      ((n : ℝ) + racahDTilde N a b d + N) * (n : ℝ)) / ((2 * (n : ℝ) - 1 + racahDTilde N a b d) *
        (2 * (n : ℝ) + racahDTilde N a b d)) := by rfl
@[simp, grind =] lemma racahDualD_apply (N : ℕ) (a b d : ℝ) (n : ℕ) : racahDualD N a b d n =
    if n = 0 then 0 else -(((n : ℝ) + racahDTilde N a b d - a) *
      ((n : ℝ) + racahDTilde N a b d - b) * ((n : ℝ) + racahDTilde N a b d + N) * (n : ℝ)) /
        ((2 * (n : ℝ) - 1 + racahDTilde N a b d) * (2 * (n : ℝ) + racahDTilde N a b d)) := by rfl

private lemma racahDTilde_gt_neg_one {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b) :
    -1 < racahDTilde N a b d := by rw [racahDTilde_apply]; linarith

private lemma racahWF_dtilde_pos {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (n : ℕ) : 0 < racahWeightFactor (racahDTilde N a b d) n := by
  have hdt := racahDTilde_gt_neg_one ha hb0; rcases n with _ | m; · simp
  · rw [racahWeightFactor_of_one_le _ (Nat.succ_pos m), Nat.succ_sub_one]
    exact mul_pos (by push_cast; linarith) (ascPochhammer_pos m _ (by linarith))

private lemma racahD0Sq_pos {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : 0 < racahD0Sq N a b d := by
  rw [racahD0Sq_apply]; have hdt := racahDTilde_gt_neg_one ha hb0
  have hda : 0 < (-1 : ℝ) ^ N * (ascPochhammer ℝ N).eval (1 + d - a) := ascPoch_neg_sign
    fun j hj ↦ by have : (j : ℝ) + 1 ≤ N := (by exact_mod_cast hj); linarith
  exact div_pos (mul_pos (mul_pos hda (ascPochhammer_pos N (1 + d - b) (by linarith)))
    (ascPochhammer_pos N (1 + d + N) (by positivity))) (mul_pos (ascPochhammer_pos N
      (racahDTilde N a b d + 1) (by linarith)) (ascPochhammer_pos (2 * N) (d + 1) (by linarith)))

private lemma racah_neg_div_pos {N n : ℕ} (hn : n ≤ N) {a b d : ℝ} (hbd : b < 1 + d) :
    0 < (ascPochhammer ℝ n).eval (-(N : ℝ)) /
      (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) := by
  have h1 := ascPoch_neg_sign (a := -(N : ℝ)) (k := n) fun j hj ↦ by
    have : (j : ℝ) < N := (by exact_mod_cast lt_of_lt_of_le hj hn); linarith
  have h2 := ascPoch_neg_sign (a := 1 + racahDTilde N a b d - a) (k := n) fun j hj ↦ by
    have : (j : ℝ) + 1 ≤ N := (by exact_mod_cast lt_of_lt_of_le hj hn)
    rw [racahDTilde_apply]; linarith
  simpa [mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))] using div_pos h1 h2

lemma racahDNorm_pos {N n : ℕ} (hn : n ≤ N) {a b d : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) : 0 < racahDNorm N a b d n := by
  rw [racahDNorm_apply]; have hdt := racahDTilde_gt_neg_one ha hb0
  have h1b := ascPochhammer_pos n (1 + racahDTilde N a b d - b) (by
    rw [racahDTilde_apply]; linarith)
  have h1N := ascPochhammer_pos n (1 + racahDTilde N a b d + N) (by linarith)
  have hfrac (a₁ a₂ b₁ b₂ c d e f : ℝ) : a₁ * a₂ * b₁ * c / (b₂ * d * e * f) =
      (b₁ / b₂) * (a₁ * a₂ * c / (d * e * f)) := by ring
  rw [hfrac]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (racah_neg_div_pos hn hbd) (div_pos (mul_pos
    (mul_pos (ascPochhammer_pos n a (by linarith)) (ascPochhammer_pos n b hb0))
    (racahWF_dtilde_pos ha hb0 n)) (mul_pos (mul_pos h1b h1N)
    (ascPochhammer_pos n 1 zero_lt_one)))) (racahD0Sq_pos ha hb0 hbd hd))

lemma racahDNorm_sq {N n : ℕ} (hn : n ≤ N) {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : (racahDNorm N a b d n) ^ 2 = ((ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval (-(N : ℝ)) * racahWeightFactor
      (racahDTilde N a b d) n / ((ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) *
      (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - b) * (ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d + N) * (ascPochhammer ℝ n).eval 1)) * racahD0Sq N a b d := by
  have h := racahDNorm_pos hn ha hb0 hbd hd; rw [racahDNorm_apply] at h ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp h).le

lemma racahDNorm_zero_sq (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : (racahDNorm N a b d 0) ^ 2 = racahD0Sq N a b d := by
  rw [racahDNorm_sq (Nat.zero_le N) ha hb0 hbd hd]; simp

/-- Agreement of `(racahDNorm N a b d n)^2` with the literal `main.tex:837–840` formula
whenever `racahDTilde N a b d ≠ 0`. -/
theorem racahDNorm_sq_eq {N n : ℕ} (hn : n ≤ N) {a b d : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) (hdt0 : racahDTilde N a b d ≠ 0) :
    (racahDNorm N a b d n) ^ 2 = ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (racahDTilde N a b d) /
      ((ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) * (ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d - b) * (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d -
      (-(N : ℝ))) * (ascPochhammer ℝ n).eval 1)) * ((2 * (n : ℝ) + racahDTilde N a b d) /
      racahDTilde N a b d) * racahD0Sq N a b d := by
  rw [racahDNorm_sq hn ha hb0 hbd hd, racahWeightFactor_eq_mul_div hdt0 n, sub_neg_eq_add]; ring

/-- At `racahDTilde N a b d = 0`, the literal `main.tex:837–840` expression evaluates to `0`
under totalized division (`0 / 0`), whereas `0 < (racahDNorm N a b d n)^2`. -/
lemma racahDNorm_literal_at_dtilde_zero {N n : ℕ} (hn : n ≤ N) {a b d : ℝ}
    (ha : (N : ℝ) + d < a) (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d)
    (hdt0 : racahDTilde N a b d = 0) : ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (racahDTilde N a b d) /
      ((ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) * (ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d - b) * (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d -
      (-(N : ℝ))) * (ascPochhammer ℝ n).eval 1)) * ((2 * (n : ℝ) + racahDTilde N a b d) /
      racahDTilde N a b d) * racahD0Sq N a b d = 0 ∧ 0 < (racahDNorm N a b d n) ^ 2 :=
  ⟨by rw [hdt0]; simp, sq_pos_of_pos (racahDNorm_pos hn ha hb0 hbd hd)⟩

/-- Admissibility of the Racah rates on `{0, ..., N}` (`a ≥ b` in `main.tex:828` is automatic for
`N ≥ 1` since `b < 1 + d ≤ N + d < a`, and unused for `N = 0`). -/
theorem racah_isFinContBDRates {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : IsFinContBDRates N (racahB N a b d) (racahD N a b d) := by
  refine isFinContBDRates_iff.mpr ⟨by simp, by simp, fun x hx ↦ ?_, fun x hx1 hxN ↦ ?_⟩
  · have hxN : (x : ℝ) < N := (by exact_mod_cast hx); rw [racahB_apply]
    refine div_pos ?_ (mul_pos (by positivity) (by positivity))
    nlinarith [mul_pos (by linarith : 0 < (x : ℝ) + a) (by positivity : 0 < (x : ℝ) + b),
      mul_neg_of_neg_of_pos (sub_neg.mpr hxN) (by positivity : 0 < (x : ℝ) + d)]
  · have : (1 : ℝ) ≤ x := (by exact_mod_cast hx1); have : (x : ℝ) ≤ N := (by exact_mod_cast hxN)
    rw [racahD_apply]; refine div_pos ?_ (mul_pos (by linarith) (by positivity))
    nlinarith [mul_neg_of_neg_of_pos (by linarith : (x : ℝ) + d - a < 0)
      (by linarith : 0 < (x : ℝ) + d - b), mul_pos (by positivity : 0 < (x : ℝ) + d + N)
      (by linarith : (0 : ℝ) < x)]

private lemma racahDual_isFinContBDRates {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) :
    IsFinContBDRates N (racahDualB N a b d) (racahDualD N a b d) := by
  have hdt := racahDTilde_gt_neg_one ha hb0; have hdt_def := racahDTilde_apply N a b d
  refine isFinContBDRates_iff.mpr ⟨by simp, by rcases N with _ | M <;> simp, fun n hn ↦ ?_,
    fun n hn1 hnN ↦ ?_⟩
  · rcases n with _ | m
    · rw [racahDualB_apply]; simp only [↓reduceIte]
      exact div_pos (mul_pos (mul_pos (by linarith) hb0) (by exact_mod_cast hn)) (by linarith)
    · have : (1 : ℝ) ≤ (m + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos m)
      have hmN : ((m + 1 : ℕ) : ℝ) < N := (by exact_mod_cast hn)
      simp only [racahDualB_apply, Nat.succ_ne_zero, ↓reduceIte]
      refine div_pos ?_ (mul_pos (by linarith) (by linarith))
      nlinarith [mul_pos (by linarith : 0 < ((m + 1 : ℕ) : ℝ) + a) (by positivity :
        0 < ((m + 1 : ℕ) : ℝ) + b), mul_neg_of_neg_of_pos (sub_neg.mpr hmN) (by linarith :
          0 < ((m + 1 : ℕ) : ℝ) + racahDTilde N a b d)]
  · have : (1 : ℝ) ≤ n := (by exact_mod_cast hn1); have : (n : ℝ) ≤ N := (by exact_mod_cast hnN)
    rw [racahDualD_apply, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    refine div_pos ?_ (mul_pos (by linarith) (by linarith))
    nlinarith [mul_neg_of_neg_of_pos (by linarith : (n : ℝ) + racahDTilde N a b d - a < 0)
      (by linarith : 0 < (n : ℝ) + racahDTilde N a b d - b), mul_pos (by linarith :
        0 < (n : ℝ) + racahDTilde N a b d + N) (by linarith : (0 : ℝ) < n)]

/-- Exact Racah ground-state weight `\phi_0(x)^2` matching `main.tex:834–835`. -/
theorem racah_finPhi0_sq {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (racahB N a b d) (racahD N a b d) x) ^ 2 = ((ascPochhammer ℝ x).eval a *
      (ascPochhammer ℝ x).eval b * (ascPochhammer ℝ x).eval (-(N : ℝ)) *
      (ascPochhammer ℝ x).eval d / ((ascPochhammer ℝ x).eval (1 + d - a) *
      (ascPochhammer ℝ x).eval (1 + d - b) * (ascPochhammer ℝ x).eval (1 + d + N) *
      (ascPochhammer ℝ x).eval 1)) * ((2 * (x : ℝ) + d) / d) := by
  rw [(racah_isFinContBDRates ha hb0 hbd hd).finPhi0_sq hx]
  induction x with
  | zero => simp [hd.ne']
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx; have hk1r : (k : ℝ) + 1 ≤ N := (by exact_mod_cast hx)
    have h1a : (ascPochhammer ℝ k).eval (1 + d - a) ≠ 0 := ascPoch_neg_ne fun j hj ↦ by
      have : (j : ℝ) + 1 ≤ N := (by exact_mod_cast lt_of_lt_of_le hj hk.le); linarith
    rw [prod_range_succ, ih hk.le, racahB_apply, racahD_apply]
    simp only [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]
    field_simp [hd.ne', h1a, (ascPochhammer_pos k (1 + d - b) (by linarith)).ne',
      (ascPochhammer_pos k (1 + d + N) (by positivity)).ne',
      (ascPochhammer_pos k (1 : ℝ) zero_lt_one).ne', (by linarith : 1 + d - a + (k : ℝ) ≠ 0),
      (by linarith : 1 + d - b + (k : ℝ) ≠ 0), (by linarith : 2 * ((k : ℝ) + 1) - 1 + d ≠ 0),
      (by linarith : (k : ℝ) + 1 + d - a ≠ 0), (by linarith : (k : ℝ) + 1 + d - b ≠ 0)]; ring

/-- Racah ground-state total mass `\sum_x \phi_0(x)^2 = (racahD0Sq N a b d)⁻¹`. -/
theorem racah_sum_finPhi0_sq (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : (∑ x : Fin (N + 1),
      (finPhi0 (racahB N a b d) (racahD N a b d) x) ^ 2) = (racahD0Sq N a b d)⁻¹ := by
  have hd2N := (ascPochhammer_pos (2 * N) (d + 1) (by linarith)).ne'
  have hda : (ascPochhammer ℝ N).eval (1 + d - a) ≠ 0 := ascPoch_neg_ne fun j hj ↦ by
    have : (j : ℝ) + 1 ≤ N := (by exact_mod_cast hj); linarith
  have hdb := (ascPochhammer_pos N (1 + d - b) (by linarith)).ne'
  have hdt_gt := racahDTilde_gt_neg_one ha hb0
  rw [Fin.sum_univ_eq_sum_range fun x : ℕ ↦ (finPhi0 (racahB N a b d) (racahD N a b d) x) ^ 2,
    sum_congr rfl fun x hx ↦ by
      rw [racah_finPhi0_sq ha hb0 hbd hd (Nat.lt_succ_iff.mp (mem_range.mp hx)),
        ascPochhammer_eval_one ℝ, mul_comm (_ * _ * _) (x.factorial : ℝ),
        ← mul_assoc (x.factorial : ℝ), ← mul_assoc (x.factorial : ℝ)]]
  rw [sum_racah_weight hd.ne' hd2N hda hdb, racahD0Sq_apply, show a + b - (N : ℝ) - d =
    racahDTilde N a b d + 1 by rw [racahDTilde_apply]; ring, inv_div]
  field_simp [hd2N, hda, hdb, (ascPochhammer_pos N (1 + d + N) (by positivity)).ne',
    (ascPochhammer_pos N (racahDTilde N a b d + 1) (by linarith)).ne']

/-- Racah stationary probability `\pi(x) = \phi_0(x)^2 d_0^2`. -/
theorem racah_stationaryDist (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) (x : Fin (N + 1)) :
    finStationaryDist N (racahB N a b d) (racahD N a b d) x =
      (finPhi0 (racahB N a b d) (racahD N a b d) x) ^ 2 * racahD0Sq N a b d := by
  rw [finStationaryDist_apply, racah_sum_finPhi0_sq N ha hb0 hbd hd, div_inv_eq_mul]

private lemma racahDual_finPhi0_sq {N : ℕ} {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) {n : ℕ} (hn : n ≤ N) :
    (finPhi0 (racahDualB N a b d) (racahDualD N a b d) n) ^ 2 = (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval (-(N : ℝ)) * racahWeightFactor
      (racahDTilde N a b d) n / ((ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - a) *
      (ascPochhammer ℝ n).eval (1 + racahDTilde N a b d - b) * (ascPochhammer ℝ n).eval
      (1 + racahDTilde N a b d + N) * (ascPochhammer ℝ n).eval 1) := by
  have hdt := racahDTilde_gt_neg_one ha hb0
  rw [(racahDual_isFinContBDRates ha hb0 hbd hd).finPhi0_sq hn]
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn; have hk1N : (k : ℝ) + 1 ≤ N := (by exact_mod_cast hn)
    have h1a' : 1 + racahDTilde N a b d - a + (k : ℝ) ≠ 0 := (by rw [racahDTilde_apply]; linarith)
    have h1b' : 1 + racahDTilde N a b d - b + (k : ℝ) ≠ 0 := (by rw [racahDTilde_apply]; linarith)
    have h1c' : 1 + racahDTilde N a b d + (N : ℝ) + (k : ℝ) ≠ 0 := (by linarith)
    rw [prod_range_succ, ih hk.le]; simp only [ascPochhammer_succ_eval]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 by rfl, racahWeightFactor_of_one_le (racahDTilde N a b d) le_rfl,
        Nat.sub_self, racahDualB_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        racahDualD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, ascPochhammer_zero, eval_one, mul_one,
        racahWeightFactor_zero, div_one, show (2 : ℝ) - 1 = 1 by norm_num] at h1a' h1b' h1c' ⊢
      have : 0 < 1 + racahDTilde N a b d := (by linarith)
      have : 0 < 2 + racahDTilde N a b d := (by linarith); field_simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1r : (1 : ℝ) ≤ k := (by exact_mod_cast hk1)
      have hwf := eq_div_of_mul_eq (by linarith : 2 * (k : ℝ) + racahDTilde N a b d ≠ 0)
        (racahWF_succ (racahDTilde N a b d) hk1)
      have hratio : racahDualB N a b d k / racahDualD N a b d (k + 1) = ((a + (k : ℝ)) *
          (b + (k : ℝ)) * (-(N : ℝ) + (k : ℝ)) * ((2 * ((k : ℝ) + 1) + racahDTilde N a b d) *
          ((k : ℝ) + racahDTilde N a b d) / (2 * (k : ℝ) + racahDTilde N a b d))) /
          ((1 + racahDTilde N a b d - a + (k : ℝ)) * (1 + racahDTilde N a b d - b + (k : ℝ)) *
          (1 + racahDTilde N a b d + (N : ℝ) + (k : ℝ)) * (1 + (k : ℝ))) := by
        rw [racahDualB_apply, racahDualD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.cast_add, Nat.cast_one]
        set dt := racahDTilde N a b d
        have hdt_def : dt = a + b + -(N : ℝ) - d - 1 := racahDTilde_apply N a b d
        field_simp [(by linarith : (k : ℝ) + 1 + dt - a ≠ 0),
          (by linarith : (k : ℝ) + 1 + dt - b ≠ 0), (by linarith : (k : ℝ) + 1 + dt + (N : ℝ) ≠ 0),
          (by linarith : 2 * (k : ℝ) + dt ≠ 0), (by linarith : (k : ℝ) * 2 + dt ≠ 0),
          (by linarith : (k : ℝ) * 2 + 1 + dt ≠ 0)]; ring
      rw [hratio, hwf]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Complete finite BD eigensystem for the Racah family (valid even when `\tilde d = 0` or
`-1 < \tilde d < 0`). -/
theorem racah_isFinBDEigensystem (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a) (hb0 : 0 < b)
    (hbd : b < 1 + d) (hd : 0 < d) : IsFinBDEigensystem N (racahB N a b d) (racahD N a b d)
      (racahP N a b d) (racahE N a b d) (racahDNorm N a b d) := by
  have hdt := racahDTilde_gt_neg_one ha hb0
  refine finBD_exactSolvable_of_dualRates (η := racahEta d)
    (racah_isFinContBDRates ha hb0 hbd hd) (racahDual_isFinContBDRates ha hb0 hbd hd)
    (fun n _ ↦ racahP_zero_right N a b d n) (fun n hn x _ ↦ ?_) (fun n hn x hx ↦ ?_) (by simp)
    (fun i _ j _ hij ↦ ?_) (fun n hn ↦ racahDNorm_pos hn ha hb0 hbd hd) ?_ ?_
  · simpa only [racahB_apply, racahD_eq_ite, racahP_apply, racahE_apply, sub_neg_eq_add,
      ← sub_eq_add_neg] using terminating4F3One_racah_diff_eq hn (c := -(N : ℝ))
      (dtilde := racahDTilde N a b d) rfl rfl (ascPochhammer_pos n a (by linarith)).ne'
      (ascPochhammer_pos n b hb0).ne' x (by positivity) (by positivity)
      fun hx1 ↦ by have : (1 : ℝ) ≤ x := (by exact_mod_cast hx1); linarith
  · rcases eq_or_ne n 0 with rfl | hn0
    · rcases eq_or_ne N 0 with rfl | hN0
      · obtain rfl : x = 0 := by omega
        simp [racahDualB_apply, racahDualD_apply, racahP_apply, racahEta_apply]
      · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        simp only [zero_add, racahDualB_apply, ↓reduceIte, racahDualD_apply, zero_mul, add_zero,
          racahP_apply, terminating4F3One_zero, Nat.cast_zero, Nat.cast_one, terminating4F3One_one,
          racahEta_apply]
        have : 0 < 1 + racahDTilde N a b d := (by linarith); have : 0 < a := (by linarith)
        field_simp; ring
    · have hn1 : (1 : ℝ) ≤ n := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
      simpa only [racahDualB_apply, racahDualD_apply, hn0, ↓reduceIte, racahP_apply,
        racahEta_apply, sub_neg_eq_add, ← sub_eq_add_neg] using
        terminating4F3One_racah_dual_diff_eq hx (c := -(N : ℝ)) (dtilde := racahDTilde N a b d) rfl
          rfl (ascPochhammer_pos x a (by linarith)).ne' (ascPochhammer_pos x b hb0).ne' n
          (by linarith) (by linarith) (fun _ ↦ by linarith)
  · by_contra hne
    rcases mul_eq_zero.mp (by simp only [racahE_apply] at hij; linear_combination hij :
        ((i : ℝ) - j) * ((i : ℝ) + j + racahDTilde N a b d) = 0) with h1 | h2
    · exact hne (Nat.cast_injective (sub_eq_zero.mp h1))
    · have : (1 : ℝ) ≤ (i : ℝ) + j := (by exact_mod_cast (by omega : 1 ≤ i + j)); linarith
  · rw [racahDNorm_zero_sq N ha hb0 hbd hd, racah_sum_finPhi0_sq N ha hb0 hbd hd]
    exact mul_inv_cancel₀ (racahD0Sq_pos ha hb0 hbd hd).ne'
  · intro n hn; rw [racahDNorm_sq hn ha hb0 hbd hd, racahDNorm_zero_sq N ha hb0 hbd hd,
      racahDual_finPhi0_sq ha hb0 hbd hd hn]

/-- Continuous-time Racah IVP, transition kernel, and stationary relaxation. -/
theorem racah_contBD_ivp_and_transition (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) (p₀ : Fin (N + 1) → ℝ) :
    let B := racahB N a b d; let D := racahD N a b d; let P := racahP N a b d
    let E := racahE N a b d; let dN := racahDNorm N a b d
    finContBDSol N B D P E dN p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E dN p₀
      s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E dN p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P dN p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x,
        Tendsto (fun t ↦ finContBDSol N B D P E dN p₀ t x) atTop (𝓝 (finStationaryDist N B D x)))
      ∧ (∀ x y, finContBDTransition N B D P E dN 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
        HasDerivAt (fun s ↦ finContBDTransition N B D P E dN s x y) (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P E dN t z y)) x) t) ∧ ∀ x y, Tendsto
        (fun t ↦ finContBDTransition N B D P E dN t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition (racah_isFinBDEigensystem N ha hb0 hbd hd) p₀

/-- Discrete-time Racah `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem racah_discreteBD_ivp_and_transition (N : ℕ) {a b d t_S : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (racahB N a b d x + racahD N a b d x) < 1) (p₀ : Fin (N + 1) → ℝ) :
    let B := racahB N a b d; let D := racahD N a b d; let P := racahP N a b d
    let E := racahE N a b d; let dN := racahDNorm N a b d
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P dN 0 x *
      finPhiHat B D P dN n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P dN 0 x *
        finPhiHat B D P dN n x)) ∧ κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P dN 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P dN p₀ n * (κ n) ^ ℓ * finPhiHat B D P dN n x) ∧ (∀ ℓ x y,
        (L ^ ℓ) x y = finPhiHat B D P dN 0 x * (finPhiHat B D P dN 0 y)⁻¹ * ∑ n : Fin (N + 1),
          (κ n) ^ ℓ * finPhiHat B D P dN n x * finPhiHat B D P dN n y) ∧ (IsFinProbDist p₀ →
        (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition (racah_isFinBDEigensystem N ha hb0 hbd hd) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the Racah process. -/
theorem racah_spectral_representations (N : ℕ) {a b d : ℝ} (ha : (N : ℝ) + d < a)
    (hb0 : 0 < b) (hbd : b < 1 + d) (hd : 0 < d) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := racahB N a b d; let D := racahD N a b d; let P := racahP N a b d
    let E := racahE N a b d; let dN := racahDNorm N a b d
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), E n * finPhiHat B D P dN n x *
      finPhiHat B D P dN n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P dN 0 x *
      ∑ n : Fin (N + 1), E n * finPhiHat B D P dN n x * finPhiHat B D P dN n y *
        (finPhiHat B D P dN 0 y)⁻¹ ∧ finContBDMatrix N B D x y = -finStationaryDist N B D x *
      ∑ n : Fin (N + 1), E n * ((dN n) ^ 2 / (dN 0) ^ 2) * P n x * P n y ∧ L x y =
      finPhiHat B D P dN 0 x * ∑ n : Fin (N + 1), κ n * finPhiHat B D P dN n x *
        finPhiHat B D P dN n y * (finPhiHat B D P dN 0 y)⁻¹ ∧ L x y = finStationaryDist N B D x *
      ∑ n : Fin (N + 1), κ n * ((dN n) ^ 2 / (dN 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (racah_isFinBDEigensystem N ha hb0 hbd hd) t_S x y

/-- Concrete non-vacuity witnesses for §4.4: `N = 2, d = 1, b = 3 / 2, a = 7 / 2` (`\tilde d = 1`)
and the `\tilde d = 0` pole-free witness `N = 2, d = 1, b = 1 / 2, a = 7 / 2`. -/
theorem racah_witness :
    IsFinBDEigensystem 2 (racahB 2 (7 / 2) (3 / 2) 1) (racahD 2 (7 / 2) (3 / 2) 1)
      (racahP 2 (7 / 2) (3 / 2) 1) (racahE 2 (7 / 2) (3 / 2) 1)
      (racahDNorm 2 (7 / 2) (3 / 2) 1) ∧ (racahDNorm 2 (7 / 2) (3 / 2) 1 0) ^ 2 = 1 / 64 ∧
      ∑ n : Fin 3, (racahDNorm 2 (7 / 2) (3 / 2) 1 n) ^ 2 = 1 ∧
      IsFinBDEigensystem 2 (racahB 2 (7 / 2) (1 / 2) 1) (racahD 2 (7 / 2) (1 / 2) 1)
        (racahP 2 (7 / 2) (1 / 2) 1) (racahE 2 (7 / 2) (1 / 2) 1)
        (racahDNorm 2 (7 / 2) (1 / 2) 1) ∧ racahDTilde 2 (7 / 2) (1 / 2) 1 = 0 := by
  have hSys := racah_isFinBDEigensystem 2 (a := 7 / 2) (b := 3 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hSys, ?_, hSys.sum_d_sq, racah_isFinBDEigensystem 2 (a := 7 / 2) (b := 1 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), by rw [racahDTilde_apply]; norm_num⟩
  rw [racahDNorm_zero_sq 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [racahD0Sq_apply, racahDTilde_apply, ascPochhammer_zero, ascPochhammer_one,
    ascPoch_two, ascPoch_three, ascPoch_four]

end Racah
end Papers.arxiv_2106_03284
