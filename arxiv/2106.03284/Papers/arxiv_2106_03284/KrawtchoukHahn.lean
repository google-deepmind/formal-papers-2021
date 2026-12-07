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
# Finite Exact-Solvable Birth-and-Death Processes: Krawtchouk and Hahn

Formalization under standard Lean axioms of Sections 4.1 (`\label{kra}`, `main.tex:732–758`) and
4.2 (`\label{hah}`, `main.tex:760–784`) of Ryu Sasaki, *Exactly solvable discrete time birth and
death processes*, `arXiv:2106.03284v1`:

1. **Krawtchouk / Ehrenfest (`§4.1`)**: rates `B(x) = p(N - x)`, `D(x) = (1 - p)x` (`0 < p < 1`),
   `\mathcal E(n) = n`, `\eta(x) = x`, `\check P_n(x) = {}_2F_1(-n, -x; -N; p^{-1})`, binomial
   stationary distribution, eigensystem, IVPs, spectral formulas, and `N = 3, p = 1 / 3` witness.
2. **Hahn (`§4.2`)**: rates `B(x) = (x + a)(N - x)`, `D(x) = x(b + N - x)` (`a, b > 0`),
   `\mathcal E(n) = n(n + a + b - 1)`, `\check P_n(x) = {}_3F_2(-n, n + a + b - 1, -x; a, -N; 1)`,
   pole-free `hahnDNorm`, complete eigensystem, IVPs, spectral formulas, and witnesses.

## Source correspondence and errata

`main.tex`, Section 4 (`\label{ex1}`, lines 717–784):
`\label{kra}` (`732–758`) → `krawtchouk*`; `\label{hah}` (`760–784`) → `hahn*`.
In `main.tex:776`, literal `d_n^2` contains `(2n + a + b - 1) / (n + a + b - 1)_{N+1}` inside
`d_n^2 / d_0^2`, which is `0 / 0 = 0` at `n = 0, a + b = 1` within `a, b > 0`. `hahnDNorm` removes
this pole via `Hypergeometric.racahWeightFactor (a + b - 1) n` and agrees with `main.tex:774–777`
whenever `a + b ≠ 1 ∨ 1 ≤ n` (`hahnDNorm_sq_eq`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset Polynomial
open scoped BigOperators Matrix Topology

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_add_eval_real (n m : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + m)).eval a =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ m).eval (a + (n : ℝ)) := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul (S := ℝ) n m)
  simpa [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] using h.symm

private lemma ascPochhammer_succ_left_eval_real (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
  simpa [add_comm 1 k, ascPochhammer_one, eval_X] using ascPochhammer_add_eval_real 1 k a

private lemma nat_choose_succ_real (N k : ℕ) (hk : k < N) :
    (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
  have h1 : (N.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
      ((N - (k + 1)).factorial : ℝ) = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h2 : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
  have hk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnk : ((N - k).factorial : ℝ) = ((N : ℝ) - k) * ((N - (k + 1)).factorial : ℝ) := by
    rw [show N - k = (N - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_sub hk, Nat.cast_succ]
    ring
  have hm : (k.factorial : ℝ) * ((N - (k + 1)).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - (k + 1)).factorial_ne_zero)
  rw [hk1] at h1; rw [hnk] at h2
  exact mul_right_cancel₀ hm (by linear_combination h1 - h2)

/-! ### 1. Krawtchouk (`§4.1`, `main.tex:732–758`) -/
section Krawtchouk

/-- Krawtchouk birth rate `B(x) = p (N - x)`. -/
def krawtchoukB (N : ℕ) (p : ℝ) (x : ℕ) : ℝ := p * ((N : ℝ) - x)

lemma krawtchoukB_def (N : ℕ) (p : ℝ) : krawtchoukB N p = fun x : ℕ ↦ p * ((N : ℝ) - x) := by rfl

@[simp, grind =]
lemma krawtchoukB_apply (N : ℕ) (p : ℝ) (x : ℕ) : krawtchoukB N p x = p * ((N : ℝ) - x) := by rfl

/-- Krawtchouk death rate `D(x) = (1 - p) x`. -/
def krawtchoukD (p : ℝ) (x : ℕ) : ℝ := (1 - p) * x

lemma krawtchoukD_def (p : ℝ) : krawtchoukD p = fun x : ℕ ↦ (1 - p) * x := by rfl

@[simp, grind =] lemma krawtchoukD_apply (p : ℝ) (x : ℕ) : krawtchoukD p x = (1 - p) * x := by rfl

/-- Krawtchouk linear energy spectrum `\mathcal E(n) = n`. -/
def krawtchoukE (n : ℕ) : ℝ := (n : ℝ)

lemma krawtchoukE_def : krawtchoukE = fun n : ℕ ↦ (n : ℝ) := by rfl

@[simp, grind =] lemma krawtchoukE_apply (n : ℕ) : krawtchoukE n = (n : ℝ) := by rfl

/-- Krawtchouk sinusoidal coordinate `\eta(x) = x`. -/
def krawtchoukEta (x : ℕ) : ℝ := (x : ℝ)

lemma krawtchoukEta_def : krawtchoukEta = fun x : ℕ ↦ (x : ℝ) := by rfl

@[simp, grind =] lemma krawtchoukEta_apply (x : ℕ) : krawtchoukEta x = (x : ℝ) := by rfl

/-- Krawtchouk eigenpolynomial `\check P_n(x) = {}_2F_1(-n, -x; -N; p^{-1})`. -/
noncomputable def krawtchoukP (N : ℕ) (p : ℝ) (n x : ℕ) : ℝ :=
  Hypergeometric.krawtchoukHypergeom N p n x

lemma krawtchoukP_def (N : ℕ) (p : ℝ) :
    krawtchoukP N p = fun n x ↦ Hypergeometric.krawtchoukHypergeom N p n x := by rfl

@[simp, grind =]
lemma krawtchoukP_apply (N : ℕ) (p : ℝ) (n x : ℕ) :
    krawtchoukP N p n x = Hypergeometric.krawtchoukHypergeom N p n x := by rfl

lemma krawtchoukP_zero_left (N : ℕ) (p : ℝ) (x : ℕ) : krawtchoukP N p 0 x = 1 :=
  Hypergeometric.krawtchoukHypergeom_zero_left N p x

lemma krawtchoukP_zero_right (N : ℕ) (p : ℝ) (n : ℕ) : krawtchoukP N p n 0 = 1 :=
  Hypergeometric.krawtchoukHypergeom_zero_right N p n

lemma krawtchoukP_symm (N : ℕ) (p : ℝ) (n x : ℕ) : krawtchoukP N p n x = krawtchoukP N p x n :=
  Hypergeometric.krawtchoukHypergeom_symm N p n x

/-- Krawtchouk normalization constant `d_n = \sqrt{\binom{N}{n} (p / (1 - p))^n (1 - p)^N}`. -/
noncomputable def krawtchoukDNorm (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N)

lemma krawtchoukDNorm_def (N : ℕ) (p : ℝ) :
    krawtchoukDNorm N p =
      fun n ↦ Real.sqrt ((N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N) := by rfl

@[simp, grind =]
lemma krawtchoukDNorm_apply (N : ℕ) (p : ℝ) (n : ℕ) :
    krawtchoukDNorm N p n =
      Real.sqrt ((N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N) := by rfl

lemma krawtchoukDNorm_pos {N n : ℕ} (hn : n ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < krawtchoukDNorm N p n := by
  rw [krawtchoukDNorm_apply]
  have hc : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos hc (pow_pos (div_pos hp0 (sub_pos.mpr hp1)) n))
    (pow_pos (sub_pos.mpr hp1) N))

lemma krawtchoukDNorm_sq {N n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (krawtchoukDNorm N p n) ^ 2 = (N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N := by
  rw [krawtchoukDNorm_apply]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (div_pos hp0 (sub_pos.mpr hp1)).le n)) (pow_pos (sub_pos.mpr hp1) N).le)

/-- Admissibility of the Krawtchouk rates on `{0, ..., N}` for `0 < p < 1`. -/
theorem krawtchouk_isFinContBDRates {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsFinContBDRates N (krawtchoukB N p) (krawtchoukD p) :=
  isFinContBDRates_iff.mpr ⟨by simp, by simp,
    fun x hx ↦ mul_pos hp0 (sub_pos.mpr (by exact_mod_cast hx)),
    fun x hx1 _ ↦ mul_pos (sub_pos.mpr hp1) (by exact_mod_cast hx1)⟩

/-- Exact Krawtchouk ground-state weight `\phi_0(x)^2 = \binom{N}{x} (p / (1 - p))^x`. -/
theorem krawtchouk_finPhi0_sq {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (krawtchoukB N p) (krawtchoukD p) x) ^ 2 =
      (N.choose x : ℝ) * (p / (1 - p)) ^ x := by
  have hBD := krawtchouk_isFinContBDRates (N := N) hp0 hp1
  rw [hBD.finPhi0_sq hx]
  induction x with
  | zero => simp
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hch : (N.choose (k + 1) : ℝ) = (N.choose k : ℝ) * ((N : ℝ) - k) / ((k : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) (nat_choose_succ_real N k hk)
    rw [prod_range_succ, ih hk.le, krawtchoukB_apply, krawtchoukD_apply, pow_succ, hch,
      Nat.cast_add, Nat.cast_one]
    field_simp [(sub_pos.mpr hp1).ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]

/-- Krawtchouk ground-state total mass `\sum_x \phi_0(x)^2 = (1 - p)^{-N}` via `add_pow`. -/
theorem krawtchouk_sum_finPhi0_sq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ x : Fin (N + 1), (finPhi0 (krawtchoukB N p) (krawtchoukD p) x) ^ 2) =
      ((1 - p) ^ N)⁻¹ := by
  have hsum : (∑ x : Fin (N + 1), (finPhi0 (krawtchoukB N p) (krawtchoukD p) x) ^ 2) =
      ∑ x ∈ range (N + 1), (N.choose x : ℝ) * (p / (1 - p)) ^ x := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun x _ ↦ krawtchouk_finPhi0_sq hp0 hp1 (Nat.le_of_lt_succ x.isLt)
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [hsum]
  have hbin : ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (p / (1 - p)) ^ m =
      (p / (1 - p) + 1) ^ N := by
    simpa [mul_comm, mul_assoc, one_pow] using (add_pow (p / (1 - p)) 1 N).symm
  rw [hbin, show p / (1 - p) + 1 = (1 - p)⁻¹ by field_simp [h1p]; ring, inv_pow]

/-- Krawtchouk stationary probability `\pi(x) = \binom{N}{x} p^x (1 - p)^{N - x}`. -/
theorem krawtchouk_stationaryDist (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : Fin (N + 1)) :
    finStationaryDist N (krawtchoukB N p) (krawtchoukD p) x =
      (N.choose x : ℝ) * p ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ)) := by
  have hxN : (x : ℕ) ≤ N := Nat.le_of_lt_succ x.isLt
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hpow : (1 - p) ^ N = (1 - p) ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' hxN]
  rw [finStationaryDist_apply, krawtchouk_finPhi0_sq hp0 hp1 hxN,
    krawtchouk_sum_finPhi0_sq N hp0 hp1, div_inv_eq_mul, hpow, div_pow]
  field_simp [pow_ne_zero (x : ℕ) h1p]

/-- Complete finite BD eigensystem for the Krawtchouk family (`0 < p < 1`). -/
theorem krawtchouk_isFinBDEigensystem (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsFinBDEigensystem N (krawtchoukB N p) (krawtchoukD p)
      (krawtchoukP N p) krawtchoukE (krawtchoukDNorm N p) := by
  have hBD := krawtchouk_isFinContBDRates (N := N) hp0 hp1
  refine finBD_exactSolvable_of_dualRates hBD hBD
    (fun n _ ↦ krawtchoukP_zero_right N p n)
    (fun n hn x _ ↦ by
      simpa [krawtchoukB_apply, krawtchoukD_apply, krawtchoukP_apply, krawtchoukE_apply] using
        Hypergeometric.krawtchoukHypergeom_diff_eq hn hp0.ne' x)
    (fun n _ x hx ↦ by
      simpa [krawtchoukB_apply, krawtchoukD_apply, krawtchoukP_apply] using
        Hypergeometric.krawtchoukHypergeom_dual_diff_eq hx hp0.ne' n)
    (by simp) (fun _ _ _ _ h ↦ Nat.cast_injective h)
    (fun n hn ↦ krawtchoukDNorm_pos hn hp0 hp1) ?_ ?_
  · rw [krawtchoukDNorm_sq hp0 hp1, krawtchouk_sum_finPhi0_sq N hp0 hp1]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact mul_inv_cancel₀ (pow_ne_zero N (sub_pos.mpr hp1).ne')
  · intro n hn
    rw [krawtchoukDNorm_sq hp0 hp1, krawtchoukDNorm_sq hp0 hp1, krawtchouk_finPhi0_sq hp0 hp1 hn]
    simp

/-- Continuous-time Krawtchouk / Ehrenfest IVP, transition kernel, and stationary relaxation. -/
theorem krawtchouk_contBD_ivp_and_transition (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := krawtchoukB N p; let D := krawtchoukD p; let P := krawtchoukP N p
    let d := krawtchoukDNorm N p
    finContBDSol N B D P krawtchoukE d p₀ 0 = p₀ ∧
      (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P krawtchoukE d p₀ s x)
        (((finContBDMatrix N B D).mulVec (finContBDSol N B D P krawtchoukE d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧
      (IsFinProbDist p₀ → ∀ x, Tendsto (fun t ↦ finContBDSol N B D P krawtchoukE d p₀ t x)
        atTop (𝓝 ((N.choose x : ℝ) * p ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ))))) ∧
      (∀ x y, finContBDTransition N B D P krawtchoukE d 0 x y = if x = y then 1 else 0) ∧
      (∀ t x y, HasDerivAt (fun s ↦ finContBDTransition N B D P krawtchoukE d s x y)
        (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P krawtchoukE d t z y)) x) t) ∧
      ∀ x y, Tendsto (fun t ↦ finContBDTransition N B D P krawtchoukE d t x y)
        atTop (𝓝 ((N.choose x : ℝ) * p ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ)))) := by
  simpa only [krawtchouk_stationaryDist N hp0 hp1] using
    finContBD_ivp_and_transition (krawtchouk_isFinBDEigensystem N hp0 hp1) p₀

/-- Discrete-time Krawtchouk `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem krawtchouk_discreteBD_ivp_and_transition (N : ℕ) {p t_S : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht : 0 < t_S) (hbdd : ∀ x ≤ N, t_S * (krawtchoukB N p x + krawtchoukD p x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := krawtchoukB N p; let D := krawtchoukD p; let P := krawtchoukP N p
    let d := krawtchoukDNorm N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * krawtchoukE n
    (∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧
      (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
        ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x) atTop
          (𝓝 ((N.choose x : ℝ) * p ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ))))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 ((N.choose x : ℝ) * p ^ (x : ℕ) * (1 - p) ^ (N - (x : ℕ)))) := by
  simpa only [krawtchouk_stationaryDist N hp0 hp1] using
    finDiscreteBD_ivp_and_transition (krawtchouk_isFinBDEigensystem N hp0 hp1) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the Krawtchouk process. -/
theorem krawtchouk_spectral_representations (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := krawtchoukB N p; let D := krawtchoukD p; let P := krawtchoukP N p
    let d := krawtchoukDNorm N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * krawtchoukE n
    finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), krawtchoukE n * finPhiHat B D P d n x * finPhiHat B D P d n y ∧
    finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      krawtchoukE n * finPhiHat B D P d n x * finPhiHat B D P d n y *
        (finPhiHat B D P d 0 y)⁻¹ ∧
    finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1),
      krawtchoukE n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧
    L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    L x y = finStationaryDist N B D x * ∑ n : Fin (N + 1),
      κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (krawtchouk_isFinBDEigensystem N hp0 hp1) t_S x y

/-- Concrete non-vacuity witness for §4.1 (`N = 3`, `p = 1 / 3`, `t_S = 1 / 3`). -/
theorem krawtchouk_witness :
    IsFinBDEigensystem 3 (krawtchoukB 3 (1 / 3)) (krawtchoukD (1 / 3))
      (krawtchoukP 3 (1 / 3)) krawtchoukE (krawtchoukDNorm 3 (1 / 3)) ∧
      finStationaryDist 3 (krawtchoukB 3 (1 / 3)) (krawtchoukD (1 / 3)) =
        ![8 / 27, 12 / 27, 6 / 27, 1 / 27] ∧
      ∑ n : Fin 4, (krawtchoukDNorm 3 (1 / 3) n) ^ 2 = 1 ∧
      ∀ p₀ : Fin 4 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 4,
        Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 3
          (fun z ↦ (1 / 3 : ℝ) * krawtchoukB 3 (1 / 3) z)
          (fun z ↦ (1 / 3 : ℝ) * krawtchoukD (1 / 3) z) ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (![8 / 27, 12 / 27, 6 / 27, 1 / 27] x)) := by
  have hSys := krawtchouk_isFinBDEigensystem 3 (p := 1 / 3) (by norm_num) (by norm_num)
  have hstat : finStationaryDist 3 (krawtchoukB 3 (1 / 3)) (krawtchoukD (1 / 3)) =
      ![8 / 27, 12 / 27, 6 / 27, 1 / 27] := by
    ext x; rw [krawtchouk_stationaryDist 3 (by norm_num) (by norm_num) x]
    fin_cases x <;> norm_num
  have hbdd : ∀ x ≤ 3, (1 / 3 : ℝ) * (krawtchoukB 3 (1 / 3) x + krawtchoukD (1 / 3) x) < 1 := by
    intro x hx; interval_cases x <;> norm_num [krawtchoukB_apply, krawtchoukD_apply]
  refine ⟨hSys, hstat, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩
  rw [← hstat]
  exact ((finDiscreteBD_ivp_and_transition hSys (by norm_num) hbdd p₀).2.2.2.2.2.1 hp₀).2 x

end Krawtchouk

/-! ### 2. Hahn (`§4.2`, `main.tex:760–784`) -/
section Hahn

/-- Hahn birth rate `B(x) = (x + a)(N - x)`. -/
def hahnB (N : ℕ) (a : ℝ) (x : ℕ) : ℝ := ((x : ℝ) + a) * ((N : ℝ) - x)

lemma hahnB_def (N : ℕ) (a : ℝ) : hahnB N a = fun x : ℕ ↦ ((x : ℝ) + a) * ((N : ℝ) - x) := by rfl

@[simp, grind =]
lemma hahnB_apply (N : ℕ) (a : ℝ) (x : ℕ) : hahnB N a x = ((x : ℝ) + a) * ((N : ℝ) - x) := by rfl

/-- Hahn death rate `D(x) = x (b + N - x)`. -/
def hahnD (N : ℕ) (b : ℝ) (x : ℕ) : ℝ := (x : ℝ) * (b + (N : ℝ) - x)

lemma hahnD_def (N : ℕ) (b : ℝ) : hahnD N b = fun x : ℕ ↦ (x : ℝ) * (b + (N : ℝ) - x) := by rfl

@[simp, grind =]
lemma hahnD_apply (N : ℕ) (b : ℝ) (x : ℕ) : hahnD N b x = (x : ℝ) * (b + (N : ℝ) - x) := by rfl

/-- Hahn quadratic energy spectrum `\mathcal E(n) = n (n + a + b - 1)`. -/
def hahnE (a b : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + a + b - 1)

lemma hahnE_def (a b : ℝ) : hahnE a b = fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + a + b - 1) := by rfl

@[simp, grind =]
lemma hahnE_apply (a b : ℝ) (n : ℕ) : hahnE a b n = (n : ℝ) * ((n : ℝ) + a + b - 1) := by rfl

/-- Hahn sinusoidal coordinate `\eta(x) = x`. -/
def hahnEta (x : ℕ) : ℝ := (x : ℝ)

lemma hahnEta_def : hahnEta = fun x : ℕ ↦ (x : ℝ) := by rfl

@[simp, grind =] lemma hahnEta_apply (x : ℕ) : hahnEta x = (x : ℝ) := by rfl

/-- Hahn eigenpolynomial `\check P_n(x) = {}_3F_2(-n, n + a + b - 1, -x; a, -N; 1)`. -/
noncomputable def hahnP (N : ℕ) (a b : ℝ) (n x : ℕ) : ℝ :=
  Hypergeometric.hahnHypergeom N a b n x

lemma hahnP_def (N : ℕ) (a b : ℝ) :
    hahnP N a b = fun n x ↦ Hypergeometric.hahnHypergeom N a b n x := by rfl

@[simp, grind =]
lemma hahnP_apply (N : ℕ) (a b : ℝ) (n x : ℕ) :
    hahnP N a b n x = Hypergeometric.hahnHypergeom N a b n x := by rfl

lemma hahnP_zero_left (N : ℕ) (a b : ℝ) (x : ℕ) : hahnP N a b 0 x = 1 :=
  Hypergeometric.hahnHypergeom_zero_left N a b x

lemma hahnP_zero_right (N : ℕ) (a b : ℝ) (n : ℕ) : hahnP N a b n 0 = 1 :=
  Hypergeometric.hahnHypergeom_zero_right N a b n

/-- Pole-free dual Hahn birth rate used as the dual BD rate for Hahn (removes the removable
`(a + b - 1) / (a + b - 1)` factor at `n = 0`). -/
noncomputable def hahnDualB (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then a * (N : ℝ) / (a + b) else ((n : ℝ) + a) * ((n : ℝ) + a + b - 1) *
    ((N : ℝ) - n) / ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b))

lemma hahnDualB_def (N : ℕ) (a b : ℝ) :
    hahnDualB N a b = fun n : ℕ ↦ if n = 0 then a * (N : ℝ) / (a + b) else ((n : ℝ) + a) *
      ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
        ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b)) := by rfl

@[simp, grind =]
lemma hahnDualB_apply (N : ℕ) (a b : ℝ) (n : ℕ) :
    hahnDualB N a b n = if n = 0 then a * (N : ℝ) / (a + b) else ((n : ℝ) + a) *
      ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
        ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b)) := by rfl

/-- Dual Hahn death rate used as the dual BD rate for Hahn. -/
noncomputable def hahnDualD (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) * ((n : ℝ) + b - 1) * ((n : ℝ) + a + b + (N : ℝ) - 1) /
    ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b))

lemma hahnDualD_def (N : ℕ) (a b : ℝ) :
    hahnDualD N a b = fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * ((n : ℝ) + b - 1) *
      ((n : ℝ) + a + b + (N : ℝ) - 1) /
        ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b)) := by rfl

@[simp, grind =]
lemma hahnDualD_apply (N : ℕ) (a b : ℝ) (n : ℕ) :
    hahnDualD N a b n = if n = 0 then 0 else (n : ℝ) * ((n : ℝ) + b - 1) *
      ((n : ℝ) + a + b + (N : ℝ) - 1) /
        ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b)) := by rfl

/-- Pole-free Hahn normalization constant `d_n` valid for all `a > 0, b > 0` (`a + b = 1` incl.).
-/
noncomputable def hahnDNorm (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
    Hypergeometric.racahWeightFactor (a + b - 1) n / ((ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval ((N : ℝ) + a + b))) *
    ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)))

lemma hahnDNorm_def (N : ℕ) (a b : ℝ) :
    hahnDNorm N a b = fun n ↦ Real.sqrt (((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
      Hypergeometric.racahWeightFactor (a + b - 1) n / ((ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval ((N : ℝ) + a + b))) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b))) := by rfl

@[simp, grind =]
lemma hahnDNorm_apply (N : ℕ) (a b : ℝ) (n : ℕ) :
    hahnDNorm N a b n = Real.sqrt (((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
      Hypergeometric.racahWeightFactor (a + b - 1) n / ((ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval ((N : ℝ) + a + b))) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b))) := by rfl

private lemma racahWeightFactor_hahn_pos {a b : ℝ} (hab : 0 < a + b) (n : ℕ) :
    0 < Hypergeometric.racahWeightFactor (a + b - 1) n := by
  rcases n with _ | m
  · simp
  · rw [Hypergeometric.racahWeightFactor_of_one_le _ (Nat.succ_pos m), Nat.succ_sub_one,
      show a + b - 1 + 1 = a + b by ring]
    have h2 : 0 < 2 * ((m.succ : ℕ) : ℝ) + (a + b - 1) := by push_cast; linarith
    exact mul_pos h2 (ascPochhammer_pos_of_pos hab m)

lemma hahnDNorm_pos {N n : ℕ} (hn : n ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < hahnDNorm N a b n := by
  rw [hahnDNorm_apply]
  have hab : 0 < a + b := add_pos ha hb
  have hc : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (mul_pos (mul_pos hc (ascPochhammer_pos_of_pos ha n))
    (racahWeightFactor_hahn_pos hab n)) (mul_pos (ascPochhammer_pos_of_pos hb n)
      (ascPochhammer_pos_of_pos (by linarith) n)))
    (div_pos (ascPochhammer_pos_of_pos hb N) (ascPochhammer_pos_of_pos hab N)))

lemma hahnDNorm_sq {N n : ℕ} (hn : n ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (hahnDNorm N a b n) ^ 2 =
      ((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
          Hypergeometric.racahWeightFactor (a + b - 1) n /
            ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval ((N : ℝ) + a + b))) *
        ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)) := by
  have hpos := hahnDNorm_pos hn ha hb
  rw [hahnDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

lemma hahnDNorm_zero_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (hahnDNorm N a b 0) ^ 2 =
      (ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b) := by
  rw [hahnDNorm_sq (Nat.zero_le N) ha hb]; simp

/-- Agreement of `(hahnDNorm N a b n)^2` with the literal formula in `main.tex:774–777`
whenever `a + b ≠ 1` or `1 ≤ n`. -/
theorem hahnDNorm_sq_eq {N n : ℕ} (hn : n ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpole : a + b ≠ 1 ∨ 1 ≤ n) :
    (hahnDNorm N a b n) ^ 2 =
      ((N.choose n : ℝ) * (ascPochhammer ℝ n).eval a * (2 * (n : ℝ) + a + b - 1) *
          (ascPochhammer ℝ N).eval (a + b) /
            ((ascPochhammer ℝ n).eval b *
              (ascPochhammer ℝ (N + 1)).eval ((n : ℝ) + a + b - 1))) *
        ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)) := by
  rw [hahnDNorm_sq hn ha hb]
  have hab : 0 < a + b := add_pos ha hb
  have hbn := (ascPochhammer_pos_of_pos hb n).ne'
  have habN := (ascPochhammer_pos_of_pos hab N).ne'
  have habNn := (ascPochhammer_pos_of_pos (show 0 < (N : ℝ) + a + b by linarith) n).ne'
  rcases eq_or_ne n 0 with rfl | hn0
  · have hne1 : a + b - 1 ≠ 0 := sub_ne_zero.mpr (hpole.resolve_right (by omega))
    have h0 : (ascPochhammer ℝ (N + 1)).eval (a + b - 1) =
        (a + b - 1) * (ascPochhammer ℝ N).eval (a + b) := by
      simpa [sub_add_cancel] using ascPochhammer_succ_left_eval_real N (a + b - 1)
    simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, mul_one,
      Hypergeometric.racahWeightFactor_zero, Nat.cast_zero, div_one, one_mul, mul_zero, zero_add]
    rw [h0]; field_simp [hne1, habN]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have htop : (ascPochhammer ℝ N).eval (a + b) = (ascPochhammer ℝ (n - 1)).eval (a + b) *
        (ascPochhammer ℝ (N + 1 - n)).eval ((n : ℝ) + a + b - 1) := by
      have h := ascPochhammer_add_eval_real (n - 1) (N + 1 - n) (a + b)
      rwa [show n - 1 + (N + 1 - n) = N by omega,
        show a + b + ((n - 1 : ℕ) : ℝ) = (n : ℝ) + a + b - 1 by
          rw [Nat.cast_sub hn1]; ring] at h
    have hbot : (ascPochhammer ℝ (N + 1)).eval ((n : ℝ) + a + b - 1) =
        (ascPochhammer ℝ (N + 1 - n)).eval ((n : ℝ) + a + b - 1) *
          (ascPochhammer ℝ n).eval ((N : ℝ) + a + b) := by
      have h := ascPochhammer_add_eval_real (N + 1 - n) n ((n : ℝ) + a + b - 1)
      rwa [show N + 1 - n + n = N + 1 by omega,
        show (n : ℝ) + a + b - 1 + ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + a + b by
          rw [Nat.cast_sub (by omega : n ≤ N + 1)]; push_cast; ring] at h
    rw [Hypergeometric.racahWeightFactor_of_one_le _ hn1,
      show a + b - 1 + 1 = a + b by ring, htop, hbot,
      show 2 * (n : ℝ) + (a + b - 1) = 2 * (n : ℝ) + a + b - 1 by ring]
    field_simp [hbn, habNn, (ascPochhammer_pos_of_pos hab (n - 1)).ne',
      (ascPochhammer_pos_of_pos (show 0 < (n : ℝ) + a + b - 1 by linarith) (N + 1 - n)).ne']

/-- At `n = 0` and `a + b = 1`, the literal `main.tex:774–777` expression evaluates to `0` under
totalized division (`0 / 0`), whereas `(hahnDNorm N a b 0)^2` equals `(b)_N / (a + b)_N > 0`. -/
lemma hahnDNorm_literal_at_add_eq_one (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    ((N.choose 0 : ℝ) * (ascPochhammer ℝ 0).eval a * (2 * (0 : ℝ) + a + b - 1) *
        (ascPochhammer ℝ N).eval (a + b) /
          ((ascPochhammer ℝ 0).eval b *
            (ascPochhammer ℝ (N + 1)).eval ((0 : ℝ) + a + b - 1))) *
      ((ascPochhammer ℝ N).eval b / (ascPochhammer ℝ N).eval (a + b)) = 0 ∧
    0 < (hahnDNorm N a b 0) ^ 2 :=
  ⟨by simp [hab], sq_pos_of_pos (hahnDNorm_pos (Nat.zero_le N) ha hb)⟩

/-- Admissibility of the Hahn rates on `{0, ..., N}` for `a > 0, b > 0`. -/
theorem hahn_isFinContBDRates {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFinContBDRates N (hahnB N a) (hahnD N b) := by
  refine isFinContBDRates_iff.mpr ⟨by simp, by simp, fun x hx ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hx))
  · have hx' : (0 : ℝ) < x := by exact_mod_cast hx1
    have hxN : (x : ℝ) ≤ N := by exact_mod_cast hx2
    exact mul_pos hx' (by linarith)

/-- Admissibility of the pole-free dual Hahn rates `(hahnDualB, hahnDualD)` for `a, b > 0`. -/
theorem hahnDual_isFinContBDRates {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFinContBDRates N (hahnDualB N a b) (hahnDualD N a b) := by
  refine isFinContBDRates_iff.mpr ⟨by simp, ?_, fun n hn ↦ ?_, fun n hn1 _ ↦ ?_⟩
  · rcases N with _ | M <;> simp
  · rcases n with _ | m
    · exact div_pos (mul_pos ha (by exact_mod_cast hn)) (add_pos ha hb)
    · have hm1 : (1 : ℝ) ≤ (m.succ : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hmn : ((m.succ : ℕ) : ℝ) < N := by exact_mod_cast hn
      rw [hahnDualB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      refine div_pos (mul_pos (mul_pos ?_ ?_) (sub_pos.mpr hmn)) (mul_pos ?_ ?_) <;> linarith
  · have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hahnDualD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hn1))]
    refine div_pos (mul_pos (mul_pos ?_ ?_) ?_) (mul_pos ?_ ?_) <;> linarith

/-- Exact Hahn ground-state weight `\phi_0(x)^2 = \binom{N}{x} (a)_x (b)_{N - x} / (b)_N`. -/
theorem hahn_finPhi0_sq {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (hahnB N a) (hahnD N b) x) ^ 2 =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
        (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval b := by
  have hBD := hahn_isFinContBDRates (N := N) ha hb
  rw [hBD.finPhi0_sq hx]
  induction x with
  | zero => simp [(ascPochhammer_pos_of_pos hb N).ne']
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hch : (N.choose (k + 1) : ℝ) = (N.choose k : ℝ) * ((N : ℝ) - k) / ((k : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) (nat_choose_succ_real N k hk)
    have hPoch : (ascPochhammer ℝ (N - k)).eval b =
        (ascPochhammer ℝ (N - (k + 1))).eval b * (b + (N : ℝ) - ((k : ℝ) + 1)) := by
      conv_lhs => rw [show N - k = (N - (k + 1)) + 1 by omega, ascPochhammer_succ_eval]
      rw [Nat.cast_sub hx, Nat.cast_add, Nat.cast_one]; ring
    have hk1r : (k : ℝ) + 1 ≤ N := by exact_mod_cast hx
    rw [prod_range_succ, ih hk.le, hahnB_apply, hahnD_apply, ascPochhammer_succ_eval k a,
      hPoch, hch, Nat.cast_add, Nat.cast_one]
    field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity), (ascPochhammer_pos_of_pos hb N).ne',
      (show b + (N : ℝ) - ((k : ℝ) + 1) ≠ 0 by linarith)]
    ring

/-- Hahn ground-state total mass `\sum_x \phi_0(x)^2 = (a + b)_N / (b)_N`. -/
theorem hahn_sum_finPhi0_sq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∑ x : Fin (N + 1), (finPhi0 (hahnB N a) (hahnD N b) x) ^ 2) =
      (ascPochhammer ℝ N).eval (a + b) / (ascPochhammer ℝ N).eval b := by
  have hsum : (∑ x : Fin (N + 1), (finPhi0 (hahnB N a) (hahnD N b) x) ^ 2) =
      ∑ x ∈ range (N + 1), (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
        (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval b := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun x _ ↦ hahn_finPhi0_sq ha hb (Nat.le_of_lt_succ x.isLt)
  rw [hsum]
  exact Hypergeometric.sum_hahn_weight N a (ascPochhammer_pos_of_pos hb N).ne'

/-- Hahn stationary probability `\pi(x) = \binom{N}{x} (a)_x (b)_{N - x} / (a + b)_N`. -/
theorem hahn_stationaryDist (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin (N + 1)) :
    finStationaryDist N (hahnB N a) (hahnD N b) x =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
        (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval (a + b) := by
  rw [finStationaryDist_apply, hahn_finPhi0_sq ha hb (Nat.le_of_lt_succ x.isLt),
    hahn_sum_finPhi0_sq N ha hb]
  field_simp [(ascPochhammer_pos_of_pos hb N).ne',
    (ascPochhammer_pos_of_pos (add_pos ha hb) N).ne']

private lemma racahWeightFactor_succ_of_one_le (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Hypergeometric.racahWeightFactor t (k + 1) * (2 * (k : ℝ) + t) =
      (2 * ((k + 1 : ℕ) : ℝ) + t) * ((k : ℝ) + t) * Hypergeometric.racahWeightFactor t k := by
  have hpoch : (ascPochhammer ℝ k).eval (t + 1) =
      (ascPochhammer ℝ (k - 1)).eval (t + 1) * (t + (k : ℝ)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, ascPochhammer_succ_eval]
    rw [Nat.cast_sub hk]; ring
  rw [Hypergeometric.racahWeightFactor_of_one_le t (by omega : 1 ≤ k + 1),
    Hypergeometric.racahWeightFactor_of_one_le t hk, Nat.add_sub_cancel, hpoch]
  ring

private lemma hahnDual_finPhi0_sq {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : n ≤ N) :
    (finPhi0 (hahnDualB N a b) (hahnDualD N a b) n) ^ 2 =
      (N.choose n : ℝ) * (ascPochhammer ℝ n).eval a *
        Hypergeometric.racahWeightFactor (a + b - 1) n /
          ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval ((N : ℝ) + a + b)) := by
  have hDual := hahnDual_isFinContBDRates (N := N) ha hb
  rw [hDual.finPhi0_sq hn]
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    have hch : (N.choose (k + 1) : ℝ) = (N.choose k : ℝ) * ((N : ℝ) - k) / ((k : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) (nat_choose_succ_real N k hk)
    rw [prod_range_succ, ih hk.le, hahnDualD_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      ascPochhammer_succ_eval k a, ascPochhammer_succ_eval k b,
      ascPochhammer_succ_eval k ((N : ℝ) + a + b)]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 by rfl,
        Hypergeometric.racahWeightFactor_of_one_le (a + b - 1) (le_refl 1), Nat.sub_self,
        ascPochhammer_zero, eval_one, mul_one, hahnDualB_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.choose_one_right]
      simp only [Nat.choose_zero_right, Nat.cast_one, eval_one, mul_one,
        Hypergeometric.racahWeightFactor_zero, div_one, Nat.cast_zero, add_zero]
      rw [show (2 : ℝ) - 2 + a + b = a + b by ring, show (2 : ℝ) - 1 + a + b = 1 + a + b by ring,
        show (1 : ℝ) + b - 1 = b by ring,
        show (1 : ℝ) + a + b + (N : ℝ) - 1 = (N : ℝ) + a + b by ring]
      field_simp [(add_pos ha hb).ne', hb.ne', (show (N : ℝ) + a + b ≠ 0 by linarith),
        (show 1 + a + b ≠ 0 by linarith)]
      ring
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hwf : Hypergeometric.racahWeightFactor (a + b - 1) (k + 1) =
          (2 * ((k : ℝ) + 1) + (a + b - 1)) * ((k : ℝ) + (a + b - 1)) *
            Hypergeometric.racahWeightFactor (a + b - 1) k / (2 * (k : ℝ) + (a + b - 1)) := by
        have h := racahWeightFactor_succ_of_one_le (a + b - 1) hk1
        rw [Nat.cast_add, Nat.cast_one] at h
        exact eq_div_of_mul_eq (by linarith) h
      rw [hahnDualB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), hch, hwf,
        Nat.cast_add, Nat.cast_one]
      have hbn := (ascPochhammer_pos_of_pos hb k).ne'
      have hNab := (ascPochhammer_pos_of_pos (show 0 < (N : ℝ) + a + b by linarith) k).ne'
      field_simp [hbn, hNab, (show b + (k : ℝ) ≠ 0 by positivity),
        (show (N : ℝ) + a + b + (k : ℝ) ≠ 0 by linarith), (show (k : ℝ) + 1 ≠ 0 by positivity),
        (show (k : ℝ) + 1 + b - 1 ≠ 0 by linarith),
        (show (k : ℝ) + 1 + a + b + (N : ℝ) - 1 ≠ 0 by linarith),
        (show 2 * (k : ℝ) - 1 + a + b ≠ 0 by linarith),
        (show 2 * (k : ℝ) + a + b ≠ 0 by linarith),
        (show 2 * (k : ℝ) + (a + b - 1) ≠ 0 by linarith),
        (show 2 * ((k : ℝ) + 1) - 2 + a + b ≠ 0 by linarith),
        (show 2 * ((k : ℝ) + 1) - 1 + a + b ≠ 0 by linarith)]
      ring

private lemma hahnHypergeom_one_left (N : ℕ) {a b : ℝ} (x : ℕ) :
    Hypergeometric.hahnHypergeom N a b 1 x = 1 - (a + b) * (x : ℝ) / (a * (N : ℝ)) := by
  rw [Hypergeometric.hahnHypergeom_def, Hypergeometric.terminatingGeneralized_def,
    sum_range_succ, sum_range_one, Hypergeometric.generalizedCoeff_zero,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ascPochhammer_one, eval_X, pow_one, mul_one, Nat.factorial_one,
    Nat.cast_one, one_mul]
  ring

/-- Complete finite BD eigensystem for the Hahn family (`a > 0, b > 0`). -/
theorem hahn_isFinBDEigensystem (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFinBDEigensystem N (hahnB N a) (hahnD N b)
      (hahnP N a b) (hahnE a b) (hahnDNorm N a b) := by
  have hBD := hahn_isFinContBDRates (N := N) ha hb
  have hDual := hahnDual_isFinContBDRates (N := N) ha hb
  refine finBD_exactSolvable_of_dualRates (η := hahnEta) hBD hDual
    (fun n _ ↦ hahnP_zero_right N a b n)
    (fun n hn x _ ↦ by
      simpa [hahnB_apply, hahnD_apply, hahnP_apply, hahnE_apply] using
        Hypergeometric.hahnHypergeom_diff_eq hn (ascPochhammer_pos_of_pos ha n).ne' x)
    (fun n hn x hx ↦ ?_) (by simp) (fun i _ j _ hij ↦ ?_)
    (fun n hn ↦ hahnDNorm_pos hn ha hb) ?_ ?_
  · rcases eq_or_ne n 0 with rfl | hn0
    · rcases eq_or_ne N 0 with rfl | hN0
      · obtain rfl : x = 0 := by omega
        simp [hahnDualB_apply, hahnDualD_apply, hahnP_apply]
      · rw [show (0 : ℕ) + 1 = 1 by rfl]
        simp only [hahnDualB_apply, ↓reduceIte, hahnDualD_apply, zero_mul, add_zero, hahnP_apply,
          Hypergeometric.hahnHypergeom_zero_left, hahnHypergeom_one_left, hahnEta_apply]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        field_simp [(add_pos ha hb).ne', ha.ne', hN_ne]; ring
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hde := Hypergeometric.hahnHypergeom_dual_diff_eq hx
        (ascPochhammer_pos_of_pos ha x).ne' n (by linarith) (by linarith) (fun _ ↦ by linarith)
      simpa [hahnDualB_apply, hahnDualD_apply, hn0, hahnP_apply] using hde
  · by_contra hne
    have hdiff : ((i : ℝ) - j) * ((i : ℝ) + j + a + b - 1) = 0 := by
      simp only [hahnE_apply] at hij; linear_combination hij
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hne (Nat.cast_injective (sub_eq_zero.mp h1))
    · have hij1 : (1 : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast (by omega : 1 ≤ i + j)
      linarith
  · rw [hahnDNorm_zero_sq N ha hb, hahn_sum_finPhi0_sq N ha hb]
    have h1 := (ascPochhammer_pos_of_pos hb N).ne'
    have h2 := (ascPochhammer_pos_of_pos (add_pos ha hb) N).ne'
    field_simp [h1, h2]
  · intro n hn
    rw [hahnDNorm_sq hn ha hb, hahnDNorm_zero_sq N ha hb, hahnDual_finPhi0_sq ha hb hn]

/-- Continuous-time Hahn IVP, transition kernel, and stationary relaxation. -/
theorem hahn_contBD_ivp_and_transition (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := hahnB N a; let D := hahnD N b; let P := hahnP N a b
    let E := hahnE a b; let d := hahnDNorm N a b
    finContBDSol N B D P E d p₀ 0 = p₀ ∧
      (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀ s x)
        (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧
      (IsFinProbDist p₀ → ∀ x, Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop
        (𝓝 ((N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
          (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval (a + b)))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧
      (∀ t x y, HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y)
        (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧
      ∀ x y, Tendsto (fun t ↦ finContBDTransition N B D P E d t x y) atTop
        (𝓝 ((N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
          (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval (a + b))) := by
  simpa only [hahn_stationaryDist N ha hb] using
    finContBD_ivp_and_transition (hahn_isFinBDEigensystem N ha hb) p₀

/-- Discrete-time Hahn `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem hahn_discreteBD_ivp_and_transition (N : ℕ) {a b t_S : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t_S) (hbdd : ∀ x ≤ N, t_S * (hahnB N a x + hahnD N b x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := hahnB N a; let D := hahnD N b; let P := hahnP N a b
    let E := hahnE a b; let d := hahnDNorm N a b
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧
      (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
        ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x) atTop
          (𝓝 ((N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
            (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval (a + b)))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 ((N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
          (ascPochhammer ℝ (N - x)).eval b / (ascPochhammer ℝ N).eval (a + b))) := by
  simpa only [hahn_stationaryDist N ha hb] using
    finDiscreteBD_ivp_and_transition (hahn_isFinBDEigensystem N ha hb) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the Hahn process. -/
theorem hahn_spectral_representations (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := hahnB N a; let D := hahnD N b; let P := hahnP N a b
    let E := hahnE a b; let d := hahnDNorm N a b
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y ∧
    finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      E n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1),
      E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧
    L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    L x y = finStationaryDist N B D x * ∑ n : Fin (N + 1),
      κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (hahn_isFinBDEigensystem N ha hb) t_S x y

private lemma ascPoch_two (z : ℝ) : (ascPochhammer ℝ 2).eval z = z * (z + 1) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X,
    Nat.cast_one]

/-- Concrete non-vacuity witnesses for §4.2: `N = 2, a = 1 / 2, b = 3 / 2` (and `a + b = 1`
pole-free check at `N = 1, a = 1 / 2, b = 1 / 2`). -/
theorem hahn_witness :
    IsFinBDEigensystem 2 (hahnB 2 (1 / 2)) (hahnD 2 (3 / 2))
      (hahnP 2 (1 / 2) (3 / 2)) (hahnE (1 / 2) (3 / 2)) (hahnDNorm 2 (1 / 2) (3 / 2)) ∧
      finStationaryDist 2 (hahnB 2 (1 / 2)) (hahnD 2 (3 / 2)) = ![5 / 8, 1 / 4, 1 / 8] ∧
      ∑ n : Fin 3, (hahnDNorm 2 (1 / 2) (3 / 2) n) ^ 2 = 1 ∧
      IsFinBDEigensystem 1 (hahnB 1 (1 / 2)) (hahnD 1 (1 / 2))
        (hahnP 1 (1 / 2) (1 / 2)) (hahnE (1 / 2) (1 / 2)) (hahnDNorm 1 (1 / 2) (1 / 2)) ∧
      (hahnDNorm 1 (1 / 2) (1 / 2) 0) ^ 2 = 1 / 2 := by
  have hSys := hahn_isFinBDEigensystem 2 (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
  have hSys1 := hahn_isFinBDEigensystem 1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have hstat :
      finStationaryDist 2 (hahnB 2 (1 / 2)) (hahnD 2 (3 / 2)) = ![5 / 8, 1 / 4, 1 / 8] := by
    ext x; rw [hahn_stationaryDist 2 (by norm_num) (by norm_num) x]
    fin_cases x <;> dsimp <;>
      norm_num [ascPoch_two, ascPochhammer_zero, ascPochhammer_one]
  have hd10 : (hahnDNorm 1 (1 / 2) (1 / 2) 0) ^ 2 = 1 / 2 := by
    rw [hahnDNorm_zero_sq 1 (by norm_num) (by norm_num)]; norm_num [ascPochhammer_one]
  exact ⟨hSys, hstat, hSys.sum_d_sq, hSys1, hd10⟩

end Hahn

end Papers.arxiv_2106_03284
