module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v1), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PolarInnerProduct

/-!
# Quartic Anharmonic Oscillator: Algebra, Pairing Table, and Levels `n = 1, 2, 3`

This module formalizes Section 4 (eqs. (4.1)–(4.12)) of I. Marquette and C. Quesne,
*Algebraic construction of associated functions of nondiagonalizable models with anharmonic
oscillator complex interaction* (`arXiv:2111.01617v3`), and exports the shared quartic ladder-word
machinery used for orders `n = 4` and `n = 5`.

## Main declarations

- `quarticF`, `hamiltonianOp_quartic_apply`, `bpOp_quartic_apply`, `bmOp_quartic_apply`,
  `lie_hamiltonianOp_quartic_bpOp`, `lie_hamiltonianOp_quartic_bmOp`, `lie_bmOp_bpOp_quartic`:
  quartic Hamiltonian, ladder operators, and commutators (eqs. (4.1)–(4.4)).
- `quarticWord`, `hamiltonianOp_quarticWord`: `(A⁺)^i (B⁺)^j Ψ₀` and universal action of `H`.
- `quarticKernel`, `polarBilinear_zBarCoord_pow_quartic_bpOp_pow`,
  `polarBilinear_quartic_bpOp_pow_table`, `polarBilinear_quarticWord_eq`: exact kernel and
  closed-form `(0..5, 0..5)` pairing table.
- `quarticPsi`, `quartic_n1_derivation`, `hamiltonianOp_sub_energyLevel_quarticPsi`,
  `polarBilinear_quarticPsi_eq`, `polarPairing_quarticPsi_eq`: associated states for `n = 1, 2, 3`,
  Jordan chains, biorthogonality, and eqs. (4.6)–(4.7) expansion.

## Source correspondence

- `main.tex`, Section 4 (`\label{eq:quartic}`, `\label{eq:alpha}`,
  eqs. (4.1)–(4.12)).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Quartic potential, ladder operators, and commutators (eqs. (4.1)-(4.4)) -/

/-- Quartic anharmonic oscillator polynomial `F(\bar z) = b \bar z² + (ω / 2) \bar z⁴`. -/
noncomputable def quarticF (b ω : ℂ) : Polynomial ℂ :=
  Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (ω / 2) * Polynomial.X ^ 4

lemma quarticF_def (b ω : ℂ) : quarticF b ω =
    Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (ω / 2) * Polynomial.X ^ 4 := by rfl

@[simp] lemma quarticF_eval_zero (b ω : ℂ) : (quarticF b ω).eval 0 = 0 := by simp [quarticF]

@[simp] lemma quarticF_derivative (b ω : ℂ) :
    Polynomial.derivative (quarticF b ω) =
      Polynomial.C (2 * b) * Polynomial.X + Polynomial.C (2 * ω) * Polynomial.X ^ 3 := by
  ext k; simp only [quarticF, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  split_ifs <;> first | omega | ring

lemma quarticF_second_derivative (b ω : ℂ) :
    Polynomial.derivative (Polynomial.derivative (quarticF b ω)) =
      Polynomial.C (2 * b) + Polynomial.C (6 * ω) * Polynomial.X ^ 2 := by
  rw [quarticF_derivative]; ext k
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow,
    Nat.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
  split_ifs <;> first | omega | ring

lemma quarticF_coeff_im_zero {b ω : ℂ} (hb : b.im = 0) (hω : ω.im = 0) (k : ℕ) :
    ((quarticF b ω).coeff k).im = 0 := by
  simp only [quarticF, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Complex.add_im]
  split_ifs <;> simp [hb, hω]

/-- Explicit pointwise action of the quartic Hamiltonian (eq. (4.1)):
`H f = -4 ∂_z ∂_{\bar z} f + (4 a² z \bar z + 8 a b \bar z² + 8 a ω \bar z⁴) f`. -/
theorem hamiltonianOp_quartic_apply (a b ω : ℂ) (f : SmoothPlane) (z : ℂ) :
    hamiltonianOp a (quarticF b ω) f z =
      -4 * dz (dzBar f) z +
        (4 * a ^ 2 * z * conj z + 8 * a * b * conj z ^ 2 + 8 * a * ω * conj z ^ 4) * f z := by
  simp only [hamiltonianOp_apply, quarticF_derivative, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, zCoord_apply, zBarCoord_apply, polyZBar_apply, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring

/-- Explicit pointwise action of the quartic raising operator `B⁺` (eq. (4.2)). -/
theorem bpOp_quartic_apply (a b ω : ℂ) (f : SmoothPlane) (z : ℂ) :
    bpOp a (quarticF b ω) f z =
      dzBar f z - a * z * f z - 2 * conj z * (b + ω * conj z ^ 2) * f z := by
  simp only [bpOp_apply, quarticF_derivative, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, zCoord_apply, polyZBar_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring

/-- Explicit pointwise action of the quartic lowering operator `B⁻` (eq. (4.2)). -/
theorem bmOp_quartic_apply (a b ω : ℂ) (f : SmoothPlane) (z : ℂ) :
    bmOp a (quarticF b ω) f z =
      dzBar f z + a * z * f z + 2 * conj z * (b + ω * conj z ^ 2) * f z := by
  simp only [bmOp_apply, quarticF_derivative, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, zCoord_apply, polyZBar_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring

private lemma polyZBar_quarticF_second_derivative (b ω : ℂ) :
    polyZBar (Polynomial.derivative (Polynomial.derivative (quarticF b ω))) =
      (2 * b) • (1 : SmoothPlane) + (6 * ω) • zBarCoord ^ 2 := by ext z; simp; ring

/-- Coordinate form of `[H, B⁺] = 4a B⁺ + 8b A⁺ + 24ω \bar z² A⁺`. -/
theorem lie_hamiltonianOp_quartic_bpOp_zBarCoord (a b ω : ℂ) :
    ⁅hamiltonianOp a (quarticF b ω), bpOp a (quarticF b ω)⁆ =
      (4 * a) • bpOp a (quarticF b ω) + (8 * b) • apOp a +
        (24 * ω) • (mulOp (zBarCoord ^ 2) * apOp a) := by
  rw [lie_hamiltonianOp_bpOp, polyZBar_quarticF_second_derivative]
  ext f z; simp [mul_apply_eq_comp, apOp_apply]; ring

/-- Coordinate form of `[H, B⁻] = -4a B⁻ - 8b A⁻ - 24ω \bar z² A⁻`. -/
theorem lie_hamiltonianOp_quartic_bmOp_zBarCoord (a b ω : ℂ) :
    ⁅hamiltonianOp a (quarticF b ω), bmOp a (quarticF b ω)⁆ =
      -(4 * a) • bmOp a (quarticF b ω) - (8 * b) • amOp a -
        (24 * ω) • (mulOp (zBarCoord ^ 2) * amOp a) := by
  rw [lie_hamiltonianOp_bmOp, polyZBar_quarticF_second_derivative]
  ext f z; simp [mul_apply_eq_comp, amOp_apply]; ring

private lemma mulOp_zBarCoord_sq_eq {a : ℂ} (ha : a ≠ 0) :
    mulOp (zBarCoord ^ 2) = (1 / (4 * a ^ 2)) • (apOp a - amOp a) ^ 2 := by
  rw [sq zBarCoord, mulOp_mul, mulOp_zBarCoord_eq ha,
    show amOp a - apOp a = -(apOp a - amOp a) by abel, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_mul, mul_neg, neg_neg, ← sq]
  congr 1; field_simp [ha]; ring

/-- Quartic commutator `[H, B⁺]` in the ladder algebra (eq. (4.3)). -/
theorem lie_hamiltonianOp_quartic_bpOp {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) :
    ⁅hamiltonianOp a (quarticF b ω), bpOp a (quarticF b ω)⁆ =
      (4 * a) • bpOp a (quarticF b ω) + (8 * b) • apOp a +
        ((6 * ω) / a ^ 2) • ((apOp a - amOp a) ^ 2 * apOp a) := by
  rw [lie_hamiltonianOp_quartic_bpOp_zBarCoord, mulOp_zBarCoord_sq_eq ha, smul_mul_assoc,
    smul_smul]; congr 2; field_simp [ha]; ring

/-- Quartic commutator `[H, B⁻]` in the ladder algebra (eq. (4.3)). -/
theorem lie_hamiltonianOp_quartic_bmOp {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) :
    ⁅hamiltonianOp a (quarticF b ω), bmOp a (quarticF b ω)⁆ =
      -(4 * a) • bmOp a (quarticF b ω) - (8 * b) • amOp a -
        ((6 * ω) / a ^ 2) • ((apOp a - amOp a) ^ 2 * amOp a) := by
  rw [lie_hamiltonianOp_quartic_bmOp_zBarCoord, mulOp_zBarCoord_sq_eq ha, smul_mul_assoc,
    smul_smul]; congr 2; field_simp [ha]; ring

/-- Coordinate form of `[B⁻, B⁺] = -4b - 12ω \bar z²`. -/
theorem lie_bmOp_bpOp_quartic_zBarCoord (a b ω : ℂ) :
    ⁅bmOp a (quarticF b ω), bpOp a (quarticF b ω)⁆ =
      (-4 * b) • (1 : Module.End ℂ SmoothPlane) - (12 * ω) • mulOp (zBarCoord ^ 2) := by
  rw [lie_bmOp_bpOp, polyZBar_quarticF_second_derivative]; ext f z; simp; ring

/-- Quartic commutator `[B⁻, B⁺]` in the ladder algebra (eq. (4.4)). -/
theorem lie_bmOp_bpOp_quartic {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) :
    ⁅bmOp a (quarticF b ω), bpOp a (quarticF b ω)⁆ =
      (-4 * b) • (1 : Module.End ℂ SmoothPlane) - ((3 * ω) / a ^ 2) • (apOp a - amOp a) ^ 2 := by
  rw [lie_bmOp_bpOp_quartic_zBarCoord, mulOp_zBarCoord_sq_eq ha, smul_smul]
  congr 2; field_simp [ha]; ring

/-! ### Quartic ladder words and universal Hamiltonian action -/

/-- Ladder word `(A⁺)^i (B⁺)^j Ψ₀` for the quartic potential `quarticF b ω`. -/
noncomputable def quarticWord (a b ω : ℂ) (i j : ℕ) : SmoothPlane :=
  ((apOp a ^ i) * (bpOp a (quarticF b ω) ^ j)) (psiZero a (quarticF b ω))

lemma quarticWord_def (a b ω : ℂ) (i j : ℕ) : quarticWord a b ω i j =
    ((apOp a ^ i) * (bpOp a (quarticF b ω) ^ j)) (psiZero a (quarticF b ω)) := by rfl

lemma isPolyGaussian_quarticWord (a b ω : ℂ) (i j : ℕ) :
    IsPolyGaussian a (quarticF b ω) (quarticWord a b ω i j) := by
  rw [quarticWord_def, mul_apply_eq_comp]
  exact isPolyGaussian_apOp_pow i (isPolyGaussian_bpOp_pow j (isPolyGaussian_psiZero a _))

@[simp] lemma quarticWord_zero_zero (a b ω : ℂ) :
    quarticWord a b ω 0 0 = psiZero a (quarticF b ω) := by simp [quarticWord]

lemma apOp_quarticWord (a b ω : ℂ) (i j : ℕ) :
    apOp a (quarticWord a b ω i j) = quarticWord a b ω (i + 1) j := by
  simp only [quarticWord_def, mul_apply_eq_comp, pow_succ']

lemma apOp_pow_quarticWord (a b ω : ℂ) (k i j : ℕ) :
    (apOp a ^ k) (quarticWord a b ω i j) = quarticWord a b ω (i + k) j := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih i, apOp_quarticWord, Nat.add_assoc]

lemma bpOp_quarticWord (a b ω : ℂ) (i j : ℕ) :
    bpOp a (quarticF b ω) (quarticWord a b ω i j) = quarticWord a b ω i (j + 1) := by
  rw [quarticWord_def, quarticWord_def, mul_apply_eq_comp, ← mul_apply_eq_comp (bpOp _ _),
    ← ((commute_apOp_bpOp a (quarticF b ω)).pow_left i).eq, mul_apply_eq_comp (apOp a ^ i),
    ← mul_apply_eq_comp (bpOp _ _), ← pow_succ', ← mul_apply_eq_comp (apOp a ^ i)]

private lemma dzBar_zBarCoord_pow (k : ℕ) :
    dzBar (zBarCoord ^ k) = (k : ℂ) • (zBarCoord ^ (k - 1)) := by
  induction k with | zero => simp [Derivation.map_one_eq_zero] | succ k ih =>
    rw [pow_succ, Derivation.leibniz, dzBar_zBarCoord, ih]; simp only [smul_eq_mul, mul_one]
    ext z; cases k with | zero => simp | succ m =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul, SmoothPlane.coe_smul,
        SmoothPlane.coe_pow, zBarCoord_apply, pow_succ]; push_cast; ring

/-- Exact commutator `[B⁺, mulOp (\bar z^k)] = k mulOp (\bar z^{k-1})`. -/
lemma lie_bpOp_mulOp_zBarCoord_pow (a : ℂ) (F : Polynomial ℂ) (k : ℕ) :
    ⁅bpOp a F, mulOp (zBarCoord ^ k)⁆ = (k : ℂ) • mulOp (zBarCoord ^ (k - 1)) := by
  ext f z; rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, bpOp_apply, mulOp_apply, Derivation.leibniz,
    dzBar_zBarCoord_pow, smul_eq_mul, LinearMap.smul_apply, SmoothPlane.coe_sub,
    SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul]; ring

private lemma apOp_mul_zBarCoord_pow (a : ℂ) (k : ℕ) (f : SmoothPlane) :
    apOp a (zBarCoord ^ k * f) = zBarCoord ^ k * apOp a f := by
  ext z; simp [apOp_apply, Derivation.leibniz]; ring

private lemma bpOp_zBarCoord_pow_mul (a : ℂ) (F : Polynomial ℂ) (k : ℕ) (f : SmoothPlane) :
    bpOp a F (zBarCoord ^ k * f) =
      zBarCoord ^ k * bpOp a F f + (k : ℂ) • (zBarCoord ^ (k - 1) * f) := by
  have h := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f) (lie_bpOp_mulOp_zBarCoord_pow a F k)
  rw [Ring.lie_def] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, mulOp_apply, LinearMap.smul_apply] at h
  exact eq_add_of_sub_eq' h

private lemma zBarCoord_mul_bpOp_pow (a : ℂ) (F : Polynomial ℂ) (m : ℕ) (f : SmoothPlane) :
    zBarCoord * (bpOp a F ^ m) f =
      (bpOp a F ^ m) (zBarCoord * f) - (m : ℂ) • ((bpOp a F ^ (m - 1)) f) := by
  induction m with | zero => simp | succ m ih =>
    have hs := bpOp_zBarCoord_pow_mul a F 1 ((bpOp a F ^ m) f)
    simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_smul] at hs
    rw [pow_succ', mul_apply_eq_comp, eq_sub_of_add_eq hs.symm, ih, map_sub, map_smul,
      ← mul_apply_eq_comp (bpOp a F), ← pow_succ']
    cases m with
    | zero =>
      simp only [pow_zero, CharP.cast_eq_zero, zero_smul, sub_zero, Nat.add_sub_cancel]; ext z; simp
    | succ m' =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← mul_apply_eq_comp (bpOp a F), ← pow_succ']
      ext z; simp only [SmoothPlane.coe_sub, SmoothPlane.coe_smul]; push_cast; ring

private lemma zBarCoord_sq_mul_bpOp_pow (a : ℂ) (F : Polynomial ℂ) (m : ℕ) (f : SmoothPlane) :
    zBarCoord ^ 2 * (bpOp a F ^ m) f = (bpOp a F ^ m) (zBarCoord ^ 2 * f) -
      (2 * (m : ℂ)) • ((bpOp a F ^ (m - 1)) (zBarCoord * f)) +
      ((m * (m - 1) : ℕ) : ℂ) • ((bpOp a F ^ (m - 2)) f) := by
  rw [sq zBarCoord, mul_assoc, zBarCoord_mul_bpOp_pow, mul_sub, mul_smul_comm,
    zBarCoord_mul_bpOp_pow a F m (zBarCoord * f),
    zBarCoord_mul_bpOp_pow a F (m - 1) f, ← mul_assoc, ← sq zBarCoord]
  rcases m with _ | _ | k
  · simp
  · simp only [CharP.cast_eq_zero, zero_smul, sub_zero, add_zero]; ext z; simp; ring
  · rw [show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 + 1 - 2 = k from rfl,
      show k + 1 - 1 = k from rfl]
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
    push_cast; ring

private lemma zBarCoord_pow_mul_psiZero {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (k : ℕ) :
    zBarCoord ^ k * psiZero a F = (-1 / (2 * a)) ^ k • (apOp a ^ k) (psiZero a F) := by
  rw [apOp_pow_psiZero, smul_smul, ← mul_pow,
    show (-1 / (2 * a)) * (-2 * a) = 1 by field_simp [ha], one_pow, one_smul]

private lemma bpOp_pow_zBarCoord_pow_psiZero {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (k j : ℕ) :
    (bpOp a (quarticF b ω) ^ j) (zBarCoord ^ k * psiZero a (quarticF b ω)) =
      (-1 / (2 * a)) ^ k • quarticWord a b ω k j := by
  rw [zBarCoord_pow_mul_psiZero ha, map_smul, ← mul_apply_eq_comp (bpOp a (quarticF b ω) ^ j),
    (((commute_apOp_bpOp a (quarticF b ω)).pow_right j).pow_left k).eq.symm, ← quarticWord_def]

private lemma hamiltonianOp_apOp_pow_apply (a : ℂ) (F : Polynomial ℂ) (i : ℕ) (f : SmoothPlane) :
    hamiltonianOp a F ((apOp a ^ i) f) =
      (apOp a ^ i) (hamiltonianOp a F f) + (4 * a * (i : ℂ)) • (apOp a ^ i) f := by
  induction i with | zero => simp | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp (hamiltonianOp a F),
      hamiltonianOp_mul_apOp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_add, map_smul, ih, map_add, map_smul,
      ← mul_apply_eq_comp (apOp a), ← pow_succ']
    ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hamiltonianOp_quartic_bpOp_pow_psiZero {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (j : ℕ) :
    hamiltonianOp a (quarticF b ω) ((bpOp a (quarticF b ω) ^ j) (psiZero a (quarticF b ω))) =
      (4 * a * ((j + 1 : ℕ) : ℂ)) • quarticWord a b ω 0 j +
        (8 * b * (j : ℂ)) • quarticWord a b ω 1 (j - 1) +
        ((6 * ω * (j : ℂ)) / a ^ 2) • quarticWord a b ω 3 (j - 1) +
        ((12 * ω * ((j * (j - 1) : ℕ) : ℂ)) / a) • quarticWord a b ω 2 (j - 2) +
        (8 * ω * ((j * (j - 1) * (j - 2) : ℕ) : ℂ)) • quarticWord a b ω 1 (j - 3) := by
  induction j with
  | zero => rw [pow_zero, one_apply_eq_self, hamiltonianOp_psiZero]; simp [quarticWord_zero_zero]
  | succ j ih =>
    let F := quarticF b ω; let B := bpOp a F; let H := hamiltonianOp a F; let Ψ₀ := psiZero a F
    have h0r (r : ℕ) : (B ^ r) Ψ₀ = quarticWord a b ω 0 r := by simp [quarticWord_def, B, F, Ψ₀]
    have hsplit : H ((B ^ (j + 1)) Ψ₀) = ⁅H, B⁆ ((B ^ j) Ψ₀) + B (H ((B ^ j) Ψ₀)) := by
      have hl := congrArg (· ((B ^ j) Ψ₀)) (Ring.lie_def H B)
      rw [pow_succ', mul_apply_eq_comp]; exact eq_add_of_sub_eq hl
    have hzab : apOp a (zBarCoord ^ 2 * (B ^ j) Ψ₀) =
        (1 / (4 * a ^ 2)) • quarticWord a b ω 3 j + ((j : ℂ) / a) • quarticWord a b ω 2 (j - 1) +
          ((j * (j - 1) : ℕ) : ℂ) • quarticWord a b ω 1 (j - 2) := by
      rw [zBarCoord_sq_mul_bpOp_pow, bpOp_pow_zBarCoord_pow_psiZero ha b ω 2 j,
        ← pow_one zBarCoord, bpOp_pow_zBarCoord_pow_psiZero ha b ω 1 (j - 1), h0r (j - 2)]
      simp only [map_add, map_sub, map_smul, apOp_quarticWord]
      ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
      field_simp [ha]; ring
    have hlie := congrArg (· ((B ^ j) Ψ₀)) (lie_hamiltonianOp_quartic_bpOp_zBarCoord a b ω)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mulOp_apply] at hlie
    change ⁅H, B⁆ ((B ^ j) Ψ₀) = _ at hlie
    rw [hsplit, hlie, ← apOp_mul_zBarCoord_pow, hzab, h0r j, apOp_quarticWord, bpOp_quarticWord]
    change _ + B (hamiltonianOp a F ((bpOp a F ^ j) Ψ₀)) = _
    rw [ih]; simp only [map_add, map_smul, B, F, bpOp_quarticWord]
    rcases j with _ | _ | _ | k <;>
      [simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, zero_div, add_zero, zero_add,
         Nat.cast_one, mul_one];
       norm_num; norm_num;
       simp only [show k + 1 + 1 + 1 - 1 = k + 2 by omega,
         show k + 1 + 1 + 1 - 2 = k + 1 by omega, show k + 1 + 1 + 1 - 3 = k by omega,
         show k + 1 + 1 + 1 + 1 - 1 = k + 3 by omega,
         show k + 1 + 1 + 1 + 1 - 2 = k + 2 by omega,
         show k + 1 + 1 + 1 + 1 - 3 = k + 1 by omega]] <;>
      (ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; field_simp [ha]
       ring)

/-- Exact universal action of the quartic Hamiltonian `H` on every ladder word
`quarticWord a b ω i j = (A⁺)^i (B⁺)^j Ψ₀` when `a ≠ 0`. -/
theorem hamiltonianOp_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (i j : ℕ) :
    hamiltonianOp a (quarticF b ω) (quarticWord a b ω i j) =
      (4 * a * ((i + j + 1 : ℕ) : ℂ)) • quarticWord a b ω i j +
        (8 * b * (j : ℂ)) • quarticWord a b ω (i + 1) (j - 1) +
        ((6 * ω * (j : ℂ)) / a ^ 2) • quarticWord a b ω (i + 3) (j - 1) +
        ((12 * ω * ((j * (j - 1) : ℕ) : ℂ)) / a) • quarticWord a b ω (i + 2) (j - 2) +
        (8 * ω * ((j * (j - 1) * (j - 2) : ℕ) : ℂ)) • quarticWord a b ω (i + 1) (j - 3) := by
  rw [quarticWord_def, mul_apply_eq_comp, hamiltonianOp_apOp_pow_apply,
    hamiltonianOp_quartic_bpOp_pow_psiZero ha b ω j, ← mul_apply_eq_comp (apOp a ^ i),
    ← quarticWord_def]
  simp only [map_add, map_smul, apOp_pow_quarticWord, Nat.zero_add,
    Nat.add_comm 1 i, Nat.add_comm 2 i, Nat.add_comm 3 i]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

/-- Action of `H - E_n` on `quarticWord a b ω i j` when `a ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i j : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • (1 : Module.End ℂ SmoothPlane))
        (quarticWord a b ω i j) =
      (4 * a * (((i + j : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i j +
        (8 * b * (j : ℂ)) • quarticWord a b ω (i + 1) (j - 1) +
        ((6 * ω * (j : ℂ)) / a ^ 2) • quarticWord a b ω (i + 3) (j - 1) +
        ((12 * ω * ((j * (j - 1) : ℕ) : ℂ)) / a) • quarticWord a b ω (i + 2) (j - 2) +
        (8 * ω * ((j * (j - 1) * (j - 2) : ℕ) : ℂ)) • quarticWord a b ω (i + 1) (j - 3) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    hamiltonianOp_quarticWord ha b ω i j, energyLevel_def]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; push_cast; ring

/-! ### Exact quartic kernel and `(B⁺)^u | (B⁺)^v` pairing table (`0 ≤ u, v ≤ 5`) -/

/-- Exact ground-state polar self-pairing `⟪Ψ₀ | Ψ₀⟫ = π / (2a)` for the quartic potential. -/
theorem polarBilinear_quartic_psiZero_self {a : ℂ} (ha : 0 < a.re) (b ω : ℂ) :
    polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) =
      (Real.pi : ℂ) / (2 * a) := by
  simpa [psiEig_zero, one_smul, quarticF_eval_zero] using
    polarBilinear_psiEig_self ha (quarticF b ω) 1 0

/-- Recursive algebraic kernel for
`polarBilinear (\bar z^k (B⁺)^m Ψ₀) ((B⁺)^n Ψ₀) / polarBilinear Ψ₀ Ψ₀`. -/
noncomputable def quarticKernel (b ω : ℂ) : ℕ → ℕ → ℕ → ℂ
  | k, m, 0 => if k = m then (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) else 0
  | k, 0, n + 1 => if k = n + 1 then (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) else 0
  | k, m + 1, n + 1 =>
      4 * b * ((m + 1 : ℕ) : ℂ) * quarticKernel b ω k m n +
      12 * ω * ((m + 1 : ℕ) : ℂ) * quarticKernel b ω (k + 2) m n +
      12 * ω * (((m + 1) * m : ℕ) : ℂ) * quarticKernel b ω (k + 1) (m - 1) n +
      4 * ω * (((m + 1) * m * (m - 1) : ℕ) : ℂ) * quarticKernel b ω k (m - 2) n -
      (k : ℂ) * quarticKernel b ω (k - 1) (m + 1) n

@[simp] lemma quarticKernel_zero_right (b ω : ℂ) (k m : ℕ) : quarticKernel b ω k m 0 =
    if k = m then (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) else 0 := by rw [quarticKernel]

@[simp] lemma quarticKernel_zero_mid (b ω : ℂ) (k n : ℕ) : quarticKernel b ω k 0 (n + 1) =
    if k = n + 1 then (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) else 0 := by rw [quarticKernel]

lemma quarticKernel_succ_succ (b ω : ℂ) (k m n : ℕ) :
    quarticKernel b ω k (m + 1) (n + 1) =
      4 * b * ((m + 1 : ℕ) : ℂ) * quarticKernel b ω k m n +
      12 * ω * ((m + 1 : ℕ) : ℂ) * quarticKernel b ω (k + 2) m n +
      12 * ω * (((m + 1) * m : ℕ) : ℂ) * quarticKernel b ω (k + 1) (m - 1) n +
      4 * ω * (((m + 1) * m * (m - 1) : ℕ) : ℂ) * quarticKernel b ω k (m - 2) n -
      (k : ℂ) * quarticKernel b ω (k - 1) (m + 1) n := by rw [quarticKernel]

private lemma isPolyGaussian_zBarCoord_pow_mul {a : ℂ} {F : Polynomial ℂ} (k : ℕ)
    {f : SmoothPlane} (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (zBarCoord ^ k * f) := by
  simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 1 ^ k) hf

private lemma bmOp_zBarCoord_pow_mul (a : ℂ) (F : Polynomial ℂ) (k : ℕ) (f : SmoothPlane) :
    bmOp a F (zBarCoord ^ k * f) =
      (k : ℂ) • (zBarCoord ^ (k - 1) * f) + zBarCoord ^ k * bmOp a F f := by
  ext z; simp only [bmOp_apply, Derivation.leibniz, dzBar_zBarCoord_pow, smul_eq_mul,
    SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul]; ring

private lemma bmOp_pow_zBarCoord_pow_psiZero (a : ℂ) (F : Polynomial ℂ) (m k : ℕ) :
    (bmOp a F ^ m) (zBarCoord ^ k * psiZero a F) =
      if m ≤ k then (k.descFactorial m : ℂ) • (zBarCoord ^ (k - m) * psiZero a F) else 0 := by
  induction m generalizing k with | zero => simp | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, bmOp_zBarCoord_pow_mul, bmOp_psiZero, mul_zero, add_zero,
      map_smul, ih (k - 1)]
    cases k with | zero => simp | succ k' =>
      rw [Nat.add_sub_cancel]
      by_cases hmk : m ≤ k'
      · simp only [hmk, show m + 1 ≤ k' + 1 by omega, ↓reduceIte, smul_smul,
          Nat.succ_descFactorial_succ, Nat.cast_mul, show k' + 1 - (m + 1) = k' - m by omega]
      · simp [hmk, show ¬ m + 1 ≤ k' + 1 by omega]

private lemma polarBilinear_psiZero_zBarCoord_pow {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (r : ℕ) : polarBilinear (psiZero a F) (zBarCoord ^ r * psiZero a F) =
      if r = 0 then polarBilinear (psiZero a F) (psiZero a F) else 0 := by
  have h := polarBilinear_psiEig_psiEig ha F 1 1 0 r
  have h0 := polarBilinear_psiEig_psiEig ha F 1 1 0 0
  simp only [psiEig_zero, one_smul, Nat.zero_add, ↓reduceIte, mul_one] at h0
  rw [show psiEig a F 1 0 = psiZero a F by simp,
    show psiEig a F 1 r = zBarCoord ^ r * psiZero a F by ext z; simp [psiEig_apply]] at h
  simpa [h0] using h

private lemma polarBilinear_bpOp_pow_zBarCoord_pow_psiZero {a : ℂ} (ha : 0 < a.re)
    (F : Polynomial ℂ) (k r : ℕ) :
    polarBilinear ((bpOp a F ^ r) (psiZero a F)) (zBarCoord ^ k * psiZero a F) =
      (if k = r then (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) else 0) *
        polarBilinear (psiZero a F) (psiZero a F) := by
  rw [polarBilinear_bpOp_pow_left ha r (isPolyGaussian_psiZero a F)
    (isPolyGaussian_zBarCoord_pow_mul k (isPolyGaussian_psiZero a F)),
    bmOp_pow_zBarCoord_pow_psiZero]
  by_cases hrk : r ≤ k
  · simp only [hrk, ↓reduceIte, polarBilinear_smul_right, polarBilinear_psiZero_zBarCoord_pow ha F]
    by_cases heq : k = r
    · subst heq; simp [Nat.descFactorial_self, mul_assoc]
    · simp [heq, show k - r ≠ 0 by omega]
  · simp [hrk, show k ≠ r by omega]

private lemma bmOp_quartic_bpOp_pow_psiZero (a b ω : ℂ) (m : ℕ) :
    bmOp a (quarticF b ω) ((bpOp a (quarticF b ω) ^ m) (psiZero a (quarticF b ω))) =
      -(4 * b * (m : ℂ)) • ((bpOp a (quarticF b ω) ^ (m - 1)) (psiZero a (quarticF b ω))) -
      (12 * ω * (m : ℂ)) •
        (zBarCoord ^ 2 * (bpOp a (quarticF b ω) ^ (m - 1)) (psiZero a (quarticF b ω))) -
      (12 * ω * ((m * (m - 1) : ℕ) : ℂ)) •
        (zBarCoord * (bpOp a (quarticF b ω) ^ (m - 2)) (psiZero a (quarticF b ω))) -
      (4 * ω * ((m * (m - 1) * (m - 2) : ℕ) : ℂ)) •
        ((bpOp a (quarticF b ω) ^ (m - 3)) (psiZero a (quarticF b ω))) := by
  induction m with
  | zero => rw [pow_zero, one_apply_eq_self, bmOp_psiZero]; simp
  | succ m ih =>
    let F := quarticF b ω; let B := bpOp a F; let Bm := bmOp a F; let Ψ₀ := psiZero a F
    have hcomm : Bm (B ((B ^ m) Ψ₀)) = -(4 * b) • ((B ^ m) Ψ₀) -
        (12 * ω) • (zBarCoord ^ 2 * (B ^ m) Ψ₀) + B (Bm ((B ^ m) Ψ₀)) := by
      have hl := congrArg (· ((B ^ m) Ψ₀)) (lie_bmOp_bpOp_quartic_zBarCoord a b ω)
      rw [Ring.lie_def] at hl
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
        mulOp_apply] at hl
      have hl' := eq_add_of_sub_eq hl; change Bm (B ((B ^ m) Ψ₀)) = _ at hl'
      rw [hl']; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
      ring
    have hBz1 (f : SmoothPlane) : B (zBarCoord * f) = zBarCoord * B f + f := by
      simpa only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_smul] using
        bpOp_zBarCoord_pow_mul a F 1 f
    have hBz2 (f : SmoothPlane) : B (zBarCoord ^ 2 * f) =
        zBarCoord ^ 2 * B f + (2 : ℂ) • (zBarCoord * f) := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using bpOp_zBarCoord_pow_mul a F 2 f
    have hsucc (k : ℕ) : bpOp a F ((bpOp a F ^ k) Ψ₀) = (B ^ (k + 1)) Ψ₀ := by
      rw [← mul_apply_eq_comp (bpOp a F), ← pow_succ']
    rw [pow_succ', mul_apply_eq_comp]; change Bm (B ((B ^ m) Ψ₀)) = _
    rw [hcomm]; change _ + B (bmOp a F ((bpOp a F ^ m) Ψ₀)) = _
    rw [ih]; simp only [map_sub, map_smul, hBz2, hBz1]
    rcases m with _ | _ | _ | k <;>
      [simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_smul, sub_zero, Nat.zero_add,
         Nat.sub_self, Nat.cast_one, mul_one, pow_zero, one_apply_eq_self];
       simp only [Nat.zero_add, Nat.sub_self, pow_zero, one_apply_eq_self, Nat.cast_one, mul_one,
         Nat.reduceSub, Nat.cast_zero, mul_zero, zero_smul, sub_zero, pow_one, Nat.reduceAdd,
         Nat.cast_ofNat];
       (simp only [show 0 + 1 + 1 = 2 by rfl, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat,
          Nat.cast_zero, mul_zero, zero_smul, sub_zero]
        rw [show B = bpOp a F from rfl, hsucc 1, hsucc 0]);
       (simp only [show k + 1 + 1 + 1 + 1 - 1 = k + 3 by omega,
          show k + 1 + 1 + 1 + 1 - 2 = k + 2 by omega, show k + 1 + 1 + 1 + 1 - 3 = k + 1 by omega,
          show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega,
          show k + 1 + 1 + 1 - 3 = k by omega]
        rw [show B = bpOp a F from rfl, hsucc (k + 2), hsucc (k + 1), hsucc k])] <;>
      (ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
        SmoothPlane.coe_zero]; push_cast; ring)

/-- Exact evaluation of `polarBilinear (\bar z^k (B⁺)^m Ψ₀) ((B⁺)^n Ψ₀)` via `quarticKernel`. -/
theorem polarBilinear_zBarCoord_pow_quartic_bpOp_pow {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (k m n : ℕ) :
    polarBilinear (zBarCoord ^ k * (bpOp a (quarticF b ω) ^ m) (psiZero a (quarticF b ω)))
      ((bpOp a (quarticF b ω) ^ n) (psiZero a (quarticF b ω))) =
      quarticKernel b ω k m n *
        polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) := by
  induction n generalizing k m with
  | zero =>
    have hswap : polarBilinear (zBarCoord ^ k * (bpOp a (quarticF b ω) ^ m)
        (psiZero a (quarticF b ω))) (psiZero a (quarticF b ω)) =
        polarBilinear ((bpOp a (quarticF b ω) ^ m) (psiZero a (quarticF b ω)))
          (zBarCoord ^ k * psiZero a (quarticF b ω)) := by
      simp only [polarBilinear_def, SmoothPlane.coe_mul]; congr 1; ext z; ring
    rw [pow_zero, one_apply_eq_self, hswap,
      polarBilinear_bpOp_pow_zBarCoord_pow_psiZero ha (quarticF b ω) k m, quarticKernel_zero_right]
  | succ n ih => cases m with
    | zero =>
      rw [pow_zero, one_apply_eq_self, polarBilinear_symm,
        polarBilinear_bpOp_pow_zBarCoord_pow_psiZero ha (quarticF b ω) k (n + 1),
        quarticKernel_zero_mid]
    | succ m =>
      let F := quarticF b ω; let B := bpOp a F; let Ψ₀ := psiZero a F
      have hpg (k' m' : ℕ) := isPolyGaussian_zBarCoord_pow_mul k'
        (isPolyGaussian_bpOp_pow m' (isPolyGaussian_psiZero a F))
      have hpg_R := isPolyGaussian_bpOp_pow (a := a) (F := F) n (isPolyGaussian_psiZero a F)
      have hs (c : ℂ) (k' m' : ℕ) := isPolyGaussian_smul c (hpg k' m')
      have hmove : polarBilinear (zBarCoord ^ k * (B ^ (m + 1)) Ψ₀) ((B ^ (n + 1)) Ψ₀) =
          -polarBilinear (bmOp a F (zBarCoord ^ k * (B ^ (m + 1)) Ψ₀)) ((B ^ n) Ψ₀) := by
        rw [pow_succ' B n, mul_apply_eq_comp B, polarBilinear_symm _ (B _),
          polarBilinear_bpOp_left ha hpg_R (hpg k (m + 1)), polarBilinear_symm]
      have hmul2 (f : SmoothPlane) : zBarCoord ^ k * (zBarCoord ^ 2 * f) =
          zBarCoord ^ (k + 2) * f := by rw [← mul_assoc, ← pow_add]
      have hmul1 (f : SmoothPlane) : zBarCoord ^ k * (zBarCoord * f) =
          zBarCoord ^ (k + 1) * f := by rw [← mul_assoc, ← pow_succ]
      rw [hmove, bmOp_zBarCoord_pow_mul, bmOp_quartic_bpOp_pow_psiZero]
      simp only [mul_sub, mul_smul_comm, hmul2, hmul1, Nat.add_sub_cancel]
      change -polarBilinear ((k : ℂ) • (zBarCoord ^ (k - 1) * (B ^ (m + 1)) Ψ₀) +
          (-(4 * b * ((m + 1 : ℕ) : ℂ)) • (zBarCoord ^ k * (B ^ m) Ψ₀) -
            (12 * ω * ((m + 1 : ℕ) : ℂ)) • (zBarCoord ^ (k + 2) * (B ^ m) Ψ₀) -
            (12 * ω * (((m + 1) * m : ℕ) : ℂ)) • (zBarCoord ^ (k + 1) * (B ^ (m + 1 - 2)) Ψ₀) -
            (4 * ω * (((m + 1) * m * (m + 1 - 2) : ℕ) : ℂ)) •
              (zBarCoord ^ k * (B ^ (m + 1 - 3)) Ψ₀))) ((B ^ n) Ψ₀) = _
      rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega,
        polarBilinear_add_left ha (hs _ _ _) (isPolyGaussian_sub (isPolyGaussian_sub
          (isPolyGaussian_sub (hs _ _ _) (hs _ _ _)) (hs _ _ _)) (hs _ _ _)) hpg_R,
        polarBilinear_sub_left ha (isPolyGaussian_sub (isPolyGaussian_sub (hs _ _ _) (hs _ _ _))
          (hs _ _ _)) (hs _ _ _) hpg_R,
        polarBilinear_sub_left ha (isPolyGaussian_sub (hs _ _ _) (hs _ _ _)) (hs _ _ _) hpg_R,
        polarBilinear_sub_left ha (hs _ _ _) (hs _ _ _) hpg_R,
        polarBilinear_smul_left, polarBilinear_smul_left, polarBilinear_smul_left,
        polarBilinear_smul_left, polarBilinear_smul_left, ih (k - 1) (m + 1), ih k m, ih (k + 2) m,
        ih (k + 1) (m - 1), ih k (m - 2), quarticKernel_succ_succ]; ring

/-- Parity vanishing: `quarticKernel b ω k m n = 0` whenever `k + m + n` is odd. -/
theorem quarticKernel_eq_zero_of_odd (b ω : ℂ) {k m n : ℕ} (h : Odd (k + m + n)) :
    quarticKernel b ω k m n = 0 := by
  induction n generalizing k m with
  | zero => rw [quarticKernel_zero_right]; rcases h with ⟨t, ht⟩; simp [show k ≠ m by omega]
  | succ n ih =>
    cases m with
    | zero => rw [quarticKernel_zero_mid]; rcases h with ⟨t, ht⟩; simp [show k ≠ n + 1 by omega]
    | succ m =>
      rw [quarticKernel_succ_succ]; rcases h with ⟨t, ht⟩
      rw [ih (k := k) (m := m) ⟨t - 1, by omega⟩, ih (k := k + 2) (m := m) ⟨t, by omega⟩]
      have h3 : 12 * ω * (((m + 1) * m : ℕ) : ℂ) * quarticKernel b ω (k + 1) (m - 1) n = 0 := by
        cases m with | zero => simp | succ m' =>
          rw [Nat.add_sub_cancel, ih (k := k + 1) (m := m') ⟨t - 1, by omega⟩, mul_zero]
      have h4 : 4 * ω * (((m + 1) * m * (m - 1) : ℕ) : ℂ) * quarticKernel b ω k (m - 2) n = 0 := by
        rcases m with _ | _ | m' <;> [simp; simp;
          (rw [show m' + 1 + 1 - 2 = m' by omega, ih (k := k) (m := m') ⟨t - 2, by omega⟩]; ring)]
      have h5 : (k : ℂ) * quarticKernel b ω (k - 1) (m + 1) n = 0 := by
        cases k with | zero => simp | succ k' =>
          rw [Nat.add_sub_cancel, ih (k := k') (m := m + 1) ⟨t - 1, by omega⟩, mul_zero]
      rw [h3, h4, h5]; ring

/-- Degree bound vanishing: `quarticKernel b ω k m n = 0` when `m + 3 * n < k`. -/
theorem quarticKernel_eq_zero_of_lt_left (b ω : ℂ) {k m n : ℕ} (h : m + 3 * n < k) :
    quarticKernel b ω k m n = 0 := by
  induction n generalizing k m with
  | zero => rw [quarticKernel_zero_right]; simp [show k ≠ m by omega]
  | succ n ih => cases m with
    | zero => rw [quarticKernel_zero_mid]; simp [show k ≠ n + 1 by omega]
    | succ m => rw [quarticKernel_succ_succ, ih (by omega), ih (by omega), ih (by omega),
        ih (by omega), ih (by omega)]; ring

/-- Degree bound vanishing: `quarticKernel b ω k m n = 0` when `k + 3 * n < m`. -/
theorem quarticKernel_eq_zero_of_lt_right (b ω : ℂ) {k m n : ℕ} (h : k + 3 * n < m) :
    quarticKernel b ω k m n = 0 := by
  induction n generalizing k m with
  | zero => rw [quarticKernel_zero_right]; simp [show k ≠ m by omega]
  | succ n ih => cases m with
    | zero => omega
    | succ m => rw [quarticKernel_succ_succ, ih (by omega), ih (by omega), ih (by omega),
        ih (by omega), ih (by omega)]; ring

/-- Symmetry of `quarticKernel b ω 0 u v` in `u` and `v`. -/
theorem quarticKernel_zero_symm (b ω : ℂ) (u v : ℕ) :
    quarticKernel b ω 0 u v = quarticKernel b ω 0 v u := by
  have hL := polarBilinear_zBarCoord_pow_quartic_bpOp_pow (a := 1) (by norm_num) b ω 0 u v
  have hR := polarBilinear_zBarCoord_pow_quartic_bpOp_pow (a := 1) (by norm_num) b ω 0 v u
  simp only [pow_zero, one_mul] at hL hR; rw [polarBilinear_symm] at hL
  have hne : polarBilinear (psiZero 1 (quarticF b ω)) (psiZero 1 (quarticF b ω)) ≠ 0 := by
    rw [polarBilinear_quartic_psiZero_self (by norm_num)]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  exact mul_right_cancel₀ hne (by rw [← hL, hR])

/-- Closed-form table for `quarticKernel b ω 0 u v` when `0 ≤ u, v ≤ 5`. -/
theorem quarticKernel_zero_table (b ω : ℂ) {u v : ℕ} (hu : u ≤ 5) (hv : v ≤ 5) :
    quarticKernel b ω 0 u v =
      match u, v with
      | 0, 0 => 1 | 1, 1 => 4 * b | 1, 3 => 24 * ω | 3, 1 => 24 * ω
      | 2, 2 => 8 * (4 * b ^ 2 + 3 * ω) | 2, 4 => 768 * b * ω | 4, 2 => 768 * b * ω
      | 3, 3 => 96 * b * (4 * b ^ 2 + 9 * ω)
      | 3, 5 => 5760 * ω * (4 * b ^ 2 + 3 * ω) | 5, 3 => 5760 * ω * (4 * b ^ 2 + 3 * ω)
      | 4, 4 => 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2)
      | 5, 5 => 7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2)
      | _, _ => 0 := by
  have k011 : quarticKernel b ω 0 1 1 = 4 * b := by simp [quarticKernel_succ_succ]
  have k031 : quarticKernel b ω 0 3 1 = 24 * ω := by simp [quarticKernel_succ_succ]; ring
  have k121 : quarticKernel b ω 1 2 1 = -8 * b := by simp [quarticKernel_succ_succ]; ring
  have k231 : quarticKernel b ω 2 3 1 = 24 * b := by simp [quarticKernel_succ_succ]; ring
  have k022 : quarticKernel b ω 0 2 2 = 8 * (4 * b ^ 2 + 3 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k042 : quarticKernel b ω 0 4 2 = 768 * b * ω := by
    rw [quarticKernel_succ_succ, k031, k231, k121, k011]; ring
  have k112 : quarticKernel b ω 1 1 2 = -8 * b := by simp [quarticKernel_succ_succ]; ring
  have k132 : quarticKernel b ω 1 3 2 = -24 * (4 * b ^ 2 + 5 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k222 : quarticKernel b ω 2 2 2 = 32 * b := by simp [quarticKernel_succ_succ]; ring
  have k332 : quarticKernel b ω 3 3 2 = -144 * b := by simp [quarticKernel_succ_succ]; ring
  have k013 : quarticKernel b ω 0 1 3 = 24 * ω := by simp [quarticKernel_succ_succ]; ring
  have k033 : quarticKernel b ω 0 3 3 = 96 * b * (4 * b ^ 2 + 9 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k123 : quarticKernel b ω 1 2 3 = -24 * (4 * b ^ 2 + 5 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k143 : quarticKernel b ω 1 4 3 = -384 * b * (4 * b ^ 2 + 15 * ω) := by
    rw [quarticKernel_succ_succ, k132, k332, k222, k112, k042]; ring
  have k213 : quarticKernel b ω 2 1 3 = 24 * b := by simp [quarticKernel_succ_succ]; ring
  have k233 : quarticKernel b ω 2 3 3 = 144 * (4 * b ^ 2 + 5 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k323 : quarticKernel b ω 3 2 3 = -144 * b := by simp [quarticKernel_succ_succ]; ring
  have k433 : quarticKernel b ω 4 3 3 = 864 * b := by simp [quarticKernel_succ_succ]; ring
  have k024 : quarticKernel b ω 0 2 4 = 768 * b * ω := by simp [quarticKernel_succ_succ]; ring
  have k044 : quarticKernel b ω 0 4 4 = 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2) := by
    rw [quarticKernel_succ_succ, k033, k233, k123, k013]; ring
  have k134 : quarticKernel b ω 1 3 4 = -384 * b * (4 * b ^ 2 + 15 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k244 : quarticKernel b ω 2 4 4 = 3072 * b * (4 * b ^ 2 + 15 * ω) := by
    rw [quarticKernel_succ_succ, k233, k433, k323, k213, k143]; ring
  have k015 : quarticKernel b ω 0 1 5 = 0 := by simp [quarticKernel_succ_succ]
  have k035 : quarticKernel b ω 0 3 5 = 5760 * ω * (4 * b ^ 2 + 3 * ω) := by
    simp [quarticKernel_succ_succ]; ring
  have k055 : quarticKernel b ω 0 5 5 =
      7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2) := by
    rw [quarticKernel_succ_succ, k044, k244, k134, k024]; ring
  have hodd : ∀ x y : ℕ, (x + y) % 2 = 1 → quarticKernel b ω 0 x y = 0 := fun x y h ↦
    quarticKernel_eq_zero_of_odd b ω (Nat.odd_iff.mpr (by simpa using h))
  interval_cases u <;> interval_cases v <;>
    (simp only; first
      | (simp [quarticKernel_zero_symm]; done)
      | exact k011 | exact k031 | (rw [quarticKernel_zero_symm]; exact k031)
      | exact k015 | (rw [quarticKernel_zero_symm]; exact k015)
      | exact k022 | exact k042 | (rw [quarticKernel_zero_symm]; exact k042)
      | exact k033 | exact k035 | (rw [quarticKernel_zero_symm]; exact k035)
      | exact k044 | exact k055 | exact hodd _ _ rfl)

/-- Exact `(0..5, 0..5)` inner-product table for `polarBilinear ((B⁺)^u Ψ₀) ((B⁺)^v Ψ₀)`
in the quartic model when `0 < a.re`. -/
theorem polarBilinear_quartic_bpOp_pow_table {a : ℂ} (ha : 0 < a.re) (b ω : ℂ) {u v : ℕ}
    (hu : u ≤ 5) (hv : v ≤ 5) :
    polarBilinear ((bpOp a (quarticF b ω) ^ u) (psiZero a (quarticF b ω)))
      ((bpOp a (quarticF b ω) ^ v) (psiZero a (quarticF b ω))) =
      (match u, v with
      | 0, 0 => 1 | 1, 1 => 4 * b | 1, 3 => 24 * ω | 3, 1 => 24 * ω
      | 2, 2 => 8 * (4 * b ^ 2 + 3 * ω) | 2, 4 => 768 * b * ω | 4, 2 => 768 * b * ω
      | 3, 3 => 96 * b * (4 * b ^ 2 + 9 * ω)
      | 3, 5 => 5760 * ω * (4 * b ^ 2 + 3 * ω) | 5, 3 => 5760 * ω * (4 * b ^ 2 + 3 * ω)
      | 4, 4 => 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2)
      | 5, 5 => 7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2)
      | _, _ => 0) * ((Real.pi : ℂ) / (2 * a)) := by
  have h := polarBilinear_zBarCoord_pow_quartic_bpOp_pow ha b ω 0 u v
  simp only [pow_zero, one_mul, polarBilinear_quartic_psiZero_self ha b ω,
    quarticKernel_zero_table b ω hu hv] at h
  exact h

/-- Exact `polarBilinear` pairing of any two quartic ladder words `quarticWord a b ω i j` and
`quarticWord a b ω i' j'` when `0 < a.re`. -/
theorem polarBilinear_quarticWord_eq {a : ℂ} (ha : 0 < a.re) (b ω : ℂ) (i j i' j' : ℕ) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') =
      if i' ≤ j ∧ i ≤ j' then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          quarticKernel b ω 0 (j - i') (j' - i) * ((Real.pi : ℂ) / (2 * a))
      else 0 := by
  simp only [quarticWord_def]
  rw [polarBilinear_apOp_pow_bpOp_pow ha (quarticF b ω) i j i' j']
  split_ifs with h
  · have hk := polarBilinear_zBarCoord_pow_quartic_bpOp_pow ha b ω 0 (j - i') (j' - i)
    simp only [pow_zero, one_mul, polarBilinear_quartic_psiZero_self ha b ω] at hk
    rw [hk]; ring
  · rfl

lemma polarBilinear_quarticWord_eq_zero_of_lt_left {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {i j i' j' : ℕ} (h : j < i') :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') = 0 := by
  rw [polarBilinear_quarticWord_eq ha]; simp [not_le.mpr h]

lemma polarBilinear_quarticWord_eq_zero_of_lt_right {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {i j i' j' : ℕ} (h : j' < i) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') = 0 := by
  rw [polarBilinear_quarticWord_eq ha]; simp [not_le.mpr h]

/-! ### Explicit associated functions for `n = 1, 2, 3` (eqs. (4.5), (4.8)-(4.12)) -/

/-- First excited eigenfunction `Ψ_{1,0} = c \bar z Ψ₀` of the quartic oscillator. -/
noncomputable def quarticPsi10 (a b ω c : ℂ) : SmoothPlane := psiEig a (quarticF b ω) c 1

/-- First associated function `Ψ_{1,1}` of the quartic oscillator (eq. (4.5)). -/
noncomputable def quarticPsi11 (a b ω c : ℂ) : SmoothPlane :=
  (c / (16 * a * b)) •
    ((b / a) • quarticWord a b ω 1 0 - quarticWord a b ω 0 1 +
      ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 3 0)

/-- Second excited eigenfunction `Ψ_{2,0} = c \bar z² Ψ₀` of the quartic oscillator. -/
noncomputable def quarticPsi20 (a b ω c : ℂ) : SmoothPlane := psiEig a (quarticF b ω) c 2

/-- Associated function `Ψ_{2,1}` of the quartic oscillator (eq. (4.8)). -/
noncomputable def quarticPsi21 (a b ω c : ℂ) : SmoothPlane :=
  (c / (32 * a ^ 2 * b)) •
    (((3 * ω - 4 * b ^ 2) / (4 * a * b)) • quarticWord a b ω 2 0 +
      quarticWord a b ω 1 1 - ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 4 0)

/-- Associated function `Ψ_{2,2}` of the quartic oscillator (eq. (4.9)). -/
noncomputable def quarticPsi22 (a b ω c : ℂ) : SmoothPlane :=
  (c / (32 * a ^ 2 * b)) •
    ((-((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2)) / (256 * a ^ 2 * b ^ 3)) •
        quarticWord a b ω 2 0 -
      ((3 * ω + 4 * b ^ 2) / (32 * a * b ^ 2)) • quarticWord a b ω 1 1 +
      (1 / (16 * b)) • quarticWord a b ω 0 2 +
      ((3 * ω * (3 * ω + 4 * b ^ 2)) / (128 * a ^ 4 * b ^ 2)) • quarticWord a b ω 4 0 -
      ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 3 1 +
      ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 6 0)

/-- Third excited eigenfunction `Ψ_{3,0} = c \bar z³ Ψ₀` of the quartic oscillator. -/
noncomputable def quarticPsi30 (a b ω c : ℂ) : SmoothPlane := psiEig a (quarticF b ω) c 3

/-- Associated function `Ψ_{3,1}` of the quartic oscillator (eq. (4.10)). -/
noncomputable def quarticPsi31 (a b ω c : ℂ) : SmoothPlane :=
  (c / (64 * a ^ 3 * b)) •
    (-((3 * ω - 2 * b ^ 2) / (2 * a * b)) • quarticWord a b ω 3 0 -
      quarticWord a b ω 2 1 + ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 5 0)

/-- Associated function `Ψ_{3,2}` of the quartic oscillator (eq. (4.11)). -/
noncomputable def quarticPsi32 (a b ω c : ℂ) : SmoothPlane :=
  (c / (64 * a ^ 3 * b)) •
    (((3 * ω * (3 * ω + 2 * b ^ 2) - 4 * b ^ 4) / (64 * a ^ 2 * b ^ 3)) •
        quarticWord a b ω 3 0 +
      (1 / (8 * a)) • quarticWord a b ω 2 1 - (1 / (16 * b)) • quarticWord a b ω 1 2 -
      ((3 * ω) / (32 * a ^ 4)) • quarticWord a b ω 5 0 +
      ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 4 1 -
      ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 7 0)

/-- Associated function `Ψ_{3,3}` of the quartic oscillator (eq. (4.12)). -/
noncomputable def quarticPsi33 (a b ω c : ℂ) : SmoothPlane :=
  (c / (64 * a ^ 3 * b)) •
    (-(ω / (64 * a * b ^ 2)) • quarticWord a b ω 1 0 -
      ((81 * ω ^ 3 - 8 * b ^ 6) / (3072 * a ^ 3 * b ^ 5)) • quarticWord a b ω 3 0 -
      ((3 * ω * (3 * ω + 2 * b ^ 2) + 4 * b ^ 4) / (512 * a ^ 2 * b ^ 4)) •
        quarticWord a b ω 2 1 +
      ((3 * ω + 2 * b ^ 2) / (256 * a * b ^ 3)) • quarticWord a b ω 1 2 -
      (1 / (384 * b ^ 2)) • quarticWord a b ω 0 3 +
      ((3 * ω * (3 * ω * (3 * ω + 2 * b ^ 2) + 4 * b ^ 4)) / (2048 * a ^ 5 * b ^ 4)) •
        quarticWord a b ω 5 0 -
      ((3 * ω * (3 * ω + 2 * b ^ 2)) / (512 * a ^ 4 * b ^ 3)) • quarticWord a b ω 4 1 +
      ((3 * ω) / (512 * a ^ 3 * b ^ 2)) • quarticWord a b ω 3 2 +
      ((9 * ω ^ 2 * (3 * ω + 2 * b ^ 2)) / (4096 * a ^ 7 * b ^ 3)) • quarticWord a b ω 7 0 -
      ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)) • quarticWord a b ω 6 1 +
      ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)) • quarticWord a b ω 9 0)

/-- Unified Jordan-basis state `Ψ_{n, m}` for the quartic anharmonic oscillator (`n ≤ 3`). -/
noncomputable def quarticPsi (a b ω c : ℂ) : ℕ → ℕ → SmoothPlane
  | 0, 0 => psiEig a (quarticF b ω) c 0
  | 1, 0 => quarticPsi10 a b ω c
  | 1, 1 => quarticPsi11 a b ω c
  | 2, 0 => quarticPsi20 a b ω c
  | 2, 1 => quarticPsi21 a b ω c
  | 2, 2 => quarticPsi22 a b ω c
  | 3, 0 => quarticPsi30 a b ω c
  | 3, 1 => quarticPsi31 a b ω c
  | 3, 2 => quarticPsi32 a b ω c
  | 3, 3 => quarticPsi33 a b ω c
  | _, _ => 0

@[simp] lemma quarticPsi_zero_zero (a b ω c : ℂ) :
    quarticPsi a b ω c 0 0 = psiEig a (quarticF b ω) c 0 := by rw [quarticPsi]
@[simp] lemma quarticPsi_one_zero (a b ω c : ℂ) :
    quarticPsi a b ω c 1 0 = quarticPsi10 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_one_one (a b ω c : ℂ) :
    quarticPsi a b ω c 1 1 = quarticPsi11 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_two_zero (a b ω c : ℂ) :
    quarticPsi a b ω c 2 0 = quarticPsi20 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_two_one (a b ω c : ℂ) :
    quarticPsi a b ω c 2 1 = quarticPsi21 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_two_two (a b ω c : ℂ) :
    quarticPsi a b ω c 2 2 = quarticPsi22 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_three_zero (a b ω c : ℂ) :
    quarticPsi a b ω c 3 0 = quarticPsi30 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_three_one (a b ω c : ℂ) :
    quarticPsi a b ω c 3 1 = quarticPsi31 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_three_two (a b ω c : ℂ) :
    quarticPsi a b ω c 3 2 = quarticPsi32 a b ω c := by rw [quarticPsi]
@[simp] lemma quarticPsi_three_three (a b ω c : ℂ) :
    quarticPsi a b ω c 3 3 = quarticPsi33 a b ω c := by rw [quarticPsi]

lemma quarticPsi10_eq_psiEig (a b ω c : ℂ) :
    quarticPsi10 a b ω c = psiEig a (quarticF b ω) c 1 := by rfl
lemma quarticPsi20_eq_psiEig (a b ω c : ℂ) :
    quarticPsi20 a b ω c = psiEig a (quarticF b ω) c 2 := by rfl
lemma quarticPsi30_eq_psiEig (a b ω c : ℂ) :
    quarticPsi30 a b ω c = psiEig a (quarticF b ω) c 3 := by rfl

private lemma psiEig_quartic_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) (n : ℕ) :
    psiEig a (quarticF b ω) c n = (c / (-2 * a) ^ n) • quarticWord a b ω n 0 := by
  have ha2 : (-2 * a) ^ n ≠ 0 := pow_ne_zero n (mul_ne_zero (by norm_num) ha)
  ext z; simp only [psiEig_apply, quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow, zBarCoord_apply]
  field_simp [ha2]

lemma quarticPsi10_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) :
    quarticPsi10 a b ω c = (-c / (2 * a)) • quarticWord a b ω 1 0 := by
  rw [quarticPsi10_eq_psiEig, psiEig_quartic_eq_quarticWord ha]; congr 1; ring
lemma quarticPsi20_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) :
    quarticPsi20 a b ω c = (c / (4 * a ^ 2)) • quarticWord a b ω 2 0 := by
  rw [quarticPsi20_eq_psiEig, psiEig_quartic_eq_quarticWord ha]; congr 1; ring
lemma quarticPsi30_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) :
    quarticPsi30 a b ω c = (-c / (8 * a ^ 3)) • quarticWord a b ω 3 0 := by
  rw [quarticPsi30_eq_psiEig, psiEig_quartic_eq_quarticWord ha]; congr 1; ring

lemma isPolyGaussian_quarticPsi (a b ω c : ℂ) (n m : ℕ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi a b ω c n m) := by
  rcases n with _ | _ | _ | _ | n <;> rcases m with _ | _ | _ | _ | m <;>
    dsimp [quarticPsi, quarticPsi10, quarticPsi11, quarticPsi20, quarticPsi21, quarticPsi22,
      quarticPsi30, quarticPsi31, quarticPsi32, quarticPsi33] <;>
    repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
      apply isPolyGaussian_smul | exact isPolyGaussian_psiEig _ _ _ _ |
      exact isPolyGaussian_quarticWord _ _ _ _ _ | exact isPolyGaussian_zero _ _)

/-- Eigenvalue equations `H Ψ_{n,0} = E_n Ψ_{n,0}` for `quarticPsi`. -/
theorem hamiltonianOp_quarticPsi_zero (a b ω c : ℂ) (n : ℕ) :
    hamiltonianOp a (quarticF b ω) (quarticPsi a b ω c n 0) =
      energyLevel a n • quarticPsi a b ω c n 0 := by
  rcases n with _ | _ | _ | _ | n <;>
    simp only [quarticPsi, quarticPsi10, quarticPsi20, quarticPsi30, hamiltonianOp_psiEig,
      map_zero, smul_zero]

private noncomputable def evalWordList (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) : SmoothPlane :=
  (ts.map fun t ↦ t.1 • quarticWord a b ω t.2.1 t.2.2).sum

private lemma isPolyGaussian_evalWordList (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) :
    IsPolyGaussian a (quarticF b ω) (evalWordList a b ω ts) := by
  induction ts with | nil => simpa [evalWordList] using isPolyGaussian_zero a _ | cons t ts ih =>
    simpa [evalWordList] using
      isPolyGaussian_add (isPolyGaussian_smul t.1 (isPolyGaussian_quarticWord a b ω t.2.1 t.2.2)) ih

private lemma polarBilinear_evalWordList_left {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (ts : List (ℂ × ℕ × ℕ)) {g : SmoothPlane} (hg : IsPolyGaussian a (quarticF b ω) g) :
    polarBilinear (evalWordList a b ω ts) g =
      (ts.map fun t ↦ t.1 * polarBilinear (quarticWord a b ω t.2.1 t.2.2) g).sum := by
  induction ts with | nil => simp [evalWordList] | cons t ts ih =>
    change polarBilinear (t.1 • quarticWord a b ω t.2.1 t.2.2 + evalWordList a b ω ts) g = _
    rw [polarBilinear_add_left ha (isPolyGaussian_smul _ (isPolyGaussian_quarticWord _ _ _ _ _))
      (isPolyGaussian_evalWordList a b ω ts) hg, polarBilinear_smul_left, ih]; rfl

private lemma polarBilinear_evalWordList_right {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {f : SmoothPlane} (hf : IsPolyGaussian a (quarticF b ω) f) (ts : List (ℂ × ℕ × ℕ)) :
    polarBilinear f (evalWordList a b ω ts) =
      (ts.map fun t ↦ t.1 * polarBilinear f (quarticWord a b ω t.2.1 t.2.2)).sum := by
  rw [polarBilinear_symm, polarBilinear_evalWordList_left ha b ω ts hf]
  congr 1; exact List.map_congr_left fun t _ ↦ by rw [polarBilinear_symm]

private lemma quarticWord_linear_indep_1_3 {a : ℂ} (ha : a ≠ 0) (b ω c₁ c₃ : ℂ)
    (h : c₁ • quarticWord a b ω 1 0 + c₃ • quarticWord a b ω 3 0 = 0) : c₁ = 0 ∧ c₃ = 0 := by
  have hval (z : ℂ) : (c₁ * (-2 * a) * conj z + c₃ * (-2 * a) ^ 3 * conj z ^ 3) *
      psiZero a (quarticF b ω) z = 0 := by
    have hz := congrArg (· z) h
    simp only [quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero, SmoothPlane.coe_add,
      SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow, zBarCoord_apply,
      SmoothPlane.coe_zero] at hz
    linear_combination hz
  have hne (z : ℂ) : psiZero a (quarticF b ω) z ≠ 0 := by simp [psiZero_apply, Complex.exp_ne_zero]
  have hz1 : c₁ * (-2 * a) + c₃ * (-2 * a) ^ 3 = 0 := by
    simpa using (mul_eq_zero.mp (hval 1)).resolve_right (hne 1)
  have hz2 : 2 * (c₁ * (-2 * a)) + 8 * (c₃ * (-2 * a) ^ 3) = 0 := by
    have h2 := (mul_eq_zero.mp (hval 2)).resolve_right (hne 2)
    rw [show (conj (2 : ℂ)) = 2 from map_ofNat _ 2] at h2; linear_combination h2
  have hc3 : c₃ * (-2 * a) ^ 3 = 0 := by linear_combination (hz2 - 2 * hz1) / 6
  have ha2 : (-2 * a) ≠ 0 := mul_ne_zero (by norm_num) ha
  exact ⟨(mul_eq_zero.mp (by linear_combination hz1 - hc3)).resolve_right ha2,
    (mul_eq_zero.mp hc3).resolve_right (pow_ne_zero 3 ha2)⟩

/-- Algebraic derivation of `quarticPsi11` (eq. (4.5)) from `(H - E_1) Ψ = Ψ_{1,0}`
and biorthogonality `⟪Ψ_{1,0} | Ψ⟫ = 1`, `⟪Ψ | Ψ⟫ = 0`. -/
theorem quartic_n1_derivation {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c μ ν ρ : ℂ) :
    let Ψ := μ • quarticWord a b ω 1 0 + ν • quarticWord a b ω 0 1 + ρ • quarticWord a b ω 3 0
    (hamiltonianOp a (quarticF b ω) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane)) Ψ =
      quarticPsi10 a b ω c →
    polarBilinear (quarticPsi10 a b ω c) Ψ = 1 → polarBilinear Ψ Ψ = 0 →
    ν = -c / (16 * a * b) ∧ ρ = -(3 * ω / (4 * a ^ 3)) * ν ∧
      c ^ 2 * polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) = 16 * a * b ∧
      μ = -(b / a) * ν ∧ Ψ = quarticPsi11 a b ω c := by
  intro Ψ hJ h10 h11
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hdiff : (8 * b * ν + c / (2 * a)) • quarticWord a b ω 1 0 +
      (8 * a * ρ + 6 * ω * ν / a ^ 2) • quarticWord a b ω 3 0 = 0 := by
    simp only [Ψ, map_add, map_smul, hamiltonianOp_sub_energyLevel_quarticWord ha_ne b ω 1,
      quarticPsi10_eq_quarticWord ha_ne] at hJ
    ext z; have hz := congrArg (· z) hJ
    simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_zero] at hz ⊢
    push_cast at hz; norm_num at hz; linear_combination hz
  obtain ⟨hν0, hρ0⟩ := quarticWord_linear_indep_1_3 ha_ne b ω _ _ hdiff
  have hν : ν = -c / (16 * a * b) := by
    field_simp [ha_ne] at hν0; field_simp [ha_ne, hb]; linear_combination hν0
  have hρ : ρ = -(3 * ω / (4 * a ^ 3)) * ν := by
    field_simp [ha_ne] at hρ0 ⊢; linear_combination hρ0 / 2
  set N₀ := polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω))
  have hN₀_eq : N₀ = (Real.pi : ℂ) / (2 * a) := polarBilinear_quartic_psiZero_self ha b ω
  have hN₀_ne : N₀ ≠ 0 :=
    hN₀_eq ▸ div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by simp [ha_ne])
  have hw10_01 : polarBilinear (quarticWord a b ω 1 0) (quarticWord a b ω 0 1) = (2 * a) * N₀ := by
    rw [polarBilinear_quarticWord_eq ha, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      quarticKernel_zero_table b ω (by decide) (by decide), hN₀_eq]; norm_num
  have hw01_01 : polarBilinear (quarticWord a b ω 0 1) (quarticWord a b ω 0 1) = (4 * b) * N₀ := by
    rw [polarBilinear_quarticWord_eq ha, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      quarticKernel_zero_table b ω (by decide) (by decide), hN₀_eq]; norm_num
  have hΨ : Ψ = evalWordList a b ω [(μ, 1, 0), (ν, 0, 1), (ρ, 3, 0)] := by
    simp [Ψ, evalWordList, add_assoc]
  have hpg_Ψ : IsPolyGaussian a (quarticF b ω) Ψ := hΨ ▸ isPolyGaussian_evalWordList a b ω _
  have hdot (i j : ℕ) : polarBilinear (quarticWord a b ω i j) Ψ =
      μ * polarBilinear (quarticWord a b ω i j) (quarticWord a b ω 1 0) +
      ν * polarBilinear (quarticWord a b ω i j) (quarticWord a b ω 0 1) +
      ρ * polarBilinear (quarticWord a b ω i j) (quarticWord a b ω 3 0) := by
    rw [hΨ, polarBilinear_evalWordList_right ha b ω (isPolyGaussian_quarticWord _ _ _ _ _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  have hc2 : c ^ 2 * N₀ = 16 * a * b := by
    rw [quarticPsi10_eq_quarticWord ha_ne, polarBilinear_smul_left, hdot, hν] at h10
    simp (disch := decide) only [polarBilinear_quarticWord_eq_zero_of_lt_left ha b ω, hw10_01]
      at h10
    field_simp [ha_ne, hb] at h10 ⊢; linear_combination h10 / 2
  have hν_ne : ν ≠ 0 := by
    have hc_ne : c ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by norm_num), zero_mul] at hc2; simp [ha_ne, hb] at hc2
    rw [hν]; exact div_ne_zero (neg_ne_zero.mpr hc_ne) (by simp [ha_ne, hb])
  have hμ : μ = -(b / a) * ν := by
    have hL : (4 * ν * (a * μ + b * ν)) * N₀ = 0 := by
      rw [← h11]; nth_rw 1 [hΨ]; rw [polarBilinear_evalWordList_left ha b ω _ hpg_Ψ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hdot]
      simp (disch := decide) only [polarBilinear_quarticWord_eq_zero_of_lt_left ha b ω,
        polarBilinear_quarticWord_eq_zero_of_lt_right ha b ω, hw10_01, hw01_01,
        polarBilinear_symm (quarticWord a b ω 0 1) (quarticWord a b ω 1 0)]; ring
    have hsum := (mul_eq_zero.mp ((mul_eq_zero.mp hL).resolve_right hN₀_ne)).resolve_left
      (mul_ne_zero (by norm_num) hν_ne)
    field_simp [ha_ne]; linear_combination hsum
  refine ⟨hν, hρ, hc2, hμ, ?_⟩
  dsimp only [Ψ]; rw [hμ, hρ, hν]
  ext z; simp only [quarticPsi11, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha_ne, hb]; ring

private lemma hW_sub_0 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 0) =
      (4 * a * ((i : ℂ) - (n : ℂ))) • quarticWord a b ω i 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW_sub_1 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 1) =
      (4 * a * (((i + 1 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 1 +
        (8 * b) • quarticWord a b ω (i + 1) 0 +
        ((6 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW_sub_2 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 2) =
      (4 * a * (((i + 2 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 2 +
        (16 * b) • quarticWord a b ω (i + 1) 1 + ((12 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 1 +
        ((24 * ω) / a) • quarticWord a b ω (i + 2) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW_sub_3 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 3) =
      (4 * a * (((i + 3 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 3 +
        (24 * b) • quarticWord a b ω (i + 1) 2 + ((18 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 2 +
        ((72 * ω) / a) • quarticWord a b ω (i + 2) 1 + (48 * ω) • quarticWord a b ω (i + 1) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

/-- Unified Jordan chain equation `(H - E_n) Ψ_{n, m+1} = Ψ_{n, m}` for `n ≤ 3` and `m < n`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ)
    {n m : ℕ} (hn : n ≤ 3) (hm : m < n) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticPsi a b ω c n (m + 1)) =
      quarticPsi a b ω c n m := by
  interval_cases n <;> interval_cases m <;>
    simp only [quarticPsi, quarticPsi10_eq_quarticWord ha, quarticPsi20_eq_quarticWord ha,
      quarticPsi30_eq_quarticWord ha, quarticPsi11, quarticPsi21, quarticPsi22, quarticPsi31,
      quarticPsi32, quarticPsi33, map_add, map_sub, map_smul, hW_sub_0 ha, hW_sub_1 ha,
      hW_sub_2 ha, hW_sub_3 ha] <;>
    (ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
     push_cast; field_simp [ha, hb]; ring)

/-- Jordan chain step `(H - E₁) Ψ_{1,1} = Ψ_{1,0}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi11 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 1 • 1) (quarticPsi11 a b ω c) =
      quarticPsi10 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 1) (m := 0) (by decide) (by decide)
/-- Jordan chain step `(H - E₂) Ψ_{2,1} = Ψ_{2,0}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi21 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 2 • 1) (quarticPsi21 a b ω c) =
      quarticPsi20 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 2) (m := 0) (by decide) (by decide)
/-- Jordan chain step `(H - E₂) Ψ_{2,2} = Ψ_{2,1}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi22 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 2 • 1) (quarticPsi22 a b ω c) =
      quarticPsi21 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 2) (m := 1) (by decide) (by decide)
/-- Jordan chain step `(H - E₃) Ψ_{3,1} = Ψ_{3,0}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi31 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 3 • 1) (quarticPsi31 a b ω c) =
      quarticPsi30 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 3) (m := 0) (by decide) (by decide)
/-- Jordan chain step `(H - E₃) Ψ_{3,2} = Ψ_{3,1}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi32 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 3 • 1) (quarticPsi32 a b ω c) =
      quarticPsi31 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 3) (m := 1) (by decide) (by decide)
/-- Jordan chain step `(H - E₃) Ψ_{3,3} = Ψ_{3,2}` for `a ≠ 0` and `b ≠ 0`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi33 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 3 • 1) (quarticPsi33 a b ω c) =
      quarticPsi32 a b ω c :=
  hamiltonianOp_sub_energyLevel_quarticPsi ha hb ω c (n := 3) (m := 2) (by decide) (by decide)

/-! ### Series representation (eqs. (4.6)–(4.7)) and coefficient table -/

/-- Numerator and denominator `(N^{(n,m)}_{i,j}, D^{(n,m)}_{i,j})` in eq. (4.7) for
`1 ≤ m ≤ n ≤ 3`, defaulting to `(0, 1)` outside the support of `Ψ_{n,m}`. -/
noncomputable def quarticND (a b ω : ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ × ℂ
  | 1, 1, 1, 0 => (b, a) | 1, 1, 0, 1 => (-1, 1) | 1, 1, 3, 0 => (3 * ω, 4 * a ^ 3)
  | 2, 1, 2, 0 => (3 * ω - 4 * b ^ 2, 4 * a * b) | 2, 1, 1, 1 => (1, 1)
  | 2, 1, 4, 0 => (-3 * ω, 4 * a ^ 3)
  | 2, 2, 2, 0 => (-((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2)), 256 * a ^ 2 * b ^ 3)
  | 2, 2, 1, 1 => (-(3 * ω + 4 * b ^ 2), 32 * a * b ^ 2) | 2, 2, 0, 2 => (1, 16 * b)
  | 2, 2, 4, 0 => (3 * ω * (3 * ω + 4 * b ^ 2), 128 * a ^ 4 * b ^ 2)
  | 2, 2, 3, 1 => (-3 * ω, 32 * a ^ 3 * b) | 2, 2, 6, 0 => (9 * ω ^ 2, 256 * a ^ 6 * b)
  | 3, 1, 3, 0 => (-(3 * ω - 2 * b ^ 2), 2 * a * b) | 3, 1, 2, 1 => (-1, 1)
  | 3, 1, 5, 0 => (3 * ω, 4 * a ^ 3)
  | 3, 2, 3, 0 => (3 * ω * (3 * ω + 2 * b ^ 2) - 4 * b ^ 4, 64 * a ^ 2 * b ^ 3)
  | 3, 2, 2, 1 => (1, 8 * a) | 3, 2, 1, 2 => (-1, 16 * b)
  | 3, 2, 5, 0 => (-3 * ω, 32 * a ^ 4) | 3, 2, 4, 1 => (3 * ω, 32 * a ^ 3 * b)
  | 3, 2, 7, 0 => (-9 * ω ^ 2, 256 * a ^ 6 * b)
  | 3, 3, 1, 0 => (-ω, 64 * a * b ^ 2)
  | 3, 3, 3, 0 => (-(81 * ω ^ 3 - 8 * b ^ 6), 3072 * a ^ 3 * b ^ 5)
  | 3, 3, 2, 1 => (-(3 * ω * (3 * ω + 2 * b ^ 2) + 4 * b ^ 4), 512 * a ^ 2 * b ^ 4)
  | 3, 3, 1, 2 => (3 * ω + 2 * b ^ 2, 256 * a * b ^ 3) | 3, 3, 0, 3 => (-1, 384 * b ^ 2)
  | 3, 3, 5, 0 => (3 * ω * (3 * ω * (3 * ω + 2 * b ^ 2) + 4 * b ^ 4), 2048 * a ^ 5 * b ^ 4)
  | 3, 3, 4, 1 => (-3 * ω * (3 * ω + 2 * b ^ 2), 512 * a ^ 4 * b ^ 3)
  | 3, 3, 3, 2 => (3 * ω, 512 * a ^ 3 * b ^ 2)
  | 3, 3, 7, 0 => (9 * ω ^ 2 * (3 * ω + 2 * b ^ 2), 4096 * a ^ 7 * b ^ 3)
  | 3, 3, 6, 1 => (-9 * ω ^ 2, 2048 * a ^ 6 * b ^ 2)
  | 3, 3, 9, 0 => (9 * ω ^ 3, 8192 * a ^ 9 * b ^ 2)
  | _, _, _, _ => (0, 1)

/-- Numerator `N^{(n,m)}_{i,j}` in eq. (4.7). -/
noncomputable def quarticNum (a b ω : ℂ) (n m i j : ℕ) : ℂ := (quarticND a b ω n m i j).1

/-- Denominator `D^{(n,m)}_{i,j}` in eq. (4.7). -/
noncomputable def quarticDenom (a b ω : ℂ) (n m i j : ℕ) : ℂ := (quarticND a b ω n m i j).2

/-- Coefficient `α^{(n,m)}_{i,j} = (c / (2^{n+3} a^n b)) (N / D)` in eq. (4.7). -/
noncomputable def quarticAlpha (a b ω c : ℂ) (n m i j : ℕ) : ℂ :=
  (c / (2 ^ (n + 3) * a ^ n * b)) * (quarticNum a b ω n m i j / quarticDenom a b ω n m i j)

/-- Double-sum expansion of `Ψ_{n, m}` matching eq. (4.6). -/
noncomputable def quarticAnsatzSum (a b ω c : ℂ) (n m : ℕ) : SmoothPlane :=
  (if 3 ≤ m then
      ∑ i ∈ Finset.Icc (n - m + 1) (n - 2),
        quarticAlpha a b ω c n m i (n - 2 - i) • quarticWord a b ω i (n - 2 - i)
    else 0) +
    ∑ k ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.Icc (3 * k + n - m) (n + 2 * k),
        quarticAlpha a b ω c n m i (n + 2 * k - i) • quarticWord a b ω i (n + 2 * k - i)

lemma quarticNum_def (a b ω : ℂ) (n m i j : ℕ) :
    quarticNum a b ω n m i j = (quarticND a b ω n m i j).1 := by rfl

lemma quarticDenom_def (a b ω : ℂ) (n m i j : ℕ) :
    quarticDenom a b ω n m i j = (quarticND a b ω n m i j).2 := by rfl

lemma quarticAlpha_def (a b ω c : ℂ) (n m i j : ℕ) :
    quarticAlpha a b ω c n m i j =
      (c / (2 ^ (n + 3) * a ^ n * b)) *
        (quarticNum a b ω n m i j / quarticDenom a b ω n m i j) := by rfl

lemma quarticAnsatzSum_def (a b ω c : ℂ) (n m : ℕ) :
    quarticAnsatzSum a b ω c n m =
      (if 3 ≤ m then
          ∑ i ∈ Finset.Icc (n - m + 1) (n - 2),
            quarticAlpha a b ω c n m i (n - 2 - i) • quarticWord a b ω i (n - 2 - i)
        else 0) +
        ∑ k ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.Icc (3 * k + n - m) (n + 2 * k),
            quarticAlpha a b ω c n m i (n + 2 * k - i) • quarticWord a b ω i (n + 2 * k - i) := by
  rfl

/-- Support index pairs `(i, j)` appearing in `Ψ_{n, m}` for `1 ≤ m ≤ n ≤ 3`. -/
def quarticPsiSupport : ℕ → ℕ → List (ℕ × ℕ)
  | 1, 1 => [(1, 0), (0, 1), (3, 0)] | 2, 1 => [(2, 0), (1, 1), (4, 0)]
  | 2, 2 => [(2, 0), (1, 1), (0, 2), (4, 0), (3, 1), (6, 0)]
  | 3, 1 => [(3, 0), (2, 1), (5, 0)]
  | 3, 2 => [(3, 0), (2, 1), (1, 2), (5, 0), (4, 1), (7, 0)]
  | 3, 3 => [(1, 0), (3, 0), (2, 1), (1, 2), (0, 3),
      (5, 0), (4, 1), (3, 2), (7, 0), (6, 1), (9, 0)]
  | _, _ => []

private noncomputable def quarticPsiTerms (a b ω : ℂ) (n m : ℕ) : List (ℂ × ℕ × ℕ) :=
  (quarticPsiSupport n m).map fun p ↦
    (quarticNum a b ω n m p.1 p.2 / quarticDenom a b ω n m p.1 p.2, p.1, p.2)

private lemma quarticPsi_eq_evalWordList (a b ω c : ℂ) {n m : ℕ}
    (hn : 1 ≤ n) (hn3 : n ≤ 3) (hm : 1 ≤ m) (hmn : m ≤ n) : quarticPsi a b ω c n m =
      (c / (2 ^ (n + 3) * a ^ n * b)) • evalWordList a b ω (quarticPsiTerms a b ω n m) := by
  interval_cases n <;> interval_cases m <;>
    simp only [quarticPsi, quarticPsi11, quarticPsi21, quarticPsi22, quarticPsi31, quarticPsi32,
      quarticPsi33, evalWordList, quarticPsiTerms, quarticPsiSupport, quarticNum, quarticDenom,
      quarticND, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;>
    (congr 1 <;> [ring;
      (ext z; simp only [div_one, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
       ring)])

private lemma sum_Icc_eq_map {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc a b, f i = ((List.range (b + 1 - a)).map fun d ↦ f (a + d)).sum := by
  have himg : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun d ↦ a + d) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - a, by omega, by omega⟩, fun ⟨d, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  induction (b + 1 - a) with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih,
      List.map_singleton, List.sum_singleton]

/-- Exact equivalence of the explicit associated states `Ψ_{n, m}` (`1 ≤ m ≤ n ≤ 3`) with the
series representation in eqs. (4.6)–(4.7). -/
theorem quarticPsi_eq_ansatzSum (a b ω c : ℂ) {n m : ℕ}
    (hn : 1 ≤ n) (hn3 : n ≤ 3) (hm : 1 ≤ m) (hmn : m ≤ n) :
    quarticPsi a b ω c n m = quarticAnsatzSum a b ω c n m := by
  interval_cases n <;> interval_cases m <;>
    (simp only [quarticAnsatzSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
       sum_Icc_eq_map, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
     simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
       List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
       ↓reduceIte, quarticAlpha, quarticNum, quarticDenom, quarticND, quarticPsi, quarticPsi11,
       quarticPsi21, quarticPsi22, quarticPsi31, quarticPsi32, quarticPsi33]
     ext z; simp only [div_one, SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
     norm_num; ring)

/-! ### Biorthogonality of `quarticPsi` for `0 ≤ n ≤ 3` -/

/-- Explicit closed-form `(0..5, 0..5)` quartic pairing kernel table. -/
noncomputable def quarticKernelTable (b ω : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1 | 1, 1 => 4 * b | 1, 3 => 24 * ω | 3, 1 => 24 * ω
  | 2, 2 => 8 * (4 * b ^ 2 + 3 * ω) | 2, 4 => 768 * b * ω | 4, 2 => 768 * b * ω
  | 3, 3 => 96 * b * (4 * b ^ 2 + 9 * ω)
  | 3, 5 => 5760 * ω * (4 * b ^ 2 + 3 * ω) | 5, 3 => 5760 * ω * (4 * b ^ 2 + 3 * ω)
  | 4, 4 => 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2)
  | 5, 5 => 7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2)
  | _, _ => 0

@[simp] lemma quarticKernelTable_0_0 (b ω : ℂ) :
    quarticKernelTable b ω 0 0 = 1 := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_1_1 (b ω : ℂ) :
    quarticKernelTable b ω 1 1 = 4 * b := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_1_3 (b ω : ℂ) :
    quarticKernelTable b ω 1 3 = 24 * ω := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_3_1 (b ω : ℂ) :
    quarticKernelTable b ω 3 1 = 24 * ω := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_2_2 (b ω : ℂ) :
    quarticKernelTable b ω 2 2 = 8 * (4 * b ^ 2 + 3 * ω) := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_2_4 (b ω : ℂ) :
    quarticKernelTable b ω 2 4 = 768 * b * ω := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_4_2 (b ω : ℂ) :
    quarticKernelTable b ω 4 2 = 768 * b * ω := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_3_3 (b ω : ℂ) :
    quarticKernelTable b ω 3 3 = 96 * b * (4 * b ^ 2 + 9 * ω) := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_3_5 (b ω : ℂ) :
    quarticKernelTable b ω 3 5 = 5760 * ω * (4 * b ^ 2 + 3 * ω) := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_5_3 (b ω : ℂ) :
    quarticKernelTable b ω 5 3 = 5760 * ω * (4 * b ^ 2 + 3 * ω) := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_4_4 (b ω : ℂ) :
    quarticKernelTable b ω 4 4 =
      384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2) := by rw [quarticKernelTable]
@[simp] lemma quarticKernelTable_5_5 (b ω : ℂ) :
    quarticKernelTable b ω 5 5 =
      7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2) := by rw [quarticKernelTable]

lemma quarticKernelTable_eq_zero (b ω : ℂ) {u v : ℕ}
    (h : ¬ ((u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 5 ∧ v = 5))) :
    quarticKernelTable b ω u v = 0 := by
  unfold quarticKernelTable
  split <;> simp_all

private lemma quarticKernel_zero_eq_table (b ω : ℂ) {u v : ℕ} (hu : u ≤ 5) (hv : v ≤ 5) :
    quarticKernel b ω 0 u v = quarticKernelTable b ω u v := by
  rw [quarticKernel_zero_table b ω hu hv]; interval_cases u <;> interval_cases v <;> rfl

/-- Exact pairing table for ladder words `quarticWord` with `i' ≤ j ≤ 5` and `i ≤ j' ≤ 5`. -/
theorem polarBilinear_quarticWord_table {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {i j i' j' : ℕ} (hi' : i' ≤ j) (hi : i ≤ j') (hj : j ≤ 5) (hj' : j' ≤ 5) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') =
      (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
        quarticKernelTable b ω (j - i') (j' - i) * ((Real.pi : ℂ) / (2 * a)) := by
  rw [polarBilinear_quarticWord_eq ha, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi', hi⟩ h,
    quarticKernel_zero_eq_table b ω (by omega) (by omega)]

private noncomputable def quarticWordPsiNN (a b ω c : ℂ) : ℕ → ℕ → ℕ → ℂ
  | 1, 1, 0 => -c / (8 * b) | 1, 0, 1 => -c / (8 * a)
  | 2, 2, 0 => c / (64 * b ^ 2) | 2, 1, 1 => c * (4 * b ^ 2 - 3 * ω) / (256 * a * b ^ 3)
  | 2, 0, 2 => c * (16 * b ^ 4 - 9 * ω ^ 2) / (1024 * a ^ 2 * b ^ 4)
  | 3, 3, 0 => -c / (512 * b ^ 3) | 3, 2, 1 => c * (-2 * b ^ 2 + 3 * ω) / (1024 * a * b ^ 4)
  | 3, 1, 2 => c * (-4 * b ^ 4 + 6 * b ^ 2 * ω - 9 * ω ^ 2) / (2048 * a ^ 2 * b ^ 5)
  | 3, 0, 3 => c * (-8 * b ^ 6 - 81 * ω ^ 3) / (4096 * a ^ 3 * b ^ 6)
  | _, _, _ => 0

private lemma polarBilinear_quarticWord_table' {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (i j i' j' : ℕ) (hj : j ≤ 5) (hj' : j' ≤ 5) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') =
      (if i' ≤ j ∧ i ≤ j' then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          quarticKernelTable b ω (j - i') (j' - i)
      else 0) * ((Real.pi : ℂ) / (2 * a)) := by
  rw [polarBilinear_quarticWord_eq ha]; split_ifs with h
  · rw [quarticKernel_zero_eq_table b ω (by omega) (by omega)]
  · ring

private lemma polarBilinear_quarticWord_psi_eval {a b : ℂ} (ha : 0 < a.re) (ω c : ℂ)
    {n i j : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    polarBilinear (quarticWord a b ω i j) (quarticPsi a b ω c n n) =
      (c / (2 ^ (n + 3) * a ^ n * b)) * ((quarticPsiTerms a b ω n n).map fun t ↦
        t.1 * polarBilinear (quarticWord a b ω i j) (quarticWord a b ω t.2.1 t.2.2)).sum := by
  rw [quarticPsi_eq_evalWordList a b ω c hn1 hn3 hn1 le_rfl, polarBilinear_smul_right,
    polarBilinear_evalWordList_right ha b ω (isPolyGaussian_quarticWord _ _ _ _ _)]

private lemma polarBilinear_quarticWord_psi_nn {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {n i j : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (hij : n < i ∨ (n = 1 ∧ i ≤ 1 ∧ j ≤ 1) ∨ (n = 2 ∧ i + j = 2) ∨
      (n = 3 ∧ ((i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) ∨ i + j = 3))) :
    polarBilinear (quarticWord a b ω i j) (quarticPsi a b ω c n n) =
      quarticWordPsiNN a b ω c n i j * ((Real.pi : ℂ) / (2 * a)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [polarBilinear_quarticWord_psi_eval ha ω c hn1 hn3]
  rcases hij with hi | hfin
  · have hq : quarticWordPsiNN a b ω c n i j = 0 := by
      interval_cases n <;> (rcases i with _ | _ | _ | _ | i <;> first | omega | rfl)
    rw [hq, zero_mul]; interval_cases n <;> simp (disch := omega) only [quarticPsiTerms,
      quarticPsiSupport, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      polarBilinear_quarticWord_eq_zero_of_lt_right ha b ω, mul_zero]
  · rcases hfin with ⟨rfl, hi, hj⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ <;>
      [(simp only [quarticPsiTerms, quarticPsiSupport, quarticNum, quarticDenom, quarticND,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        interval_cases i <;> interval_cases j);
       (simp only [quarticPsiTerms, quarticPsiSupport, quarticNum, quarticDenom, quarticND,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        obtain rfl : j = 2 - i := by omega
        have hi2 : i ≤ 2 := by omega
        interval_cases i);
       (simp only [quarticPsiTerms, quarticPsiSupport, quarticNum, quarticDenom, quarticND,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3 <;>
          [skip; skip;
           (obtain rfl : j = 3 - i := by omega
            have hi3 : i ≤ 3 := by omega
            interval_cases i)])] <;>
      (simp only [Nat.reduceSub, quarticWordPsiNN]
       simp (disch := decide) only [polarBilinear_quarticWord_table' ha b ω]
       simp only [Nat.reduceLeDiff, and_true, and_false, ite_true, ite_false]
       simp only [Nat.reduceSub, Nat.reduceAdd, Nat.descFactorial_succ, Nat.descFactorial_zero]
       simp (disch := decide) only [quarticKernelTable_0_0, quarticKernelTable_1_1,
         quarticKernelTable_2_2, quarticKernelTable_3_3, quarticKernelTable_eq_zero,
         mul_zero, zero_mul, add_zero, zero_add])
    all_goals (push_cast; field_simp [ha_ne, hb]; ring)

private lemma polarBilinear_quarticPsi_right_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {n k : ℕ} (hn : n ≤ 3) (hk : k ≤ n) :
    polarBilinear (quarticPsi a b ω c n k) (quarticPsi a b ω c n n) =
      if k = 0 then (c ^ 2 / (16 * a * b) ^ n) * ((Real.pi : ℂ) / (2 * a)) else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rcases k with _ | k
  · simp only [↓reduceIte]; rcases eq_or_ne n 0 with rfl | hn0
    · simp [polarBilinear_quartic_psiZero_self ha b ω, polarBilinear_smul_left,
        polarBilinear_smul_right]; ring
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      interval_cases n <;>
        (simp only [quarticPsi_one_zero, quarticPsi_two_zero, quarticPsi_three_zero,
          quarticPsi10_eq_quarticWord ha_ne, quarticPsi20_eq_quarticWord ha_ne,
          quarticPsi30_eq_quarticWord ha_ne, polarBilinear_smul_left]
         simp (disch := decide) only [polarBilinear_quarticWord_psi_nn ha hb ω c, quarticWordPsiNN]
         field_simp [ha_ne, hb]; ring)
  · have hn1 : 1 ≤ n := by omega
    have hk2 : k ≤ 2 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    nth_rw 1 [quarticPsi_eq_evalWordList a b ω c hn1 hn (Nat.succ_pos k) hk]
    rw [polarBilinear_smul_left,
      polarBilinear_evalWordList_left ha b ω _ (isPolyGaussian_quarticPsi _ _ _ _ _ _)]
    interval_cases n <;> interval_cases k <;>
      (simp only [quarticPsiTerms, quarticPsiSupport, quarticNum, quarticDenom, quarticND,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
       simp (disch := decide) only [polarBilinear_quarticWord_psi_nn ha hb ω c, quarticWordPsiNN,
         mul_zero, zero_mul, add_zero, zero_add]
       first | done | (field_simp [ha_ne, hb]; ring))

private lemma polarBilinear_quarticPsi_left_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {n k : ℕ} (hn : n ≤ 3) (hk : k < n) :
    polarBilinear (quarticPsi a b ω c n k) (quarticPsi a b ω c n 0) = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h1 := isPolyGaussian_quarticPsi a b ω c n (k + 1)
  have h0 := isPolyGaussian_quarticPsi a b ω c n 0
  rw [← hamiltonianOp_sub_energyLevel_quarticPsi ha_ne hb ω c hn hk]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [polarBilinear_sub_left ha (isPolyGaussian_hamiltonianOp h1) (isPolyGaussian_smul _ h1) h0,
    polarBilinear_hamiltonianOp_left ha h1 h0, polarBilinear_smul_left,
    hamiltonianOp_quarticPsi_zero, polarBilinear_smul_right, sub_self]

/-- Full intra- and inter-level `polarBilinear` pairing of `quarticPsi` across `0 ≤ n, n' ≤ 3`. -/
theorem polarBilinear_quarticPsi_eq {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω : ℂ) (c : ℕ → ℂ)
    {n n' m m' : ℕ} (hn : n ≤ 3) (hn' : n' ≤ 3) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (quarticPsi a b ω (c n) n m) (quarticPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then
        (c n ^ 2 / (16 * a * b) ^ n) * ((Real.pi : ℂ) / (2 * a))
      else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpg (k : ℕ) (_ : k ≤ 3) (j : ℕ) (_ : j ≤ k) := isPolyGaussian_quarticPsi a b ω (c k) k j
  have hJ (k : ℕ) (hk : k ≤ 3) (j : ℕ) (hj : j < k) :=
    hamiltonianOp_sub_energyLevel_quarticPsi ha_ne hb ω (c k) hk hj
  by_cases hnn' : n = n'
  · subst hnn'
    have hshift {k k' r : ℕ} (hk' : k' ≤ n) (hkr : k + r ≤ n) (hr : r ≤ k') :=
      polarBilinear_jordanChain_shift ha (energyLevel a n) _ _ (hpg n hn) (hpg n hn)
        (hJ n hn) (hJ n hn) hk' hkr hr
    by_cases hlt : m + m' < n
    · simp only [true_and, show m + m' ≠ n by omega, ↓reduceIte]
      rw [hshift hm' (by omega) le_rfl, Nat.sub_self]
      exact polarBilinear_quarticPsi_left_edge ha hb ω (c n) hn hlt
    · have hs := hshift (k := m + m' - n) (k' := n) (r := n - m') le_rfl (by omega) (by omega)
      rw [show m + m' - n + (n - m') = m by omega, show n - (n - m') = m' by omega] at hs
      rw [← hs, polarBilinear_quarticPsi_right_edge ha hb ω (c n) hn (by omega)]
      by_cases heq : m + m' = n <;> simp [heq, show m + m' - n = 0 ↔ m + m' = n by omega]
  · simp only [hnn', false_and, ↓reduceIte]
    have hE : energyLevel a n ≠ energyLevel a n' := fun h ↦ hnn' <| Nat.cast_injective <|
      sub_eq_zero.mp <| (mul_eq_zero.mp <| show 4 * a * ((n : ℂ) - (n' : ℂ)) = 0 by
        simp only [energyLevel_def] at h; linear_combination h).resolve_left (by simp [ha_ne])
    exact polarBilinear_jordanChain_eq_zero_of_ne ha hE _ _ (hpg n hn) (hpg n' hn')
      (hamiltonianOp_quarticPsi_zero a b ω (c n) n) (hJ n hn)
      (hamiltonianOp_quarticPsi_zero a b ω (c n') n') (hJ n' hn') m m' hm hm'

/-- Biorthogonality and normalization `polarBilinear Ψ_{n,m} Ψ_{n',m'} = δ_{n,n'} δ_{m, n-m'}`
when `c n ^ 2 * ⟪Ψ₀ | Ψ₀⟫ = (16 a b)^n`. -/
theorem polarBilinear_quarticPsi_orthonormal {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω : ℂ)
    {c : ℕ → ℂ} (hc : ∀ n ≤ 3, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n)
    {n n' m m' : ℕ} (hn : n ≤ 3) (hn' : n' ≤ 3) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (quarticPsi a b ω (c n) n m) (quarticPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then 1 else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [polarBilinear_quarticPsi_eq ha hb ω c hn hn' hm hm']
  split_ifs with h
  · rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero n (by simp [ha_ne, hb])), hc n hn]
  · rfl

/-! ### `P₂T` invariance and `polarPairing` for real parameters -/

lemma p2TOp_sub (f g : SmoothPlane) : p2TOp (f - g) = p2TOp f - p2TOp g := by ext z; simp

private lemma p2TOp_apOp {a : ℂ} (ha : a.im = 0) (f : SmoothPlane) :
    p2TOp (apOp a f) = apOp a (p2TOp f) := by
  simp only [apOp_apply, p2TOp_sub, p2TOp_smul, p2TOp_mul, dz_p2TOp, p2TOp_zBarCoord,
    Complex.conj_eq_iff_im.mpr ha]

private lemma p2TOp_bpOp {a : ℂ} (ha : a.im = 0) {F : Polynomial ℂ}
    (hF : ∀ k, (F.coeff k).im = 0) (f : SmoothPlane) :
    p2TOp (bpOp a F f) = bpOp a F (p2TOp f) := by
  have hF' : ∀ k, ((Polynomial.derivative F).coeff k).im = 0 := fun k ↦ by
    rw [Polynomial.coeff_derivative]; simp [hF (k + 1)]
  simp only [bpOp_apply, p2TOp_sub, p2TOp_smul, p2TOp_mul, dzBar_p2TOp, p2TOp_zCoord,
    p2TOp_polyZBar hF', Complex.conj_eq_iff_im.mpr ha]

private lemma p2TOp_op_pow (T : Module.End ℂ SmoothPlane) (hT : ∀ f, p2TOp (T f) = T (p2TOp f))
    (k : ℕ) (f : SmoothPlane) : p2TOp ((T ^ k) f) = (T ^ k) (p2TOp f) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hT, ih, ← mul_apply_eq_comp, ← pow_succ']

/-- `P₂T` invariance of every quartic ladder word `quarticWord a b ω i j` when `a, b, ω ∈ ℝ`. -/
theorem p2TOp_quarticWord {a b ω : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (i j : ℕ) : p2TOp (quarticWord a b ω i j) = quarticWord a b ω i j := by
  have hF := quarticF_coeff_im_zero hb hω
  have h0 : p2TOp (psiZero a (quarticF b ω)) = psiZero a (quarticF b ω) := by
    simpa using p2TOp_psiEig ha hF (by simp : (1 : ℂ).im = 0) 0
  rw [quarticWord_def, mul_apply_eq_comp, p2TOp_op_pow _ (p2TOp_apOp ha),
    p2TOp_op_pow _ (p2TOp_bpOp ha hF), h0]

/-- `P₂T` invariance of every associated state `quarticPsi a b ω c n m` (`n ≤ 3`)
when `a, b, ω, c ∈ ℝ`. -/
theorem p2TOp_quarticPsi {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) (n m : ℕ) : p2TOp (quarticPsi a b ω c n m) = quarticPsi a b ω c n m := by
  have hF := quarticF_coeff_im_zero hb hω
  by_cases hnm : n ≤ 3 ∧ m ≤ n
  · obtain ⟨hn, hm⟩ := hnm
    interval_cases n <;> interval_cases m <;>
      first
      | exact p2TOp_psiEig ha hF hc _
      | simp only [quarticPsi, quarticPsi11, quarticPsi21, quarticPsi22, quarticPsi31, quarticPsi32,
          quarticPsi33, p2TOp_add, p2TOp_sub, p2TOp_smul, p2TOp_quarticWord ha hb hω, map_add,
          map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat, map_one,
          Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
          Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · have hz : quarticPsi a b ω c n m = 0 := by
      rcases n with _ | _ | _ | _ | n <;> rcases m with _ | _ | _ | _ | m <;> first | rfl | omega
    rw [hz]; ext z; simp

/-- Full intra- and inter-level `P₂T` pairing `polarPairing` for `quarticPsi` (`0 ≤ n, n' ≤ 3`)
when `a, b, ω, c n` are real and `0 < a.re`, `b ≠ 0`. -/
theorem polarPairing_quarticPsi_eq {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω : ℂ} (hω_im : ω.im = 0)
    {c : ℕ → ℂ} (hc_im : ∀ n ≤ 3, (c n).im = 0)
    {n n' m m' : ℕ} (hn : n ≤ 3) (hn' : n' ≤ 3) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (quarticPsi a b ω (c n) n m) (quarticPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then
        (c n ^ 2 / (16 * a * b) ^ n) * ((Real.pi : ℂ) / (2 * a))
      else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_quarticPsi ha_im hb_im hω_im (hc_im n hn) n m),
    polarBilinear_quarticPsi_eq ha_pos hb ω c hn hn' hm hm']

/-- Orthonormal `P₂T` pairing `polarPairing Ψ_{n,m} Ψ_{n',m'} = δ_{n,n'} δ_{m, n-m'}`
when `a, b, ω, c n` are real and `c n ^ 2 * ⟪Ψ₀ | Ψ₀⟫ = (16 a b)^n`. -/
theorem polarPairing_quarticPsi_orthonormal {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω : ℂ} (hω_im : ω.im = 0)
    {c : ℕ → ℂ} (hc_im : ∀ n ≤ 3, (c n).im = 0)
    (hc : ∀ n ≤ 3, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n)
    {n n' m m' : ℕ} (hn : n ≤ 3) (hn' : n' ≤ 3) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (quarticPsi a b ω (c n) n m) (quarticPsi a b ω (c n') n' m') =
      if n = n' ∧ m + m' = n then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_quarticPsi ha_im hb_im hω_im (hc_im n hn) n m),
    polarBilinear_quarticPsi_orthonormal ha_pos hb ω hc hn hn' hm hm']

/-! ### Non-vacuity and nonvanishing of `α^{(n,m)}_{i,j}` -/

/-- Nonvanishing of all 32 support coefficients `N^{(n,m)}_{i,j}`, `D^{(n,m)}_{i,j}`, and
`α^{(n,m)}_{i,j}` at `(a, b, ω, c) = (1, 1, 1, 1)`. -/
theorem quarticAlpha_ne_zero_at_unit {n m i j : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hij : (i, j) ∈ quarticPsiSupport n m) :
    quarticNum 1 1 1 n m i j ≠ 0 ∧ quarticDenom 1 1 1 n m i j ≠ 0 ∧
      quarticAlpha 1 1 1 1 n m i j ≠ 0 := by
  have hall : ∀ p ∈ quarticPsiSupport n m, quarticNum 1 1 1 n m p.1 p.2 ≠ 0 ∧
      quarticDenom 1 1 1 n m p.1 p.2 ≠ 0 ∧ quarticAlpha 1 1 1 1 n m p.1 p.2 ≠ 0 := by
    interval_cases n <;> interval_cases m <;>
      (dsimp only [quarticPsiSupport]; simp only [List.forall_mem_cons]
       simp only [quarticAlpha, quarticNum, quarticDenom, quarticND]; norm_num)
  exact hall (i, j) hij

/-- Joint non-vacuity of the Section 4 quartic associated functions, Jordan chains,
`P₂T`-orthonormality, and eqs. (4.6)–(4.7) expansion at `a = 1`, `b = 1`, `ω = 1`. -/
theorem quarticLowLevels_nonvacuous :
    let a : ℂ := 1; let b : ℂ := 1; let ω : ℂ := 1
    let c : ℕ → ℂ := fun n ↦ ((Real.sqrt (2 * (16 : ℝ) ^ n / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ (∀ n ≤ 3, (c n).im = 0) ∧
      (∀ n ≤ 3, c n ^ 2 * polarBilinear (psiZero a (quarticF b ω))
        (psiZero a (quarticF b ω)) = (16 * a * b) ^ n) ∧
      (∀ n m, n ≤ 3 → m < n →
        (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1)
          (quarticPsi a b ω (c n) n (m + 1)) = quarticPsi a b ω (c n) n m) ∧
      (∀ n n' m m', n ≤ 3 → n' ≤ 3 → m ≤ n → m' ≤ n' →
        polarPairing (quarticPsi a b ω (c n) n m) (quarticPsi a b ω (c n') n' m') =
          if n = n' ∧ m + m' = n then 1 else 0) ∧
      (∀ n m, 1 ≤ n → n ≤ 3 → 1 ≤ m → m ≤ n →
        quarticPsi a b ω (c n) n m = quarticAnsatzSum a b ω (c n) n m) := by
  intro a b ω c
  have hc_norm : ∀ n ≤ 3, c n ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ n := fun n _ ↦ by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * (16 : ℝ) ^ n / Real.pi)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show c n ^ 2 = ((2 * (16 : ℝ) ^ n / Real.pi : ℝ) : ℂ) by
      simp only [c, ← Complex.ofReal_pow, hsq]]
    push_cast; field_simp [hpi]; simp [a, b]
  exact ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω],
    fun _ _ ↦ Complex.ofReal_im _,
    fun n hn ↦ by rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm n hn,
    fun n m hn hm ↦ hamiltonianOp_sub_energyLevel_quarticPsi (by simp [a]) (by simp [b]) ω _ hn hm,
    fun n n' m m' hn hn' hm hm' ↦ polarPairing_quarticPsi_orthonormal (by simp [a]) (by simp [a])
      (by simp [b]) (by simp [b]) (by simp [ω]) (fun _ _ ↦ Complex.ofReal_im _) hc_norm
      hn hn' hm hm',
    fun n m hn hn3 hm hmn ↦ quarticPsi_eq_ansatzSum a b ω (c n) hn hn3 hm hmn⟩

end Papers.arxiv_2111_01617
