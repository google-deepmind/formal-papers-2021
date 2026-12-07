module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "$(p, q)$-analogues of the
   generalized Touchard polynomials and Stirling numbers", arXiv:2106.12935,
   https://arxiv.org/abs/2106.12935, DOI: https://doi.org/10.1016/j.indag.2021.12.009. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.QCalculus.BenaoumBinomial
public import Papers.arxiv_2106_12935.TouchardPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum

/-!
# $(p, q)$-Deformed Generalized Spivey Relation and Dobiński Formula

Formalizes the remainder of Section 3.2 (Theorem 3.16, Lemma 3.17, Lemma 3.18, Remark 3.19,
Proposition 3.20, and Remark 3.21) of Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard
polynomials and Stirling numbers* (`arXiv:2106.12935v2`, `main.tex`),
under standard Lean axioms.

## Main declarations

- `spiveyParam`, `rpowMulPqDeriv_iter_comp_rpowMul`, `rpowMulPqDeriv_iter_comp_rpowMul_eq_sum`:
  parameter $h_{m,s}(p,q)$ and Lemma 3.17 (Eqs. (50)--(51)).
- `pqTouchard_add_deg`, `tildeGenPqBellPolyTwoBaseReal_add_deg`, `genPqSpivey`: repaired
  Lemma 3.18 (Eq. (52)), polynomial Spivey identity, and Theorem 3.16 (Eq. (49)).
- `genPqSpivey_order_one`, `genPqSpivey_one_left`: Remark 3.19 specializations
  ($m = 1$ and $p = 1$).
- `dobinskiTerm`, `tildeGenPqBellPolyTwoBaseReal_eq_dobinski`,
  `tildeGenPqBellNumberTwoBaseReal_eq_dobinski`, `tildePqBellPoly_eq_dobinski`,
  `bellPoly_eq_classical_dobinski`: Proposition 3.20 (Dobiński's formula, Eqs. (54)--(55)) and
  Remark 3.21.
- `discrepancy_pqhBinom_formula_counterexample`, `discrepancy_lem318_eq319_counterexample`,
  `discrepancy_thm316_eq316_counterexample`, `discrepancy_prop320_dobinski_counterexample`,
  `discrepancy_rem321_classical_counterexample`, `joint_nonvacuity_spivey_dobinski`:
  errata counterexamples and joint non-vacuity verification at $(p, q, m, n, l, x) = (1/2, 1/4, 2,
  1, 1, 1)$.

## Source correspondence & errata

- Lemma 3.17 (Eq. (50), Eq. (51)):
  `spiveyParam`, `rpowMulPqDeriv_iter_comp_rpowMul`, `rpowMulPqDeriv_iter_comp_rpowMul_eq_sum`.
- Lemma 3.18 (Eq. (52)), Theorem 3.16 (Eq. (49)), Remark 3.19: `pqTouchard_add_deg`,
  `tildeGenPqBellPolyTwoBaseReal_add_deg`, `genPqSpivey`, `genPqSpivey_order_one`,
  `genPqSpivey_one_left`.
- Proposition 3.20 (Eq. (54), Eq. (55)), Remark 3.21:
  `dobinskiTerm`, `tildeGenPqBellPolyTwoBaseReal_eq_dobinski`,
  `tildeGenPqBellNumberTwoBaseReal_eq_dobinski`, `tildePqBellPoly_eq_dobinski`,
  `bellPoly_eq_classical_dobinski`.
- **Errata**: (4) Lemma 3.17's proof formula for the $(p,q,h)$-binomial writes
  $p^{k(k-1)} \binom{n}{n-k}_{p,q} \prod_{j=0}^{k-1}(1 + h p^{1-n}[j]_{p,q})$ instead of
  $p^{-k(n-k)} \binom{n}{n-k}_{p,q} \prod_{j=0}^{n-k-1}(1 + h p^{1-j}[j]_{p,q})$;
  (5) Lemma 3.18 and Theorem 3.16 inherit two-base Stirling numbers $(p, p^m, q^m)$,
  Lemma 3.18 writes $p^{(m-k)(m-1)}$ (and $p^{(n-k)(m-1)}$ in proof) instead of
  $p^{(m-1)(\binom{n-k}{2} - k l)}$ (omitting $p^{-k l (m-1)}$ from $(X^m D_{p,q})^k$ on
  $e_{p,q}(p^l \cdot)$ and the triangular exponent from $(X^{m-1} N_p)^{n-k}$), Theorem 3.16
  omits $[j + (m-1)l]_{p,q}^{n-k}$ and writes $p^{(m-1)((n-k)(1+k)+kl)}$ instead of
  $p^{(m-1)(\binom{n-k}{2} + k(n-k))}$, Proposition 3.20 needs two-base $\tilde{\mathfrak{B}}$
  with $m \neq 0$ and convergence bound, and Remark 3.21 prints $k$ instead of $k^n$.
-/

public section

namespace Papers.arxiv_2106_12935

section Lemma317

/-- The Benaoum shift parameter $h_{m, s}(p, q) = \frac{q^s [m - 1]_{p,q}}{[s]_{p,q} p^{m - 1}}$. -/
noncomputable def spiveyParam (p q m s : ℝ) : ℝ :=
  q ^ s * QCalculus.pqNumber p q (m - 1) / (QCalculus.pqNumber p q s * p ^ (m - 1))

theorem spiveyParam_def (p q m s : ℝ) :
    spiveyParam p q m s =
      q ^ s * QCalculus.pqNumber p q (m - 1) / (QCalculus.pqNumber p q s * p ^ (m - 1)) := by rfl

@[simp] theorem spiveyParam_one_m (p q s : ℝ) : spiveyParam p q 1 s = 0 := by
  simp [spiveyParam_def]

@[simp] theorem spiveyParam_zero_s (p q m : ℝ) : spiveyParam p q m 0 = 0 := by
  simp [spiveyParam_def]

theorem spiveyParam_one_left (q m s : ℝ) :
    spiveyParam 1 q m s = q ^ s * QCalculus.pqNumber 1 q (m - 1) / QCalculus.pqNumber 1 q s := by
  simp [spiveyParam_def]

/-- Eq. (50): $(X^m D_{p,q})^n X^s =
X^s ([s]_{p,q} X^{m - 1} N_p + q^s X^m D_{p,q})^n$ on $(0, \infty)$. -/
theorem rpowMulPqDeriv_iter_comp_rpowMul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (m s : ℝ) (n : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[n] (QCalculus.rpowMul s f)) x =
      x ^ s * ((fun g t ↦
        QCalculus.pqNumber p q s * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g) t +
          q ^ s * rpowMulPqDeriv p q m g t)^[n] f) x := by
  let T : (ℝ → ℝ) → (ℝ → ℝ) := fun g t ↦
    QCalculus.pqNumber p q s * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g) t +
      q ^ s * rpowMulPqDeriv p q m g t
  change ((rpowMulPqDeriv p q m)^[n] (QCalculus.rpowMul s f)) x = x ^ s * (T^[n] f) x
  induction n generalizing x with
  | zero => simp [QCalculus.rpowMul_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      QCalculus.pqDeriv_congr_of_ne_zero (g := QCalculus.rpowMul s (T^[n] f)) hx.ne'
        (by rw [ih (mul_pos hp hx), QCalculus.rpowMul_apply])
        (by rw [ih (mul_pos hq hx), QCalculus.rpowMul_apply]),
      QCalculus.pqDeriv_rpowMul_of_pos hp hq hpq s (T^[n] f) hx, QCalculus.rpowMul_apply,
      QCalculus.rpowMul_apply]
    have hxm : x ^ m * x ^ (s - 1) = x ^ s * x ^ (m - 1) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
    change _ = x ^ s * (QCalculus.pqNumber p q s *
      QCalculus.rpowMul (m - 1) (QCalculus.fibScale p (T^[n] f)) x +
      q ^ s * rpowMulPqDeriv p q m (T^[n] f) x)
    simp only [QCalculus.rpowMul_apply, rpowMulPqDeriv_apply]
    linear_combination q ^ s * QCalculus.pqDeriv p q (T^[n] f) x * mul_comm (x ^ m) (x ^ s) +
      QCalculus.pqNumber p q s * QCalculus.fibScale p (T^[n] f) x * hxm

private noncomputable def posRealRpowMulEnd (α : ℝ) : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) where
  toFun f x := x.1 ^ α * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

@[simp] private lemma posRealRpowMulEnd_apply (α : ℝ) (f : {t : ℝ // 0 < t} → ℝ)
    (x : {t : ℝ // 0 < t}) : posRealRpowMulEnd α f x = x.1 ^ α * f x := rfl

private def posRealFibScaleEnd {p : ℝ} (hp : 0 < p) : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) where
  toFun f x := f ⟨p * x.1, mul_pos hp x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma posRealFibScaleEnd_apply {p : ℝ} (hp : 0 < p) (f : {t : ℝ // 0 < t} → ℝ)
    (x : {t : ℝ // 0 < t}) : posRealFibScaleEnd hp f x = f ⟨p * x.1, mul_pos hp x.2⟩ := rfl

private noncomputable def posRealPqDerivEnd {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Module.End ℝ ({t : ℝ // 0 < t} → ℝ) where
  toFun f x := (f ⟨p * x.1, mul_pos hp x.2⟩ - f ⟨q * x.1, mul_pos hq x.2⟩) / ((p - q) * x.1)
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp] private lemma posRealPqDerivEnd_apply {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : {t : ℝ // 0 < t} → ℝ) (x : {t : ℝ // 0 < t}) :
    posRealPqDerivEnd hp hq f x =
      (f ⟨p * x.1, mul_pos hp x.2⟩ - f ⟨q * x.1, mul_pos hq x.2⟩) / ((p - q) * x.1) := rfl

private noncomputable def posRealRpowMulPqDerivEnd {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m : ℝ) : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) :=
  posRealRpowMulEnd m * posRealPqDerivEnd hp hq

private lemma posRealRpowMulPqDerivEnd_apply {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    (f : {t : ℝ // 0 < t} → ℝ) (x : {t : ℝ // 0 < t}) :
    posRealRpowMulPqDerivEnd hp hq m f x = x.1 ^ m * posRealPqDerivEnd hp hq f x := rfl

private lemma posReal_comm_benaoum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (m s : ℝ) :
    let R := q ^ s • posRealRpowMulPqDerivEnd hp hq m
    let S := QCalculus.pqNumber p q s • (posRealRpowMulEnd (m - 1) * posRealFibScaleEnd hp)
    R * S = ((q / p) ^ (m - 1)) • (S * R) + spiveyParam p q m s • S ^ 2 := by
  intro R S
  ext f x
  by_cases hs : s = 0
  · subst hs; simp [R, S]
  · have hqs : QCalculus.pqNumber p q s ≠ 0 := QCalculus.pqNumber_ne_zero hp hq hpq hs
    have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hx' : x.1 ≠ 0 := x.2.ne'
    have hpm1 : p ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hpx_eq : (⟨p * (q * x.1), mul_pos hp (mul_pos hq x.2)⟩ : {t : ℝ // 0 < t}) =
        ⟨q * (p * x.1), mul_pos hq (mul_pos hp x.2)⟩ := by ext; ring
    have hLHS : (R * S) f x =
        q ^ s * QCalculus.pqNumber p q s * x.1 ^ m *
          (((p * x.1) ^ (m - 1) * f ⟨p * (p * x.1), mul_pos hp (mul_pos hp x.2)⟩ -
            (q * x.1) ^ (m - 1) * f ⟨p * (q * x.1), mul_pos hp (mul_pos hq x.2)⟩) /
              ((p - q) * x.1)) := by
      simp [R, S, mul_apply_eq_comp, posRealRpowMulPqDerivEnd_apply]; ring
    have hRHS1 : (S * R) f x =
        QCalculus.pqNumber p q s * x.1 ^ (m - 1) *
          (q ^ s * (p * x.1) ^ m *
            ((f ⟨p * (p * x.1), mul_pos hp (mul_pos hp x.2)⟩ -
              f ⟨q * (p * x.1), mul_pos hq (mul_pos hp x.2)⟩) / ((p - q) * (p * x.1)))) := by
      simp [R, S, mul_apply_eq_comp, posRealRpowMulPqDerivEnd_apply]; ring
    have hRHS2 : (S ^ 2) f x =
        QCalculus.pqNumber p q s ^ 2 * x.1 ^ (m - 1) * (p * x.1) ^ (m - 1) *
          f ⟨p * (p * x.1), mul_pos hp (mul_pos hp x.2)⟩ := by
      simp [S, sq, mul_apply_eq_comp]; ring
    simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, hLHS, hRHS1, hRHS2, hpx_eq, spiveyParam_def, QCalculus.pqNumber_def,
      Real.mul_rpow hp.le x.2.le, Real.mul_rpow hq.le x.2.le, Real.div_rpow hq.le hp.le]
    have hp_pow : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by ring, Real.rpow_add hp, Real.rpow_one]
    have hx_pow : x.1 ^ m = x.1 * x.1 ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by ring, Real.rpow_add x.2, Real.rpow_one]
    rw [hp_pow, hx_pow]
    field_simp [hpq', hx', hqs, hpm1]
    ring

private noncomputable def extendPos (f : {t : ℝ // 0 < t} → ℝ) (z : ℝ) : ℝ :=
  if hz : 0 < z then f ⟨z, hz⟩ else 0

private lemma posRealRpowMulPqDerivEnd_pow_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    (k : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (posRealRpowMulPqDerivEnd hp hq m ^ k) (fun y ↦ f y.1) ⟨x, hx⟩ =
      ((rpowMulPqDeriv p q m)^[k] f) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, posRealRpowMulPqDerivEnd_apply,
      posRealPqDerivEnd_apply, ih (mul_pos hp hx), ih (mul_pos hq hx),
      Function.iterate_succ_apply', rpowMulPqDeriv_apply, QCalculus.pqDeriv_of_ne_zero hx.ne']

private lemma posRealRpowMulFibScaleEnd_pow_eq {p : ℝ} (hp : 0 < p) (m : ℝ) (r : ℕ)
    (g : {t : ℝ // 0 < t} → ℝ) (x : {t : ℝ // 0 < t}) :
    ((posRealRpowMulEnd (m - 1) * posRealFibScaleEnd hp) ^ r) g x =
      ((fun h ↦ QCalculus.rpowMul (m - 1) (QCalculus.fibScale p h))^[r] (extendPos g)) x.1 := by
  induction r generalizing x with
  | zero => simp [extendPos, x.2]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, posRealRpowMulEnd_apply,
      posRealFibScaleEnd_apply, ih ⟨p * x.1, mul_pos hp x.2⟩,
      Function.iterate_succ_apply', QCalculus.rpowMul_apply, QCalculus.fibScale_apply]

/-- Eq. (51): Benaoum
$(p^{m-1}, q^{m-1}, h_{m,s}(p,q))$-binomial expansion for $(X^m D_{p,q})^n X^s$ on
$(0, \infty)$. -/
theorem rpowMulPqDeriv_iter_comp_rpowMul_eq_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (m s : ℝ) (n : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[n] (QCalculus.rpowMul s f)) x =
      ∑ k ∈ Finset.range (n + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1)) (spiveyParam p q m s) n (n - k) *
          QCalculus.pqNumber p q s ^ (n - k) * q ^ ((k : ℝ) * s) *
          (QCalculus.rpowMul s
            ((fun g ↦ QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g))^[n - k]
              ((rpowMulPqDeriv p q m)^[k] f))) x := by
  let R : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) := q ^ s • posRealRpowMulPqDerivEnd hp hq m
  let S : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) :=
    QCalculus.pqNumber p q s • (posRealRpowMulEnd (m - 1) * posRealFibScaleEnd hp)
  have hcomm : R * S = ((q / p) ^ (m - 1)) • (S * R) + spiveyParam p q m s • S ^ 2 :=
    posReal_comm_benaoum hp hq hpq m s
  have hexp := QCalculus.add_pow_of_qcomm_sq hcomm n
  have hRS_eq : ∀ (r : ℕ) (g : {t : ℝ // 0 < t} → ℝ) (y : {t : ℝ // 0 < t}),
      ((R + S) ^ r) g y =
        ((fun u t ↦
          QCalculus.pqNumber p q s * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p u) t +
            q ^ s * rpowMulPqDeriv p q m u t)^[r] (extendPos g)) y.1 := by
    intro r
    induction r with
    | zero => intro g y; simp [extendPos, y.2]
    | succ r ih =>
      intro g y
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply',
        LinearMap.add_apply, Pi.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_apply_eq_comp,
        posRealRpowMulEnd_apply, posRealFibScaleEnd_apply,
        posRealRpowMulPqDerivEnd_apply, posRealPqDerivEnd_apply,
        ih g ⟨p * y.1, mul_pos hp y.2⟩, ih g ⟨q * y.1, mul_pos hq y.2⟩,
        QCalculus.rpowMul_apply, QCalculus.fibScale_apply, rpowMulPqDeriv_apply,
        QCalculus.pqDeriv_of_ne_zero y.2.ne']
      ring
  have hfun :=
    congr_arg (fun T : Module.End ℝ ({t : ℝ // 0 < t} → ℝ) ↦ T (fun y ↦ f y.1) ⟨x, hx⟩) hexp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hfun
  rw [rpowMulPqDeriv_iter_comp_rpowMul hp hq hpq m s n f hx]
  have hcongr_ext : ∀ r : ℕ, ∀ y : ℝ, 0 < y →
      ((fun u t ↦
        QCalculus.pqNumber p q s * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p u) t +
        q ^ s * rpowMulPqDeriv p q m u t)^[r] (extendPos fun y ↦ f y.1)) y =
      ((fun u t ↦
        QCalculus.pqNumber p q s * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p u) t +
        q ^ s * rpowMulPqDeriv p q m u t)^[r] f) y := by
    intro r
    induction r with
    | zero => intro y hy; simp [extendPos, hy]
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rpowMulPqDeriv_apply,
        rpowMulPqDeriv_apply, QCalculus.pqDeriv_congr_of_ne_zero hy.ne'
          (ih (p * y) (mul_pos hp hy)) (ih (q * y) (mul_pos hq hy)),
        QCalculus.rpowMul_apply, QCalculus.rpowMul_apply, QCalculus.fibScale_apply,
        QCalculus.fibScale_apply, ih (p * y) (mul_pos hp hy)]
  rw [← hcongr_ext n x hx, ← hRS_eq n (fun y ↦ f y.1) ⟨x, hx⟩, hfun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hS_pow : (S ^ (n - k)) ((R ^ k) (fun y ↦ f y.1)) ⟨x, hx⟩ =
      QCalculus.pqNumber p q s ^ (n - k) * q ^ ((k : ℝ) * s) *
        ((fun g ↦ QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g))^[n - k]
          ((rpowMulPqDeriv p q m)^[k] f)) x := by
    have hS' : S ^ (n - k) = (QCalculus.pqNumber p q s ^ (n - k)) •
        ((posRealRpowMulEnd (m - 1) * posRealFibScaleEnd hp) ^ (n - k)) := by
      simp [S, smul_pow]
    have hR' : R ^ k = ((q ^ s) ^ k) • (posRealRpowMulPqDerivEnd hp hq m ^ k) := by
      simp [R, smul_pow]
    rw [hS', hR']
    simp only [LinearMap.smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [posRealRpowMulFibScaleEnd_pow_eq]
    have hcong : ∀ m_iter : ℕ, ∀ y : ℝ, 0 < y →
        ((fun g ↦ QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g))^[m_iter]
          (extendPos ((posRealRpowMulPqDerivEnd hp hq m ^ k) fun y ↦ f y.1))) y =
        ((fun g ↦ QCalculus.rpowMul (m - 1) (QCalculus.fibScale p g))^[m_iter]
          ((rpowMulPqDeriv p q m)^[k] f)) y := fun m_iter ↦ by
      induction m_iter with
      | zero => intro y hy; simp [extendPos, hy, posRealRpowMulPqDerivEnd_pow_eq]
      | succ m_iter ih_m =>
        intro y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', QCalculus.rpowMul_apply,
          QCalculus.rpowMul_apply, QCalculus.fibScale_apply, QCalculus.fibScale_apply,
          ih_m (p * y) (mul_pos hp hy)]
    rw [hcong (n - k) x hx, ← Real.rpow_natCast (q ^ s) k, ← Real.rpow_mul hq.le,
      mul_comm s (k : ℝ)]; ring
  rw [mul_apply_eq_comp, hS_pow, QCalculus.rpowMul_apply, QCalculus.pqhBinom_def,
    Real.div_rpow hq.le hp.le]; ring

end Lemma317

section Lemma318AndTheorem316

/-- Scaling law for iterates of $X^m D_{p,q}$ on $(0, \infty)$:
$(X^m D_{p,q})^k (t \mapsto f(c t))(x) = c^{k(1 - m)} ((X^m D_{p,q})^k f)(c x)$ for $c > 0$. -/
theorem rpowMulPqDeriv_iter_comp_mul_left {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    {c : ℝ} (hc : 0 < c) (k : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[k] (fun t ↦ f (c * t))) x =
      c ^ ((k : ℝ) * (1 - m)) * ((rpowMulPqDeriv p q m)^[k] f) (c * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let g := (rpowMulPqDeriv p q m)^[k] f
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      rpowMulPqDeriv_apply, QCalculus.pqDeriv_congr_of_ne_zero (g := fun t ↦ c ^ ((k : ℝ) *
        (1 - m)) * g (c * t)) hx.ne' (ih (mul_pos hp hx)) (ih (mul_pos hq hx)),
      QCalculus.pqDeriv_const_mul _ _ _ _ hx.ne', QCalculus.pqDeriv_comp_mul_left _ _ c g hx.ne',
      Real.mul_rpow hc.le hx.le]
    have hc_pow : c ^ (1 - m) * c ^ m = c := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
    have hexp : ((k + 1 : ℕ) : ℝ) * (1 - m) = (k : ℝ) * (1 - m) + (1 - m) := by push_cast; ring
    rw [hexp, Real.rpow_add hc]
    linear_combination (c ^ ((k : ℝ) * (1 - m)) * x ^ m *
      QCalculus.pqDeriv p q g (c * x)) * hc_pow.symm

private lemma hconv_max_le {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (n l a b j : ℕ)
    (hab : a + b ≤ n) (hjl : j ≤ l)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    max 1 (p ^ j) * |(p - q) * (p ^ (l - j) * (p ^ a * q ^ b * x))| < max p q := by
  have hp_le : p ≤ max p q := le_max_left p q
  have hq_le : q ≤ max p q := le_max_right p q
  have hbd : max 1 (p ^ j) * (p ^ (l - j) * (p ^ a * q ^ b)) ≤ max 1 (max p q ^ (n + l)) := by
    have hpj : max 1 (p ^ j) * p ^ (l - j) ≤ max 1 (max p q ^ l) := by
      rcases le_total p 1 with hp1 | hp1
      · rw [max_eq_left (pow_le_one₀ hp.le hp1), one_mul]
        exact (pow_le_one₀ hp.le hp1).trans (le_max_left _ _)
      · rw [max_eq_right (one_le_pow₀ hp1), ← pow_add, Nat.add_sub_of_le hjl]
        exact (pow_le_pow_left₀ hp.le hp_le l).trans (le_max_right _ _)
    have hpq_ab : p ^ a * q ^ b ≤ max 1 (max p q ^ n) := by
      have h1 : p ^ a * q ^ b ≤ max p q ^ (a + b) := by
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_left₀ hp.le hp_le a) (pow_le_pow_left₀ hq.le hq_le b)
          (pow_nonneg hq.le b) (pow_nonneg (lt_max_of_lt_left hp).le a)
      rcases le_total (max p q) 1 with hm1 | hm1
      · exact h1.trans ((pow_le_one₀ (lt_max_of_lt_left hp).le hm1).trans (le_max_left _ _))
      · exact h1.trans ((pow_le_pow_right₀ hm1 hab).trans (le_max_right _ _))
    have hmul := mul_le_mul hpj hpq_ab (by positivity) (by positivity)
    rcases le_total (max p q) 1 with hm1 | hm1
    · simpa [max_eq_left (pow_le_one₀ (lt_max_of_lt_left hp).le hm1), mul_assoc] using hmul
    · simpa [max_eq_right (one_le_pow₀ hm1), ← pow_add, add_comm l n, mul_assoc] using hmul
  rw [show (p - q) * (p ^ (l - j) * (p ^ a * q ^ b * x)) =
      (p ^ (l - j) * (p ^ a * q ^ b)) * ((p - q) * x) by ring,
    abs_mul, abs_of_nonneg (by positivity), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_lt hconv

private lemma hconv_sub {p q x : ℝ} (hp : 0 < p) (n l k : ℕ) (hk : k ≤ n)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    max 1 (p ^ k) * |(p - q) * (p ^ (n - k + l) * x)| < max p q := by
  have hbd : max 1 (p ^ k) * p ^ (n - k + l) ≤ max 1 (max p q ^ (n + l)) := by
    rcases le_total p 1 with hp1 | hp1
    · rw [max_eq_left (pow_le_one₀ hp.le hp1), one_mul]
      exact (pow_le_one₀ hp.le hp1).trans (le_max_left _ _)
    · rw [max_eq_right (one_le_pow₀ hp1), ← pow_add, show k + (n - k + l) = n + l by omega]
      exact (pow_le_pow_left₀ hp.le (le_max_left p q) (n + l)).trans (le_max_right _ _)
  rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le _), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_lt hconv

private lemma hconv_add_deg {p q x : ℝ} (hp : 0 < p) (n l : ℕ)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    max 1 (p ^ (n + l)) * |(p - q) * x| < max p q := by
  have hle : max 1 (p ^ (n + l)) ≤ max 1 (max p q ^ (n + l)) :=
    max_le_max_left 1 (pow_le_pow_left₀ hp.le (le_max_left p q) (n + l))
  exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt hconv

private lemma hconv_total {p q x : ℝ} (hp : 0 < p) (n l : ℕ)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    |(p - q) * (p ^ (n + l) * x)| < max p q := by
  have h := hconv_add_deg hp n l hconv
  have hle : |(p - q) * (p ^ (n + l) * x)| ≤ max 1 (p ^ (n + l)) * |(p - q) * x| := by
    rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  exact hle.trans_lt h

private lemma pqExpLittle_comp_iter_sum_congr {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0) (n l : ℕ) {x : ℝ} (hx : 0 < x)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    ((rpowMulPqDeriv p q m)^[n]
      ((rpowMulPqDeriv p q m)^[l] (QCalculus.pqExpLittle p q))) x =
    ((rpowMulPqDeriv p q m)^[n] (fun t ↦ ∑ j ∈ Finset.range (l + 1),
      tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) l j *
        (QCalculus.rpowMul ((j : ℝ) + (l : ℝ) * (m - 1))
          (fun u ↦ QCalculus.pqExpLittle p q (p ^ l * u))) t)) x := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hpt : ∀ a b : ℕ, a + b ≤ n →
      ((rpowMulPqDeriv p q m)^[l] (QCalculus.pqExpLittle p q)) (p ^ a * q ^ b * x) =
        ∑ j ∈ Finset.range (l + 1),
          tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
            l j *
          QCalculus.rpowMul ((j : ℝ) + (l : ℝ) * (m - 1))
            (fun u ↦ QCalculus.pqExpLittle p q (p ^ l * u)) (p ^ a * q ^ b * x) := by
    intro a b hab
    have hy : 0 < p ^ a * q ^ b * x := mul_pos (mul_pos (pow_pos hp a) (pow_pos hq b)) hx
    rw [rpowMulPqDeriv_iter_apply hp hq hpq hm l _ hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbd := hconv_max_le hp hq n l a b j hab hjl hconv
    have hbd' : max 1 (‖p‖ ^ j) * ‖(p - q) * (p ^ (l - j) * (p ^ a * q ^ b * x))‖ < max ‖p‖ ‖q‖ :=
      by simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
        using hbd
    rw [QCalculus.fibScale_iter_apply, QCalculus.pqDeriv_iter_pqExpLittle hne j hbd',
      QCalculus.rpowMul_apply, tildeGenPqStirlingTwoBaseReal_def, Real.rpow_add hy,
      Real.rpow_natCast, show p ^ j * (p ^ (l - j) * (p ^ a * q ^ b * x)) =
        p ^ l * (p ^ a * q ^ b * x) by
        rw [← mul_assoc (p ^ j), ← pow_add, Nat.add_sub_of_le hjl]]
    ring
  clear hm
  suffices hgen : ∀ r : ℕ, ∀ a b : ℕ, r + a + b ≤ n →
      ((rpowMulPqDeriv p q m)^[r]
        ((rpowMulPqDeriv p q m)^[l] (QCalculus.pqExpLittle p q))) (p ^ a * q ^ b * x) =
      ((rpowMulPqDeriv p q m)^[r] (fun t ↦ ∑ j ∈ Finset.range (l + 1),
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        QCalculus.rpowMul ((j : ℝ) + (l : ℝ) * (m - 1))
          (fun u ↦ QCalculus.pqExpLittle p q (p ^ l * u)) t)) (p ^ a * q ^ b * x) by
    simpa using hgen n 0 0 (by omega)
  intro r
  induction r with
  | zero => intro a b hab; simpa using hpt a b (by simpa using hab)
  | succ r ih =>
    intro a b hab
    have hy : 0 < p ^ a * q ^ b * x := mul_pos (mul_pos (pow_pos hp a) (pow_pos hq b)) hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      rpowMulPqDeriv_apply]
    have hp_pt : p * (p ^ a * q ^ b * x) = p ^ (a + 1) * q ^ b * x := by rw [pow_succ']; ring
    have hq_pt : q * (p ^ a * q ^ b * x) = p ^ a * q ^ (b + 1) * x := by rw [pow_succ']; ring
    congr 1
    refine QCalculus.pqDeriv_congr_of_ne_zero hy.ne' ?_ ?_
    · rw [hp_pt]; exact ih (a + 1) b (by omega)
    · rw [hq_pt]; exact ih a (b + 1) (by omega)

private lemma rpowMulPqDeriv_iter_sum_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    (n : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[n] (fun t ↦ ∑ i ∈ s, c i * g i t)) x =
      ∑ i ∈ s, c i * ((rpowMulPqDeriv p q m)^[n] (g i)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      QCalculus.pqDeriv_congr_of_ne_zero
        (g := fun t ↦ ∑ i ∈ s, c i * ((rpowMulPqDeriv p q m)^[n] (g i)) t) hx.ne'
        (ih (mul_pos hp hx)) (ih (mul_pos hq hx)),
      QCalculus.pqDeriv_fun_sum _ p q _ hx.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QCalculus.pqDeriv_const_mul _ _ _ _ hx.ne', Function.iterate_succ_apply',
      rpowMulPqDeriv_apply]; ring

/-- Repaired Lemma 3.18 (Eq. (52)):
addition recurrence for $T_{n+l; p,q}^{(m)}(x)$ on $(0, \infty)$ using two-base Stirling numbers
$(p, p^m, q^m)$ and the corrected exponent $p^{(m - 1)(\binom{n - k}{2} - k l)}$. -/
theorem pqTouchard_add_deg {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) {m : ℝ}
    (hm : m ≠ 0) (n l : ℕ) (hx : 0 < x)
    (hconv : max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) :
    pqTouchard p q m (n + l) x =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) - (k : ℝ) * (l : ℝ))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        x ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) *
        pqTouchard p q m k (p ^ (n - k + l) * x) := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne (by
    simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
      using hconv_total hp n l hconv)
  rw [pqTouchard_def, Function.iterate_add_apply,
    pqExpLittle_comp_iter_sum_congr hp hq hpq hm n l hx hconv,
    rpowMulPqDeriv_iter_sum_of_pos hp hq m n _ _ _ hx, Finset.mul_sum]
  have hinner : ∀ j ∈ Finset.range (l + 1),
      QCalculus.pqExpBig p q (-(p ^ (n + l) * x)) *
        (tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        ((rpowMulPqDeriv p q m)^[n]
          (QCalculus.rpowMul ((j : ℝ) + (l : ℝ) * (m - 1))
            (fun u ↦ QCalculus.pqExpLittle p q (p ^ l * u)))) x) =
      ∑ k ∈ Finset.range (n + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) - (k : ℝ) * (l : ℝ))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        x ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) *
        pqTouchard p q m k (p ^ (n - k + l) * x) := by
    intro j _
    let sj : ℝ := (j : ℝ) + (l : ℝ) * (m - 1)
    rw [rpowMulPqDeriv_iter_comp_rpowMul_eq_sum hp hq hpq m sj n
      (fun u ↦ QCalculus.pqExpLittle p q (p ^ l * u)) hx, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbd_k : |(p - q) * (p ^ k * (p ^ (n - k + l) * x))| < max p q := by
      have hsub := hconv_sub hp n l k hkn hconv
      have hle : |(p - q) * (p ^ k * (p ^ (n - k + l) * x))| ≤
          max 1 (p ^ k) * |(p - q) * (p ^ (n - k + l) * x)| := by
        rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le k)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      exact hle.trans_lt hsub
    have hnx : 0 < p ^ (n - k) * x := mul_pos (pow_pos hp _) hx
    have hl_pos : 0 < p ^ l := pow_pos hp l
    have hpow_p : p ^ (n - k + l) = p ^ l * p ^ (n - k) := by rw [← pow_add, add_comm]
    have hpow_nl : p ^ (n + l) = p ^ k * p ^ (n - k + l) := by
      rw [← pow_add, show k + (n - k + l) = n + l by omega]
    rw [QCalculus.rpowMul_apply, QCalculus.rpowMul_fibScale_iter_of_pos hp (m - 1) (n - k) _ hx,
      rpowMulPqDeriv_iter_comp_mul_left hp hq m hl_pos k _ hnx,
      ← mul_assoc (p ^ l) (p ^ (n - k)) x, ← hpow_p,
      rpowMulPqDeriv_iter_pqExpLittle_eq hp hq hpq m k hbd_k,
      ← mul_assoc (p ^ k) (p ^ (n - k + l)) x, ← hpow_nl]
    have hp_exp : p ^ ((m - 1) * (Nat.choose (n - k) 2 : ℝ)) * (p ^ l) ^ ((k : ℝ) * (1 - m)) =
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) - (k : ℝ) * (l : ℝ))) := by
      rw [← Real.rpow_natCast p l, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; ring
    have hx_exp : x ^ sj * x ^ (((n - k : ℕ) : ℝ) * (m - 1)) =
        x ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) := by
      rw [← Real.rpow_add hx]; congr 1
      have hcast : ((l + n - k : ℕ) : ℝ) = (l : ℝ) + ((n - k : ℕ) : ℝ) := by
        rw [show l + n - k = l + (n - k) by omega, Nat.cast_add]
      dsimp only [sj]; rw [hcast]; ring
    calc QCalculus.pqExpBig p q (-(p ^ (n + l) * x)) *
          (tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
            l j *
          (QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1)) (spiveyParam p q m sj) n (n - k) *
            QCalculus.pqNumber p q sj ^ (n - k) * q ^ ((k : ℝ) * sj) *
            (x ^ sj * (p ^ ((m - 1) * (Nat.choose (n - k) 2 : ℝ)) *
              x ^ (((n - k : ℕ) : ℝ) * (m - 1)) *
              ((p ^ l) ^ ((k : ℝ) * (1 - m)) *
                (QCalculus.pqExpLittle p q (p ^ (n + l) * x) *
                  pqTouchard p q m k (p ^ (n - k + l) * x)))))))
        = (QCalculus.pqExpBig p q (-(p ^ (n + l) * x)) *
            QCalculus.pqExpLittle p q (p ^ (n + l) * x)) *
          (QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1)) (spiveyParam p q m sj) n (n - k) *
            q ^ ((k : ℝ) * sj) *
            (p ^ ((m - 1) * (Nat.choose (n - k) 2 : ℝ)) * (p ^ l) ^ ((k : ℝ) * (1 - m))) *
            QCalculus.pqNumber p q sj ^ (n - k) *
            tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
              l j *
            (x ^ sj * x ^ (((n - k : ℕ) : ℝ) * (m - 1))) *
            pqTouchard p q m k (p ^ (n - k + l) * x)) := by ring
      _ = _ := by rw [hrec, one_mul, hp_exp, hx_exp]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- Polynomial Spivey identity for two-base generalized Bell polynomials $\tilde{\mathfrak{B}}$
valid for all $x \in \mathbb{R}$, $p, q > 0$ ($p \neq q$), $m \neq 0$, and $n, l \in \mathbb{N}$
without any convergence restriction. -/
theorem tildeGenPqBellPolyTwoBaseReal_add_deg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {m : ℝ} (hm : m ≠ 0) (n l : ℕ) (x : ℝ) :
    tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
        (n + l) x =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ))) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        x ^ j *
        tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          k (p ^ (n + l - k) * x) := by
  let s := (m - 1) / m
  let h := QCalculus.pqNumber p q m
  let lhsPoly : Polynomial ℝ := ∑ r ∈ Finset.range (n + l + 1),
    Polynomial.C (tildeGenPqStirlingTwoBaseReal s h p (p ^ m) (q ^ m) (n + l) r) *
      Polynomial.X ^ r
  let coeff (k j : ℕ) : ℝ :=
    QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
      (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
    p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ))) *
    q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
    QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
    tildeGenPqStirlingTwoBaseReal s h p (p ^ m) (q ^ m) l j
  let rhsPoly : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
    Polynomial.C (coeff k j) * Polynomial.X ^ j *
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (tildeGenPqStirlingTwoBaseReal s h p (p ^ m) (q ^ m) k r) *
          (Polynomial.C (p ^ (n + l - k)) * Polynomial.X) ^ r
  have heval_sum (u : Finset ℕ) (g : ℕ → Polynomial ℝ) (t : ℝ) :
      (∑ i ∈ u, g i).eval t = ∑ i ∈ u, (g i).eval t := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert _ _ hmem ih => simp [hmem, ih]
  have hlhs_eval : ∀ t : ℝ, lhsPoly.eval t =
      tildeGenPqBellPolyTwoBaseReal s h p (p ^ m) (q ^ m) (n + l) t := fun t ↦ by
    simp only [lhsPoly, heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, tildeGenPqBellPolyTwoBaseReal_def]
  have hrhs_eval : ∀ t : ℝ, rhsPoly.eval t =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        coeff k j * t ^ j *
          tildeGenPqBellPolyTwoBaseReal s h p (p ^ m) (q ^ m) k (p ^ (n + l - k) * t) := fun t ↦ by
    simp only [rhsPoly, heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, tildeGenPqBellPolyTwoBaseReal_def]
  let M : ℝ := |p - q| * max 1 (max p q ^ (n + l)) + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := max p q / M
  have hδ : 0 < δ := div_pos (lt_max_of_lt_left hp) hM
  have heval_Ioo : ∀ t : ℝ, 0 < t → t < δ → lhsPoly.eval t = rhsPoly.eval t := by
    intro t ht0 htδ
    have hconv : max 1 (max p q ^ (n + l)) * |(p - q) * t| < max p q := by
      have h1 : max 1 (max p q ^ (n + l)) * |(p - q) * t| < M * t := by
        rw [abs_mul, abs_of_pos ht0, ← mul_assoc, mul_comm (max 1 _)]
        have hlt : |p - q| * max 1 (max p q ^ (n + l)) < M := lt_add_one _
        exact mul_lt_mul_of_pos_right hlt ht0
      exact h1.trans (by rwa [← lt_div_iff₀' hM])
    have hadd := pqTouchard_add_deg hp hq hpq hm n l ht0 hconv
    have hT_lhs := pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq hm (n + l) ht0
      (hconv_add_deg hp n l hconv)
    rw [hT_lhs] at hadd
    have hxt_ne : t ^ (((n + l : ℕ) : ℝ) * (m - 1)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have hrhs_rew : ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) - (k : ℝ) * (l : ℝ))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal s h p (p ^ m) (q ^ m) l j *
        t ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) *
        pqTouchard p q m k (p ^ (n - k + l) * t) =
      t ^ (((n + l : ℕ) : ℝ) * (m - 1)) * rhsPoly.eval t := by
      rw [hrhs_eval t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hyt : 0 < p ^ (n - k + l) * t := mul_pos (pow_pos hp _) ht0
      have hTk := pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq hm k hyt
        (hconv_sub hp n l k hkn hconv)
      have hnlk : n - k + l = n + l - k := by omega
      have hp_exp : p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) - (k : ℝ) * (l : ℝ))) *
          (p ^ (n - k + l)) ^ ((k : ℝ) * (m - 1)) =
          p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast p (n - k + l), ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        congr 1; rw [Nat.cast_add, Nat.cast_sub hkn]; ring
      rw [hnlk] at hp_exp
      have ht_exp : t ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) * t ^ ((k : ℝ) * (m - 1)) =
          t ^ (((n + l : ℕ) : ℝ) * (m - 1)) * t ^ j := by
        rw [← Real.rpow_add ht0, ← Real.rpow_natCast t j, ← Real.rpow_add ht0]
        congr 1; rw [Nat.cast_add, show l + n - k = l + (n - k) by omega, Nat.cast_add,
          Nat.cast_sub hkn]; ring
      rw [hTk, Real.mul_rpow (pow_nonneg hp.le _) ht0.le, hnlk]
      dsimp only [coeff, s, h]
      linear_combination
        (QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (l : ℝ) * (m - 1))) n (n - k) *
          q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
          QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
          tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m)
            (q ^ m) l j *
          tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m)
            (q ^ m) k (p ^ (n + l - k) * t)) *
          (t ^ ((j : ℝ) + ((l + n - k : ℕ) : ℝ) * (m - 1)) * t ^ ((k : ℝ) * (m - 1)) * hp_exp +
          p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ))) * ht_exp)
    rw [hrhs_rew] at hadd
    exact (hlhs_eval t).trans (mul_left_cancel₀ hxt_ne hadd)
  let D := (lhsPoly - rhsPoly).natDegree
  let pts : Fin (D + 1) → ℝ := fun i ↦ ((i.1 : ℝ) + 1) * δ / ((D : ℝ) + 2)
  have hpts_inj : Function.Injective pts := fun i j hij ↦ by
    have hD2 : (0 : ℝ) < (D : ℝ) + 2 := by positivity
    have hmul := congr_arg (· * ((D : ℝ) + 2)) hij
    simp only [pts, div_mul_cancel₀ _ hD2.ne'] at hmul
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by
      linarith [mul_right_cancel₀ hδ.ne' hmul]
    exact Fin.ext (Nat.cast_injective hnat)
  have hpts_eval : ∀ i : Fin (D + 1), (lhsPoly - rhsPoly).eval (pts i) = 0 := fun i ↦ by
    have hpos : 0 < pts i := by dsimp [pts]; positivity
    have hlt : pts i < δ := by
      dsimp [pts]
      have hi : (i.1 : ℝ) + 1 < (D : ℝ) + 2 := by
        have : i.1 < D + 1 := i.2
        have : (i.1 : ℝ) < (D : ℝ) + 1 := by exact_mod_cast this
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) + 2), mul_comm δ]
      exact mul_lt_mul_of_pos_right hi hδ
    rw [Polynomial.eval_sub, heval_Ioo (pts i) hpos hlt, sub_self]
  have hpoly_eq : lhsPoly = rhsPoly := sub_eq_zero.mp
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (lhsPoly - rhsPoly) hpts_inj
      hpts_eval (by simp [D]))
  simpa only [hlhs_eval x, hrhs_eval x, coeff, s, h] using congr_arg (Polynomial.eval x) hpoly_eq

/-- Repaired Theorem 3.16 (Eq. (49)):
$(p, q)$-deformed generalized Spivey relation using two-base Stirling/Bell quantities
$(p, p^m, q^m)$, including the missing $[j + (m - 1) l]_{p,q}^{n - k}$ factor and the corrected
exponent $p^{(m - 1)(\binom{n - k}{2} + k(n - k))}$. -/
theorem genPqSpivey {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0)
    (n l : ℕ) :
    tildeGenPqBellNumberTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
        (n + l) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (m - 1) * (l : ℝ))) n (n - k) *
        p ^ ((m - 1) * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ))) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          k (p ^ (n + l - k)) := by
  simpa only [tildeGenPqBellNumberTwoBaseReal_def, one_pow, mul_one, mul_comm (m - 1) (l : ℝ)]
    using tildeGenPqBellPolyTwoBaseReal_add_deg hp hq hpq hm n l 1

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases m with _ | m
    · simp
    · simp [Nat.mul_succ, Nat.succ_mul]; ring

private lemma choose_sub_add_mul {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) =
      (Nat.choose n 2 : ℝ) - (Nat.choose k 2 : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hkn
  · simp
  · rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk0
    · cases h0; simp
    · have hn1 : 1 ≤ n := by omega
      have hnk1 : 1 ≤ n - k := by omega
      have hk1 : 1 ≤ k := hk0
      have h1 := two_mul_choose_two (n - k)
      have h2 := two_mul_choose_two k
      have h3 := two_mul_choose_two n
      have hnat : 2 * (Nat.choose (n - k) 2 + k * (n - k)) + 2 * Nat.choose k 2 =
          2 * Nat.choose n 2 := by
        zify [hk, hn1, hnk1, hk1] at h1 h2 h3 ⊢
        nlinarith
      have hr : 2 * ((Nat.choose (n - k) 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ)) +
          2 * (Nat.choose k 2 : ℝ) = 2 * (Nat.choose n 2 : ℝ) := by exact_mod_cast hnat
      linarith

/-- Symmetric-exponent form of `genPqSpivey` using
$\binom{n - k}{2} + k(n - k) = \binom{n}{2} - \binom{k}{2}$. -/
theorem genPqSpivey_choose_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) {m : ℝ}
    (hm : m ≠ 0) (n l : ℕ) :
    tildeGenPqBellNumberTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
        (n + l) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.pqhBinom (p ^ (m - 1)) (q ^ (m - 1))
          (spiveyParam p q m ((j : ℝ) + (m - 1) * (l : ℝ))) n (n - k) *
        p ^ ((m - 1) * ((Nat.choose n 2 : ℝ) - (Nat.choose k 2 : ℝ))) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        QCalculus.pqNumber p q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          l j *
        tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
          k (p ^ (n + l - k)) := by
  rw [genPqSpivey hp hq hpq hm n l]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [choose_sub_add_mul hkn]

/-- Remark 3.19 (first part): at $m = 1$, `genPqSpivey` reduces to the $(p, q)$-deformed
Spivey relation for the $(p, q)$-Bell numbers $\tilde{B}_n(p, q)$. -/
theorem genPqSpivey_order_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (n l : ℕ) :
    tildePqBellNumber p q (n + l) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        (Nat.choose n (n - k) : ℝ) * QCalculus.pqInt p q j ^ (n - k) * q ^ (k * j) *
          tildePqStirlingSecond p q l j * tildePqBellPoly p q k (p ^ (n + l - k)) := by
  have h := genPqSpivey hp hq hpq one_ne_zero n l
  have h0 : tildeGenPqBellNumberTwoBaseReal ((1 - 1 : ℝ) / 1) (QCalculus.pqNumber p q 1)
      p (p ^ (1 : ℝ)) (q ^ (1 : ℝ)) (n + l) = tildePqBellNumber p q (n + l) := by
    rw [tildeGenPqBellNumberTwoBaseReal_def, tildeGenPqBellPolyTwoBaseReal_def,
      tildePqBellNumber_def, tildePqBellPoly_def]
    simp only [sub_self, zero_div, QCalculus.pqNumber_one hpq, Real.rpow_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tildeGenPqStirlingTwoBaseReal_zero_one hpq]
  rw [h0] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sub_self, zero_div, mul_zero, zero_mul, add_zero, Finset.prod_const_one,
    Real.rpow_zero, spiveyParam_one_m, QCalculus.pqhBinom_same_base one_ne_zero,
    QCalculus.pqNumber_one hpq, Real.rpow_one, QCalculus.pqNumber_natCast hpq,
    tildeGenPqStirlingTwoBaseReal_zero_one hpq]
  have hbell : tildeGenPqBellPolyTwoBaseReal 0 1 p p q k (p ^ (n + l - k)) =
      tildePqBellPoly p q k (p ^ (n + l - k)) := by
    rw [tildeGenPqBellPolyTwoBaseReal_def, tildePqBellPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tildeGenPqStirlingTwoBaseReal_zero_one hpq]
  rw [hbell, ← Nat.cast_mul, Real.rpow_natCast]
  ring

/-- Remark 3.19 (second part): at $p = 1$, `genPqSpivey` reduces to Mansour--Schork's
$q$-deformed generalized Spivey relation. -/
theorem genPqSpivey_one_left {q : ℝ} (hq : 0 < q) (hq1 : 1 ≠ q) {m : ℝ} (hm : m ≠ 0) (n l : ℕ) :
    ∑ i ∈ Finset.range (n + l + 1),
        genPqStirlingReal ((m - 1) / m) (QCalculus.pqNumber 1 q m) 1 (q ^ m) (n + l) i =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (l + 1),
        QCalculus.qhBinom (q ^ (m - 1)) (spiveyParam 1 q m ((j : ℝ) + (m - 1) * (l : ℝ)))
          n (n - k) *
        q ^ ((k : ℝ) * ((j : ℝ) + (l : ℝ) * (m - 1))) *
        QCalculus.pqNumber 1 q ((j : ℝ) + (l : ℝ) * (m - 1)) ^ (n - k) *
        genPqStirlingReal ((m - 1) / m) (QCalculus.pqNumber 1 q m) 1 (q ^ m) l j *
        ∑ i ∈ Finset.range (k + 1),
          genPqStirlingReal ((m - 1) / m) (QCalculus.pqNumber 1 q m) 1 (q ^ m) k i := by
  have h := genPqSpivey zero_lt_one hq hq1 hm n l
  simp only [tildeGenPqBellNumberTwoBaseReal_def, tildeGenPqBellPolyTwoBaseReal_def,
    tildeGenPqStirlingTwoBaseReal_def, Real.one_rpow, one_pow, mul_one, one_mul,
    QCalculus.pqhBinom_one_left, ← genPqStirlingReal_def] at h
  exact h

end Lemma318AndTheorem316

section Dobinski

/-- The $k$-th term of the $(p, q)$-deformed generalized Dobiński series. -/
noncomputable def dobinskiTerm (p q m : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))) /
    QCalculus.pqFactorial p q k * p ^ Nat.choose k 2 * x ^ k

theorem dobinskiTerm_def (p q m : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) :
    dobinskiTerm p q m n x k =
      (∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))) /
        QCalculus.pqFactorial p q k * p ^ Nat.choose k 2 * x ^ k := by rfl

private lemma abs_pqNumber_add_le_max {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (c : ℝ) (k : ℕ) :
    |QCalculus.pqNumber p q ((k : ℝ) + c)| ≤
      ((p ^ c + q ^ c) / |p - q|) * (max p q) ^ k := by
  rw [QCalculus.pqNumber_def, abs_div, Real.rpow_add hp, Real.rpow_add hq, Real.rpow_natCast,
    Real.rpow_natCast]
  have hpk : p ^ k ≤ (max p q) ^ k := pow_le_pow_left₀ hp.le (le_max_left p q) k
  have hqk : q ^ k ≤ (max p q) ^ k := pow_le_pow_left₀ hq.le (le_max_right p q) k
  have hnum : |p ^ k * p ^ c - q ^ k * q ^ c| ≤ (p ^ c + q ^ c) * (max p q) ^ k := by
    calc |p ^ k * p ^ c - q ^ k * q ^ c|
        ≤ |p ^ k * p ^ c| + |q ^ k * q ^ c| := abs_sub _ _
      _ = p ^ k * p ^ c + q ^ k * q ^ c := by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp.le k) (Real.rpow_pos_of_pos hp c).le),
            abs_of_nonneg (mul_nonneg (pow_nonneg hq.le k) (Real.rpow_pos_of_pos hq c).le)]
      _ ≤ (max p q) ^ k * p ^ c + (max p q) ^ k * q ^ c := by gcongr
      _ = (p ^ c + q ^ c) * (max p q) ^ k := by ring
  calc |p ^ k * p ^ c - q ^ k * q ^ c| / |p - q|
      ≤ ((p ^ c + q ^ c) * (max p q) ^ k) / |p - q| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg _)
    _ = ((p ^ c + q ^ c) / |p - q|) * (max p q) ^ k := by ring

/-- Absolute summability of `dobinskiTerm` whenever $p < q$ or $|(p - q) p^n x| < p$. -/
theorem summable_norm_dobinskiTerm {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (m : ℝ) (n : ℕ) (hconv : p < q ∨ |(p - q) * (p ^ n * x)| < p) :
    Summable fun k ↦ ‖dobinskiTerm p q m n x k‖ := by
  let C : ℝ := ∏ j ∈ Finset.range n, ((p ^ ((j : ℝ) * (m - 1)) +
    q ^ ((j : ℝ) * (m - 1))) / |p - q|)
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hbound : ∀ k : ℕ, ‖dobinskiTerm p q m n x k‖ ≤
      C * ‖QCalculus.pqExpLittleTerm p q ((max p q) ^ n * x) k‖ := fun k ↦ by
    have hprod : |∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))| ≤
        C * ((max p q) ^ n) ^ k := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ Finset.range n, |QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))|
          ≤ ∏ j ∈ Finset.range n,
              (((p ^ ((j : ℝ) * (m - 1)) + q ^ ((j : ℝ) * (m - 1))) / |p - q|) *
                (max p q) ^ k) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ abs_pqNumber_add_le_max hp hq _ k
        _ = C * ((max p q) ^ k) ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = C * ((max p q) ^ n) ^ k := by rw [← pow_mul, mul_comm k n, pow_mul]
    have hfp : 0 ≤ QCalculus.pqFactorial p q k := (QCalculus.pqFactorial_pos hp hq k).le
    simp only [dobinskiTerm_def, QCalculus.pqExpLittleTerm_def, Real.norm_eq_abs, abs_mul,
      abs_div, abs_pow, abs_of_nonneg hfp, abs_of_nonneg hp.le,
      abs_of_nonneg (lt_max_of_lt_left hp).le, mul_pow]
    calc |∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))| /
            QCalculus.pqFactorial p q k * p ^ Nat.choose k 2 * |x| ^ k
        ≤ (C * ((max p q) ^ n) ^ k) / QCalculus.pqFactorial p q k *
            p ^ Nat.choose k 2 * |x| ^ k := by gcongr
      _ = C * (p ^ Nat.choose k 2 / QCalculus.pqFactorial p q k *
            (((max p q) ^ n) ^ k * |x| ^ k)) := by ring
  have hsum_exp : Summable fun k ↦
      ‖QCalculus.pqExpLittleTerm p q ((max p q) ^ n * x) k‖ := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · refine QCalculus.summable_norm_pqExpLittle_of_norm_lt' ?_ _
      simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hlt
    · refine QCalculus.summable_norm_pqExpLittle_of_norm_lt ?_ ?_
      · simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hgt
      · rcases hconv with hlt | hx
        · exact absurd hlt hgt.not_gt
        · simpa only [Real.norm_of_nonneg hp.le, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg hp.le, max_eq_left hgt.le] using hx
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (hsum_exp.mul_left C)

private lemma hconv_dobinski_step {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (hconv : max 1 (max p q ^ (n + 1)) * |(p - q) * x| < max p q) :
    max 1 (max p q ^ n) * |(p - q) * (p * x)| < max p q ∧
      max 1 (max p q ^ n) * |(p - q) * (q * x)| < max p q := by
  have hp_le : p ≤ max p q := le_max_left p q
  have hq_le : q ≤ max p q := le_max_right p q
  have hstep : ∀ b : ℝ, 0 ≤ b → b ≤ max p q →
      max 1 (max p q ^ n) * b ≤ max 1 (max p q ^ (n + 1)) := fun b hb0 hbm ↦ by
    rcases le_total (max p q) 1 with hm1 | hm1
    · rw [max_eq_left (pow_le_one₀ (lt_max_of_lt_left hp).le hm1), one_mul]
      exact (hbm.trans hm1).trans (le_max_left _ _)
    · rw [max_eq_right (one_le_pow₀ hm1), max_eq_right (one_le_pow₀ hm1), pow_succ]
      exact mul_le_mul_of_nonneg_left hbm (pow_nonneg (lt_max_of_lt_left hp).le n)
  constructor
  · rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg hp.le, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hstep p hp.le hp_le) (abs_nonneg _)).trans_lt hconv
  · rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg hq.le, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hstep q hq.le hq_le) (abs_nonneg _)).trans_lt hconv

private lemma hconv_dobinski_tail {p q x : ℝ} (hp : 0 < p) (hpq : p ≠ q) (n : ℕ)
    (hconv : max 1 (max p q ^ n) * |(p - q) * x| < max p q) :
    p < q ∨ |(p - q) * (p ^ n * x)| < p := by
  rcases le_total q p with hqp | hle_pq
  · right
    have hle : p ^ n ≤ max 1 (max p q ^ n) := by
      rw [max_eq_left hqp]; exact le_max_right _ _
    have hlt : |(p - q) * (p ^ n * x)| ≤ max 1 (max p q ^ n) * |(p - q) * x| := by
      rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le n)]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    rw [max_eq_left hqp] at hconv hlt
    exact hlt.trans_lt hconv
  · exact Or.inl (lt_of_le_of_ne hle_pq hpq)

/-- Iterated action of $X^m D_{p,q}$ on $e_{p,q}(x)$ expressed as a generalized Dobiński series
on $(0, \infty)$. -/
theorem rpowMulPqDeriv_iter_pqExpLittle_eq_tsum_dobinski {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (m : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hconv : max 1 (max p q ^ n) * |(p - q) * x| < max p q) :
    ((rpowMulPqDeriv p q m)^[n] (QCalculus.pqExpLittle p q)) x =
      x ^ ((n : ℝ) * (m - 1)) * ∑' k : ℕ, dobinskiTerm p q m n x k := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul,
      QCalculus.pqExpLittle_def]
    refine tsum_congr fun k ↦ ?_
    simp only [dobinskiTerm_def, QCalculus.pqExpLittleTerm_def, Finset.prod_range_zero]; ring
  | succ n ih =>
    obtain ⟨hconv_p, hconv_q⟩ := hconv_dobinski_step hp hq n hconv
    have hsum_p0 : Summable (dobinskiTerm p q m n (p * x)) :=
      (summable_norm_dobinskiTerm hp hq hpq m n
        (hconv_dobinski_tail hp hpq n hconv_p)).of_norm
    have hsum_q0 : Summable (dobinskiTerm p q m n (q * x)) :=
      (summable_norm_dobinskiTerm hp hq hpq m n
        (hconv_dobinski_tail hp hpq n hconv_q)).of_norm
    have hsum_p : Summable fun k ↦
        (p * x) ^ ((n : ℝ) * (m - 1)) * dobinskiTerm p q m n (p * x) k :=
      hsum_p0.mul_left _
    have hsum_q : Summable fun k ↦
        (q * x) ^ ((n : ℝ) * (m - 1)) * dobinskiTerm p q m n (q * x) k :=
      hsum_q0.mul_left _
    have hsum_n1 : Summable (dobinskiTerm p q m (n + 1) x) :=
      (summable_norm_dobinskiTerm hp hq hpq m (n + 1)
        (hconv_dobinski_tail hp hpq (n + 1) hconv)).of_norm
    rw [Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      QCalculus.pqDeriv_congr_of_ne_zero
        (g := fun y ↦ y ^ ((n : ℝ) * (m - 1)) * ∑' k : ℕ, dobinskiTerm p q m n y k) hx.ne'
        (ih (mul_pos hp hx) hconv_p) (ih (mul_pos hq hx) hconv_q),
      QCalculus.pqDeriv_of_ne_zero hx.ne', ← hsum_p0.tsum_mul_left, ← hsum_q0.tsum_mul_left,
      ← hsum_p.tsum_sub hsum_q, ← tsum_div_const,
      ← ((hsum_p.sub hsum_q).div_const ((p - q) * x)).tsum_mul_left, ← hsum_n1.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hstep_x :
        x ^ m * ((p * x) ^ ((n : ℝ) * (m - 1)) * (p * x) ^ k -
            (q * x) ^ ((n : ℝ) * (m - 1)) * (q * x) ^ k) / ((p - q) * x) =
          QCalculus.pqNumber p q ((k : ℝ) + (n : ℝ) * (m - 1)) *
            x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) * x ^ k := by
      have hpow_p : (p * x) ^ ((n : ℝ) * (m - 1)) * (p * x) ^ k =
          p ^ ((k : ℝ) + (n : ℝ) * (m - 1)) * x ^ ((k : ℝ) + (n : ℝ) * (m - 1)) := by
        rw [← Real.rpow_natCast (p * x) k, ← Real.rpow_add (mul_pos hp hx),
          Real.mul_rpow hp.le hx.le, add_comm]
      have hpow_q : (q * x) ^ ((n : ℝ) * (m - 1)) * (q * x) ^ k =
          q ^ ((k : ℝ) + (n : ℝ) * (m - 1)) * x ^ ((k : ℝ) + (n : ℝ) * (m - 1)) := by
        rw [← Real.rpow_natCast (q * x) k, ← Real.rpow_add (mul_pos hq hx),
          Real.mul_rpow hq.le hx.le, add_comm]
      have hx_comb : x ^ m * x ^ ((k : ℝ) + (n : ℝ) * (m - 1)) / x =
          x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) * x ^ k := by
        rw [← Real.rpow_add hx, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx,
          ← Real.rpow_natCast x k, ← Real.rpow_add hx]
        congr 1; push_cast; ring
      rw [hpow_p, hpow_q, ← sub_mul]
      calc x ^ m * ((p ^ ((k : ℝ) + (n : ℝ) * (m - 1)) - q ^ ((k : ℝ) + (n : ℝ) * (m - 1))) *
              x ^ ((k : ℝ) + (n : ℝ) * (m - 1))) / ((p - q) * x)
          = ((p ^ ((k : ℝ) + (n : ℝ) * (m - 1)) - q ^ ((k : ℝ) + (n : ℝ) * (m - 1))) /
              (p - q)) * (x ^ m * x ^ ((k : ℝ) + (n : ℝ) * (m - 1)) / x) := by
            field_simp [sub_ne_zero.mpr hpq, hx.ne']
        _ = QCalculus.pqNumber p q ((k : ℝ) + (n : ℝ) * (m - 1)) *
              x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) * x ^ k := by
            rw [QCalculus.pqNumber_def, hx_comb]; ring
    simp only [dobinskiTerm_def, Finset.prod_range_succ]
    calc x ^ m *
          (((p * x) ^ ((n : ℝ) * (m - 1)) *
              ((∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))) /
                QCalculus.pqFactorial p q k * p ^ Nat.choose k 2 * (p * x) ^ k) -
            (q * x) ^ ((n : ℝ) * (m - 1)) *
              ((∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))) /
                QCalculus.pqFactorial p q k * p ^ Nat.choose k 2 * (q * x) ^ k)) /
            ((p - q) * x))
        = ((∏ j ∈ Finset.range n, QCalculus.pqNumber p q ((k : ℝ) + (j : ℝ) * (m - 1))) /
              QCalculus.pqFactorial p q k * p ^ Nat.choose k 2) *
            (x ^ m * ((p * x) ^ ((n : ℝ) * (m - 1)) * (p * x) ^ k -
                (q * x) ^ ((n : ℝ) * (m - 1)) * (q * x) ^ k) / ((p - q) * x)) := by ring
      _ = _ := by rw [hstep_x]; ring

/-- Repaired Proposition 3.20 (Eq. (54)): $(p, q)$-deformed
generalized Dobiński formula for $\tilde{\mathfrak{B}}_{\frac{m-1}{m}; [m]_{p,q} \mid n; p, p^m,
q^m}(x)$ on $(0, \infty)$ under $m \neq 0$ and $\max(1, \max(p, q)^n)|(p-q)x| < \max(p,q)$. -/
theorem tildeGenPqBellPolyTwoBaseReal_eq_dobinski {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0) (n : ℕ) (hx : 0 < x)
    (hconv : max 1 (max p q ^ n) * |(p - q) * x| < max p q) :
    tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n x =
      (1 / QCalculus.pqExpLittle p q (p ^ n * x)) * ∑' k : ℕ, dobinskiTerm p q m n x k := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hconv' : max 1 (p ^ n) * |(p - q) * x| < max p q := by
    have hle : max 1 (p ^ n) ≤ max 1 (max p q ^ n) :=
      max_le_max_left 1 (pow_le_pow_left₀ hp.le (le_max_left p q) n)
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt hconv
  have hbd_px : |(p - q) * (p ^ n * x)| < max p q := by
    have hle : |(p - q) * (p ^ n * x)| ≤ max 1 (p ^ n) * |(p - q) * x| := by
      rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le n)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    exact hle.trans_lt hconv'
  have hbd_px' : ‖(p - q) * (p ^ n * x)‖ < max ‖p‖ ‖q‖ := by
    simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs] using hbd_px
  have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne hbd_px'
  have hx_ne : x ^ ((n : ℝ) * (m - 1)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hT := pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq hm n hx hconv'
  have hD := rpowMulPqDeriv_iter_pqExpLittle_eq_tsum_dobinski hp hq hpq m n hx hconv
  rw [pqTouchard_def, hD] at hT
  have hrec' : QCalculus.pqExpBig p q (-(p ^ n * x)) = (QCalculus.pqExpLittle p q (p ^ n * x))⁻¹ :=
    eq_inv_of_mul_eq_one_left hrec
  rw [hrec'] at hT
  have hmul : x ^ ((n : ℝ) * (m - 1)) *
      tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n x =
      x ^ ((n : ℝ) * (m - 1)) *
        ((1 / QCalculus.pqExpLittle p q (p ^ n * x)) * ∑' k : ℕ, dobinskiTerm p q m n x k) := by
    rw [← hT, one_div]; ring
  exact mul_left_cancel₀ hx_ne hmul

/-- Repaired Proposition 3.20 (Eq. (55)): generalized
$(p, q)$-Dobiński formula for
$\tilde{\mathfrak{B}}_{\frac{m-1}{m}; [m]_{p,q}}(n \mid p, p^m, q^m)$ at $x = 1$. -/
theorem tildeGenPqBellNumberTwoBaseReal_eq_dobinski {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0) (n : ℕ)
    (hconv : max 1 (max p q ^ n) * |p - q| < max p q) :
    tildeGenPqBellNumberTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n =
      (1 / QCalculus.pqExpLittle p q (p ^ n)) * ∑' k : ℕ, dobinskiTerm p q m n 1 k := by
  simpa [tildeGenPqBellNumberTwoBaseReal_def] using
    tildeGenPqBellPolyTwoBaseReal_eq_dobinski hp hq hpq hm n zero_lt_one
      (by simpa using hconv)

private lemma hasSum_pqInt_mul_pqExpLittleTerm (p q x : ℝ) {hp : 0 < p} {hq : 0 < q}
    {hpq : p ≠ q} (n : ℕ) (hconv : max 1 (max p q ^ n) * |(p - q) * x| < max p q) :
    Summable fun k : ℕ ↦
      (QCalculus.pqInt p q k ^ n / QCalculus.pqFactorial p q k) * p ^ Nat.choose k 2 * x ^ k := by
  have h := summable_norm_dobinskiTerm hp hq hpq 1 n (hconv_dobinski_tail hp hpq n hconv)
  have hcongr : (fun k : ℕ ↦
      (QCalculus.pqInt p q k ^ n / QCalculus.pqFactorial p q k) * p ^ Nat.choose k 2 * x ^ k) =
      dobinskiTerm p q 1 n x := by
    ext k
    simp [dobinskiTerm_def, QCalculus.pqNumber_natCast hpq]
  rw [hcongr]
  exact h.of_norm

/-- Remark 3.21 (first part): at $m = 1$, the $(p, q)$-Dobiński formula holds for
$\tilde{B}_n(p, q; x)$ across the symmetric convergence disk
$\max(1, \max(p, q)^n) \lvert (p - q) x \rvert < \max(p, q)$. -/
theorem tildePqBellPoly_eq_dobinski {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (n : ℕ) (hconv : max 1 (max p q ^ n) * |(p - q) * x| < max p q) :
    tildePqBellPoly p q n x = (1 / QCalculus.pqExpLittle p q (p ^ n * x)) *
      ∑' k : ℕ, (QCalculus.pqInt p q k ^ n / QCalculus.pqFactorial p q k) *
        p ^ Nat.choose k 2 * x ^ k := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hbd_px : ‖(p - q) * (p ^ n * x)‖ < max ‖p‖ ‖q‖ := by
    have hle1 : max 1 (p ^ n) ≤ max 1 (max p q ^ n) :=
      max_le_max_left 1 (pow_le_pow_left₀ hp.le (le_max_left p q) n)
    have hle2 : |(p - q) * (p ^ n * x)| ≤ max 1 (p ^ n) * |(p - q) * x| := by
      rw [mul_left_comm (p - q), abs_mul, abs_of_nonneg (pow_nonneg hp.le n)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    have hlt := hle2.trans_lt ((mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)).trans_lt hconv)
    simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs] using hlt
  by_cases hx0 : x = 0
  · subst hx0
    have hlhs0 : tildePqBellPoly p q n 0 = if n = 0 then 1 else 0 := by
      rw [tildePqBellPoly_def]
      cases n with
      | zero => simp [tildePqStirlingSecond_def]
      | succ n =>
        rw [Finset.sum_range_succ', tildePqStirlingSecond_def, pqStirlingSecond_succ_zero]
        simp [pow_succ]
    have hsum0 : (∑' k : ℕ, (QCalculus.pqInt p q k ^ n / QCalculus.pqFactorial p q k) *
        p ^ Nat.choose k 2 * (0 : ℝ) ^ k) = if n = 0 then 1 else 0 := by
      have hterm0 : (fun k : ℕ ↦ (QCalculus.pqInt p q k ^ n / QCalculus.pqFactorial p q k) *
          p ^ Nat.choose k 2 * (0 : ℝ) ^ k) = fun k : ℕ ↦ if k = 0 then
            (if n = 0 then (1 : ℝ) else 0) else 0 := by
        ext k
        cases k with
        | zero => cases n <;> simp [QCalculus.pqInt_zero, QCalculus.pqFactorial_zero]
        | succ k => simp [pow_succ]
      rw [hterm0, tsum_ite_eq]
    rw [hlhs0, hsum0, mul_zero, QCalculus.pqExpLittle_zero, div_one, one_mul]
  · have hconv_p : max 1 (p ^ n) * |(p - q) * x| < max p q := by
      have hle : max 1 (p ^ n) ≤ max 1 (max p q ^ n) :=
        max_le_max_left 1 (pow_le_pow_left₀ hp.le (le_max_left p q) n)
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt hconv
    have hT := pqTouchard_order_one hp hq hpq n hconv_p
    have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne hbd_px
    have hrec' : QCalculus.pqExpBig p q (-(p ^ n * x)) =
        (QCalculus.pqExpLittle p q (p ^ n * x))⁻¹ := eq_inv_of_mul_eq_one_left hrec
    have hcoord : ∀ j : ℕ, ∀ y : ℝ, y ≠ 0 → max 1 (max p q ^ j) * |(p - q) * y| < max p q →
        ((fun g ↦ QCalculus.coordMul (QCalculus.pqDeriv p q g))^[j]
          (QCalculus.pqExpLittle p q)) y =
          ∑' k : ℕ, ((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
            p ^ Nat.choose k 2) * y ^ k := by
      intro j
      induction j with
      | zero =>
        intro y _ _
        rw [Function.iterate_zero_apply, QCalculus.pqExpLittle_def]
        refine tsum_congr fun k ↦ ?_
        simp only [QCalculus.pqExpLittleTerm_def, pow_zero, one_div]; ring
      | succ j ih =>
        intro y hy0 hyconv
        obtain ⟨hconv_py, hconv_qy⟩ := hconv_dobinski_step hp hq j hyconv
        have hsum_py : Summable fun k : ℕ ↦
            ((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
              p ^ Nat.choose k 2) * (p * y) ^ k := by
          simpa [mul_assoc] using hasSum_pqInt_mul_pqExpLittleTerm p q (p * y)
            (hp := hp) (hq := hq) (hpq := hpq) j hconv_py
        have hsum_qy : Summable fun k : ℕ ↦
            ((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
              p ^ Nat.choose k 2) * (q * y) ^ k := by
          simpa [mul_assoc] using hasSum_pqInt_mul_pqExpLittleTerm p q (q * y)
            (hp := hp) (hq := hq) (hpq := hpq) j hconv_qy
        rw [Function.iterate_succ_apply', QCalculus.coordMul_apply,
          QCalculus.pqDeriv_congr_of_ne_zero
            (g := fun z ↦ ∑' k : ℕ, ((QCalculus.pqInt p q k ^ j /
              QCalculus.pqFactorial p q k) * p ^ Nat.choose k 2) * z ^ k) hy0
            (ih (p * y) (mul_ne_zero hp.ne' hy0) hconv_py)
            (ih (q * y) (mul_ne_zero hq.ne' hy0) hconv_qy),
          QCalculus.pqDeriv_of_ne_zero hy0, ← hsum_py.tsum_sub hsum_qy, ← tsum_div_const,
          ← ((hsum_py.sub hsum_qy).div_const ((p - q) * y)).tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hpow : (p * y) ^ k - (q * y) ^ k = (p ^ k - q ^ k) * y ^ k := by
          rw [mul_pow, mul_pow, sub_mul]
        have hnum : (p ^ k - q ^ k) / (p - q) = QCalculus.pqInt p q k := by
          rw [QCalculus.pqInt_eq_sub_div hpq]
        calc y * ((((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
              p ^ Nat.choose k 2) * (p * y) ^ k -
            ((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
              p ^ Nat.choose k 2) * (q * y) ^ k) / ((p - q) * y))
            = ((QCalculus.pqInt p q k ^ j / QCalculus.pqFactorial p q k) *
                p ^ Nat.choose k 2) * (((p ^ k - q ^ k) / (p - q)) * y ^ k) := by
              rw [← mul_sub, hpow]; field_simp [sub_ne_zero.mpr hpq, hy0]
          _ = ((QCalculus.pqInt p q k ^ (j + 1) / QCalculus.pqFactorial p q k) *
                p ^ Nat.choose k 2) * y ^ k := by
              rw [hnum, pow_succ]; ring
    have hop : rpowMulPqDeriv p q 1 = fun g ↦ QCalculus.coordMul (QCalculus.pqDeriv p q g) := by
      ext z; simp [rpowMulPqDeriv_apply, QCalculus.coordMul_apply]
    rw [← hT, pqTouchard_def, hop, hcoord n x hx0 hconv, hrec', one_div]

private lemma hasSum_descFactorial_mul_pow_div_factorial (j : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial j : ℝ) * (x ^ k / (k.factorial : ℝ)))
      (x ^ j * Real.exp x) := by
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ i ∈ Finset.range j, (i.descFactorial j : ℝ) * (x ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [hzero, sub_zero]
  have hterm : ∀ k : ℕ, ((k + j).descFactorial j : ℝ) * (x ^ (k + j) / ((k + j).factorial : ℝ)) =
      x ^ j * (x ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hfac : (k + j).descFactorial j * k.factorial = (k + j).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k)
      rw [Nat.add_sub_cancel_right] at hc
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linarith
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkj_ne : ((k + j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + j))
    have hfac' : ((k + j).descFactorial j : ℝ) * (k.factorial : ℝ) = ((k + j).factorial : ℝ) := by
      exact_mod_cast hfac
    calc ((k + j).descFactorial j : ℝ) * (x ^ (k + j) / ((k + j).factorial : ℝ))
        = (((k + j).descFactorial j : ℝ) / ((k + j).factorial : ℝ)) * (x ^ j * x ^ k) := by
            rw [pow_add, add_comm k j]; ring
      _ = (1 / (k.factorial : ℝ)) * (x ^ j * x ^ k) := by
            congr 1; rw [div_eq_div_iff hkj_ne hk_ne, one_mul, hfac']
      _ = x ^ j * (x ^ k / (k.factorial : ℝ)) := by ring
  simp_rw [hterm]
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  simpa using hexp.mul_left (x ^ j)

/-- Remark 3.21 (second part): classical Dobiński formula for Bell polynomials at
$p = q = m = 1$ (correcting $k$ to $k^n$). -/
theorem bellPoly_eq_classical_dobinski (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * x ^ j =
      (1 / Real.exp x) * ∑' k : ℕ, ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k := by
  have hsum : HasSum (fun k : ℕ ↦ ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * x ^ j) := by
    have hfin : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℝ) * (x ^ k / (k.factorial : ℝ))))
        (∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * (x ^ j * Real.exp x)) :=
      hasSum_sum fun j _ ↦ (hasSum_descFactorial_mul_pow_div_factorial j x).mul_left _
    have hcongr : (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℝ) * (x ^ k / (k.factorial : ℝ)))) =
        fun k : ℕ ↦ ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k := by
      ext k
      have hnat := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
      have hreal : (k : ℝ) ^ n = ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * (k.descFactorial j : ℝ) := by exact_mod_cast hnat
      rw [hreal, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcongr] at hfin
    convert hfin using 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum.tsum_eq, one_div, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos x).ne', one_mul]

end Dobinski

section ErrataAndNonVacuity

/-- Discrepancy 4 (Lemma 3.17 proof formula for $\binom{n}{n-k}_{(p,q,h)}$): at
$(p, q, h, n, k) = (2, 1, 1, 2, 1)$, Benaoum's $\binom{2}{1}_{2, 1, 1} = 3/2$, whereas Oussi's
literal formula $p^{k(k-1)} \binom{n}{n-k}_{p,q} \prod_{j=0}^{k-1}(1 + h p^{1-n}[j]_{p,q})$
evaluates to $3$. -/
theorem discrepancy_pqhBinom_formula_counterexample :
    QCalculus.pqhBinom (2 : ℝ) 1 1 2 (2 - 1) ≠
      (2 : ℝ) ^ (1 * (1 - 1)) * QCalculus.pqBinom (2 : ℝ) 1 2 (2 - 1) *
        ∏ j ∈ Finset.range 1, (1 + 1 * (2 : ℝ) ^ (1 - (2 : ℤ)) * QCalculus.pqInt (2 : ℝ) 1 j) := by
  rw [QCalculus.pqhBinom_def, QCalculus.qhBinom_def]
  simp only [Nat.reduceSub, Finset.prod_range_one, mul_zero, QCalculus.pqBinom_one_right,
    QCalculus.pqInt_def, QAnalogue.qBinom_one_right, QAnalogue.qInt_def, Finset.sum_range_succ]
  norm_num

/-- Discrepancy 5 (Lemma 3.18 Eq. (52) / Sec. 3 (3.20)): at $(p, q, m, n, l, x) = (1/2, 1/4, 2,
1, 1, 1)$, Oussi's formula with $p^{(m-k)(m-1)}$ fails. -/
theorem discrepancy_lem318_eq319_counterexample :
    pqTouchard (1 / 2 : ℝ) (1 / 4) 2 (1 + 1) 1 ≠
      ∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        QCalculus.pqhBinom ((1 / 2 : ℝ) ^ ((2 : ℝ) - 1)) ((1 / 4 : ℝ) ^ ((2 : ℝ) - 1))
          (spiveyParam (1 / 2 : ℝ) (1 / 4) 2 ((j : ℝ) + ((2 : ℝ) - 1) * 1)) 1 (1 - k) *
        (1 / 4 : ℝ) ^ ((k : ℝ) * ((j : ℝ) + ((2 : ℝ) - 1) * 1)) *
        (1 / 2 : ℝ) ^ (((2 : ℝ) - (k : ℝ)) * ((2 : ℝ) - 1)) *
        QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) ((j : ℝ) + 1 * ((2 : ℝ) - 1)) ^ (1 - k) *
        tildeGenPqStirlingReal ((2 - 1 : ℝ) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2)
          (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) 1 j *
        (1 : ℝ) ^ ((j : ℝ) + ((2 : ℝ) - 1) * (1 + 1 - (k : ℝ))) *
        pqTouchard (1 / 2 : ℝ) (1 / 4) 2 k ((1 / 2 : ℝ) ^ (1 - k + 1) * 1) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hpq : (1 / 2 : ℝ) ≠ 1 / 4 := by norm_num
  have hlhs : pqTouchard (1 / 2 : ℝ) (1 / 4) 2 (1 + 1) 1 = 25 / 32 := by
    rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq (by norm_num) 2 zero_lt_one
      (by norm_num), tildeGenPqBellPolyTwoBaseReal_def]
    simp only [Real.one_rpow, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, one_pow, mul_one, tildeGenPqStirlingTwoBaseReal_def,
      genPqStirlingTwoBaseReal_succ_zero, genPqStirlingTwoBaseReal_self,
      genPqStirlingTwoBaseReal_succ_succ, QCalculus.pqNumber_def]
    norm_num [show Nat.choose 2 2 = 1 by decide]
  have ht0 : pqTouchard (1 / 2 : ℝ) (1 / 4) 2 0 ((1 / 2 : ℝ) ^ (1 - 0 + 1) * 1) = 1 :=
    pqTouchard_zero_deg hp hq hpq (by norm_num) 2
  have ht1 : pqTouchard (1 / 2 : ℝ) (1 / 4) 2 1 ((1 / 2 : ℝ) ^ (1 - 1 + 1) * 1) = 1 / 4 := by
    rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq (by norm_num) 1 (by norm_num)
      (by norm_num), tildeGenPqBellPolyTwoBaseReal_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      tildeGenPqStirlingTwoBaseReal_def, genPqStirlingTwoBaseReal_succ_zero,
      genPqStirlingTwoBaseReal_self, show Nat.choose 1 2 = 0 by decide, pow_zero]
    norm_num
  rw [hlhs]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    tildeGenPqStirlingReal_def, tildeGenPqStirlingTwoBaseReal_def,
    genPqStirlingTwoBaseReal_succ_zero, genPqStirlingTwoBaseReal_self, mul_zero, zero_mul,
    add_zero, Real.one_rpow, one_mul]
  rw [ht0, ht1]
  simp only [QCalculus.pqhBinom_def, QCalculus.qhBinom_def, spiveyParam_def,
    QAnalogue.qBinom_self, QCalculus.pqNumber_def]
  norm_num

/-- Discrepancy 5 (Theorem 3.16 Eq. (49) / Sec. 3 (3.17)): at $(p, q, m, n, l) = (1/2, 1/4, 2,
1, 1)$, Oussi's literal Eq. (49) omitting $[j + (m-1)l]_{p,q}^{n-k}$ evaluates to
$33/64 \neq 25/32$. -/
theorem discrepancy_thm316_eq316_counterexample :
    tildeGenPqBellNumberReal ((2 - 1 : ℝ) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2)
        (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) (1 + 1) ≠
      ∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        QCalculus.pqhBinom ((1 / 2 : ℝ) ^ ((2 : ℝ) - 1)) ((1 / 4 : ℝ) ^ ((2 : ℝ) - 1))
          (spiveyParam (1 / 2 : ℝ) (1 / 4) 2 ((j : ℝ) + ((2 : ℝ) - 1) * 1)) 1 (1 - k) *
        (1 / 2 : ℝ) ^ (((2 : ℝ) - 1) * (((1 - (k : ℝ)) * (1 + (k : ℝ))) + (k : ℝ) * 1)) *
        (1 / 4 : ℝ) ^ ((k : ℝ) * ((j : ℝ) + 1 * ((2 : ℝ) - 1))) *
        tildeGenPqStirlingReal ((2 - 1 : ℝ) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2)
          (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) 1 j *
        tildeGenPqBellPolyReal ((2 - 1 : ℝ) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2)
          (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) k ((1 / 2 : ℝ) ^ (1 + 1 - k)) := by
  rw [tildeGenPqBellNumberReal_def, tildeGenPqBellNumberTwoBaseReal_def,
    tildeGenPqBellPolyTwoBaseReal_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
    mul_one, tildeGenPqStirlingTwoBaseReal_def, tildeGenPqStirlingReal_def,
    tildeGenPqBellPolyReal_def, tildeGenPqBellPolyTwoBaseReal_def,
    genPqStirlingTwoBaseReal_succ_zero, genPqStirlingTwoBaseReal_self,
    genPqStirlingTwoBaseReal_succ_succ, QCalculus.pqNumber_def, QCalculus.pqhBinom_def,
    QCalculus.qhBinom_def, spiveyParam_def, QAnalogue.qBinom_self]
  norm_num [show Nat.choose 2 2 = 1 by decide]

/-- Discrepancy 5 (Proposition 3.20 Dobiński formula): at $(p, q, m, n, x) = (1/2, 1/4, 2, 3, 1)$,
Oussi's single-base $\tilde{\mathfrak{B}}_{1/2; 3/4 \mid 3; 1/2, 1/16}(1)$ does not equal the
Dobiński series (which matches the two-base Bell polynomial). -/
theorem discrepancy_prop320_dobinski_counterexample :
    tildeGenPqBellPolyReal ((2 - 1 : ℝ) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2)
        (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) 3 1 ≠
      (1 / QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) ((1 / 2 : ℝ) ^ 3 * 1)) *
        ∑' k : ℕ, dobinskiTerm (1 / 2 : ℝ) (1 / 4) 2 3 1 k := by
  rw [← tildeGenPqBellPolyTwoBaseReal_eq_dobinski (p := (1 / 2 : ℝ)) (q := 1 / 4) (x := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 zero_lt_one (by norm_num)]
  have hd := discrepancy_thm313_eq314_counterexample
  rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 3 zero_lt_one (by norm_num)] at hd
  simp only [Real.one_rpow, one_mul] at hd
  exact hd.symm

/-- Remark 3.21 typo: at $n = 2$ and $x = 1$, replacing $k^n$ with $k$ gives $1 \neq 2 = B_2$. -/
theorem discrepancy_rem321_classical_counterexample :
    ∑ j ∈ Finset.range (2 + 1), (Nat.stirlingSecond 2 j : ℝ) * (1 : ℝ) ^ j ≠
      (1 / Real.exp 1) * ∑' k : ℕ, ((k : ℝ) / (k.factorial : ℝ)) * (1 : ℝ) ^ k := by
  have h1 : (∑ j ∈ Finset.range (2 + 1), (Nat.stirlingSecond 2 j : ℝ) * (1 : ℝ) ^ j) = 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      mul_one]
    norm_num [Nat.stirlingSecond]
  have h2 : (1 / Real.exp 1) * ∑' k : ℕ, ((k : ℝ) / (k.factorial : ℝ)) * (1 : ℝ) ^ k = 1 := by
    have hc := (bellPoly_eq_classical_dobinski 1 1).symm
    simpa [Finset.sum_range_succ, pow_one, Nat.stirlingSecond] using hc
  rw [h1, h2]; norm_num

/-- Joint non-vacuity check on the intended domain $(p, q, m, n, l, x) = (1/2, 1/4, 2, 1, 1, 1)$:
all standing hypotheses of Lemma 3.18, Theorem 3.16, and Proposition 3.20 hold jointly, with
explicit non-degenerate evaluations. -/
theorem joint_nonvacuity_spivey_dobinski :
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 4
    let m : ℝ := 2
    let n : ℕ := 1
    let l : ℕ := 1
    let x : ℝ := 1
    (0 < p ∧ 0 < q ∧ p ≠ q ∧ m ≠ 0 ∧ 0 < x ∧
      max 1 (max p q ^ (n + l)) * |(p - q) * x| < max p q) ∧
    pqTouchard p q m (n + l) x = 25 / 32 ∧
    tildeGenPqBellNumberTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m)
      p (p ^ m) (q ^ m) (n + l) = 25 / 32 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2 zero_lt_one (by norm_num), Real.one_rpow, one_mul,
      tildeGenPqBellPolyTwoBaseReal_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      mul_one, tildeGenPqStirlingTwoBaseReal_def, genPqStirlingTwoBaseReal_succ_zero,
      genPqStirlingTwoBaseReal_self, genPqStirlingTwoBaseReal_succ_succ, QCalculus.pqNumber_def]
    norm_num [show Nat.choose 2 2 = 1 by decide]
  · rw [tildeGenPqBellNumberTwoBaseReal_def, tildeGenPqBellPolyTwoBaseReal_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      mul_one, tildeGenPqStirlingTwoBaseReal_def, genPqStirlingTwoBaseReal_succ_zero,
      genPqStirlingTwoBaseReal_self, genPqStirlingTwoBaseReal_succ_succ, QCalculus.pqNumber_def]
    norm_num [show Nat.choose 2 2 = 1 by decide]

end ErrataAndNonVacuity

end Papers.arxiv_2106_12935
