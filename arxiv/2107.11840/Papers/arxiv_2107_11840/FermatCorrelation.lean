module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11840.Basic
public import Papers.arxiv_2107_11840.ComplexityCorrelation
public import Papers.arxiv_2107_11840.FermatQuotient

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Correlation and Complexity Bounds for the Fermat Quotient Threshold Sequence

This module proves the Chen--Ostafe--Winterhof second-order correlation bound
$C_2(\mathcal{E}, N) \le 20 p (\log p)^3$ (Eq. (10)) and the resulting linear
complexity, $K$-error linear complexity, and maximum-order complexity lower bounds for the Fermat
quotient threshold sequence $\mathcal{E}$ in Section 3 of `arXiv:2107.11840v1`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_11840.norm_sum_fermatThresholdSeq_pair_le`: the Chen--Ostafe--Winterhof
  bound $\bigl\|\sum_{n=0}^{U-1} (-1)^{e_{n + d_1} + e_{n + d_2}}\bigr\| \le 20 p (\log p)^3$.
- `Papers.arxiv_2107_11840.aperiodicCorrelation_fermatThresholdSeq_le`:
  $C_2(\mathcal{E}, N) \le 20 p (\log p)^3$ for $3 \le p$ and $N \le p^2$.
- `Papers.arxiv_2107_11840.nthLinearComplexity_fermatThresholdSeq_gt`,
  `Papers.arxiv_2107_11840.exists_const_nthLinearComplexity_fermatThresholdSeq_ge`,
  `Papers.arxiv_2107_11840.exists_prime_fermatThresholdSeq_rpow_lt`: concrete and asymptotic
  $N$th linear complexity lower bounds within a single period $N \le p^2$, together with regime
  non-vacuity for $0 < \varepsilon < 1$.
- `Papers.arxiv_2107_11840.nthMaxOrderComplexity_fermatThresholdSeq_gt_logb`,
  `Papers.arxiv_2107_11840.nthMaxOrderComplexity_fermatThresholdSeq_gt_log`: base-2 and natural
  logarithm lower bounds on $N$th maximum-order complexity.
- `Papers.arxiv_2107_11840.kErrorLinearComplexity_fermatThresholdSeq_gt`,
  `Papers.arxiv_2107_11840.exists_prime_kErrorLinearComplexity_fermatThresholdSeq`: lower bound
  $\log N < L(S', N)$ allowing up to $N / 10$ entry switches for $200 p (\log p)^3 < N \le p^2$,
  with a perturbed non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2107.11840v1`, Section 3, Eq. (10), Corollaries 7--8, Table 2):
  `aperiodicCorrelation_fermatThresholdSeq_le`,
  `nthLinearComplexity_fermatThresholdSeq_gt`,
  `exists_const_nthLinearComplexity_fermatThresholdSeq_ge`,
  `nthMaxOrderComplexity_fermatThresholdSeq_gt_logb`,
  `nthMaxOrderComplexity_fermatThresholdSeq_gt_log`,
  `kErrorLinearComplexity_fermatThresholdSeq_gt`.

## Formalization notes

- Because `fermatThresholdSeq p` is $p^2$-periodic, $L(\mathcal{E}, N) \le p^2$ for all $N$; the
  asymptotic linear complexity bound requires restricting prefix lengths to a single period
  $N \le p^2$ (`exists_const_nthLinearComplexity_fermatThresholdSeq_ge`, with non-vacuity for
  $0 < \varepsilon < 1$ in `exists_prime_fermatThresholdSeq_rpow_lt`).
- Flipping $K$ entries can change the order-$2$ correlation sum by up to $4 K$ rather than $2 K$,
  and $\log N < L(S', N)$ requires $200 p (\log p)^3 < N \le p^2$ with at most $N / 10$ entry
  switches (`kErrorLinearComplexity_fermatThresholdSeq_gt`).
-/

public section

namespace Papers.arxiv_2107_11840

section LocalHelpers

private lemma one_div_add_one_lt_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hx1)
    ((div_lt_one hx1).mpr (lt_add_one x)).ne
  have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [Real.log_div hx.ne' hx1.ne', hsub] at hlt; linarith

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h56 := one_div_add_one_lt_log_add_one_sub_log (x := 5) (by norm_num)
  have hpow : Real.log (((6 : ℝ) / 5) ^ 6) < Real.log 3 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h56 hpow; linarith

private lemma thirtyTwo_div_thirteen_lt_log_thirteen : (32 : ℝ) / 13 < Real.log 13 := by
  have h25 := one_div_add_one_lt_log_add_one_sub_log (x := 25) (by norm_num)
  have hpow : Real.log (((26 : ℝ) / 25) ^ 64) < Real.log 13 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h25 hpow; linarith

private lemma sum_stdAddChar_mul_eq_ite {p : ℕ} [NeZero p] (x : ZMod p) :
    (∑ j : ZMod p, ZMod.stdAddChar (j * x)) = if x = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) x (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h; exact h.trans (by split_ifs <;> simp)

private lemma sum_zmod_eq_sum_range {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (F : ZMod p → M) :
    (∑ z : ZMod p, F z) = ∑ r ∈ Finset.range p, F (r : ZMod p) :=
  Finset.sum_bij (fun (z : ZMod p) _ ↦ z.val) (fun z _ ↦ Finset.mem_range.mpr (ZMod.val_lt z))
    (fun _ _ _ _ h ↦ ZMod.val_injective p h)
    (fun r hr ↦ ⟨(r : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
    (fun z _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hfactor : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) by push_cast; ring,
      show Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_comm Complex.I ((θ / 2 : ℝ) : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_norm : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I ((θ / 2 : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I]
  have htwo_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hfactor, hsin, norm_mul, hexp_norm, one_mul, norm_mul, norm_mul, htwo_norm,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

end LocalHelpers

/-! ### Incomplete Geometric Character Sums and Block Decomposition -/

section GeometricSumsAndBlocks

private lemma norm_sum_range_stdAddChar_mul_le {p : ℕ} [NeZero p] {j : ℕ}
    (hj1 : 1 ≤ j) (hjp : j < p) (M : ℕ) :
    ‖∑ y ∈ Finset.range M, ZMod.stdAddChar ((j : ZMod p) * (y : ZMod p))‖ ≤
      (p : ℝ) / (2 * (min j (p - j) : ℝ)) := by
  set ζ : ℂ := ZMod.stdAddChar (j : ZMod p)
  have hjZ_ne : (j : ZMod p) ≠ 0 := fun h0 ↦ by
    have hval := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hjp, ZMod.val_zero] at hval; omega
  have hζ_ne : ζ ≠ 1 := fun h1 ↦
    hjZ_ne (ZMod.injective_stdAddChar (h1.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm))
  have hpow : ∀ y : ℕ, ZMod.stdAddChar ((j : ZMod p) * (y : ZMod p)) = ζ ^ y := fun y ↦ by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp_rw [hpow, geom_sum_eq hζ_ne M, norm_div]
  have hnum : ‖ζ ^ M - 1‖ ≤ 2 := by
    have hζ_norm : ‖ζ‖ = 1 := Circle.norm_coe (ZMod.toCircle (j : ZMod p))
    calc ‖ζ ^ M - 1‖ ≤ ‖ζ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hζ_norm, one_pow, norm_one]; norm_num
  have hζ_exp : ζ = Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
    dsimp [ζ]; rw [← Int.cast_natCast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  have hdenom_sin : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * (j : ℝ) / (p : ℝ))| := by
    rw [hζ_exp, norm_exp_I_mul_sub_one,
      show 2 * Real.pi * (j : ℝ) / (p : ℝ) / 2 = Real.pi * (j : ℝ) / (p : ℝ) by ring]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hsin_lb : 2 * min (j : ℝ) ((p : ℝ) - (j : ℝ)) / (p : ℝ) ≤
      |Real.sin (Real.pi * (j : ℝ) / (p : ℝ))| := by
    rcases le_total (2 * j) p with hj_half | hj_half
    · have hj2 : 2 * (j : ℝ) ≤ p := by exact_mod_cast hj_half
      rw [min_eq_left (by linarith)]
      have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (j : ℝ) / (p : ℝ))
        (by rw [div_le_div_iff₀ hp_pos zero_lt_two]; nlinarith [Real.pi_pos])
      rw [show 2 / Real.pi * (Real.pi * (j : ℝ) / (p : ℝ)) = 2 * (j : ℝ) / (p : ℝ) by
        field_simp [Real.pi_pos.ne']] at hsin
      exact hsin.trans (le_abs_self _)
    · have hj2 : (p : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hj_half
      have hj_le : (j : ℝ) ≤ p := by exact_mod_cast hjp.le
      rw [min_eq_right (by linarith), show Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) =
          Real.sin (Real.pi * ((p : ℝ) - (j : ℝ)) / (p : ℝ)) by
        rw [← Real.sin_pi_sub]; congr 1; field_simp [hp_pos.ne']]
      have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * ((p : ℝ) - (j : ℝ)) / (p : ℝ))
        (by rw [div_le_div_iff₀ hp_pos zero_lt_two]; nlinarith [Real.pi_pos])
      rw [show 2 / Real.pi * (Real.pi * ((p : ℝ) - (j : ℝ)) / (p : ℝ)) =
        2 * ((p : ℝ) - (j : ℝ)) / (p : ℝ) by field_simp [Real.pi_pos.ne']] at hsin
      exact hsin.trans (le_abs_self _)
  have hj_real1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjp_real : (j : ℝ) + 1 ≤ p := by exact_mod_cast hjp
  have hmin_pos : (0 : ℝ) < min (j : ℝ) ((p : ℝ) - (j : ℝ)) := lt_min (by linarith) (by linarith)
  have hdenom_lb : 4 * min (j : ℝ) ((p : ℝ) - (j : ℝ)) / (p : ℝ) ≤ ‖ζ - 1‖ := by
    rw [hdenom_sin]
    calc 4 * min (j : ℝ) ((p : ℝ) - (j : ℝ)) / (p : ℝ) =
          2 * (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ)) / (p : ℝ)) := by ring
      _ ≤ 2 * |Real.sin (Real.pi * (j : ℝ) / (p : ℝ))| :=
          mul_le_mul_of_nonneg_left hsin_lb zero_le_two
  calc ‖ζ ^ M - 1‖ / ‖ζ - 1‖ ≤ 2 / (4 * min (j : ℝ) ((p : ℝ) - (j : ℝ)) / (p : ℝ)) :=
      div_le_div₀ zero_le_two hnum (by positivity) hdenom_lb
    _ = (p : ℝ) / (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ))) := by
      field_simp [hp_pos.ne', hmin_pos.ne']; ring

private lemma sum_Ico_one_div_min_le {p : ℕ} (hp : 3 ≤ p) (hp_odd : p % 2 = 1) :
    ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / (min j (p - j) : ℝ) ≤ 2 * (1 + Real.log p) := by
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ p)]
  have hlow : (∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (min j (p - j) : ℝ)) =
      ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hj2 : 2 * (j : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * j ≤ p)
      rw [min_eq_left (by linarith)]
  have hhigh : (∑ j ∈ Finset.Ico (k + 1) p, (1 : ℝ) / (min j (p - j) : ℝ)) =
      ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ p - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact ⟨p - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hj2 : 2 * (j : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * j ≤ p)
        rw [Nat.cast_sub (by omega), show (p : ℝ) - ((p : ℝ) - (j : ℝ)) = (j : ℝ) by ring,
          min_eq_right (by linarith)])
  rw [hlow, hhigh, ← two_mul]
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hharm : (∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ)) = (harmonic k : ℝ) := by
    rw [hIco, harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ one_div (j : ℝ)
  rw [hharm]
  have hbound := harmonic_le_one_add_log k
  have hlog : Real.log (k : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k ≤ p))
  linarith

private def blockLen (p U x : ℕ) : ℕ :=
  if x < U then (U - x - 1) / p + 1 else 0

private lemma blockLen_le {p U x : ℕ} (hU : U ≤ p ^ 2) : blockLen p U x ≤ p := by
  rw [blockLen]
  split_ifs with hx
  · have hlt : U - x - 1 < p * p := by have hp2 : p ^ 2 = p * p := sq p; omega
    have hdiv : (U - x - 1) / p < p := Nat.div_lt_of_lt_mul hlt
    omega
  · exact Nat.zero_le p

private lemma blockLen_eq_div_add_ite {p U x : ℕ} (hp : 0 < p) (hxp : x < p) :
    blockLen p U x = U / p + if x < U % p then 1 else 0 := by
  rw [blockLen]
  obtain ⟨pq, hpq⟩ : ∃ pq, pq = p * (U / p) := ⟨p * (U / p), rfl⟩
  have hdiv_mod : U = pq + U % p := by rw [hpq, Nat.div_add_mod]
  have hmod_lt : U % p < p := Nat.mod_lt U hp
  split_ifs with hxU hxR hxR
  · have hsub : U - x - 1 = pq + (U % p - x - 1) := by omega
    have hdiv0 : (U % p - x - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsub, hpq, Nat.mul_add_div hp, hdiv0, add_zero]
  · have hp_le_U : p ≤ U := by
      by_contra hUp; have hmod_eq : U % p = U := Nat.mod_eq_of_lt (by omega); omega
    have hq_pos : 1 ≤ U / p := Nat.div_pos hp_le_U hp
    have hp_le_pq : p ≤ pq := by rw [hpq]; exact Nat.le_mul_of_pos_right p hq_pos
    have hsub : U - x - 1 = (pq - p) + (p + U % p - x - 1) := by omega
    have hpq_sub : pq - p = p * (U / p - 1) := by
      rw [hpq, Nat.mul_sub_left_distrib, mul_one]
    have hdiv0 : (p + U % p - x - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsub, hpq_sub, Nat.mul_add_div hp, hdiv0, add_zero]; omega
  · have hle : U % p ≤ U := Nat.mod_le U p; omega
  · have hq0 : U / p = 0 := Nat.div_eq_of_lt (by omega); omega

private lemma sum_range_eq_sum_sigma_blockLen {p U : ℕ} (hp : 0 < p) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.range U, f n =
      ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range (blockLen p U x), f (x + p * y) := by
  rw [Finset.sum_sigma']; symm
  refine Finset.sum_bij' (fun q _ ↦ q.1 + p * q.2) (fun n _ ↦ ⟨n % p, n / p⟩)
    (fun q hq ↦ ?_) (fun n hn ↦ ?_) (fun q hq ↦ ?_) (fun n _ ↦ Nat.mod_add_div n p)
    (fun _ _ ↦ rfl)
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    rw [Finset.mem_range]; rcases hq with ⟨hxp, hy⟩; rw [blockLen] at hy
    split_ifs at hy with hxU
    · have hy_le : q.2 ≤ (U - q.1 - 1) / p := by omega
      have hmul : p * q.2 ≤ U - q.1 - 1 := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hy_le
      omega
    · simp at hy
  · rw [Finset.mem_range] at hn
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range, blockLen]; dsimp only
    have hmod_lt : n % p < p := Nat.mod_lt n hp
    have hmod_le : n % p ≤ n := Nat.mod_le n p
    have hxU : n % p < U := by omega
    rw [ite_eq_left hxU]; refine ⟨hmod_lt, ?_⟩
    obtain ⟨pq, hpq⟩ : ∃ pq, pq = (n / p) * p := ⟨(n / p) * p, rfl⟩
    have hdm : n % p + pq = n := by rw [hpq, mul_comm, Nat.mod_add_div]
    have hmul_le : (n / p) * p ≤ U - n % p - 1 := by omega
    have hdiv_le : n / p ≤ (U - n % p - 1) / p := (Nat.le_div_iff_mul_le hp).mpr hmul_le
    omega
  · rw [Finset.mem_sigma, Finset.mem_range] at hq
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.1]
    · simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hq.1]

end GeometricSumsAndBlocks

/-! ### Second-Order Correlation Bound for the Fermat Quotient Threshold Sequence -/

section CorrelationBound

private noncomputable def corrInnerSum (p U d₁ d₂ : ℕ) [NeZero p] (h₁ h₂ : ZMod p) : ℂ :=
  ∑ n ∈ Finset.range U,
    ZMod.stdAddChar
      (h₁ * (fermatQuotient p ((n + d₁ : ℕ) : ℤ) : ZMod p) +
        h₂ * (fermatQuotient p ((n + d₂ : ℕ) : ℤ) : ZMod p))

private def phaseSlope (p d₁ d₂ : ℕ) (h₁ h₂ : ZMod p) (x : ℕ) : ZMod p :=
  -(h₁ * ((x + d₁ : ℕ) : ZMod p)⁻¹ + h₂ * ((x + d₂ : ℕ) : ZMod p)⁻¹)

private lemma norm_corrInnerSum_le_sum_blockLen (p U d₁ d₂ : ℕ) [Fact p.Prime] [NeZero p]
    (h₁ h₂ : ZMod p) :
    ‖corrInnerSum p U d₁ d₂ h₁ h₂‖ ≤
      ∑ x ∈ Finset.range p,
        ‖∑ y ∈ Finset.range (blockLen p U x),
          ZMod.stdAddChar (phaseSlope p d₁ d₂ h₁ h₂ x * (y : ZMod p))‖ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [corrInnerSum, sum_range_eq_sum_sigma_blockLen hp_pos]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  set c : ZMod p :=
    h₁ * (fermatQuotient p ((x + d₁ : ℕ) : ℤ) : ZMod p) +
      h₂ * (fermatQuotient p ((x + d₂ : ℕ) : ℤ) : ZMod p)
  have hterm : ∀ y : ℕ,
      ZMod.stdAddChar
        (h₁ * (fermatQuotient p ((x + p * y + d₁ : ℕ) : ℤ) : ZMod p) +
          h₂ * (fermatQuotient p ((x + p * y + d₂ : ℕ) : ℤ) : ZMod p)) =
        ZMod.stdAddChar c *
          ZMod.stdAddChar (phaseSlope p d₁ d₂ h₁ h₂ x * (y : ZMod p)) := fun y ↦ by
    rw [← AddChar.map_add_eq_mul]; congr 1
    have hq1 : (fermatQuotient p ((x + p * y + d₁ : ℕ) : ℤ) : ZMod p) =
        (fermatQuotient p ((x + d₁ : ℕ) : ℤ) : ZMod p) -
          ((x + d₁ : ℕ) : ZMod p)⁻¹ * (y : ZMod p) := by
      rw [show ((x + p * y + d₁ : ℕ) : ℤ) = ((x + d₁ : ℕ) : ℤ) + (p : ℤ) * (y : ℤ) by
          push_cast; ring,
        fermatQuotient_add_mul_prime ((x + d₁ : ℕ) : ℤ) (y : ℤ)]
      push_cast; rfl
    have hq2 : (fermatQuotient p ((x + p * y + d₂ : ℕ) : ℤ) : ZMod p) =
        (fermatQuotient p ((x + d₂ : ℕ) : ℤ) : ZMod p) -
          ((x + d₂ : ℕ) : ZMod p)⁻¹ * (y : ZMod p) := by
      rw [show ((x + p * y + d₂ : ℕ) : ℤ) = ((x + d₂ : ℕ) : ℤ) + (p : ℤ) * (y : ℤ) by
          push_cast; ring,
        fermatQuotient_add_mul_prime ((x + d₂ : ℕ) : ℤ) (y : ℤ)]
      push_cast; rfl
    rw [hq1, hq2]; dsimp [c, phaseSlope]; ring
  have hc_norm : ‖ZMod.stdAddChar c‖ = 1 := Circle.norm_coe (ZMod.toCircle c)
  simp_rw [hterm, ← Finset.mul_sum, norm_mul, hc_norm, one_mul]; exact le_rfl

private lemma norm_sum_range_stdAddChar_general_le {p : ℕ} [NeZero p] (M : ℕ) (hM : M ≤ p)
    (α : ZMod p) :
    ‖∑ y ∈ Finset.range M, ZMod.stdAddChar (α * (y : ZMod p))‖ ≤
      if α = 0 then (p : ℝ) else (p : ℝ) / (2 * (min α.val (p - α.val) : ℝ)) := by
  split_ifs with hα
  · rw [hα]
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
    exact_mod_cast hM
  · have hval_lt : α.val < p := ZMod.val_lt α
    have hval_pos : 1 ≤ α.val := by
      by_contra h0; have hv0 : α.val = 0 := by omega
      exact hα (by rw [← ZMod.natCast_zmod_val α, hv0, Nat.cast_zero])
    have hcast : (α.val : ZMod p) = α := ZMod.natCast_zmod_val α
    have hle := norm_sum_range_stdAddChar_mul_le hval_pos hval_lt M
    rwa [hcast] at hle

private lemma norm_sum_range_stdAddChar_le_p {p : ℕ} [NeZero p] (M : ℕ) (hM : M ≤ p)
    (α : ZMod p) :
    ‖∑ y ∈ Finset.range M, ZMod.stdAddChar (α * (y : ZMod p))‖ ≤ (p : ℝ) := by
  refine (norm_sum_range_stdAddChar_general_le M hM α).trans ?_
  split_ifs with hα
  · exact le_rfl
  · have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hval_lt : α.val < p := ZMod.val_lt α
    have hval_pos : 1 ≤ α.val := by
      by_contra h0; have hv0 : α.val = 0 := by omega
      exact hα (by rw [← ZMod.natCast_zmod_val α, hv0, Nat.cast_zero])
    have h1 : (1 : ℝ) ≤ α.val := by exact_mod_cast hval_pos
    have h2 : (α.val : ℝ) + 1 ≤ p := by exact_mod_cast hval_lt
    have hmin : (1 : ℝ) ≤ min (α.val : ℝ) ((p : ℝ) - (α.val : ℝ)) := le_min h1 (by linarith)
    rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma norm_corrInnerSum_antiDiag_le {p U d₁ d₂ : ℕ} [Fact p.Prime] [NeZero p]
    (hd : d₁ < d₂) (hd2 : d₂ < p ^ 2)
    (hmod : (d₁ : ZMod p) = (d₂ : ZMod p)) {h₁ : ZMod p} (hh₁ : h₁ ≠ 0) :
    ‖corrInnerSum p U d₁ d₂ h₁ (-h₁)‖ ≤ (p : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hdvd : p ∣ d₂ - d₁ := (ZMod.natCast_eq_zero_iff (d₂ - d₁) p).mp
    (by rw [Nat.cast_sub hd.le, hmod, sub_self])
  set k : ℕ := (d₂ - d₁) / p
  have hk_eq : d₂ = d₁ + p * k := by have hpk : p * k = d₂ - d₁ := Nat.mul_div_cancel' hdvd; omega
  have hk_lt : k < p := Nat.lt_of_mul_lt_mul_left (by rw [← sq]; omega : p * k < p * p)
  set c : ZMod p := h₁ * (k : ZMod p)
  have hc_ne : c ≠ 0 := mul_ne_zero hh₁ fun hk0 ↦ by
    have hval := congr_arg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hval
    rw [hval, mul_zero, add_zero] at hk_eq
    omega
  let F : ℕ → ℂ := fun x ↦ ZMod.stdAddChar (c * ((x + d₁ : ℕ) : ZMod p)⁻¹)
  have hsum_eq : corrInnerSum p U d₁ d₂ h₁ (-h₁) =
      ∑ x ∈ Finset.range p, (blockLen p U x : ℂ) * F x := by
    rw [corrInnerSum, sum_range_eq_sum_sigma_blockLen hp_pos]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm : ∀ y : ℕ,
        ZMod.stdAddChar
          (h₁ * (fermatQuotient p ((x + p * y + d₁ : ℕ) : ℤ) : ZMod p) +
            (-h₁) * (fermatQuotient p ((x + p * y + d₂ : ℕ) : ℤ) : ZMod p)) = F x := fun y ↦ by
      dsimp [F]; congr 1
      have hfq2 :
          (fermatQuotient p ((x : ℤ) + (p : ℤ) * (y : ℤ) + (d₂ : ℤ)) : ZMod p) =
            (fermatQuotient p ((x : ℤ) + (p : ℤ) * (y : ℤ) + (d₁ : ℤ)) : ZMod p) -
              ((x + d₁ : ℕ) : ZMod p)⁻¹ * (k : ZMod p) := by
        rw [show (x : ℤ) + (p : ℤ) * (y : ℤ) + (d₂ : ℤ) =
            ((x : ℤ) + (p : ℤ) * (y : ℤ) + (d₁ : ℤ)) + (p : ℤ) * (k : ℤ) by
            rw [hk_eq]; push_cast; ring,
          fermatQuotient_add_mul_prime]
        push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]
      rw [hfq2]; dsimp [c]; ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfull_zero : (∑ x ∈ Finset.range p, F x) = 0 := by
    have hF_zmod : (∑ x ∈ Finset.range p, F x) =
        ∑ z : ZMod p, ZMod.stdAddChar (c * (z + (d₁ : ZMod p))⁻¹) := by
      rw [sum_zmod_eq_sum_range (fun z : ZMod p ↦ ZMod.stdAddChar (c * (z + (d₁ : ZMod p))⁻¹))]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [F]; push_cast; rfl
    have hshift : (∑ z : ZMod p, ZMod.stdAddChar (c * (z + (d₁ : ZMod p))⁻¹)) =
        ∑ w : ZMod p, ZMod.stdAddChar (c * w⁻¹) :=
      Fintype.sum_equiv (Equiv.addRight (d₁ : ZMod p)) _ _ fun _ ↦ rfl
    rw [hF_zmod, hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      inv_zero, mul_zero, AddChar.map_zero_eq_one]
    have hbij :
        (∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (c * w⁻¹)) =
          ∑ u ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar u :=
      Finset.sum_bij' (fun w _ ↦ c * w⁻¹) (fun u _ ↦ c * u⁻¹)
        (fun w hw ↦ Finset.mem_erase.mpr
          ⟨mul_ne_zero hc_ne (inv_ne_zero (Finset.mem_erase.mp hw).1), Finset.mem_univ _⟩)
        (fun u hu ↦ Finset.mem_erase.mpr
          ⟨mul_ne_zero hc_ne (inv_ne_zero (Finset.mem_erase.mp hu).1), Finset.mem_univ _⟩)
        (fun _ _ ↦ by rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul])
        (fun _ _ ↦ by rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul])
        (fun _ _ ↦ rfl)
    have hall : (1 : ℂ) + ∑ u ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar u =
        ∑ u : ZMod p, ZMod.stdAddChar u := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
        AddChar.map_zero_eq_one]
    rw [hbij, hall]
    have h1 := sum_stdAddChar_mul_eq_ite (1 : ZMod p)
    rw [ite_eq_right one_ne_zero] at h1; simpa using h1
  set Q : ℕ := U / p
  set R : ℕ := U % p
  have hR_lt : R < p := Nat.mod_lt U hp_pos
  have hdecomp :
      (∑ x ∈ Finset.range p, (blockLen p U x : ℂ) * F x) =
        (Q : ℂ) * (∑ x ∈ Finset.range p, F x) + ∑ x ∈ Finset.range R, F x := by
    have hterm : ∀ x ∈ Finset.range p,
        (blockLen p U x : ℂ) * F x = (Q : ℂ) * F x + (if x < R then F x else 0) := fun x hx ↦ by
      rw [blockLen_eq_div_add_ite hp_pos (Finset.mem_range.mp hx)]; split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      show (Finset.range p).filter (fun x ↦ x < R) = Finset.range R from by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [hsum_eq, hdecomp, hfull_zero, mul_zero, zero_add]
  refine (norm_sum_le _ _).trans ?_
  have hnormF : ∀ x : ℕ, ‖F x‖ = 1 := fun x ↦ Circle.norm_coe (ZMod.toCircle _)
  simp_rw [hnormF, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast hR_lt.le

private lemma norm_corrInnerSum_same_mod_le {p U d₁ d₂ : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 3 ≤ p) (hU : U ≤ p ^ 2) (hmod : (d₁ : ZMod p) = (d₂ : ZMod p)) {h₁ h₂ : ZMod p}
    (hsum_ne : h₁ + h₂ ≠ 0) :
    ‖corrInnerSum p U d₁ d₂ h₁ h₂‖ ≤ 2 * (p : ℝ) + (p : ℝ) * Real.log p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  refine (norm_corrInnerSum_le_sum_blockLen p U d₁ d₂ h₁ h₂).trans ?_
  set x₀ : ℕ := (-(d₁ : ZMod p)).val
  have hx₀_mem : x₀ ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
  rw [← Finset.add_sum_erase (Finset.range p) _ hx₀_mem]
  have hx₀_le := norm_sum_range_stdAddChar_le_p (blockLen p U x₀) (blockLen_le hU)
    (phaseSlope p d₁ d₂ h₁ h₂ x₀)
  have hslope_eq : ∀ x : ℕ,
      phaseSlope p d₁ d₂ h₁ h₂ x = -(h₁ + h₂) * ((x + d₁ : ℕ) : ZMod p)⁻¹ := fun x ↦ by
    dsimp [phaseSlope]
    rw [show ((x + d₂ : ℕ) : ZMod p) = ((x + d₁ : ℕ) : ZMod p) by push_cast; rw [hmod]]; ring
  have hslope_ne : ∀ x ∈ (Finset.range p).erase x₀, phaseSlope p d₁ d₂ h₁ h₂ x ≠ 0 := by
    intro x hx; rw [Finset.mem_erase, Finset.mem_range] at hx; rw [hslope_eq]
    refine mul_ne_zero (neg_ne_zero.mpr hsum_ne) (inv_ne_zero fun hxd0 ↦ hx.1 ?_)
    push_cast at hxd0
    have hval := congr_arg ZMod.val (eq_neg_of_add_eq_zero_left hxd0)
    rwa [ZMod.val_natCast_of_lt hx.2] at hval
  let φ : ℕ → ℕ := fun x ↦ (phaseSlope p d₁ d₂ h₁ h₂ x).val
  have hinj : Set.InjOn φ ↑((Finset.range p).erase x₀) := by
    intro x₁ hx₁ x₂ hx₂ hφ
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hx₁ hx₂; dsimp [φ] at hφ
    have hcast : phaseSlope p d₁ d₂ h₁ h₂ x₁ = phaseSlope p d₁ d₂ h₁ h₂ x₂ := by
      rw [← ZMod.natCast_zmod_val (phaseSlope p d₁ d₂ h₁ h₂ x₁),
        ← ZMod.natCast_zmod_val (phaseSlope p d₁ d₂ h₁ h₂ x₂), hφ]
    rw [hslope_eq, hslope_eq] at hcast
    have hbase_eq := inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr hsum_ne) hcast)
    have hxZ : (x₁ : ZMod p) = (x₂ : ZMod p) := by
      push_cast at hbase_eq; exact add_right_cancel hbase_eq
    have hval := congr_arg ZMod.val hxZ
    rwa [ZMod.val_natCast_of_lt hx₁.2, ZMod.val_natCast_of_lt hx₂.2] at hval
  have hmaps : ((Finset.range p).erase x₀).image φ ⊆ Finset.Ico 1 p := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩; rw [Finset.mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    by_contra h0; have hv0 : φ x = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0); dsimp [φ] at hv0
    exact hslope_ne x hx
      (by rw [← ZMod.natCast_zmod_val (phaseSlope p d₁ d₂ h₁ h₂ x), hv0, Nat.cast_zero])
  have herase_le :
      (∑ x ∈ (Finset.range p).erase x₀,
        ‖∑ y ∈ Finset.range (blockLen p U x),
          ZMod.stdAddChar (phaseSlope p d₁ d₂ h₁ h₂ x * (y : ZMod p))‖) ≤
        (p : ℝ) * (1 + Real.log p) := by
    calc (∑ x ∈ (Finset.range p).erase x₀,
          ‖∑ y ∈ Finset.range (blockLen p U x),
            ZMod.stdAddChar (phaseSlope p d₁ d₂ h₁ h₂ x * (y : ZMod p))‖)
        ≤ ∑ x ∈ (Finset.range p).erase x₀,
            (p : ℝ) / (2 * (min (φ x) (p - φ x) : ℝ)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have h := norm_sum_range_stdAddChar_general_le (blockLen p U x) (blockLen_le hU)
            (phaseSlope p d₁ d₂ h₁ h₂ x)
          rwa [ite_eq_right (hslope_ne x hx)] at h
      _ = ∑ j ∈ ((Finset.range p).erase x₀).image φ, (p : ℝ) / (2 * (min j (p - j) : ℝ)) :=
          (Finset.sum_image (f := fun j : ℕ ↦ (p : ℝ) / (2 * (min j (p - j) : ℝ))) hinj).symm
      _ ≤ ∑ j ∈ Finset.Ico 1 p, (p : ℝ) / (2 * (min j (p - j) : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun j hj _ ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
          have hjp : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj.2
          have hj_pos : (0 : ℝ) < min (j : ℝ) ((p : ℝ) - (j : ℝ)) :=
            lt_min (by linarith) (by linarith)
          positivity
      _ = ((p : ℝ) / 2) * ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / (min j (p - j) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ((p : ℝ) / 2) * (2 * (1 + Real.log p)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_one_div_min_le hp hp_odd) (by positivity)
      _ = (p : ℝ) * (1 + Real.log p) := by ring
  linarith

private lemma card_filter_phaseSlope_le_two {p d₁ d₂ : ℕ} [Fact p.Prime]
    (hmod : (d₁ : ZMod p) ≠ (d₂ : ZMod p)) {h₁ h₂ : ZMod p} (hh : h₁ ≠ 0 ∨ h₂ ≠ 0)
    (j : ℕ) :
    Finset.card ((((Finset.range p).erase (-(d₁ : ZMod p)).val).erase
      (-(d₂ : ZMod p)).val).filter (fun x ↦ (phaseSlope p d₁ d₂ h₁ h₂ x).val = j)) ≤ 2 := by
  let S := (((Finset.range p).erase (-(d₁ : ZMod p)).val).erase (-(d₂ : ZMod p)).val).filter
    (fun x ↦ (phaseSlope p d₁ d₂ h₁ h₂ x).val = j)
  change Finset.card S ≤ 2
  by_cases hj : j < p
  · let c : ZMod p := (j : ZMod p)
    let P : Polynomial (ZMod p) :=
      Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (c * ((d₁ : ZMod p) + (d₂ : ZMod p)) + h₁ + h₂) * Polynomial.X +
        Polynomial.C (c * (d₁ : ZMod p) * (d₂ : ZMod p) +
          h₁ * (d₂ : ZMod p) + h₂ * (d₁ : ZMod p))
    have hP_deg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree!
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 : c = 0 := by
        have h2 := congr_arg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 2) hP0
        dsimp [P] at h2; simpa [Polynomial.coeff_X_pow] using h2
      have hh2 : h₂ = -h₁ := by
        have h1 := congr_arg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 1) hP0; dsimp [P] at h1
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C, Nat.one_ne_zero, add_zero, zero_add, hc0, zero_mul] at h1
        exact eq_neg_of_add_eq_zero_right h1
      have hcc0 := congr_arg (fun Q : Polynomial (ZMod p) ↦ Q.coeff 0) hP0; dsimp [P] at hcc0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, Polynomial.coeff_X_zero, add_zero,
        Polynomial.coeff_C, hc0, zero_mul, zero_add, hh2] at hcc0
      have hprod : h₁ * ((d₂ : ZMod p) - (d₁ : ZMod p)) = 0 := by linear_combination hcc0
      have hh1 : h₁ = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hmod.symm)
      rw [hh1, neg_zero] at hh2; rcases hh with h | h <;> exact h (by assumption)
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) ↑S := by
      intro x₁ hx₁ x₂ hx₂ hcast
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_erase,
        Finset.mem_range] at hx₁ hx₂
      have hval := congr_arg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hx₁.1.2.2, ZMod.val_natCast_of_lt hx₂.1.2.2] at hval
    have hsub : (S.image (Nat.cast : ℕ → ZMod p)).val ⊆ P.roots := by
      intro z hz; rw [Finset.mem_val, Finset.mem_image] at hz; rcases hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hx
      rcases hx with ⟨⟨hx2, ⟨hx1, hxp⟩⟩, hφ⟩
      have hxd1 : ((x + d₁ : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
        push_cast at h0
        have hval := congr_arg ZMod.val (eq_neg_of_add_eq_zero_left h0)
        rw [ZMod.val_natCast_of_lt hxp] at hval; exact hx1 hval
      have hxd2 : ((x + d₂ : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
        push_cast at h0
        have hval := congr_arg ZMod.val (eq_neg_of_add_eq_zero_left h0)
        rw [ZMod.val_natCast_of_lt hxp] at hval; exact hx2 hval
      have hslope : phaseSlope p d₁ d₂ h₁ h₂ x = c := by
        rw [← ZMod.natCast_zmod_val (phaseSlope p d₁ d₂ h₁ h₂ x), hφ]
      dsimp [phaseSlope] at hslope
      have hclear :
          -(h₁ * ((x + d₂ : ℕ) : ZMod p) + h₂ * ((x + d₁ : ℕ) : ZMod p)) =
            c * (((x + d₁ : ℕ) : ZMod p) * ((x + d₂ : ℕ) : ZMod p)) := by
        calc
          -(h₁ * ((x + d₂ : ℕ) : ZMod p) + h₂ * ((x + d₁ : ℕ) : ZMod p)) =
              -(h₁ * (((x + d₁ : ℕ) : ZMod p)⁻¹ * ((x + d₁ : ℕ) : ZMod p)) *
                  ((x + d₂ : ℕ) : ZMod p) +
                h₂ * (((x + d₂ : ℕ) : ZMod p)⁻¹ * ((x + d₂ : ℕ) : ZMod p)) *
                  ((x + d₁ : ℕ) : ZMod p)) := by
            rw [inv_mul_cancel₀ hxd1, inv_mul_cancel₀ hxd2, mul_one, mul_one]
          _ = -(h₁ * ((x + d₁ : ℕ) : ZMod p)⁻¹ + h₂ * ((x + d₂ : ℕ) : ZMod p)⁻¹) *
                (((x + d₁ : ℕ) : ZMod p) * ((x + d₂ : ℕ) : ZMod p)) := by ring
          _ = c * (((x + d₁ : ℕ) : ZMod p) * ((x + d₂ : ℕ) : ZMod p)) := by rw [hslope]
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      have heval : P.eval (x : ZMod p) =
          c * (((x + d₁ : ℕ) : ZMod p) * ((x + d₂ : ℕ) : ZMod p)) +
            (h₁ * ((x + d₂ : ℕ) : ZMod p) + h₂ * ((x + d₁ : ℕ) : ZMod p)) := by
        dsimp [P]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add]; ring
      rw [heval, ← hclear]; ring
    calc Finset.card S = Finset.card (S.image (Nat.cast : ℕ → ZMod p)) :=
        (Finset.card_image_of_injOn hinj).symm
      _ = Multiset.card (S.image (Nat.cast : ℕ → ZMod p)).val := rfl
      _ ≤ Multiset.card P.roots :=
          Multiset.card_le_card ((Multiset.le_iff_subset (S.image _).nodup).mpr hsub)
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 := hP_deg
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [Finset.mem_filter] at hx; exact hj (hx.2 ▸ ZMod.val_lt _)
    rw [hS0, Finset.card_empty]; omega

private lemma norm_corrInnerSum_diff_mod_le {p U d₁ d₂ : ℕ} [Fact p.Prime] [NeZero p]
    (hp : 3 ≤ p) (hU : U ≤ p ^ 2) (hmod : (d₁ : ZMod p) ≠ (d₂ : ZMod p)) {h₁ h₂ : ZMod p}
    (hh : h₁ ≠ 0 ∨ h₂ ≠ 0) :
    ‖corrInnerSum p U d₁ d₂ h₁ h₂‖ ≤ 6 * (p : ℝ) + 2 * (p : ℝ) * Real.log p := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  refine (norm_corrInnerSum_le_sum_blockLen p U d₁ d₂ h₁ h₂).trans ?_
  let f : ℕ → ℝ := fun x ↦
    ‖∑ y ∈ Finset.range (blockLen p U x),
      ZMod.stdAddChar (phaseSlope p d₁ d₂ h₁ h₂ x * (y : ZMod p))‖
  have hf_le : ∀ x : ℕ, f x ≤ (p : ℝ) := fun x ↦
    norm_sum_range_stdAddChar_le_p (blockLen p U x) (blockLen_le hU) (phaseSlope p d₁ d₂ h₁ h₂ x)
  set x₁ : ℕ := (-(d₁ : ZMod p)).val
  set x₂ : ℕ := (-(d₂ : ZMod p)).val
  let S_good := ((Finset.range p).erase x₁).erase x₂
  have hsplit1 : (∑ x ∈ Finset.range p, f x) = f x₁ + ∑ x ∈ (Finset.range p).erase x₁, f x :=
    (Finset.add_sum_erase (Finset.range p) f (Finset.mem_range.mpr (ZMod.val_lt _))).symm
  have hsplit2 : (∑ x ∈ (Finset.range p).erase x₁, f x) ≤ (p : ℝ) + ∑ x ∈ S_good, f x := by
    by_cases hx₂ : x₂ ∈ (Finset.range p).erase x₁
    · rw [← Finset.add_sum_erase ((Finset.range p).erase x₁) f hx₂]
      exact add_le_add le_rfl (hf_le x₂) |> fun h ↦ by linarith
    · dsimp [S_good]
      rw [Finset.erase_eq_of_notMem hx₂]
      exact le_add_of_nonneg_left (Nat.cast_nonneg p)
  let φ : ℕ → ℕ := fun x ↦ (phaseSlope p d₁ d₂ h₁ h₂ x).val
  have hmaps : ∀ x ∈ S_good, φ x ∈ Finset.range p := fun x _ ↦
    Finset.mem_range.mpr (ZMod.val_lt _)
  have hfib_sum : (∑ x ∈ S_good, f x) =
      ∑ j ∈ Finset.range p, ∑ x ∈ S_good with φ x = j, f x :=
    (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  rw [← Finset.sum_range_add_sum_Ico _ hp_pos, Finset.sum_range_one] at hfib_sum
  have hcard0 : Finset.card (S_good.filter (fun x ↦ φ x = 0)) ≤ 2 :=
    card_filter_phaseSlope_le_two hmod hh 0
  have hfib0 : (∑ x ∈ S_good with φ x = 0, f x) ≤ 2 * (p : ℝ) := by
    calc (∑ x ∈ S_good with φ x = 0, f x) ≤ ∑ _x ∈ S_good with φ _x = 0, (p : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ hf_le x
      _ = ((Finset.card (S_good.filter (fun x ↦ φ x = 0)) : ℕ) : ℝ) * (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (Nat.cast_nonneg p)
  have hfib_pos :
      (∑ j ∈ Finset.Ico 1 p, ∑ x ∈ S_good with φ x = j, f x) ≤
        2 * (p : ℝ) * (1 + Real.log p) := by
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        (∑ x ∈ S_good with φ x = j, f x) ≤ (p : ℝ) / (min j (p - j) : ℝ) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
      have hjp : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj.2
      have hj_pos : (0 : ℝ) < min (j : ℝ) ((p : ℝ) - (j : ℝ)) := lt_min (by linarith) (by linarith)
      have hfx : ∀ x ∈ S_good.filter (fun x ↦ φ x = j),
          f x ≤ (p : ℝ) / (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ))) := by
        intro x hx; rw [Finset.mem_filter] at hx
        have hne0 : phaseSlope p d₁ d₂ h₁ h₂ x ≠ 0 := fun h0 ↦ by
          have hv : φ x = 0 := by dsimp [φ]; rw [h0, ZMod.val_zero]
          omega
        have h := norm_sum_range_stdAddChar_general_le (blockLen p U x) (blockLen_le hU)
          (phaseSlope p d₁ d₂ h₁ h₂ x)
        rw [ite_eq_right hne0] at h; dsimp [f]; rwa [← hx.2]
      have hcardj : Finset.card (S_good.filter (fun x ↦ φ x = j)) ≤ 2 :=
        card_filter_phaseSlope_le_two hmod hh j
      calc (∑ x ∈ S_good with φ x = j, f x) ≤
            ∑ _x ∈ S_good with φ _x = j,
              (p : ℝ) / (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ))) := Finset.sum_le_sum hfx
        _ = ((Finset.card (S_good.filter (fun x ↦ φ x = j)) : ℕ) : ℝ) *
              ((p : ℝ) / (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((p : ℝ) / (2 * min (j : ℝ) ((p : ℝ) - (j : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardj) (by positivity)
        _ = (p : ℝ) / min (j : ℝ) ((p : ℝ) - (j : ℝ)) := by field_simp [hj_pos.ne']
    calc (∑ j ∈ Finset.Ico 1 p, ∑ x ∈ S_good with φ x = j, f x) ≤
          ∑ j ∈ Finset.Ico 1 p, (p : ℝ) / (min j (p - j) : ℝ) := Finset.sum_le_sum hterm
      _ = (p : ℝ) * ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / (min j (p - j) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (p : ℝ) * (2 * (1 + Real.log p)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_one_div_min_le hp hp_odd) (Nat.cast_nonneg p)
      _ = 2 * (p : ℝ) * (1 + Real.log p) := by ring
  have hx₁_le := hf_le x₁
  linarith

private lemma sum_antiDiag_norm_le {p : ℕ} [NeZero p] (T : ZMod p → ZMod p → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ h₁ : ZMod p, h₁ ≠ 0 → ‖T h₁ (-h₁)‖ ≤ C) :
    (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p),
      ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p (-h₁) * T h₁ (-h₁)‖) ≤ C := by
  calc (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p),
        ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p (-h₁) * T h₁ (-h₁)‖)
      ≤ ∑ h₁ ∈ Finset.univ.erase (0 : ZMod p),
          ‖thresholdFourierCoeff p h₁‖ * ‖thresholdFourierCoeff p (-h₁)‖ * C :=
        Finset.sum_le_sum fun h₁ hh₁ ↦ by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hT h₁ (Finset.mem_erase.mp hh₁).1) (by positivity)
    _ = C * ∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₁‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h₁ _ ↦ by rw [norm_thresholdFourierCoeff_neg]; ring
    _ ≤ C * ∑ h₁ : ZMod p, ‖thresholdFourierCoeff p h₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _)
          hC
    _ = C := by rw [sum_norm_sq_thresholdFourierCoeff, mul_one]

private lemma norm_fourierPairSum_le {p : ℕ} [NeZero p]
    (T : ZMod p → ZMod p → ℂ) (A B : ℝ) (hB : 0 ≤ B)
    (h00 : ‖thresholdFourierCoeff p 0 * thresholdFourierCoeff p 0 * T 0 0‖ ≤ 1)
    (hanti : (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p),
      ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p (-h₁) * T h₁ (-h₁)‖) ≤ A)
    (hoff : ∀ h₁ h₂ : ZMod p, (h₁ ≠ 0 ∨ h₂ ≠ 0) → h₁ + h₂ ≠ 0 → ‖T h₁ h₂‖ ≤ B) :
    ‖∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖ ≤
      1 + A + B * (∑ h : ZMod p, ‖thresholdFourierCoeff p h‖) ^ 2 := by
  have hsplit0 :
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂) =
        thresholdFourierCoeff p 0 * thresholdFourierCoeff p 0 * T 0 0 +
        ((∑ h₂ ∈ Finset.univ.erase (0 : ZMod p),
            thresholdFourierCoeff p 0 * thresholdFourierCoeff p h₂ * T 0 h₂) +
          ∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ h₂ : ZMod p,
            thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), add_assoc]
  have hrest1 :
      (∑ h₂ ∈ Finset.univ.erase (0 : ZMod p),
        ‖thresholdFourierCoeff p 0 * thresholdFourierCoeff p h₂ * T 0 h₂‖) ≤
        B * (‖thresholdFourierCoeff p 0‖ *
          ∑ h₂ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₂‖) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h₂ hh₂ ↦ ?_
    have hh₂0 : h₂ ≠ 0 := (Finset.mem_erase.mp hh₂).1
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left
      (hoff 0 h₂ (Or.inr hh₂0) (by rwa [zero_add])) (by positivity)).trans_eq ?_
    ring
  have hrest2 :
      (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ h₂ : ZMod p,
        ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖) ≤
        A + B * ((∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₁‖) *
          ∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) := by
    have hsplit_inner : ∀ h₁ ∈ Finset.univ.erase (0 : ZMod p),
        (∑ h₂ : ZMod p,
          ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖) ≤
          ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p (-h₁) * T h₁ (-h₁)‖ +
          B * (‖thresholdFourierCoeff p h₁‖ * ∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) := by
      intro h₁ hh₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-h₁))]
      refine add_le_add le_rfl ?_
      calc (∑ h₂ ∈ Finset.univ.erase (-h₁),
            ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖)
          ≤ ∑ h₂ ∈ Finset.univ.erase (-h₁),
              B * (‖thresholdFourierCoeff p h₁‖ * ‖thresholdFourierCoeff p h₂‖) := by
            refine Finset.sum_le_sum fun h₂ hh₂ ↦ ?_
            rw [norm_mul, norm_mul]
            refine (mul_le_mul_of_nonneg_left
              (hoff h₁ h₂ (Or.inl (Finset.mem_erase.mp hh₁).1)
                (fun h0 ↦ (Finset.mem_erase.mp hh₂).1 (eq_neg_of_add_eq_zero_right h0)))
              (by positivity)).trans_eq ?_
            ring
        _ ≤ ∑ h₂ : ZMod p, B * (‖thresholdFourierCoeff p h₁‖ * ‖thresholdFourierCoeff p h₂‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = B * (‖thresholdFourierCoeff p h₁‖ * ∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ h₂ : ZMod p,
          ‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖)
        ≤ ∑ h₁ ∈ Finset.univ.erase (0 : ZMod p),
            (‖thresholdFourierCoeff p h₁ * thresholdFourierCoeff p (-h₁) * T h₁ (-h₁)‖ +
            B * (‖thresholdFourierCoeff p h₁‖ * ∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖)) :=
          Finset.sum_le_sum hsplit_inner
      _ ≤ A + B * ((∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₁‖) *
            ∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; gcongr
  have hsub1 :
      (∑ h₂ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₂‖) ≤
        ∑ h : ZMod p, ‖thresholdFourierCoeff p h‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _
  have hcomb :
      ‖thresholdFourierCoeff p 0‖ *
          (∑ h₂ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₂‖) +
        (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₁‖) *
          (∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) ≤
        (∑ h : ZMod p, ‖thresholdFourierCoeff p h‖) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsub1 (norm_nonneg (thresholdFourierCoeff p 0))
    have h2 :
        ‖thresholdFourierCoeff p 0‖ * (∑ h : ZMod p, ‖thresholdFourierCoeff p h‖) +
          (∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ‖thresholdFourierCoeff p h₁‖) *
            (∑ h₂ : ZMod p, ‖thresholdFourierCoeff p h₂‖) =
          (∑ h : ZMod p, ‖thresholdFourierCoeff p h‖) ^ 2 := by
      rw [← add_mul, ← Finset.add_sum_erase Finset.univ
        (fun h ↦ ‖thresholdFourierCoeff p h‖) (Finset.mem_univ (0 : ZMod p)), sq]
    linarith
  rw [hsplit0]
  have htri :
      ‖thresholdFourierCoeff p 0 * thresholdFourierCoeff p 0 * T 0 0 +
        ((∑ h₂ ∈ Finset.univ.erase (0 : ZMod p),
            thresholdFourierCoeff p 0 * thresholdFourierCoeff p h₂ * T 0 h₂) +
          ∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ h₂ : ZMod p,
            thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂)‖ ≤
        ‖thresholdFourierCoeff p 0 * thresholdFourierCoeff p 0 * T 0 0‖ +
          (‖∑ h₂ ∈ Finset.univ.erase (0 : ZMod p),
              thresholdFourierCoeff p 0 * thresholdFourierCoeff p h₂ * T 0 h₂‖ +
            ‖∑ h₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ h₂ : ZMod p,
              thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ * T h₁ h₂‖) :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hn1 := (norm_sum_le _ _).trans hrest1
  have hn2 := (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans hrest2)
  have hmul_comb := mul_le_mul_of_nonneg_left hcomb hB
  rw [mul_add] at hmul_comb
  linarith

private lemma sum_fermatThresholdSeq_eq_fourierPairSum (p U d₁ d₂ : ℕ) [NeZero p] :
    (∑ n ∈ Finset.range U,
      (-1 : ℂ) ^ ((fermatThresholdSeq p (n + d₁) : ℕ) + (fermatThresholdSeq p (n + d₂) : ℕ))) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ *
          corrInnerSum p U d₁ d₂ h₁ h₂ := by
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ ((fermatThresholdSeq p (n + d₁) : ℕ) + (fermatThresholdSeq p (n + d₂) : ℕ)) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          thresholdFourierCoeff p h₁ * thresholdFourierCoeff p h₂ *
            ZMod.stdAddChar
              (h₁ * (fermatQuotient p ((n + d₁ : ℕ) : ℤ) : ZMod p) +
                h₂ * (fermatQuotient p ((n + d₂ : ℕ) : ℤ) : ZMod p)) := fun n ↦ by
    rw [pow_add, neg_one_pow_fermatThresholdSeq_eq_fourier,
      neg_one_pow_fermatThresholdSeq_eq_fourier, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ by
      rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  simp_rw [← Finset.mul_sum, corrInnerSum]

/-- **Chen--Ostafe--Winterhof second-order correlation bound**: for every prime $p \ge 3$,
$N \le p^2$, $U \le N$, and $d_1 < d_2$ with $U + d_2 \le N$,
$\bigl\|\sum_{n=0}^{U-1} (-1)^{e_{n + d_1} + e_{n + d_2}}\bigr\| \le 20 p (\log p)^3$. -/
theorem norm_sum_fermatThresholdSeq_pair_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N U d₁ d₂ : ℕ} (hN : N ≤ p ^ 2) (hU : U ≤ N) (hd : d₁ < d₂) (hd2 : U + d₂ ≤ N) :
    ‖∑ n ∈ Finset.range U,
      (-1 : ℂ) ^ ((fermatThresholdSeq p (n + d₁) : ℕ) + (fermatThresholdSeq p (n + d₂) : ℕ))‖ ≤
      20 * (p : ℝ) * (Real.log p) ^ 3 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have hlog_gt_one : (1 : ℝ) < Real.log p :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have hp_pos : (0 : ℝ) < p := by positivity
  rcases Nat.eq_zero_or_pos U with rfl | hU_pos
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  by_cases hp13 : p < 13
  · have htriv :
        ‖∑ n ∈ Finset.range U,
          (-1 : ℂ) ^ ((fermatThresholdSeq p (n + d₁) : ℕ) +
            (fermatThresholdSeq p (n + d₂) : ℕ))‖ ≤ (U : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]; exact le_rfl
    have hU_le : (U : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hU.trans hN
    have hp_lt : (p : ℝ) < 20 := by exact_mod_cast (by omega : p < 20)
    have hpow3 : (1 : ℝ) < (Real.log p) ^ 3 := one_lt_pow₀ hlog_gt_one (by norm_num)
    calc ‖∑ n ∈ Finset.range U,
        (-1 : ℂ) ^ ((fermatThresholdSeq p (n + d₁) : ℕ) +
          (fermatThresholdSeq p (n + d₂) : ℕ))‖ ≤ (p : ℝ) ^ 2 := htriv.trans hU_le
      _ = (p : ℝ) * (p : ℝ) := sq (p : ℝ)
      _ ≤ (p : ℝ) * (20 * (Real.log p) ^ 3) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp_pos.le
      _ = 20 * (p : ℝ) * (Real.log p) ^ 3 := by ring
  · have hp_ge : 13 ≤ p := by omega
    have hp_real_ge : (13 : ℝ) ≤ p := by exact_mod_cast hp_ge
    have hlog_gt_two : (2 : ℝ) < Real.log p :=
      (by norm_num : (2 : ℝ) < 32 / 13).trans
        (thirtyTwo_div_thirteen_lt_log_thirteen.trans_le (Real.log_le_log (by norm_num) hp_real_ge))
    have hpow3_gt_one : (1 : ℝ) < (Real.log p) ^ 3 := one_lt_pow₀ hlog_gt_one (by norm_num)
    have hpL3 : 1 ≤ (p : ℝ) * (Real.log p) ^ 3 := by nlinarith
    have hp_le_pL3 : (p : ℝ) ≤ (p : ℝ) * (Real.log p) ^ 3 := by nlinarith
    have hU_p2 : U ≤ p ^ 2 := hU.trans hN
    have hd2_p2 : d₂ < p ^ 2 := by omega
    let _ : NeZero p := ⟨hp_prime.ne_zero⟩
    rw [sum_fermatThresholdSeq_eq_fourierPairSum]
    have hzero_term :
        ‖thresholdFourierCoeff p 0 * thresholdFourierCoeff p 0 *
          corrInnerSum p U d₁ d₂ 0 0‖ ≤ 1 := by
      rw [norm_mul, norm_mul, thresholdFourierCoeff_zero_of_odd hp_odd,
        show ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) by rw [norm_div, norm_one, Complex.norm_natCast]]
      have hinner0 : ‖corrInnerSum p U d₁ d₂ 0 0‖ = (U : ℝ) := by
        have hsum0 : corrInnerSum p U d₁ d₂ 0 0 = (U : ℂ) := by
          rw [corrInnerSum]
          simp_rw [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum0, Complex.norm_natCast]
      rw [hinner0]
      have hU_le : (U : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hU_p2
      calc (1 / (p : ℝ)) * (1 / (p : ℝ)) * (U : ℝ) ≤
            (1 / (p : ℝ)) * (1 / (p : ℝ)) * (p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
        _ = 1 := by field_simp [hp_pos.ne']
    have hL1 := sum_norm_thresholdFourierCoeff_le_of_thirteen_le hp_ge
    have hL1_sq : (∑ h : ZMod p, ‖thresholdFourierCoeff p h‖) ^ 2 ≤
        ((59 / 32 : ℝ) * Real.log p) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hL1 2
    by_cases hmod : (d₁ : ZMod p) = (d₂ : ZMod p)
    · have hanti := sum_antiDiag_norm_le (corrInnerSum p U d₁ d₂) (p : ℝ) hp_pos.le
        (fun h₁ hh₁ ↦ norm_corrInnerSum_antiDiag_le hd hd2_p2 hmod hh₁)
      have htotal := norm_fourierPairSum_le (corrInnerSum p U d₁ d₂) (p : ℝ)
        (2 * (p : ℝ) + (p : ℝ) * Real.log p) (by positivity) hzero_term hanti
        (fun h₁ h₂ _ hsum_ne ↦ norm_corrInnerSum_same_mod_le hp hU_p2 hmod hsum_ne)
      have h2p : 2 * (p : ℝ) + (p : ℝ) * Real.log p ≤ 2 * (p : ℝ) * Real.log p := by nlinarith
      have hmul := mul_le_mul h2p hL1_sq (sq_nonneg _) (by positivity)
      linarith
    · set B : ℝ := 6 * (p : ℝ) + 2 * (p : ℝ) * Real.log p
      have hB_nonneg : 0 ≤ B := by positivity
      have hanti := sum_antiDiag_norm_le (corrInnerSum p U d₁ d₂) B hB_nonneg
        (fun h₁ hh₁ ↦ norm_corrInnerSum_diff_mod_le hp hU_p2 hmod (Or.inl hh₁))
      have htotal := norm_fourierPairSum_le (corrInnerSum p U d₁ d₂) B B hB_nonneg hzero_term hanti
        (fun h₁ h₂ hh _ ↦ norm_corrInnerSum_diff_mod_le hp hU_p2 hmod hh)
      have hB_le : B ≤ 5 * (p : ℝ) * Real.log p := by dsimp [B]; nlinarith
      have hB_le3 : B ≤ 2 * (p : ℝ) * (Real.log p) ^ 3 := by
        have hpoly : 6 + 2 * Real.log p ≤ 2 * (Real.log p) ^ 3 := by nlinarith
        dsimp [B]; nlinarith
      have hmul := mul_le_mul hB_le hL1_sq (sq_nonneg _) (by positivity)
      linarith

/-- Second-order aperiodic correlation bound for the Fermat quotient threshold sequence: for
every prime $p \ge 3$ and prefix length $N \le p^2$,
$C_2(\mathcal{E}, N) \le 20 p (\log p)^3$. -/
theorem aperiodicCorrelation_fermatThresholdSeq_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hN : N ≤ p ^ 2) :
    (aperiodicCorrelation (fermatThresholdSeq p) 2 N : ℝ) ≤
      20 * (p : ℝ) * (Real.log p) ^ 3 := by
  let B : ℝ := 20 * (p : ℝ) * (Real.log p) ^ 3
  have hlog_pos : 0 < Real.log p := zero_lt_one.trans
    (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp)))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  refine le_trans ?_ (Nat.floor_le hB_nn)
  rw [Nat.cast_le]
  refine aperiodicCorrelation_le_of_forall fun U D hUN hD hUD ↦ Nat.le_floor ?_
  have hnorm : ((corrSum (fermatThresholdSeq p) U D).natAbs : ℝ) =
      ‖(corrSum (fermatThresholdSeq p) U D : ℂ)‖ := by simp
  have hcorr : (corrSum (fermatThresholdSeq p) U D : ℂ) =
      ∑ n ∈ Finset.range U, (-1 : ℂ) ^
        ((fermatThresholdSeq p (n + D 0) : ℕ) + (fermatThresholdSeq p (n + D 1) : ℕ)) := by
    rw [corrSum_def, Int.cast_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Fin.sum_univ_two]; push_cast; rfl
  rw [hnorm, hcorr]
  exact norm_sum_fermatThresholdSeq_pair_le hp hN hUN
    (hD (by decide : (0 : Fin 2) < 1)) (hUD 1)

end CorrelationBound

/-! ### Linear, Maximum-Order, and $K$-Error Complexity Bounds -/

section ComplexityBounds

private lemma two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have h14 := one_div_add_one_lt_log_add_one_sub_log (x := 14) (by norm_num)
  have hpow : Real.log (((15 : ℝ) / 14) ^ 10) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h14 hpow; linarith

private lemma log_two_lt_five_div_seven : Real.log 2 < 5 / 7 := by
  have hlt : Real.log ((22 : ℝ) / 21) < (22 : ℝ) / 21 - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by norm_num)
  have hpow : Real.log 2 < Real.log (((22 : ℝ) / 21) ^ 15) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at hpow; norm_num at hlt hpow; linarith

private lemma twentyFive_div_six_lt_log_oneTwenty : (25 / 6 : ℝ) < Real.log 120 := by
  have h56 := one_div_add_one_lt_log_add_one_sub_log (x := 5) (by norm_num)
  have hpow : Real.log (((6 : ℝ) / 5) ^ 25) < Real.log 120 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h56 hpow; linarith

private lemma one_lt_log_pow_three_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (1 : ℝ) < (Real.log p) ^ 3 :=
  one_lt_pow₀ (one_lt_log_three.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp))) (by norm_num)

private lemma not_hasAperiodicHalfPeak_fermatThresholdSeq {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hcorr : 40 * (p : ℝ) * (Real.log p) ^ 3 < N) (hN : N ≤ p ^ 2) :
    ¬ HasAperiodicHalfPeak (fermatThresholdSeq p) 2 N := by
  rw [hasAperiodicHalfPeak_iff]; linarith [aperiodicCorrelation_fermatThresholdSeq_le hp hN]

/-- Explicit concrete lower bound on the $N$th linear complexity of `fermatThresholdSeq p`: for
every prime $p \ge 3$ and prefix length $N \le p^2$ satisfying $40 p (\log p)^3 < N$,
$\log N - 1 - \frac{3}{2} \log 2 < L(\mathcal{E}, N)$. -/
theorem nthLinearComplexity_fermatThresholdSeq_gt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hcorr : 40 * (p : ℝ) * (Real.log p) ^ 3 < N) (hN : N ≤ p ^ 2) :
    Real.log N - 1 - (3 / 2 : ℝ) * Real.log 2 <
      nthLinearComplexity (fermatThresholdSeq p) N := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog3 : (1 : ℝ) < (Real.log p) ^ 3 := one_lt_log_pow_three_of_three_le hp
  have hKN : (2 : ℕ) ^ 2 < N := by exact_mod_cast (show (4 : ℝ) < N by nlinarith)
  have hno : ∀ k, 1 < k → k ≤ 2 → ¬ HasAperiodicHalfPeak (fermatThresholdSeq p) k N :=
    fun k hk1 hk2 ↦ (show k = 2 by omega) ▸ not_hasAperiodicHalfPeak_fermatThresholdSeq hp hcorr hN
  have hgt := nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak
    (le_refl 2) (by decide : Even 2) hKN hno
  push_cast at hgt; linarith

private lemma half_mul_log_le_nthLinearComplexity_fermatThresholdSeq {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hp_ceil : Nat.ceil ((20 : ℝ) ^ (1 / ε)) + 1 ≤ p)
    {N : ℕ} (hN_gt : 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 < N) (hN_le : N ≤ p ^ 2) :
    (1 / 2 : ℝ) * Real.log N ≤ nthLinearComplexity (fermatThresholdSeq p) N := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have h20_lt_p : (20 : ℝ) ^ (1 / ε) < p := by
    have h2 : (Nat.ceil ((20 : ℝ) ^ (1 / ε)) : ℝ) + 1 ≤ p := by exact_mod_cast hp_ceil
    linarith [Nat.le_ceil ((20 : ℝ) ^ (1 / ε))]
  have h20_rpow : (20 : ℝ) < (p : ℝ) ^ ε := by
    have hr := Real.rpow_lt_rpow (by positivity) h20_lt_p hε
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at hr
  have hlog3_gt : (1 : ℝ) < (Real.log p) ^ 3 := one_lt_log_pow_three_of_three_le hp3
  have hcorr : 40 * (p : ℝ) * (Real.log p) ^ 3 < N := by
    have h40 : 40 * (p : ℝ) < 2 * ((p : ℝ) * (p : ℝ) ^ ε) := by nlinarith
    have hlt : 40 * (p : ℝ) * (Real.log p) ^ 3 < 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
      exact mul_lt_mul_of_pos_right h40 (zero_lt_one.trans hlog3_gt)
    exact hlt.trans hN_gt
  have hL := nthLinearComplexity_fermatThresholdSeq_gt hp3 hcorr hN_le
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hlogN : (25 / 6 : ℝ) < Real.log N :=
    twentyFive_div_six_lt_log_oneTwenty.trans (Real.log_lt_log (by norm_num) (by nlinarith))
  linarith [log_two_lt_five_div_seven]

/-- Asymptotic lower bound on the $N$th linear complexity of `fermatThresholdSeq p` within a
single period: for every $\varepsilon > 0$, there exist a prime threshold $P_0$ and a constant
$c > 0$ such that for every prime $p \ge P_0$ and every prefix length $N$ satisfying
$2 p^{1 + \varepsilon} (\log p)^3 < N \le p^2$, $c \log N \le L(\mathcal{E}, N)$. -/
theorem exists_const_nthLinearComplexity_fermatThresholdSeq_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), P₀ ≤ p →
        2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 < N → N ≤ p ^ 2 →
          c * Real.log N ≤ nthLinearComplexity (fermatThresholdSeq p) N :=
  ⟨max 3 (Nat.ceil ((20 : ℝ) ^ (1 / ε)) + 1), 1 / 2, by norm_num, fun _ _ _ hp₀ hgt hle ↦
    half_mul_log_le_nthLinearComplexity_fermatThresholdSeq hε
      ((le_max_left _ _).trans hp₀) ((le_max_right _ _).trans hp₀) hgt hle⟩

private lemma exists_nat_two_mul_rpow_mul_log_pow_three_add_two_le_sq {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 + 2 ≤ (p : ℝ) ^ 2 := by
  let α : ℝ := (1 - ε) / 6
  let β : ℝ := (1 - ε) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let M : ℝ := 2 * (1 / α) ^ 3 + 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨max 3 (Nat.ceil (M ^ (1 / β)) + 1), le_max_left _ _, fun p hp₀ ↦ ?_⟩
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hp₀
  have hp_ceil : Nat.ceil (M ^ (1 / β)) + 1 ≤ p := (le_max_right _ _).trans hp₀
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlog_le : Real.log p ≤ (1 / α) * (p : ℝ) ^ α := by
    have hy_pos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
    have hly : Real.log ((p : ℝ) ^ α) ≤ (p : ℝ) ^ α :=
      (Real.log_le_iff_le_exp hy_pos).mpr (by linarith [Real.add_one_le_exp ((p : ℝ) ^ α)])
    rw [Real.log_rpow hp_pos α] at hly
    have hmul := mul_le_mul_of_nonneg_left hly (one_div_nonneg.mpr hα_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hα_pos.ne', one_mul] at hmul
  have hlog3_le : (Real.log p) ^ 3 ≤ (1 / α) ^ 3 * (p : ℝ) ^ β := by
    calc (Real.log p) ^ 3 ≤ ((1 / α) * (p : ℝ) ^ α) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg hp1) hlog_le 3
      _ = (1 / α) ^ 3 * ((p : ℝ) ^ α) ^ (3 : ℕ) := mul_pow _ _ 3
      _ = (1 / α) ^ 3 * (p : ℝ) ^ β := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ α) 3, ← Real.rpow_mul hp_pos.le,
            show α * ((3 : ℕ) : ℝ) = β by dsimp only [α, β]; push_cast; ring]
  have hterm_le : 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 ≤ (M - 2) * (p : ℝ) ^ (2 - β) := by
    calc 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3
          ≤ 2 * (p : ℝ) ^ (1 + ε) * ((1 / α) ^ 3 * (p : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left hlog3_le (by positivity)
      _ = 2 * (1 / α) ^ 3 * ((p : ℝ) ^ (1 + ε) * (p : ℝ) ^ β) := by ring
      _ = (M - 2) * (p : ℝ) ^ (2 - β) := by
          rw [← Real.rpow_add hp_pos, show 1 + ε + β = 2 - β by dsimp only [β]; ring]
          dsimp only [M]; ring
  have h1_le_p2b : 1 ≤ (p : ℝ) ^ (2 - β) := Real.one_le_rpow hp1 (by dsimp only [β]; linarith)
  have hM_lt_pb : M < (p : ℝ) ^ β := by
    have h2 : (Nat.ceil (M ^ (1 / β)) : ℝ) + 1 ≤ p := by exact_mod_cast hp_ceil
    have hlt_p : M ^ (1 / β) < p := by linarith [Nat.le_ceil (M ^ (1 / β))]
    have hr := Real.rpow_lt_rpow (by positivity) hlt_p hβ_pos
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hr
  calc 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 + 2
        ≤ (M - 2) * (p : ℝ) ^ (2 - β) + 2 * (p : ℝ) ^ (2 - β) := by linarith
    _ = M * (p : ℝ) ^ (2 - β) := by ring
    _ ≤ (p : ℝ) ^ β * (p : ℝ) ^ (2 - β) :=
          mul_le_mul_of_nonneg_right hM_lt_pb.le (by positivity)
    _ = (p : ℝ) ^ 2 := by
          rw [← Real.rpow_add hp_pos, show β + (2 - β) = ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]

/-- Non-vacuity of the single-period regime $2 p^{1 + \varepsilon} (\log p)^3 < N \le p^2$: for
every $0 < \varepsilon < 1$, there exists a threshold $P_0 \ge 3$ such that for every prime
$p \ge P_0$, there exists a prefix length $N$ satisfying
$2 p^{1 + \varepsilon} (\log p)^3 < N$, $N \le p^2$, and
$\frac{1}{2} \log N \le L(\mathcal{E}, N)$. -/
theorem exists_prime_fermatThresholdSeq_rpow_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P₀ : ℕ, 3 ≤ P₀ ∧
      ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
        ∃ N : ℕ, 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 < N ∧ N ≤ p ^ 2 ∧
          (1 / 2 : ℝ) * Real.log N ≤ nthLinearComplexity (fermatThresholdSeq p) N := by
  obtain ⟨P₁, hP₁_3, hP₁⟩ := exists_nat_two_mul_rpow_mul_log_pow_three_add_two_le_sq hε0 hε1
  refine ⟨max P₁ (Nat.ceil ((20 : ℝ) ^ (1 / ε)) + 1), hP₁_3.trans (le_max_left _ _),
    fun p _ hp₀ ↦ ?_⟩
  have hp_P₁ : P₁ ≤ p := (le_max_left _ _).trans hp₀
  have hp3 : 3 ≤ p := hP₁_3.trans hp_P₁
  have hN_gt : 2 * (p : ℝ) ^ (1 + ε) * (Real.log p) ^ 3 < ((p ^ 2 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_pow, Nat.cast_one]
    linarith [hP₁ p hp_P₁]
  exact ⟨p ^ 2 - 1, hN_gt, Nat.sub_le _ _,
    half_mul_log_le_nthLinearComplexity_fermatThresholdSeq hε0 hp3
      ((le_max_right _ _).trans hp₀) hN_gt (Nat.sub_le _ _)⟩

/-- Base-2 logarithm lower bound on the $N$th maximum-order complexity of `fermatThresholdSeq p`:
for every prime $p \ge 3$ and prefix length $N \le p^2$ satisfying $40 p (\log p)^3 < N$,
$\log_2 N - 2 < M(\mathcal{E}, N)$. -/
theorem nthMaxOrderComplexity_fermatThresholdSeq_gt_logb {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hcorr : 40 * (p : ℝ) * (Real.log p) ^ 3 < N) (hN : N ≤ p ^ 2) :
    Real.logb 2 N - 2 < nthMaxOrderComplexity (fermatThresholdSeq p) N :=
  nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak
    (not_hasAperiodicHalfPeak_fermatThresholdSeq hp hcorr hN)

/-- Natural-logarithm lower bound on the $N$th maximum-order complexity of `fermatThresholdSeq p`:
for every prime $p \ge 3$ and prefix length $N \le p^2$ satisfying $40 p (\log p)^3 < N$,
$\log N - 2 < M(\mathcal{E}, N)$. -/
theorem nthMaxOrderComplexity_fermatThresholdSeq_gt_log {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hcorr : 40 * (p : ℝ) * (Real.log p) ^ 3 < N) (hN : N ≤ p ^ 2) :
    Real.log N - 2 < nthMaxOrderComplexity (fermatThresholdSeq p) N :=
  nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak
    (not_hasAperiodicHalfPeak_fermatThresholdSeq hp hcorr hN)

/-- Lower bound on the $(N / 10)$-error $N$th linear complexity of `fermatThresholdSeq p`: for
every prime $p \ge 3$, every prefix length $N$ satisfying $200 p (\log p)^3 < N \le p^2$, and
every binary sequence `S'` differing from `fermatThresholdSeq p` in at most `N / 10` entries on
`Finset.range N`, $\log N < L(S', N)$. -/
theorem kErrorLinearComplexity_fermatThresholdSeq_gt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {N : ℕ} (hcorr : 200 * (p : ℝ) * (Real.log p) ^ 3 < N) (hN : N ≤ p ^ 2)
    {S' : ℕ → Fin 2}
    (hflip : ((Finset.range N).filter (fun n ↦ S' n ≠ fermatThresholdSeq p n)).card ≤ N / 10) :
    Real.log N < nthLinearComplexity S' N := by
  have hno_peak : ¬ HasAperiodicHalfPeak S' 2 N := by
    rw [hasAperiodicHalfPeak_iff]
    have hcast : (aperiodicCorrelation S' 2 N : ℝ) ≤
        ((aperiodicCorrelation (fermatThresholdSeq p) 2 N + 2 * 2 * (N / 10) : ℕ) : ℝ) := by
      exact_mod_cast aperiodicCorrelation_bit_flip_le (k := 2) hflip
    push_cast at hcast
    have hdiv10 : 10 * ((N / 10 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 10
    linarith [aperiodicCorrelation_fermatThresholdSeq_le hp hN]
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog3 : (1 : ℝ) < (Real.log p) ^ 3 := one_lt_log_pow_three_of_three_le hp
  have hN600 : (600 : ℝ) < N := by nlinarith
  have hKN : (2 : ℕ) ^ 2 < N := by exact_mod_cast (show (4 : ℝ) < N by linarith)
  have hno : ∀ k, 1 < k → k ≤ 2 → ¬ HasAperiodicHalfPeak S' k N :=
    fun k hk1 hk2 ↦ (show k = 2 by omega) ▸ hno_peak
  have hstirl := nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak
    (le_refl 2) (by decide : Even 2) hKN hno
  push_cast at hstirl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog512 : (6 : ℝ) < Real.log N := by
    have h512 : Real.log ((2 : ℝ) ^ 9) < Real.log N := Real.log_lt_log (by positivity) (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h512; linarith [two_div_three_lt_log_two]
  have hprod : (12 / 7 : ℝ) < (1 - Real.log 2) * Real.log N := by
    nlinarith [log_two_lt_five_div_seven]
  refine (lt_div_iff₀ hlog2_pos |>.mpr ?_).trans hstirl
  linarith [log_two_lt_five_div_seven]

/-- Non-vacuity witness for the single-period $K$-error linear complexity bound: there exist a
prime $p \ge 3$, a prefix length $N$ satisfying $200 p (\log p)^3 < N$ and $N \le p^2$, and a
perturbed binary sequence `S'` differing from `fermatThresholdSeq p` in `N / 10` entries on
`Finset.range N` such that $\log N < L(S', N)$. -/
theorem exists_prime_kErrorLinearComplexity_fermatThresholdSeq :
    ∃ (p N : ℕ) (_ : Fact p.Prime) (S' : ℕ → Fin 2),
      3 ≤ p ∧ 200 * (p : ℝ) * (Real.log p) ^ 3 < N ∧ N ≤ p ^ 2 ∧
        ((Finset.range N).filter (fun n ↦ S' n ≠ fermatThresholdSeq p n)).card = N / 10 ∧
        Real.log N < nthLinearComplexity S' N := by
  obtain ⟨P₀, hP₀_3, hP₀⟩ := exists_nat_two_mul_rpow_mul_log_pow_three_add_two_le_sq
    (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max P₀ 10000)
  let instFact : Fact p.Prime := ⟨hp_prime⟩
  have hp_P₀ : P₀ ≤ p := (le_max_left _ _).trans hp_ge
  have hp10000 : 10000 ≤ p := (le_max_right _ _).trans hp_ge
  have hp3 : 3 ≤ p := hP₀_3.trans hp_P₀
  have hp_pos : (0 : ℝ) < p := by positivity
  have h100_le : (100 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    have h100_eq : (100 : ℝ) = (10000 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    exact h100_eq.trans_le
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp10000) (by norm_num))
  let N : ℕ := p ^ 2 - 1
  have hN_le : N ≤ p ^ 2 := Nat.sub_le _ _
  have hcorr : 200 * (p : ℝ) * (Real.log p) ^ 3 < N := by
    have hN_gt : 2 * (p : ℝ) ^ (1 + 1 / 2 : ℝ) * (Real.log p) ^ 3 < N := by
      rw [show (N : ℝ) = (p : ℝ) ^ 2 - 1 by
        dsimp only [N]; rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_pow, Nat.cast_one]]
      linarith [hP₀ p hp_P₀]
    have hlog3_pos : (0 : ℝ) < (Real.log p) ^ 3 :=
      zero_lt_one.trans (one_lt_log_pow_three_of_three_le hp3)
    have hle : 200 * (p : ℝ) * (Real.log p) ^ 3 ≤
        2 * (p : ℝ) ^ (1 + 1 / 2 : ℝ) * (Real.log p) ^ 3 := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hlog3_pos.le
    exact hle.trans_lt hN_gt
  let S' : ℕ → Fin 2 :=
    fun n ↦ if n < N / 10 then fermatThresholdSeq p n + 1 else fermatThresholdSeq p n
  have hne_add : ∀ x : Fin 2, x + 1 ≠ x := fun x ↦ by fin_cases x <;> decide
  have hfilt : (Finset.range N).filter (fun n ↦ S' n ≠ fermatThresholdSeq p n) =
      Finset.range (N / 10) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, S']
    by_cases hn : n < N / 10
    · rw [ite_eq_left hn]
      exact ⟨fun _ ↦ hn, fun _ ↦ ⟨lt_of_lt_of_le hn (Nat.div_le_self N 10), hne_add _⟩⟩
    · rw [ite_eq_right hn]
      exact ⟨fun h ↦ absurd rfl h.2, fun h ↦ absurd h hn⟩
  have hcard : ((Finset.range N).filter (fun n ↦ S' n ≠ fermatThresholdSeq p n)).card = N / 10 := by
    rw [hfilt, Finset.card_range]
  exact ⟨p, N, instFact, S', hp3, hcorr, hN_le, hcard,
    kErrorLinearComplexity_fermatThresholdSeq_gt hp3 hcorr hN_le hcard.le⟩

end ComplexityBounds

end Papers.arxiv_2107_11840
