module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01949.CharacterSums

/-!
# Exponential Sums over Multiplicative Subgroups and Exponential Congruences

This module formalizes Appendix A of Ghioca, Ostafe, Saleh, and Shparlinski, arXiv:2102.01949v1:
Korobov's bound for exponential sums over multiplicative subgroups modulo a prime (together with
an explicit counterexample refuting a denominator misprint in the published statement), and the
resulting exponential-sum upper bounds for the number of solutions to
$c_1 g^{k_1} + \cdots + c_m g^{k_m} \equiv 0 \pmod{\ell}$ with $0 \le k_i \le K$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- `counterexample_lem_exp_sum_denom_t`:
  concrete counterexample ($\ell = 17$, $\vartheta = 2$, $a = 1$, $t = 8$) refuting the literal
  inequality in Lemma A.1 with denominator $t$ instead of $\ell$.
- `norm_sum_exp_pow_div_prime_le_sqrt`:
  corrected Korobov bound $|\sum_{k=1}^t \mathbf{e}(a \vartheta^k / \ell)| \le \sqrt{\ell}$ for
  any prime $\ell$ coprime to $a\vartheta$ and $t = \tau_\ell(\vartheta)$.
- `expForm`, `expForm_def`, `congExpCount`, `congExpCount_def`:
  the exponential form $F(\mathbf{k}) = \sum_{i=1}^m c_i g^{k_i}$ and its congruence solution
  count $T_m(K, \ell)$.
- `congExpCount_period_le`, `congExpCount_le`, `congExpCount_sieving_le`,
  `congExpCount_sieving_of_le`:
  period, box, and sieving-set upper bounds for $T_m(K, \ell)$ when $m \ge 3$.

## Source correspondence

`main.tex` (arXiv:2102.01949v1, Appendix A):
- Lemma A.1: `counterexample_lem_exp_sum_denom_t` (refuting the literal denominator
  $t$), `norm_sum_exp_pow_div_prime_le_sqrt` (corrected denominator $\ell$).
- Lemma A.2: `expForm`, `congExpCount`, `congExpCount_period_le`, `congExpCount_le`,
  `congExpCount_sieving_le`, `congExpCount_sieving_of_le`.

## Formalization Notes

- In Lemma A.1, the displayed inequality writes $\mathbf{e}(a \vartheta^k / t)$ with
  denominator $t = \tau_\ell(\vartheta)$ rather than $\ell$. This literal statement is false, as
  witnessed by `counterexample_lem_exp_sum_denom_t` at $\ell = 17$, $\vartheta = 2$, $a = 1$,
  $t = 8$ (where the norm is $\sqrt{26} > \sqrt{17}$). The intended denominator $\ell$ (matching
  its application in Lemma A.2) is proved in `norm_sum_exp_pow_div_prime_le_sqrt`.
-/

public section

namespace Papers.arxiv_2102_01949

open Finset

/-! ### Korobov subgroup exponential sum bound and counterexample to literal denominator `t` -/

section SubgroupExponentialSums

/-- Counterexample refuting the literal statement of Lemma A.1 with denominator `t`
instead of `l`: at `l = 17`, `θ = 2`, `a = 1`, we have `t = multOrder 17 2 = 8`, and
`‖∑ k ∈ Icc 1 8, eExp (2 ^ k / 8)‖ = √26 > √17`. -/
theorem counterexample_lem_exp_sum_denom_t :
    let l : ℕ := 17
    let θ : ℤ := 2
    let a : ℤ := 1
    let t := multOrder l θ
    l.Prime ∧ 2 ≤ θ ∧ Nat.Coprime l (a * θ).natAbs ∧ t = 8 ∧
      Real.sqrt (l : ℝ) <
        ‖∑ k ∈ Finset.Icc 1 t, eExp (((a * θ ^ k : ℤ) : ℝ) / (t : ℝ))‖ := by
  have hl : Nat.Prime 17 := by decide
  have ht : multOrder 17 2 = 8 := by
    rw [multOrder_def]
    exact orderOf_eq_of_pow_and_pow_div_prime (by decide : ((2 : ℤ) : ZMod 17) ^ 8 = 1)
      fun p hp hp8 ↦ by
        have hp2 : p = 2 := by
          have hle : p ≤ 8 := Nat.le_of_dvd (by decide) hp8
          have hge := hp.two_le
          interval_cases p <;> first | rfl | exact absurd hp (by decide) | omega
        subst hp2; decide
  refine ⟨hl, by omega, by decide, ht, ?_⟩
  rw [ht, show Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
  have hsum : ∑ k ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      eExp (((1 * (2 : ℤ) ^ k : ℤ) : ℝ) / ((8 : ℕ) : ℝ)) = (5 : ℂ) + Complex.I := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    have h1 : eExp (((1 * (2 : ℤ) ^ 1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)) = Complex.I := by
      rw [eExp_def, show (2 : ℂ) * Real.pi * Complex.I *
        ((((1 * (2 : ℤ) ^ 1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    have h2 : eExp (((1 * (2 : ℤ) ^ 2 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)) = -1 := by
      rw [eExp_def, show (2 : ℂ) * Real.pi * Complex.I *
        ((((1 * (2 : ℤ) ^ 2 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    have hpow : ∀ k (m : ℤ), (((1 * (2 : ℤ) ^ k : ℤ) : ℝ) / ((8 : ℕ) : ℝ)) = (m : ℝ) →
        eExp (((1 * (2 : ℤ) ^ k : ℤ) : ℝ) / ((8 : ℕ) : ℝ)) = 1 := fun _ m hm ↦ by
      rw [hm, eExp_int]
    rw [h1, h2, hpow 3 1 (by norm_num), hpow 4 2 (by norm_num), hpow 5 4 (by norm_num),
      hpow 6 8 (by norm_num), hpow 7 16 (by norm_num), hpow 8 32 (by norm_num)]; ring
  rw [hsum, show ‖(5 : ℂ) + Complex.I‖ = Real.sqrt 26 by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sum_Icc_eq_sum_range_exp_pow {c θ : ℤ} {l : ℕ} (hl : l.Prime)
    (hθ : Nat.Coprime l θ.natAbs) :
    ∑ k ∈ Finset.Icc 1 (multOrder l θ), eExp (((c * θ ^ k : ℤ) : ℝ) / (l : ℝ)) =
      ∑ k ∈ Finset.range (multOrder l θ), eExp (((c * θ ^ k : ℤ) : ℝ) / (l : ℝ)) := by
  set t := multOrder l θ
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos hθ
  exact sum_bij (fun k _ ↦ k % t) (fun k _ ↦ mem_range.mpr (Nat.mod_lt k ht_pos))
    (fun _ hk₁ _ hk₂ h ↦ eq_of_mem_Icc_of_modEq hk₁ hk₂ h)
    (fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨t, mem_Icc.mpr ⟨ht_pos, le_rfl⟩, Nat.mod_self t⟩
      · exact ⟨j, mem_Icc.mpr ⟨by omega, (mem_range.mp hj).le⟩, Nat.mod_eq_of_lt (mem_range.mp hj)⟩)
    fun k _ ↦ eExp_div_eq_of_modEq hl.pos (Int.ModEq.mul_left c
      (pow_modEq_of_modEq_multOrder (Nat.mod_modEq k t).symm))

private lemma sum_norm_sq_exp_pow_range {c θ : ℤ} {l : ℕ} (hl : l.Prime)
    (hc : Nat.Coprime l c.natAbs) :
    ∑ b ∈ Finset.range l,
        ‖∑ k ∈ Finset.range (multOrder l θ),
          eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))‖ ^ 2 =
      (l : ℝ) * (multOrder l θ : ℝ) := by
  have _ : Fact l.Prime := ⟨hl⟩
  set t := multOrder l θ
  have hsq : ∀ b : ℕ,
      ((‖∑ k ∈ Finset.range t,
          eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Finset.range t, ∑ k₂ ∈ Finset.range t,
          eExp (((b : ℤ) * (c * (θ ^ k₁ - θ ^ k₂)) : ℤ) / (l : ℝ)) := fun b ↦ by
    have hnorm :
        ((‖∑ k ∈ Finset.range t, eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (∑ k ∈ Finset.range t, eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))) *
          starRingEnd ℂ (∑ k ∈ Finset.range t, eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, map_sum, sum_mul]
    refine sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun k₂ _ ↦ ?_
    have hconj : starRingEnd ℂ (eExp (((b : ℤ) * c * θ ^ k₂ : ℤ) / (l : ℝ))) =
        eExp (-((((b : ℤ) * c * θ ^ k₂ : ℤ) : ℝ) / (l : ℝ))) := by
      rw [← RCLike.star_def, star_eExp]
    rw [hconj, ← eExp_add]; congr 1; push_cast; ring
  have hC : ((∑ b ∈ Finset.range l,
      ‖∑ k ∈ Finset.range t, eExp (((b : ℤ) * c * θ ^ k : ℤ) / (l : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((l : ℝ) * (t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; simp_rw [hsq]; rw [sum_comm]
    rw [show ∑ k₁ ∈ Finset.range t, ∑ b ∈ Finset.range l, ∑ k₂ ∈ Finset.range t,
          eExp (((b : ℤ) * (c * (θ ^ k₁ - θ ^ k₂)) : ℤ) / (l : ℝ)) =
        ∑ k₁ ∈ Finset.range t, ∑ k₂ ∈ Finset.range t, ∑ b ∈ Finset.range l,
          eExp (((b : ℤ) * (c * (θ ^ k₁ - θ ^ k₂)) : ℤ) / (l : ℝ)) from
      sum_congr rfl fun _ _ ↦ sum_comm]
    simp_rw [sum_eExp_range hl.pos]
    have hdvd_iff : ∀ k₁ ∈ Finset.range t, ∀ k₂ ∈ Finset.range t,
        ((l : ℤ) ∣ c * (θ ^ k₁ - θ ^ k₂)) ↔ k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_sub, Int.cast_pow,
        Int.cast_pow, mul_eq_zero, or_iff_right (isUnit_zmod_intCast_of_coprime hc).ne_zero,
        sub_eq_zero]
      exact ⟨fun hpow ↦ pow_injOn_Iio_orderOf
          (by simpa [t, multOrder_def] using mem_range.mp hk₁)
          (by simpa [t, multOrder_def] using mem_range.mp hk₂) hpow,
        fun h ↦ h ▸ rfl⟩
    have hinner : ∀ k₁ ∈ Finset.range t,
        ∑ k₂ ∈ Finset.range t, (if (l : ℤ) ∣ c * (θ ^ k₁ - θ ^ k₂) then (l : ℂ) else 0) =
          (l : ℂ) := fun k₁ hk₁ ↦ by
      rw [sum_congr rfl fun k₂ hk₂ ↦ if_congr (hdvd_iff k₁ hk₁ k₂ hk₂) rfl rfl]; simp [hk₁]
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul, mul_comm]; push_cast; rfl
  exact_mod_cast hC

/-- Corrected Korobov exponential sum bound (Lemma A.1 with intended prime denominator
`l`): for `a, θ : ℤ`, prime `l` with `gcd(l, a * θ) = 1`, and `t = multOrder l θ`,
`‖∑ k ∈ Icc 1 t, eExp (a * θ ^ k / l)‖ ≤ √l`. -/
theorem norm_sum_exp_pow_div_prime_le_sqrt {a θ : ℤ} {l : ℕ} (hl : l.Prime)
    (hcop : Nat.Coprime l (a * θ).natAbs) :
    ‖∑ k ∈ Finset.Icc 1 (multOrder l θ),
        eExp (((a * θ ^ k : ℤ) : ℝ) / (l : ℝ))‖ ≤ Real.sqrt (l : ℝ) := by
  have _ : Fact l.Prime := ⟨hl⟩
  set t := multOrder l θ
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_right] at hcop
  obtain ⟨hcop_a, hcop_θ⟩ := hcop
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos hcop_θ
  rw [sum_Icc_eq_sum_range_exp_pow hl hcop_θ]
  set S : ℂ := ∑ k ∈ Finset.range t, eExp (((a * θ ^ k : ℤ) : ℝ) / (l : ℝ))
  let bMap : ℕ → ℕ := fun j ↦ ((a * θ ^ j : ℤ) : ZMod l).val
  let F : ℕ → ℝ := fun b ↦
    ‖∑ k ∈ Finset.range t, eExp ((((b : ℤ) * 1 * θ ^ k : ℤ) : ℝ) / (l : ℝ))‖ ^ 2
  have hbMap_inj : Set.InjOn bMap (Finset.range t) := fun j₁ hj₁ j₂ hj₂ h ↦ by
    have hval : ((a * θ ^ j₁ : ℤ) : ZMod l) = ((a * θ ^ j₂ : ℤ) : ZMod l) := by
      have h1 := congrArg (fun n : ℕ ↦ (n : ZMod l)) h; simpa [bMap] using h1
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow] at hval
    exact pow_injOn_Iio_orderOf
      (by simpa [t, multOrder_def] using mem_range.mp hj₁)
      (by simpa [t, multOrder_def] using mem_range.mp hj₂)
      (mul_left_cancel₀ (isUnit_zmod_intCast_of_coprime hcop_a).ne_zero hval)
  have hshift : ∀ j ∈ Finset.range t, F (bMap j) = ‖S‖ ^ 2 := fun j _ ↦ by
    dsimp [F]; congr 2
    have hmod_b : (bMap j : ℤ) ≡ a * θ ^ j [ZMOD (l : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : ∑ k ∈ Finset.range t, eExp ((((bMap j : ℤ) * 1 * θ ^ k : ℤ) : ℝ) / (l : ℝ)) =
        ∑ k ∈ Finset.range t, eExp (((a * θ ^ (j + k) : ℤ) : ℝ) / (l : ℝ)) :=
      sum_congr rfl fun k _ ↦ eExp_div_eq_of_modEq hl.pos
        (by rw [mul_one, pow_add, ← mul_assoc]; exact hmod_b.mul_right (θ ^ k))
    rw [h1]
    refine sum_bij (fun k _ ↦ (j + k) % t) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ ht_pos))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have hk := Nat.ModEq.add_left_cancel' j h
        rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hk₁),
          Nat.mod_eq_of_lt (mem_range.mp hk₂)] at hk; exact hk)
      (fun r hr ↦ ⟨(t - j % t + r) % t, mem_range.mpr (Nat.mod_lt _ ht_pos), by
        have h1' : j + (t - j % t + r) % t ≡ j + (t - j % t + r) [MOD t] :=
          (Nat.mod_modEq _ t).add_left j
        have h2' : j + (t - j % t + r) ≡ r [MOD t] := by
          have hj_lt : j % t < t := Nat.mod_lt j ht_pos
          have hdm := Nat.div_add_mod' j t
          have heq : j + (t - j % t + r) = (j / t + 1) * t + r := by
            calc j + (t - j % t + r) = (j / t * t + j % t) + (t - j % t + r) := by rw [hdm]
              _ = j / t * t + (j % t + (t - j % t)) + r := by ring
              _ = j / t * t + t + r := by rw [Nat.add_sub_of_le hj_lt.le]
              _ = (j / t + 1) * t + r := by ring
          rw [heq]; simp [Nat.ModEq, Nat.add_mod]
        have hmod : j + (t - j % t + r) % t ≡ r [MOD t] := h1'.trans h2'
        rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)] at hmod; exact hmod⟩)
      fun k _ ↦ eExp_div_eq_of_modEq hl.pos (Int.ModEq.mul_left a
        (pow_modEq_of_modEq_multOrder (Nat.mod_modEq (j + k) t).symm))
  have hsub : Finset.image bMap (Finset.range t) ⊆ Finset.range l := fun _ hb ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hb; exact mem_range.mpr (ZMod.val_lt _)
  have hparseval := sum_norm_sq_exp_pow_range (c := 1) (θ := θ) hl (Nat.coprime_one_right l)
  have hle : (t : ℝ) * ‖S‖ ^ 2 ≤ (l : ℝ) * (t : ℝ) := by
    calc (t : ℝ) * ‖S‖ ^ 2
      _ = ∑ j ∈ Finset.range t, F (bMap j) := by
            rw [sum_congr rfl hshift, sum_const, card_range, nsmul_eq_mul]
      _ = ∑ b ∈ Finset.image bMap (Finset.range t), F b :=
            (sum_image (f := F) fun x hx y hy h ↦ hbMap_inj hx hy h).symm
      _ ≤ ∑ b ∈ Finset.range l, F b :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = (l : ℝ) * (t : ℝ) := hparseval
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  calc ‖S‖ = Real.sqrt (‖S‖ ^ 2) := (Real.sqrt_sq (norm_nonneg S)).symm
    _ ≤ Real.sqrt (l : ℝ) := Real.sqrt_le_sqrt (by nlinarith)

end SubgroupExponentialSums

/-! ### Exponential congruence counts -/

section ExponentialCongruences

/-- The exponential form $F(\mathbf{k}) = \sum_{i=1}^m c_i g^{k_i}$ from equation (3.5). -/
def expForm {m : ℕ} (c : Fin m → ℤ) (g : ℕ) (k : Fin m → ℕ) : ℤ :=
  ∑ i : Fin m, c i * (g : ℤ) ^ (k i)

/-- Unfolding lemma for `expForm`. -/
theorem expForm_def {m : ℕ} (c : Fin m → ℤ) (g : ℕ) (k : Fin m → ℕ) :
    expForm c g k = ∑ i : Fin m, c i * (g : ℤ) ^ (k i) := by rfl

/-- Number of solutions $T_m(K, \ell)$ to the congruence $F(\mathbf{k}) \equiv 0 \pmod{\ell}$
with $\mathbf{k} \in \{0, \dots, K\}^m$. -/
def congExpCount {m : ℕ} (c : Fin m → ℤ) (g K l : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 K).filter fun k ↦ (l : ℤ) ∣ expForm c g k).card

/-- Unfolding lemma for `congExpCount`. -/
theorem congExpCount_def {m : ℕ} (c : Fin m → ℤ) (g K l : ℕ) :
    congExpCount c g K l =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 K).filter
        fun k ↦ (l : ℤ) ∣ expForm c g k).card := by rfl

/-- Period bound for the congruence solution count (`T_m(t - 1, l) ≤ t^m / l + l^((m-2)/2) * t`,
used in the proof of Lemma A.2): for `m ≥ 3`, prime `l` with
`gcd(l, c_1 ⋯ c_m g) = 1`, and `t = multOrder l g`,
`congExpCount c g (t - 1) l ≤ t ^ m / l + l ^ ((m - 2) / 2) * t`. -/
theorem congExpCount_period_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ) {g l : ℕ}
    (hl : l.Prime) (hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs) :
    let t := multOrder l (g : ℤ)
    (congExpCount c g (t - 1) l : ℝ) ≤
      (t : ℝ) ^ m / (l : ℝ) + (l : ℝ) ^ (((m : ℝ) - 2) / 2) * (t : ℝ) := by
  dsimp only
  set t := multOrder l (g : ℤ)
  obtain ⟨hcop_c, hcop_g⟩ := coprime_of_coprime_prod_mul hcop
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos hcop_g
  let S : Fin m → ℕ → ℂ := fun i a ↦
    ∑ k ∈ Finset.range t, eExp (((a : ℤ) * c i * (g : ℤ) ^ k : ℤ) / (l : ℝ))
  have hcount_eq : (congExpCount c g (t - 1) l : ℂ) =
      (1 / (l : ℂ)) * ∑ a ∈ Finset.range l, ∏ i : Fin m, S i a := by
    rw [congExpCount_def, show Finset.Icc 0 (t - 1) = Finset.range t by
      ext x; simp only [mem_Icc, mem_range]; omega, Finset.card_eq_sum_ones, Nat.cast_sum,
      Nat.cast_one]
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hfilt : ∑ _k ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range t).filter
            (fun k ↦ (l : ℤ) ∣ expForm c g k), (1 : ℂ) =
        (1 / (l : ℂ)) * ∑ k ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range t),
          ∑ a ∈ Finset.range l, eExp (((a : ℤ) * expForm c g k : ℤ) / (l : ℝ)) := by
      simp_rw [sum_eExp_range hl.pos, ← sum_filter]
      rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_one]; field_simp
    rw [hfilt, sum_comm]; congr 1; refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_univ_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [prod_eExp_div]; congr 2; rw [expForm_def, mul_sum]; push_cast
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [show (congExpCount c g (t - 1) l : ℝ) = ‖(congExpCount c g (t - 1) l : ℂ)‖ from
      (Complex.norm_natCast _).symm, hcount_eq, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, ← add_sum_erase _ _ (mem_range.mpr hl.pos)]
  have ha0 : ∏ i : Fin m, S i 0 = ((t : ℂ) ^ m) := by simp [S]
  have hS_bound : ∀ i : Fin m, ∀ a ∈ (Finset.range l).erase 0, ‖S i a‖ ≤ Real.sqrt (l : ℝ) := by
    intro i a ha
    have ha_ne0 := (mem_erase.mp ha).1
    have ha_cop := hl.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (mem_range.mp (mem_erase.mp ha).2))
    have hcop_acg : Nat.Coprime l (((a : ℤ) * c i) * (g : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact (ha_cop.mul_right (hcop_c i)).mul_right hcop_g
    have h1 := norm_sum_exp_pow_div_prime_le_sqrt hl hcop_acg
    rwa [sum_Icc_eq_sum_range_exp_pow hl hcop_g] at h1
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; norm_num [i0, i1] at this
  have hprod_le : ∀ a ∈ (Finset.range l).erase 0,
      ‖∏ i : Fin m, S i a‖ ≤ (l : ℝ) ^ (((m : ℝ) - 2) / 2) * (‖S i0 a‖ * ‖S i1 a‖) := by
    intro a ha; rw [norm_prod]
    let pair : Finset (Fin m) := {i0, i1}
    have hcard_rest : (univ \ pair).card = m - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hi01]
    rw [← prod_sdiff (subset_univ pair), prod_pair hi01]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ∏ i ∈ univ \ pair, ‖S i a‖
      _ ≤ ∏ _i ∈ univ \ pair, Real.sqrt (l : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hS_bound i a ha
      _ = (Real.sqrt (l : ℝ)) ^ (m - 2) := by rw [prod_const, hcard_rest]
      _ = (l : ℝ) ^ (((m : ℝ) - 2) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg l),
              Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]; congr 1; ring
  have hR_le : ∑ a ∈ Finset.range l, ‖S i0 a‖ * ‖S i1 a‖ ≤ (l : ℝ) * (t : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range l)
      (fun a ↦ ‖S i0 a‖) (fun a ↦ ‖S i1 a‖)
    rw [sum_norm_sq_exp_pow_range (c := c i0) (θ := (g : ℤ)) hl (hcop_c i0),
      sum_norm_sq_exp_pow_range (c := c i1) (θ := (g : ℤ)) hl (hcop_c i1)] at hcs
    have hnn : 0 ≤ ∑ a ∈ Finset.range l, ‖S i0 a‖ * ‖S i1 a‖ :=
      sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [show (0 : ℝ) ≤ (l : ℝ) * (t : ℝ) by positivity]
  have htail_le : ‖∑ a ∈ (Finset.range l).erase 0, ∏ i : Fin m, S i a‖ ≤
      (l : ℝ) ^ (((m : ℝ) - 2) / 2) * ((l : ℝ) * (t : ℝ)) := by
    calc ‖∑ a ∈ (Finset.range l).erase 0, ∏ i : Fin m, S i a‖
      _ ≤ ∑ a ∈ (Finset.range l).erase 0, ‖∏ i : Fin m, S i a‖ := norm_sum_le _ _
      _ ≤ (l : ℝ) ^ (((m : ℝ) - 2) / 2) * ∑ a ∈ (Finset.range l).erase 0, ‖S i0 a‖ * ‖S i1 a‖ :=
            (sum_le_sum hprod_le).trans_eq (mul_sum _ _ _).symm
      _ ≤ (l : ℝ) ^ (((m : ℝ) - 2) / 2) * ∑ a ∈ Finset.range l, ‖S i0 a‖ * ‖S i1 a‖ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦
                mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ ≤ (l : ℝ) ^ (((m : ℝ) - 2) / 2) * ((l : ℝ) * (t : ℝ)) := by gcongr
  have hl_pos_R : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl.pos
  calc 1 / (l : ℝ) * ‖∏ i : Fin m, S i 0 + ∑ a ∈ (Finset.range l).erase 0, ∏ i : Fin m, S i a‖
    _ ≤ 1 / (l : ℝ) * (‖∏ i : Fin m, S i 0‖ +
          ‖∑ a ∈ (Finset.range l).erase 0, ∏ i : Fin m, S i a‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 1 / (l : ℝ) * ((t : ℝ) ^ m + (l : ℝ) ^ (((m : ℝ) - 2) / 2) * ((l : ℝ) * (t : ℝ))) := by
          rw [ha0, norm_pow, Complex.norm_natCast]; gcongr
    _ = (t : ℝ) ^ m / (l : ℝ) + (l : ℝ) ^ (((m : ℝ) - 2) / 2) * (t : ℝ) := by field_simp

private lemma congExpCount_le_of_mul {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ) {g K l : ℕ}
    (hl : l.Prime) (hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs)
    {B : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K) (htK : (multOrder l (g : ℤ) : ℝ) ≤ B * (K : ℝ)) :
    let t := multOrder l (g : ℤ)
    (congExpCount c g K l : ℝ) ≤
      (B + 1) ^ m * ((K : ℝ) ^ m / (l : ℝ) +
        (K : ℝ) ^ m * (l : ℝ) ^ (((m : ℝ) - 2) / 2) / (t : ℝ) ^ (m - 1)) := by
  dsimp only
  set t := multOrder l (g : ℤ)
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos (coprime_of_coprime_prod_mul hcop).2
  set Q := K / t + 1
  have hcount_cover : congExpCount c g K l ≤ Q ^ m * congExpCount c g (t - 1) l := by
    rw [congExpCount_def, congExpCount_def]
    let A := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 K).filter
      fun k ↦ (l : ℤ) ∣ expForm c g k
    let B' := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 (t - 1)).filter
      fun k ↦ (l : ℤ) ∣ expForm c g k
    let φ : (Fin m → ℕ) → (Fin m → Fin Q) × (Fin m → ℕ) := fun k ↦
      (fun i ↦ ⟨(k i / t) % Q, Nat.mod_lt _ (Nat.succ_pos _)⟩, fun i ↦ k i % t)
    have hφ_maps : Set.MapsTo φ (A : Set (Fin m → ℕ))
        (((univ : Finset (Fin m → Fin Q)) ×ˢ B' : Finset _) : Set _) := fun k hk ↦ by
      have hkm := mem_filter.mp hk
      refine mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        fun i ↦ mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt (k i) ht_pos)⟩, ?_⟩⟩)
      have hcong : expForm c g (fun i ↦ k i % t) ≡ expForm c g k [ZMOD (l : ℤ)] :=
        intModEq_sum univ fun i _ ↦ Int.ModEq.mul_left (c i)
          (pow_modEq_of_modEq_multOrder (Nat.mod_modEq (k i) t))
      exact (Int.ModEq.dvd_iff hcong.symm).mp hkm.2
    have hφ_inj : (A : Set (Fin m → ℕ)).InjOn φ := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := Fintype.mem_piFinset.mp (mem_filter.mp hk₁).1
      have h2 := Fintype.mem_piFinset.mp (mem_filter.mp hk₂).1
      funext i
      have hq : k₁ i / t = k₂ i / t := by
        have h := congrArg (fun p : (Fin m → Fin Q) × (Fin m → ℕ) ↦ (p.1 i).1) heq
        dsimp [φ] at h
        rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (h1 i)).2)),
          Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (h2 i)).2))] at h
      have hr : k₁ i % t = k₂ i % t := congrFun (congrArg Prod.snd heq) i
      rw [← Nat.div_add_mod (k₁ i) t, ← Nat.div_add_mod (k₂ i) t, hq, hr]
    calc A.card ≤ ((univ : Finset (Fin m → Fin Q)) ×ˢ B').card :=
          Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      _ = Q ^ m * B'.card := by simp [card_product, Fintype.card_pi, Fintype.card_fin]
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hQ_le : (Q : ℝ) ≤ (B + 1) * (K : ℝ) / (t : ℝ) := by
    have hdiv : ((K / t : ℕ) : ℝ) ≤ (K : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos_R]; exact_mod_cast Nat.div_mul_le_self K t
    have h1 : (1 : ℝ) ≤ B * (K : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos_R, one_mul]; exact htK
    have hcast : (Q : ℝ) = ((K / t : ℕ) : ℝ) + 1 := by dsimp [Q]; push_cast; rfl
    rw [hcast, show (B + 1) * (K : ℝ) / (t : ℝ) = B * (K : ℝ) / (t : ℝ) + (K : ℝ) / (t : ℝ) by
      ring]
    linarith
  have hcov_R : (congExpCount c g K l : ℝ) ≤ (Q : ℝ) ^ m * (congExpCount c g (t - 1) l : ℝ) := by
    exact_mod_cast hcount_cover
  have hQpow : (Q : ℝ) ^ m ≤ (B + 1) ^ m * (K : ℝ) ^ m / (t : ℝ) ^ m := by
    calc (Q : ℝ) ^ m ≤ ((B + 1) * (K : ℝ) / (t : ℝ)) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le m
      _ = (B + 1) ^ m * (K : ℝ) ^ m / (t : ℝ) ^ m := by rw [div_pow, mul_pow]
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  calc (congExpCount c g K l : ℝ)
    _ ≤ (Q : ℝ) ^ m * ((t : ℝ) ^ m / (l : ℝ) + (l : ℝ) ^ (((m : ℝ) - 2) / 2) * (t : ℝ)) :=
          hcov_R.trans (mul_le_mul_of_nonneg_left (congExpCount_period_le hm c hl hcop)
            (by positivity))
    _ ≤ ((B + 1) ^ m * (K : ℝ) ^ m / (t : ℝ) ^ m) *
          ((t : ℝ) ^ m / (l : ℝ) + (l : ℝ) ^ (((m : ℝ) - 2) / 2) * (t : ℝ)) := by gcongr
    _ = (B + 1) ^ m * ((K : ℝ) ^ m / (l : ℝ) +
          (K : ℝ) ^ m * (l : ℝ) ^ (((m : ℝ) - 2) / 2) / (t : ℝ) ^ (m - 1)) := by
          have ht0 : (t : ℝ) ≠ 0 := ht_pos_R.ne'
          rw [show (t : ℝ) ^ m = (t : ℝ) ^ (m - 1) * (t : ℝ) by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]; field_simp

private lemma congExpCount_sieving_of_coprime_mul {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    {g K l : ℕ} (hl : l.Prime) (hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs)
    {z C₁ α B : ℝ} (hz : 1 ≤ z) (hC₁ : 1 ≤ C₁) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hl_lo : z ≤ (l : ℝ)) (hl_hi : (l : ℝ) ≤ C₁ * z)
    (ht_lo : z ^ α ≤ (multOrder l (g : ℤ) : ℝ)) (htK : (multOrder l (g : ℤ) : ℝ) ≤ B * (K : ℝ)) :
    (congExpCount c g K l : ℝ) ≤
      ((B + 1) * C₁) ^ m * ((K : ℝ) ^ m * z ^ (-1 : ℝ) +
        (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
  have hbase := congExpCount_le_of_mul hm c hl hcop hB hK htK
  have hz_pos : 0 < z := by linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl.pos
  have hm_R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC₁_pow : C₁ ^ (((m : ℝ) - 2) / 2) ≤ C₁ ^ m := by
    rw [← Real.rpow_natCast C₁ m]; exact Real.rpow_le_rpow_of_exponent_le hC₁ (by linarith)
  have hl_rpow : (l : ℝ) ^ (((m : ℝ) - 2) / 2) ≤ C₁ ^ m * z ^ (((m : ℝ) - 2) / 2) := by
    calc (l : ℝ) ^ (((m : ℝ) - 2) / 2)
      _ ≤ (C₁ * z) ^ (((m : ℝ) - 2) / 2) := Real.rpow_le_rpow hl_pos.le hl_hi (by linarith)
      _ = C₁ ^ (((m : ℝ) - 2) / 2) * z ^ (((m : ℝ) - 2) / 2) :=
            Real.mul_rpow (by linarith) hz_pos.le
      _ ≤ C₁ ^ m * z ^ (((m : ℝ) - 2) / 2) := by gcongr
  have ht_pow : z ^ (α * ((m : ℝ) - 1)) ≤ (multOrder l (g : ℤ) : ℝ) ^ (m - 1) := by
    rw [Real.rpow_mul hz_pos.le, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ m),
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hz_pos.le α) ht_lo (m - 1)
  have hterm2 : (K : ℝ) ^ m * (l : ℝ) ^ (((m : ℝ) - 2) / 2) /
        (multOrder l (g : ℤ) : ℝ) ^ (m - 1) ≤
      C₁ ^ m * ((K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
    calc (K : ℝ) ^ m * (l : ℝ) ^ (((m : ℝ) - 2) / 2) / (multOrder l (g : ℤ) : ℝ) ^ (m - 1)
      _ ≤ (K : ℝ) ^ m * (C₁ ^ m * z ^ (((m : ℝ) - 2) / 2)) / z ^ (α * ((m : ℝ) - 1)) := by gcongr
      _ = C₁ ^ m * ((K : ℝ) ^ m * (z ^ (((m : ℝ) - 2) / 2) / z ^ (α * ((m : ℝ) - 1)))) := by ring
      _ = C₁ ^ m * ((K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
            rw [← Real.rpow_sub hz_pos]; congr 3; ring
  have hC₁m_ge1 : (1 : ℝ) ≤ C₁ ^ m := one_le_pow₀ hC₁
  refine hbase.trans ?_
  rw [mul_pow]
  have hterm1_div : (K : ℝ) ^ m / (l : ℝ) ≤ (K : ℝ) ^ m * z ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hz_pos hl_lo
  have h1 : (K : ℝ) ^ m / (l : ℝ) ≤ C₁ ^ m * ((K : ℝ) ^ m * z ^ (-1 : ℝ)) := by
    have : 0 ≤ (K : ℝ) ^ m * z ^ (-1 : ℝ) := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 hterm2) (by positivity)).trans_eq (by ring)

/-- General exponential congruence count bound (Lemma A.2, explicit form): for `m ≥ 3`,
prime `l` with `gcd(l, c_1 ⋯ c_m g) = 1`, and `t = multOrder l g ≤ K`,
`congExpCount c g K l ≤ 3 ^ m * (K ^ m / l + K ^ m * l ^ ((m - 2) / 2) / t ^ (m - 1))`. -/
theorem congExpCount_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ) {g K l : ℕ}
    (hl : l.Prime) (hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs)
    (htK : multOrder l (g : ℤ) ≤ K) :
    let t := multOrder l (g : ℤ)
    (congExpCount c g K l : ℝ) ≤
      (3 : ℝ) ^ m * ((K : ℝ) ^ m / (l : ℝ) +
        (K : ℝ) ^ m * (l : ℝ) ^ (((m : ℝ) - 2) / 2) / (t : ℝ) ^ (m - 1)) := by
  have ht_pos : 0 < multOrder l (g : ℤ) :=
    multOrder_pos_of_coprime hl.pos (coprime_of_coprime_prod_mul hcop).2
  have h1 := congExpCount_le_of_mul hm c hl hcop (B := 1) zero_le_one (ht_pos.trans_le htK)
    (by simpa using (Nat.cast_le.mpr htK : (multOrder l (g : ℤ) : ℝ) ≤ (K : ℝ)))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- Sieving-set form of Lemma A.2: for `m ≥ 3`, real parameters `z ≥ 1`, `C₁ ≥ 1`,
`α : ℝ`, integer `K` and a prime `l` with `z ≤ l ≤ C₁ * z`, `z ^ α ≤ multOrder l g`,
`multOrder l g ≤ K`, and `gcd(l, c_1 ⋯ c_m g) = 1`,
`congExpCount c g K l ≤ (3 * C₁) ^ m * (K ^ m / z + K ^ m * z ^ (m / 2 - α * (m - 1) - 1))`. -/
theorem congExpCount_sieving_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ) {g K l : ℕ}
    (hl : l.Prime) (hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs)
    {z C₁ α : ℝ} (hz : 1 ≤ z) (hC₁ : 1 ≤ C₁) (hl_lo : z ≤ (l : ℝ)) (hl_hi : (l : ℝ) ≤ C₁ * z)
    (ht_lo : z ^ α ≤ (multOrder l (g : ℤ) : ℝ)) (htK : multOrder l (g : ℤ) ≤ K) :
    (congExpCount c g K l : ℝ) ≤
      (3 * C₁) ^ m * ((K : ℝ) ^ m * z ^ (-1 : ℝ) +
        (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
  have ht_pos : 0 < multOrder l (g : ℤ) :=
    multOrder_pos_of_coprime hl.pos (coprime_of_coprime_prod_mul hcop).2
  have h1 := congExpCount_sieving_of_coprime_mul hm c hl hcop (B := 1) hz hC₁ zero_le_one
    (ht_pos.trans_le htK) hl_lo hl_hi ht_lo
    (by simpa using (Nat.cast_le.mpr htK : (multOrder l (g : ℤ) : ℝ) ≤ (K : ℝ)))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) m

/-- Box-cutoff form of Lemma A.2 without requiring `multOrder l g ≤ K` or explicit
prime coprimality with `c`: for `m ≥ 3`, nonzero coefficients `c : Fin m → ℤ`, and `C₁ ≥ 1`,
there exists `C > 0` such that for all `g, K, l : ℕ` and `z ≥ 1` with `z ≤ K`, prime `l` not
dividing `g`, `z ≤ l ≤ C₁ * z`, and `z ^ α ≤ multOrder l g`,
`congExpCount c g K l ≤ C * (K ^ m * z ^ (-1) + K ^ m * z ^ (m / 2 - α * (m - 1) - 1))`. -/
theorem congExpCount_sieving_of_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    (hc : ∀ i, c i ≠ 0) {α C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ C > (0 : ℝ), ∀ {g K l : ℕ} {z : ℝ},
      1 ≤ z → z ≤ (K : ℝ) → l.Prime → ¬ l ∣ g → z ≤ (l : ℝ) → (l : ℝ) ≤ C₁ * z →
      z ^ α ≤ (multOrder l (g : ℤ) : ℝ) →
        (congExpCount c g K l : ℝ) ≤
          C * ((K : ℝ) ^ m * z ^ (-1 : ℝ) +
            (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
  classical
  set M : ℕ := ∑ i : Fin m, (c i).natAbs
  have hM_pos : 0 < M := by
    let i0 : Fin m := ⟨0, by omega⟩
    exact lt_of_lt_of_le (Int.natAbs_pos.mpr (hc i0))
      (Finset.single_le_sum (f := fun i ↦ (c i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i0))
  refine ⟨max ((2 : ℝ) ^ m * (M : ℝ)) (((C₁ + 1) * C₁) ^ m), by positivity, ?_⟩
  intro g K l z hz hzK hl hndvd_g hl_lo hl_hi ht_lo
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := hz.trans hzK
    exact_mod_cast this
  have hterm2_nn : 0 ≤ (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1) := by positivity
  by_cases hc_dvd : ∃ i : Fin m, (l : ℤ) ∣ c i
  · obtain ⟨i, hi⟩ := hc_dvd
    have hl_le_ci : l ≤ (c i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hc i)) (Int.natCast_dvd.mp hi)
    have hl_le_M : l ≤ M := hl_le_ci.trans
      (Finset.single_le_sum (f := fun j ↦ (c j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    have hz_le_M : z ≤ (M : ℝ) := hl_lo.trans (by exact_mod_cast hl_le_M)
    have hcnt_le : (congExpCount c g K l : ℝ) ≤ (2 : ℝ) ^ m * (K : ℝ) ^ m := by
      have hcard : congExpCount c g K l ≤ (K + 1) ^ m := by
        rw [congExpCount_def]
        exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
      have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
      calc (congExpCount c g K l : ℝ)
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast hcard
        _ ≤ (2 * (K : ℝ)) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hK1 m
        _ = (2 : ℝ) ^ m * (K : ℝ) ^ m := mul_pow _ _ _
    have hz_pos : 0 < z := by linarith
    have hM_mul_z : 1 ≤ (M : ℝ) * z ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hz_pos]; exact hz_le_M
    calc (congExpCount c g K l : ℝ)
      _ ≤ (2 : ℝ) ^ m * (K : ℝ) ^ m := hcnt_le
      _ ≤ (2 : ℝ) ^ m * (K : ℝ) ^ m * ((M : ℝ) * z ^ (-1 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hM_mul_z
      _ = ((2 : ℝ) ^ m * (M : ℝ)) * ((K : ℝ) ^ m * z ^ (-1 : ℝ)) := by ring
      _ ≤ max ((2 : ℝ) ^ m * (M : ℝ)) (((C₁ + 1) * C₁) ^ m) *
            ((K : ℝ) ^ m * z ^ (-1 : ℝ) +
              (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
            refine mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hterm2_nn)
              (by positivity) (by positivity)
  · push Not at hc_dvd
    have hcop_c : ∀ i : Fin m, Nat.Coprime l (c i).natAbs := fun i ↦
      hl.coprime_iff_not_dvd.mpr fun hd ↦ hc_dvd i (Int.natCast_dvd.mpr hd)
    have hcop_prod : Nat.Coprime l (∏ i : Fin m, c i).natAbs := by
      rw [Int.natAbs_prod]
      exact Nat.Coprime.prod_right fun i _ ↦ hcop_c i
    have hcop_g : Nat.Coprime l (g : ℤ).natAbs := by
      rw [Int.natAbs_natCast]; exact hl.coprime_iff_not_dvd.mpr hndvd_g
    have hcop : Nat.Coprime l ((∏ i, c i) * (g : ℤ)).natAbs := by
      rw [Int.natAbs_mul]; exact hcop_prod.mul_right hcop_g
    have ht_le_l : multOrder l (g : ℤ) ≤ l := by
      have hdvd := multOrder_dvd_totient hl.pos hcop_g
      exact (Nat.le_of_dvd (Nat.totient_pos.mpr hl.pos) hdvd).trans (Nat.totient_le l)
    have htK : (multOrder l (g : ℤ) : ℝ) ≤ C₁ * (K : ℝ) :=
      (by exact_mod_cast ht_le_l : (multOrder l (g : ℤ) : ℝ) ≤ (l : ℝ)).trans
        (hl_hi.trans (mul_le_mul_of_nonneg_left hzK (by linarith)))
    have h1 := congExpCount_sieving_of_coprime_mul hm c hl hcop (B := C₁) hz hC₁ (by linarith)
      hK_pos hl_lo hl_hi ht_lo htK
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end ExponentialCongruences

end Papers.arxiv_2102_01949
