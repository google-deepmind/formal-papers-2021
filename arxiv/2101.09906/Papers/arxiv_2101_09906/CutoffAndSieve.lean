module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Pomerance, "A note on Carmichael
   numbers in residue classes", arXiv:2101.09906 (v1), https://arxiv.org/abs/2101.09906.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09906.ShiftedPrimes
public import PaperLib.NumberTheory.CarmichaelNumber.ExceptionalModuliPillar

import Papers.arxiv_2101_09906.GroupSubproduct
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Prime-Cutoff Threshold Comparison and Brun–Titchmarsh Bad-Primes Bound

This module formalizes two foundational components (both proved under standard Lean axioms) for
Section 2 of Carl Pomerance, *"A note on Carmichael numbers in residue classes"*,
`arXiv:2101.09906v1` (`main.tex`, lines 166–224):

1. **Concrete prime-cutoff threshold comparison (`pomeranceScaleX_cutoff_obstruction`)**:
   On Pomerance's scale $x = \bigl(M \prod_{q \in \mathcal{Q}_0(M, y)} q\bigr)^{1 / B}$ with
   $B \in (5/17, 5/12)$ and any pruned product $L = \prod_{q \in \mathcal{Q}} q$ with
   $|\mathcal{Q}_0 \setminus \mathcal{Q}| \le D$, the cutoff $d x^{1 - B}$ (`main.tex`, line 192)
   lies strictly below the Alford–Granville–Pomerance threshold $ML x^{1 - B}$ for every
   $d \mid L$, and at $d = 1$ no rescaled pair $(x', B')$ with $B' \in (0, 5/12)$ and
   $ML \le (x')^{B'}$ satisfies $1 \cdot x^{1 - B} \ge ML (x')^{1 - B'}$.
2. **Unconditional Brun–Titchmarsh bad-primes bound**
   (`card_gluedQRPrimes_filter_dvd_sub_one_div_le`):
   For squarefree odd $L$ coprime to $M$, $d \mid L$, and prime $q \mid L$, the count of primes
   $p \in \mathrm{gluedQRPrimes}(M, d, L, a, z)$ satisfying $q \mid (p - 1) / d$ is at most
   $$36 \, \frac{z \, 2^{\omega(d)}}{2^{\omega(L)} q \, \varphi(Md) \log(z / (M q L))},$$
   handling both $q \mid d$ (via CRT lifting to modulus $M q L = M(d/q)(L/d) \cdot q^2$ so the
   glued quadratic-residue modulus remains squarefree) and $q \nmid d$ (directly modulo $ML$).

## Main declarations

* `Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_obstruction`
* `Papers.arxiv_2101_09906.card_gluedQRPrimes_filter_dvd_sub_one_div_le`

## Source correspondence

`main.tex` (`arXiv:2101.09906v1`, Section 2):
* Lines 166–207 (Equation (3) and cutoff comparison):
  `Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_obstruction`.
* Lines 215–224 (Brun–Titchmarsh bound for $q \mid (p - 1) / d$):
  `Papers.arxiv_2101_09906.card_gluedQRPrimes_filter_dvd_sub_one_div_le`.

## Formalization notes

See `README.md#formalization-notes` for the prime-cutoff threshold discrepancy at
`main.tex:188-206`, formalized concretely by
`Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_obstruction` under standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2101_09906

/-! ### 1. Concrete prime-cutoff threshold comparison on `pomeranceScaleX` -/

/-- Concrete prime-cutoff threshold comparison on Pomerance's actual scale
$x = \mathrm{pomeranceScaleX}$
and punctured product $L = \prod_{q \in \mathcal{Q}} q$ (`main.tex`, lines 166–207, proved under
standard Lean axioms): for every $M \ge 2$, $D \in \mathbb{N}$, and $B \in (5/17, 5/12)$, for all
sufficiently large $y$, every $\mathcal{Q} \subseteq \mathcal{Q}_0(M, y)$ removing at most $D$
primes satisfies $3 \le L$, $ML \le x^B$, $d x^{1 - B} < ML x^{1 - B}$ for every $d \mid L$, and
at $d = 1$ fails $ML (x')^{1 - B'} \le x^{1 - B}$ for every $B' \in (0, 5/12)$ and $x' > 0$ with
$ML \le (x')^{B'}$. -/
theorem pomeranceScaleX_cutoff_obstruction {M : ℕ} (hM : 2 ≤ M) (D : ℕ) {B : ℝ}
    (hB : B ∈ Set.Ioo (5 / 17 : ℝ) (5 / 12)) :
    ∃ y₀ : ℝ, Real.exp 4 ≤ y₀ ∧ (∀ y : ℝ, y₀ ≤ y →
      let x := pomeranceScaleX M B y
      1 < x ∧
      ∀ calQ : Finset ℕ, calQ ⊆ shiftedPrimesQ0 M y →
        (shiftedPrimesQ0 M y \ calQ).card ≤ D →
        let L := ∏ q ∈ calQ, q
        3 ≤ L ∧ ((M * L : ℕ) : ℝ) ≤ x ^ B ∧
          (∀ d : ℕ, d ∣ L → (d : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x ^ (1 - B)) ∧
          (∀ {B' x' : ℝ}, B' ∈ Set.Ioo (0 : ℝ) (5 / 12) → 0 < x' →
            ((M * L : ℕ) : ℝ) ≤ x' ^ B' →
            (1 : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x' ^ (1 - B'))) := by
  rcases hB with ⟨hB_lo, hB_hi⟩
  have hB_pos : 0 < B := by linarith
  set B₀ : ℝ := (B + 5 / 12 * (1 - B)) / 2
  have hB₀_lt : B₀ < B := by simp only [B₀]; linarith
  set r : ℝ := B₀ / B
  have hr_pos : 0 < r := div_pos (by simp only [B₀]; linarith) hB_pos
  have hr_lt1 : r < 1 := (div_lt_one hB_pos).mpr hB₀_lt
  set ε : ℝ := (1 - r) / 4
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have hε_half : ε < 1 / 2 := by simp only [ε]; linarith
  obtain ⟨y₀, hy₀, hy_bd⟩ := exists_shiftedPrimesQ0_and_pruned_bounds hM D hε_pos hε_half
  refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
  rcases hy_bd y hy with ⟨_, ⟨_, hlog_Q0_hi⟩, _, hpruned⟩
  let x := pomeranceScaleX M B y
  have hx_pos : 0 < x := pomeranceScaleX_pos (by omega) B y
  have hQ0_le_xB : ((M * ∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ≤ x ^ B :=
    mul_prod_le_rpow_pomeranceScaleX (by omega) hB_pos Subset.rfl
  have hcard_Q0_diff : (shiftedPrimesQ0 M y).card - D ≤ (shiftedPrimesQ0 M y).card :=
    Nat.sub_le _ _
  have hL0 := hpruned (shiftedPrimesQ0 M y) Subset.rfl hcard_Q0_diff
  have hx_gt1 : 1 < x := by
    have hML0 : (6 : ℝ) ≤ ((M * ∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hM hL0.2.1
    have hxB_gt1 : 1 < x ^ B := by linarith
    by_contra hx_le1
    exact not_le_of_gt hxB_gt1 (Real.rpow_le_one hx_pos.le (not_lt.mp hx_le1) hB_pos.le)
  refine ⟨hx_gt1, fun calQ hcalQ hsdiff ↦ ?_⟩
  have hcard_sub : (shiftedPrimesQ0 M y).card - D ≤ calQ.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hcalQ
    omega
  obtain ⟨_, h3L, _, _, _, _, _, _, hlogL_lo, _⟩ := hpruned calQ hcalQ hcard_sub
  set L := ∏ q ∈ calQ, q
  have hML_le : ((M * L : ℕ) : ℝ) ≤ x ^ B :=
    mul_prod_le_rpow_pomeranceScaleX (by omega) hB_pos hcalQ
  have hB₀_log_le : x ^ B₀ ≤ (M * L : ℝ) := by
    set Φ : ℝ := ((auxModulus M).totient : ℝ)
    have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega))
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) (hy₀.trans hy)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
    have hlogM_mul : r * Real.log (M : ℝ) ≤ Real.log (M : ℝ) :=
      mul_le_of_le_one_left hlogM_nn hr_lt1.le
    have hr_coeff : r * (1 + ε) ≤ 1 - 2 * ε := by
      simp only [ε]; nlinarith [hr_pos, hr_lt1]
    have hS_nn : 0 ≤ y * (Real.log y) ^ 2 / Φ := by positivity
    have hmul_S : r * (((1 + ε) / Φ) * y * (Real.log y) ^ 2) ≤
        ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 := by
      have h1 : r * (((1 + ε) / Φ) * y * (Real.log y) ^ 2) =
          (r * (1 + ε)) * (y * (Real.log y) ^ 2 / Φ) := by ring
      have h2 : ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 =
          (1 - 2 * ε) * (y * (Real.log y) ^ 2 / Φ) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hr_coeff hS_nn
    have hlog_eq : B₀ * Real.log x =
        r * (Real.log (M : ℝ) + Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ)) := by
      rw [log_pomeranceScaleX (by omega) B y]
      simp only [r]
      field_simp [hB_pos.ne']
    have hlog_ML : Real.log ((M * L : ℕ) : ℝ) = Real.log (M : ℝ) + Real.log (L : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hlog_cmp : B₀ * Real.log x ≤ Real.log ((M * L : ℕ) : ℝ) := by
      rw [hlog_eq, hlog_ML]
      linarith [mul_le_mul_of_nonneg_left hlog_Q0_hi hr_pos.le]
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) B₀,
      ← Real.exp_log (show (0 : ℝ) < (M * L : ℝ) by positivity)]
    exact Real.exp_le_exp.mpr (by simpa [Nat.cast_mul] using hlog_cmp)
  refine ⟨h3L, hML_le, fun d hdL ↦ ?_, fun {B' x'} hB' hx' hML_up ↦ ?_⟩
  · exact (pomerance_cutoff_lt_agp_threshold hM (by omega) hdL B hx_pos).1
  · exact pomerance_d_eq_one_cutoff_lt_forall_agp_scale hM (by omega) ⟨hB_lo, hB_hi⟩
      hx_gt1 hB₀_log_le hB' hx' (by simpa [Nat.cast_mul] using hML_up)

/-! ### 2. Unconditional Brun–Titchmarsh bound on bad primes $q \mid (p - 1) / d$ -/

private lemma primeFactors_mul_coprime' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
      Disjoint a.primeFactors b.primeFactors := by
  refine ⟨?_, disjoint_left.mpr fun p hpa hpb ↦ (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
    (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))⟩
  ext p
  simp only [mem_union, Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, h, _⟩ ↦ (hp.dvd_mul.mp h).imp (⟨hp, ·, ha⟩) (⟨hp, ·, hb⟩),
    fun h ↦ h.elim (fun ⟨hp, hd, _⟩ ↦ ⟨hp, dvd_mul_of_dvd_left hd b, mul_ne_zero ha hb⟩)
      (fun ⟨hp, hd, _⟩ ↦ ⟨hp, dvd_mul_of_dvd_right hd a, mul_ne_zero ha hb⟩)⟩

private lemma coprime_of_modEq_coprime {p b m : ℕ} (hp : p ≡ b [MOD m]) (hb : b.Coprime m) :
    p.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec m p, show p % m = b % m from hp,
    ← Nat.gcd_rec m b, Nat.gcd_comm]
  exact hb

private lemma isSquare_zmod_of_modEq {c p q : ℕ} (hmod : c ≡ p [MOD q])
    (hsq : IsSquare (p : ZMod q)) : IsSquare (c : ZMod q) := by
  rwa [(ZMod.natCast_eq_natCast_iff c p q).mpr hmod]

private lemma card_gluedQRPrimes_filter_dvd_of_dvd {M d L a q : ℕ} (hM : 1 ≤ M)
    (haM : a.Coprime M) (hsqL : Squarefree L) (hoddL : Odd L) (hcopLM : L.Coprime M)
    (hdL : d ∣ L) (hqL : q ∈ L.primeFactors) (hqd : q ∣ d) {z : ℝ}
    (hz : ((M * q * L : ℕ) : ℝ) < z) :
    (((Nat.gluedQRPrimes M d L a z).filter fun p ↦ q ∣ (p - 1) / d).card : ℝ) ≤
      36 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * (q : ℝ) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
  set d₀ : ℕ := d / q
  set L' : ℕ := L / d
  have hqd_eq : q * d₀ = d := Nat.mul_div_cancel' hqd
  have hdL'_eq : d * L' = L := Nat.mul_div_cancel' hdL
  have hqd₀L' : q * (d₀ * L') = L := by rw [← mul_assoc, hqd_eq, hdL'_eq]
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqL
  have hsq_q_mul : Squarefree (q * (d₀ * L')) := hqd₀L' ▸ hsqL
  rcases Nat.squarefree_mul_iff.mp hsq_q_mul with ⟨hq_cop_d₀L', _, hsq_d₀L'⟩
  have hodd_d₀L' : Odd (d₀ * L') := hoddL.of_dvd_nat ⟨q, by rw [← hqd₀L', mul_comm]⟩
  have hcop_q_mul_M : (q * (d₀ * L')).Coprime M := hqd₀L' ▸ hcopLM
  rcases Nat.coprime_mul_iff_left.mp hcop_q_mul_M with ⟨hq_cop_M, hcop_d₀L'M⟩
  have hd₀L'_pos : 1 ≤ d₀ * L' := by rcases hodd_d₀L' with ⟨k, hk⟩; omega
  have hL'_pos : 1 ≤ L' := Nat.pos_of_dvd_of_pos (dvd_mul_left L' d₀) hd₀L'_pos
  have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_dvd_of_pos (dvd_mul_right d₀ L') hd₀L'_pos
  have hMd₀L'_pos : 0 < M * (d₀ * L') := Nat.mul_pos hM hd₀L'_pos
  have hcop_Md₀L'_q : (M * (d₀ * L')).Coprime q :=
    (hq_cop_M.symm).mul_left hq_cop_d₀L'.symm
  have hcop_Md₀L'_q2 : (M * (d₀ * L')).Coprime (q ^ 2) := hcop_Md₀L'_q.pow_right 2
  have hW_eq : (M * (d₀ * L')) * q ^ 2 = M * q * L := by
    calc (M * (d₀ * L')) * q ^ 2 = M * q * (q * (d₀ * L')) := by ring
      _ = M * q * L := by rw [hqd₀L']
  let liftRes : ℕ → ℕ := fun c₀ ↦ (Nat.chineseRemainder hcop_Md₀L'_q2 c₀ 1).val % (M * q * L)
  let R₀ := Nat.gluedQuadraticResidues M d₀ L' a
  let S := (Nat.gluedQRPrimes M d L a z).filter fun p ↦ q ∣ (p - 1) / d
  have hcov : S ⊆ R₀.biUnion fun c₀ ↦ Nat.primesMod (M * q * L) (liftRes c₀ : ℤ) z := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpG, hqdvd⟩
    rcases Nat.mem_gluedQRPrimes_iff.mp hpG with ⟨hp_pr, hp_z, hpM, hpd, hpL', hp_sq⟩
    have hd_dvd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hp_pr.one_le).mp hpd.symm
    have hp_d₀ : p ≡ 1 [MOD d₀] := hpd.of_dvd ⟨q, by rw [← hqd_eq, mul_comm]⟩
    have hp_q2 : p ≡ 1 [MOD q ^ 2] := by
      have h1 : d * q ∣ p - 1 := by
        rw [← Nat.mul_div_cancel' hd_dvd]
        exact Nat.mul_dvd_mul_left d hqdvd
      have h2 : q ^ 2 ∣ d * q := by
        refine ⟨d₀, ?_⟩
        rw [← hqd_eq]; ring
      exact ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr (h2.trans h1)).symm
    have hpc_M : p.Coprime M := coprime_of_modEq_coprime hpM haM
    have hpc_d₀ : p.Coprime d₀ := coprime_of_modEq_coprime hp_d₀ (Nat.coprime_one_left d₀)
    have hpc_Md₀L' : p.Coprime (M * (d₀ * L')) := hpc_M.mul_right (hpc_d₀.mul_right hpL')
    let c₀ := p % (M * (d₀ * L'))
    have hc₀_mod : c₀ ≡ p [MOD M * (d₀ * L')] := Nat.mod_modEq p (M * (d₀ * L'))
    have hc₀_R₀ : c₀ ∈ R₀ := by
      rw [Nat.mem_gluedQuadraticResidues_iff]
      refine ⟨Nat.mod_lt p hMd₀L'_pos, coprime_of_modEq_coprime hc₀_mod hpc_Md₀L',
        (hc₀_mod.of_dvd (dvd_mul_right M (d₀ * L'))).trans hpM,
        (hc₀_mod.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right d₀ L') M)).trans hp_d₀,
        fun r hr ↦ ?_⟩
      have hr_dvd_W : r ∣ M * (d₀ * L') :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) d₀) M
      have hr_dvd_L : r ∣ L := (Nat.dvd_of_mem_primeFactors hr).trans (hdL'_eq ▸ dvd_mul_left L' d)
      have hr_in_L : r ∈ L.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hr_dvd_L, hoddL.pos.ne'⟩
      exact isSquare_zmod_of_modEq (hc₀_mod.of_dvd hr_dvd_W) (hp_sq r hr_in_L)
    have hcr_W : liftRes c₀ ≡ c₀ [MOD M * (d₀ * L')] := by
      have h1 : liftRes c₀ ≡ (Nat.chineseRemainder hcop_Md₀L'_q2 c₀ 1).val [MOD M * (d₀ * L')] :=
        (Nat.mod_modEq _ (M * q * L)).of_dvd (hW_eq ▸ dvd_mul_right _ (q ^ 2))
      exact h1.trans (Nat.chineseRemainder hcop_Md₀L'_q2 c₀ 1).2.1
    have hcr_q2 : liftRes c₀ ≡ 1 [MOD q ^ 2] := by
      have h1 : liftRes c₀ ≡ (Nat.chineseRemainder hcop_Md₀L'_q2 c₀ 1).val [MOD q ^ 2] :=
        (Nat.mod_modEq _ (M * q * L)).of_dvd (hW_eq ▸ dvd_mul_left (q ^ 2) _)
      exact h1.trans (Nat.chineseRemainder hcop_Md₀L'_q2 c₀ 1).2.2
    have hp_lift_W : p ≡ liftRes c₀ [MOD M * (d₀ * L')] := hc₀_mod.symm.trans hcr_W.symm
    have hp_lift_q2 : p ≡ liftRes c₀ [MOD q ^ 2] := hp_q2.trans hcr_q2.symm
    have hp_lift : p ≡ liftRes c₀ [MOD M * q * L] := by
      rw [← hW_eq]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_Md₀L'_q2).mp ⟨hp_lift_W, hp_lift_q2⟩
    exact mem_biUnion.mpr ⟨c₀, hc₀_R₀,
      Nat.mem_primesMod_iff.mpr ⟨hp_pr, hp_z, Int.natCast_modEq_iff.mpr hp_lift⟩⟩
  have hMqL_pos : 1 ≤ M * q * L := Nat.mul_pos (Nat.mul_pos hM hq_pr.pos) hoddL.pos
  have hcard_le : (S.card : ℝ) ≤
      (R₀.card : ℝ) * (9 * (z / (((M * q * L).totient : ℝ) *
        Real.log (z / ((M * q * L : ℕ) : ℝ))))) := by
    have h1 : S.card ≤ ∑ c₀ ∈ R₀, (Nat.primesMod (M * q * L) (liftRes c₀ : ℤ) z).card :=
      (card_le_card hcov).trans card_biUnion_le
    have h2 : (S.card : ℝ) ≤
        ∑ c₀ ∈ R₀, ((Nat.primesMod (M * q * L) (liftRes c₀ : ℤ) z).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ((sum_le_sum (g := fun _ ↦ 9 * (z / (((M * q * L).totient : ℝ) *
        Real.log (z / ((M * q * L : ℕ) : ℝ))))) fun c₀ _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [Nat.card_primesMod_eq_primeCountingMod]
    exact Nat.primeCountingMod_le_nine_mul_div hMqL_pos (liftRes c₀ : ℤ) hz
  obtain ⟨hR₀_card, h2_dvd⟩ := Nat.card_gluedQuadraticResidues hM hsq_d₀L' hodd_d₀L' hcop_d₀L'M haM
  have hR₀_real : (R₀.card : ℝ) = (L'.totient : ℝ) / (2 : ℝ) ^ L'.primeFactors.card := by
    obtain ⟨m, hm⟩ := h2_dvd
    have hm_eq : R₀.card = m := by
      rw [hR₀_card, hm, Nat.mul_div_cancel_left m (by positivity)]
    rw [hm_eq, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [pow_ne_zero L'.primeFactors.card (two_ne_zero' ℝ)]
  have hcop_d₀_L' : d₀.Coprime L' := (Nat.squarefree_mul_iff.mp hsq_d₀L').1
  have hcop_q_d₀ : q.Coprime d₀ := hq_cop_d₀L'.coprime_dvd_right (dvd_mul_right d₀ L')
  have hcop_M_L' : M.Coprime L' := (Nat.coprime_mul_iff_left.mp hcop_d₀L'M).2.symm
  have hcop_Md₀_L' : (M * d₀).Coprime L' := hcop_M_L'.mul_left hcop_d₀_L'
  have hcop_Md₀_q : (M * d₀).Coprime q := (hq_cop_M.symm).mul_left hcop_q_d₀.symm
  have htot_Md : (M * d).totient = (M * d₀).totient * (q - 1) := by
    rw [show M * d = (M * d₀) * q by rw [← hqd_eq]; ring, Nat.totient_mul hcop_Md₀_q,
      Nat.totient_prime hq_pr]
  have htot_MqL : (M * q * L).totient = q * (M * d).totient * L'.totient := by
    have hsplit : M * q * L = (M * (d₀ * L')) * q ^ 2 := hW_eq.symm
    rw [hsplit, Nat.totient_mul hcop_Md₀L'_q2, show M * (d₀ * L') = (M * d₀) * L' by ring,
      Nat.totient_mul hcop_Md₀_L', Nat.totient_prime_pow hq_pr (by norm_num : 0 < 2),
      pow_one, htot_Md]
    ring
  have hcop_d_L' : d.Coprime L' := (Nat.squarefree_mul_iff.mp (hdL'_eq ▸ hsqL)).1
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdL hoddL.pos
  have hpf_L : L.primeFactors.card = d.primeFactors.card + L'.primeFactors.card := by
    have hp := primeFactors_mul_coprime' (by omega) (by omega) hcop_d_L'
    rw [← hdL'_eq, hp.1, card_union_of_disjoint hp.2]
  have hlog_pos : 0 < Real.log (z / ((M * q * L : ℕ) : ℝ)) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast hMqL_pos)).mpr hz)
  have htot_Md_pos : (0 : ℝ) < (M * d).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hM hd_pos)
  have htot_L'_pos : (0 : ℝ) < L'.totient := by exact_mod_cast Nat.totient_pos.mpr hL'_pos
  have hq_posR : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
  have hz_pos : 0 < z := lt_trans (by positivity) hz
  have hsimp : (R₀.card : ℝ) * (9 * (z / (((M * q * L).totient : ℝ) *
      Real.log (z / ((M * q * L : ℕ) : ℝ))))) =
      9 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * (q : ℝ) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
    rw [hR₀_real, htot_MqL, hpf_L, pow_add]
    push_cast
    field_simp [htot_Md_pos.ne', htot_L'_pos.ne', hq_posR.ne', hlog_pos.ne',
      pow_ne_zero d.primeFactors.card (two_ne_zero' ℝ),
      pow_ne_zero L'.primeFactors.card (two_ne_zero' ℝ)]
  refine hcard_le.trans (hsimp ▸ ?_)
  gcongr
  norm_num

private lemma card_gluedQRPrimes_filter_dvd_of_not_dvd {M d L a q : ℕ} (hM : 1 ≤ M)
    (haM : a.Coprime M) (hsqL : Squarefree L) (hoddL : Odd L) (hcopLM : L.Coprime M)
    (hdL : d ∣ L) (hqL : q ∈ L.primeFactors) (hnqd : ¬ q ∣ d) {z : ℝ}
    (hz : ((M * q * L : ℕ) : ℝ) < z) :
    (((Nat.gluedQRPrimes M d L a z).filter fun p ↦ q ∣ (p - 1) / d).card : ℝ) ≤
      36 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * (q : ℝ) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
  set L' : ℕ := L / d
  have hdL'_eq : d * L' = L := Nat.mul_div_cancel' hdL
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqL
  have hqL' : q ∣ L' :=
    (hq_pr.dvd_mul.mp (hdL'_eq ▸ Nat.dvd_of_mem_primeFactors hqL)).resolve_left hnqd
  set L'' : ℕ := L' / q
  have hqL''_eq : q * L'' = L' := Nat.mul_div_cancel' hqL'
  have hqdL''_eq : (q * d) * L'' = L := by
    calc (q * d) * L'' = d * (q * L'') := by ring
      _ = L := by rw [hqL''_eq, hdL'_eq]
  have hsq_qdL'' : Squarefree ((q * d) * L'') := hqdL''_eq ▸ hsqL
  have hodd_qdL'' : Odd ((q * d) * L'') := hqdL''_eq ▸ hoddL
  have hcop_qdL''M : ((q * d) * L'').Coprime M := hqdL''_eq ▸ hcopLM
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdL hoddL.pos
  have hL'_pos : 1 ≤ L' := Nat.pos_of_dvd_of_pos (dvd_mul_left L' d) (hdL'_eq ▸ hoddL.pos)
  have hL''_pos : 1 ≤ L'' := Nat.pos_of_dvd_of_pos (dvd_mul_left L'' q) (hqL''_eq ▸ hL'_pos)
  have hML_pos : 0 < M * L := Nat.mul_pos hM hoddL.pos
  let R₁ := Nat.gluedQuadraticResidues M (q * d) L'' a
  let S := (Nat.gluedQRPrimes M d L a z).filter fun p ↦ q ∣ (p - 1) / d
  have hcov : S ⊆ R₁.biUnion fun c₁ ↦ Nat.primesMod (M * L) (c₁ : ℤ) z := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpG, hqdvd⟩
    rcases Nat.mem_gluedQRPrimes_iff.mp hpG with ⟨hp_pr, hp_z, hpM, hpd, hpL', hp_sq⟩
    have hd_dvd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hp_pr.one_le).mp hpd.symm
    have hp_qd : p ≡ 1 [MOD q * d] := by
      have h1 : d * q ∣ p - 1 := by
        rw [← Nat.mul_div_cancel' hd_dvd]
        exact Nat.mul_dvd_mul_left d hqdvd
      rw [mul_comm] at h1
      exact ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr h1).symm
    have hpc_M : p.Coprime M := coprime_of_modEq_coprime hpM haM
    have hpc_qd : p.Coprime (q * d) := coprime_of_modEq_coprime hp_qd (Nat.coprime_one_left _)
    have hpc_L'' : p.Coprime L'' :=
      hpL'.coprime_dvd_right ⟨q, by change L' = L'' * q; rw [← hqL''_eq, mul_comm]⟩
    have hpc_ML : p.Coprime (M * L) := hqdL''_eq ▸ (hpc_M.mul_right (hpc_qd.mul_right hpc_L''))
    let c₁ := p % (M * L)
    have hc₁_mod : c₁ ≡ p [MOD M * L] := Nat.mod_modEq p (M * L)
    have hc₁_mod' : c₁ ≡ p [MOD M * ((q * d) * L'')] := hqdL''_eq ▸ hc₁_mod
    have hc₁_R₁ : c₁ ∈ R₁ := by
      rw [Nat.mem_gluedQuadraticResidues_iff]
      refine ⟨hqdL''_eq ▸ Nat.mod_lt p hML_pos,
        coprime_of_modEq_coprime hc₁_mod' (hqdL''_eq ▸ hpc_ML),
        (hc₁_mod'.of_dvd (dvd_mul_right M _)).trans hpM,
        (hc₁_mod'.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right (q * d) L'') M)).trans hp_qd,
        fun r hr ↦ ?_⟩
      have hr_dvd_L : r ∣ L :=
        (Nat.dvd_of_mem_primeFactors hr).trans ⟨q * d, by rw [← hqdL''_eq, mul_comm]⟩
      have hr_dvd_ML : r ∣ M * L := dvd_mul_of_dvd_right hr_dvd_L M
      have hr_in_L : r ∈ L.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hr_dvd_L, hoddL.pos.ne'⟩
      exact isSquare_zmod_of_modEq (hc₁_mod.of_dvd hr_dvd_ML) (hp_sq r hr_in_L)
    exact mem_biUnion.mpr ⟨c₁, hc₁_R₁,
      Nat.mem_primesMod_iff.mpr ⟨hp_pr, hp_z, Int.natCast_modEq_iff.mpr hc₁_mod.symm⟩⟩
  have hML_lt_MqL : M * L ≤ M * q * L := by
    calc M * L = M * 1 * L := by ring
      _ ≤ M * q * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left M hq_pr.one_le)
  have hz_ML : ((M * L : ℕ) : ℝ) < z :=
    lt_of_le_of_lt (by exact_mod_cast hML_lt_MqL) hz
  have hcard_le : (S.card : ℝ) ≤
      (R₁.card : ℝ) * (9 * (z / (((M * L).totient : ℝ) *
        Real.log (z / ((M * L : ℕ) : ℝ))))) := by
    have h1 : S.card ≤ ∑ c₁ ∈ R₁, (Nat.primesMod (M * L) (c₁ : ℤ) z).card :=
      (card_le_card hcov).trans card_biUnion_le
    have h2 : (S.card : ℝ) ≤
        ∑ c₁ ∈ R₁, ((Nat.primesMod (M * L) (c₁ : ℤ) z).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ((sum_le_sum (g := fun _ ↦ 9 * (z / (((M * L).totient : ℝ) *
        Real.log (z / ((M * L : ℕ) : ℝ))))) fun c₁ _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [Nat.card_primesMod_eq_primeCountingMod]
    exact Nat.primeCountingMod_le_nine_mul_div hML_pos (c₁ : ℤ) hz_ML
  obtain ⟨hR₁_card, h2_dvd⟩ :=
    Nat.card_gluedQuadraticResidues hM hsq_qdL'' hodd_qdL'' hcop_qdL''M haM
  have hR₁_real : (R₁.card : ℝ) = (L''.totient : ℝ) / (2 : ℝ) ^ L''.primeFactors.card := by
    obtain ⟨m, hm⟩ := h2_dvd
    have hm_eq : R₁.card = m := by
      rw [hR₁_card, hm, Nat.mul_div_cancel_left m (by positivity)]
    rw [hm_eq, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [pow_ne_zero L''.primeFactors.card (two_ne_zero' ℝ)]
  rcases Nat.squarefree_mul_iff.mp hsq_qdL'' with ⟨hqd_cop_L'', _, _⟩
  have hcop_M_L' : M.Coprime L' :=
    (Nat.coprime_mul_iff_left.mp (hdL'_eq ▸ hcopLM)).2.symm
  have hcop_q_L'' : q.Coprime L'' := hqd_cop_L''.coprime_dvd_left (dvd_mul_right q d)
  have hcop_d_L' : d.Coprime L' := (Nat.squarefree_mul_iff.mp (hdL'_eq ▸ hsqL)).1
  have hcop_Md_qL'' : (M * d).Coprime L' := hcop_M_L'.mul_left hcop_d_L'
  have htot_ML : (M * L).totient = (M * d).totient * (q - 1) * L''.totient := by
    rw [show M * L = (M * d) * L' by rw [← hdL'_eq]; ring, Nat.totient_mul hcop_Md_qL'',
      ← hqL''_eq, Nat.totient_mul hcop_q_L'', Nat.totient_prime hq_pr]
    ring
  have hpf_L : L.primeFactors.card = d.primeFactors.card + 1 + L''.primeFactors.card := by
    have h1 := primeFactors_mul_coprime' (by omega) (by omega) hcop_d_L'
    have h2 := primeFactors_mul_coprime' hq_pr.ne_zero (by omega) hcop_q_L''
    rw [← hdL'_eq, h1.1, card_union_of_disjoint h1.2, ← hqL''_eq, h2.1,
      card_union_of_disjoint h2.2, Nat.Prime.primeFactors hq_pr, card_singleton]
    ring
  have hMqL_pos : 1 ≤ M * q * L := Nat.mul_pos (Nat.mul_pos hM hq_pr.pos) hoddL.pos
  have hlog_q_pos : 0 < Real.log (z / ((M * q * L : ℕ) : ℝ)) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast hMqL_pos)).mpr hz)
  have hz_pos : 0 < z := lt_trans (by positivity) hz
  have hlog_le : Real.log (z / ((M * q * L : ℕ) : ℝ)) ≤ Real.log (z / ((M * L : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_left hz_pos.le (by exact_mod_cast hML_pos)
      (by exact_mod_cast hML_lt_MqL)
  have hodd_q : Odd q := hoddL.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqL)
  have hq3 : 3 ≤ q := by
    rcases eq_or_lt_of_le hq_pr.two_le with rfl | hgt
    · exact absurd hodd_q (by decide)
    · omega
  have hq_sub_pos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hq_le_two : (q : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by
    have : q ≤ 2 * (q - 1) := by omega
    exact_mod_cast this
  have htot_Md_pos : (0 : ℝ) < (M * d).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hM hd_pos)
  have htot_L''_pos : (0 : ℝ) < L''.totient := by exact_mod_cast Nat.totient_pos.mpr hL''_pos
  have hq_posR : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
  have hstep : (R₁.card : ℝ) * (9 * (z / (((M * L).totient : ℝ) *
      Real.log (z / ((M * L : ℕ) : ℝ))))) ≤
      (R₁.card : ℝ) * (9 * (z / (((M * L).totient : ℝ) *
        Real.log (z / ((M * q * L : ℕ) : ℝ))))) := by
    gcongr
  refine hcard_le.trans (hstep.trans ?_)
  have halg : (R₁.card : ℝ) * (9 * (z / (((M * L).totient : ℝ) *
      Real.log (z / ((M * q * L : ℕ) : ℝ))))) =
      18 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * ((q - 1 : ℕ) : ℝ) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
    rw [hR₁_real, htot_ML, hpf_L, pow_add, pow_add, pow_one]
    push_cast
    field_simp [htot_Md_pos.ne', htot_L''_pos.ne', hq_sub_pos.ne', hlog_q_pos.ne',
      pow_ne_zero d.primeFactors.card (two_ne_zero' ℝ),
      pow_ne_zero L''.primeFactors.card (two_ne_zero' ℝ)]
    ring
  rw [halg]
  have halg2 : 36 * z * (2 : ℝ) ^ d.primeFactors.card /
      ((2 : ℝ) ^ L.primeFactors.card * (q : ℝ) * ((M * d).totient : ℝ) *
        Real.log (z / ((M * q * L : ℕ) : ℝ))) =
      18 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * ((q : ℝ) / 2) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
    field_simp [htot_Md_pos.ne', hq_posR.ne', hlog_q_pos.ne',
      pow_ne_zero L.primeFactors.card (two_ne_zero' ℝ)]
    ring
  rw [halg2]
  gcongr
  linarith

/-- Unconditional Brun–Titchmarsh upper bound on primes
$p \in \mathrm{gluedQRPrimes}(M, d, L, a, z)$ with $q \mid (p - 1) / d$ (`main.tex`, lines
215–224, proved under standard Lean axioms). Both cases $q \mid d$ (via CRT lifting to $M q L$)
and $q \nmid d$ (directly modulo $M L$) are covered. -/
theorem card_gluedQRPrimes_filter_dvd_sub_one_div_le {M d L a q : ℕ} (hM : 1 ≤ M)
    (haM : a.Coprime M) (hsqL : Squarefree L) (hoddL : Odd L) (hcopLM : L.Coprime M)
    (hdL : d ∣ L) (hqL : q ∈ L.primeFactors) {z : ℝ} (hz : ((M * q * L : ℕ) : ℝ) < z) :
    (((Nat.gluedQRPrimes M d L a z).filter fun p ↦ q ∣ (p - 1) / d).card : ℝ) ≤
      36 * z * (2 : ℝ) ^ d.primeFactors.card /
        ((2 : ℝ) ^ L.primeFactors.card * (q : ℝ) * ((M * d).totient : ℝ) *
          Real.log (z / ((M * q * L : ℕ) : ℝ))) := by
  by_cases hqd : q ∣ d
  · exact card_gluedQRPrimes_filter_dvd_of_dvd hM haM hsqL hoddL hcopLM hdL hqL hqd hz
  · exact card_gluedQRPrimes_filter_dvd_of_not_dvd hM haM hsqL hoddL hcopLM hdL hqL hqd hz

end Papers.arxiv_2101_09906

end
