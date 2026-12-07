module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Sowa, J. Fransson, "Solving the
   Bose-Hubbard model in new ways", arXiv:2106.09324 (v3), https://arxiv.org/abs/2106.09324,
   DOI: https://doi.org/10.22331/q-2022-06-02-728. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.OmegaSummatory
public import Papers.arxiv_2106_09324.BoseHubbardHamiltonian
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bose-Hubbard Matrix Entries, $k = 1$ Toeplitz Form, and Row Sparsity

This module formalizes the coordinate hopping table, matrix entries, $k = 1$ tridiagonal Toeplitz
restriction, row-sparsity bounds, counterexamples, and $O(N \log \log N)$ asymptotics of the
number-theoretic Bose-Hubbard Hamiltonian from Subsections 2.2–2.3 of A. P. Sowa and J. Fransson,
*Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under standard Lean axioms.

## Main declarations

* `hopCore_apply_one` .. `hopCore_apply_eight`: explicit hopping action for $m = 1, \dots, 8$.
* `bhEntry`, `bhEntry_def`, `inner_coreToHilbert_bhCore_single`, `ofReal_bhEntry`, `bhEntry_eq`,
  `bhEntry_symm`, `bhEntry_diag`, `bhEntry_one_left`, `bhEntry_one_right`, `bhEntry_nthPrime`:
  real Hamiltonian matrix entries, symmetry, diagonal formula, vacuum row/column vanishing, and
  $k = 1$ tridiagonal Toeplitz entries (`Toep`).
* `rowSupport`, `rowSupport_def`, `mem_rowSupport_iff`, `rowSupport_card_le`,
  `rowSupport_card_eq_of_ne_zero`, `rowSupport_card_ge_of_ne_zero`, `rowSupport_one_eq_empty`,
  `rowSupport_two_mu_zero`: row-support bounds and vacuum/zero-diagonal counterexamples.
* `bhTruncNNZ`, `bhTruncNNZ_def`, `bhTruncNNZ_le_sum_distinctOmega`, `isBigO_bhTruncNNZ_bound`,
  `isBigO_bhTruncNNZ`: nonzero count in $\mathcal{H}|_{F_N}$ and $O(N \log \log N)$ asymptotics.

## Source correspondence

Subsection 2.2 (`Toep`, lines 176–185) and Subsection 2.3 (`diag_BH`, `hopping`, lines 223–240)
of `Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`).

## Formalization Notes

Line 240 claims unconditionally that row $m$ has between $\omega(m) + 1$ and $2\omega(m) + 1$
nonzero entries. The upper bound holds unconditionally (`rowSupport_card_le`), whereas
$\omega(m) + 1$ fails at $m = 1$ (`rowSupport_one_eq_empty`, $0$ entries) and at $m = 2, \mu = 0$
(`rowSupport_two_mu_zero`, $1$ entry for $t \ne 0$); it holds for $m \ge 2$, $t \ne 0$, and
$H_{m,m} \ne 0$ (`rowSupport_card_ge_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2106_09324

open scoped BigOperators InnerProductSpace Asymptotics

/-! ### Explicit Hopping Table for $m = 1, \dots, 8$ -/

private lemma pnat_mul_left_cancel' {a b c : ℕ+} (h : a * b = a * c) : b = c :=
  PNat.coe_injective (Nat.eq_of_mul_eq_mul_left a.pos (congr_arg PNat.val h))

private lemma nthPrime_eq_of_count {n : ℕ+} {p : ℕ} (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = (n : ℕ) - 1) : (nthPrime n : ℕ) = p := by
  rw [nthPrime_coe_def, ← hc, Nat.nth_count hp]

private lemma nthPrime_three_eq : (nthPrime 3 : ℕ) = 5 :=
  nthPrime_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma nthPrime_four_eq : (nthPrime 4 : ℕ) = 7 :=
  nthPrime_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma nthPrime_five_eq : (nthPrime 5 : ℕ) = 11 :=
  nthPrime_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma pnat_div_eq {m : ℕ+} {p q : Nat.Primes} (h : (p : ℕ) ∣ (m : ℕ)) (r : ℕ+)
    (hr : (r : ℕ) = (m : ℕ) / (p : ℕ) * (q : ℕ)) :
    divPrime m p h * (q : ℕ+) = r := by
  apply PNat.coe_injective
  have hdv : ((divPrime m p h : ℕ+) : ℕ) = (m : ℕ) / (p : ℕ) := by
    have hm := congr_arg PNat.val (divPrime_mul h)
    rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hm
    rw [← hm, Nat.mul_div_cancel _ p.prop.pos]
  rw [PNat.mul_coe, hdv, Nat.Primes.coe_pnat_nat, hr]

private lemma hopCore_apply_nthPrime_succ (k : ℕ+) (f : ArithmeticCore) :
    hopCore f (nthPrime (k + 1) : ℕ+) = f (nthPrime k : ℕ+) + f (nthPrime (k + 2) : ℕ+) := by
  rw [hopCore_apply_sum_Icc, Finset.sum_add_distrib, add_comm]
  have hd := (nthPrime_dvd_iff_eq (i := k + 1) (n := k + 1)).mpr rfl
  congr 1
  · rw [Finset.sum_eq_single k (fun n _ hnk ↦ dite_eq_right fun h ↦ hnk <| by
        have hv := congr_arg PNat.val ((nthPrime_dvd_iff_eq (i := k + 1) (n := n + 1)).mp h)
        change (n : ℕ) + 1 = (k : ℕ) + 1 at hv; exact PNat.coe_injective (by omega))
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨k.pos, succPrime_le k⟩))),
      dite_eq_left hd, divPrime_prime_self hd, one_mul, primeMult_prime_self,
      primeMult_prime_of_ne (nthPrime_ne_succ k)]; simp
  · rw [Finset.sum_eq_single (k + 1) (fun n _ hnk ↦ dite_eq_right fun h ↦ hnk
        ((nthPrime_dvd_iff_eq (i := k + 1) (n := n)).mp h))
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨(k + 1).pos, pnat_le_nthPrime (k + 1)⟩))),
      dite_eq_left hd, divPrime_prime_self hd, one_mul, primeMult_prime_self,
      primeMult_prime_of_ne (nthPrime_ne_succ (k + 1)).symm]
    simp [show k + 1 + 1 = k + 2 from rfl]

private lemma hopCore_apply_two_pow {k : ℕ} (hk : 1 ≤ k) (f : ArithmeticCore) :
    hopCore f ((2 : ℕ+) ^ k) = (Real.sqrt k : ℂ) * f ((2 : ℕ+) ^ (k - 1) * 3) := by
  rw [hopCore_apply_sum_Icc, Finset.sum_add_distrib, add_comm]
  have h2pow : (((2 : ℕ+) ^ k : ℕ+) : ℕ) = 2 ^ k := by simp
  have hdvd_1 : (nthPrime 1 : ℕ) ∣ (((2 : ℕ+) ^ k : ℕ+) : ℕ) := by
    rw [nthPrime_one, h2pow]; exact dvd_pow_self 2 (by omega)
  have hdvd_succ : ∀ n : ℕ+, ¬ (nthPrime (n + 1) : ℕ) ∣ (((2 : ℕ+) ^ k : ℕ+) : ℕ) := by
    intro n hd; rw [h2pow] at hd
    have hp2 : (nthPrime (n + 1) : ℕ) = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (nthPrime (n + 1)).prop hd)).resolve_left
          (nthPrime (n + 1)).prop.ne_one
    have hlt : 2 < (nthPrime (n + 1) : ℕ) := by
      rw [← nthPrime_one]
      exact nthPrime_strictMono (by exact_mod_cast (by have := n.pos; omega : 1 < (n + 1 : ℕ)))
    omega
  rw [Finset.sum_eq_zero (fun n _ ↦ dite_eq_right (hdvd_succ n)), zero_add,
    Finset.sum_eq_single 1 (fun n _ hn1 ↦ dite_eq_right fun hd ↦ by
      have : 2 ≤ (n : ℕ) := by
        have : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.coe_injective h); have := n.pos; omega
      let n' : ℕ+ := ⟨(n : ℕ) - 1, by omega⟩
      have hne : n = n' + 1 := PNat.coe_injective (by change (n : ℕ) = (n : ℕ) - 1 + 1; omega)
      exact hdvd_succ n' (hne ▸ hd))
    (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, ((2 : ℕ+) ^ k).pos⟩) h)]
  have hpm1 : primeMult (nthPrime 1) ((2 : ℕ+) ^ k) = k := by
    rw [primeMult_def, nthPrime_one, h2pow, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  have hpm2 : primeMult (nthPrime 2) ((2 : ℕ+) ^ k) = 0 :=
    primeMult_eq_zero_of_not_dvd (hdvd_succ 1)
  have hdiv : divPrime ((2 : ℕ+) ^ k) (nthPrime 1) hdvd_1 * (nthPrime 2 : ℕ+) =
      (2 : ℕ+) ^ (k - 1) * 3 := by
    refine pnat_div_eq hdvd_1 ((2 : ℕ+) ^ (k - 1) * 3) ?_
    rw [nthPrime_one, nthPrime_two, h2pow,
      show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      Nat.mul_div_right _ (by positivity)]; simp [PNat.mul_coe]
  rw [dite_eq_left hdvd_1, show (1 + 1 : ℕ+) = 2 from rfl, hpm1, hpm2, hdiv]; norm_num

/-- Explicit hopping action at $m = 1$:
$\langle \delta_1 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = 0$. -/
theorem hopCore_apply_one (f : ArithmeticCore) : hopCore f 1 = 0 := by
  rw [hopCore_apply_sum_Icc, Finset.Icc_self, Finset.sum_singleton]
  have h1 : ¬ (nthPrime 1 : ℕ) ∣ ((1 : ℕ+) : ℕ) := by rw [nthPrime_one]; decide
  have h2 : ¬ (nthPrime (1 + 1) : ℕ) ∣ ((1 : ℕ+) : ℕ) := by
    rw [show (1 + 1 : ℕ+) = 2 from rfl, nthPrime_two]; decide
  split_ifs; ring

/-- Explicit hopping action at $m = 2$:
$\langle \delta_2 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = f(3)$. -/
theorem hopCore_apply_two (f : ArithmeticCore) : hopCore f 2 = f 3 := by
  simpa using hopCore_apply_two_pow (k := 1) le_rfl f

/-- Explicit hopping action at $m = 3$:
$\langle \delta_3 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = f(2) + f(5)$. -/
theorem hopCore_apply_three (f : ArithmeticCore) : hopCore f 3 = f 2 + f 5 := by
  have h := hopCore_apply_nthPrime_succ 1 f
  rwa [show (nthPrime 1 : ℕ+) = 2 from PNat.coe_injective nthPrime_one,
    show (nthPrime (1 + 1) : ℕ+) = 3 from PNat.coe_injective nthPrime_two,
    show (nthPrime (1 + 2) : ℕ+) = 5 from PNat.coe_injective nthPrime_three_eq] at h

/-- Explicit hopping action at $m = 4$:
$\langle \delta_4 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = \sqrt{2}\, f(6)$. -/
theorem hopCore_apply_four (f : ArithmeticCore) :
    hopCore f 4 = (Real.sqrt 2 : ℂ) * f 6 := by
  have h := hopCore_apply_two_pow (k := 2) (by decide) f
  rwa [show (2 : ℕ+) ^ 2 = 4 from rfl, show (2 : ℕ+) ^ (2 - 1) * 3 = 6 from rfl] at h

/-- Explicit hopping action at $m = 5$:
$\langle \delta_5 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = f(3) + f(7)$. -/
theorem hopCore_apply_five (f : ArithmeticCore) : hopCore f 5 = f 3 + f 7 := by
  have h := hopCore_apply_nthPrime_succ 2 f
  rwa [show (nthPrime 2 : ℕ+) = 3 from PNat.coe_injective nthPrime_two,
    show (nthPrime (2 + 1) : ℕ+) = 5 from PNat.coe_injective nthPrime_three_eq,
    show (nthPrime (2 + 2) : ℕ+) = 7 from PNat.coe_injective nthPrime_four_eq] at h

private lemma not_dvd_six_of_three_le {n : ℕ+} (hn : 3 ≤ (n : ℕ)) :
    ¬ (nthPrime n : ℕ) ∣ ((6 : ℕ+) : ℕ) := fun h ↦ by
  have h5 : 5 ≤ (nthPrime n : ℕ) := by
    rw [← nthPrime_three_eq]
    rcases eq_or_lt_of_le hn with heq | hlt
    · rw [show n = 3 from PNat.coe_injective heq.symm]
    · exact (nthPrime_strictMono (by exact_mod_cast hlt : (3 : ℕ+) < n)).le
  have hmul : (nthPrime n : ℕ) ∣ 2 * 3 := h
  rcases (nthPrime n).prop.dvd_mul.mp hmul with h2 | h3
  · have := Nat.le_of_dvd (by decide) h2; omega
  · have := Nat.le_of_dvd (by decide) h3; omega

/-- Explicit hopping action at $m = 6$:
$\langle \delta_6 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = \sqrt{2}\,(f(4) + f(9)) + f(10)$. -/
theorem hopCore_apply_six (f : ArithmeticCore) :
    hopCore f 6 = (Real.sqrt 2 : ℂ) * (f 4 + f 9) + f 10 := by
  rw [hopCore_apply_sum_Icc]
  have hsub : ({1, 2} : Finset ℕ+) ⊆ Finset.Icc 1 6 := by
    intro n hn; rcases Finset.mem_insert.mp hn with rfl | hn2
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩
    · rw [Finset.mem_singleton.mp hn2]; exact Finset.mem_Icc.mpr ⟨by decide, by decide⟩
  rw [← Finset.sum_subset hsub fun n _ hn ↦ ?_, Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2)]
  swap
  · have hv1 : (n : ℕ) ≠ 1 :=
      fun h ↦ hn (by simp [PNat.coe_injective (show (n : ℕ) = ((1 : ℕ+) : ℕ) from h)])
    have hv2 : (n : ℕ) ≠ 2 :=
      fun h ↦ hn (by simp [PNat.coe_injective (show (n : ℕ) = ((2 : ℕ+) : ℕ) from h)])
    have hn3 : 3 ≤ (n : ℕ) := by have := n.pos; omega
    have hnd1 := not_dvd_six_of_three_le hn3
    have hnd2 := not_dvd_six_of_three_le (show 3 ≤ ((n + 1 : ℕ+) : ℕ) by
      change 3 ≤ (n : ℕ) + 1; omega)
    split_ifs; ring
  have hd2 : (nthPrime 1 : ℕ) ∣ ((6 : ℕ+) : ℕ) := by rw [nthPrime_one]; decide
  have hd3 : (nthPrime 2 : ℕ) ∣ ((6 : ℕ+) : ℕ) := by rw [nthPrime_two]; decide
  have hnd5 : ¬ (nthPrime 3 : ℕ) ∣ ((6 : ℕ+) : ℕ) := by rw [nthPrime_three_eq]; decide
  have h6 : (6 : ℕ+) = (nthPrime 1 : ℕ+) * (nthPrime 2 : ℕ+) := PNat.coe_injective <| by
    rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat, Nat.Primes.coe_pnat_nat,
      nthPrime_one, nthPrime_two]; rfl
  have hne12 : nthPrime 1 ≠ nthPrime 2 := nthPrime_ne_succ 1
  have hp1 : primeMult (nthPrime 1) 6 = 1 := by
    rw [h6, primeMult_mul, primeMult_prime_self, primeMult_prime_of_ne hne12]
  have hp2 : primeMult (nthPrime 2) 6 = 1 := by
    rw [h6, primeMult_mul, primeMult_prime_of_ne hne12.symm, primeMult_prime_self]
  have hp3 : primeMult (nthPrime 3) 6 = 0 := primeMult_eq_zero_of_not_dvd hnd5
  rw [show (1 + 1 : ℕ+) = 2 from rfl, show (2 + 1 : ℕ+) = 3 from rfl]
  split_ifs
  rw [hp1, hp2, hp3,
    pnat_div_eq hd2 9 (by rw [nthPrime_one, nthPrime_two]; norm_num),
    pnat_div_eq hd3 4 (by rw [nthPrime_one, nthPrime_two]; norm_num),
    pnat_div_eq hd3 10 (by rw [nthPrime_two, nthPrime_three_eq]; norm_num)]
  norm_num; ring

/-- Explicit hopping action at $m = 7$:
$\langle \delta_7 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = f(5) + f(11)$. -/
theorem hopCore_apply_seven (f : ArithmeticCore) : hopCore f 7 = f 5 + f 11 := by
  have h := hopCore_apply_nthPrime_succ 3 f
  rwa [show (nthPrime 3 : ℕ+) = 5 from PNat.coe_injective nthPrime_three_eq,
    show (nthPrime (3 + 1) : ℕ+) = 7 from PNat.coe_injective nthPrime_four_eq,
    show (nthPrime (3 + 2) : ℕ+) = 11 from PNat.coe_injective nthPrime_five_eq] at h

/-- Explicit hopping action at $m = 8$:
$\langle \delta_8 \mid \mathcal{H}_{\mathrm{hop}} f \rangle = \sqrt{3}\, f(12)$. -/
theorem hopCore_apply_eight (f : ArithmeticCore) :
    hopCore f 8 = (Real.sqrt 3 : ℂ) * f 12 := by
  have h := hopCore_apply_two_pow (k := 3) (by decide) f
  rwa [show (2 : ℕ+) ^ 3 = 8 from rfl, show (2 : ℕ+) ^ (3 - 1) * 3 = 12 from rfl] at h

/-! ### Matrix Entries and $k = 1$ Toeplitz Structure -/

/-- The real matrix entry $\langle \delta_m \mid \mathcal{H} \delta_r \rangle$ of the Bose-Hubbard
Hamiltonian in the point-measure basis $\{\delta_n : n \in \mathbb{N}_+\}$. -/
noncomputable def bhEntry (U μ t : ℝ) (m r : ℕ+) : ℝ :=
  (⟪delta m, coreToHilbert (bhCore U μ t (Finsupp.single r 1))⟫_ℂ).re

theorem bhEntry_def (U μ t : ℝ) (m r : ℕ+) :
    bhEntry U μ t m r = (⟪delta m, coreToHilbert (bhCore U μ t (Finsupp.single r 1))⟫_ℂ).re := by
  rfl

private def shiftPNat (m : ℕ+) (p q : Nat.Primes) (h : (p : ℕ) ∣ (m : ℕ)) : ℕ+ :=
  divPrime m p h * (q : ℕ+)

private lemma primeMult_shiftPNat_self {m : ℕ+} {p q : Nat.Primes} (hpq : p ≠ q)
    (h : (p : ℕ) ∣ (m : ℕ)) : primeMult p (shiftPNat m p q h) + 1 = primeMult p m := by
  rw [shiftPNat, primeMult_mul, primeMult_prime_of_ne hpq, add_zero, primeMult_divPrime']

private lemma primeMult_shiftPNat_target {m : ℕ+} {p q : Nat.Primes} (hpq : p ≠ q)
    (h : (p : ℕ) ∣ (m : ℕ)) : primeMult q (shiftPNat m p q h) = primeMult q m + 1 := by
  rw [shiftPNat, primeMult_mul, primeMult_prime_self, primeMult_divPrime_of_ne' hpq h]

private lemma primeMult_shiftPNat_other {m : ℕ+} {p q s : Nat.Primes} (hsp : s ≠ p)
    (hsq : s ≠ q) (h : (p : ℕ) ∣ (m : ℕ)) :
    primeMult s (shiftPNat m p q h) = primeMult s m := by
  rw [shiftPNat, primeMult_mul, primeMult_prime_of_ne hsq, add_zero,
    primeMult_divPrime_of_ne' hsp.symm h]

private lemma shiftPNat_ne_self {m : ℕ+} {p q : Nat.Primes} (hpq : p ≠ q)
    (h : (p : ℕ) ∣ (m : ℕ)) : shiftPNat m p q h ≠ m := fun heq ↦ by
  have h1 := primeMult_shiftPNat_self hpq h; rw [heq] at h1; omega

private lemma shiftPNat_eq_iff {m : ℕ+} {p q p' q' : Nat.Primes} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (h : (p : ℕ) ∣ (m : ℕ)) (h' : (p' : ℕ) ∣ (m : ℕ))
    (heq : shiftPNat m p q h = shiftPNat m p' q' h') : p = p' ∧ q = q' := by
  have hp : p = p' := by
    by_contra hne
    have hlt := primeMult_shiftPNat_self hpq h
    have hge : primeMult p m ≤ primeMult p (shiftPNat m p' q' h') := by
      by_cases hq' : p = q'
      · subst hq'; rw [primeMult_shiftPNat_target hpq' h']; omega
      · rw [primeMult_shiftPNat_other hne hq' h']
    rw [heq] at hlt; omega
  subst hp
  have hmul : divPrime m p h * (q : ℕ+) = divPrime m p h * (q' : ℕ+) := heq
  exact ⟨rfl, Nat.Primes.coe_nat_injective (congr_arg PNat.val (pnat_mul_left_cancel' hmul))⟩

private noncomputable def dirBonds (p : ℕ+ → Nat.Primes) (m : ℕ+) : Finset ℕ+ :=
  (Finset.Icc 1 m).filter fun n ↦ (p n : ℕ) ∣ (m : ℕ)

private lemma dirBonds_dvd (p : ℕ+ → Nat.Primes) {m n : ℕ+} (hn : n ∈ dirBonds p m) :
    (p n : ℕ) ∣ (m : ℕ) := (Finset.mem_filter.mp hn).2

private noncomputable def dirHopSum (p q : ℕ+ → Nat.Primes) (m r : ℕ+) : ℝ :=
  ∑ n ∈ dirBonds p m,
    if h : (p n : ℕ) ∣ (m : ℕ) then
      if shiftPNat m (p n) (q n) h = r then
        Real.sqrt ((primeMult (q n) m : ℝ) + 1) * Real.sqrt (primeMult (p n) m : ℝ)
      else 0
    else 0

private noncomputable def dirNeighbors (p q : ℕ+ → Nat.Primes) (m : ℕ+) : Finset ℕ+ :=
  (dirBonds p m).attach.image fun n ↦ shiftPNat m (p n.1) (q n.1) (dirBonds_dvd p n.2)

private lemma mem_dirNeighbors_iff {p q : ℕ+ → Nat.Primes} {m r : ℕ+} :
    r ∈ dirNeighbors p q m ↔
      ∃ n : ℕ+, ∃ hn : n ∈ dirBonds p m, shiftPNat m (p n) (q n) (dirBonds_dvd p hn) = r := by
  rw [dirNeighbors, Finset.mem_image]
  exact ⟨fun ⟨⟨n, hn⟩, _, h⟩ ↦ ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, Finset.mem_attach _ _, h⟩⟩

private lemma dirNeighbors_card {p q : ℕ+ → Nat.Primes} (hp_inj : Function.Injective p)
    (hpq : ∀ n : ℕ+, p n ≠ q n) (m : ℕ+) : (dirNeighbors p q m).card = (dirBonds p m).card := by
  rw [dirNeighbors, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · rintro ⟨a, _⟩ ⟨b, _⟩ hab
    exact Subtype.ext (hp_inj (shiftPNat_eq_iff (hpq a) (hpq b) _ _ hab).1)

private lemma m_notMem_dirNeighbors {p q : ℕ+ → Nat.Primes} (hpq : ∀ n : ℕ+, p n ≠ q n)
    (m : ℕ+) : m ∉ dirNeighbors p q m := by
  rw [mem_dirNeighbors_iff]; rintro ⟨n, hn, heq⟩
  exact shiftPNat_ne_self (hpq n) (dirBonds_dvd p hn) heq

private lemma dirHopSum_eq_zero_of_notMem {p q : ℕ+ → Nat.Primes} {m r : ℕ+}
    (hr : r ∉ dirNeighbors p q m) : dirHopSum p q m r = 0 :=
  Finset.sum_eq_zero fun n hn ↦ by
    split_ifs with hd hsr
    · exact absurd (mem_dirNeighbors_iff.mpr ⟨n, hn, hsr⟩) hr
    · rfl
    · rfl

private lemma dirHopSum_shiftPNat {p q : ℕ+ → Nat.Primes} (hp_inj : Function.Injective p)
    (hpq : ∀ n : ℕ+, p n ≠ q n) {m n : ℕ+} (hn : n ∈ dirBonds p m) :
    dirHopSum p q m (shiftPNat m (p n) (q n) (dirBonds_dvd p hn)) =
      Real.sqrt ((primeMult (q n) m : ℝ) + 1) * Real.sqrt (primeMult (p n) m : ℝ) := by
  have hd := dirBonds_dvd p hn
  rw [dirHopSum, Finset.sum_eq_single n (fun k _ hkn ↦ by
      split_ifs with hk hsr
      · exact absurd (hp_inj (shiftPNat_eq_iff (hpq k) (hpq n) hk hd hsr).1) hkn
      · rfl
      · rfl) (fun h ↦ absurd hn h)]
  rw [dite_eq_left hd, ite_eq_left rfl]

private lemma dirHopSum_ofReal_eq (p q : ℕ+ → Nat.Primes) (m r : ℕ+) :
    (dirHopSum p q m r : ℂ) =
      ∑ n ∈ Finset.Icc 1 m,
        if h : (p n : ℕ) ∣ (m : ℕ) then
          (Real.sqrt ((primeMult (q n) m : ℝ) + 1) : ℂ) *
            (Real.sqrt (primeMult (p n) m : ℝ) : ℂ) *
              (Finsupp.single r (1 : ℂ)) (shiftPNat m (p n) (q n) h)
        else 0 := by
  rw [dirHopSum, Complex.ofReal_sum, dirBonds, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hd hsr
  · simp only [hsr, Finsupp.single_eq_same, mul_one, Complex.ofReal_mul]
  · simp only [Finsupp.single_eq_of_ne hsr, mul_zero, Complex.ofReal_zero]
  · simp

private lemma hopCore_single_apply_eq (m r : ℕ+) :
    hopCore (Finsupp.single r 1) m =
      ((dirHopSum nthPrime (fun n ↦ nthPrime (n + 1)) m r +
        dirHopSum (fun n ↦ nthPrime (n + 1)) nthPrime m r : ℝ) : ℂ) := by
  rw [hopCore_apply_sum_Icc, Finset.sum_add_distrib, Complex.ofReal_add,
    dirHopSum_ofReal_eq nthPrime (fun n ↦ nthPrime (n + 1)) m r,
    dirHopSum_ofReal_eq (fun n ↦ nthPrime (n + 1)) nthPrime m r]; rfl

/-- The matrix entry $\langle \delta_m \mid \mathcal{H} \delta_r \rangle$ equals the coerced real
scalar `bhEntry U μ t m r`. -/
theorem inner_coreToHilbert_bhCore_single (U μ t : ℝ) (m r : ℕ+) :
    ⟪delta m, coreToHilbert (bhCore U μ t (Finsupp.single r 1))⟫_ℂ = (bhEntry U μ t m r : ℂ) := by
  rw [bhEntry_def]; apply Complex.ext
  · rfl
  · rw [inner_delta_left, coreToHilbert_apply, bhCore_apply, orderCore_apply,
      hopCore_single_apply_eq, Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.mul_im]
    by_cases hrm : r = m <;> simp [hrm]

/-- Coercion of `bhEntry U μ t m r` to `ℂ` agrees with the coordinate evaluation
`bhCore U μ t (Finsupp.single r 1) m`. -/
theorem ofReal_bhEntry (U μ t : ℝ) (m r : ℕ+) :
    (bhEntry U μ t m r : ℂ) = bhCore U μ t (Finsupp.single r 1) m := by
  rw [← inner_coreToHilbert_bhCore_single, inner_delta_left, coreToHilbert_apply]

/-- Decomposition of the real Bose-Hubbard matrix entry $H_{m,r}$ into its diagonal on-site and
chemical-potential term and real hopping amplitude. -/
theorem bhEntry_eq (U μ t : ℝ) (m r : ℕ+) :
    bhEntry U μ t m r =
      (if m = r then U / 2 * (sqOmega m : ℝ) - (U / 2 + μ) * (totalOmega m : ℝ) else 0) -
        t * (hopCore (Finsupp.single r 1) m).re := by
  have h := congr_arg Complex.re (ofReal_bhEntry U μ t m r)
  rw [Complex.ofReal_re, bhCore_apply, orderCore_apply, Complex.sub_re] at h
  rw [h, show ((t : ℂ) * hopCore (Finsupp.single r 1) m).re =
      t * (hopCore (Finsupp.single r 1) m).re by simp [Complex.mul_re]]
  congr 1; by_cases hmr : m = r <;> simp [hmr]

private lemma bhEntry_eq_dirHopSum (U μ t : ℝ) (m r : ℕ+) :
    bhEntry U μ t m r =
      (if m = r then U / 2 * (sqOmega m : ℝ) - (U / 2 + μ) * (totalOmega m : ℝ) else 0) -
        t * (dirHopSum nthPrime (fun n ↦ nthPrime (n + 1)) m r +
          dirHopSum (fun n ↦ nthPrime (n + 1)) nthPrime m r) := by
  rw [bhEntry_eq, hopCore_single_apply_eq, Complex.ofReal_re]

/-- Symmetry of the real Hamiltonian matrix: $H_{m,r} = H_{r,m}$. -/
theorem bhEntry_symm (U μ t : ℝ) (m r : ℕ+) : bhEntry U μ t m r = bhEntry U μ t r m := by
  apply Complex.ofReal_injective
  rw [← inner_coreToHilbert_bhCore_single, ← inner_coreToHilbert_bhCore_single,
    ← coreToHilbert_single_one m, ← coreToHilbert_single_one r,
    ← inner_coreToHilbert_bhCore U μ t (Finsupp.single m 1) (Finsupp.single r 1),
    ← inner_conj_symm, coreToHilbert_single_one, inner_coreToHilbert_bhCore_single,
    Complex.conj_ofReal]

/-- Diagonal matrix entry formula:
$H_{m,m} = \frac{U}{2} Q(m) - \left(\frac{U}{2} + \mu\right) \Omega(m)$. -/
theorem bhEntry_diag (U μ t : ℝ) (m : ℕ+) :
    bhEntry U μ t m m = U / 2 * (sqOmega m : ℝ) - (U / 2 + μ) * (totalOmega m : ℝ) := by
  rw [bhEntry_eq_dirHopSum, ite_eq_left rfl,
    dirHopSum_eq_zero_of_notMem (m_notMem_dirNeighbors nthPrime_ne_succ m),
    dirHopSum_eq_zero_of_notMem (m_notMem_dirNeighbors (fun n ↦ (nthPrime_ne_succ n).symm) m)]
  ring

/-- The first row of the Bose-Hubbard matrix vanishes identically: $H_{1,r} = 0$ for all $r$
(reflecting $\delta_1 \in \ker \mathcal{H}$). -/
theorem bhEntry_one_left (U μ t : ℝ) (r : ℕ+) : bhEntry U μ t 1 r = 0 := by
  rw [bhEntry_eq, hopCore_apply_one]; simp

/-- The first column of the Bose-Hubbard matrix vanishes identically: $H_{m,1} = 0$ for all $m$
(by symmetry from `bhEntry_one_left`). -/
theorem bhEntry_one_right (U μ t : ℝ) (m : ℕ+) : bhEntry U μ t m 1 = 0 := by
  rw [bhEntry_symm, bhEntry_one_left]

private lemma disjoint_dirNeighbors (m : ℕ+) :
    Disjoint (dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m)
      (dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m) := by
  rw [Finset.disjoint_left]; intro r hr hl
  rcases mem_dirNeighbors_iff.mp hr with ⟨a, _, rfl⟩
  rcases mem_dirNeighbors_iff.mp hl with ⟨b, _, hba⟩
  have heq := shiftPNat_eq_iff (nthPrime_ne_succ b).symm (nthPrime_ne_succ a) _ _ hba
  have := congr_arg PNat.val (nthPrime_inj heq.1)
  have := congr_arg PNat.val (nthPrime_inj heq.2)
  change (b : ℕ) + 1 = (a : ℕ) at *; change (b : ℕ) = (a : ℕ) + 1 at *; omega

private lemma bhEntry_of_mem_rightNeighbors (U μ t : ℝ) (m : ℕ+) {n : ℕ+}
    (hn : n ∈ dirBonds nthPrime m) :
    bhEntry U μ t m (shiftPNat m (nthPrime n) (nthPrime (n + 1)) (dirBonds_dvd nthPrime hn)) =
      -t * Real.sqrt ((primeMult (nthPrime (n + 1)) m : ℝ) + 1) *
        Real.sqrt (primeMult (nthPrime n) m : ℝ) := by
  have hnl := Finset.disjoint_left.mp (disjoint_dirNeighbors m)
    (mem_dirNeighbors_iff.mpr ⟨n, hn, rfl⟩)
  rw [bhEntry_eq_dirHopSum,
    ite_eq_right (shiftPNat_ne_self (nthPrime_ne_succ n) (dirBonds_dvd nthPrime hn)).symm,
    dirHopSum_shiftPNat nthPrime_inj nthPrime_ne_succ hn, dirHopSum_eq_zero_of_notMem hnl]
  ring

private lemma bhEntry_of_mem_leftNeighbors (U μ t : ℝ) (m : ℕ+) {n : ℕ+}
    (hn : n ∈ dirBonds (fun n ↦ nthPrime (n + 1)) m) :
    bhEntry U μ t m (shiftPNat m (nthPrime (n + 1)) (nthPrime n)
        (dirBonds_dvd (fun k ↦ nthPrime (k + 1)) hn)) =
      -t * Real.sqrt ((primeMult (nthPrime n) m : ℝ) + 1) *
        Real.sqrt (primeMult (nthPrime (n + 1)) m : ℝ) := by
  have hnr := Finset.disjoint_right.mp (disjoint_dirNeighbors m)
    (mem_dirNeighbors_iff.mpr ⟨n, hn, rfl⟩)
  rw [bhEntry_eq_dirHopSum,
    ite_eq_right (shiftPNat_ne_self (nthPrime_ne_succ n).symm
      (dirBonds_dvd (fun k ↦ nthPrime (k + 1)) hn)).symm,
    dirHopSum_eq_zero_of_notMem hnr,
    dirHopSum_shiftPNat (p := fun k ↦ nthPrime (k + 1)) (q := nthPrime)
      succPrime_inj (fun k ↦ (nthPrime_ne_succ k).symm) hn]
  ring

private lemma bhEntry_nthPrime_succ (U μ t : ℝ) (i : ℕ+) :
    bhEntry U μ t (nthPrime i) (nthPrime (i + 1)) = -t := by
  have hi_mem : i ∈ dirBonds nthPrime (nthPrime i : ℕ+) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨i.pos, pnat_le_nthPrime i⟩,
      (nthPrime_dvd_iff_eq (i := i) (n := i)).mpr rfl⟩
  have hsh : shiftPNat (nthPrime i : ℕ+) (nthPrime i) (nthPrime (i + 1))
      (dirBonds_dvd nthPrime hi_mem) = (nthPrime (i + 1) : ℕ+) := by
    rw [shiftPNat, divPrime_prime_self (dirBonds_dvd nthPrime hi_mem), one_mul]
  simpa [hsh, primeMult_prime_of_ne (nthPrime_ne_succ i).symm] using
    bhEntry_of_mem_rightNeighbors U μ t (nthPrime i : ℕ+) hi_mem

/-! ### Row Sparsity Bounds and $O(N \log \log N)$ Asymptotics -/

/-- The finite set of columns $r \in \mathbb{N}_+$ in row $m$ where the Bose-Hubbard matrix
entry $H_{m, r} = \langle \delta_m \mid \mathcal{H} \delta_r \rangle$ is nonzero. -/
noncomputable def rowSupport (U μ t : ℝ) (m : ℕ+) : Finset ℕ+ :=
  (bhCore U μ t (Finsupp.single m 1)).support

theorem rowSupport_def (U μ t : ℝ) (m : ℕ+) :
    rowSupport U μ t m = (bhCore U μ t (Finsupp.single m 1)).support := by rfl

@[simp]
theorem mem_rowSupport_iff (U μ t : ℝ) (m r : ℕ+) :
    r ∈ rowSupport U μ t m ↔ bhEntry U μ t m r ≠ 0 := by
  rw [rowSupport_def, Finsupp.mem_support_iff, bhEntry_symm U μ t m r, ← ofReal_bhEntry,
    ne_eq, ne_eq, Complex.ofReal_eq_zero]

private lemma rowSupport_subset_candidates (U μ t : ℝ) (m : ℕ+) :
    rowSupport U μ t m ⊆
      insert m (dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m ∪
        dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m) := by
  intro r hr; rw [mem_rowSupport_iff] at hr; by_contra hnot; apply hr
  have hmr : m ≠ r := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
  have hnr : r ∉ dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m :=
    fun h ↦ hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hnl : r ∉ dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m :=
    fun h ↦ hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  rw [bhEntry_eq_dirHopSum, ite_eq_right hmr, dirHopSum_eq_zero_of_notMem hnr,
    dirHopSum_eq_zero_of_notMem hnl, add_zero, mul_zero, sub_zero]

/-- $k = 1$ tridiagonal Toeplitz matrix entries (`Toep`):
for single-particle states $\delta_{p_i}, \delta_{p_j}$, $H_{p_i, p_j}$ equals $-\mu$ on the
diagonal, $-t$ on the super- and sub-diagonal $|i - j| = 1$, and $0$ otherwise. -/
theorem bhEntry_nthPrime (U μ t : ℝ) (i j : ℕ+) :
    bhEntry U μ t (nthPrime i) (nthPrime j) =
      if i = j then -μ
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -t
      else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, bhEntry_diag, totalOmega_prime]
    have hsq : sqOmega (nthPrime i : ℕ+) = 1 := by
      rw [sqOmega_def, Nat.Primes.coe_pnat_nat, (nthPrime i).prop.primeFactors]
      simp [Nat.Prime.factorization_self (nthPrime i).prop]
    rw [hsq]; ring
  · rw [ite_eq_right hij]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [ite_eq_left (Or.inl h1), show j = i + 1 from PNat.coe_injective h1.symm,
        bhEntry_nthPrime_succ]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [ite_eq_left (Or.inr h2), bhEntry_symm,
          show i = j + 1 from PNat.coe_injective h2.symm, bhEntry_nthPrime_succ]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
        by_contra hne
        rcases Finset.mem_insert.mp (rowSupport_subset_candidates U μ t (nthPrime i)
          ((mem_rowSupport_iff U μ t _ _).mpr hne)) with heq | hmem
        · exact hij (nthPrime_inj (Nat.Primes.coe_nat_injective (congr_arg PNat.val heq).symm))
        · rcases Finset.mem_union.mp hmem with hr | hl
          · rcases mem_dirNeighbors_iff.mp hr with ⟨n, hn, hsh⟩
            have hd := dirBonds_dvd nthPrime hn
            have hni : n = i := (nthPrime_dvd_iff_eq (i := i) (n := n)).mp hd
            subst hni; rw [shiftPNat, divPrime_prime_self hd, one_mul] at hsh
            exact h1 (congr_arg PNat.val
              (nthPrime_inj (Nat.Primes.coe_nat_injective (congr_arg PNat.val hsh))))
          · rcases mem_dirNeighbors_iff.mp hl with ⟨n, hn, hsh⟩
            have hd := dirBonds_dvd (fun k ↦ nthPrime (k + 1)) hn
            have hni : n + 1 = i := (nthPrime_dvd_iff_eq (i := i) (n := n + 1)).mp hd
            have hsh' : shiftPNat (nthPrime (n + 1) : ℕ+) (nthPrime (n + 1)) (nthPrime n)
                (hni ▸ hd) = (nthPrime j : ℕ+) := hni ▸ hsh
            rw [shiftPNat, divPrime_prime_self (hni ▸ hd), one_mul] at hsh'
            have hnj : n = j :=
              nthPrime_inj (Nat.Primes.coe_nat_injective (congr_arg PNat.val hsh'))
            exact h2 (by rw [← hnj]; exact congr_arg PNat.val hni)

private lemma rightBonds_card (m : ℕ+) : (dirBonds nthPrime m).card = distinctOmega m := by
  rw [distinctOmega_def, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  refine Finset.card_bij (fun n _ ↦ (nthPrime n : ℕ)) (fun n hn ↦ ?_)
    (fun a _ b _ hab ↦ nthPrime_inj (Nat.Primes.coe_nat_injective hab)) (fun q hq ↦ ?_)
  · exact Nat.mem_primeFactors.mpr ⟨(nthPrime n).prop, dirBonds_dvd nthPrime hn, m.ne_zero⟩
  · obtain ⟨n, hn⟩ := nthPrime_surjective ⟨q, Nat.prime_of_mem_primeFactors hq⟩
    have hn_val : (nthPrime n : ℕ) = q := congr_arg (fun p : Nat.Primes ↦ (p : ℕ)) hn
    have hd : q ∣ (m : ℕ) := Nat.dvd_of_mem_primeFactors hq
    refine ⟨n, ?_, hn_val⟩; rw [dirBonds, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨n.pos, (pnat_le_nthPrime n).trans (hn_val ▸ Nat.le_of_dvd m.pos hd)⟩, hn_val ▸ hd⟩

private lemma leftBonds_card (m : ℕ+) :
    (dirBonds (fun n ↦ nthPrime (n + 1)) m).card =
      if 2 ∣ (m : ℕ) then distinctOmega m - 1 else distinctOmega m := by
  have hbij : (dirBonds (fun n ↦ nthPrime (n + 1)) m).card =
      ((dirBonds nthPrime m).erase 1).card := by
    refine Finset.card_bij (fun n _ ↦ n + 1) (fun n hn ↦ ?_)
      (fun a _ b _ hab ↦ PNat.coe_injective (Nat.succ.inj (congr_arg PNat.val hab)))
      (fun k hk ↦ ?_)
    · rw [Finset.mem_erase, dirBonds, Finset.mem_filter, Finset.mem_Icc]
      have hd := dirBonds_dvd (fun k ↦ nthPrime (k + 1)) hn
      refine ⟨fun h ↦ by
        have := n.pos; have := congr_arg PNat.val h; change (n : ℕ) + 1 = 1 at this; omega,
        ⟨(n + 1).pos, (pnat_le_nthPrime (n + 1)).trans (Nat.le_of_dvd m.pos hd)⟩, hd⟩
    · rw [Finset.mem_erase, dirBonds, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk2 : 2 ≤ (k : ℕ) := by
        have := k.pos
        have : (k : ℕ) ≠ 1 :=
          fun h ↦ hk.1 (PNat.coe_injective (show (k : ℕ) = ((1 : ℕ+) : ℕ) from h))
        omega
      let n : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt hk2⟩
      have hnk : n + 1 = k := PNat.coe_injective (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
      refine ⟨n, ?_, hnk⟩; rw [dirBonds, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨n.pos, Nat.le_trans (Nat.sub_le _ _) hk.2.1.2⟩, hnk ▸ hk.2.2⟩
  rw [hbij]
  have h1_mem : 1 ∈ dirBonds nthPrime m ↔ 2 ∣ (m : ℕ) := by
    rw [dirBonds, Finset.mem_filter, Finset.mem_Icc, nthPrime_one]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨le_rfl, m.pos⟩, h⟩⟩
  by_cases h2 : 2 ∣ (m : ℕ)
  · rw [ite_eq_left h2, Finset.card_erase_of_mem (h1_mem.mpr h2), rightBonds_card]
  · rw [ite_eq_right h2, Finset.erase_eq_of_notMem (mt h1_mem.mp h2), rightBonds_card]

private lemma candidates_card (m : ℕ+) :
    (insert m (dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m ∪
        dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m)).card =
      if 2 ∣ (m : ℕ) then 2 * distinctOmega m else 2 * distinctOmega m + 1 := by
  have hm_nmem : m ∉ dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m ∪
      dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m := by
    simp [m_notMem_dirNeighbors nthPrime_ne_succ m,
      m_notMem_dirNeighbors (fun n ↦ (nthPrime_ne_succ n).symm) m]
  rw [Finset.card_insert_of_notMem hm_nmem,
    Finset.card_union_of_disjoint (disjoint_dirNeighbors m),
    dirNeighbors_card nthPrime_inj nthPrime_ne_succ m,
    dirNeighbors_card succPrime_inj (fun n ↦ (nthPrime_ne_succ n).symm) m,
    rightBonds_card, leftBonds_card]
  split_ifs with h2
  · have hpos : 1 ≤ distinctOmega m := distinctOmega_def m ▸
      Nat.succ_le_of_lt (ArithmeticFunction.cardDistinctFactors_pos.mpr (Nat.le_of_dvd m.pos h2))
    omega
  · omega

/-- Unconditional row sparsity upper bound:
the $m$-th row of the Bose-Hubbard matrix has at most $2\omega(m) + 1$ nonzero entries. -/
theorem rowSupport_card_le (U μ t : ℝ) (m : ℕ+) :
    (rowSupport U μ t m).card ≤ 2 * distinctOmega m + 1 :=
  (Finset.card_le_card (rowSupport_subset_candidates U μ t m)).trans <| by
    rw [candidates_card]; split_ifs <;> omega

private lemma hop_coeff_ne_zero {t : ℝ} (ht : t ≠ 0) {a b : ℕ} (hb : 0 < b) :
    -t * Real.sqrt ((a : ℝ) + 1) * Real.sqrt (b : ℝ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (Real.sqrt_pos.mpr (by positivity)).ne')
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne'

/-- Exact row sparsity count when $t \ne 0$ and the diagonal entry $H_{m,m} \ne 0$:
the $m$-th row contains $2\omega(m)$ nonzero entries if $2 \mid m$, and $2\omega(m) + 1$
nonzero entries otherwise. -/
theorem rowSupport_card_eq_of_ne_zero {U μ t : ℝ} {m : ℕ+} (ht : t ≠ 0)
    (hmm : bhEntry U μ t m m ≠ 0) :
    (rowSupport U μ t m).card =
      if 2 ∣ (m : ℕ) then 2 * distinctOmega m else 2 * distinctOmega m + 1 := by
  have heq : rowSupport U μ t m =
      insert m (dirNeighbors nthPrime (fun n ↦ nthPrime (n + 1)) m ∪
        dirNeighbors (fun n ↦ nthPrime (n + 1)) nthPrime m) := by
    refine le_antisymm (rowSupport_subset_candidates U μ t m) fun r hr ↦ ?_
    rw [mem_rowSupport_iff]
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hmm
    · rcases Finset.mem_union.mp hr' with hr1 | hr2
      · rcases mem_dirNeighbors_iff.mp hr1 with ⟨n, hn, rfl⟩
        rw [bhEntry_of_mem_rightNeighbors U μ t m hn]
        exact hop_coeff_ne_zero ht (primeMult_pos_of_dvd (dirBonds_dvd nthPrime hn))
      · rcases mem_dirNeighbors_iff.mp hr2 with ⟨n, hn, rfl⟩
        rw [bhEntry_of_mem_leftNeighbors U μ t m hn]
        exact hop_coeff_ne_zero ht
          (primeMult_pos_of_dvd (dirBonds_dvd (fun k ↦ nthPrime (k + 1)) hn))
  rw [heq, candidates_card]

/-- Exact lower bound $\omega(m) + 1 \le \lvert \mathrm{rowSupport}(m) \rvert$ under the sharp
hypotheses $m \ge 2$, $t \ne 0$, and $H_{m,m} \ne 0$. -/
theorem rowSupport_card_ge_of_ne_zero {U μ t : ℝ} {m : ℕ+} (hm : 2 ≤ (m : ℕ))
    (ht : t ≠ 0) (hmm : bhEntry U μ t m m ≠ 0) :
    distinctOmega m + 1 ≤ (rowSupport U μ t m).card := by
  rw [rowSupport_card_eq_of_ne_zero ht hmm]
  have hpos : 1 ≤ distinctOmega m := by
    rw [distinctOmega_def]
    exact Nat.succ_le_of_lt (ArithmeticFunction.cardDistinctFactors_pos.mpr hm)
  split_ifs <;> omega

/-- Counterexample at $m = 1$: the first row of the Bose-Hubbard matrix is identically zero,
so `(rowSupport U μ t 1).card = 0 < ω(1) + 1 = 1`. -/
theorem rowSupport_one_eq_empty (U μ t : ℝ) : rowSupport U μ t 1 = ∅ := by
  ext r; simp [bhEntry_one_left]

/-- Counterexample at $m = 2$ with $\mu = 0$: the diagonal entry $H_{2,2} = 0$, so for
$t \ne 0$ the second row has only one nonzero entry (`{3}`), giving `1 < ω(2) + 1 = 2`. -/
theorem rowSupport_two_mu_zero (U t : ℝ) (ht : t ≠ 0) : rowSupport U 0 t 2 = {3} := by
  ext r
  simp only [mem_rowSupport_iff, Finset.mem_singleton, bhEntry_eq, hopCore_apply_two]
  have htot : totalOmega 2 = 1 := totalOmega_prime ⟨2, Nat.prime_two⟩
  have hsq : sqOmega 2 = 1 := by
    rw [sqOmega_def, show ((2 : ℕ+) : ℕ) = 2 from rfl, Nat.Prime.primeFactors Nat.prime_two,
      Finset.sum_singleton]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  have hdiag : U / 2 * (sqOmega 2 : ℝ) - (U / 2 + 0) * (totalOmega 2 : ℝ) = 0 := by
    rw [htot, hsq]; norm_num
  rw [hdiag, ite_self, zero_sub, neg_ne_zero]
  by_cases hr : r = 3 <;> simp [hr, ht, Ne.symm]

/-- Total number of nonzero entries in the $N \times N$ finite truncation $\mathcal{H}|_{F_N}$. -/
noncomputable def bhTruncNNZ (N : ℕ) (U μ t : ℝ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 N,
    if hm : 0 < m then ((rowSupport U μ t ⟨m, hm⟩).filter fun r : ℕ+ ↦ (r : ℕ) ≤ N).card
    else 0

theorem bhTruncNNZ_def (N : ℕ) (U μ t : ℝ) :
    bhTruncNNZ N U μ t =
      ∑ m ∈ Finset.Icc 1 N,
        if hm : 0 < m then ((rowSupport U μ t ⟨m, hm⟩).filter fun r : ℕ+ ↦ (r : ℕ) ≤ N).card
        else 0 := by rfl

/-- Deterministic bound on the number of nonzero entries in the $N \times N$ truncation by the
summatory function of $2\omega(m) + 1$. -/
theorem bhTruncNNZ_le_sum_distinctOmega (N : ℕ) (U μ t : ℝ) :
    bhTruncNNZ N U μ t ≤
      ∑ m ∈ Finset.Icc 1 N, (2 * ArithmeticFunction.cardDistinctFactors m + 1) := by
  rw [bhTruncNNZ_def]; refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [dite_eq_left hm_pos]
  let m' : ℕ+ := ⟨m, hm_pos⟩
  have hcard : (rowSupport U μ t m').card ≤ 2 * ArithmeticFunction.cardDistinctFactors m + 1 := by
    have h := rowSupport_card_le U μ t m'; rwa [distinctOmega_def] at h
  exact (Finset.card_filter_le _ _).trans hcard

/-- Mertens-type asymptotic upper bound for the row-sparsity bound summatory function:
$\sum_{m=1}^N (2\omega(m) + 1) = O(N \log \log N)$. -/
theorem isBigO_bhTruncNNZ_bound :
    (fun N : ℕ ↦
        ∑ m ∈ Finset.Icc 1 N, (2 * ArithmeticFunction.cardDistinctFactors m + 1 : ℝ))
      =O[Filter.atTop] fun N ↦ (N : ℝ) * Real.log (Real.log N) := by
  have hsum_eq : (fun N : ℕ ↦
      ∑ m ∈ Finset.Icc 1 N, (2 * ArithmeticFunction.cardDistinctFactors m + 1 : ℝ)) =
      fun N : ℕ ↦ 2 * (∑ m ∈ Finset.Icc 1 N,
        (ArithmeticFunction.cardDistinctFactors m : ℝ)) + (N : ℝ) := by
    ext N; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  refine (ArithmeticFunction.isBigO_sum_Icc_cardDistinctFactors.const_mul_left 2).add
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Filter.eventually_ge_atTop 27] with N hN
  have hexp : Real.exp 3 < (N : ℝ) := by
    calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 3 := by gcongr; exact Real.exp_one_lt_three
      _ ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ^ 3 ≤ N)
  have hll : 1 < Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans
      (by rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) hexp))
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [one_mul, Real.norm_of_nonneg hN_nonneg,
    Real.norm_of_nonneg (mul_nonneg hN_nonneg (zero_le_one.trans hll.le))]
  exact le_mul_of_one_le_right hN_nonneg hll.le

/-- $O(N \log \log N)$ bound on the total number of nonzero entries in the $N \times N$
Bose-Hubbard truncation. -/
theorem isBigO_bhTruncNNZ (U μ t : ℝ) :
    (fun N : ℕ ↦ (bhTruncNNZ N U μ t : ℝ)) =O[Filter.atTop]
      fun N ↦ (N : ℝ) * Real.log (Real.log N) := by
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall
    fun N ↦ ?_)) isBigO_bhTruncNNZ_bound
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact_mod_cast bhTruncNNZ_le_sum_distinctOmega N U μ t

end Papers.arxiv_2106_09324
