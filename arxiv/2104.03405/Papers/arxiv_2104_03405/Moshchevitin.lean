module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03405.LowerBound
public import Mathlib.Topology.Bornology.Basic

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Moshchevitin and Dubickas Theorems for `arXiv:2104.03405v2`

Proves Moshchevitin's relative irrationality-measure oscillation bound (`theorem_B`),
its linear reciprocal-difference consequence (`corollary_A_of_theorem_B`, `corollary_A`), and
Dubickas's integer-point unboundedness theorem (`theorem_A`, `theorem_A_not_isBounded`) from
Section 1 of Nikita Shulga's paper "Rational approximations to two irrational numbers"
(`arXiv:2104.03405v2`), together with an explicit concrete intended-domain instantiation on
$(\sqrt{2}, \tau)$. All proofs hold unconditionally under standard Lean axioms.

## Main declarations

- `theorem_B`: for irrational $\alpha, \beta$ with $\alpha \pm \beta \notin \mathbb{Z}$ and
  $T \ge 1$, there exists $t \ge T$ with
  $|\psi_\alpha(t) - \psi_\beta(t)| \ge K \min(\psi_\alpha(t), \psi_\beta(t))$.
- `corollary_A_of_theorem_B`, `corollary_A`: linear reciprocal-difference growth
  $|\psi_\alpha(t)^{-1} - \psi_\beta(t)^{-1}| \ge K t$.
- `theorem_A`, `theorem_A_not_isBounded`: unboundedness of the integer sequence
  $n \mapsto d_{\alpha,\beta}(n)$ for $n \ge 1$.
- `sqrt_two_and_tau_hypotheses`, `sqrt_two_tau_unbounded_diffRecip`: concrete intended-domain
  instantiation for $(\sqrt{2}, \tau)$.

## Source correspondence

- `main.tex` (Section 1, L97–138; ``,
  ``, `\eqref{mosh1}`, ``): introductory baseline theorems and
  deductions proved directly under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Dynamics

namespace Papers.arxiv_2104_03405

/-! ### Elementary Numerical, Fibonacci, and Tail Helpers -/

section Helpers

private lemma sqrt_tau_pos : 0 < √tau :=
  Real.sqrt_pos.mpr tau_pos

private lemma one_lt_sqrt_tau : 1 < √tau := by
  rw [Real.lt_sqrt (by norm_num)]
  linarith [one_lt_tau]

private lemma sqrt_tau_mul_self : √tau * √tau = tau :=
  Real.mul_self_sqrt tau_pos.le

private lemma sqrt_tau_lt_32_div_25 : √tau < 32 / 25 := by
  have hs5 : 625 * √5 < 1423 := by
    have hsq : (625 * √5) ^ 2 < (1423 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have htau : tau < (32 / 25 : ℝ) ^ 2 := by
    rw [tau_eq]
    linarith
  exact (Real.sqrt_lt' (by norm_num)).mpr htau

private lemma fib_succ_le_two_mul_fib {v : ℕ} (hv : 1 ≤ v) :
    Nat.fib (v + 1) ≤ 2 * Nat.fib v := by
  rcases v with _ | _ | k
  · omega
  · decide
  · rw [show k + 2 + 1 = (k + 1) + 2 by rfl, Nat.fib_add_two]
    linarith [Nat.fib_mono (Nat.le_succ (k + 1))]

private lemma eight_mul_fib_le_five_mul_fib_succ_pair (m : ℕ) :
    8 * Nat.fib (m + 4) ≤ 5 * Nat.fib (m + 5) ∧
      8 * Nat.fib (m + 5) ≤ 5 * Nat.fib (m + 6) := by
  induction m with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := Nat.fib_add_two (n := k + 4)
    have h2 := Nat.fib_add_two (n := k + 5)
    rw [show k + 4 + 2 = k + 1 + 5 by omega, show k + 4 + 1 = k + 5 by omega] at h1
    rw [show k + 5 + 2 = k + 1 + 6 by omega, show k + 5 + 1 = k + 6 by omega] at h2
    omega

private lemma eight_mul_fib_le_five_mul_fib_succ {v : ℕ} (hv : 4 ≤ v) :
    8 * Nat.fib v ≤ 5 * Nat.fib (v + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  simpa [Nat.add_assoc] using (eight_mul_fib_le_five_mul_fib_succ_pair m).1

private lemma exists_cutoff_nat_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ K : ℕ, ∀ k, K ≤ k → k ∉ S := by
  refine ⟨hS.toFinset.sup id + 1, fun k hk hmem ↦ ?_⟩
  have hle : k ≤ hS.toFinset.sup id :=
    Finset.le_sup (f := id) (hS.mem_toFinset.mpr hmem)
  omega

private lemma exists_cutoff_fst_of_finite {S : Set (ℕ × ℕ)} (hS : S.Finite) :
    ∃ M : ℕ, ∀ n m, M ≤ n → (n, m) ∉ S := by
  obtain ⟨M, hM⟩ := exists_cutoff_nat_of_finite (hS.image Prod.fst)
  exact ⟨M, fun n m hMn hmem ↦ hM n hMn ⟨(n, m), hmem, rfl⟩⟩

private lemma irrationalityMeasure_eq_cfXi {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ} {t : ℝ}
    (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    irrationalityMeasure ξ t = cfXi ξ r := by
  have h1r : (1 : ℝ) ≤ convDen ξ r := by exact_mod_cast one_le_convDen hξ r
  rw [cfXi_def, irrationalityMeasure_eq_abs_convergent hξ (h1r.trans hlo) hlo hhi,
    irrationalityMeasure_eq_abs_convergent hξ h1r le_rfl (hlo.trans_lt hhi)]

private lemma inv_lt_sqrt_tau_mul_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |x - y| < moshK * min x y) :
    x⁻¹ < √tau * y⁻¹ := by
  rcases le_or_gt x y with hxy | hyx
  · have hmin : min x y = x := min_eq_left hxy
    have habs : |x - y| = y - x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [hmin, habs, moshK_def] at h
    have hy_lt : y < √tau * x := by linarith
    have hdiv : y * y⁻¹ < √tau * x * y⁻¹ := mul_lt_mul_of_pos_right hy_lt (inv_pos.mpr hy)
    rw [mul_inv_cancel₀ hy.ne'] at hdiv
    have hmul := mul_lt_mul_of_pos_left hdiv (inv_pos.mpr hx)
    have hne : x ≠ 0 := hx.ne'
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ < x⁻¹ * (√tau * x * y⁻¹) := hmul
      _ = √tau * y⁻¹ := by field_simp [hne]
  · have hinv : x⁻¹ < y⁻¹ := inv_strictAnti₀ hy hyx
    have hgt : y⁻¹ < √tau * y⁻¹ := by
      have hy_inv : 0 < y⁻¹ := inv_pos.mpr hy
      nlinarith [one_lt_sqrt_tau]
    exact hinv.trans hgt

private lemma ratio_lt_sqrt_tau_of_contra {α β T : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hT : 1 ≤ T)
    (hcontra : ∀ t : ℝ, T ≤ t →
      |irrationalityMeasure α t - irrationalityMeasure β t| <
        moshK * min (irrationalityMeasure α t) (irrationalityMeasure β t)) :
    ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ ∧
        (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹ := by
  intro t ht
  have ht1 : 1 ≤ t := hT.trans ht
  have hx := irrationalityMeasure_pos hα ht1
  have hy := irrationalityMeasure_pos hβ ht1
  have hc := hcontra t ht
  refine ⟨inv_lt_sqrt_tau_mul_inv hx hy hc, inv_lt_sqrt_tau_mul_inv hy hx ?_⟩
  rwa [abs_sub_comm, min_comm]

private lemma cfXi_inv_succ_eq_mul_cfIter {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ}
    (hn : 1 ≤ n) (hlt : convDen ξ (n - 1) < convDen ξ n) :
    (cfXi ξ n)⁻¹ = cfIter ξ (n + 1) * (cfXi ξ (n - 1))⁻¹ := by
  have hrat := cfXi_ratio hξ hn hlt
  have hp1 := (cfXi_pos hξ (n - 1)).ne'
  have hp2 := (cfXi_pos hξ n).ne'
  rw [← hrat]
  field_simp [hp1, hp2]

private lemma unmatched_partQuot_eq_one {α β T : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hT : 1 ≤ T)
    (hbound : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ ∧
        (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹)
    {n : ℕ} (hn : 2 ≤ n) (hTn : T ≤ (convDen α (n - 1) : ℝ))
    (hunm : ∀ m : ℕ, convDen β m ≠ convDen α n) :
    cfPartQuotNat α (n + 1) = 1 := by
  have hlt_a : convDen α (n - 1) < convDen α n :=
    convDen_lt_of_pos_lt hα (by omega) (by omega)
  have hlt_aR : (convDen α (n - 1) : ℝ) < convDen α n := by exact_mod_cast hlt_a
  obtain ⟨m', hlo_b, hhi_b⟩ := exists_convDen_interval hβ (by linarith : (1 : ℝ) ≤ convDen α n)
  have hlt_bR : (convDen β m' : ℝ) < convDen α n := by
    exact_mod_cast lt_of_le_of_ne (by exact_mod_cast hlo_b) (hunm m')
  set t_ : ℝ := max (convDen α (n - 1) : ℝ) (convDen β m' : ℝ)
  have hTt : T ≤ t_ := hTn.trans (le_max_left _ _)
  have ht_lt_qn : t_ < (convDen α n : ℝ) := max_lt hlt_aR hlt_bR
  have hA_t : irrationalityMeasure α t_ = cfXi α (n - 1) :=
    irrationalityMeasure_eq_cfXi hα (le_max_left _ _)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact ht_lt_qn)
  have hB_eq : irrationalityMeasure β t_ = irrationalityMeasure β (convDen α n : ℝ) :=
    (irrationalityMeasure_eq_cfXi hβ (le_max_right _ _) (ht_lt_qn.trans hhi_b)).trans
      (irrationalityMeasure_eq_cfXi hβ hlo_b hhi_b).symm
  have hA_qn : (cfXi α n)⁻¹ = cfIter α (n + 1) * (cfXi α (n - 1))⁻¹ :=
    cfXi_inv_succ_eq_mul_cfIter hα (by omega) hlt_a
  have hb1 : (cfXi α n)⁻¹ < √tau * (irrationalityMeasure β (convDen α n : ℝ))⁻¹ := by
    rw [cfXi_def]; exact (hbound (convDen α n : ℝ) (hTt.trans ht_lt_qn.le)).1
  have hb2 : (irrationalityMeasure β (convDen α n : ℝ))⁻¹ < √tau * (cfXi α (n - 1))⁻¹ := by
    simpa [hB_eq, hA_t] using (hbound t_ hTt).2
  have hprod : cfIter α (n + 1) * (cfXi α (n - 1))⁻¹ < tau * (cfXi α (n - 1))⁻¹ := by
    calc cfIter α (n + 1) * (cfXi α (n - 1))⁻¹
        = (cfXi α n)⁻¹ := hA_qn.symm
      _ < √tau * (irrationalityMeasure β (convDen α n : ℝ))⁻¹ := hb1
      _ < √tau * (√tau * (cfXi α (n - 1))⁻¹) := mul_lt_mul_of_pos_left hb2 sqrt_tau_pos
      _ = (√tau * √tau) * (cfXi α (n - 1))⁻¹ := (mul_assoc _ _ _).symm
      _ = tau * (cfXi α (n - 1))⁻¹ := by rw [sqrt_tau_mul_self]
  have hiter_lt : cfIter α (n + 1) < tau :=
    lt_of_mul_lt_mul_right hprod (inv_pos.mpr (cfXi_pos hα (n - 1))).le
  have hrec := cfIter_succ_eq_add_inv hα n
  have hinv_pos : 0 < (cfIter α (n + 2))⁻¹ :=
    inv_pos.mpr (by linarith [one_lt_cfIter_succ hα (n + 1)])
  have hlt2 : (cfPartQuotNat α (n + 1) : ℝ) < 2 := by linarith [tau_lt_two]
  have hlt2_nat : cfPartQuotNat α (n + 1) < 2 := by exact_mod_cast hlt2
  have hge1 := one_le_cfPartQuotNat_succ hα n
  omega

private lemma exists_avoid_conseq_and_skip {α β T : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) (hT : 1 ≤ T)
    (hbound : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ ∧
        (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹) :
    ∃ N M : ℕ, 2 ≤ N ∧ N + 2 ≤ M ∧
      (∀ n, N < n → T ≤ (convDen α (n - 1) : ℝ)) ∧
      (∀ s, N < s → T ≤ (convDen β (s - 1) : ℝ)) ∧
      (∀ n, N < n → 2 ≤ cfPartQuotNat α (n + 1) → ∃ s, convDen α n = convDen β s) ∧
      (∀ m, N < m → 2 ≤ cfPartQuotNat β (m + 1) → ∃ r, convDen β m = convDen α r) ∧
      (∀ n s, M ≤ n → M ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 1))) ∧
      (∀ n s, M ≤ n → M ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 2) = convDen β (s + 1))) ∧
      (∀ n s, M ≤ n → M ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 2))) := by
  obtain ⟨N₁, hN₁⟩ := ((tendsto_convDen hα).eventually_ge_atTop ⌈T⌉₊).exists
  obtain ⟨N₂, hN₂⟩ := ((tendsto_convDen hβ).eventually_ge_atTop ⌈T⌉₊).exists
  set N := max 2 (max N₁ N₂ + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hTa : ∀ n, N < n → T ≤ (convDen α (n - 1) : ℝ) := fun n hn ↦ by
    have hle : N₁ ≤ n - 1 := by
      have : max N₁ N₂ + 1 ≤ N := le_max_right _ _
      have : N₁ ≤ max N₁ N₂ := le_max_left _ _
      omega
    exact (Nat.le_ceil T).trans (by exact_mod_cast hN₁.trans (convDen_mono hα hle))
  have hTb : ∀ s, N < s → T ≤ (convDen β (s - 1) : ℝ) := fun s hs ↦ by
    have hle : N₂ ≤ s - 1 := by
      have : max N₁ N₂ + 1 ≤ N := le_max_right _ _
      have : N₂ ≤ max N₁ N₂ := le_max_right _ _
      omega
    exact (Nat.le_ceil T).trans (by exact_mod_cast hN₂.trans (convDen_mono hβ hle))
  have hbound_swap : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹ ∧
        (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ :=
    fun t ht ↦ (hbound t ht).symm
  have h12_a : ∀ n, N < n → 2 ≤ cfPartQuotNat α (n + 1) → ∃ s, convDen α n = convDen β s := by
    intro n hn ha2
    by_contra hnot
    push Not at hnot
    have h1 := unmatched_partQuot_eq_one hα hβ hT hbound (by omega) (hTa n hn)
      fun s hs ↦ hnot s hs.symm
    omega
  have h12_b : ∀ m, N < m → 2 ≤ cfPartQuotNat β (m + 1) → ∃ r, convDen β m = convDen α r := by
    intro m hm hb2
    by_contra hnot
    push Not at hnot
    have h1 := unmatched_partQuot_eq_one hβ hα hT hbound_swap (by omega) (hTb m hm)
      fun r hr ↦ hnot r hr.symm
    omega
  obtain ⟨M₁, hM₁⟩ := exists_cutoff_fst_of_finite (lemma_conseq hα hβ hsub hadd)
  obtain ⟨M₂, hM₂⟩ := exists_cutoff_fst_of_finite (lemma_conseq_one hα hβ)
  obtain ⟨M₃, hM₃⟩ := exists_cutoff_fst_of_finite (lemma_conseq_one hβ hα)
  set M := max (N + 2) (max M₁ (max M₂ M₃))
  have hNM : N + 2 ≤ M := le_max_left _ _
  have hM₁_le : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂_le : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₃_le : M₃ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hskip : ∀ {ξ η : ℝ} (hξ : Irrational ξ) (hη : Irrational η)
      (hb : ∀ t : ℝ, T ≤ t →
        (irrationalityMeasure ξ t)⁻¹ < √tau * (irrationalityMeasure η t)⁻¹ ∧
          (irrationalityMeasure η t)⁻¹ < √tau * (irrationalityMeasure ξ t)⁻¹)
      (hTξ : ∀ k, N < k → T ≤ (convDen ξ (k - 1) : ℝ)) {K : ℕ}
      (hK : ∀ n m, K ≤ n →
        (n, m) ∉ {nm : ℕ × ℕ | convDen ξ nm.1 = convDen η (nm.2 + 1) ∧
          convDen ξ (nm.1 + 2) = convDen η (nm.2 + 2) ∧ cfPartQuotNat ξ (nm.1 + 2) = 1})
      {n s : ℕ}, N < n → 1 ≤ s → K ≤ n →
      ¬(convDen ξ n = convDen η s ∧ convDen ξ (n + 2) = convDen η (s + 1)) := by
    intro ξ η hξ hη hb hTξ K hK n s hn hs1 hKn ⟨h0, h2⟩
    have hunm : ∀ m : ℕ, convDen η m ≠ convDen ξ (n + 1) := fun m hm ↦ by
      have h1 := convDen_lt_succ_of_pos hξ (show 1 ≤ n by omega)
      have h2' := convDen_lt_succ_of_pos hξ (show 1 ≤ n + 1 by omega)
      rw [show n + 1 + 1 = n + 2 by rfl] at h2'
      rcases le_or_gt m s with hms | hms
      · have := convDen_mono hη hms; omega
      · have := convDen_mono hη (show s + 1 ≤ m by omega); omega
    have ha1 := unmatched_partQuot_eq_one hξ hη hT hb (n := n + 1) (by omega)
      (hTξ (n + 1) (by omega)) hunm
    exact hK n (s - 1) hKn ⟨by simpa [Nat.sub_add_cancel hs1] using h0,
      by simpa [show s - 1 + 2 = s + 1 by omega] using h2, ha1⟩
  refine ⟨N, M, hN2, hNM, hTa, hTb, h12_a, h12_b,
    fun n s hn _ hp ↦ hM₁ n s (hM₁_le.trans hn) hp,
    fun n s hn hs hp ↦ hskip hα hβ hbound hTa hM₂ (by omega) (by omega) (hM₂_le.trans hn) hp,
    fun n s hn hs ⟨h0, h2⟩ ↦ hskip hβ hα hbound_swap hTb hM₃ (by omega) (by omega)
      (hM₃_le.trans hs) ⟨h0.symm, h2.symm⟩⟩

private lemma cfXi_inv_bounds {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ} (hr : 1 ≤ r) :
    (convDen ξ (r + 1) : ℝ) < (cfXi ξ r)⁻¹ ∧
      (cfXi ξ r)⁻¹ < (convDen ξ (r + 1) : ℝ) + convDen ξ r := by
  rw [cfXi_inv_eq_succ_add_div hξ hr]
  have hq_pos : (0 : ℝ) < convDen ξ r := by exact_mod_cast one_le_convDen hξ r
  have hgt1 : 1 < cfIter ξ (r + 2) := one_lt_cfIter_succ hξ (r + 1)
  have hiter_pos : 0 < cfIter ξ (r + 2) := by linarith
  have hdiv_pos : 0 < (convDen ξ r : ℝ) / cfIter ξ (r + 2) := div_pos hq_pos hiter_pos
  have hdiv_lt : (convDen ξ r : ℝ) / cfIter ξ (r + 2) < convDen ξ r :=
    (div_lt_iff₀ hiter_pos).mpr (by nlinarith)
  exact ⟨by linarith, by linarith⟩

private lemma inv_cfIter_gt_half_of_one {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ}
    (h1 : cfPartQuotNat ξ (r + 2) = 1) :
    1 / 2 < (cfIter ξ (r + 2))⁻¹ := by
  have hrec := cfIter_succ_eq_add_inv hξ (r + 1)
  have hgt1 : 1 < cfIter ξ (r + 3) := one_lt_cfIter_succ hξ (r + 2)
  have hinv_lt1 : (cfIter ξ (r + 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  have hpos : 0 < cfIter ξ (r + 2) := by linarith [one_lt_cfIter_succ hξ (r + 1)]
  have hlt2 : cfIter ξ (r + 2) < 2 := by
    rw [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega, h1] at hrec
    push_cast at hrec
    linarith
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ hpos hlt2

private lemma inv_cfIter_lt_two_thirds_of_one_one {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ}
    (h1 : cfPartQuotNat ξ (r + 2) = 1) (h2 : cfPartQuotNat ξ (r + 3) = 1) :
    (cfIter ξ (r + 2))⁻¹ < 2 / 3 := by
  have hrec := cfIter_succ_eq_add_inv hξ (r + 1)
  have hhalf : 1 / 2 < (cfIter ξ (r + 3))⁻¹ := by
    simpa [Nat.add_assoc] using inv_cfIter_gt_half_of_one hξ (r := r + 1) h2
  have hgt : 3 / 2 < cfIter ξ (r + 2) := by
    rw [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega, h1] at hrec
    push_cast at hrec
    linarith
  rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ (by norm_num) hgt

private lemma cfXi_inv_gt_of_one {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ} (hr : 1 ≤ r)
    (h1 : cfPartQuotNat ξ (r + 2) = 1) :
    (convDen ξ (r + 1) : ℝ) + (1 / 2) * convDen ξ r < (cfXi ξ r)⁻¹ := by
  rw [cfXi_inv_eq_succ_add_div hξ hr, div_eq_mul_inv (convDen ξ r : ℝ)]
  have hq_pos : (0 : ℝ) < convDen ξ r := by exact_mod_cast one_le_convDen hξ r
  have hinv := inv_cfIter_gt_half_of_one hξ h1
  nlinarith

private lemma cfXi_inv_lt_of_one_one {ξ : ℝ} (hξ : Irrational ξ) {r : ℕ} (hr : 1 ≤ r)
    (h1 : cfPartQuotNat ξ (r + 2) = 1) (h2 : cfPartQuotNat ξ (r + 3) = 1) :
    (cfXi ξ r)⁻¹ < (convDen ξ (r + 1) : ℝ) + (2 / 3) * convDen ξ r := by
  rw [cfXi_inv_eq_succ_add_div hξ hr, div_eq_mul_inv (convDen ξ r : ℝ)]
  have hq_pos : (0 : ℝ) < convDen ξ r := by exact_mod_cast one_le_convDen hξ r
  have hinv := inv_cfIter_lt_two_thirds_of_one_one hξ h1 h2
  nlinarith

private lemma fib_lt_of_mul_add_eq {p q r u v : ℕ} (hv : 1 ≤ v) (hpq : p < q)
    (heq : p * Nat.fib (u + 1) + r * Nat.fib u = q * Nat.fib (v + 1) + r * Nat.fib v) :
    v + 1 ≤ u := by
  by_contra hle
  have huv : u ≤ v := by omega
  have hlt : p * Nat.fib (u + 1) < q * Nat.fib (v + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.fib_mono (Nat.add_le_add_right huv 1)))
      (Nat.mul_lt_mul_of_pos_right hpq (Nat.fib_pos.mpr (by omega)))
  have hle' : r * Nat.fib u ≤ r * Nat.fib v := Nat.mul_le_mul_left _ (Nat.fib_mono huv)
  omega

private lemma false_of_inf_two_le_partQuot {α β T : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) (hT : 1 ≤ T)
    (hbound : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ ∧
        (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹)
    (hinf_a : ∀ K, ∃ n, K ≤ n ∧ 2 ≤ cfPartQuotNat α (n + 1)) : False := by
  obtain ⟨N, M, hN2, hNM, hTa, _, h12_a, h12_b, hno_conseq, hno_skip_a, hno_skip_b⟩ :=
    exists_avoid_conseq_and_skip hα hβ hsub hadd hT hbound
  obtain ⟨n, s, u, v, hMn, hMs, hNn, _, ha_ge2, hns_eq, h_end_eq, ha_ones, hb_ones, hcases⟩ :=
    case_one_two_gap_of_infinite hα hβ h12_a h12_b hinf_a hno_conseq hno_skip_a hno_skip_b
  have hn2 : 2 ≤ n := by omega
  have hs2 : 2 ≤ s := by omega
  have hTn : T ≤ (convDen α n : ℝ) :=
    (hTa n hNn).trans (by exact_mod_cast convDen_mono hα (Nat.sub_le n 1))
  have hb_at_qn := hbound (convDen α n : ℝ) hTn
  have hxi_b_eq : irrationalityMeasure β (convDen α n : ℝ) = cfXi β s := by rw [hns_eq, cfXi_def]
  have hAB : (cfXi α n)⁻¹ < √tau * (cfXi β s)⁻¹ := by simpa [cfXi_def, hxi_b_eq] using hb_at_qn.1
  have hBA : (cfXi β s)⁻¹ < √tau * (cfXi α n)⁻¹ := by simpa [cfXi_def, hxi_b_eq] using hb_at_qn.2
  have hAB_num : (cfXi α n)⁻¹ < (32 / 25) * (cfXi β s)⁻¹ :=
    hAB.trans (mul_lt_mul_of_pos_right sqrt_tau_lt_32_div_25 (inv_pos.mpr (cfXi_pos hβ s)))
  have hBA_num : (cfXi β s)⁻¹ < (32 / 25) * (cfXi α n)⁻¹ :=
    hBA.trans (mul_lt_mul_of_pos_right sqrt_tau_lt_32_div_25 (inv_pos.mpr (cfXi_pos hα n)))
  have hqn_pos : (0 : ℝ) < convDen α n := by exact_mod_cast one_le_convDen hα n
  have hqn1_gt : 2 * (convDen α n : ℝ) < convDen α (n + 1) := by
    have hrec : convDen α (n + 1) = cfPartQuotNat α (n + 1) * convDen α n + convDen α (n - 1) := by
      conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
      rw [convDen_add_two, show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega]
    have hprev := one_le_convDen hα (n - 1)
    exact_mod_cast (show 2 * convDen α n + 1 ≤ convDen α (n + 1) by rw [hrec]; nlinarith)
  have hts1_gt : (convDen α n : ℝ) < convDen β (s + 1) := by
    rw [hns_eq]; exact_mod_cast convDen_lt_succ_of_pos hβ (by omega)
  obtain ⟨hAn_lo, hAn_hi⟩ := cfXi_inv_bounds hα (r := n) (by omega)
  obtain ⟨hBs_lo, hBs_hi⟩ := cfXi_inv_bounds hβ (r := s) (by omega)
  rw [← hns_eq] at hBs_hi
  rcases hcases with ⟨rfl, hu2, hts_eq⟩ | ⟨rfl, hv2, hqn_eq⟩ | ⟨hu1, hv1, hne11⟩
  · have hstep3 : convDen α (n + 3) = 2 * convDen α (n + 1) + convDen α n := by
      have h := convDen_succ_append_replicate_one α n 2 fun i hi1 hi2 ↦ ha_ones i hi1 (by omega)
      simpa [show n + 1 + 2 = n + 3 by omega, show Nat.fib 3 = 2 by decide,
        show Nat.fib 2 = 1 by decide, mul_comm] using h
    have hle : 2 * convDen α (n + 1) + convDen α n ≤ convDen β (s + 1) := by
      rw [← hstep3, hts_eq]; exact convDen_mono hα (by omega)
    have hleR : 2 * (convDen α (n + 1) : ℝ) + convDen α n ≤ convDen β (s + 1) := by
      exact_mod_cast hle
    linarith
  · have hstep3 : convDen β (s + 3) = 2 * convDen β (s + 1) + convDen α n := by
      have h := convDen_succ_append_replicate_one β s 2 fun j hj1 hj2 ↦ hb_ones j hj1 (by omega)
      rw [← hns_eq] at h
      simpa [show s + 1 + 2 = s + 3 by omega, show Nat.fib 3 = 2 by decide,
        show Nat.fib 2 = 1 by decide, mul_comm] using h
    have hle : 2 * convDen β (s + 1) + convDen α n ≤ convDen α (n + 1) := by
      rw [← hstep3, hqn_eq]; exact convDen_mono hβ (by omega)
    have hleR : 2 * (convDen β (s + 1) : ℝ) + convDen α n ≤ convDen α (n + 1) := by
      exact_mod_cast hle
    linarith
  · have hfib_eq : convDen α (n + 1) * Nat.fib (u + 1) + convDen α n * Nat.fib u =
        convDen β (s + 1) * Nat.fib (v + 1) + convDen α n * Nat.fib v := by
      have ha_f := convDen_succ_append_replicate_one α n u ha_ones
      have hb_f := convDen_succ_append_replicate_one β s v hb_ones
      rw [show n + 1 + u = n + u + 1 by omega] at ha_f
      rw [show s + 1 + v = s + v + 1 by omega, ← hns_eq] at hb_f
      exact ha_f.symm.trans (h_end_eq.trans hb_f)
    rcases lt_or_gt_of_ne hne11 with hlt11 | hgt11
    · have hvu : v + 1 ≤ u := fib_lt_of_mul_add_eq hv1 hlt11 hfib_eq
      have hu2 : 2 ≤ u := by omega
      have h32_nat : 3 * convDen α (n + 1) ≤ 2 * convDen β (s + 1) := by
        have hf_u1 : Nat.fib v + Nat.fib (v + 1) ≤ Nat.fib (u + 1) := by
          rw [← Nat.fib_add_two]; exact Nat.fib_mono (by omega)
        have h1 : convDen α (n + 1) * (Nat.fib v + Nat.fib (v + 1)) +
              convDen α n * Nat.fib v ≤
            convDen β (s + 1) * Nat.fib (v + 1) + convDen α n * Nat.fib v := by
          rw [← hfib_eq]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hf_u1)
            (Nat.mul_le_mul_left _ (Nat.fib_mono (by omega)))
        have h2 := Nat.le_of_add_le_add_right h1
        have hf_2v := fib_succ_le_two_mul_fib hv1
        have hfp : 0 < Nat.fib (v + 1) := Nat.fib_pos.mpr (by omega)
        exact Nat.le_of_mul_le_mul_right (by nlinarith) hfp
      have h32R : 3 * (convDen α (n + 1) : ℝ) ≤ 2 * convDen β (s + 1) := by exact_mod_cast h32_nat
      have hBs_gt : (convDen β (s + 1) : ℝ) + (1 / 2) * convDen α n < (cfXi β s)⁻¹ := by
        rw [hns_eq]; exact cfXi_inv_gt_of_one hβ (by omega) (hb_ones 1 le_rfl hv1)
      have hAn_lt : (cfXi α n)⁻¹ < (convDen α (n + 1) : ℝ) + (2 / 3) * convDen α n :=
        cfXi_inv_lt_of_one_one hα (by omega) (ha_ones 1 le_rfl (by omega))
          (ha_ones 2 (by omega) hu2)
      linarith
    · have huv : u + 1 ≤ v := fib_lt_of_mul_add_eq hu1 hgt11 hfib_eq.symm
      have hv2 : 2 ≤ v := by omega
      have hfib_ineq : convDen β (s + 1) * Nat.fib (v + 1) + convDen α n * Nat.fib (v - 2) ≤
          convDen α (n + 1) * Nat.fib v := by
        have hf_u1 : Nat.fib (u + 1) ≤ Nat.fib v := Nat.fib_mono huv
        have hf_u0 : Nat.fib u ≤ Nat.fib (v - 1) := Nat.fib_mono (by omega)
        have hsplit : Nat.fib v = Nat.fib (v - 2) + Nat.fib (v - 1) := by
          conv_lhs => rw [show v = (v - 2) + 2 by omega]
          rw [Nat.fib_add_two, show v - 2 + 1 = v - 1 by omega]
        have h1 : convDen β (s + 1) * Nat.fib (v + 1) +
              convDen α n * (Nat.fib (v - 2) + Nat.fib (v - 1)) ≤
            convDen α (n + 1) * Nat.fib v + convDen α n * Nat.fib (v - 1) := by
          rw [← hsplit, ← hfib_eq]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hf_u1) (Nat.mul_le_mul_left _ hf_u0)
        nlinarith
      have hAn_gt : (convDen α (n + 1) : ℝ) + (1 / 2) * convDen α n < (cfXi α n)⁻¹ :=
        cfXi_inv_gt_of_one hα (by omega) (ha_ones 1 le_rfl hu1)
      have hBs_lt : (cfXi β s)⁻¹ < (convDen β (s + 1) : ℝ) + (2 / 3) * convDen α n := by
        rw [hns_eq]
        exact cfXi_inv_lt_of_one_one hβ (by omega) (hb_ones 1 le_rfl (by omega))
          (hb_ones 2 (by omega) hv2)
      rcases eq_or_lt_of_le hv2 with rfl | hv3
      · have hle2 : 2 * convDen β (s + 1) ≤ convDen α (n + 1) := by
          simpa [show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide,
            show Nat.fib 0 = 0 by decide, mul_comm] using hfib_ineq
        have hle2R : 2 * (convDen β (s + 1) : ℝ) ≤ convDen α (n + 1) := by exact_mod_cast hle2
        linarith
      · rcases eq_or_lt_of_le (show 3 ≤ v by exact hv3) with rfl | hv4
        · have hle3 : 3 * convDen β (s + 1) + convDen α n ≤ 2 * convDen α (n + 1) := by
            simpa [show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide,
              show Nat.fib 1 = 1 by decide, mul_comm] using hfib_ineq
          have hle3R : 3 * (convDen β (s + 1) : ℝ) + convDen α n ≤ 2 * convDen α (n + 1) := by
            exact_mod_cast hle3
          linarith
        · have h85_nat : 8 * convDen β (s + 1) ≤ 5 * convDen α (n + 1) := by
            have hf85 := eight_mul_fib_le_five_mul_fib_succ (show 4 ≤ v by exact hv4)
            have hfp : 0 < Nat.fib (v + 1) := Nat.fib_pos.mpr (by omega)
            have hmul : 8 * convDen β (s + 1) * Nat.fib (v + 1) ≤
                5 * convDen α (n + 1) * Nat.fib (v + 1) := by nlinarith
            exact Nat.le_of_mul_le_mul_right hmul hfp
          have h85R : 8 * (convDen β (s + 1) : ℝ) ≤ 5 * convDen α (n + 1) := by
            exact_mod_cast h85_nat
          linarith

private lemma cfIter_eq_tau_of_ones {ξ : ℝ} (hξ : Irrational ξ) {N₀ m : ℕ}
    (htail : ∀ k, N₀ < k → cfPartQuotNat ξ (k + 1) = 1) (hm : N₀ < m) :
    cfIter ξ (m + 1) = tau := by
  set a := cfDigit (Int.fract ξ)
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ by
    dsimp only [a]
    rw [cfDigit_fract_eq_cfPartQuotNat ξ hi]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact one_le_cfPartQuotNat_succ hξ k
  have hshift : infEvalInt 0 (fun i ↦ a (m + i)) = infEvalInt 0 (fun _ ↦ 1) := by
    have hfin : finEvalInt 0 (fun i ↦ a (m + i)) = finEvalInt 0 (fun _ ↦ 1) := by
      ext n
      rw [finEvalInt_def, finEvalInt_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [a]
      rw [cfDigit_fract_eq_cfPartQuotNat ξ (by omega),
        show m + (i + 1) = (m + i) + 1 by omega, htail (m + i) (by omega)]
    rw [infEvalInt_def, infEvalInt_def, hfin]
  have hgold : infEvalInt 0 (fun _ ↦ 1) = phi := by rw [golden_ratio_infEval_witness.1, phi_def]
  rw [cfIter_succ_eq_inv_iterate_gaussMap, fract_eq_infEvalInt_cfDigit hξ,
    iterate_gaussMap_infEvalInt_zero ha m, hshift, hgold, ← tau_inv_eq_phi, inv_inv]

private lemma finite_QQ_of_ones {α β T : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hbound : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ ∧
        (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹)
    {N₀ : ℕ} (htail_a : ∀ n, N₀ < n → cfPartQuotNat α (n + 1) = 1) :
    {k : ℕ | ∃ n, cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  obtain ⟨N₁, hN₁⟩ := ((tendsto_convDen hβ).eventually_ge_atTop ⌈T⌉₊).exists
  set M := max (N₀ + 2) N₁
  obtain ⟨n, s, hMn, hMs, hn1, _, hprev, hqs, hqq, hqt⟩ :=
    cfWord_inf_QQ_start hα hβ hinf M
  have hNn : N₀ < n := by
    have : N₀ + 2 ≤ M := le_max_left _ _
    omega
  have hTs : T ≤ (convDen β s : ℝ) := by
    have hN₁s : N₁ ≤ s := (le_max_right _ _).trans hMs
    exact (Nat.le_ceil T).trans (by exact_mod_cast hN₁.trans (convDen_mono hβ hN₁s))
  have hlt_prev : convDen α (n - 1) < convDen α n :=
    convDen_lt_of_pos_lt hα (by omega) (by omega)
  have hA_ts : irrationalityMeasure α (convDen β s : ℝ) = cfXi α (n - 1) :=
    irrationalityMeasure_eq_cfXi hα (by exact_mod_cast hprev)
      (by rw [Nat.sub_add_cancel hn1]; exact_mod_cast hqs)
  have hB_eq : irrationalityMeasure β (convDen α (n + 1) : ℝ) =
      irrationalityMeasure β (convDen β s : ℝ) :=
    (irrationalityMeasure_eq_cfXi hβ (by exact_mod_cast (hqs.trans hqq).le)
      (by exact_mod_cast hqt)).trans
      (irrationalityMeasure_eq_cfXi hβ le_rfl (by exact_mod_cast (hqs.trans (hqq.trans hqt)))).symm
  have hstep1 : (cfXi α n)⁻¹ = tau * (cfXi α (n - 1))⁻¹ := by
    rw [cfXi_inv_succ_eq_mul_cfIter hα hn1 hlt_prev, cfIter_eq_tau_of_ones hα htail_a hNn]
  have hstep2 : (cfXi α (n + 1))⁻¹ = tau * (cfXi α n)⁻¹ := by
    rw [cfXi_inv_succ_eq_mul_cfIter hα (by omega) (by simpa using hqq),
      Nat.add_sub_cancel, cfIter_eq_tau_of_ones hα htail_a (by omega)]
  have hT_qn1 : T ≤ (convDen α (n + 1) : ℝ) :=
    hTs.trans (by exact_mod_cast (hqs.trans hqq).le)
  have hb1 : (cfXi α (n + 1))⁻¹ < √tau * (irrationalityMeasure β (convDen α (n + 1) : ℝ))⁻¹ := by
    rw [cfXi_def]; exact (hbound (convDen α (n + 1) : ℝ) hT_qn1).1
  have hb2 : (irrationalityMeasure β (convDen β s : ℝ))⁻¹ < √tau * (cfXi α (n - 1))⁻¹ := by
    simpa [hA_ts] using (hbound (convDen β s : ℝ) hTs).2
  have hineq : tau * (tau * (cfXi α (n - 1))⁻¹) < tau * (cfXi α (n - 1))⁻¹ := by
    calc tau * (tau * (cfXi α (n - 1))⁻¹)
        = (cfXi α (n + 1))⁻¹ := by rw [hstep2, hstep1]
      _ < √tau * (irrationalityMeasure β (convDen α (n + 1) : ℝ))⁻¹ := hb1
      _ = √tau * (irrationalityMeasure β (convDen β s : ℝ))⁻¹ := by rw [hB_eq]
      _ < √tau * (√tau * (cfXi α (n - 1))⁻¹) := mul_lt_mul_of_pos_left hb2 sqrt_tau_pos
      _ = (√tau * √tau) * (cfXi α (n - 1))⁻¹ := (mul_assoc _ _ _).symm
      _ = tau * (cfXi α (n - 1))⁻¹ := by rw [sqrt_tau_mul_self]
  have hpos : 0 < tau * (cfXi α (n - 1))⁻¹ :=
    mul_pos tau_pos (inv_pos.mpr (cfXi_pos hα (n - 1)))
  nlinarith [one_lt_tau]

end Helpers

/-! ### Moshchevitin's Theorem and Corollaries (``, ``,
``) -/

section MainResults

/-- Moshchevitin's relative oscillation bound: for any irrational numbers `α, β` with
`α ± β ∉ ℤ` and every `T ≥ 1`, there exists `t ≥ T` such that
`moshK * min (irrationalityMeasure α t) (irrationalityMeasure β t) ≤
  |irrationalityMeasure α t - irrationalityMeasure β t|`. -/
theorem theorem_B {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      moshK * min (irrationalityMeasure α t) (irrationalityMeasure β t) ≤
        |irrationalityMeasure α t - irrationalityMeasure β t| := by
  by_contra hnot
  push Not at hnot
  have hbound := ratio_lt_sqrt_tau_of_contra hα hβ hT hnot
  have hbound_swap : ∀ t : ℝ, T ≤ t →
      (irrationalityMeasure β t)⁻¹ < √tau * (irrationalityMeasure α t)⁻¹ ∧
        (irrationalityMeasure α t)⁻¹ < √tau * (irrationalityMeasure β t)⁻¹ :=
    fun t ht ↦ (hbound t ht).symm
  have hsub_swap : ∀ k : ℤ, β - α ≠ k := fun k hk ↦ hsub (-k) (by push_cast; linarith)
  have hadd_swap : ∀ k : ℤ, β + α ≠ k := fun k hk ↦ hadd k (by linarith)
  by_cases hinf_a : ∀ K, ∃ n, K ≤ n ∧ 2 ≤ cfPartQuotNat α (n + 1)
  · exact false_of_inf_two_le_partQuot hα hβ hsub hadd hT hbound hinf_a
  · by_cases hinf_b : ∀ K, ∃ s, K ≤ s ∧ 2 ≤ cfPartQuotNat β (s + 1)
    · exact false_of_inf_two_le_partQuot hβ hα hsub_swap hadd_swap hT hbound_swap hinf_b
    · push Not at hinf_a hinf_b
      obtain ⟨Ka, hKa⟩ := hinf_a
      obtain ⟨Kb, hKb⟩ := hinf_b
      set N₀ := max Ka Kb
      have htail_a : ∀ n, N₀ < n → cfPartQuotNat α (n + 1) = 1 := fun n hn ↦ by
        have := hKa n ((le_max_left _ _).trans hn.le)
        have := one_le_cfPartQuotNat_succ hα n
        omega
      have htail_b : ∀ s, N₀ < s → cfPartQuotNat β (s + 1) = 1 := fun s hs ↦ by
        have := hKb s ((le_max_right _ _).trans hs.le)
        have := one_le_cfPartQuotNat_succ hβ s
        omega
      obtain ⟨_, M₀, _, _, _, _, _, _, hno_conseq, hno_skip_a, hno_skip_b⟩ :=
        exists_avoid_conseq_and_skip hα hβ hsub hadd hT hbound
      have hfin_QQ := finite_QQ_of_ones hα hβ hbound htail_a
      have hfin_TT :
          {k : ℕ | ∃ s, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)}.Finite := by
        have hset : {k : ℕ | ∃ s, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)} =
            {k : ℕ | ∃ s, cfWord β α k = .Q s ∧ cfWord β α (k + 1) = .Q (s + 1)} := by
          ext k; simp only [Set.mem_ofPred_eq, cfWord_eq_T_iff_swap hα hβ]
        rw [hset]
        exact finite_QQ_of_ones hβ hα hbound_swap htail_b
      obtain ⟨K₁, hK₁⟩ := exists_cutoff_nat_of_finite hfin_QQ
      obtain ⟨K₂, hK₂⟩ := exists_cutoff_nat_of_finite hfin_TT
      set K₀ := max K₁ K₂
      have hno_QQ : ∀ k, K₀ ≤ k → ∀ n, ¬(cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)) :=
        fun k hk n hp ↦ hK₁ k ((le_max_left _ _).trans hk) ⟨n, hp⟩
      have hno_TT : ∀ k, K₀ ≤ k → ∀ s, ¬(cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)) :=
        fun k hk s hp ↦ hK₂ k ((le_max_right _ _).trans hk) ⟨s, hp⟩
      obtain ⟨N_T, hN_T⟩ := ((tendsto_convDen hβ).eventually_ge_atTop ⌈T⌉₊).exists
      set M_alt := max (N₀ + 2) N_T
      obtain ⟨n₀, s₀, _, hMs₀, hn₀1, _, hNn₀, _, halt⟩ :=
        cfWord_eventually_alternating hα hβ (M := M_alt) htail_a htail_b
          hno_conseq hno_skip_a hno_skip_b hno_QQ hno_TT
      obtain ⟨h1, h2, h3⟩ := halt 0
      simp only [Nat.add_zero] at h1 h2 h3
      have hTs₀ : T ≤ (convDen β s₀ : ℝ) :=
        (Nat.le_ceil T).trans
          (by exact_mod_cast hN_T.trans (convDen_mono hβ ((le_max_right _ _).trans hMs₀)))
      have hA_ts : irrationalityMeasure α (convDen β s₀ : ℝ) = cfXi α (n₀ - 1) :=
        irrationalityMeasure_eq_cfXi hα (by exact_mod_cast h1.le)
          (by rw [Nat.sub_add_cancel hn₀1]; exact_mod_cast h2)
      have hB_qn : irrationalityMeasure β (convDen α n₀ : ℝ) = cfXi β s₀ :=
        irrationalityMeasure_eq_cfXi hβ (by exact_mod_cast h2.le) (by exact_mod_cast h3)
      have hA_step : (cfXi α n₀)⁻¹ = tau * (cfXi α (n₀ - 1))⁻¹ := by
        rw [cfXi_inv_succ_eq_mul_cfIter hα hn₀1 (h1.trans h2),
          cfIter_eq_tau_of_ones hα htail_a (by omega)]
      have hT_qn₀ : T ≤ (convDen α n₀ : ℝ) := hTs₀.trans (by exact_mod_cast h2.le)
      have hb1 : (cfXi α n₀)⁻¹ < √tau * (cfXi β s₀)⁻¹ := by
        simpa [cfXi_def, hB_qn] using (hbound (convDen α n₀ : ℝ) hT_qn₀).1
      have hb2 : (cfXi β s₀)⁻¹ < √tau * (cfXi α (n₀ - 1))⁻¹ := by
        simpa [cfXi_def, hA_ts] using (hbound (convDen β s₀ : ℝ) hTs₀).2
      have hlt_self : tau * (cfXi α (n₀ - 1))⁻¹ < tau * (cfXi α (n₀ - 1))⁻¹ := by
        calc tau * (cfXi α (n₀ - 1))⁻¹
            = (cfXi α n₀)⁻¹ := hA_step.symm
          _ < √tau * (cfXi β s₀)⁻¹ := hb1
          _ < √tau * (√tau * (cfXi α (n₀ - 1))⁻¹) := mul_lt_mul_of_pos_left hb2 sqrt_tau_pos
          _ = (√tau * √tau) * (cfXi α (n₀ - 1))⁻¹ := (mul_assoc _ _ _).symm
          _ = tau * (cfXi α (n₀ - 1))⁻¹ := by rw [sqrt_tau_mul_self]
      exact lt_irrefl _ hlt_self

/-- Pointwise deduction of linear reciprocal-difference growth from the relative
oscillation bound and the Minkowski upper bound `irrationalityMeasure ξ t ≤ 1 / t`. -/
theorem corollary_A_of_theorem_B {α β t : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (ht : 1 ≤ t)
    (hmosh : moshK * min (irrationalityMeasure α t) (irrationalityMeasure β t) ≤
      |irrationalityMeasure α t - irrationalityMeasure β t|) :
    moshK * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| := by
  set x := irrationalityMeasure α t
  set y := irrationalityMeasure β t
  have hx : 0 < x := irrationalityMeasure_pos hα ht
  have hy : 0 < y := irrationalityMeasure_pos hβ ht
  have hxy : 0 < x * y := mul_pos hx hy
  have ht_pos : 0 < t := by linarith
  have hmax : max x y ≤ 1 / t :=
    max_le (irrationalityMeasure_le_inv α ht) (irrationalityMeasure_le_inv β ht)
  have hprod_le : x * y ≤ min x y * (1 / t) := by
    rw [← min_mul_max x y]
    exact mul_le_mul_of_nonneg_left hmax (lt_min hx hy).le
  have hinv_diff : |x⁻¹ - y⁻¹| = |x - y| / (x * y) := by
    rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_sub_comm, abs_of_pos hxy]
  rw [hinv_diff, le_div_iff₀ hxy]
  have h1 : moshK * t * (x * y) ≤ moshK * t * (min x y * (1 / t)) :=
    mul_le_mul_of_nonneg_left hprod_le (mul_pos moshK_pos ht_pos).le
  have h2 : moshK * t * (min x y * (1 / t)) = moshK * min x y := by field_simp [ht_pos.ne']
  linarith

/-- Moshchevitin's linear reciprocal-difference bound: for irrational `α, β` with `α ± β ∉ ℤ`
and every `T ≥ 1`, there exists `t ≥ T` with
`moshK * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹|`. -/
theorem corollary_A {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      moshK * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| := by
  obtain ⟨t, hTt, hmosh⟩ := theorem_B hα hβ hsub hadd hT
  exact ⟨t, hTt, corollary_A_of_theorem_B hα hβ (hT.trans hTt) hmosh⟩

/-- Dubickas's unboundedness result for the integer sequence `n ↦ diffRecip α β n`:
for irrational `α, β` with `α ± β ∉ ℤ` and any bound `M : ℝ`, there exists `n ≥ 1` with
`M < |diffRecip α β n|`. -/
theorem theorem_A {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) :
    ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < |diffRecip α β (n : ℝ)| := by
  intro M
  set T : ℝ := max 1 ((|M| + 1) / moshK)
  obtain ⟨t, hTt, hlin⟩ := corollary_A hα hβ hsub hadd (T := T) (le_max_left _ _)
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans hTt
  refine ⟨⌊t⌋₊, Nat.le_floor (by exact_mod_cast ht1), ?_⟩
  rw [abs_diffRecip_eq, ← irrationalityMeasure_eq_floor α ht1,
    ← irrationalityMeasure_eq_floor β ht1]
  have hMT : |M| + 1 ≤ moshK * T := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 ((|M| + 1) / moshK)) moshK_pos.le
    rwa [mul_div_cancel₀ _ moshK_pos.ne'] at this
  have hKt : moshK * T ≤ moshK * t := mul_le_mul_of_nonneg_left hTt moshK_pos.le
  linarith [le_abs_self M]

/-- Metric/bornological unboundedness formulation for `{diffRecip α β n | 1 ≤ n}`. -/
theorem theorem_A_not_isBounded {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) :
    ¬Bornology.IsBounded ((fun n : ℕ ↦ diffRecip α β (n : ℝ)) '' {n : ℕ | 1 ≤ n}) := by
  intro hbdd
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
  obtain ⟨n, hn1, hgt⟩ := theorem_A hα hβ hsub hadd r
  have hmem : diffRecip α β (n : ℝ) ∈ Metric.closedBall (0 : ℝ) r := hr ⟨n, hn1, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem
  linarith

end MainResults

/-! ### Concrete Intended-Domain Non-Vacuity Witness `(√2, τ)` -/

section NonVacuity

private lemma sq_eq_eight_not_odd_add_sqrt_five {m : ℤ} (hm : m ≠ 0) {x : ℝ}
    (hx2 : x ^ 2 = 8) (heq : x = (m : ℝ) + √5) : False := by
  have hirr5 : Irrational √5 := Nat.Prime.irrational_sqrt (by decide)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hexp : 8 = (m : ℝ) ^ 2 + 2 * (m : ℝ) * √5 + 5 := by
    calc (8 : ℝ) = x ^ 2 := hx2.symm
      _ = ((m : ℝ) + √5) ^ 2 := by rw [heq]
      _ = (m : ℝ) ^ 2 + 2 * (m : ℝ) * √5 + √5 ^ 2 := by ring
      _ = (m : ℝ) ^ 2 + 2 * (m : ℝ) * √5 + 5 := by rw [hsq5]
  have hne : (2 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hm)
  exact hirr5.ne_rat (((3 - m ^ 2 : ℤ) : ℚ) / ((2 * m : ℤ) : ℚ)) (by
    push_cast
    rw [eq_div_iff hne]
    linarith)

/-- Concrete verification of all standing hypotheses on `(√2, τ)`: both numbers are irrational
and neither `√2 - τ` nor `√2 + τ` is an integer. -/
theorem sqrt_two_and_tau_hypotheses :
    Irrational √2 ∧ Irrational tau ∧
      (∀ k : ℤ, √2 - tau ≠ k) ∧ (∀ k : ℤ, √2 + tau ≠ k) := by
  have hsq8 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨irrational_sqrt_two, by rw [tau_def]; exact Real.goldenRatio_irrational, ?_, ?_⟩
  · intro k hk
    exact sq_eq_eight_not_odd_add_sqrt_five (m := 2 * k + 1) (by omega) hsq8
      (by rw [tau_eq] at hk; push_cast; linarith)
  · intro k hk
    have hneg8 : (-2 * √2) ^ 2 = 8 := by linarith [hsq8]
    exact sq_eq_eight_not_odd_add_sqrt_five (m := 1 - 2 * k) (by omega) hneg8
      (by rw [tau_eq] at hk; push_cast; linarith)

/-- Concrete unboundedness of `n ↦ diffRecip √2 tau n` for `n ≥ 1`. -/
theorem sqrt_two_tau_unbounded_diffRecip :
    ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < |diffRecip √2 tau (n : ℝ)| := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_two_and_tau_hypotheses
  exact theorem_A h1 h2 h3 h4

/-- Concrete specialization of Shulga's lower bound on `(√2, τ)`. -/
theorem sqrt_two_tau_shulga_lower_bound {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      shulgaC * t ≤ |(irrationalityMeasure √2 t)⁻¹ - (irrationalityMeasure tau t)⁻¹| := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_two_and_tau_hypotheses
  exact theorem_one_part_one h1 h2 h3 h4 hT

end NonVacuity

end Papers.arxiv_2104_03405
