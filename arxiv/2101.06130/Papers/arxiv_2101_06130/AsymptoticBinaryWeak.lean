module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_06130.AsymptoticBinaryExact

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Existence Thresholds for Binary Weak and Noisy Group Testing

This module formalizes Sections 5.4 (`\label{sec:as_b_weak}`) and 5.5 (`\label{sec:noisy_as}`) of
`arXiv:2101.06130v2` for binary group testing on $\mathcal{P}_n^d$ and $\mathcal{P}_n^{\le d}$
under standard Lean axioms (`\eqref{eq:Nasympt2}`, `\eqref{eq:c_t}`, `\eqref{eq:b_ex}`,
`\eqref{eq:b_ex1}`, `\eqref{eq:51dn}`).
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics MeasureTheory

private lemma binaryProfile_bounds_bin {d : ℕ} (t : BinaryLeProfile d) :
    binaryProfileP t ≤ binaryProfileM t ∧ binaryProfileM t ≤ binaryProfileL t ∧
      binaryProfileL t ≤ d ∧ binaryProfileP t < binaryProfileL t :=
  ⟨t.2.1, t.2.2.1, Nat.lt_succ_iff.mp t.1.1.2, t.2.2.2⟩

private lemma binaryLeProfile_ext_bin {d : ℕ} {x y : BinaryLeProfile d}
    (hl : binaryProfileL x = binaryProfileL y)
    (hm : binaryProfileM x = binaryProfileM y)
    (hp : binaryProfileP x = binaryProfileP y) : x = y :=
  Subtype.ext (Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext hm) (Fin.ext hp)))

private lemma triple_sum_eq_sum_binaryLeProfile_bin (d : ℕ) (g : ℕ → ℕ → ℕ → ℝ)
    (hdiag : ∀ l, g l l l = 0) :
    (∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        g l m p) =
      ∑ t : BinaryLeProfile d, g (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) := by
  let S₁ := (Finset.range (d + 1)).sigma fun l ↦
    (Finset.range (l + 1)).sigma fun m ↦ Finset.range (m + 1)
  have hflat : (∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1),
      ∑ p ∈ Finset.range (m + 1), g l m p) = ∑ x ∈ S₁, g x.1 x.2.1 x.2.2 := by
    dsimp only [S₁]
    simp_rw [fun l ↦ Finset.sum_sigma' (Finset.range (l + 1)) (fun m ↦ Finset.range (m + 1))
      (fun m p ↦ g l m p)]
    exact Finset.sum_sigma' _ _ _
  rw [hflat, ← Finset.sum_filter_add_sum_filter_not S₁ (fun x ↦ x.2.2 < x.1)]
  have hzero : (∑ x ∈ S₁.filter (fun x ↦ ¬ x.2.2 < x.1), g x.1 x.2.1 x.2.2) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
      rw [show x.2.1 = x.1 by omega, show x.2.2 = x.1 by omega, hdiag]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun x hx ↦ mkBinaryLeProfile (d := d) x.1 x.2.1 x.2.2
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (Finset.mem_filter.mp hx).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ hEq ↦ Sigma.ext
      (by simpa only [binaryProfileL_mk] using congrArg binaryProfileL hEq)
      (heq_of_eq (Sigma.ext
        (by simpa only [binaryProfileM_mk] using congrArg binaryProfileM hEq)
        (heq_of_eq (by simpa only [binaryProfileP_mk] using congrArg binaryProfileP hEq)))))
    (fun t _ ↦ by
      obtain ⟨_, _, _, _⟩ := binaryProfile_bounds_bin t
      refine ⟨⟨binaryProfileL t, ⟨binaryProfileM t, binaryProfileP t⟩⟩, ?_,
        binaryLeProfile_ext_bin (binaryProfileL_mk _ _ _ _ _ _ _)
          (binaryProfileM_mk _ _ _ _ _ _ _) (binaryProfileP_mk _ _ _ _ _ _ _)⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega)
    (fun _ _ ↦ by rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk])

private lemma eventually_pos_and_range_bin {ι : Type*} [Finite ι] {cCoeff rLim α : ι → ℝ}
    {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i) (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i,
      (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    (∀ᶠ n in atTop, ∀ i, 0 < qSeq i n) ∧
      (∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) := by
  refine ⟨Filter.eventually_all.mpr fun i ↦ ?_, Filter.eventually_all.mpr fun i ↦ ?_⟩
  · filter_upwards [(hq_asymp i).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hden : 0 < cCoeff i * (n : ℝ) ^ (α i) :=
      mul_pos (hc i) (Real.rpow_pos_of_pos (by positivity) _)
    linarith [(lt_div_iff₀ hden).mp hn]
  · have hinv0 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have htend : Tendsto (rSeq i) atTop (nhds (rLim i)) := by
      simpa using ((isLittleO_const_iff (one_ne_zero (α := ℝ))).mp
        ((hr_asymp i).trans ((isLittleO_const_iff (one_ne_zero (α := ℝ))).mpr hinv0))).add_const
        (rLim i)
    exact (htend.eventually (lt_mem_nhds (hr i).1)).and (htend.eventually (gt_mem_nhds (hr i).2))

private lemma eventually_design_bounds_bin (d : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {s : ℕ → ℕ} (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 2 * d ≤ n ∧ 1 ≤ s n ∧ s n ≤ n - d := by
  obtain ⟨C, hC⟩ := hs.bound
  filter_upwards [eventually_ge_atTop (2 * d + 1), hC,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hlam0).eventually_ge_atTop (C + 1),
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : 0 < 1 - lam)).eventually_ge_atTop (C + (d : ℝ))]
    with n hn hbd hlo_n hhi_n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le] at hbd
  have h1 : 1 ≤ s n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (s n : ℝ))
  have h2 : s n + d ≤ n := by exact_mod_cast (by linarith : (s n : ℝ) + (d : ℝ) ≤ (n : ℝ))
  exact ⟨by omega, h1, by omega⟩

private lemma finset_filter_congr_dec_bin {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) : @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  rw [Subsingleton.elim d₁ d₂]

/-! ### Section 5.4 Part 1: Optimal weak-recovery test density $\lambda = 1 - 2^{-1/d}$ -/

/-- Optimal binary weak-recovery test-size density $\lambda = 1 - 2^{-1/d}$
(Section 5.4, lines 2627–2633). -/
noncomputable def binaryWeakOptLambda (d : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ (- (1 : ℝ) / (d : ℝ))

/-- Unfolding lemma for `binaryWeakOptLambda`. -/
lemma binaryWeakOptLambda_def (d : ℕ) :
    binaryWeakOptLambda d = 1 - (2 : ℝ) ^ (- (1 : ℝ) / (d : ℝ)) := by rfl

/-- Range `(0, 1)` membership of `binaryWeakOptLambda d` for `1 ≤ d`. -/
lemma binaryWeakOptLambda_mem_Ioo {d : ℕ} (hd : 1 ≤ d) :
    0 < binaryWeakOptLambda d ∧ binaryWeakOptLambda d < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrp_pos : 0 < (2 : ℝ) ^ (- (1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hrp_lt1 : (2 : ℝ) ^ (- (1 : ℝ) / (d : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (by norm_num) hd_pos)
  rw [binaryWeakOptLambda_def]; exact ⟨by linarith, by linarith⟩

private lemma one_sub_binaryWeakOptLambda_rpow_d {d : ℕ} (hd : 1 ≤ d) :
    (1 - binaryWeakOptLambda d) ^ d = (1 / 2 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [binaryWeakOptLambda_def, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, show (- (1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 by
      field_simp [hd_pos.ne'], Real.rpow_neg_one]
  norm_num

/-- Strict optimality of $\lambda = 1 - 2^{-1/d}$ at disjoint target pairs $(d, d, 0)$:
for $d \ge 1$ and $\lambda \in (0, 1) \setminus \{1 - 2^{-1/d}\}$,
`binaryLimRatio lam d d 0 = 1/2 + 2 * ((1 - lam)^d - 1/2)^2 > 1/2` (Section 5.4, line 2630). -/
theorem binaryLimRatio_weak_disjoint_gt_half_of_ne {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (_hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ binaryWeakOptLambda d) :
    binaryLimRatio lam d d 0 = 1 / 2 + 2 * ((1 - lam) ^ d - 1 / 2) ^ 2 ∧
      (1 / 2 : ℝ) < binaryLimRatio lam d d 0 := by
  have hid : binaryLimRatio lam d d 0 = 1 / 2 + 2 * ((1 - lam) ^ d - 1 / 2) ^ 2 := by
    rw [binaryLimRatio_diag_sizes, Nat.sub_zero, two_mul d, pow_add]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hsub_ne : (1 - lam) ^ d - 1 / 2 ≠ 0 := fun h0 ↦ hne (by
    have hpow_eq : (1 - lam) ^ d = (1 - binaryWeakOptLambda d) ^ d := by
      rw [one_sub_binaryWeakOptLambda_rpow_d hd]; linarith
    have heq := (pow_left_inj₀ (by linarith : 0 ≤ 1 - lam)
      (by linarith [(binaryWeakOptLambda_mem_Ioo hd).2] : 0 ≤ 1 - binaryWeakOptLambda d)
      (by omega : d ≠ 0)).mp hpow_eq
    linarith)
  linarith [sq_pos_iff.mpr hsub_ne]

/-- Exact power formula for `binaryLimRatio (binaryWeakOptLambda d) d d p`:
$r_{d,d,p}(\lambda) = 2^{-(d - p)/d}$ for $1 \le d$ and $p \le d$ (Section 5.4, line 2634). -/
theorem binaryLimRatio_binaryWeakOptLambda_diag {d p : ℕ} (hd : 1 ≤ d) (hpd : p ≤ d) :
    binaryLimRatio (binaryWeakOptLambda d) d d p =
      (2 : ℝ) ^ (- ((d - p : ℕ) : ℝ) / (d : ℝ)) := by
  have hq_d := one_sub_binaryWeakOptLambda_rpow_d hd
  rw [binaryLimRatio_diag_sizes, hq_d, show 2 * d - p = d + (d - p) by omega, pow_add, hq_d,
    show 1 - 2 * (1 / 2 : ℝ) + 2 * ((1 / 2 : ℝ) * (1 - binaryWeakOptLambda d) ^ (d - p)) =
      (1 - binaryWeakOptLambda d) ^ (d - p) by ring,
    binaryWeakOptLambda_def, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- At $\lambda = 1 - 2^{-1/d}$, every profile $p < d$ achieves the exact same limiting ratio
$(d - p) / (-\log r_p) = d / \log 2$, so `maximizerSet` on `Fin d` is `Finset.univ`
(Section 5.4, lines 2635–2638). -/
theorem maximizerSet_binaryWeak_subsetsOfCard {d : ℕ} [NeZero d] :
    maximizerSet (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
      (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) = Finset.univ := by
  have hd : 1 ≤ d := NeZero.pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : Fin d → ℝ := fun p ↦ ((d - p.1 : ℕ) : ℝ)
  let rLim : Fin d → ℝ := fun p ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1
  have hconst : ∀ p : Fin d, α p / (- Real.log (rLim p)) = (d : ℝ) / Real.log 2 := fun p ↦ by
    have hdp_pos : (0 : ℝ) < ((d - p.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - p.1)
    dsimp only [α, rLim]
    rw [binaryLimRatio_binaryWeakOptLambda_diag hd p.2.le, Real.log_rpow two_pos]
    field_simp [hdp_pos.ne', hd_pos.ne', hlog2_pos.ne']
  have hC : leadingExpC α rLim = (d : ℝ) / Real.log 2 := by
    rw [leadingExpC_def]
    exact le_antisymm (Finset.sup'_le _ _ fun p _ ↦ (hconst p).le)
      ((hconst ⟨0, hd⟩) ▸ Finset.le_sup' (fun p : Fin d ↦ α p / (- Real.log (rLim p)))
        (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
  ext p; rw [mem_maximizerSet_iff]
  change α p / (- Real.log (rLim p)) = leadingExpC α rLim ↔ p ∈ Finset.univ
  rw [hC, hconst p]; simp

/-- Closed-form value of `leadingExpC * Real.log 2` for weak recovery on $\mathcal{P}_n^d$ at
$\lambda = 1 - 2^{-1/d}$: `leadingExpC * Real.log 2 = d`. -/
theorem leadingExpC_binaryWeak_subsetsOfCard {d : ℕ} [NeZero d] :
    leadingExpC (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) * Real.log 2 =
      (d : ℝ) := by
  have hd : 1 ≤ d := NeZero.pos d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : leadingExpC (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
      (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) =
      (d : ℝ) / Real.log 2 := by
    have h := (mem_maximizerSet_iff.mp (maximizerSet_binaryWeak_subsetsOfCard (d := d) ▸
      Finset.mem_univ (⟨0, hd⟩ : Fin d))).symm
    rw [h, Nat.sub_zero, binaryLimRatio_binaryWeakOptLambda_diag hd (Nat.zero_le d),
      Nat.sub_zero, Real.log_rpow two_pos]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    field_simp [hd_pos.ne', hlog2_pos.ne']
  rw [hC, div_mul_cancel₀ _ hlog2_pos.ne']

/-- Strict optimality of $\lambda = 1 - 2^{-1/d}$ for `leadingExpC` on $\mathcal{P}_n^d$: any
other $\lambda \in (0, 1) \setminus \{1 - 2^{-1/d}\}$ yields strictly larger leading coefficient
(Section 5.4, line 2632). -/
theorem leadingExpC_binaryWeak_subsetsOfCard_lt_of_ne {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ binaryWeakOptLambda d) :
    leadingExpC (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) <
      leadingExpC (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio lam d d p.1) := by
  have hd : 1 ≤ d := NeZero.pos d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [eq_div_of_mul_eq hlog2_pos.ne' (leadingExpC_binaryWeak_subsetsOfCard (d := d)),
    leadingExpC_def]
  have hgt_half := (binaryLimRatio_weak_disjoint_gt_half_of_ne hd hlam0 hlam1 hne).2
  have hlt1 : binaryLimRatio lam d d 0 < 1 := binaryLimRatio_lt_one hlam0 hlam1 (Nat.zero_le d) hd
  have hlog_neg_lt : - Real.log (binaryLimRatio lam d d 0) < Real.log 2 := by
    have hlog := Real.log_lt_log (by linarith) hgt_half
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog; linarith
  have hle := Finset.le_sup' (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ) /
    (- Real.log (binaryLimRatio lam d d p.1))) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  dsimp only at hle; rw [Nat.sub_zero] at hle
  exact lt_of_lt_of_le (div_lt_div_of_pos_left (by exact_mod_cast hd)
    (neg_pos.mpr (Real.log_neg (by linarith) hlt1)) hlog_neg_lt) hle

/-! ### Section 5.4 Part 2: Weak recovery constant `binaryWeakConst` (`\eqref{eq:c_t}`, `c_*`) -/

private noncomputable def binaryWeakCoeff (d : ℕ) (γ : ℝ) (p : Fin d) : ℝ :=
  (2 / γ) * (d.factorial : ℝ) * pairProfileAsympCoeff d d p.1

private lemma binaryWeakCoeff_eq {d : ℕ} (γ : ℝ) (p : Fin d) :
    binaryWeakCoeff d γ p =
      (d.factorial : ℝ) / (γ * (p.1.factorial : ℝ) * (((d - p.1).factorial : ℝ) ^ 2)) := by
  dsimp only [binaryWeakCoeff]; rw [pairProfileAsympCoeff_diag]
  have hpf : (p.1.factorial : ℝ) ≠ 0 := by positivity
  have hdpf : ((d - p.1).factorial : ℝ) ≠ 0 := by positivity
  ring

private lemma binaryWeakCoeff_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (p : Fin d) :
    0 < binaryWeakCoeff d γ p :=
  mul_pos (mul_pos (by positivity) (by positivity)) (pairProfileAsympCoeff_pos d d p.1)

/-- Asymptotic additive constant $c = c(d, \gamma)$ solving `\eqref{eq:c_t}`:
$\sum_{p = 0}^{d - 1} 2^{-c(d - p)/d} \frac{d!}{p! ((d - p)!)^2} = \gamma$.
Defined via `limitConst` on `Fin d` for $d \ge 1$ (and $0$ for $d = 0$). -/
noncomputable def binaryWeakConst (d : ℕ) (γ : ℝ) : ℝ :=
  if hd : 0 < d then
    let _ : NeZero d := ⟨hd.ne'⟩
    limitConst (fun p : Fin d ↦ (2 / γ) * (d.factorial : ℝ) * pairProfileAsympCoeff d d p.1)
      (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1)
      (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
  else 0

private lemma binaryWeakConst_eq_limitConst {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) :
    let _ : NeZero d := ⟨by omega⟩
    binaryWeakConst d γ =
      limitConst (binaryWeakCoeff d γ)
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1)
        (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ)) := by
  rw [binaryWeakConst, dite_eq_left (by omega : 0 < d)]; rfl

/-- Unfolding lemma for `binaryWeakConst` (`\eqref{eq:c_t}`). -/
lemma binaryWeakConst_def (d : ℕ) (γ : ℝ) :
    binaryWeakConst d γ =
      if hd : 0 < d then
        let _ : NeZero d := ⟨hd.ne'⟩
        limitConst (fun p : Fin d ↦ (2 / γ) * (d.factorial : ℝ) * pairProfileAsympCoeff d d p.1)
          (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1)
          (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
      else 0 := by rfl

private lemma binaryWeakSum_eq {d : ℕ} [NeZero d] (γ c : ℝ) :
    (∑ p ∈ maximizerSet (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1),
      binaryWeakCoeff d γ p *
        (binaryLimRatio (binaryWeakOptLambda d) d d p.1) ^ c) =
      (1 / γ) * ∑ p ∈ Finset.range d,
        (2 : ℝ) ^ (- c * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))) := by
  have hd : 1 ≤ d := NeZero.pos d
  rw [maximizerSet_binaryWeak_subsetsOfCard, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_range.mpr p.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun p hp ↦ ⟨⟨p, Finset.mem_range.mp hp⟩, Finset.mem_univ _, rfl⟩) fun p _ ↦ ?_
  rw [binaryWeakCoeff_eq, binaryLimRatio_binaryWeakOptLambda_diag hd p.2.le,
    ← Real.rpow_mul two_pos.le,
    show (- ((d - p.1 : ℕ) : ℝ) / (d : ℝ)) * c = - c * ((d - p.1 : ℕ) : ℝ) / (d : ℝ) by ring]
  ring

/-- Existence equation `\eqref{eq:c_t}` for `binaryWeakConst d γ` ($1 \le d$, $0 < \gamma$). -/
theorem binaryWeakConst_spec {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∑ p ∈ Finset.range d,
      (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
        ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))) = γ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  have hlim := limitConst_spec (binaryWeakCoeff_pos (d := d) hγ)
    (fun p : Fin d ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 p.2.le p.2)
    (α := fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
  rw [← binaryWeakConst_eq_limitConst hd γ, binaryWeakSum_eq] at hlim
  have hlim' := congrArg (γ * ·) hlim
  rwa [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul, mul_one] at hlim'

/-- Uniqueness of the root `binaryWeakConst d γ` of `\eqref{eq:c_t}` ($1 \le d$, $0 < \gamma$). -/
theorem binaryWeakConst_unique {d : ℕ} (hd : 1 ≤ d) {γ c : ℝ} (hγ : 0 < γ)
    (heq : ∑ p ∈ Finset.range d,
      (2 : ℝ) ^ (-c * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
        ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))) = γ) :
    c = binaryWeakConst d γ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  rw [binaryWeakConst_eq_limitConst hd γ]
  refine limitConst_unique (binaryWeakCoeff_pos (d := d) hγ)
    (fun p : Fin d ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 p.2.le p.2) ?_
  rw [binaryWeakSum_eq, heq, one_div_mul_cancel hγ.ne']

/-- Explicit weak-recovery lower-bound constant $c_* = d \log_2(d / \gamma)$ obtained by retaining
the $p = d - 1$ summand in `\eqref{eq:c_t}` (Section 5.4, line 2656). -/
noncomputable def binaryWeakLowerConst (d : ℕ) (γ : ℝ) : ℝ :=
  (d : ℝ) * Real.logb 2 ((d : ℝ) / γ)

/-- Unfolding lemma for `binaryWeakLowerConst`. -/
lemma binaryWeakLowerConst_def (d : ℕ) (γ : ℝ) :
    binaryWeakLowerConst d γ = (d : ℝ) * Real.logb 2 ((d : ℝ) / γ) := by rfl

private lemma binaryWeak_term_pred_eq {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    (2 : ℝ) ^ (- c * ((d - (d - 1) : ℕ) : ℝ) / (d : ℝ)) *
        ((d.factorial : ℝ) / (((d - 1).factorial : ℝ) * (((d - (d - 1)).factorial : ℝ) ^ 2))) =
      (2 : ℝ) ^ (- c / (d : ℝ)) * (d : ℝ) := by
  have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : d ≠ 0), Nat.cast_mul]
  have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show d - (d - 1) = 1 by omega, Nat.cast_one, Nat.factorial_one, Nat.cast_one,
    one_pow, mul_one, mul_one, hfac]
  field_simp [hfac_ne]

private lemma binaryWeakLowerConst_le_of_rpow_le {d : ℕ} (hd : 1 ≤ d) {γ c : ℝ} (hγ : 0 < γ)
    (hle : (2 : ℝ) ^ (-c / (d : ℝ)) * (d : ℝ) ≤ γ) : binaryWeakLowerConst d γ ≤ c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos two_pos _)
    (div_pos hγ hd_pos)).mpr ((le_div_iff₀ hd_pos).mpr hle)
  rw [Real.logb_rpow two_pos (by norm_num),
    show γ / (d : ℝ) = ((d : ℝ) / γ)⁻¹ by field_simp [hd_pos.ne', hγ.ne'], Real.logb_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
  have hcancel : (d : ℝ) * (-c / (d : ℝ)) = -c := by field_simp [hd_pos.ne']
  rw [binaryWeakLowerConst_def]; linarith

private lemma binaryWeakLowerConst_lt_of_rpow_lt {d : ℕ} (hd : 1 ≤ d) {γ c : ℝ} (hγ : 0 < γ)
    (hlt : (2 : ℝ) ^ (-c / (d : ℝ)) * (d : ℝ) < γ) : binaryWeakLowerConst d γ < c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos two_pos _)
    ((lt_div_iff₀ hd_pos).mpr hlt)
  rw [Real.logb_rpow two_pos (by norm_num),
    show γ / (d : ℝ) = ((d : ℝ) / γ)⁻¹ by field_simp [hd_pos.ne', hγ.ne'], Real.logb_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hd_pos
  have hcancel : (d : ℝ) * (-c / (d : ℝ)) = -c := by field_simp [hd_pos.ne']
  rw [binaryWeakLowerConst_def]; linarith

/-- Non-strict lower bound $c_* = d \log_2(d / \gamma) \le c(d, \gamma)$ for all $d \ge 1$ and
$\gamma > 0$ (equality holds at $d = 1$). -/
theorem binaryWeakLowerConst_le_binaryWeakConst {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    binaryWeakLowerConst d γ ≤ binaryWeakConst d γ := by
  have hsingle := Finset.single_le_sum (f := fun p ↦
      (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
        ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))))
    (fun p _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity))
    (Finset.mem_range.mpr (by omega : d - 1 < d))
  rw [binaryWeakConst_spec hd hγ, binaryWeak_term_pred_eq hd] at hsingle
  exact binaryWeakLowerConst_le_of_rpow_le hd hγ hsingle

/-- Strict lower bound $c_* = d \log_2(d / \gamma) < c(d, \gamma)$ for all $d \ge 2$ and
$\gamma > 0$ (Section 5.4, line 2656 and Table 1). -/
theorem binaryWeakLowerConst_lt_binaryWeakConst {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    binaryWeakLowerConst d γ < binaryWeakConst d γ := by
  have hterm0_pos : 0 < (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - 0 : ℕ) : ℝ) / (d : ℝ)) *
      ((d.factorial : ℝ) / (((0 : ℕ).factorial : ℝ) * (((d - 0).factorial : ℝ) ^ 2))) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (by positivity)
  have hsub_sum :
      (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - 0 : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / (((0 : ℕ).factorial : ℝ) * (((d - 0).factorial : ℝ) ^ 2))) +
        (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - (d - 1) : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / (((d - 1).factorial : ℝ) * (((d - (d - 1)).factorial : ℝ) ^ 2))) ≤
      ∑ p ∈ Finset.range d,
        (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : d - 1 < d)), add_comm]
    exact add_le_add_right (Finset.single_le_sum (f := fun p ↦
        (2 : ℝ) ^ (- binaryWeakConst d γ * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2))))
      (fun p _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity))
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩)) _
  rw [binaryWeakConst_spec (by omega) hγ, binaryWeak_term_pred_eq (by omega)] at hsub_sum
  exact binaryWeakLowerConst_lt_of_rpow_lt (by omega) hγ (by linarith)

/-- Exact algebraic equivalence between the asymptotic weak-recovery approximation
`\eqref{eq:b_ex}` ($N = d \log_2 n + d \log_2(d / \gamma)$) and its inversion
`\eqref{eq:b_ex1}` ($\gamma = 2^{-N/d} n d$) for $n, d, \gamma > 0$. -/
theorem binaryWeakApprox_iff_gamma_eq {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {γ N : ℝ}
    (hγ : 0 < γ) :
    N = (d : ℝ) * Real.logb 2 (n : ℝ) + binaryWeakLowerConst d γ ↔
      γ = (2 : ℝ) ^ (- N / (d : ℝ)) * (n : ℝ) * (d : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [binaryWeakLowerConst_def, ← mul_add, ← Real.logb_mul hn_pos.ne' (div_pos hd_pos hγ).ne']
  refine ⟨fun hN ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hdiv : N / (d : ℝ) = Real.logb 2 ((n : ℝ) * ((d : ℝ) / γ)) := by
      rw [hN]; field_simp [hd_pos.ne']
    have hneg : - N / (d : ℝ) = Real.logb 2 (γ / ((n : ℝ) * (d : ℝ))) := by
      rw [neg_div, hdiv, ← Real.logb_inv]; congr 1; field_simp [hn_pos.ne', hd_pos.ne', hγ.ne']
    rw [hneg, Real.rpow_logb two_pos one_lt_two.ne' (div_pos hγ (mul_pos hn_pos hd_pos))]
    field_simp [hn_pos.ne', hd_pos.ne']
  · have hdiv_eq : γ / ((n : ℝ) * (d : ℝ)) = (2 : ℝ) ^ (- N / (d : ℝ)) := by
      rw [hγ_eq]; field_simp [hn_pos.ne', hd_pos.ne']
    have hinv_eq : (n : ℝ) * ((d : ℝ) / γ) = (2 : ℝ) ^ (N / (d : ℝ)) := by
      rw [show (n : ℝ) * ((d : ℝ) / γ) = (γ / ((n : ℝ) * (d : ℝ)))⁻¹ by
          field_simp [hn_pos.ne', hd_pos.ne', hγ.ne'],
        hdiv_eq, ← Real.rpow_neg two_pos.le, neg_div, neg_neg]
    rw [hinv_eq, Real.logb_rpow two_pos one_lt_two.ne']; field_simp [hd_pos.ne']

/-! ### Section 5.4 Part 3: Weak recovery on $\mathcal{P}_n^d$ (`\eqref{eq:Nasympt2}`) -/

/-- Normalized unordered pair-weight sequence
$q_{p,n} = \frac{2}{\gamma \binom{n}{d}} Q(n, d, d, p)$ on `Fin d` for weak recovery on
$\mathcal{P}_n^d$. -/
noncomputable def binaryWeakCardQSeq (d : ℕ) (γ : ℝ) (p : Fin d) (n : ℕ) : ℝ :=
  (2 / (γ * ((subsetsOfCard n d).card : ℝ))) * (pairProfileCount n d d p.1 : ℝ)

/-- Unfolding lemma for `binaryWeakCardQSeq`. -/
lemma binaryWeakCardQSeq_def (d : ℕ) (γ : ℝ) (p : Fin d) (n : ℕ) :
    binaryWeakCardQSeq d γ p n =
      (2 / (γ * ((subsetsOfCard n d).card : ℝ))) * (pairProfileCount n d d p.1 : ℝ) := by rfl

private lemma binaryWeakCardQSeq_asymp (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (p : Fin d) :
    Tendsto (fun n : ℕ ↦ binaryWeakCardQSeq d γ p n /
        (binaryWeakCoeff d γ p * (n : ℝ) ^ (((d - p.1 : ℕ) : ℝ))))
      atTop (nhds 1) := by
  have hcard : Tendsto (fun n : ℕ ↦ ((subsetsOfCard n d).card : ℝ) /
      ((n : ℝ) ^ d / (d.factorial : ℝ))) atTop (nhds 1) :=
    (choose_div_pow_tendsto_one d).congr fun n ↦ by rw [card_subsetsOfCard]
  have hdiv := (pairProfileCount_div_tendsto_one p.2.le le_rfl p.2).div hcard one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hdn : d ≤ n := le_of_max_le_left hn; have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hcard_ne : ((subsetsOfCard n d).card : ℝ) ≠ 0 := by
    rw [card_subsetsOfCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  have hc_ne : pairProfileAsympCoeff d d p.1 ≠ 0 := (pairProfileAsympCoeff_pos d d p.1).ne'
  have hpow : (n : ℝ) ^ (d + d - p.1) = (n : ℝ) ^ d * (n : ℝ) ^ (d - p.1) := by
    rw [← pow_add]; congr 1; omega
  dsimp only [Pi.div_apply]; rw [binaryWeakCardQSeq_def, binaryWeakCoeff, Real.rpow_natCast, hpow]
  have hnd_ne : (n : ℝ) ^ d ≠ 0 := by positivity
  have hndp_ne : (n : ℝ) ^ (d - p.1) ≠ 0 := by positivity
  field_simp [hγ.ne', hcard_ne, hdf_ne, hc_ne, hnd_ne, hndp_ne]

private lemma binaryWeakCard_setup {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    0 < binaryWeakOptLambda d ∧ binaryWeakOptLambda d < 1 ∧
      (∀ p : Fin d, 0 < binaryWeakCoeff d γ p) ∧
      (∀ p : Fin d, 0 < binaryLimRatio (binaryWeakOptLambda d) d d p.1 ∧
        binaryLimRatio (binaryWeakOptLambda d) d d p.1 < 1) ∧
      (∀ p : Fin d, (fun n : ℕ ↦ binaryCardRSeq d s p n -
        binaryLimRatio (binaryWeakOptLambda d) d d p.1) =o[atTop]
          (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) ∧
      (∀ᶠ n in atTop, ∀ p : Fin d, 0 < binaryWeakCardQSeq d γ p n) ∧
      (∀ᶠ n in atTop, ∀ p : Fin d, 0 < binaryCardRSeq d s p n ∧ binaryCardRSeq d s p n < 1) := by
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  have hc : ∀ p : Fin d, 0 < binaryWeakCoeff d γ p := fun p ↦ binaryWeakCoeff_pos hγ p
  have hr : ∀ p : Fin d, 0 < binaryLimRatio (binaryWeakOptLambda d) d d p.1 ∧
      binaryLimRatio (binaryWeakOptLambda d) d d p.1 < 1 :=
    fun p ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 p.2.le p.2
  have hr_asymp : ∀ p : Fin d, (fun n : ℕ ↦ binaryCardRSeq d s p n -
      binaryLimRatio (binaryWeakOptLambda d) d d p.1) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun p ↦ (isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs p.2).congr
      (fun n ↦ by rw [binaryCardRSeq_def]) (fun _ ↦ rfl)
  obtain ⟨hq_pos, hr_range⟩ :=
    eventually_pos_and_range_bin hc hr (binaryWeakCardQSeq_asymp d hγ) hr_asymp
  exact ⟨hlam0, hlam1, hc, hr, hr_asymp, hq_pos, hr_range⟩

private lemma gammaStar_binary_subsetsOfCard_eq_mul_thresholdSum {n d : ℕ} (hd : d ≤ n) {γ : ℝ}
    (hγ : γ ≠ 0) {s : ℕ → ℕ} (hs : s n ≤ n) (N : ℕ) :
    gammaStar binaryTestFun (subsetsOfCard n d) (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) N =
      γ * thresholdSum (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n (N : ℝ) := by
  have hchoose_ne : ((subsetsOfCard n d).card : ℝ) ≠ 0 := by
    rw [card_subsetsOfCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  rw [gammaStar_uniform_eq_of_decidableEq binaryTestFun (subsetsOfCard n d)
      (subsetsOfCard_nonempty hd) (Measure.uniformOfFinset (subsetsOfCard n (s n))) N,
    sym2_sum_collisionProb_binaryTestFun_subsetsOfCard_explicit hd hs N, thresholdSum_def,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [binaryWeakCardQSeq_def, binaryCardRSeq_def, Real.rpow_natCast, qNormBinary_of_ne (by omega),
    show (n : ℤ) - d - d + p.1 = (n : ℤ) - 2 * d + p.1 by ring,
    show 1 - ((intChoose ((n : ℤ) - d) (s n) : ℝ) + (intChoose ((n : ℤ) - d) (s n) : ℝ) -
        2 * (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ) =
      1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ) by ring]
  field_simp [hγ, hchoose_ne]

/-- Non-asymptotic identity equating `thresholdN (gammaStar ...)` on $\mathcal{P}_n^d$ to
`thresholdNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n`. -/
theorem thresholdN_gammaStar_binaryWeak_subsetsOfCard_eq_thresholdNat {n d : ℕ} (hd : d ≤ n)
    {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ} (hs : s n ≤ n) :
    thresholdN (gammaStar binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
      thresholdNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n := by
  rw [thresholdN_def, thresholdNat_def]; congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [gammaStar_binary_subsetsOfCard_eq_mul_thresholdSum hd hγ.ne' hs N]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Non-asymptotic identity equating `thresholdN (gammaStarMin ...)` on $\mathcal{P}_n^d$
(`0 < γ ≤ 1`) to `thresholdNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n`. -/
theorem thresholdN_gammaStarMin_binaryWeak_subsetsOfCard_eq_thresholdNat {n d : ℕ} (hd : d ≤ n)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℕ → ℕ} (hs : s n ≤ n) :
    thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
      thresholdNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n := by
  rw [← thresholdN_gammaStar_binaryWeak_subsetsOfCard_eq_thresholdNat hd hγ0 hs,
    thresholdN_def, thresholdN_def]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [gammaStarMin_binaryTestFun_subsetsOfCard hd (s n) N,
    gammaStar_binaryTestFun_subsetsOfCard hd (s n) N, min_lt_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) id, Or.inr⟩

/-- Asymptotic expansion `\eqref{eq:Nasympt2}` for binary weak recovery on $\mathcal{P}_n^d$
($1 \le d$, $0 < \gamma$, $s(n) = (1 - 2^{-1/d})n + O(1)$):
$M_\gamma(n) = d \log_2 n + c(d, \gamma) + o(1)$. -/
theorem tendsto_thresholdReal_binaryWeak_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        thresholdReal (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n -
          ((d : ℝ) * Real.logb 2 (n : ℝ) + binaryWeakConst d γ))
      atTop (nhds 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, _, hc, hr, hr_asymp, hq_pos, hr_range⟩ := binaryWeakCard_setup hd hγ hs
  have hmain := tendsto_thresholdReal_sub hc hr ⟨⟨0, hd⟩, by
    rw [Nat.sub_zero]; exact_mod_cast hd⟩ hq_pos hr_range (binaryWeakCardQSeq_asymp d hγ) hr_asymp
  have hc_eq := binaryWeakConst_eq_limitConst hd γ; dsimp only at hc_eq
  refine hmain.congr fun n ↦ ?_
  rw [hc_eq, Real.logb, show (d : ℝ) * (Real.log (n : ℝ) / Real.log 2) =
      ((d : ℝ) / Real.log 2) * Real.log (n : ℝ) by ring,
    ← eq_div_of_mul_eq (Real.log_pos one_lt_two).ne'
      (leadingExpC_binaryWeak_subsetsOfCard (d := d))]

/-- Direct bridge from `thresholdN (gammaStar ...)` on $\mathcal{P}_n^d$ to
$\lfloor M_\gamma(n) \rfloor + 1$ eventually as $n \to \infty$
(Section 5.4 `\eqref{eq:Nasympt2}`). -/
theorem eventually_thresholdN_binaryWeak_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      thresholdN (gammaStar binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
        Nat.floor (thresholdReal (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n) + 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hlam0, hlam1, hc, hr, hr_asymp, hq_pos, hr_range⟩ := binaryWeakCard_setup hd hγ hs
  filter_upwards [eventually_thresholdNat_eq_floor_add_one hc hr
      ⟨⟨0, hd⟩, by rw [Nat.sub_zero]; exact_mod_cast hd⟩ hq_pos hr_range
      (binaryWeakCardQSeq_asymp d hγ) hr_asymp,
    eventually_design_bounds_bin d hlam0 hlam1 hs] with n hfl ⟨_, _, _⟩
  rw [thresholdN_gammaStar_binaryWeak_subsetsOfCard_eq_thresholdNat (by omega) hγ (by omega), hfl]

/-- Direct bridge from `thresholdN (gammaStarMin ...)` on $\mathcal{P}_n^d$ (`0 < γ ≤ 1`) to
$\lfloor M_\gamma(n) \rfloor + 1$ eventually as $n \to \infty$
(Section 5.4 `\eqref{eq:Nasympt2}`). -/
theorem eventually_thresholdN_gammaStarMin_binaryWeak_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
        Nat.floor (thresholdReal (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) n) + 1 := by
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  filter_upwards [eventually_thresholdN_binaryWeak_subsetsOfCard hd hγ0 hs,
    eventually_design_bounds_bin d hlam0 hlam1 hs] with n hev ⟨_, _, _⟩
  rw [thresholdN_gammaStarMin_binaryWeak_subsetsOfCard_eq_thresholdNat (by omega) hγ0 hγ1
      (by omega),
    ← thresholdN_gammaStar_binaryWeak_subsetsOfCard_eq_thresholdNat (by omega) hγ0 (by omega), hev]

/-! ### Section 5.4 Part 4: Weak recovery on $\mathcal{P}_n^{\le d}$ (`BinaryLeProfile d`) -/

/-- Normalized unordered pair-weight sequence
$q_{(l,m,p),n} = \frac{2}{\gamma |\mathcal{P}_n^{\le d}|} Q(n, l, m, p)$ on
`BinaryLeProfile d`. -/
noncomputable def binaryWeakLeQSeq (d : ℕ) (γ : ℝ) (t : BinaryLeProfile d) (n : ℕ) : ℝ :=
  (2 / (γ * ((subsetsLeCard n d).card : ℝ))) *
    (pairProfileCount n (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) : ℝ)

/-- Unfolding lemma for `binaryWeakLeQSeq`. -/
lemma binaryWeakLeQSeq_def (d : ℕ) (γ : ℝ) (t : BinaryLeProfile d) (n : ℕ) :
    binaryWeakLeQSeq d γ t n =
      (2 / (γ * ((subsetsLeCard n d).card : ℝ))) *
        (pairProfileCount n (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) : ℝ) := by
  rfl

private noncomputable def binaryWeakLeCoeff (d : ℕ) (γ : ℝ) (t : BinaryLeProfile d) : ℝ :=
  (2 / γ) * (d.factorial : ℝ) *
    pairProfileAsympCoeff (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)

private noncomputable def binaryWeakLeAlpha {d : ℕ} (t : BinaryLeProfile d) : ℝ :=
  ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) - (d : ℝ)

private lemma binaryWeakLeCoeff_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (t : BinaryLeProfile d) :
    0 < binaryWeakLeCoeff d γ t :=
  mul_pos (mul_pos (by positivity) (by positivity)) (pairProfileAsympCoeff_pos _ _ _)

/-- For $d \ge 1$ and $\lambda = 1 - 2^{-1/d}$, the maximizing profile set $\mathcal{J}$ on
`BinaryLeProfile d` consists precisely of the $d$ profiles $(d, d, p)$ with $p < d$
(Section 5.4, line 2641). -/
theorem maximizerSet_binaryWeak_subsetsLeCard {d : ℕ} (hd : 1 ≤ d) :
    let j₀ : BinaryLeProfile d := mkBinaryLeProfile d d 0 le_rfl (Nat.zero_le d) le_rfl hd
    have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
    maximizerSet
      (fun t : BinaryLeProfile d ↦
        ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) - (d : ℝ))
      (fun t : BinaryLeProfile d ↦
        binaryLimRatio (binaryWeakOptLambda d)
          (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) =
      Finset.univ.filter (fun t : BinaryLeProfile d ↦
        binaryProfileL t = d ∧ binaryProfileM t = d) := by
  intro j₀; dsimp only
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  let q : ℝ := 1 - binaryWeakOptLambda d
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hqd : q ^ d = 1 / 2 := one_sub_binaryWeakOptLambda_rpow_d hd
  let α : BinaryLeProfile d → ℝ :=
    fun t ↦ ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) - (d : ℝ)
  let rLim : BinaryLeProfile d → ℝ :=
    fun t ↦ binaryLimRatio (binaryWeakOptLambda d)
      (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)
  have hval_diag : ∀ t : BinaryLeProfile d, binaryProfileL t = d → binaryProfileM t = d →
      α t / (- Real.log (rLim t)) = (d : ℝ) / Real.log 2 := fun t hl hm ↦ by
    obtain ⟨_, _, _, hpl⟩ := binaryProfile_bounds_bin t
    have hdp_pos : (0 : ℝ) < ((d - binaryProfileP t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < d - binaryProfileP t)
    dsimp only [α, rLim]
    rw [hl, hm, show d + d - binaryProfileP t = d + (d - binaryProfileP t) by omega,
      Nat.cast_add, add_sub_cancel_left, binaryLimRatio_binaryWeakOptLambda_diag hd (by omega),
      Real.log_rpow two_pos]
    field_simp [hdp_pos.ne', hd_pos.ne', hlog2_pos.ne']
  have hlt_off : ∀ t : BinaryLeProfile d, ¬ (binaryProfileL t = d ∧ binaryProfileM t = d) →
      α t / (- Real.log (rLim t)) < (d : ℝ) / Real.log 2 := fun t hnot ↦ by
    obtain ⟨hpm, hml, hld, hpl⟩ := binaryProfile_bounds_bin t
    have hm_lt : binaryProfileM t < d := by omega
    have hr_pos : 0 < rLim t := binaryLimRatio_pos hlam0 hlam1 hpm
    have hr_lt1 : rLim t < 1 := binaryLimRatio_lt_one hlam0 hlam1 hpm hpl
    have hlog_pos : 0 < - Real.log (rLim t) := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
    have hqm_gt : (1 / 2 : ℝ) < q ^ binaryProfileM t :=
      hqd ▸ pow_lt_pow_right_of_lt_one₀ hq0 hq1 hm_lt
    have hql_ge : (1 / 2 : ℝ) ≤ q ^ binaryProfileL t :=
      hqd ▸ pow_le_pow_of_le_one hq0.le hq1.le hld
    have hr_lt_2q : rLim t < 2 * q ^ (binaryProfileL t + binaryProfileM t - binaryProfileP t) := by
      dsimp only [rLim]; rw [binaryLimRatio_def]; change 1 - q ^ _ - q ^ _ + 2 * q ^ _ < _; linarith
    by_cases hk : binaryProfileL t + binaryProfileM t - binaryProfileP t ≤ d
    · have hα_le : α t ≤ 0 := by
        have : ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hk
        dsimp only [α]; linarith
      exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hα_le hlog_pos.le)
        (div_pos hd_pos hlog2_pos)
    · let a : ℕ := binaryProfileL t + binaryProfileM t - binaryProfileP t - d
      have ha_pos : 0 < a := by dsimp only [a]; omega
      have hk_eq : binaryProfileL t + binaryProfileM t - binaryProfileP t = d + a := by
        dsimp only [a]; omega
      have hα_eq : α t = (a : ℝ) := by
        dsimp only [α]; rw [hk_eq, Nat.cast_add, add_sub_cancel_left]
      have h2q_eq : 2 * q ^ (binaryProfileL t + binaryProfileM t - binaryProfileP t) =
          (2 : ℝ) ^ (- (a : ℝ) / (d : ℝ)) := by
        rw [hk_eq, pow_add, hqd, show 2 * ((1 / 2 : ℝ) * q ^ a) = q ^ a by ring]
        dsimp only [q]
        rw [binaryWeakOptLambda_def, sub_sub_cancel, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hlog_gt : (a : ℝ) / (d : ℝ) * Real.log 2 < - Real.log (rLim t) := by
        have hlt := Real.log_lt_log hr_pos (h2q_eq ▸ hr_lt_2q)
        rw [Real.log_rpow two_pos] at hlt
        linarith [show (- (a : ℝ) / (d : ℝ)) * Real.log 2 = - ((a : ℝ) / (d : ℝ) * Real.log 2) by
          ring]
      calc α t / (- Real.log (rLim t)) = (a : ℝ) / (- Real.log (rLim t)) := by rw [hα_eq]
        _ < (a : ℝ) / ((a : ℝ) / (d : ℝ) * Real.log 2) :=
            div_lt_div_of_pos_left (Nat.cast_pos.mpr ha_pos)
              (mul_pos (div_pos (Nat.cast_pos.mpr ha_pos) hd_pos) hlog2_pos) hlog_gt
        _ = (d : ℝ) / Real.log 2 := by
            field_simp [(Nat.cast_pos.mpr ha_pos).ne', hd_pos.ne', hlog2_pos.ne']
  have hC : leadingExpC α rLim = (d : ℝ) / Real.log 2 := by
    rw [leadingExpC_def]
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_) ?_
    · by_cases ht : binaryProfileL t = d ∧ binaryProfileM t = d
      · exact (hval_diag t ht.1 ht.2).le
      · exact (hlt_off t ht).le
    · have hle := Finset.le_sup' (fun t : BinaryLeProfile d ↦ α t / (- Real.log (rLim t)))
        (Finset.mem_univ j₀)
      rwa [hval_diag j₀ (binaryProfileL_mk _ _ _ _ _ _ _) (binaryProfileM_mk _ _ _ _ _ _ _)] at hle
  ext t; rw [mem_maximizerSet_iff, Finset.mem_filter]
  change α t / (- Real.log (rLim t)) = leadingExpC α rLim ↔ _
  rw [hC]
  refine ⟨fun heq ↦ ⟨Finset.mem_univ t, ?_⟩, fun ⟨_, h1, h2⟩ ↦ hval_diag t h1 h2⟩
  by_contra hnot; exact (hlt_off t hnot).ne heq

private lemma binaryWeakLeQSeq_asymp (d : ℕ) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (t : BinaryLeProfile d) :
    Tendsto (fun n : ℕ ↦ binaryWeakLeQSeq d γ t n /
        (binaryWeakLeCoeff d γ t * (n : ℝ) ^ (binaryWeakLeAlpha t)))
      atTop (nhds 1) := by
  obtain ⟨hpm, hml, _, hpl⟩ := binaryProfile_bounds_bin t
  have hdiv := (pairProfileCount_div_tendsto_one hpm hml hpl).div
    (subsetsLeCard_card_div_tendsto_one hd) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hdn : d ≤ n := le_of_max_le_left hn; have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hcard_ne : ((subsetsLeCard n d).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subsetsLeCard_nonempty n d).card_pos.ne'
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  have hc_ne : pairProfileAsympCoeff (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) ≠ 0 :=
    (pairProfileAsympCoeff_pos _ _ _).ne'
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow : (n : ℝ) ^ (binaryWeakLeAlpha t) =
      (n : ℝ) ^ (binaryProfileL t + binaryProfileM t - binaryProfileP t) / (n : ℝ) ^ d := by
    dsimp only [binaryWeakLeAlpha]; rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_natCast]
  dsimp only [Pi.div_apply]
  rw [binaryWeakLeQSeq_def, binaryWeakLeCoeff, hpow,
    show ((n : ℝ) ^ (binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ)) =
      (n : ℝ) ^ (binaryProfileL t + binaryProfileM t - binaryProfileP t) from rfl]
  field_simp [hγ.ne', hcard_ne, hdf_ne, hc_ne, hnd_pos.ne']

private lemma limitConst_binaryWeak_subsetsLeCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    let j₀ : BinaryLeProfile d := mkBinaryLeProfile d d 0 le_rfl (Nat.zero_le d) le_rfl hd
    have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
    limitConst (binaryWeakLeCoeff d γ)
      (fun t : BinaryLeProfile d ↦
        binaryLimRatio (binaryWeakOptLambda d)
          (binaryProfileL t) (binaryProfileM t) (binaryProfileP t))
      binaryWeakLeAlpha = binaryWeakConst d γ := by
  intro j₀; dsimp only
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  symm
  refine limitConst_unique (binaryWeakLeCoeff_pos hγ)
    (fun t : BinaryLeProfile d ↦ binaryLimRatio_mem_Ioo hlam0 hlam1
      (binaryProfile_bounds_bin t).1 (binaryProfile_bounds_bin t).2.2.2) ?_
  have hJ : maximizerSet binaryWeakLeAlpha
      (fun t : BinaryLeProfile d ↦ binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) =
      Finset.univ.filter (fun t : BinaryLeProfile d ↦
        binaryProfileL t = d ∧ binaryProfileM t = d) := maximizerSet_binaryWeak_subsetsLeCard hd
  rw [hJ]
  have hbij : (∑ t ∈ Finset.univ.filter (fun t : BinaryLeProfile d ↦
        binaryProfileL t = d ∧ binaryProfileM t = d),
      binaryWeakLeCoeff d γ t * (binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) ^ (binaryWeakConst d γ)) =
      ∑ p ∈ Finset.range d, (1 / γ) *
        ((2 : ℝ) ^ (- binaryWeakConst d γ * ((d - p : ℕ) : ℝ) / (d : ℝ)) *
          ((d.factorial : ℝ) / ((p.factorial : ℝ) * (((d - p).factorial : ℝ) ^ 2)))) := by
    refine Finset.sum_bij (fun t _ ↦ binaryProfileP t)
      (fun t ht ↦ Finset.mem_range.mpr (by
        have hpl := (binaryProfile_bounds_bin t).2.2.2
        rwa [(Finset.mem_filter.mp ht).2.1] at hpl))
      (fun t₁ ht₁ t₂ ht₂ hp ↦ by
        have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
        exact binaryLeProfile_ext_bin (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) hp)
      (fun p hp ↦ ⟨mkBinaryLeProfile d d p le_rfl (Finset.mem_range.mp hp).le le_rfl
          (Finset.mem_range.mp hp),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, binaryProfileL_mk _ _ _ _ _ _ _,
          binaryProfileM_mk _ _ _ _ _ _ _⟩, binaryProfileP_mk _ _ _ _ _ _ _⟩)
      (fun t ht ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
        have hpd : binaryProfileP t ≤ d := by
          have := (binaryProfile_bounds_bin t).2.2.2; omega
        dsimp only [binaryWeakLeCoeff]
        rw [h1, h2, pairProfileAsympCoeff_diag,
          binaryLimRatio_binaryWeakOptLambda_diag hd hpd, ← Real.rpow_mul two_pos.le,
          show (- ((d - binaryProfileP t : ℕ) : ℝ) / (d : ℝ)) * binaryWeakConst d γ =
            - binaryWeakConst d γ * ((d - binaryProfileP t : ℕ) : ℝ) / (d : ℝ) by ring]
        have hpf : ((binaryProfileP t).factorial : ℝ) ≠ 0 := by positivity
        have hdpf : (((d - binaryProfileP t).factorial : ℝ)) ≠ 0 := by positivity
        ring)
  rw [hbij, ← Finset.mul_sum, binaryWeakConst_spec hd hγ, one_div_mul_cancel hγ.ne']

private lemma binaryWeakLe_setup {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    0 < binaryWeakOptLambda d ∧ binaryWeakOptLambda d < 1 ∧
      (∀ t : BinaryLeProfile d, 0 < binaryWeakLeCoeff d γ t) ∧
      (∀ t : BinaryLeProfile d,
        0 < binaryLimRatio (binaryWeakOptLambda d)
          (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) ∧
        binaryLimRatio (binaryWeakOptLambda d)
          (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) < 1) ∧
      (∀ t : BinaryLeProfile d, (fun n : ℕ ↦ binaryLeRSeq d s t n -
        binaryLimRatio (binaryWeakOptLambda d)
          (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) =o[atTop]
          (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) ∧
      (∀ᶠ n in atTop, ∀ t : BinaryLeProfile d, 0 < binaryWeakLeQSeq d γ t n) ∧
      (∀ᶠ n in atTop, ∀ t : BinaryLeProfile d,
        0 < binaryLeRSeq d s t n ∧ binaryLeRSeq d s t n < 1) := by
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  have hc : ∀ t : BinaryLeProfile d, 0 < binaryWeakLeCoeff d γ t :=
    fun t ↦ binaryWeakLeCoeff_pos hγ t
  have hr : ∀ t : BinaryLeProfile d,
      0 < binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) ∧
      binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) < 1 :=
    fun t ↦ binaryLimRatio_mem_Ioo hlam0 hlam1
      (binaryProfile_bounds_bin t).1 (binaryProfile_bounds_bin t).2.2.2
  have hr_asymp : ∀ t : BinaryLeProfile d, (fun n : ℕ ↦ binaryLeRSeq d s t n -
      binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun t ↦ (isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs
      (binaryProfile_bounds_bin t).2.2.2).congr (fun n ↦ by rw [binaryLeRSeq_def]) (fun _ ↦ rfl)
  obtain ⟨hq_pos, hr_range⟩ :=
    eventually_pos_and_range_bin hc hr (binaryWeakLeQSeq_asymp d hd hγ) hr_asymp
  exact ⟨hlam0, hlam1, hc, hr, hr_asymp, hq_pos, hr_range⟩

private lemma gammaStar_binary_subsetsLeCard_eq_mul_thresholdSum {n d : ℕ} (hd : d ≤ n) {γ : ℝ}
    (hγ : γ ≠ 0) {s : ℕ → ℕ} (hs : s n ≤ n) {N : ℕ} (hN : 1 ≤ N) :
    gammaStar binaryTestFun (subsetsLeCard n d) (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) N =
      γ * thresholdSum (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n (N : ℝ) := by
  have hcard_ne : ((subsetsLeCard n d).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subsetsLeCard_nonempty n d).card_pos.ne'
  rw [gammaStar_uniform_eq_of_decidableEq binaryTestFun (subsetsLeCard n d)
      (subsetsLeCard_nonempty n d) (Measure.uniformOfFinset (subsetsOfCard n (s n))) N,
    sym2_sum_collisionProb_binaryTestFun_subsetsLeCard hd hs hN,
    triple_sum_eq_sum_binaryLeProfile_bin d
      (fun l m p ↦ (pairProfileCount n l m p : ℝ) * (qNormBinary n (s n) l m p) ^ N)
      (fun l ↦ by rw [qNormBinary_diag, zero_pow (by omega), mul_zero]),
    thresholdSum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [binaryWeakLeQSeq_def, binaryLeRSeq_def, Real.rpow_natCast]
  field_simp [hγ, hcard_ne]

/-- Non-asymptotic identity equating `thresholdN (gammaStar ...)` on $\mathcal{P}_n^{\le d}$ to
`thresholdNat (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n`. -/
theorem thresholdN_gammaStar_binaryWeak_subsetsLeCard_eq_thresholdNat {n d : ℕ} (hd : d ≤ n)
    {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ} (hs : s n ≤ n) :
    thresholdN (gammaStar binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
      thresholdNat (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n := by
  rw [thresholdN_def, thresholdNat_def]; congr 1; ext N; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hN1 ↦ ?_
  rw [gammaStar_binary_subsetsLeCard_eq_mul_thresholdSum hd hγ.ne' hs hN1]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma binaryWeakLe_j0_witness {d : ℕ} (hd : 1 ≤ d) :
    let j₀ : BinaryLeProfile d := mkBinaryLeProfile d d 0 le_rfl (Nat.zero_le d) le_rfl hd
    0 < binaryWeakLeAlpha j₀ := by
  dsimp only [binaryWeakLeAlpha]
  rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk, Nat.sub_zero,
    show d + d = 2 * d by omega, Nat.cast_mul, Nat.cast_two]
  linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]

/-- Asymptotic expansion `\eqref{eq:Nasympt2}` for binary weak recovery on $\mathcal{P}_n^{\le d}$
($1 \le d$, $0 < \gamma$, $s(n) = (1 - 2^{-1/d})n + O(1)$):
$M_\gamma(n) = d \log_2 n + c(d, \gamma) + o(1)$ with the SAME constant `binaryWeakConst d γ`. -/
theorem tendsto_thresholdReal_binaryWeak_subsetsLeCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        thresholdReal (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n -
          ((d : ℝ) * Real.logb 2 (n : ℝ) + binaryWeakConst d γ))
      atTop (nhds 0) := by
  let j₀ : BinaryLeProfile d := mkBinaryLeProfile d d 0 le_rfl (Nat.zero_le d) le_rfl hd
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  obtain ⟨_, _, hc, hr, hr_asymp, hq_pos, hr_range⟩ := binaryWeakLe_setup hd hγ hs
  have hmain := tendsto_thresholdReal_sub hc hr ⟨j₀, binaryWeakLe_j0_witness hd⟩
    hq_pos hr_range (binaryWeakLeQSeq_asymp d hd hγ) hr_asymp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj₀_mem : j₀ ∈ maximizerSet binaryWeakLeAlpha
      (fun t : BinaryLeProfile d ↦ binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) := by
    change j₀ ∈ maximizerSet (fun t : BinaryLeProfile d ↦
        ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) - (d : ℝ))
      (fun t : BinaryLeProfile d ↦ binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t))
    rw [maximizerSet_binaryWeak_subsetsLeCard hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, binaryProfileL_mk _ _ _ _ _ _ _,
      binaryProfileM_mk _ _ _ _ _ _ _⟩
  have hlead : leadingExpC binaryWeakLeAlpha
      (fun t : BinaryLeProfile d ↦ binaryLimRatio (binaryWeakOptLambda d)
        (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) = (d : ℝ) / Real.log 2 := by
    have h := (mem_maximizerSet_iff.mp hj₀_mem).symm; dsimp only [binaryWeakLeAlpha, j₀] at h
    rw [h, binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk, Nat.sub_zero,
      show d + d = 2 * d by omega, Nat.cast_mul, Nat.cast_two,
      binaryLimRatio_binaryWeakOptLambda_diag hd (Nat.zero_le d), Nat.sub_zero,
      Real.log_rpow two_pos]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    field_simp [hd_pos.ne', hlog2_pos.ne']; ring
  have hc_eq := limitConst_binaryWeak_subsetsLeCard hd hγ; dsimp only at hc_eq
  refine hmain.congr fun n ↦ ?_
  rw [hlead, hc_eq, Real.logb]; ring

/-- Direct bridge from `thresholdN (gammaStar ...)` on $\mathcal{P}_n^{\le d}$ to
$\lfloor M_\gamma(n) \rfloor + 1$ eventually as $n \to \infty$
(Section 5.4 `\eqref{eq:Nasympt2}`). -/
theorem eventually_thresholdN_binaryWeak_subsetsLeCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      thresholdN (gammaStar binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
        Nat.floor (thresholdReal (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n) + 1 := by
  let j₀ : BinaryLeProfile d := mkBinaryLeProfile d d 0 le_rfl (Nat.zero_le d) le_rfl hd
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  obtain ⟨hlam0, hlam1, hc, hr, hr_asymp, hq_pos, hr_range⟩ := binaryWeakLe_setup hd hγ hs
  filter_upwards [eventually_thresholdNat_eq_floor_add_one hc hr ⟨j₀, binaryWeakLe_j0_witness hd⟩
      hq_pos hr_range (binaryWeakLeQSeq_asymp d hd hγ) hr_asymp,
    eventually_design_bounds_bin d hlam0 hlam1 hs] with n hfl ⟨_, _, _⟩
  rw [thresholdN_gammaStar_binaryWeak_subsetsLeCard_eq_thresholdNat (by omega) hγ (by omega), hfl]

private lemma thresholdN_gammaStarMin_subsetsOfCard_le_subsetsLeCard_of_mul {n d s : ℕ}
    (hd : d ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ n - d) {γ : ℝ} (hγ : 0 < γ) :
    let qCard := ((subsetsOfCard n d).card : ℝ)
    let qLe := ((subsetsLeCard n d).card : ℝ)
    thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s))) (γ * qLe / qCard) ≤
      thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s))) γ := by
  intro qCard qLe
  have hsn : s ≤ n := le_trans hs2 (Nat.sub_le n d)
  have hcard_pos : 0 < qCard := by
    dsimp only [qCard]; rw [card_subsetsOfCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hle_pos : 0 < qLe := by
    dsimp only [qLe]; exact Nat.cast_pos.mpr (subsetsLeCard_nonempty n d).card_pos
  have hle_tot : ∀ N : ℕ,
      (qCard / qLe) * gammaStarMin binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
        gammaStarMin binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n s)) N := fun N ↦ by
    rw [gammaStarMin_def, gammaStarMin_def, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun T₁ ↦
        (Measure.uniformOfFinset (subsetsLeCard n d)).real {T₁} * min 1
          (∑ T₂ ∈ (subsetsLeCard n d).erase T₁,
            (collisionProb binaryTestFun (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N))
        (fun T hT ↦ mem_subsetsLeCard.mpr (mem_subsetsOfCard.mp hT).le)
        (fun _ _ _ ↦ mul_nonneg measureReal_nonneg (le_min zero_le_one
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (collisionProb_nonneg _ _ _ _) _))))
    refine Finset.sum_le_sum fun T₁ hT₁ ↦ ?_
    have hm1 : (Measure.uniformOfFinset (subsetsOfCard n d)).real {T₁} = qCard⁻¹ := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hm2 : (Measure.uniformOfFinset (subsetsLeCard n d)).real {T₁} = qLe⁻¹ := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
        (mem_subsetsLeCard.mpr (mem_subsetsOfCard.mp hT₁).le),
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hm1, hm2, ← mul_assoc, show (qCard / qLe) * qCard⁻¹ = qLe⁻¹ by
      field_simp [hcard_pos.ne', hle_pos.ne']]
    refine mul_le_mul_of_nonneg_left (min_le_min (le_refl 1) ?_) (inv_nonneg.mpr hle_pos.le)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T₂ hT₂ ↦ ?_)
      (fun _ _ _ ↦ pow_nonneg (collisionProb_nonneg _ _ _ _) _)
    rw [Finset.mem_erase] at hT₂ ⊢
    exact ⟨hT₂.1, mem_subsetsLeCard.mpr (mem_subsetsOfCard.mp hT₂.2).le⟩
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  obtain ⟨N₀_ge, hN₀_lt⟩ := thresholdN_spec (exists_gammaStarMin_lt_of_isSolvableSearch
    (Measure.uniformOfFinset (subsetsLeCard n d))
    (isSolvableSearch_binaryTestFun_subsetsLeCard hs1 hs2)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn) hγ)
  refine thresholdN_le N₀_ge ?_
  have hmul2 := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (hle_tot _) hN₀_lt) (div_pos hle_pos hcard_pos)
  rwa [← mul_assoc, show (qLe / qCard) * (qCard / qLe) = 1 by
      field_simp [hcard_pos.ne', hle_pos.ne'],
    one_mul, show (qLe / qCard) * γ = γ * qLe / qCard by ring] at hmul2

private lemma thresholdN_gammaStarMin_subsetsLeCard_bounds {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let γ' : ℝ := (γ + 1) / 2
    ∀ᶠ n in atTop,
      thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ' ≤
        thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ ∧
      thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ ≤
        thresholdN (gammaStar binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ := by
  intro γ'
  have hγ'_gt : γ < γ' := by dsimp only [γ']; linarith
  obtain ⟨hlam0, hlam1⟩ := binaryWeakOptLambda_mem_Ioo hd
  have hrat : Tendsto (fun n : ℕ ↦
      ((subsetsLeCard n d).card : ℝ) / ((subsetsOfCard n d).card : ℝ)) atTop (nhds 1) := by
    have hcard : Tendsto (fun n : ℕ ↦
        ((subsetsOfCard n d).card : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ))) atTop (nhds 1) :=
      (choose_div_pow_tendsto_one d).congr fun n ↦ by rw [card_subsetsOfCard]
    have hdiv := (subsetsLeCard_card_div_tendsto_one hd).div hcard one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (max d 1)] with n hn
    have hdn : d ≤ n := le_of_max_le_left hn; have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnd_ne : ((n : ℝ) ^ d / (d.factorial : ℝ)) ≠ 0 := by positivity
    have hcard_ne : ((subsetsOfCard n d).card : ℝ) ≠ 0 := by
      rw [card_subsetsOfCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
    dsimp only [Pi.div_apply]; field_simp [hnd_ne, hcard_ne]
  have hmul_tend : Tendsto (fun n : ℕ ↦
      γ * ((subsetsLeCard n d).card : ℝ) / ((subsetsOfCard n d).card : ℝ)) atTop (nhds γ) :=
    (hrat.const_mul γ).congr' (Eventually.of_forall fun n ↦ by ring) |>.trans (by rw [mul_one])
  filter_upwards [hmul_tend.eventually (gt_mem_nhds hγ'_gt),
    eventually_design_bounds_bin d hlam0 hlam1 hs] with n hle_γ' ⟨h2d, hs1, hs2⟩
  have hdn : d ≤ n := by omega
  have hsn : s n ≤ n := by omega
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n (s n))) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  refine ⟨?_, ?_⟩
  · have hq_le_pos : (0 : ℝ) < ((subsetsLeCard n d).card : ℝ) :=
      Nat.cast_pos.mpr (subsetsLeCard_nonempty n d).card_pos
    have hq_card_pos : (0 : ℝ) < ((subsetsOfCard n d).card : ℝ) := by
      rw [card_subsetsOfCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hdn)
    obtain ⟨N_ge, hN_lt⟩ := thresholdN_spec (exists_gammaStarMin_lt_of_isSolvableSearch
      (Measure.uniformOfFinset (subsetsOfCard n d))
      (isSolvableSearch_binaryTestFun_subsetsOfCard hs1 hs2)
      (uniformOfFinset_subsetsOfCard_singleton_pos hsn) (by positivity :
        0 < γ * ((subsetsLeCard n d).card : ℝ) / ((subsetsOfCard n d).card : ℝ)))
    exact le_trans (thresholdN_le N_ge (lt_of_lt_of_le hN_lt hle_γ'.le))
      (thresholdN_gammaStarMin_subsetsOfCard_le_subsetsLeCard_of_mul hdn hs1 hs2 hγ0)
  · obtain ⟨N_ge, hN_lt⟩ := thresholdN_spec (exists_gammaStar_lt_of_isSolvableSearch
      (Measure.uniformOfFinset (subsetsLeCard n d))
      (isSolvableSearch_binaryTestFun_subsetsLeCard hs1 hs2)
      (uniformOfFinset_subsetsOfCard_singleton_pos hsn) hγ0)
    exact thresholdN_le N_ge (lt_of_le_of_lt (gammaStarMin_le_gammaStar _ _ _ _ _) hN_lt)

private lemma tendsto_floor_add_one_div_logb2_of_sub {d : ℕ} (hd : 1 ≤ d) {c : ℝ} {M : ℕ → ℝ}
    (hsub : Tendsto (fun n : ℕ ↦ M n - ((d : ℝ) * Real.logb 2 (n : ℝ) + c)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (Nat.floor (M n) + 1 : ℝ) / Real.logb 2 (n : ℝ)) atTop
      (nhds (d : ℝ)) := by
  have hlogb_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos one_lt_two)
  have hinv_logb : Tendsto (fun n : ℕ ↦ 1 / Real.logb 2 (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogb_top
  have hM_top : Tendsto M atTop atTop := by
    have hlin := (hlogb_top.const_mul_atTop (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))).atTop_add
      (tendsto_const_nhds (x := c))
    exact (hlin.atTop_add hsub).congr fun n ↦ by ring
  have hfl_diff0 : Tendsto (fun n : ℕ ↦
      ((Nat.floor (M n) + 1 : ℝ) - M n) / Real.logb 2 (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hinv_logb
    filter_upwards [hM_top.eventually_ge_atTop 0, eventually_ge_atTop 2] with n hM0 hn2
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
    have hfl1 := Nat.floor_le hM0; have hfl2 := Nat.lt_floor_add_one (M n)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlogb_pos, abs_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) hlogb_pos.le
  have hsum : Tendsto (fun n : ℕ ↦
      ((Nat.floor (M n) + 1 : ℝ) - M n) / Real.logb 2 (n : ℝ) +
      (M n - ((d : ℝ) * Real.logb 2 (n : ℝ) + c)) * (1 / Real.logb 2 (n : ℝ)) +
      c * (1 / Real.logb 2 (n : ℝ))) atTop (nhds 0) := by
    simpa using (hfl_diff0.add (hsub.mul hinv_logb)).add (tendsto_const_nhds.mul hinv_logb)
  have hshift := hsum.add_const (d : ℝ); rw [zero_add] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hne : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))).ne'
  field_simp [hne]; ring

/-- Leading logarithmic rate $N_\gamma^{\min}(n) / \log_2 n \to d$ for the min-capped binary
weak-recovery threshold on $\mathcal{P}_n^{\le d}$ ($1 \le d$, $0 < \gamma < 1$,
Section 5.4 `\eqref{eq:Nasympt2}`). -/
theorem tendsto_thresholdN_gammaStarMin_binaryWeak_subsetsLeCard_div {d : ℕ} (hd : 1 ≤ d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
            (Measure.uniformOfFinset (subsetsLeCard n d))
            (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) /
          Real.logb 2 (n : ℝ))
      atTop (nhds (d : ℝ)) := by
  let γ' : ℝ := (γ + 1) / 2
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; linarith
  have hγ'_le1 : γ' ≤ 1 := by dsimp only [γ']; linarith
  have hlo_div : Tendsto (fun n : ℕ ↦
      (thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ' : ℝ) /
        Real.logb 2 (n : ℝ)) atTop (nhds (d : ℝ)) :=
    (tendsto_floor_add_one_div_logb2_of_sub hd
      (tendsto_thresholdReal_binaryWeak_subsetsOfCard hd hγ'_pos hs)).congr' (by
      filter_upwards [eventually_thresholdN_gammaStarMin_binaryWeak_subsetsOfCard
        hd hγ'_pos hγ'_le1 hs] with n hev; rw [hev]; push_cast; rfl)
  have hhi_div : Tendsto (fun n : ℕ ↦
      (thresholdN (gammaStar binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsLeCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) /
        Real.logb 2 (n : ℝ)) atTop (nhds (d : ℝ)) :=
    (tendsto_floor_add_one_div_logb2_of_sub hd
      (tendsto_thresholdReal_binaryWeak_subsetsLeCard hd hγ0 hs)).congr' (by
      filter_upwards [eventually_thresholdN_binaryWeak_subsetsLeCard hd hγ0 hs] with n hev
      rw [hev]; push_cast; rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_div hhi_div ?_ ?_ <;>
    · filter_upwards [thresholdN_gammaStarMin_subsetsLeCard_bounds hd hγ0 hγ1 hs,
        eventually_ge_atTop 2] with n hb hn2
      have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by first | exact hb.1 | exact hb.2))
        hlogb_pos.le

/-- Bounded $O(1)$ additive error $N_\gamma^{\min}(n) - (d \log_2 n + c(d, \gamma)) = O(1)$ for
the min-capped binary weak-recovery threshold on $\mathcal{P}_n^{\le d}$ ($1 \le d$,
$0 < \gamma < 1$, Section 5.4 `\eqref{eq:Nasympt2}`). -/
theorem isBigO_thresholdN_gammaStarMin_binaryWeak_subsetsLeCard_sub {d : ℕ} (hd : 1 ≤ d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦
        (thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
            (Measure.uniformOfFinset (subsetsLeCard n d))
            (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) -
          ((d : ℝ) * Real.logb 2 (n : ℝ) + binaryWeakConst d γ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  let γ' : ℝ := (γ + 1) / 2
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; linarith
  have hγ'_le1 : γ' ≤ 1 := by dsimp only [γ']; linarith
  refine IsBigO.of_bound (|binaryWeakConst d γ' - binaryWeakConst d γ| + 3) ?_
  have hM_top : Tendsto (fun n : ℕ ↦
      thresholdReal (binaryWeakLeQSeq d γ) (binaryLeRSeq d s) n) atTop atTop := by
    have hlogb_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos one_lt_two)
    have hlin := (hlogb_top.const_mul_atTop (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))).atTop_add
      (tendsto_const_nhds (x := binaryWeakConst d γ))
    exact (hlin.atTop_add (tendsto_thresholdReal_binaryWeak_subsetsLeCard hd hγ0 hs)).congr
      fun n ↦ by ring
  filter_upwards [thresholdN_gammaStarMin_subsetsLeCard_bounds hd hγ0 hγ1 hs,
    eventually_thresholdN_gammaStarMin_binaryWeak_subsetsOfCard hd hγ'_pos hγ'_le1 hs,
    eventually_thresholdN_binaryWeak_subsetsLeCard hd hγ0 hs, hM_top.eventually_ge_atTop 0,
    (tendsto_thresholdReal_binaryWeak_subsetsOfCard hd hγ'_pos hs).eventually
      (Metric.mem_nhds_iff.mpr ⟨(1 : ℝ), zero_lt_one, fun _ hx ↦ hx⟩),
    (tendsto_thresholdReal_binaryWeak_subsetsLeCard hd hγ0 hs).eventually
      (Metric.mem_nhds_iff.mpr ⟨(1 : ℝ), zero_lt_one, fun _ hx ↦ hx⟩)]
    with n ⟨hlo, hhi⟩ hfl_lo hfl_hi hM0 hlo_err hhi_err
  rw [Real.dist_eq, sub_zero, abs_lt] at hlo_err hhi_err
  have hlo_real : (thresholdN (gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ' : ℝ) ≤
      (thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) := by exact_mod_cast hlo
  have hhi_real : (thresholdN (gammaStarMin binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) ≤
      (thresholdN (gammaStar binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsLeCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ : ℝ) := by exact_mod_cast hhi
  rw [hfl_lo] at hlo_real; rw [hfl_hi] at hhi_real; push_cast at hlo_real hhi_real
  have hfl_lo_le := Nat.lt_floor_add_one
    (thresholdReal (binaryWeakCardQSeq d γ') (binaryCardRSeq d s) n)
  have hfl_hi_ge := Nat.floor_le hM0
  have habs_le := neg_abs_le (binaryWeakConst d γ' - binaryWeakConst d γ)
  have habs_nn := abs_nonneg (binaryWeakConst d γ' - binaryWeakConst d γ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 5.5 (`\label{sec:noisy_as}`, `\eqref{eq:51dn}`): Noisy binary $L$-lies extensions -/

/-- Closed-form iterated-logarithm coefficient $c_1 = 2 L d / \log 2$ for noisy binary weak
recovery on $\mathcal{P}_n^d$ (`[NeZero d]`, Section 5.5 `\eqref{eq:51dn}`). -/
theorem noisyLogLogCoeff_binaryWeak_subsetsOfCard {d : ℕ} [NeZero d] (L : ℕ) :
    noisyLogLogCoeff (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) L =
      (2 * L : ℝ) * ((d : ℝ) / Real.log 2) := by
  have hd : 1 ≤ d := NeZero.pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let p₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  rw [noisyLogLogCoeff_def]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
  · have hdp_ge : (1 : ℝ) ≤ ((d - p.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - p.1)
    rw [binaryLimRatio_binaryWeakOptLambda_diag hd p.2.le, Real.log_rpow two_pos,
      show - ((- ((d - p.1 : ℕ) : ℝ) / (d : ℝ)) * Real.log 2) =
        ((d - p.1 : ℕ) : ℝ) * (Real.log 2 / (d : ℝ)) by ring,
      show (2 * L : ℝ) / (((d - p.1 : ℕ) : ℝ) * (Real.log 2 / (d : ℝ))) =
        ((2 * L : ℝ) * ((d : ℝ) / Real.log 2)) / ((d - p.1 : ℕ) : ℝ) by
          field_simp [hlog2_pos.ne', hd_pos.ne']]
    exact div_le_self (by positivity) hdp_ge
  · have hp₀ : p₀ ∈ maximizerSet (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) :=
      maximizerSet_binaryWeak_subsetsOfCard (d := d) ▸ Finset.mem_univ p₀
    have hle := Finset.le_sup' (fun p : Fin d ↦
        (2 * L : ℝ) / (- Real.log (binaryLimRatio (binaryWeakOptLambda d) d d p.1))) hp₀
    have hdp_eq : d - p₀.1 = 1 := by dsimp only [p₀]; omega
    rwa [binaryLimRatio_binaryWeakOptLambda_diag hd p₀.2.le, hdp_eq, Nat.cast_one,
      Real.log_rpow two_pos, show (2 * L : ℝ) / (- ((-1 : ℝ) / (d : ℝ) * Real.log 2)) =
        (2 * L : ℝ) * ((d : ℝ) / Real.log 2) by field_simp [hlog2_pos.ne', hd_pos.ne']] at hle

/-- Strict dominance $C < c_1$ of the $\log \log n$ coefficient over the $\log n$ coefficient for
noisy binary weak recovery on $\mathcal{P}_n^d$ whenever $L \ge 1$ (`[NeZero d]`,
Section 5.5 line 2710). -/
theorem leadingExpC_lt_noisyLogLogCoeff_binaryWeak_subsetsOfCard {d : ℕ} [NeZero d] {L : ℕ}
    (hL : 1 ≤ L) :
    leadingExpC (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) <
      noisyLogLogCoeff (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1) L := by
  have hd : 1 ≤ d := NeZero.pos d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [eq_div_of_mul_eq hlog2_pos.ne' (leadingExpC_binaryWeak_subsetsOfCard (d := d)),
    noisyLogLogCoeff_binaryWeak_subsetsOfCard]
  have hC_pos : (0 : ℝ) < (d : ℝ) / Real.log 2 := div_pos (by exact_mod_cast hd) hlog2_pos
  have h2L : (1 : ℝ) < (2 * L : ℝ) := by exact_mod_cast (by omega : 1 < 2 * L)
  nlinarith

private lemma binom_sum_eq_one_of_lt {m N : ℕ} (hNm : N < m) (r : ℝ) :
    ∑ l ∈ Finset.range (m + 1), (N.choose l : ℝ) * r ^ (N - l) * (1 - r) ^ l = 1 := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ m + 1)) (fun l _ hl ↦ by
    rw [Finset.mem_range, not_lt] at hl
    rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_mul, zero_mul])]
  have hadd := add_pow r (1 - r) N; rw [add_sub_cancel, one_pow] at hadd
  have hcongr : (∑ l ∈ Finset.range (N + 1), r ^ l * (1 - r) ^ (N - l) * (N.choose l : ℝ)) =
      ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * r ^ (N - l) * (1 - r) ^ l :=
    Finset.sum_bij (fun l _ ↦ N - l)
      (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega))
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        have h1 := Finset.mem_range.mp hl₁; have h2 := Finset.mem_range.mp hl₂; omega)
      (fun l hl ↦ ⟨N - l, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega),
        by have := Finset.mem_range.mp hl; omega⟩)
      (fun l hl ↦ by
        have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [Nat.choose_symm hlN, Nat.sub_sub_self hlN]; ring)
  rw [← hcongr, ← hadd]

private lemma sum_pairProfileCount_subsetsOfCard_eq {n d : ℕ} (hd : d ≤ n) :
    2 * (∑ p ∈ Finset.range d, pairProfileCount n d d p) = n.choose d * (n.choose d - 1) := by
  have h0 := sym2_sum_collisionProb_binaryTestFun_subsetsOfCard_explicit hd (Nat.zero_le n) 0
  simp only [pow_zero, mul_one] at h0
  have hord := sum_erase_symm_eq_two_mul_sym2_of_decidableEq (subsetsOfCard n d)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [h0] at hord
  have hleft : (∑ T₁ ∈ subsetsOfCard n d, ∑ _T₂ ∈ (subsetsOfCard n d).erase T₁, (1 : ℝ)) =
      (n.choose d : ℝ) * ((n.choose d - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun T₁ hT₁ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hT₁, card_subsetsOfCard]),
      Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul]
  exact_mod_cast (by linarith : (2 : ℝ) * ∑ p ∈ Finset.range d,
    (pairProfileCount n d d p : ℝ) = (n.choose d : ℝ) * ((n.choose d - 1 : ℕ) : ℝ))

private lemma binaryCard_binom_term_eq {n d : ℕ} {s : ℕ → ℕ} (L N : ℕ) (p : Fin d) :
    (∑ l ∈ Finset.range (2 * L + 1), (N.choose l : ℝ) *
        (1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
          (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ)) ^ (N - l) *
        (2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
          (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ)) ^ l) =
      ∑ l ∈ Finset.range (2 * L + 1), (N.choose l : ℝ) * (binaryCardRSeq d s p n) ^ (N - l) *
        (1 - binaryCardRSeq d s p n) ^ l := Finset.sum_congr rfl fun l _ ↦ by
  rw [binaryCardRSeq_def, qNormBinary_of_ne (by omega),
    show (n : ℤ) - d - d + p.1 = (n : ℤ) - 2 * d + p.1 by ring,
    show 1 - ((intChoose ((n : ℤ) - d) (s n) : ℝ) + (intChoose ((n : ℤ) - d) (s n) : ℝ) -
        2 * (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ) =
      1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ) by ring,
    show 1 - (1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ)) =
      2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ) by ring]

/-- Non-asymptotic identity equating `thresholdN (gammaLieStar ...)` for binary weak recovery on
$\mathcal{P}_n^d$ (`1 ≤ d`, `d + 1 ≤ n`, `0 < γ ≤ 1`, `s n ≤ n`, `1 ≤ L`) to
`thresholdLiesNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n`. -/
theorem thresholdN_gammaLieStar_binaryWeak_subsetsOfCard_eq_thresholdLiesNat {n d : ℕ} (hd : 1 ≤ d)
    (hdn : d + 1 ≤ n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℕ → ℕ} (hs : s n ≤ n)
    {L : ℕ} (hL : 1 ≤ L) :
    thresholdN (fun N ↦ gammaLieStar binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) L N) γ =
      thresholdLiesNat (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n := by
  have hchoose_ne : ((subsetsOfCard n d).card : ℝ) ≠ 0 := by
    rw [card_subsetsOfCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsum_eq : ∀ N : ℕ,
      gammaLieStar binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n))) L N =
        γ * thresholdLiesSum (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n N := fun N ↦ by
    rw [gammaLieStar_binaryTestFun_subsetsOfCard (by omega) hs L N, thresholdLiesSum_def,
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcast := pairProfileCount_cast_real (n := n) le_rfl p.2
    rw [ite_eq_right (lt_irrefl d)] at hcast
    have hmult : (fourMultinomial n p.1 (d - p.1) (d - p.1) : ℝ) =
        2 * (pairProfileCount n d d p.1 : ℝ) := by linarith
    rw [hmult, binaryCard_binom_term_eq L N p, binaryWeakCardQSeq_def, ← card_subsetsOfCard n d]
    field_simp [hγ0.ne', hchoose_ne]
  rw [thresholdN_def, thresholdLiesNat_eq_sInf_two_mul_le (binaryWeakCardQSeq d γ)
    (binaryCardRSeq d s) hL n]
  congr 1; ext N; simp only [Set.mem_ofPred_eq, hsum_eq N]
  rw [show γ * thresholdLiesSum (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n N < γ ↔
      thresholdLiesSum (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n N < 1 from
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩]
  refine ⟨fun ⟨_, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨h2L, hlt⟩ ↦ ⟨by omega, hlt⟩⟩
  by_contra! hN_lt
  have hbin_one : thresholdLiesSum (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L n N =
      ∑ p : Fin d, binaryWeakCardQSeq d γ p n := by
    rw [thresholdLiesSum_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [binom_sum_eq_one_of_lt hN_lt, mul_one]
  have h2le_choose : 2 ≤ n.choose d := by
    have h2 := Nat.choose_le_choose d hdn
    have h3 : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d; omega
  have hsum_ge1 : 1 ≤ ∑ p : Fin d, binaryWeakCardQSeq d γ p n := by
    have htot : (∑ p : Fin d, binaryWeakCardQSeq d γ p n) = ((n.choose d - 1 : ℕ) : ℝ) / γ := by
      simp_rw [binaryWeakCardQSeq_def]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun p ↦ (pairProfileCount n d d p : ℝ)),
        show (2 / (γ * ((subsetsOfCard n d).card : ℝ))) *
            (∑ p ∈ Finset.range d, (pairProfileCount n d d p : ℝ)) =
          ((2 * (∑ p ∈ Finset.range d, pairProfileCount n d d p) : ℕ) : ℝ) /
            (γ * (n.choose d : ℝ)) by push_cast; rw [card_subsetsOfCard]; ring,
        sum_pairProfileCount_subsetsOfCard_eq (by omega), Nat.cast_mul]
      have hch_ne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hγ0.ne', hch_ne]
    have h1 : (1 : ℝ) ≤ ((n.choose d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n.choose d - 1)
    rw [htot, one_le_div hγ0]; linarith
  linarith

/-- Two-scale noisy threshold remainder bound `noisyRemainder ... L =O[atTop] 1`
(`\eqref{eq:51dn}`) for binary weak recovery on $\mathcal{P}_n^d$
(`1 ≤ d`, `0 < γ`, `s(n) = (1 - 2^{-1/d})n + O(1)`). -/
theorem isBigO_noisyRemainder_binaryWeak_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ : 0 < γ) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - binaryWeakOptLambda d * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) (L : ℕ) :
    have : NeZero d := ⟨by omega⟩
    noisyRemainder (fun p : Fin d ↦ ((d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (binaryWeakOptLambda d) d d p.1)
        (binaryWeakCardQSeq d γ) (binaryCardRSeq d s) L =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, _, hc, hr, hr_asymp, hq_pos, hr_range⟩ := binaryWeakCard_setup hd hγ hs
  exact isBigO_noisyRemainder_one hc hr ⟨⟨0, hd⟩, by rw [Nat.sub_zero]; exact_mod_cast hd⟩
    hq_pos hr_range (binaryWeakCardQSeq_asymp d hγ) hr_asymp L

/-- Closed-form iterated-logarithm coefficient
$c_1 = \frac{2L}{d + 1} C = \frac{2L}{\log 2 \cdot G(d)}$ for noisy binary exact recovery on
$\mathcal{P}_n^d$ (`[NeZero d]`, Section 5.5 `\eqref{eq:51dn}`). -/
theorem noisyLogLogCoeff_binaryExact_subsetsOfCard {d : ℕ} [NeZero d] (L : ℕ) :
    noisyLogLogCoeff (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) L =
      ((2 * L : ℝ) / (d + 1 : ℝ)) *
        leadingExpC (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
          (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) := by
  have hd : 1 ≤ d := NeZero.pos d
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d + 1)
  have heq := noisyLogLogCoeff_eq_of_maximizerSet_singleton
    (fun p : Fin d ↦ binaryLimRatio_mem_Ioo (by positivity) hlam1 p.2.le p.2)
    (maximizerSet_binaryExact_subsetsOfCard (d := d))
    (by exact_mod_cast (by omega : 0 < 2 * d - (d - 1))) L
  rwa [show ((2 * d - (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).1 : ℕ) : ℝ) = (d + 1 : ℝ) by
    exact_mod_cast (by omega : 2 * d - (d - 1) = d + 1)] at heq

/-- Characterization of when the $\log \log n$ coefficient exceeds the leading $\log n$ coefficient
for noisy binary exact recovery on $\mathcal{P}_n^d$ (`[NeZero d]`): $C < c_1 \iff d + 1 < 2L$. -/
theorem leadingExpC_lt_noisyLogLogCoeff_binaryExact_subsetsOfCard {d : ℕ} [NeZero d] {L : ℕ} :
    leadingExpC (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) <
      noisyLogLogCoeff (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) L ↔
      d + 1 < 2 * L := by
  have hd : 1 ≤ d := NeZero.pos d
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d + 1)
  rw [leadingExpC_lt_noisyLogLogCoeff_iff_of_maximizerSet_singleton
    (fun p : Fin d ↦ binaryLimRatio_mem_Ioo (by positivity) hlam1 p.2.le p.2)
    (maximizerSet_binaryExact_subsetsOfCard (d := d))
    (by exact_mod_cast (by omega : 0 < 2 * d - (d - 1))) L,
    show ((2 * d - (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).1 : ℕ) : ℝ) =
      ((d + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 * d - (d - 1) = d + 1),
    show (2 * L : ℝ) = ((2 * L : ℕ) : ℝ) by push_cast; rfl, Nat.cast_lt]

/-- Non-asymptotic identity equating `exactLiesThresholdN` for binary exact recovery on
$\mathcal{P}_n^d$ (`d ≤ n`, `s n ≤ n`, `1 ≤ L`) to
`thresholdLiesNat (binaryExactCardQSeq d) (binaryCardRSeq d s) L n`. -/
theorem exactLiesThresholdN_binary_subsetsOfCard_eq_thresholdLiesNat {n d : ℕ} (hd : d ≤ n)
    {s : ℕ → ℕ} (hs : s n ≤ n) {L : ℕ} (hL : 1 ≤ L) :
    @exactLiesThresholdN _ _ _ _ (binaryFinsetLinearOrder n) binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) L =
      thresholdLiesNat (binaryExactCardQSeq d) (binaryCardRSeq d s) L n := by
  rw [@exactLiesThresholdN_def _ _ _ _ (binaryFinsetLinearOrder n),
    thresholdLiesNat_eq_sInf_two_mul_le (binaryExactCardQSeq d) (binaryCardRSeq d s) hL n]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec_bin (subsetsOfCard n d).sym2 (fun z ↦ ¬ z.IsDiag) _ inferInstance,
    sym2_sum_lies_binaryTestFun_subsetsOfCard hd hs L N, thresholdLiesSum_def,
    ← Fin.sum_univ_eq_sum_range]
  refine and_congr_right fun _ ↦ ?_
  have hsum : (∑ p : Fin d, (pairProfileCount n d d p.1 : ℝ) *
      ∑ l ∈ Finset.range (2 * L + 1), (N.choose l : ℝ) *
        (1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
          (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ)) ^ (N - l) *
        (2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
          (intChoose ((n : ℤ) - 2 * d + p.1) (s n) : ℝ)) / (n.choose (s n) : ℝ)) ^ l) =
      ∑ p : Fin d, binaryExactCardQSeq d p n *
        ∑ l ∈ Finset.range (2 * L + 1), (N.choose l : ℝ) * (binaryCardRSeq d s p n) ^ (N - l) *
          (1 - binaryCardRSeq d s p n) ^ l :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [binaryExactCardQSeq_def, binaryCard_binom_term_eq L N p]
  rw [hsum]

/-- Two-scale noisy threshold remainder bound `noisyRemainder ... L =O[atTop] 1` (`\eqref{eq:51dn}`)
for binary exact recovery on $\mathcal{P}_n^d$ (`1 ≤ d`, `s(n) = (1 / (d + 1)) n + O(1)`). -/
theorem isBigO_noisyRemainder_binaryExact_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / (d + 1 : ℝ)) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (L : ℕ) :
    have : NeZero d := ⟨by omega⟩
    noisyRemainder (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1)
        (binaryExactCardQSeq d) (binaryCardRSeq d s) L =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d + 1)
  have hc : ∀ p : Fin d, 0 < pairProfileAsympCoeff d d p.1 :=
    fun p ↦ pairProfileAsympCoeff_pos d d p.1
  have hr : ∀ p : Fin d, 0 < binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1 ∧
      binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1 < 1 :=
    fun p ↦ binaryLimRatio_mem_Ioo (by positivity) hlam1 p.2.le p.2
  have hq_asymp : ∀ p : Fin d, Tendsto (fun n : ℕ ↦ binaryExactCardQSeq d p n /
      (pairProfileAsympCoeff d d p.1 * (n : ℝ) ^ (((2 * d - p.1 : ℕ) : ℝ)))) atTop (nhds 1) :=
    fun p ↦ (pairProfileCount_div_tendsto_one p.2.le le_rfl p.2).congr fun n ↦ by
      rw [binaryExactCardQSeq_def, Real.rpow_natCast, show d + d - p.1 = 2 * d - p.1 by omega]
  have hr_asymp : ∀ p : Fin d, (fun n : ℕ ↦ binaryCardRSeq d s p n -
      binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun p ↦ (isLittleO_qNormBinary_sub_binaryLimRatio (by positivity) hlam1 hs p.2).congr
      (fun n ↦ by rw [binaryCardRSeq_def]) (fun _ ↦ rfl)
  obtain ⟨hq_pos, hr_range⟩ := eventually_pos_and_range_bin hc hr hq_asymp hr_asymp
  exact isBigO_noisyRemainder_one hc hr ⟨⟨0, hd⟩, by exact_mod_cast (by omega : 0 < 2 * d - 0)⟩
    hq_pos hr_range hq_asymp hr_asymp L

end Papers.arxiv_2101_06130
