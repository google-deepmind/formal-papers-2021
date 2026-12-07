module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, "Learning in Markets: Greed Leads to Chaos but Following the Price is
   Right", arXiv:2103.08529 (v2), https://arxiv.org/abs/2103.08529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08529.Defs

import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Bregman Mirror Descent, 1-Bregman Convexity, and `PR-QLIN` Convergence

Formalization of Section 4 (`proportionalresponse.tex`), Appendix B (`appendix_PR.tex`), and
Theorem 4 (`results.tex:21-24`) of `arXiv:2103.08529v2` under standard Lean axioms:
negative-entropy Bregman divergence and log-sum refinement, $O(1/t)$ Bregman/KL Mirror Descent
convergence and interior positivity, Lemma 9 (`lem:one-Bregman-convex`), `PR-QLIN` optimality as
$\Gamma = 1$ Mirror Descent, and global convergence (`thm:pr-qlin`) with a $2 \times 2$ witness.
-/

public section

namespace Papers.arxiv_2103_08529

open Set Filter Topology BigOperators

/-! ### Negative-Entropy Regularizer, Unnormalized KL Divergence, and Log-Sum Refinement -/

/-- Negative-entropy Bregman regularizer $h(z) = \sum_j (z_j \ln z_j - z_j)$. -/
noncomputable def negEntropyReg {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ :=
  ∑ j, (z j * Real.log (z j) - z j)

theorem negEntropyReg_def {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    negEntropyReg z = ∑ j, (z j * Real.log (z j) - z j) := by rfl

private lemma kl_eq_sub_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Optimization.klDivergenceScalar a b = a * Real.log a - (Real.log b + 1) * a + b := by
  have h := Optimization.regEntropicLyapunov_eq_tangent_gap (η := 0) ha hb
  simp only [Optimization.regEntropicLyapunov_zero_reg,
    Optimization.regEntropicPotential_zero_reg, Optimization.regEntropicMirrorDual_zero_reg] at h
  linarith

/-- Nonnegativity of `vecKLDivergence z' z` for `z' ≥ 0` and `z > 0`. -/
theorem vecKLDivergence_nonneg {ι : Type*} [Fintype ι] {z' z : ι → ℝ}
    (hz' : ∀ j, 0 ≤ z' j) (hz : ∀ j, 0 < z j) : 0 ≤ vecKLDivergence z' z :=
  vecKLDivergence_def z' z ▸
    Finset.sum_nonneg fun j _ ↦ Optimization.klDivergenceScalar_nonneg (hz' j) (hz j)

/-- Definiteness of `vecKLDivergence`: `vecKLDivergence z' z = 0 ↔ z' = z` for `z' ≥ 0, z > 0`. -/
theorem vecKLDivergence_eq_zero_iff {ι : Type*} [Fintype ι] {z' z : ι → ℝ}
    (hz' : ∀ j, 0 ≤ z' j) (hz : ∀ j, 0 < z j) : vecKLDivergence z' z = 0 ↔ z' = z := by
  rw [vecKLDivergence_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Optimization.klDivergenceScalar_nonneg (hz' j) (hz j)]
  exact ⟨fun h ↦ funext fun j ↦ ((Optimization.klDivergenceScalar_eq_zero_iff
      (hz' j) (hz j)).mp (h j (Finset.mem_univ j))).symm,
    by rintro rfl j _; exact Optimization.klDivergenceScalar_self (z' j)⟩

private lemma hasFDerivAt_negEntropyReg {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : ∀ j, 0 < z j) :
    HasFDerivAt negEntropyReg
      (∑ j : ι, Real.log (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      z := by
  rw [funext negEntropyReg_def]; refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log (z j)) (z j) := by
    simpa only [id_eq, add_sub_cancel_right] using
      (Real.hasDerivAt_mul_log (hz j).ne').fun_sub (hasDerivAt_id (z j))
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hd.comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt

/-- Exact Bregman-divergence identity (`proportionalresponse.tex:63-64`). -/
theorem vecKLDivergence_eq_bregmanDivergence {ι : Type*} [Fintype ι] {z' z : ι → ℝ}
    (hz' : ∀ j, 0 ≤ z' j) (hz : ∀ j, 0 < z j) :
    vecKLDivergence z' z = bregmanDivergence negEntropyReg z' z := by
  rw [(hasFDerivAt_negEntropyReg hz).bregmanDivergence_eq, vecKLDivergence_def,
    negEntropyReg_def, negEntropyReg_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [kl_eq_sub_linear (hz' j) (hz j)]; ring

/-- Three-point identity for `vecKLDivergence` holding even at boundary points `z* ≥ 0`. -/
theorem vecKLDivergence_three_point {ι : Type*} [Fintype ι] {zStar z w : ι → ℝ}
    (hzStar : ∀ j, 0 ≤ zStar j) (hz : ∀ j, 0 < z j) (hw : ∀ j, 0 < w j) :
    vecKLDivergence zStar z - vecKLDivergence zStar w - vecKLDivergence w z =
      ∑ j, (Real.log (w j) - Real.log (z j)) * (zStar j - w j) := by
  simp only [vecKLDivergence_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [kl_eq_sub_linear (hzStar j) (hz j), kl_eq_sub_linear (hzStar j) (hw j),
      kl_eq_sub_linear (hw j).le (hz j)]; ring

/-- Scalar log-sum (refinement) inequality (`appendix_PR.tex:39-43`). -/
theorem klDivergenceScalar_sum_le {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    Optimization.klDivergenceScalar (∑ i, a i) (∑ i, b i) ≤
      ∑ i, Optimization.klDivergenceScalar (a i) (b i) := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ ↦ hb i) hne
    let w : α → ℝ := fun i ↦ b i / ∑ k, b k
    have hconv := InformationTheory.convexOn_klFun.map_sum_le (t := Finset.univ) (w := w)
      (p := fun i ↦ a i / b i) (fun i _ ↦ div_nonneg (hb i).le hB.le)
      (by simp only [w, ← Finset.sum_div, div_self hB.ne'])
      (fun i _ ↦ div_nonneg (ha i) (hb i).le)
    have havg : ∑ i, w i • (a i / b i) = (∑ i, a i) / ∑ k, b k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul, w]; field_simp [(hb i).ne']
    rw [havg] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hB.le
    rw [← Optimization.klDivergenceScalar_eq_mul_klFun hB.ne', Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [smul_eq_mul, w, Optimization.klDivergenceScalar_eq_mul_klFun (hb i).ne']
    field_simp [hB.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Aggregate-spending refinement bound (`appendix_PR.tex:42`). -/
theorem vecKLDivergence_totalGoodSpending_le {N M : Type*} [Fintype N] [Fintype M]
    {b' b : N → M → ℝ} (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    vecKLDivergence (totalGoodSpending b') (totalGoodSpending b) ≤
      ∑ i, vecKLDivergence (b' i) (b i) := by
  simp only [vecKLDivergence_def, totalGoodSpending_apply]; rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ klDivergenceScalar_sum_le (fun i ↦ hb' i j) (fun i ↦ hb i j)

/-- Joint uncurried KL divergence equals the sum of per-firm KL divergences. -/
theorem vecKLDivergence_uncurry {N M : Type*} [Fintype N] [Fintype M] (b' b : N → M → ℝ) :
    vecKLDivergence (Function.uncurry b') (Function.uncurry b) =
      ∑ i, vecKLDivergence (b' i) (b i) := by
  simp only [vecKLDivergence_def, Function.uncurry_apply_pair, Fintype.sum_prod_type]

/-! ### $L$-Bregman Convexity and Mirror Descent $O(1/t)$ Convergence -/

/-- Bridge from `IsBregmanConvexOn C C L h F` to `Optimization.IsRelativelySmoothOn C L h F`. -/
theorem isRelativelySmoothOn_of_isBregmanConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {L : ℝ} {h F : E → ℝ} (hBC : IsBregmanConvexOn C C L h F) :
    Optimization.IsRelativelySmoothOn C L h F :=
  Optimization.isRelativelySmoothOn_iff.mpr fun x hx y hy ↦ by
    linarith [((isBregmanConvexOn_def C C L h F ▸ hBC) x hx y hy).2]

/-- Convexity of `F` on a convex set `C` from `IsBregmanConvexOn C C L h F`. -/
theorem convexOn_of_isBregmanConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {L : ℝ} {h F : E → ℝ}
    (hBC : IsBregmanConvexOn C C L h F) (hFdiff : ∀ z ∈ C, DifferentiableAt ℝ F z) :
    ConvexOn ℝ C F :=
  (convexOn_iff_tangent_le_of_hasFDerivWithinAt hC
    (fun z hz ↦ (hFdiff z hz).hasFDerivAt.hasFDerivWithinAt)).mpr fun x hx y hy ↦
    ((isBregmanConvexOn_def C C L h F ▸ hBC) x hx y hy).1

/-- KL Mirror Descent subproblem objective (`alg:md`, `proportionalresponse.tex:83`). -/
noncomputable def mdKLSubproblem {ι : Type*} [Fintype ι] (gradF : (ι → ℝ) → (ι → ℝ))
    (Γ : ℝ) (z_t z : ι → ℝ) : ℝ :=
  (∑ j, gradF z_t j * (z j - z_t j)) + Γ * vecKLDivergence z z_t

theorem mdKLSubproblem_def {ι : Type*} [Fintype ι] (gradF : (ι → ℝ) → (ι → ℝ)) (Γ : ℝ)
    (z_t z : ι → ℝ) : mdKLSubproblem gradF Γ z_t z =
      (∑ j, gradF z_t j * (z j - z_t j)) + Γ * vecKLDivergence z z_t := by rfl

private lemma rate_of_step_telescope {f d : ℕ → ℝ} {fStar L : ℝ} (hL : 0 ≤ L) (hd : ∀ t, 0 ≤ d t)
    (hdesc : ∀ t, f (t + 1) ≤ f t) (hstep : ∀ t, f (t + 1) - fStar ≤ L * (d t - d (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) : f t - fStar ≤ L * d 0 / (t : ℝ) := by
  have hsum : (t : ℝ) * (f t - fStar) ≤ ∑ k ∈ Finset.range t, (f (k + 1) - fStar) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum
      fun k hk ↦ sub_le_sub_right (antitone_nat_of_succ_le hdesc (Finset.mem_range.mp hk)) fStar
  have h1 := (Finset.sum_le_sum (s := Finset.range t) fun k _ ↦ hstep k).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_range_sub' d t])
  rw [le_div_iff₀ (Nat.cast_pos.mpr ht)]; nlinarith [hd t]

private lemma mirrorDescent_linear_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C U : Set E} {L : ℝ} {h F : E → ℝ} {df : E → E →L[ℝ] ℝ} {zSeq : ℕ → E}
    (hL : 0 < L) (hUC : U ⊆ C) (hh : ConvexOn ℝ C h) (hh_diff : ∀ z ∈ U, DifferentiableAt ℝ h z)
    (hBC : ∀ z' ∈ C, ∀ z ∈ U, F z + df z (z' - z) ≤ F z' ∧
      F z' ≤ F z + df z (z' - z) + L * bregmanDivergence h z' z) (hzU : ∀ t, zSeq t ∈ U)
    (hmin : ∀ t, IsMinOn (fun z ↦ df (zSeq t) (z - zSeq t) +
      L * bregmanDivergence h z (zSeq t)) C (zSeq (t + 1))) :
    (∀ t, F (zSeq (t + 1)) ≤ F (zSeq t)) ∧ ∀ zStar ∈ C, ∀ t : ℕ, 1 ≤ t →
      F (zSeq t) - F zStar ≤ L * bregmanDivergence h zStar (zSeq 0) / (t : ℝ) := by
  have hdesc : ∀ t, F (zSeq (t + 1)) ≤ F (zSeq t) := fun t ↦ by
    have hle := isMinOn_iff.mp (hmin t) (zSeq t) (hUC (hzU t))
    rw [sub_self, map_zero, bregmanDivergence_self, mul_zero, add_zero] at hle
    linarith [(hBC (zSeq (t + 1)) (hUC (hzU (t + 1))) (zSeq t) (hzU t)).2]
  refine ⟨hdesc, fun zStar hzStar t ht ↦ rate_of_step_telescope (f := fun k ↦ F (zSeq k))
    (d := fun k ↦ bregmanDivergence h zStar (zSeq k)) hL.le (fun k ↦ by
      simpa using Optimization.bregmanDivergence_ge_half_mul_norm_sq
        (strongConvexOn_zero.mpr hh) hzStar (hUC (hzU k)) (hh_diff (zSeq k) (hzU k)))
    hdesc (fun k ↦ ?_) ht⟩
  have h3 := Optimization.bregman_three_point_prox_le hh hL.le (hUC (hzU (k + 1))) hzStar
    (isMinOn_iff.mpr fun z hz ↦ by
      have hle := isMinOn_iff.mp (hmin k) z hz
      simp only [Optimization.bregmanProxObj_def, map_sub] at hle ⊢; linarith)
    (hh_diff (zSeq (k + 1)) (hzU (k + 1)))
  have hadd : df (zSeq k) (zSeq (k + 1) - zStar) =
      df (zSeq k) (zSeq (k + 1) - zSeq k) - df (zSeq k) (zStar - zSeq k) := by
    rw [show zSeq (k + 1) - zStar = (zSeq (k + 1) - zSeq k) - (zStar - zSeq k) by abel, map_sub]
  linarith [(hBC zStar hzStar (zSeq k) (hzU k)).1,
    (hBC (zSeq (k + 1)) (hUC (hzU (k + 1))) (zSeq k) (hzU k)).2]

/-- General Bregman Mirror Descent $O(1/t)$ convergence (`thm::plain::convex`). -/
theorem mirrorDescent_bregman_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C U : Set E} {L : ℝ} {h F : E → ℝ} {zSeq : ℕ → E}
    (hL : 0 < L) (hUC : U ⊆ C) (hh : ConvexOn ℝ C h) (hh_diff : ∀ z ∈ U, DifferentiableAt ℝ h z)
    (hBC : IsBregmanConvexOn C U L h F) (hzU : ∀ t, zSeq t ∈ U)
    (hmin : ∀ t, IsMinOn (fun z ↦ fderiv ℝ F (zSeq t) (z - zSeq t) +
      L * bregmanDivergence h z (zSeq t)) C (zSeq (t + 1))) :
    (∀ t, F (zSeq (t + 1)) ≤ F (zSeq t)) ∧ ∀ zStar ∈ C, ∀ t : ℕ, 1 ≤ t →
      F (zSeq t) - F zStar ≤ L * bregmanDivergence h zStar (zSeq 0) / (t : ℝ) :=
  mirrorDescent_linear_rate hL hUC hh hh_diff (isBregmanConvexOn_def C U L h F ▸ hBC) hzU hmin

/-- KL Mirror Descent $O(1/t)$ convergence (`thm::plain::convex`). -/
theorem mirrorDescent_kl_rate {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    (hCnn : C ⊆ {z | ∀ j, 0 ≤ z j}) {L : ℝ} (hL : 0 < L)
    {F : (ι → ℝ) → ℝ} {gradF : (ι → ℝ) → (ι → ℝ)} {zSeq : ℕ → ι → ℝ}
    (hBC : ∀ z' ∈ C, ∀ z ∈ C, (∀ j, 0 < z j) →
      F z + (∑ j, gradF z j * (z' j - z j)) ≤ F z' ∧
        F z' ≤ F z + (∑ j, gradF z j * (z' j - z j)) + L * vecKLDivergence z' z)
    (hzC : ∀ t, zSeq t ∈ C) (hzPos : ∀ t j, 0 < zSeq t j)
    (hmin : ∀ t, IsMinOn (mdKLSubproblem gradF L (zSeq t)) C (zSeq (t + 1))) :
    (∀ t, F (zSeq (t + 1)) ≤ F (zSeq t)) ∧ ∀ zStar ∈ C, ∀ t : ℕ, 1 ≤ t →
      F (zSeq t) - F zStar ≤ L * vecKLDivergence zStar (zSeq 0) / (t : ℝ) := by
  let df : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fun z ↦
    ∑ j : ι, gradF z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  have hdf : ∀ z w, df z w = ∑ j, gradF z j * w j := fun z w ↦ by simp [df, smul_eq_mul]
  have hcv : ConvexOn ℝ C negEntropyReg := ⟨hC, fun x hx y hy a b ha hb hab ↦ by
    simp only [negEntropyReg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      have hml := Real.convexOn_mul_log.2 (hCnn hx j) (hCnn hy j) ha hb hab
      simp only [smul_eq_mul] at hml; linarith⟩
  have hrate := mirrorDescent_linear_rate (C := C) (U := {z ∈ C | ∀ j, 0 < z j})
    (h := negEntropyReg) (F := F) (df := df) hL (fun _ hz ↦ hz.1) hcv
    (fun _ hz ↦ (hasFDerivAt_negEntropyReg hz.2).differentiableAt)
    (fun z' hz' z hz ↦ by
      rw [hdf, ← vecKLDivergence_eq_bregmanDivergence (hCnn hz') hz.2]
      exact hBC z' hz' z hz.1 hz.2)
    (fun t ↦ ⟨hzC t, hzPos t⟩) (fun t ↦ isMinOn_iff.mpr fun z hz ↦ by
      have hle := isMinOn_iff.mp (hmin t) z hz
      rw [mdKLSubproblem_def, mdKLSubproblem_def,
        vecKLDivergence_eq_bregmanDivergence (hCnn (hzC (t + 1))) (hzPos t),
        vecKLDivergence_eq_bregmanDivergence (hCnn hz) (hzPos t)] at hle
      simpa only [hdf, Pi.sub_apply] using hle)
  exact ⟨hrate.1, fun zStar hzStar t ht ↦ by
    rw [vecKLDivergence_eq_bregmanDivergence (hCnn hzStar) (hzPos 0)]
    exact hrate.2 zStar hzStar t ht⟩

private lemma pos_of_isMinOn_affine_add_entropic {E α : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype α] {C : Set E} (hC : Convex ℝ C) {x x₀ : E} (hx : x ∈ C) (hx₀ : x₀ ∈ C)
    {L : E → ℝ} (hL : ∀ θ, L (x + θ • (x₀ - x)) - L x = θ * (L x₀ - L x))
    {P : E → α → ℝ} (hP : ∀ θ j, P (x + θ • (x₀ - x)) j = (1 - θ) * P x j + θ * P x₀ j)
    (hPx : ∀ j, 0 ≤ P x j) (hPx₀ : ∀ j, 0 < P x₀ j) {Γ : ℝ} (hΓ : 0 < Γ)
    (hmin : IsMinOn (fun y ↦ L y + Γ * ∑ j, P y j * Real.log (P y j)) C x) :
    ∀ j, 0 < P x j := by
  classical
  intro j₀; by_contra hnot
  have hj₀ : P x j₀ = 0 := le_antisymm (le_of_not_gt hnot) (hPx j₀)
  let c₀ := P x₀ j₀; have hc₀ : 0 < c₀ := hPx₀ j₀
  let A := (L x₀ - L x) / Γ +
    ∑ j ∈ Finset.univ.erase j₀, (P x₀ j * Real.log (P x₀ j) - P x j * Real.log (P x j))
  have hbd : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ A + c₀ * Real.log (θ * c₀) := fun θ hθ ↦ by
    have h0 := sub_nonneg.mpr <| isMinOn_iff.mp hmin (x + θ • (x₀ - x)) <|
      hC.add_smul_sub_mem hx hx₀ (Ioo_subset_Icc_self hθ)
    have hdiff : ∑ j, (P (x + θ • (x₀ - x)) j * Real.log (P (x + θ • (x₀ - x)) j) -
          P x j * Real.log (P x j)) ≤
        θ * (c₀ * Real.log (θ * c₀) + ∑ j ∈ Finset.univ.erase j₀,
          (P x₀ j * Real.log (P x₀ j) - P x j * Real.log (P x j))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), mul_add, hP θ j₀, hj₀]
      simp only [sub_zero, zero_add, Real.log_zero, mul_zero, c₀, mul_assoc]
      refine add_le_add_right ?_ (θ * (P x₀ j₀ * Real.log (θ * P x₀ j₀)))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [hP θ j]
      have hcv := Real.convexOn_mul_log.2 (hPx j) (hPx₀ j).le (sub_nonneg.mpr hθ.2.le)
        hθ.1.le (by ring)
      simp only [smul_eq_mul] at hcv; linarith
    rw [Finset.sum_sub_distrib] at hdiff
    have hmul := mul_le_mul_of_nonneg_left hdiff hΓ.le
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos hθ.1 hΓ)
    have hA : (θ * Γ) * A = θ * (L x₀ - L x) + Γ * (θ * ∑ j ∈ Finset.univ.erase j₀,
        (P x₀ j * Real.log (P x₀ j) - P x j * Real.log (P x j))) := by
      dsimp only [A]; field_simp [hΓ.ne']
    linarith [hL θ]
  let θ₀ := min (1 / 2 : ℝ) (Real.exp (-(|A| + 1) / c₀) / c₀)
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (div_pos (Real.exp_pos _) hc₀)
  have hmul := mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos hθ₀ hc₀)
    ((le_div_iff₀ hc₀).mp (min_le_right _ _))).trans_eq (Real.log_exp _)) hc₀.le
  rw [mul_div_cancel₀ _ hc₀.ne'] at hmul
  linarith [hbd θ₀ ⟨hθ₀, (min_le_left _ _).trans_lt (by norm_num)⟩, le_abs_self A]

/-- Positivity preservation of KL Mirror Descent minimizers on convex domains. -/
theorem mdKLSubproblem_minimizer_pos {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    (hCnn : C ⊆ {z | ∀ j, 0 ≤ z j}) {gradF : (ι → ℝ) → (ι → ℝ)} {Γ : ℝ} (hΓ : 0 < Γ)
    {z₀ z_t z_next : ι → ℝ} (hz₀C : z₀ ∈ C) (hz₀pos : ∀ j, 0 < z₀ j)
    (hz_t : ∀ j, 0 < z_t j) (hz_nextC : z_next ∈ C)
    (hmin : IsMinOn (mdKLSubproblem gradF Γ z_t) C z_next) : ∀ j, 0 < z_next j := by
  let L : (ι → ℝ) → ℝ := fun z ↦ (∑ j, (gradF z_t j - Γ * (Real.log (z_t j) + 1)) * z j) +
    ∑ j, (Γ * z_t j - gradF z_t j * z_t j)
  have heq : ∀ z ∈ C, mdKLSubproblem gradF Γ z_t z = L z + Γ * ∑ j, z j * Real.log (z j) :=
    fun z hz ↦ by
      rw [mdKLSubproblem_def, vecKLDivergence_def]; dsimp only [L]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [kl_eq_sub_linear (hCnn hz j) (hz_t j)]; ring
  refine pos_of_isMinOn_affine_add_entropic hC hz_nextC hz₀C (L := L) (P := fun z ↦ z)
    (fun θ ↦ by dsimp only [L]; rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun _ _ ↦ by simp; ring)
    (fun _ _ ↦ by simp; ring) (hCnn hz_nextC) hz₀pos hΓ
    (isMinOn_iff.mpr fun z hz ↦ by rw [← heq z hz, ← heq z_next hz_nextC]; exact hmin hz)

/-! ### Lemma 9: Exact Shmyrev Bregman Gap and $1$-Bregman Convexity -/

/-- Partial-derivative map $\nabla F(b)_{ij} = \ln p_j(b) - \ln v_{ij}$ (`appendix_PR.tex:24`). -/
noncomputable def shmyrevGrad {N M : Type*} [Fintype N] (v b : N → M → ℝ) (i : N) (j : M) : ℝ :=
  Real.log (totalGoodSpending b j) - Real.log (v i j)

theorem shmyrevGrad_def {N M : Type*} [Fintype N] (v b : N → M → ℝ) :
    shmyrevGrad v b = fun i j ↦ Real.log (totalGoodSpending b j) - Real.log (v i j) := by rfl

@[simp, grind =]
theorem shmyrevGrad_apply {N M : Type*} [Fintype N] (v b : N → M → ℝ) (i : N) (j : M) :
    shmyrevGrad v b i j = Real.log (totalGoodSpending b j) - Real.log (v i j) := by rfl

private lemma shmyrevObj_eq_linear_add_entropic {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) (v b : N → M → ℝ) : shmyrevObj K v b = (∑ i, K i) -
      (∑ i, ∑ j, b i j * (Real.log (v i j) + 1)) +
      ∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j) := by
  rw [shmyrevObj_def]; simp only [shmyrevUnspent_apply, mul_add, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Fréchet derivative of `shmyrevObj K v` at $b > 0$ (`appendix_PR.tex:24`). -/
theorem hasFDerivAt_shmyrevObj {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    (K : N → ℝ) {v : N → M → ℝ} (_hv : ∀ i j, 0 < v i j)
    {b : N → M → ℝ} (hb : ∀ i j, 0 < b i j) :
    HasFDerivAt (shmyrevObj K v) (∑ i : N, ∑ j : M, shmyrevGrad v b i j •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ M → ℝ) i))) b := by
  let projIJ : N → M → (N → M → ℝ) →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ M → ℝ) i)
  have hpj : ∀ j, HasFDerivAt (fun c : N → M → ℝ ↦ totalGoodSpending c j)
      (∑ i : N, projIJ i j) b := fun j ↦ by
    simpa only [projIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      funext fun c ↦ totalGoodSpending_apply c j] using
      HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (projIJ i j).hasFDerivAt
  have hpj_pos : ∀ j, 0 < totalGoodSpending b j := fun j ↦
    (totalGoodSpending_apply b j).symm ▸ Finset.sum_pos (fun i _ ↦ hb i j) Finset.univ_nonempty
  have h1 := (hasFDerivAt_const (∑ i, K i) b).fun_sub
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasFDerivAt.fun_sum
      fun j (_ : j ∈ Finset.univ) ↦ (projIJ i j).hasFDerivAt.mul_const (Real.log (v i j) + 1))
  have h2 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (Real.hasDerivAt_mul_log (hpj_pos j).ne').comp_hasFDerivAt b (hpj j)
  have hsum_eq : (∑ i : N, ∑ j : M, shmyrevGrad v b i j • projIJ i j) =
      (0 - ∑ i : N, ∑ j : M, (Real.log (v i j) + 1) • projIJ i j) +
        ∑ j : M, (Real.log (totalGoodSpending b j) + 1) • ∑ i : N, projIJ i j := by
    ext c; simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, projIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, shmyrevGrad_apply]
    rw [show ∑ j : M, (Real.log (totalGoodSpending b j) + 1) * ∑ i : N, c i j =
        ∑ i : N, ∑ j : M, (Real.log (totalGoodSpending b j) + 1) * c i j by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
    simp_rw [zero_sub, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change HasFDerivAt (shmyrevObj K v) (∑ i : N, ∑ j : M, shmyrevGrad v b i j • projIJ i j) b
  rw [funext (shmyrevObj_eq_linear_add_entropic K v), hsum_eq]
  simpa only [Function.comp_def, projIJ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using h1.fun_add h2

private lemma shmyrevObj_bregman_gap_of_price_pos {N M : Type*} [Fintype N] [Fintype M]
    (K : N → ℝ) (v : N → M → ℝ) {b' b : N → M → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hp : ∀ j, 0 < totalGoodSpending b j) :
    shmyrevObj K v b' - shmyrevObj K v b -
        (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) =
      vecKLDivergence (totalGoodSpending b') (totalGoodSpending b) := by
  rw [shmyrevObj_eq_linear_add_entropic, shmyrevObj_eq_linear_add_entropic, vecKLDivergence_def]
  have h1 : (∑ i, ∑ j, b i j * (Real.log (v i j) + 1)) -
      (∑ i, ∑ j, b' i j * (Real.log (v i j) + 1)) -
      (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) =
      ∑ j, (Real.log (totalGoodSpending b j) + 1) *
        (totalGoodSpending b j - totalGoodSpending b' j) := by
    simp only [shmyrevGrad_apply, ← Finset.sum_sub_distrib]
    rw [show ∑ i : N, ∑ j : M, (b i j * (Real.log (v i j) + 1) -
        b' i j * (Real.log (v i j) + 1) -
        (Real.log (totalGoodSpending b j) - Real.log (v i j)) * (b' i j - b i j)) =
        ∑ i : N, ∑ j : M, (Real.log (totalGoodSpending b j) + 1) * (b i j - b' i j) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, totalGoodSpending_apply,
        totalGoodSpending_apply]
  have h2 : ∑ j, Optimization.klDivergenceScalar (totalGoodSpending b' j)
      (totalGoodSpending b j) =
      (∑ j, totalGoodSpending b' j * Real.log (totalGoodSpending b' j)) -
      (∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j)) +
      ∑ j, (Real.log (totalGoodSpending b j) + 1) *
        (totalGoodSpending b j - totalGoodSpending b' j) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [kl_eq_sub_linear ((totalGoodSpending_apply b' j).symm ▸
        Finset.sum_nonneg fun i _ ↦ hb' i j) (hp j)]; ring
  linarith

/-- Exact Shmyrev Bregman-gap identity (`appendix_PR.tex:26-37`). -/
theorem shmyrevObj_bregman_gap_eq_kl_prices {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    (K : N → ℝ) {v : N → M → ℝ} (_hv : ∀ i j, 0 < v i j) {b' b : N → M → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    shmyrevObj K v b' - shmyrevObj K v b -
        (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) =
      vecKLDivergence (totalGoodSpending b') (totalGoodSpending b) :=
  shmyrevObj_bregman_gap_of_price_pos K v hb' fun j ↦
    (totalGoodSpending_apply b j).symm ▸ Finset.sum_pos (fun i _ ↦ hb i j) Finset.univ_nonempty

/-- **Lemma 9** (`lem:one-Bregman-convex`, gradient-inner-product form). -/
theorem isBregmanConvexOn_shmyrevObj_kl {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    (K : N → ℝ) {v : N → M → ℝ} (hv : ∀ i j, 0 < v i j) {b' b : N → M → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    shmyrevObj K v b + (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) ≤ shmyrevObj K v b' ∧
      shmyrevObj K v b' ≤ shmyrevObj K v b +
        (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) +
        1 * ∑ i, vecKLDivergence (b' i) (b i) := by
  have hgap := shmyrevObj_bregman_gap_eq_kl_prices K hv hb' hb
  have hnn := vecKLDivergence_nonneg (fun j ↦ (totalGoodSpending_apply b' j).symm ▸
    Finset.sum_nonneg fun i _ ↦ hb' i j) fun j ↦ (totalGoodSpending_apply b j).symm ▸
    Finset.sum_pos (fun i _ ↦ hb i j) Finset.univ_nonempty
  have href := vecKLDivergence_totalGoodSpending_le hb' hb; exact ⟨by linarith, by linarith⟩

/-- **Lemma 9** (`lem:one-Bregman-convex`, `IsBregmanConvexOn` form on uncurried profiles). -/
theorem isBregmanConvexOn_shmyrevObj {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    (K : N → ℝ) {v : N → M → ℝ} (hv : ∀ i j, 0 < v i j) :
    IsBregmanConvexOn {z : N × M → ℝ | ∀ p, 0 ≤ z p} {z : N × M → ℝ | ∀ p, 0 < z p}
      1 negEntropyReg (fun z : N × M → ℝ ↦ shmyrevObj K v (Function.curry z)) := by
  rw [isBregmanConvexOn_def]; intro z' hz' z hz
  let e : (N × M → ℝ) →L[ℝ] (N → M → ℝ) :=
    (LinearEquiv.curry ℝ ℝ N M).toContinuousLinearEquiv.toContinuousLinearMap
  have hfd := (hasFDerivAt_shmyrevObj K hv (b := Function.curry z)
    (fun i j ↦ hz (i, j))).comp z e.hasFDerivAt
  change _ ∧ _
  rw [show (fun w : N × M → ℝ ↦ shmyrevObj K v (Function.curry w)) =
      shmyrevObj K v ∘ Function.curry from rfl, hfd.fderiv, ContinuousLinearMap.comp_apply,
    ← vecKLDivergence_eq_bregmanDivergence hz' hz,
    show (∑ i : N, ∑ j : M, shmyrevGrad v (Function.curry z) i j •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ M → ℝ) i))) (e (z' - z)) =
      ∑ i : N, ∑ j : M, shmyrevGrad v (Function.curry z) i j *
        (Function.curry z' i j - Function.curry z i j) by simp [e, smul_eq_mul],
    show vecKLDivergence z' z = ∑ i, vecKLDivergence (Function.curry z' i) (Function.curry z i) by
      simpa [Function.uncurry_curry] using vecKLDivergence_uncurry (Function.curry z')
        (Function.curry z)]
  exact isBregmanConvexOn_shmyrevObj_kl K hv (fun i j ↦ hz' (i, j)) (fun i j ↦ hz (i, j))

/-! ### Derivation of `PR-QLIN` from Mirror Descent (`appendix_PR.tex:49-74`) -/

/-- Positivity of `prQlinStep` from any positive spending profile $b > 0$. -/
theorem prQlinStep_pos {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb : ∀ i j, 0 < b i j) : ∀ i j, 0 < prQlinStep K v b i j := fun i j ↦ by
  rw [prQlinStep_apply]
  have hvy := mul_pos (hv i j) ((marketShare_apply b i j).symm ▸ div_pos (hb i j)
    ((totalGoodSpending_apply b j).symm ▸ Finset.sum_pos (fun k _ ↦ hb k j) Finset.univ_nonempty))
  split_ifs with hgt; exacts [mul_pos (div_pos hvy ((hK i).trans hgt)) (hK i), hvy]

/-- Feasibility of `prQlinStep` from any positive spending profile $b > 0$. -/
theorem isFeasibleSpending_prQlinStep {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb : ∀ i j, 0 < b i j) : IsFeasibleSpending K (prQlinStep K v b) :=
  isFeasibleSpending_iff.mpr fun i ↦ mem_budgetSet_iff.mpr
    ⟨fun j ↦ (prQlinStep_pos hK hv hb i j).le, by
      simp only [prQlinStep_apply]; split_ifs with hgt
      · rw [← Finset.sum_mul, ← Finset.sum_div, ← prGrossUtility_apply,
          div_self ((hK i).trans hgt).ne', one_mul]
      · rw [← prGrossUtility_apply]; exact le_of_not_gt hgt⟩

/-- Positivity of all iterates `prQlinIter K v b₀ t` from a positive starting profile. -/
theorem prQlinIter_pos {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b₀ : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb₀ : ∀ i j, 0 < b₀ i j) : ∀ t i j, 0 < prQlinIter K v b₀ t i j
  | 0 => by simpa only [prQlinIter_zero] using hb₀
  | t + 1 => by
      simpa only [prQlinIter_succ] using prQlinStep_pos hK hv (prQlinIter_pos hK hv hb₀ t)

/-- Feasibility of all positive-time iterates `prQlinIter K v b₀ (t + 1)`. -/
theorem isFeasibleSpending_prQlinIter_succ {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b₀ : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb₀ : ∀ i j, 0 < b₀ i j) (t : ℕ) : IsFeasibleSpending K (prQlinIter K v b₀ (t + 1)) := by
  rw [prQlinIter_succ]; exact isFeasibleSpending_prQlinStep hK hv (prQlinIter_pos hK hv hb₀ t)

private lemma mdSubproblem_sub_prQlinStep_ge_kl {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b b' : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb : ∀ i j, 0 < b i j) (hb' : IsFeasibleSpending K b') :
    ∑ i, vecKLDivergence (b' i) (prQlinStep K v b i) ≤
      ((∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) + ∑ i, vecKLDivergence (b' i) (b i)) -
      ((∑ i, ∑ j, shmyrevGrad v b i j * (prQlinStep K v b i j - b i j)) +
        ∑ i, vecKLDivergence (prQlinStep K v b i) (b i)) := by
  have hstep := prQlinStep_pos hK hv hb
  have hb'_nn : ∀ i j, 0 ≤ b' i j := fun i j ↦
    (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb') i)).1 j
  have hp_pos : ∀ j, 0 < totalGoodSpending b j := fun j ↦
    (totalGoodSpending_apply b j).symm ▸ Finset.sum_pos (fun i _ ↦ hb i j) Finset.univ_nonempty
  have ha_pos : ∀ i j, 0 < v i j * marketShare b i j := fun i j ↦
    mul_pos (hv i j) ((marketShare_apply b i j).symm ▸ div_pos (hb i j) (hp_pos j))
  rw [show ((∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) +
      ∑ i, vecKLDivergence (b' i) (b i)) -
      ((∑ i, ∑ j, shmyrevGrad v b i j * (prQlinStep K v b i j - b i j)) +
      ∑ i, vecKLDivergence (prQlinStep K v b i) (b i)) = ∑ i, ∑ j,
        (Optimization.klDivergenceScalar (b' i j) (v i j * marketShare b i j) -
          Optimization.klDivergenceScalar (prQlinStep K v b i j)
            (v i j * marketShare b i j)) by
    simp only [vecKLDivergence_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kl_eq_sub_linear (hb'_nn i j) (hb i j), kl_eq_sub_linear (hstep i j).le (hb i j),
      kl_eq_sub_linear (hb'_nn i j) (ha_pos i j), kl_eq_sub_linear (hstep i j).le (ha_pos i j),
      shmyrevGrad_apply, marketShare_apply, Real.log_mul (hv i j).ne'
      (div_pos (hb i j) (hp_pos j)).ne', Real.log_div (hb i j).ne' (hp_pos j).ne']; ring]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbi := mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb') i)
  rw [vecKLDivergence_def]; by_cases hgt : K i < prGrossUtility v b i
  · have hS : 0 < prGrossUtility v b i := (hK i).trans hgt
    simp_rw [show ∀ j, Optimization.klDivergenceScalar (b' i j) (v i j * marketShare b i j) -
        Optimization.klDivergenceScalar (prQlinStep K v b i j) (v i j * marketShare b i j) =
        Optimization.klDivergenceScalar (b' i j) (prQlinStep K v b i j) +
          (Real.log (prGrossUtility v b i) - Real.log (K i)) *
            (prQlinStep K v b i j - b' i j) from fun j ↦ by
      have hlog_p : Real.log (prQlinStep K v b i j) = Real.log (v i j * marketShare b i j) +
          Real.log (K i) - Real.log (prGrossUtility v b i) := by
        rw [show prQlinStep K v b i j = (v i j * marketShare b i j) * (K i / prGrossUtility v b i)
          by simp only [prQlinStep_apply, hgt, ↓reduceIte]; ring, Real.log_mul (ha_pos i j).ne'
          (div_pos (hK i) hS).ne', Real.log_div (hK i).ne' hS.ne']; ring
      rw [kl_eq_sub_linear (hbi.1 j) (ha_pos i j), kl_eq_sub_linear (hstep i j).le (ha_pos i j),
        kl_eq_sub_linear (hbi.1 j) (hstep i j), hlog_p]; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      show ∑ j, prQlinStep K v b i j = K i by simp only [prQlinStep_apply, hgt, ↓reduceIte,
        ← Finset.sum_mul, ← Finset.sum_div, ← prGrossUtility_apply, div_self hS.ne', one_mul]]
    linarith [mul_nonneg (sub_nonneg.mpr (Real.log_le_log (hK i) hgt.le)) (sub_nonneg.mpr hbi.2)]
  · simp_rw [show ∀ j, prQlinStep K v b i j = v i j * marketShare b i j from fun j ↦ by
      simp only [prQlinStep_apply, hgt, ↓reduceIte]]
    simp only [Optimization.klDivergenceScalar_self, sub_zero, le_rfl]

/-- **Optimality of `PR-QLIN` as a Mirror Descent step** (`appendix_PR.tex:49-74`). -/
theorem isMinOn_mdSubproblem_prQlinStep {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb : ∀ i j, 0 < b i j) : IsMinOn (fun b' : N → M → ℝ ↦
      (∑ i, ∑ j, shmyrevGrad v b i j * (b' i j - b i j)) + ∑ i, vecKLDivergence (b' i) (b i))
      {b' | IsFeasibleSpending K b'} (prQlinStep K v b) :=
  isMinOn_iff.mpr fun b' hb' ↦ by
    linarith [mdSubproblem_sub_prQlinStep_ge_kl hK hv hb hb',
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ vecKLDivergence_nonneg
        (fun j ↦ (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb') i)).1 j)
        (prQlinStep_pos hK hv hb i)]

/-- **Uniqueness of the `PR-QLIN` Mirror Descent minimizer** (`appendix_PR.tex:49-74`). -/
theorem eq_prQlinStep_of_isMinOn_mdSubproblem {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b b' : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb : ∀ i j, 0 < b i j) (hb' : IsFeasibleSpending K b')
    (hmin : IsMinOn (fun c : N → M → ℝ ↦
        (∑ i, ∑ j, shmyrevGrad v b i j * (c i j - b i j)) + ∑ i, vecKLDivergence (c i) (b i))
      {c | IsFeasibleSpending K c} b') : b' = prQlinStep K v b := by
  have hge := mdSubproblem_sub_prQlinStep_ge_kl hK hv hb hb'
  have hle := isMinOn_iff.mp hmin (prQlinStep K v b) (isFeasibleSpending_prQlinStep hK hv hb)
  have hstep := prQlinStep_pos hK hv hb
  have hb'_nn : ∀ i j, 0 ≤ b' i j := fun i j ↦
    (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb') i)).1 j
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    vecKLDivergence_nonneg (hb'_nn i) (hstep i)).mp (le_antisymm (by linarith)
      (Finset.sum_nonneg fun i _ ↦ vecKLDivergence_nonneg (hb'_nn i) (hstep i)))
  ext i j; exact congr_fun
    ((vecKLDivergence_eq_zero_iff (hb'_nn i) (hstep i)).mp (hall i (Finset.mem_univ i))) j

/-! ### Convergence Rate and Global Convergence of `PR-QLIN` (`thm:pr-qlin`) -/

/-- $O(1/t)$ Shmyrev objective convergence of `PR-QLIN` from a feasible positive start $b_0$. -/
theorem prQlin_shmyrevObj_rate_of_feasible {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b₀ : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb₀ : ∀ i j, 0 < b₀ i j) (hb₀_feas : IsFeasibleSpending K b₀) :
    (∀ t, shmyrevObj K v (prQlinIter K v b₀ (t + 1)) ≤ shmyrevObj K v (prQlinIter K v b₀ t)) ∧
      ∀ bStar, IsFeasibleSpending K bStar → ∀ t : ℕ, 1 ≤ t →
        shmyrevObj K v (prQlinIter K v b₀ t) - shmyrevObj K v bStar ≤
          (∑ i, vecKLDivergence (bStar i) (b₀ i)) / (t : ℝ) := by
  have hfeas : ∀ t, IsFeasibleSpending K (prQlinIter K v b₀ t)
    | 0 => by simpa only [prQlinIter_zero] using hb₀_feas
    | t + 1 => isFeasibleSpending_prQlinIter_succ hK hv hb₀ t
  have hstep : ∀ bStar, IsFeasibleSpending K bStar → ∀ t,
      shmyrevObj K v (prQlinIter K v b₀ (t + 1)) - shmyrevObj K v bStar ≤
        (∑ i, vecKLDivergence (bStar i) (prQlinIter K v b₀ t i)) -
          ∑ i, vecKLDivergence (bStar i) (prQlinIter K v b₀ (t + 1) i) := fun bStar hbS t ↦ by
    have hpt := prQlinIter_pos hK hv hb₀ t; have hps := prQlinIter_pos hK hv hb₀ (t + 1)
    have hmd := mdSubproblem_sub_prQlinStep_ge_kl hK hv hpt hbS; rw [← prQlinIter_succ] at hmd
    linarith [(isBregmanConvexOn_shmyrevObj_kl K hv (fun i j ↦ (hps i j).le) hpt).2,
      (isBregmanConvexOn_shmyrevObj_kl K hv
        (fun i j ↦ (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hbS) i)).1 j) hpt).1]
  have hdesc : ∀ t, shmyrevObj K v (prQlinIter K v b₀ (t + 1)) ≤
      shmyrevObj K v (prQlinIter K v b₀ t) := fun t ↦ by
    have h1 := hstep (prQlinIter K v b₀ t) (hfeas t) t
    have h0 : ∑ i, vecKLDivergence (prQlinIter K v b₀ t i) (prQlinIter K v b₀ t i) = 0 := by
      simp [vecKLDivergence_def]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ vecKLDivergence_nonneg
      (fun j ↦ (prQlinIter_pos hK hv hb₀ t i j).le) (prQlinIter_pos hK hv hb₀ (t + 1) i)]
  refine ⟨hdesc, fun bStar hbS t ht ↦ ?_⟩
  simpa only [one_mul, prQlinIter_zero] using rate_of_step_telescope
    (f := fun k ↦ shmyrevObj K v (prQlinIter K v b₀ k))
    (d := fun k ↦ ∑ i, vecKLDivergence (bStar i) (prQlinIter K v b₀ k i)) (L := 1) zero_le_one
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ vecKLDivergence_nonneg
      (fun j ↦ (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hbS) i)).1 j)
      (prQlinIter_pos hK hv hb₀ k i))
    hdesc (fun k ↦ by simpa only [one_mul] using hstep bStar hbS k) ht

/-- $O(1/t)$ Shmyrev objective convergence of `PR-QLIN` from an arbitrary positive $b_0 > 0$. -/
theorem prQlin_shmyrevObj_rate {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    {K : N → ℝ} {v b₀ : N → M → ℝ} (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j)
    (hb₀ : ∀ i j, 0 < b₀ i j) {bStar : N → M → ℝ} (hbStar : IsFeasibleSpending K bStar)
    {t : ℕ} (ht : 1 ≤ t) : shmyrevObj K v (prQlinIter K v b₀ (t + 1)) - shmyrevObj K v bStar ≤
      (∑ i, vecKLDivergence (bStar i) (prQlinStep K v b₀ i)) / (t : ℝ) := by
  rw [prQlinIter_def, Function.iterate_succ_apply, ← prQlinIter_def]
  exact (prQlin_shmyrevObj_rate_of_feasible hK hv (prQlinStep_pos hK hv hb₀)
    (isFeasibleSpending_prQlinStep hK hv hb₀)).2 bStar hbStar t ht

/-! ### Shmyrev Minimality Characterization and Global Convergence (`thm:pr-qlin`) -/

private lemma convex_feasibleSpending {N M : Type*} [Fintype M] (K : N → ℝ) :
    Convex ℝ {b : N → M → ℝ | IsFeasibleSpending K b} := fun b₁ hb₁ b₂ hb₂ a c ha hc hac ↦ by
  change IsFeasibleSpending K _ at hb₁ hb₂ ⊢
  rw [isFeasibleSpending_iff] at hb₁ hb₂ ⊢; intro i; rw [mem_budgetSet_iff]
  have h1 := mem_budgetSet_iff.mp (hb₁ i); have h2 := mem_budgetSet_iff.mp (hb₂ i)
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (h1.1 j)) (mul_nonneg hc (h2.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ j, b₁ i j + c * ∑ j, b₂ i j ≤ a * K i + c * K i :=
        add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hc)
    _ = K i := by rw [← add_mul, hac, one_mul]

private lemma max_budgetSet_of_strictMonoOn {N M : Type*} [Fintype M] [Nonempty M] {K : N → ℝ}
    {i : N} (hK : 0 < K i) {T : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictMonoOn φ T) (h0T : (0 : ℝ) ∈ T)
    (hφ0 : φ 0 = 0) {w : M → ℝ} (hwT : ∀ j, w j ∈ T) {c : M → ℝ} (hc : c ∈ budgetSet K i)
    (hmax : ∀ c' ∈ budgetSet K i, ∑ j, w j * c' j ≤ ∑ j, w j * c j) :
    ∀ c' ∈ budgetSet K i, ∑ j, φ (w j) * c' j ≤ ∑ j, φ (w j) * c j := by
  classical
  let μ := max 0 (Finset.univ.sup' Finset.univ_nonempty w)
  have hw_le : ∀ j, w j ≤ μ :=
    fun j ↦ (Finset.le_sup' w (Finset.mem_univ j)).trans (le_max_right _ _)
  have hμT : μ ∈ T := by
    rcases le_total 0 (Finset.univ.sup' Finset.univ_nonempty w) with h | h
    · obtain ⟨jM, _, hjM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
      rw [show μ = w jM by simp [μ, max_eq_right h, hjM]]; exact hwT jM
    · rw [show μ = 0 by simp [μ, max_eq_left h]]; exact h0T
  have hid (u : M → ℝ) (m : ℝ) (d : M → ℝ) :
      m * K i - ∑ j, u j * d j = (∑ j, (m - u j) * d j) + m * (K i - ∑ j, d j) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hge : μ * K i ≤ ∑ j, w j * c j := by
    by_cases hs : Finset.univ.sup' Finset.univ_nonempty w ≤ 0
    · simpa [μ, max_eq_left hs] using
        hmax 0 (mem_budgetSet_iff.mpr ⟨fun _ ↦ le_rfl, by simp [hK.le]⟩)
    · obtain ⟨jM, _, hjM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
      have h1 := hmax (fun j ↦ if j = jM then K i else 0)
        (mem_budgetSet_iff.mpr ⟨fun _ ↦ by split_ifs <;> linarith, by simp⟩)
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      rwa [show μ = w jM by simp [μ, max_eq_right (le_of_not_ge hs), hjM]]
  have hci := mem_budgetSet_iff.mp hc
  have hS1_nn : 0 ≤ ∑ j, (μ - w j) * c j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hw_le j)) (hci.1 j)
  have hS2_nn : 0 ≤ μ * (K i - ∑ j, c j) := mul_nonneg (le_max_left _ _) (sub_nonneg.mpr hci.2)
  have h0_both := hid w μ c
  have hφ_eq : φ μ * K i - ∑ j, φ (w j) * c j = 0 := by
    rw [hid]
    have hA : ∑ j, (φ μ - φ (w j)) * c j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (sub_nonneg.mpr (hw_le k)) (hci.1 k)).mp (by linarith) j (Finset.mem_univ j))
        with hmw | hcj
      · rw [sub_eq_zero.mp hmw, sub_self, zero_mul]
      · rw [hcj, mul_zero]
    have hB : φ μ * (K i - ∑ j, c j) = 0 := by
      rcases mul_eq_zero.mp (show μ * (K i - ∑ j, c j) = 0 by linarith) with hm0 | hK0
      · rw [hm0, hφ0, zero_mul]
      · rw [hK0, mul_zero]
    rw [hA, hB, add_zero]
  intro c' hc'; have hc'i := mem_budgetSet_iff.mp hc'
  have hφ_ge : 0 ≤ φ μ * K i - ∑ j, φ (w j) * c' j := by
    rw [hid]; exact add_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hφ.monotoneOn (hwT j) hμT (hw_le j))) (hc'i.1 j))
      (mul_nonneg (hφ0 ▸ hφ.monotoneOn h0T hμT (le_max_left _ _)) (sub_nonneg.mpr hc'i.2))
  linarith

private lemma optimal_fmUtility_iff_max_log {N M : Type*} [Fintype M] [Nonempty M]
    {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {i : N} {bi : M → ℝ}
    (hK : 0 < K i) (hv : ∀ j, 0 < v i j) (hp : ∀ j, 0 < p j) (hbi : bi ∈ budgetSet K i) :
    IsOptimalBudgetAllocation K v p i bi ↔ ∀ c' ∈ budgetSet K i,
      ∑ j, Real.log (v i j / p j) * c' j ≤ ∑ j, Real.log (v i j / p j) * bi j := by
  rw [isOptimalBudgetAllocation_iff, and_iff_right hbi]
  simp_rw [show ∀ d : M → ℝ, fmUtility v p i d = ∑ j, (v i j / p j - 1) * d j from fun d ↦ by
    rw [fmUtility_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hr : ∀ j, 0 < v i j / p j := fun j ↦ div_pos (hv j) (hp j)
  refine ⟨fun hmax ↦ by
    simpa only [sub_add_cancel] using max_budgetSet_of_strictMonoOn hK (T := Ioi (-1 : ℝ))
      (φ := fun x ↦ Real.log (x + 1))
      (fun x hx _ _ hxy ↦ Real.log_lt_log (by linarith [hx.out]) (by linarith))
      (by norm_num) (by simp) (fun j ↦ by change -1 < _; linarith [hr j]) hbi hmax, fun hmax ↦ ?_⟩
  simpa only [show ∀ j, Real.exp (Real.log (v i j / p j)) - 1 = v i j / p j - 1 from fun j ↦ by
    rw [Real.exp_log (hr j)]] using max_budgetSet_of_strictMonoOn hK (T := univ)
    (φ := fun y ↦ Real.exp y - 1) (fun _ _ _ _ hxy ↦ sub_lt_sub_right (Real.exp_lt_exp.mpr hxy) 1)
    (mem_univ 0) (by simp) (fun _ ↦ mem_univ _) hbi hmax

private lemma vecKLDivergence_prices_le_shmyrevObj_sub {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty M] {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b c : N → M → ℝ} (hK : ∀ i, 0 < K i)
    (hv : ∀ i j, 0 < v i j) (hme : IsMarketEquilibriumPair K v p b)
    (hc : IsFeasibleSpending K c) :
    vecKLDivergence (totalGoodSpending c) p ≤ shmyrevObj K v c - shmyrevObj K v b := by
  rcases isMarketEquilibriumPair_iff.mp hme with ⟨hp_pos, hopt, hclear⟩
  have hp_eq : totalGoodSpending b = p := funext hclear
  have hgap := shmyrevObj_bregman_gap_of_price_pos K v (fun i j ↦
    (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hc) i)).1 j) (hp_eq.symm ▸ hp_pos)
  rw [hp_eq] at hgap
  have hlin : 0 ≤ ∑ i, ∑ j, shmyrevGrad v b i j * (c i j - b i j) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hlog := (optimal_fmUtility_iff_max_log (hK i) (hv i) hp_pos
        (isOptimalBudgetAllocation_iff.mp (hopt i)).1).mp (hopt i)
        (c i) ((isFeasibleSpending_iff.mp hc) i)
      linarith [show ∑ j, (Real.log (p j) - Real.log (v i j)) * (c i j - b i j) =
          (∑ j, Real.log (v i j / p j) * b i j) - ∑ j, Real.log (v i j / p j) * c i j by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Real.log_div (hv i j).ne' (hp_pos j).ne']; ring,
        show ∑ j, shmyrevGrad v b i j * (c i j - b i j) =
          ∑ j, (Real.log (p j) - Real.log (v i j)) * (c i j - b i j) from
          Finset.sum_congr rfl fun j _ ↦ by rw [shmyrevGrad_apply, hclear]]
  linarith

private lemma isMarketEquilibriumSpending_iff_shmyrevMin {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] {K : N → ℝ} {v b : N → M → ℝ} (hK : ∀ i, 0 < K i)
    (hv : ∀ i j, 0 < v i j) (hb_feas : IsFeasibleSpending K b) :
    IsMarketEquilibriumSpending K v b ↔
      IsMinOn (shmyrevObj K v) {c | IsFeasibleSpending K c} b := by
  rw [isMarketEquilibriumSpending_iff]; constructor
  · rintro ⟨p, hme⟩; exact isMinOn_iff.mpr fun c hc ↦ by
      linarith [vecKLDivergence_prices_le_shmyrevObj_sub hK hv hme hc, vecKLDivergence_nonneg
        (fun j ↦ (totalGoodSpending_apply c j).symm ▸ Finset.sum_nonneg fun i _ ↦
          (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hc) i)).1 j)
        (isMarketEquilibriumPair_iff.mp hme).1]
  · intro hmin; classical
    have hcard : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let b₀ : N → M → ℝ := fun i _ ↦ K i / (Fintype.card M : ℝ)
    let L : (N → M → ℝ) → ℝ := fun c ↦ (∑ i, K i) - ∑ i, ∑ j, c i j * (Real.log (v i j) + 1)
    have hp_pos : ∀ j, 0 < totalGoodSpending b j := pos_of_isMinOn_affine_add_entropic
      (convex_feasibleSpending K) hb_feas
      (isFeasibleSpending_iff.mpr fun i ↦ mem_budgetSet_iff.mpr
        ⟨fun _ ↦ (div_pos (hK i) hcard).le, by simp [mul_div_cancel₀ _ hcard.ne']⟩)
      (L := L) (P := totalGoodSpending) (Γ := 1)
      (fun θ ↦ by
        dsimp only [L]; rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring)
      (fun θ j ↦ by simp only [totalGoodSpending_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring)
      (fun j ↦ (totalGoodSpending_apply b j).symm ▸ Finset.sum_nonneg fun i _ ↦
        (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb_feas) i)).1 j)
      (fun j ↦ (totalGoodSpending_apply b₀ j).symm ▸ Finset.sum_pos
        (fun i _ ↦ div_pos (hK i) hcard) Finset.univ_nonempty) zero_lt_one
      (isMinOn_iff.mpr fun c hc ↦ by
        simpa only [shmyrevObj_eq_linear_add_entropic, L, one_mul] using isMinOn_iff.mp hmin c hc)
    let p := totalGoodSpending b
    refine ⟨p, isMarketEquilibriumPair_iff.mpr ⟨hp_pos, fun i ↦ ?_, fun _ ↦ rfl⟩⟩
    refine (optimal_fmUtility_iff_max_log (hK i) (hv i) hp_pos
      ((isFeasibleSpending_iff.mp hb_feas) i)).mpr fun c' hc' ↦ ?_
    let d := Function.update b i c'
    have hd : IsFeasibleSpending K d := isFeasibleSpending_iff.mpr fun i' ↦ by
      by_cases h : i' = i
      · subst h; simpa only [d, Function.update_self] using hc'
      · simpa only [d, Function.update_of_ne h] using (isFeasibleSpending_iff.mp hb_feas) i'
    have hdir : 0 ≤ ∑ j, shmyrevGrad v b i j * (c' j - b i j) := by
      by_contra hneg; push Not at hneg
      let δ := -(∑ j, shmyrevGrad v b i j * (c' j - b i j))
      let D := ∑ j, (c' j - b i j) ^ 2 / p j
      let θ := min (1 / 2) (δ / (2 * D + 1))
      have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hp_pos j).le
      have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (div_pos (neg_pos.mpr hneg)
        (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩
      let bθ : N → M → ℝ := fun i' j ↦ b i' j + θ * (d i' j - b i' j)
      have hbθ_feas := (convex_feasibleSpending K).add_smul_sub_mem hb_feas hd
        (Ioo_subset_Icc_self hθ)
      have hbθ_nn : ∀ i' j, 0 ≤ bθ i' j := fun i' j ↦
        (mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hbθ_feas) i')).1 j
      have hgap := shmyrevObj_bregman_gap_of_price_pos K v hbθ_nn hp_pos
      have hmin_le := sub_nonneg.mpr (isMinOn_iff.mp hmin bθ hbθ_feas)
      have hlin : ∑ i', ∑ j, shmyrevGrad v b i' j * (bθ i' j - b i' j) = -θ * δ := by
        simp_rw [show ∀ i', ∑ j, shmyrevGrad v b i' j * (bθ i' j - b i' j) =
          if i' = i then θ * ∑ j, shmyrevGrad v b i j * (c' j - b i j) else 0 from fun i' ↦ by
            by_cases h : i' = i
            · subst h; simp only [bθ, d, Function.update_self, add_sub_cancel_left, ↓reduceIte,
                Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · simp [bθ, d, h], Finset.sum_ite_eq', Finset.mem_univ, ite_true, δ]; ring
      have hkl_le : vecKLDivergence (totalGoodSpending bθ) p ≤ θ ^ 2 * D := by
        rw [vecKLDivergence_def]
        have hpt : ∀ j, totalGoodSpending bθ j = p j + θ * (c' j - b i j) := fun j ↦ by
          simp only [totalGoodSpending_apply, bθ, p, Finset.sum_add_distrib]
          rw [show ∑ i', θ * (d i' j - b i' j) = θ * (c' j - b i j) by
            simp_rw [show ∀ i', θ * (d i' j - b i' j) = if i' = i then θ * (c' j - b i j) else 0
              from fun i' ↦ by by_cases h : i' = i <;> simp [d, h],
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
        refine (Finset.sum_le_sum (g := fun j ↦ (totalGoodSpending bθ j - p j) ^ 2 / p j)
          fun j _ ↦ ?_).trans_eq (by
            dsimp only [D]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hpt]; ring)
        have hx : 0 ≤ totalGoodSpending bθ j :=
          (totalGoodSpending_apply bθ j).symm ▸ Finset.sum_nonneg fun i' _ ↦ hbθ_nn i' j
        have hy : 0 < p j := hp_pos j
        have hy0 : p j ≠ 0 := hy.ne'
        rcases eq_or_lt_of_le hx with hx0 | hpos
        · rw [← hx0, Optimization.klDivergenceScalar_zero_left, zero_sub, neg_sq, sq,
            mul_div_assoc, div_self hy0, mul_one]
        · rw [kl_eq_sub_linear hx hy]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hy)
          rw [Real.log_div hpos.ne' hy0] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hx
          have hid : totalGoodSpending bθ j * (totalGoodSpending bθ j / p j - 1) -
              totalGoodSpending bθ j + p j = (totalGoodSpending bθ j - p j) ^ 2 / p j := by
            field_simp; ring
          linarith
      have hθD : θ * D ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hD).trans
        (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      nlinarith [hθ.1]
    linarith [show ∑ j, Real.log (v i j / p j) * b i j - ∑ j, Real.log (v i j / p j) * c' j =
        ∑ j, shmyrevGrad v b i j * (c' j - b i j) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [shmyrevGrad_apply, Real.log_div (hv i j).ne' (hp_pos j).ne']; ring]

private lemma eq_of_isMarketEquilibrium {N M : Type*} [Fintype N] [Fintype M] [Nonempty N]
    [Nonempty M] {K : N → ℝ} {v : N → M → ℝ} {p₁ p₂ : M → ℝ} (hK : ∀ i, 0 < K i)
    (hv : ∀ i j, 0 < v i j) (hp₁ : IsMarketEquilibrium K v p₁)
    (hp₂ : IsMarketEquilibrium K v p₂) : p₁ = p₂ := by
  obtain ⟨b₁, hb₁⟩ := isMarketEquilibrium_iff.mp hp₁
  obtain ⟨b₂, hb₂⟩ := isMarketEquilibrium_iff.mp hp₂
  have hf₁ : IsFeasibleSpending K b₁ := isFeasibleSpending_iff.mpr fun i ↦
    (isOptimalBudgetAllocation_iff.mp ((isMarketEquilibriumPair_iff.mp hb₁).2.1 i)).1
  have hf₂ : IsFeasibleSpending K b₂ := isFeasibleSpending_iff.mpr fun i ↦
    (isOptimalBudgetAllocation_iff.mp ((isMarketEquilibriumPair_iff.mp hb₂).2.1 i)).1
  have hkl := vecKLDivergence_prices_le_shmyrevObj_sub hK hv hb₂ hf₁
  have hF := le_antisymm
    (isMinOn_iff.mp ((isMarketEquilibriumSpending_iff_shmyrevMin hK hv hf₁).mp
      (isMarketEquilibriumSpending_iff.mpr ⟨p₁, hb₁⟩)) _ hf₂)
    (isMinOn_iff.mp ((isMarketEquilibriumSpending_iff_shmyrevMin hK hv hf₂).mp
      (isMarketEquilibriumSpending_iff.mpr ⟨p₂, hb₂⟩)) _ hf₁)
  have hp₁_nn : ∀ j, 0 ≤ p₁ j := fun j ↦ ((isMarketEquilibriumPair_iff.mp hb₁).1 j).le
  have hp₂_pos := (isMarketEquilibriumPair_iff.mp hb₂).1
  rw [funext (isMarketEquilibriumPair_iff.mp hb₁).2.2, hF, sub_self] at hkl
  exact (vecKLDivergence_eq_zero_iff hp₁_nn hp₂_pos).mp
    (le_antisymm hkl (vecKLDivergence_nonneg hp₁_nn hp₂_pos))

private lemma tendsto_comp_of_isCompact_of_mapClusterPt {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] {S : Set X} (hS : IsCompact S) {u : ℕ → X} (hu : ∀ᶠ t in atTop, u t ∈ S)
    {g : X → Y} (hg : Continuous g) {y₀ : Y} (hcl : ∀ x, MapClusterPt x atTop u → g x = y₀) :
    Tendsto (fun t ↦ g (u t)) atTop (𝓝 y₀) := by
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot; obtain ⟨ε, _, hfreq⟩ := hnot
  let K_sub : Set X := S ∩ {x | ε ≤ dist (g x) y₀}
  have hK_comp : IsCompact K_sub :=
    hS.inter_right (isClosed_le continuous_const (hg.dist continuous_const))
  let F_sub : Filter X := map u (atTop ⊓ 𝓟 (u ⁻¹' K_sub))
  have hne_bot : F_sub.NeBot := Filter.map_neBot
    (hf := Filter.frequently_iff_neBot.mp ((hfreq.and_eventually hu).mono
      fun _ ⟨hd, hs⟩ ↦ ⟨hs, hd⟩))
  obtain ⟨x_lim, hx_lim, hcl_sub⟩ := @IsCompact.exists_clusterPt _ _ K_sub hK_comp F_sub hne_bot
    ((map_mono inf_le_right).trans (tendsto_principal_principal.mpr fun _ hx ↦ hx))
  have hdist : ε ≤ dist (g x_lim) y₀ := hx_lim.2
  rw [hcl x_lim (hcl_sub.mono (map_mono inf_le_left)), dist_self] at hdist; linarith

/-- **Theorem 4** (`thm:pr-qlin`, `results.tex:21-24`): from any positive starting profile
$b_0 > 0$, `marketEquilibriumSpendings K v` is nonempty, `prQlinIter K v b₀` converges in
`Metric.infDist` to `marketEquilibriumSpendings K v` with all cluster points in
`marketEquilibriumSpendings K v`, and `totalGoodSpending (prQlinIter K v b₀ t)` converges to the
unique market equilibrium price vector. -/
theorem prQlin_converges_to_marketEquilibriumSpendings {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] {K : N → ℝ} {v b₀ : N → M → ℝ}
    (hK : ∀ i, 0 < K i) (hv : ∀ i j, 0 < v i j) (hb₀ : ∀ i j, 0 < b₀ i j) :
    (marketEquilibriumSpendings K v).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (prQlinIter K v b₀ t) (marketEquilibriumSpendings K v))
        atTop (𝓝 0) ∧
      (∀ b_lim, MapClusterPt b_lim atTop (prQlinIter K v b₀) →
        b_lim ∈ marketEquilibriumSpendings K v) ∧
      ∃! p_eq, IsMarketEquilibrium K v p_eq ∧
        Tendsto (fun t ↦ totalGoodSpending (prQlinIter K v b₀ t)) atTop (𝓝 p_eq) := by
  let S : Set (N → M → ℝ) := {b | IsFeasibleSpending K b}
  have hc : ∀ i j, Continuous (fun b : N → M → ℝ ↦ b i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hS_comp : IsCompact S := by
    have hclosed : IsClosed S := by
      rw [show S = (⋂ i : N, ⋂ j : M, {b : N → M → ℝ | 0 ≤ b i j}) ∩
          ⋂ i : N, {b : N → M → ℝ | ∑ j, b i j ≤ K i} by
        ext b; simp [S, isFeasibleSpending_iff, mem_budgetSet_iff, forall_and]]
      exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
        (hc i j)).inter (isClosed_iInter fun i ↦
          isClosed_le (by fun_prop) continuous_const)
    let B : ℝ := ∑ i : N, max (K i) 0
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    refine (isCompact_closedBall (0 : N → M → ℝ) B).of_isClosed_subset hclosed fun b hb ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]; intro i
    rw [pi_norm_le_iff_of_nonneg hB]; intro j
    have hbi := mem_budgetSet_iff.mp ((isFeasibleSpending_iff.mp hb) i)
    rw [Real.norm_of_nonneg (hbi.1 j)]
    linarith [Finset.single_le_sum (fun k _ ↦ hbi.1 k) (Finset.mem_univ j),
      Finset.single_le_sum (fun i' _ ↦ le_max_right (K i') 0) (Finset.mem_univ i),
      hbi.2, le_max_left (K i) 0]
  have hF_cont : Continuous (shmyrevObj K v) := by
    rw [funext (shmyrevObj_eq_linear_add_entropic K v)]
    have hsum_cont : ∀ j : M, Continuous (fun b : N → M → ℝ ↦
        totalGoodSpending b j * Real.log (totalGoodSpending b j)) := fun j ↦ by
      have hcomp : Continuous (fun b : N → M → ℝ ↦
          (∑ i : N, b i j) * Real.log (∑ i : N, b i j)) :=
        Real.continuous_mul_log.comp (by fun_prop)
      simpa only [totalGoodSpending_apply] using hcomp
    have h_ent : Continuous (fun b : N → M → ℝ ↦
        ∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j)) := by fun_prop
    exact (continuous_const.sub (by fun_prop)).add h_ent
  obtain ⟨bStar, hbStarS, hbStar_min⟩ := hS_comp.exists_isMinOn
    ⟨prQlinStep K v b₀, isFeasibleSpending_prQlinStep hK hv hb₀⟩ hF_cont.continuousOn
  have hbStar_me_sp := (isMarketEquilibriumSpending_iff_shmyrevMin hK hv hbStarS).mpr hbStar_min
  obtain ⟨pStar, hpStar_pair⟩ := isMarketEquilibriumSpending_iff.mp hbStar_me_sp
  let D : ℝ := ∑ i, vecKLDivergence (bStar i) (prQlinStep K v b₀ i)
  have hF_lim : Tendsto (fun t ↦ shmyrevObj K v (prQlinIter K v b₀ t)) atTop
      (𝓝 (shmyrevObj K v bStar)) := by
    have hgap : Tendsto (fun t ↦ shmyrevObj K v (prQlinIter K v b₀ t) - shmyrevObj K v bStar)
        atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 2).mp <| squeeze_zero'
      (Filter.Eventually.of_forall fun t ↦ sub_nonneg.mpr
        (isMinOn_iff.mp hbStar_min _ (isFeasibleSpending_prQlinIter_succ hK hv hb₀ (t + 1))))
      (Filter.Eventually.of_forall fun t ↦
        prQlin_shmyrevObj_rate hK hv hb₀ hbStarS (Nat.succ_pos t))
      ((tendsto_add_atTop_iff_nat 1).mpr
        ((tendsto_const_nhds (x := D)).div_atTop tendsto_natCast_atTop_atTop))
    simpa only [zero_add] using
      (hgap.add_const (shmyrevObj K v bStar)).congr fun _ ↦ sub_add_cancel _ _
  have hev_S : ∀ᶠ t in atTop, prQlinIter K v b₀ t ∈ S := Filter.eventually_atTop.mpr
    ⟨1, fun t ht ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
                      exact isFeasibleSpending_prQlinIter_succ hK hv hb₀ k⟩
  have hcluster : ∀ b_lim, MapClusterPt b_lim atTop (prQlinIter K v b₀) →
      b_lim ∈ marketEquilibriumSpendings K v := fun b_lim hcl ↦ by
    have hF_cl : ClusterPt (shmyrevObj K v b_lim)
        (map (fun t ↦ shmyrevObj K v (prQlinIter K v b₀ t)) atTop) := by
      simpa only [Filter.map_map, Function.comp_def] using
        ClusterPt.map hcl hF_cont.continuousAt tendsto_map
    have hF_eq := eq_of_nhds_neBot (ClusterPt.mono hF_cl hF_lim)
    exact mem_marketEquilibriumSpendings_iff.mpr <| (isMarketEquilibriumSpending_iff_shmyrevMin
      hK hv (hS_comp.isClosed.mem_of_mapClusterPt hcl hev_S)).mpr <|
      isMinOn_iff.mpr fun c hc ↦ hF_eq ▸ isMinOn_iff.mp hbStar_min c hc
  have hcont_p : Continuous (totalGoodSpending : (N → M → ℝ) → M → ℝ) := continuous_pi fun j ↦ by
    simpa only [totalGoodSpending_apply] using (by fun_prop : Continuous fun b : N → M → ℝ ↦
      ∑ i : N, b i j)
  have hpStar_me := isMarketEquilibrium_iff.mpr ⟨bStar, hpStar_pair⟩
  exact ⟨⟨bStar, mem_marketEquilibriumSpendings_iff.mpr hbStar_me_sp⟩,
    tendsto_comp_of_isCompact_of_mapClusterPt hS_comp hev_S (Metric.continuous_infDist_pt _)
      fun b_lim hcl ↦ Metric.infDist_zero_of_mem (hcluster b_lim hcl),
    hcluster, pStar, ⟨hpStar_me,
      tendsto_comp_of_isCompact_of_mapClusterPt hS_comp hev_S hcont_p fun b_lim hcl ↦ by
        obtain ⟨p, hp_pair⟩ := isMarketEquilibriumSpending_iff.mp
          (mem_marketEquilibriumSpendings_iff.mp (hcluster b_lim hcl))
        rw [funext (isMarketEquilibriumPair_iff.mp hp_pair).2.2]
        exact eq_of_isMarketEquilibrium hK hv (isMarketEquilibrium_iff.mpr ⟨b_lim, hp_pair⟩)
          hpStar_me⟩,
    fun _ ⟨hp_me, _⟩ ↦ eq_of_isMarketEquilibrium hK hv hp_me hpStar_me⟩

/-! ### Non-Vacuity Witness on a $2 \times 2$ Quasi-Linear Fisher Market -/

/-- Non-vacuity witness on $N = \mathrm{Fin}\,2$, $M = \mathrm{Fin}\,2$. -/
theorem prQlin_nonvacuity_fin2 :
    let K : Fin 2 → ℝ := fun _ ↦ 1
    let v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let b₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let bStar : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    bStar ∈ marketEquilibriumSpendings K v ∧
      (∀ t ≥ 1, shmyrevObj K v (prQlinIter K v b₀ (t + 1)) - shmyrevObj K v bStar ≤
        (∑ i, vecKLDivergence (bStar i) (prQlinStep K v b₀ i)) / (t : ℝ)) ∧
      Tendsto (fun t ↦ Metric.infDist (prQlinIter K v b₀ t) (marketEquilibriumSpendings K v))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ totalGoodSpending (prQlinIter K v b₀ t))
        atTop (𝓝 (fun _ : Fin 2 ↦ 1)) := by
  intro K v b₀ bStar
  have hK : ∀ i : Fin 2, 0 < K i := fun _ ↦ zero_lt_one
  have hv : ∀ i j : Fin 2, 0 < v i j := fun _ _ ↦ zero_lt_one
  have hb₀ : ∀ i j : Fin 2, 0 < b₀ i j := fun _ _ ↦ by norm_num [b₀]
  have hbStar_feas : IsFeasibleSpending K bStar := isFeasibleSpending_iff.mpr fun _ ↦
    mem_budgetSet_iff.mpr ⟨fun _ ↦ by norm_num [bStar], by simp [bStar, K]⟩
  have hbStar_pair : IsMarketEquilibriumPair K v (fun _ ↦ 1) bStar :=
    isMarketEquilibriumPair_iff.mpr ⟨fun _ ↦ zero_lt_one,
      fun i ↦ isOptimalBudgetAllocation_iff.mpr
        ⟨(isFeasibleSpending_iff.mp hbStar_feas) i, fun _ _ ↦ by simp [fmUtility_apply, v]⟩,
      fun _ ↦ by simp [totalGoodSpending_apply, bStar]⟩
  have hconv := prQlin_converges_to_marketEquilibriumSpendings hK hv hb₀
  obtain ⟨p_eq, ⟨hp_me, hp_lim⟩, _⟩ := hconv.2.2.2
  rw [eq_of_isMarketEquilibrium hK hv (isMarketEquilibrium_iff.mpr ⟨_, hbStar_pair⟩) hp_me]
  exact ⟨mem_marketEquilibriumSpendings_iff.mpr
      (isMarketEquilibriumSpending_iff.mpr ⟨_, hbStar_pair⟩),
    fun t ht ↦ prQlin_shmyrevObj_rate hK hv hb₀ hbStar_feas ht, hconv.2.1, hp_lim⟩

end Papers.arxiv_2103_08529
