module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
   Linglong Dai, "Finite-Time Capacity: Making Exceed-Shannon Possible?", arXiv:2111.00444 (v3),
   https://arxiv.org/abs/2111.00444. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2111_00444.SampleDiscretization

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Section III-B, Appendix A, and Appendix B: Closed-Form AWGN Mercer Capacity Formula

Formalizes Section III-B (Theorem 1, Lemma 1, Remarks 1–2), Appendix A, and Appendix B of
Jieao Zhu et al., *"Finite-Time Capacity: Making Exceed-Shannon Possible?"* (`arXiv:2111.00444v3`).
-/

public section
noncomputable section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_00444

/-! ### 1. Uniform-grid Riemann sums, Eq. (22) orthogonality, and Eq. (24) diagonalization -/
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_finsetSum s fun i hi ↦ (hf i hi).1
private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {α : Type*} {l : Filter α} {T : ℝ}
    (hT : 0 < T) {F : α → ℝ → ℝ} {g : ℝ → ℝ} (hunif : TendstoUniformlyOn F g l (Set.Icc 0 T))
    (hF : ∀ x, ContinuousOn (F x) (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun x ↦ ∫ t in (0 : ℝ)..T, F x t) l (𝓝 (∫ t in (0 : ℝ)..T, g t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  refine (Metric.tendstoUniformlyOn_iff.mp hunif (ε / (2 * T)) (by positivity)).mono fun x hx ↦ ?_
  rw [Real.dist_eq, ← intervalIntegral.integral_sub ((hF x).intervalIntegrable_of_Icc hT.le)
    (hg.intervalIntegrable_of_Icc hT.le), ← Real.norm_eq_abs]
  have hle : ‖∫ t in (0 : ℝ)..T, (F x t - g t)‖ ≤ (ε / (2 * T)) * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht; have hd := hx t ⟨ht.1.le, ht.2⟩
      rw [Real.dist_eq, abs_sub_comm] at hd; rw [Real.norm_eq_abs]; exact hd.le
  rw [sub_zero, abs_of_pos hT] at hle
  linarith [show (ε / (2 * T)) * T = ε / 2 by field_simp [hT.ne']]
private lemma tendsto_matrix_of_entry {α m n : Type*} {l : Filter α} {F : α → Matrix m n ℝ}
    {M : Matrix m n ℝ} (h : ∀ i j, Tendsto (fun x ↦ F x i j) l (𝓝 (M i j))) : Tendsto F l (𝓝 M) :=
  ((continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).tendsto
    (fun i j ↦ M i j)).comp (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j)
private lemma uniformGrid_subinterval_mem_and_dist {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (j : Fin n) {u : ℝ} (hu : u ∈ Set.Icc (uniformGrid T n j) (((j : ℕ) + 1 : ℝ) * T / (n : ℝ))) :
    u ∈ Set.Icc 0 T ∧ |u - uniformGrid T n j| ≤ T / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  refine ⟨⟨le_trans (uniformGrid_mem_Icc hT.le j).1 hu.1, le_trans hu.2 <| by
    rw [div_le_iff₀ hn_pos, mul_comm T (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt) hT.le⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
  linarith [hu.2, show ((j : ℕ) + 1 : ℝ) * T / (n : ℝ) - uniformGrid T n j = T / (n : ℝ) by
    rw [uniformGrid_apply]; ring]
private lemma nat_pos_and_step_lt_of_gt {T δ : ℝ} (hδ : 0 < δ) {N n : ℕ}
    (hN : max 1 (T / δ) < (N : ℝ)) (hn : N ≤ n) : 0 < n ∧ T / (n : ℝ) < δ := by
  have hlt : max 1 (T / δ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 hn)
  have hn_pos : 0 < n := by exact_mod_cast lt_trans zero_lt_one ((le_max_left _ _).trans_lt hlt)
  have h2 := lt_of_le_of_lt (le_max_right _ _) hlt
  rw [div_lt_iff₀ hδ, mul_comm, ← div_lt_iff₀ (Nat.cast_pos.2 hn_pos)] at h2; exact ⟨hn_pos, h2⟩
private lemma abs_riemannSum_uniformGrid_sub_integral_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {η : ℝ}
    (hosc : ∀ j : Fin n, ∀ u ∈ Set.Icc (uniformGrid T n j) (((j : ℕ) + 1 : ℝ) * T / (n : ℝ)),
      |g (uniformGrid T n j) - g u| ≤ η) :
    |(T / (n : ℝ)) * (∑ j : Fin n, g (uniformGrid T n j)) - ∫ u in (0 : ℝ)..T, g u| ≤ η * T := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * T / (n : ℝ)
  have ha_le : ∀ k, a k ≤ a (k + 1) := fun k ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hT.le) hn_pos.le
  have hint : ∀ k < n, IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk ↦ by
    refine (hg.mono fun x hx ↦ ?_).intervalIntegrable_of_Icc (ha_le k)
    exact (uniformGrid_subinterval_mem_and_dist hT hn ⟨k, hk⟩
      ⟨by simpa [uniformGrid_apply, a] using hx.1, by simpa [a] using hx.2⟩).1
  have hsum_int : (∑ j : Fin n, ∫ u in a j..a (j + 1), g u) = ∫ u in (0 : ℝ)..T, g u := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in a k..a (k + 1), g u) n,
      intervalIntegral.sum_integral_adjacent_intervals hint]
    simp [a, show a n = T by dsimp only [a]; field_simp [hn_pos.ne']]
  have hlen : ∀ j : Fin n, a (j + 1) - a j = T / (n : ℝ) := fun _ ↦ by dsimp [a]; push_cast; ring
  rw [show (T / (n : ℝ)) * (∑ j : Fin n, g (uniformGrid T n j)) =
      ∑ j : Fin n, ∫ _ in a j..a (j + 1), g (uniformGrid T n j) by
    simp_rw [Finset.mul_sum, intervalIntegral.integral_const, hlen, smul_eq_mul],
    ← hsum_int, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ η * (T / (n : ℝ)))
    fun j _ ↦ ?_).trans_eq ?_)
  · rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint j j.isLt),
      ← Real.norm_eq_abs, ← hlen j, ← abs_of_nonneg (sub_nonneg.2 (ha_le j))]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le (ha_le j)] at hu; dsimp only [a] at hu; push_cast at hu
    rw [Real.norm_eq_abs]; exact hosc j u ⟨by rw [uniformGrid_apply]; exact hu.1.le, hu.2⟩
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_pos.ne']

/-- Left-endpoint Riemann sum convergence on `uniformGrid T n` (`L398–411`, `L445`). -/
theorem tendsto_riemannSum_uniformGrid {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) * ∑ i : Fin n, g (uniformGrid T n i))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, g t)) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (T / δ)); refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_pos, hstep_lt⟩ := nat_pos_and_step_lt_of_gt hδ hN hn; rw [Real.dist_eq]
  have hle := abs_riemannSum_uniformGrid_sub_integral_le hT hn_pos hg (η := ε / (2 * T))
    fun j u hu ↦ by
      obtain ⟨hu_mem, hu_dist⟩ := uniformGrid_subinterval_mem_and_dist hT hn_pos j hu
      refine (hδ_uc _ (uniformGrid_mem_Icc hT.le j) _ hu_mem ?_).le
      rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt hu_dist hstep_lt
  linarith [show (ε / (2 * T)) * T = ε / 2 by field_simp [hT.ne']]

/-- Fixed-rank `n × |f|` eigenfunction sample matrix `(Φ_{n,f})_{i,k} = φ_k(t_i)` (`L395`). -/
def mercerSampleMatrix (T : ℝ) {ι : Type*} (φ : ι → C(ℝ, ℝ)) (n : ℕ) (f : Finset ι) :
    Matrix (Fin n) f ℝ := Matrix.of fun i k ↦ φ k.1 (uniformGrid T n i)
@[simp] theorem mercerSampleMatrix_apply (T : ℝ) {ι : Type*} (φ : ι → C(ℝ, ℝ)) (n : ℕ)
    (f : Finset ι) (i : Fin n) (k : f) :
    mercerSampleMatrix T φ n f i k = φ k.1 (uniformGrid T n i) := by rfl
theorem mercerSampleMatrix_def (T : ℝ) {ι : Type*} (φ : ι → C(ℝ, ℝ)) (n : ℕ) (f : Finset ι) :
    mercerSampleMatrix T φ n f = Matrix.of fun i k ↦ φ k.1 (uniformGrid T n i) := by rfl

/-- Square `n × n` eigenfunction sample matrix `(Φ_n)_{i,j} = φ_j(t_i)` (`journal.tex`, `L395`). -/
def mercerSquareSampleMatrix (T : ℝ) (φ : ℕ → C(ℝ, ℝ)) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ j.1 (uniformGrid T n i)
@[simp] theorem mercerSquareSampleMatrix_apply (T : ℝ) (φ : ℕ → C(ℝ, ℝ)) (n : ℕ) (i j : Fin n) :
    mercerSquareSampleMatrix T φ n i j = φ j.1 (uniformGrid T n i) := by rfl
theorem mercerSquareSampleMatrix_def (T : ℝ) (φ : ℕ → C(ℝ, ℝ)) (n : ℕ) :
    mercerSquareSampleMatrix T φ n = Matrix.of fun i j ↦ φ j.1 (uniformGrid T n i) := by rfl

/-- Any kernel `R_X` admitting a Mercer expansion on `[0, T]` is continuous on `[0, T] × [0, T]`. -/
theorem IsMercerExpansionOnWindow.continuousOn_kernel {R_X : ℝ → ℝ → ℝ} {T : ℝ} {ι : Type*}
    [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ R_X p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  hM.tendstoUniformlyOn.continuousOn <| Frequently.of_forall fun _ ↦
    (by fun_prop : Continuous _).continuousOn

/-- **Eq. (22) pairwise limit** (`\label{eq_phi_n_orthogonal}`, `L397–402`). -/
theorem IsMercerExpansionOnWindow.tendsto_mercerEigenfun_gramEntry {R_X : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) (i j : ι) :
    Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) * ∑ m : Fin n,
        φ i (uniformGrid T n m) * φ j (uniformGrid T n m)) atTop (𝓝 (if i = j then 1 else 0)) := by
  rw [← hM.orthonormal i j]
  exact tendsto_riemannSum_uniformGrid hT (by fun_prop : Continuous _).continuousOn

/-- **Eq. (22) fixed-rank asymptotic orthogonality** (`\label{eq_phi_n_orthogonal}`, `L397–402`). -/
theorem IsMercerExpansionOnWindow.tendsto_mercerSampleMatrix_gram {R_X : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) (f : Finset ι) :
    Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) • ((mercerSampleMatrix T φ n f)ᵀ *
      mercerSampleMatrix T φ n f)) atTop (𝓝 (1 : Matrix f f ℝ)) := by
  refine tendsto_matrix_of_entry fun a b ↦ ?_
  have hlim := hM.tendsto_mercerEigenfun_gramEntry hT a.1 b.1
  have heq : (if a.1 = b.1 then (1 : ℝ) else 0) = (1 : Matrix f f ℝ) a b := by
    by_cases h : a = b; · subst h; simp
    · simp [h, show a.1 ≠ b.1 from fun h' ↦ h (Subtype.ext h')]
  rw [heq] at hlim; exact hlim.congr fun _ ↦ by simp [Matrix.mul_apply, smul_eq_mul]

/-- **Eq. (24) fixed-rank asymptotic diagonalization** (`\label{eq_diagonalize_Kx}`, `L408–413`). -/
theorem IsMercerExpansionOnWindow.tendsto_mercerSampleMatrix_quad {R_X : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) (f : Finset ι) :
    Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) ^ 2 • ((mercerSampleMatrix T φ n f)ᵀ *
      sampleCovMatrix R_X (uniformGrid T n) * mercerSampleMatrix T φ n f))
      atTop (𝓝 (Matrix.diagonal fun k : f ↦ lam k.1)) := by
  set D : Matrix f f ℝ := Matrix.diagonal fun k : f ↦ lam k.1
  let Φ (n : ℕ) := mercerSampleMatrix T φ n f
  have hgram : Tendsto (fun n : ℕ ↦ ((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n)) * D) atTop (𝓝 D) := by
    simpa using (hM.tendsto_mercerSampleMatrix_gram hT f).mul (tendsto_const_nhds (x := D))
  have herr : Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) ^ 2 • ((Φ n)ᵀ *
      sampleCovMatrix R_X (uniformGrid T n) * Φ n) - ((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n)) * D)
      atTop (𝓝 0) := by
    refine tendsto_matrix_of_entry fun a b ↦ ?_
    let F : ℝ × ℝ → ℝ := fun p ↦ R_X p.1 p.2 * φ b.1 p.2
    have hF_cont : ContinuousOn F (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hM.continuousOn_kernel.mul (((φ b.1).continuous.comp continuous_snd).continuousOn)
    have hF_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (φ a.1).continuous.continuousOn
    let C : ℝ := max C₀ 1; have hC_pos : 0 < C := by positivity
    have hC : ∀ t ∈ Set.Icc 0 T, |φ a.1 t| ≤ C := fun t ht ↦
      le_trans (by simpa [Real.norm_eq_abs] using hC₀ t ht) (le_max_left _ _)
    rw [Matrix.zero_apply, Metric.tendsto_atTop]; intro ε hε; let η : ℝ := ε / (2 * C * T ^ 2)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc η (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (T / δ)); refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_pos, hstep_lt⟩ := nat_pos_and_step_lt_of_gt hδ hN hn
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    let u_n : Fin n → ℝ := fun i ↦ (T / (n : ℝ)) *
      ∑ j : Fin n, R_X (uniformGrid T n i) (uniformGrid T n j) * φ b.1 (uniformGrid T n j)
    have dinner : ∀ i : Fin n, |u_n i - lam b.1 * φ b.1 (uniformGrid T n i)| ≤ η * T := fun i ↦ by
      have hi_mem := uniformGrid_mem_Icc hT.le i
      dsimp only [u_n]; rw [← hM.eigenpair b.1 (uniformGrid T n i) hi_mem]
      refine abs_riemannSum_uniformGrid_sub_integral_le hT hn_pos
        (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hi_mem, hu⟩)
        fun j u hu ↦ ?_
      obtain ⟨hu_mem, hu_dist⟩ := uniformGrid_subinterval_mem_and_dist hT hn_pos j hu
      refine (hδ_uc _ ⟨hi_mem, uniformGrid_mem_Icc hT.le j⟩ _ ⟨hi_mem, hu_mem⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt hu_dist hstep_lt
    have hentry : ((T / (n : ℝ)) ^ 2 • ((Φ n)ᵀ * sampleCovMatrix R_X (uniformGrid T n) * Φ n) -
        ((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n)) * D) a b = (T / (n : ℝ)) * ∑ i : Fin n,
          φ a.1 (uniformGrid T n i) * (u_n i - lam b.1 * φ b.1 (uniformGrid T n i)) := by
      rw [Matrix.sub_apply]; dsimp only [D, Φ]; rw [Matrix.mul_diagonal]
      simp only [u_n, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        mercerSampleMatrix_apply, sampleCovMatrix_apply, smul_eq_mul, sq]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; congr 1
      · rw [mul_assoc]; congr 1; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Real.dist_eq, sub_zero, hentry, abs_mul, abs_of_pos (div_pos hT hn_rpos)]
    have hle : (T / (n : ℝ)) * |∑ i : Fin n,
        φ a.1 (uniformGrid T n i) * (u_n i - lam b.1 * φ b.1 (uniformGrid T n i))| ≤
        C * η * T ^ 2 :=
      (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum (g := fun _ ↦ C * (η * T)) fun i _ ↦ (abs_mul _ _).trans_le <|
          mul_le_mul (hC _ (uniformGrid_mem_Icc hT.le i)) (dinner i) (abs_nonneg _) hC_pos.le)
        (by positivity)).trans_eq (by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_rpos.ne'])
    linarith [show C * η * T ^ 2 = ε / 2 by dsimp only [η]; field_simp [hC_pos.ne', hT.ne']]
  simpa [Φ] using (hgram.add herr).congr fun _ ↦ add_sub_cancel _ _

/-! ### 2. Lemma 1, Appendix B trace limit, Remark 1, and Remark 2 -/
private lemma mercer_quad_hasSum {ι α : Type*} [Fintype α] {R : α → α → ℝ} {lam : ι → ℝ}
    {ψ : ι → α → ℝ} (hsum : ∀ i j, HasSum (fun k ↦ lam k * ψ k i * ψ k j) (R i j)) (v : α → ℝ) :
    HasSum (fun k : ι ↦ lam k * (∑ i : α, v i * ψ k i) ^ 2) (star v ⬝ᵥ ((Matrix.of R) *ᵥ v)) := by
  have h1 := hasSum_sum (s := Finset.univ) fun i : α ↦ fun _ ↦
    hasSum_sum (s := Finset.univ) fun j : α ↦ fun _ ↦ (hsum i j).mul_left (v i * v j)
  rwa [show (fun k : ι ↦ ∑ i : α, ∑ j : α, v i * v j * (lam k * ψ k i * ψ k j)) =
      fun k : ι ↦ lam k * (∑ i : α, v i * ψ k i) ^ 2 by
    ext k; rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ i : α, ∑ j : α, v i * v j * R i j) = star v ⬝ᵥ ((Matrix.of R) *ᵥ v) by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at h1
private lemma posSemidef_of_mercer_hasSum {ι α : Type*} [Finite α] {R : α → α → ℝ} {lam : ι → ℝ}
    {ψ : ι → α → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hsum : ∀ i j, HasSum (fun k ↦ lam k * ψ k i * ψ k j) (R i j)) : (Matrix.of R).PosSemidef := by
  cases nonempty_fintype α; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]; exact
    (hsum j i).unique (by simpa only [mul_assoc, mul_comm (ψ _ j)] using hsum i j), fun v ↦ ?_⟩
  rw [← (mercer_quad_hasSum hsum v).tsum_eq]
  exact tsum_nonneg fun k ↦ mul_nonneg (hlam k) (sq_nonneg _)

/-- Continuous restriction of a Mercer-expanded kernel `R_X` to `[0, T] × [0, T]` (`L221`). -/
def IsMercerExpansionOnWindow.windowKernel {R_X : ℝ → ℝ → ℝ} {T : ℝ} {ι : Type*} [DecidableEq ι]
    {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ) :
    C(Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun p ↦ R_X p.1.1 p.2.1, hM.continuousOn_kernel.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨p.1.2, p.2.2⟩⟩
@[simp] theorem IsMercerExpansionOnWindow.windowKernel_apply {R_X : ℝ → ℝ → ℝ} {T : ℝ} {ι : Type*}
    [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ)
    (x y : Set.Icc (0 : ℝ) T) : hM.windowKernel (x, y) = R_X x.1 y.1 := by simp [windowKernel]

/-- Positive semidefiniteness of `(R_X(x_i, x_j))_{i,j}` on `[0, T]`. -/
theorem IsMercerExpansionOnWindow.posSemidef_window {R_X : ℝ → ℝ → ℝ} {T : ℝ} {ι : Type*}
    [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ)
    {n : ℕ} (x : Fin n → Set.Icc (0 : ℝ) T) :
    (Matrix.of fun i j ↦ R_X (x i).1 (x j).1).PosSemidef :=
  posSemidef_of_mercer_hasSum (fun k ↦ (hM.lam_pos k).le) fun i j ↦ hM.hasSum _ (x i).2 _ (x j).2
private lemma integral_mercerEigen_sq {R_X : ℝ → ℝ → ℝ} {T : ℝ} {ι : Type*} [DecidableEq ι]
    {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ) (k : ι) :
    (∫ t in (0 : ℝ)..T, lam k * φ k t * φ k t) = lam k := by
  rw [show (fun t ↦ lam k * φ k t * φ k t) = fun t ↦ lam k * (φ k t * φ k t) by ext t; ring,
    intervalIntegral.integral_const_mul]; simp [hM.orthonormal k k]

/-- Diagonal Mercer trace `HasSum` identity (`journal.tex`, Remark 1, `L232–234`). -/
theorem IsMercerExpansionOnWindow.hasSum_lam_integral_diag {R_X : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) : HasSum lam (∫ t in (0 : ℝ)..T, R_X t t) := by
  have hunif_diag : TendstoUniformlyOn (fun f : Finset ι ↦ fun t ↦ ∑ k ∈ f, lam k * φ k t * φ k t)
      (fun t ↦ R_X t t) atTop (Set.Icc 0 T) :=
    fun u hu ↦ (hM.tendstoUniformlyOn u hu).mono fun _ hf t ht ↦ hf (t, t) ⟨ht, ht⟩
  refine (tendsto_intervalIntegral_of_tendstoUniformlyOn hT hunif_diag
    (fun _ ↦ Continuous.continuousOn (by fun_prop))
    (hM.continuousOn_kernel.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ ⟨ht, ht⟩)).congr fun f ↦ ?_
  rw [intervalIntegral_finset_sum f hT.le fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mercerEigen_sq hM k

/-- Diagonal Mercer trace identity `∑' k, lam k = ∫_0^T R_X(t, t) dt` (`L232–234`). -/
theorem IsMercerExpansionOnWindow.tsum_lam_eq_integral_diag {R_X : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) : ∑' k, lam k = ∫ t in (0 : ℝ)..T, R_X t t :=
  (hM.hasSum_lam_integral_diag hT).tsum_eq

/-- **Lemma 1** (`\label{lemma_1}`, `L220–227`): eigenvalue sum and `L²([0, T])` operator trace
both equal `R_X(0, 0) * T = r(0) * T` for a stationary zero-mean Gaussian process. -/
theorem mercer_eigenvalue_tsum_eq_power_mul_time {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ} (hstat : IsStationaryGaussianProcess X P r)
    {T : ℝ} (hT : 0 < T) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow (processAutocorr X P) T lam φ) :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ) volume
    let T_M := hilbertSchmidtIntegralCLM (hM.windowKernel.toLp 2 (μ.prod μ) ℝ)
    (∑' k, lam k = processAutocorr X P 0 0 * T) ∧ (processAutocorr X P 0 0 = r 0) ∧
      (T_M.operatorTrace = ∑' k, lam k) ∧ (T_M.operatorTrace = processAutocorr X P 0 0 * T) := by
  dsimp only; have hr0 : processAutocorr X P 0 0 = r 0 := by simpa using hstat.autocorr_eq 0 0
  have hint : (∫ t in (0 : ℝ)..T, processAutocorr X P t t) = processAutocorr X P 0 0 * T := by
    rw [show (fun t : ℝ ↦ processAutocorr X P t t) = fun _ ↦ processAutocorr X P 0 0 by
      ext t; rw [hstat.autocorr_eq t t, sub_self, hr0],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hK_psd (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) T) :
      (Matrix.of fun i j ↦ hM.windowKernel (x i, x j)).PosSemidef := by
    simpa [IsMercerExpansionOnWindow.windowKernel_apply] using hM.posSemidef_window x
  have hop := (operatorTrace_hilbertSchmidtIntegralCLM_eq_intervalIntegral hT hK_psd
    (d := fun t ↦ processAutocorr X P t t) fun x ↦ hM.windowKernel_apply x x).1
  exact ⟨(hM.tsum_lam_eq_integral_diag hT).trans hint, hr0,
    hop.trans (hM.tsum_lam_eq_integral_diag hT).symm, hop.trans hint⟩

/-- **Appendix B identity** (`L445–447`): `(T / n) * tr(K_X) = R_X(0, 0) * T` for `n ≥ 1`. -/
theorem tendsto_sampleCovMatrix_trace_uniformGrid_stationary {R_X : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hdiag : ∀ t ∈ Set.Icc (0 : ℝ) T, R_X t t = R_X 0 0) :
    (∀ n : ℕ, 0 < n →
      (T / (n : ℝ)) * (sampleCovMatrix R_X (uniformGrid T n)).trace = R_X 0 0 * T) ∧
    Tendsto (fun n : ℕ ↦ (T / (n : ℝ)) * (sampleCovMatrix R_X (uniformGrid T n)).trace)
      atTop (𝓝 (R_X 0 0 * T)) := by
  have heq (n : ℕ) (hn : 0 < n) :
      (T / (n : ℝ)) * (sampleCovMatrix R_X (uniformGrid T n)).trace = R_X 0 0 * T := by
    simp only [Matrix.trace, Matrix.diag_apply, sampleCovMatrix_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag _ (uniformGrid_mem_Icc hT i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.2 hn.ne' : (n : ℝ) ≠ 0)]
  exact ⟨heq, tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with n hn using (heq n hn).symm⟩

/-- **Remark 1** (`\label{remark_1}`, `L232–234`): trace identity, summability, nonnegativity, and
energy upper bound for `mercerSeriesMutualInfo` on general non-stationary kernels. -/
theorem mercerSeriesMutualInfo_summable_and_le {R_X : ℝ → ℝ → ℝ} {T n₀ : ℝ} (hT : 0 < T)
    (hn₀ : 0 < n₀) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) :
    (∑' k, lam k = ∫ t in (0 : ℝ)..T, R_X t t) ∧
      Summable (fun k ↦ Real.log (1 + lam k / (n₀ / 2))) ∧ 0 ≤ mercerSeriesMutualInfo n₀ lam ∧
      mercerSeriesMutualInfo n₀ lam ≤ (∫ t in (0 : ℝ)..T, R_X t t) / n₀ := by
  have hlog_nonneg (k : ι) : 0 ≤ Real.log (1 + lam k / (n₀ / 2)) :=
    Real.log_nonneg (by linarith [div_nonneg (hM.lam_pos k).le (by positivity : (0 : ℝ) ≤ n₀ / 2)])
  have hlog_le (k : ι) : Real.log (1 + lam k / (n₀ / 2)) ≤ lam k / (n₀ / 2) := by
    have hx : 0 < 1 + lam k / (n₀ / 2) := by have := hM.lam_pos k; positivity
    have hexp := Real.add_one_le_exp (lam k / (n₀ / 2)); rw [add_comm] at hexp
    exact (Real.log_le_log hx hexp).trans_eq (Real.log_exp _)
  have hdom := hM.lam_summable.div_const (n₀ / 2)
  have hsum_log := Summable.of_nonneg_of_le hlog_nonneg hlog_le hdom
  have htr := hM.tsum_lam_eq_integral_diag hT; refine ⟨htr, hsum_log, ?_, ?_⟩
  · rw [mercerSeriesMutualInfo_apply]; exact mul_nonneg (by positivity) (tsum_nonneg hlog_nonneg)
  · rw [mercerSeriesMutualInfo_apply]; have hle := hsum_log.tsum_le_tsum hlog_le hdom
    rw [tsum_div_const, htr] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hn₀.ne'])

/-- **Remark 2** (`L236–238`): trace-class membership and operator-trace integral formula for any
zero-mean Gaussian process with continuous autocorrelation on `[0, T]`. -/
theorem mercer_nuclearENorm_lt_top_and_trace_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsZeroMeanGaussianProcess X P) {T : ℝ} (hT : 0 < T)
    {K : C(Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, ℝ)}
    (hK : ∀ x y : Set.Icc (0 : ℝ) T, K (x, y) = processAutocorr X P x.1 y.1) :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ) volume
    let T_M := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
    T_M.nuclearENorm < ⊤ ∧ T_M.operatorTrace = ∫ t in (0 : ℝ)..T, processAutocorr X P t t ∧
      T_M.nuclearENorm.toReal = ∫ t in (0 : ℝ)..T, processAutocorr X P t t := by
  have hK_psd (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) T) :
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := by
    convert posSemidef_sampleCovMatrix_of_isCovarianceKernel hX.isCovarianceKernel_processAutocorr
      (fun i ↦ (x i : ℝ)) using 1; ext i j; simp [hK, sampleCovMatrix_apply]
  exact ⟨(mercer_nuclearENorm_lt_top_and_operatorTrace_eq_Icc hT hK_psd).1,
    operatorTrace_hilbertSchmidtIntegralCLM_eq_intervalIntegral hT hK_psd fun x ↦ hK x x⟩

/-! ### 3. Theorem 1: Closed-form AWGN finite-time mutual information (`\label{th_1}`, Eq. (11)) -/
private lemma posSemidef_one_sub_inv_one_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 + M)⁻¹).PosSemidef := by
  set A : Matrix (Fin n) (Fin n) ℝ := 1 + M
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef hM
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hconj := (hM.add (Matrix.posSemidef_conjTranspose_mul_self M)).mul_mul_conjTranspose_same A⁻¹
  rwa [hM.isHermitian.eq, hA.inv.isHermitian.eq, show M + M * M = M * A by simp [A, mul_add],
    mul_assoc (A⁻¹) (M * A) A⁻¹, mul_assoc M A A⁻¹, Matrix.mul_nonsing_inv A hA_unit, mul_one,
    show M = A - 1 by simp [A], mul_sub, Matrix.nonsing_inv_mul A hA_unit, mul_one] at hconj
private lemma log_det_one_add_le_add {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hB : B.PosSemidef) :
    Real.log ((1 + M).det) ≤ Real.log ((1 + M + B).det) :=
  let hA : (1 + M).PosDef := Matrix.PosDef.one.add_posSemidef hM
  Real.log_le_log hA.det_pos (hA.posSemidef.det_le_det_add hB)
private lemma log_det_one_add_add_le {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hB : B.PosSemidef) :
    Real.log ((1 + M + B).det) ≤ Real.log ((1 + M).det) + B.trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  set A : Matrix (Fin n) (Fin n) ℝ := 1 + M; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef hM; have hAB := hA.add_posSemidef hB
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hdet_ineq := hA.inv.posSemidef.det_mul_det_le_trace_mul_div_card_pow hAB.posSemidef
  rw [Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet_ineq
  have htr_nonneg : 0 ≤ (A⁻¹ * B).trace := by
    simpa using Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg hA.inv.posSemidef hB 1
  have htr_le : (A⁻¹ * B).trace ≤ B.trace := by
    have hd := Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg
      (posSemidef_one_sub_inv_one_add hM) hB 1
    simp only [Matrix.transpose_one, one_mul, mul_one, sub_mul, Matrix.trace_sub] at hd; linarith
  have hpow_le : ((A⁻¹ * (A + B)).trace / (n : ℝ)) ^ n ≤ Real.exp B.trace := by
    rw [show (A⁻¹ * (A + B)).trace / (n : ℝ) = 1 + (A⁻¹ * B).trace / (n : ℝ) by
      rw [mul_add, Matrix.nonsing_inv_mul A hA_unit, Matrix.trace_add, Matrix.trace_one,
        Fintype.card_fin]; field_simp [hn_pos.ne']]
    refine (pow_le_pow_left₀ (by positivity) (by
      linarith [div_le_div_of_nonneg_right htr_le hn_pos.le, Real.add_one_le_exp (B.trace / n)] :
      1 + (A⁻¹ * B).trace / (n : ℝ) ≤ Real.exp (B.trace / (n : ℝ))) n).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
  have hdet_le : (A + B).det ≤ A.det * Real.exp B.trace := by
    have h4 := mul_le_mul_of_nonneg_left (hdet_ineq.trans hpow_le) hA.det_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hA.det_pos.ne', one_mul] at h4
  exact (Real.log_le_log hAB.det_pos hdet_le).trans_eq
    (by rw [Real.log_mul hA.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
private lemma mercerSampleMatrix_trunc_apply (T : ℝ) {ι : Type*} [DecidableEq ι] (lam : ι → ℝ)
    (φ : ι → C(ℝ, ℝ)) (n : ℕ) (f : Finset ι) (i j : Fin n) :
    (mercerSampleMatrix T φ n f * Matrix.diagonal (fun k : f ↦ lam k.1) *
      (mercerSampleMatrix T φ n f)ᵀ) i j =
      ∑ k ∈ f, lam k * φ k (uniformGrid T n i) * φ k (uniformGrid T n j) := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort f]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mercerSampleMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma posSemidef_sampleCovMatrix_sub_trunc {R_X : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) (n : ℕ) (f : Finset ι) :
    (sampleCovMatrix R_X (uniformGrid T n) - mercerSampleMatrix T φ n f *
      Matrix.diagonal (fun k : f ↦ lam k.1) * (mercerSampleMatrix T φ n f)ᵀ).PosSemidef := by
  set Φ := mercerSampleMatrix T φ n f; set D := Matrix.diagonal (fun k : f ↦ lam k.1)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.2 fun k ↦ (hM.lam_pos k.1).le
  have htrunc_psd : (Φ * D * Φᵀ).PosSemidef := hD_psd.mul_mul_conjTranspose_same Φ
  have heq_cov : Matrix.of (fun i j ↦ R_X (uniformGrid T n i) (uniformGrid T n j)) =
      sampleCovMatrix R_X (uniformGrid T n) := by ext i j; simp [sampleCovMatrix_apply]
  have hcov_psd : (sampleCovMatrix R_X (uniformGrid T n)).PosSemidef := by
    rw [← heq_cov]; exact hM.posSemidef_window fun i ↦ ⟨uniformGrid T n i, uniformGrid_mem_Icc hT i⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hcov_psd.isHermitian.sub htrunc_psd.isHermitian, fun v ↦ ?_⟩
  have hquad := mercer_quad_hasSum (ψ := fun k i ↦ φ k (uniformGrid T n i))
    (fun i j ↦ hM.hasSum _ (uniformGrid_mem_Icc hT i) _ (uniformGrid_mem_Icc hT j)) v
  rw [heq_cov] at hquad
  have hsum_f (i j : Fin n) : HasSum (fun k : f ↦
      lam k.1 * φ k.1 (uniformGrid T n i) * φ k.1 (uniformGrid T n j)) ((Φ * D * Φᵀ) i j) := by
    rw [mercerSampleMatrix_trunc_apply, ← Finset.sum_coe_sort f]; exact hasSum_fintype _
  have hqf := (mercer_quad_hasSum hsum_f v).tsum_eq
  rw [tsum_fintype, Finset.sum_coe_sort f
    (fun k ↦ lam k * (∑ i : Fin n, v i * φ k (uniformGrid T n i)) ^ 2)] at hqf
  have htrunc_quad : star v ⬝ᵥ ((Φ * D * Φᵀ) *ᵥ v) =
      ∑ k ∈ f, lam k * (∑ i : Fin n, v i * φ k (uniformGrid T n i)) ^ 2 := hqf.symm
  have hle : (∑ k ∈ f, lam k * (∑ i : Fin n, v i * φ k (uniformGrid T n i)) ^ 2) ≤
      star v ⬝ᵥ (sampleCovMatrix R_X (uniformGrid T n) *ᵥ v) := by
    rw [← hquad.tsum_eq]
    exact hquad.summable.sum_le_tsum f fun k _ ↦ mul_nonneg (hM.lam_pos k).le (sq_nonneg _)
  rw [Matrix.sub_mulVec, dotProduct_sub, htrunc_quad]; linarith

/-- **Theorem 1** (`\label{th_1}`, Eq. (11), `L208–214`): discretized AWGN finite-sample mutual
information converges as `n → ∞` to `(1 / 2) ∑_k log(1 + λ_k / (n₀ / 2))`. -/
theorem tendsto_awgnSampleMutualInfo_eq_mercerSeries {R_X : ℝ → ℝ → ℝ} {T n₀ : ℝ} (hT : 0 < T)
    (hn₀ : 0 < n₀) {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow R_X T lam φ) :
    Tendsto (awgnSampleMutualInfo R_X T n₀) atTop (𝓝 (mercerSeriesMutualInfo n₀ lam)) := by
  let c : ℝ := 2 / n₀; have hc_pos : 0 < c := by positivity
  have hc_eq (x : ℝ) : x / (n₀ / 2) = c * x := by dsimp only [c]; ring
  obtain ⟨htr_diag, hsum_log, _, _⟩ := mercerSeriesMutualInfo_summable_and_le hT hn₀ hM
  have hlog_lim : HasSum (fun k ↦ (1 / 2 : ℝ) * Real.log (1 + c * lam k))
      (mercerSeriesMutualInfo n₀ lam) := by
    rw [mercerSeriesMutualInfo_apply]; simpa only [hc_eq] using hsum_log.hasSum.mul_left (1 / 2)
  have htail_lim : Tendsto (fun f : Finset ι ↦ (1 / 2 : ℝ) * c * ((∑' k, lam k) - ∑ k ∈ f, lam k))
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k, lam k)).sub hM.lam_summable.hasSum
    rw [sub_self] at hsub; simpa [mul_assoc] using hsub.const_mul ((1 / 2 : ℝ) * c)
  rw [Metric.tendsto_atTop]; intro ε hε; have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨f, hf_log, hf_tail⟩ := ((Metric.tendsto_nhds.mp hlog_lim (ε / 4) hε4).and
    (Metric.tendsto_nhds.mp htail_lim (ε / 4) hε4)).exists
  rw [Real.dist_eq] at hf_log; rw [Real.dist_eq, sub_zero] at hf_tail
  set D : Matrix f f ℝ := Matrix.diagonal fun k : f ↦ lam k.1
  let G (n : ℕ) : Matrix f f ℝ :=
    (T / (n : ℝ)) • ((mercerSampleMatrix T φ n f)ᵀ * mercerSampleMatrix T φ n f)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.2 fun k ↦ (hM.lam_pos k.1).le
  have hprod_pos : 0 < ∏ k : f, (1 + c * lam k.1) :=
    Finset.prod_pos fun k _ ↦ by linarith [mul_pos hc_pos (hM.lam_pos k.1)]
  have hLn_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log ((1 + G n * (c • D)).det))
      atTop (𝓝 (∑ k ∈ f, (1 / 2 : ℝ) * Real.log (1 + c * lam k))) := by
    have hdet_lim : Tendsto (fun n : ℕ ↦ ((1 : Matrix f f ℝ) + G n * (c • D)).det)
        atTop (𝓝 (∏ k : f, (1 + c * lam k.1))) := by
      rw [← Matrix.det_diagonal, ← show (1 : Matrix f f ℝ) + 1 * (c • D) =
          Matrix.diagonal fun k : f ↦ 1 + c * lam k.1 by
        ext a b; rcases eq_or_ne a b with rfl | h <;> simp [D, *]]
      exact ((Continuous.matrix_det continuous_id).tendsto _).comp <| tendsto_const_nhds.add <|
        (hM.tendsto_mercerSampleMatrix_gram hT f).mul tendsto_const_nhds
    have hlog := ((Real.continuousAt_log hprod_pos.ne').tendsto.comp hdet_lim).const_mul (1 / 2 : ℝ)
    rwa [Real.log_prod fun k _ ↦ (by linarith [mul_pos hc_pos (hM.lam_pos k.1)] :
      1 + c * lam k.1 ≠ 0), Finset.mul_sum,
      Finset.sum_coe_sort f fun k ↦ (1 / 2 : ℝ) * Real.log (1 + c * lam k)] at hlog
  let rem (t : ℝ) : ℝ := R_X t t - ∑ k ∈ f, lam k * φ k t * φ k t
  have hBn_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (c * ((T / (n : ℝ)) *
      ∑ i : Fin n, rem (uniformGrid T n i))))
      atTop (𝓝 ((1 / 2 : ℝ) * c * ((∑' k, lam k) - ∑ k ∈ f, lam k))) := by
    have hdiag_cont : ContinuousOn (fun t ↦ R_X t t) (Set.Icc 0 T) :=
      hM.continuousOn_kernel.comp (continuousOn_id.prodMk continuousOn_id) fun _ ht ↦ ⟨ht, ht⟩
    have hrem_cont : ContinuousOn rem (Set.Icc 0 T) :=
      hdiag_cont.sub (Continuous.continuousOn (by fun_prop))
    have hriem := (tendsto_riemannSum_uniformGrid hT hrem_cont).const_mul ((1 / 2 : ℝ) * c)
    rw [show (∫ t in (0 : ℝ)..T, rem t) = (∑' k, lam k) - ∑ k ∈ f, lam k by
      rw [intervalIntegral.integral_sub (hdiag_cont.intervalIntegrable_of_Icc hT.le)
        (Continuous.intervalIntegrable (by fun_prop) 0 T), ← htr_diag, intervalIntegral_finset_sum
          f hT.le fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T]
      exact congrArg ((∑' k, lam k) - ·)
        (Finset.sum_congr rfl fun k _ ↦ integral_mercerEigen_sq hM k)] at hriem
    exact hriem.congr fun _ ↦ by ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hLn_lim (ε / 4) hε4
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hBn_lim (ε / 4) hε4
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn_rpos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn))
  set Φ := mercerSampleMatrix T φ n f; set K_trunc := Φ * D * Φᵀ
  set E := sampleCovMatrix R_X (uniformGrid T n) - K_trunc; set α : ℝ := c * (T / (n : ℝ))
  have hM_psd : (α • K_trunc).PosSemidef :=
    (hD_psd.mul_mul_conjTranspose_same Φ).smul (by positivity)
  have hB_psd : (α • E).PosSemidef :=
    (posSemidef_sampleCovMatrix_sub_trunc hT.le hM n f).smul (by positivity)
  have hsplit : (1 : Matrix (Fin n) (Fin n) ℝ) +
      ((2 * T) / ((n : ℝ) * n₀)) • sampleCovMatrix R_X (uniformGrid T n) =
      1 + α • K_trunc + α • E := by
    rw [show (2 * T) / ((n : ℝ) * n₀) = α by dsimp only [α, c]; field_simp [hn₀.ne', hn_rpos.ne'],
      add_assoc, ← smul_add]; simp [E]
  have hsylv : (1 + α • K_trunc).det = ((1 : Matrix f f ℝ) + G n * (c • D)).det := by
    rw [show α • K_trunc = (Φ * (c • D)) * ((T / (n : ℝ)) • Φᵀ) by
      dsimp only [α, K_trunc]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm c],
      Matrix.det_one_add_mul_comm, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have htr_B : (α • E).trace = c * ((T / (n : ℝ)) * ∑ i : Fin n, rem (uniformGrid T n i)) := by
    rw [Matrix.trace_smul, smul_eq_mul]; dsimp only [α, E, K_trunc, rem]; rw [mul_assoc]; congr 2
    simp [Matrix.trace, Φ, D, mercerSampleMatrix_trunc_apply]
  have hlow := log_det_one_add_le_add hM_psd hB_psd
  have hupp := log_det_one_add_add_le hM_psd hB_psd
  rw [hsylv] at hlow hupp; rw [htr_B] at hupp
  have hdL := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hdB := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq] at hdL hdB ⊢; rw [awgnSampleMutualInfo_apply, hsplit]
  rw [abs_lt] at hf_log hf_tail hdL hdB ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / 2),
    mul_le_mul_of_nonneg_left hupp (by positivity : (0 : ℝ) ≤ 1 / 2)]

/-- `ℕ`-indexed specialization of **Theorem 1** (`\label{th_1}`, Eq. (11), `L208–214`). -/
theorem tendsto_awgnSampleMutualInfo_eq_mercerSeries_nat {R_X : ℝ → ℝ → ℝ} {T n₀ : ℝ} (hT : 0 < T)
    (hn₀ : 0 < n₀) {lam : ℕ → ℝ} {φ : ℕ → C(ℝ, ℝ)} (hM : IsMercerExpansionOnWindow R_X T lam φ) :
    Tendsto (awgnSampleMutualInfo R_X T n₀) atTop (𝓝 (mercerSeriesMutualInfo n₀ lam)) :=
  tendsto_awgnSampleMutualInfo_eq_mercerSeries hT hn₀ hM

/-- Channel-level **Theorem 1** (`\label{th_1}`, `L208–214`, `L415–435`). -/
theorem IsAdditiveGaussianChannel.tendsto_sampleMutualInfo_awgn_eq_mercerSeries {Ω : Type*}
    [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {N : ℕ → ℝ → Ω → ℝ} {P : Measure Ω} {T n₀ : ℝ}
    (hT : 0 < T) (hn₀ : 0 < n₀) (hch : ∀ n, 0 < n → IsAdditiveGaussianChannel X (N n) P)
    (hKN : ∀ n, 0 < n → sampleCovMatrix (processAutocorr (N n) P) (uniformGrid T n) =
      ((n₀ / 2) * ((n : ℝ) / T)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {φ : ι → C(ℝ, ℝ)}
    (hM : IsMercerExpansionOnWindow (processAutocorr X P) T lam φ) :
    Tendsto (fun n : ℕ ↦ sampleMutualInfo X (receivedProcess X (N n)) P (uniformGrid T n))
      atTop (𝓝 (mercerSeriesMutualInfo n₀ lam)) := by
  refine (tendsto_awgnSampleMutualInfo_eq_mercerSeries hT hn₀ hM).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ((hch n hn).sampleMutualInfo_eq_awgnSampleMutualInfo hT hn₀ hn (hKN n hn)).symm

/-! ### 4. Appendix A square-matrix analysis and stationary counterexample (`L405`, `L430`) -/
private abbrev ceEigenval (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k / 2 + 1)
private abbrev ceEigenfun (T : ℝ) (k : ℕ) : C(ℝ, ℝ) :=
  ⟨fun t ↦ √(2 / T) * if k % 2 = 0 then Real.cos (2 * Real.pi * ((k / 2 + 1 : ℕ) : ℝ) * t / T)
      else Real.sin (2 * Real.pi * ((k / 2 + 1 : ℕ) : ℝ) * t / T),
    by by_cases h : k % 2 = 0 <;> simp only [h, ↓reduceIte] <;> fun_prop⟩
private abbrev ceLag (T τ : ℝ) : ℝ :=
  (2 / T) * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ / T)
private abbrev ceKernel (T t₁ t₂ : ℝ) : ℝ := ceLag T (t₁ - t₂)
private abbrev fourierArg (T : ℝ) (r : ℤ) (t : ℝ) : ℝ := 2 * Real.pi * (r : ℝ) * t / T
private lemma mul_sqrt_two_div_eq {T x y : ℝ} (hT : 0 < T) :
    (√(2 / T) * x) * (√(2 / T) * y) = (1 / T) * (2 * (x * y)) := by
  rw [show (√(2 / T) * x) * (√(2 / T) * y) = (√(2 / T) * √(2 / T)) * (x * y) by ring,
    Real.mul_self_sqrt (by positivity)]; ring
private lemma integral_cos_fourierArg {T : ℝ} (hT : 0 < T) (r : ℤ) :
    (∫ t in (0 : ℝ)..T, Real.cos (fourierArg T r t)) = if r = 0 then T else 0 := by
  split_ifs with hr; · subst hr; simp [fourierArg]
  have hc : 2 * Real.pi * (r : ℝ) / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hr)) hT.ne'
  simp_rw [show ∀ t, fourierArg T r t = (2 * Real.pi * r / T) * t from fun _ ↦
    mul_div_right_comm _ _ _]
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc, integral_cos, mul_zero,
    Real.sin_zero, sub_zero, show 2 * Real.pi * (r : ℝ) / T * T = ((2 * r : ℤ) : ℝ) * Real.pi by
      push_cast; field_simp [hT.ne'], Real.sin_int_mul_pi, smul_zero]
private lemma integral_sin_fourierArg {T : ℝ} (hT : 0 < T) (r : ℤ) :
    (∫ t in (0 : ℝ)..T, Real.sin (fourierArg T r t)) = 0 := by
  by_cases hr : r = 0; · subst hr; simp [fourierArg]
  have hc : 2 * Real.pi * (r : ℝ) / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hr)) hT.ne'
  simp_rw [show ∀ t, fourierArg T r t = (2 * Real.pi * r / T) * t from fun _ ↦
    mul_div_right_comm _ _ _]
  rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hc, integral_sin, mul_zero,
    Real.cos_zero, show 2 * Real.pi * (r : ℝ) / T * T = (r : ℝ) * (2 * Real.pi) by
      field_simp [hT.ne'], Real.cos_int_mul_two_pi, sub_self, smul_zero]
private lemma tsum_nat_pair {f : ℕ → ℝ} (hf : Summable f)
    (hpair : Summable fun m : ℕ ↦ f (2 * m) + f (2 * m + 1)) :
    (∑' k : ℕ, f k) = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
  have hrange (M : ℕ) : (∑ k ∈ Finset.range (2 * M), f k) =
      ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
    induction M with
    | zero => simp
    | succ M ih => rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  exact tendsto_nhds_unique (hf.hasSum.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' two_pos))
    (hpair.hasSum.tendsto_sum_nat.congr fun M ↦ (hrange M).symm)
private lemma orthonormal_ceEigenfun {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    (∫ t in (0 : ℝ)..T, ceEigenfun T i t * ceEigenfun T j t) = if i = j then 1 else 0 := by
  set p : ℤ := ((i / 2 + 1 : ℕ) : ℤ); set q : ℤ := ((j / 2 + 1 : ℕ) : ℤ)
  have hpq_ne : p + q ≠ 0 := by positivity
  have hp : ((i / 2 + 1 : ℕ) : ℝ) = p := (Int.cast_natCast _).symm
  have hq : ((j / 2 + 1 : ℕ) : ℝ) = q := (Int.cast_natCast _).symm
  have hsub (a b : ℤ) (t : ℝ) : fourierArg T (a - b) t = fourierArg T a t - fourierArg T b t := by
    dsimp [fourierArg]; push_cast; ring
  have hadd (a b : ℤ) (t : ℝ) : fourierArg T (a + b) t = fourierArg T a t + fourierArg T b t := by
    dsimp [fourierArg]; push_cast; ring
  have hci (r : ℤ) : IntervalIntegrable (fun t ↦ Real.cos (fourierArg T r t)) volume 0 T :=
    Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 T
  have hsi (r : ℤ) : IntervalIntegrable (fun t ↦ Real.sin (fourierArg T r t)) volume 0 T :=
    Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 T
  have hcs (a b : ℤ) : (∫ t in (0 : ℝ)..T, (√(2 / T) * Real.cos (fourierArg T a t)) *
      (√(2 / T) * Real.sin (fourierArg T b t))) = 0 := by
    simp_rw [show ∀ t, (√(2 / T) * Real.cos (fourierArg T a t)) *
        (√(2 / T) * Real.sin (fourierArg T b t)) =
        (1 / T) * (Real.sin (fourierArg T (a + b) t) - Real.sin (fourierArg T (a - b) t)) from
      fun t ↦ by rw [mul_sqrt_two_div_eq hT, hadd, hsub, Real.sin_add, Real.sin_sub]; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hsi _) (hsi _),
      integral_sin_fourierArg hT, integral_sin_fourierArg hT, sub_self, mul_zero]
  have hpm (hm : i % 2 = j % 2) (s : ℝ) :
      (∫ t in (0 : ℝ)..T, (1 / T) * (Real.cos (fourierArg T (p - q) t) +
        s * Real.cos (fourierArg T (p + q) t))) = if i = j then 1 else 0 := by
    have hij_iff : p - q = 0 ↔ i = j := by
      rw [sub_eq_zero]
      exact (Nat.cast_inj (R := ℤ)).trans ⟨fun h ↦ by omega, fun h ↦ by subst h; rfl⟩
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hci _)
      ((hci _).const_mul s), intervalIntegral.integral_const_mul, integral_cos_fourierArg hT,
      integral_cos_fourierArg hT]
    simp only [hpq_ne, ↓reduceIte, mul_zero, add_zero]; rw [if_congr hij_iff rfl rfl]
    split_ifs <;> [field_simp [hT.ne']; simp]
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp only [ceEigenfun, ContinuousMap.coe_mk, hi, hj, ↓reduceIte, hp, hq]
  · refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (hpm (by omega) 1)
    rw [mul_sqrt_two_div_eq hT, hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  · simp only [show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]; exact hcs p q
  · simp only [show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte]
    exact (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _).trans (hcs q p)
  · refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (hpm (by omega) (-1))
    rw [mul_sqrt_two_div_eq hT, hsub, hadd, Real.cos_sub, Real.cos_add]; ring
private lemma isMercer_ce {T : ℝ} (hT : 0 < T) :
    IsCovarianceKernel (ceKernel T) ∧ Continuous (fun p : ℝ × ℝ ↦ ceKernel T p.1 p.2) ∧
      IsMercerExpansionOnWindow (ceKernel T) T ceEigenval (ceEigenfun T) := by
  let lam := ceEigenval; let φ := ceEigenfun T
  have hlam_pos (k : ℕ) : 0 < lam k := pow_pos (by norm_num) _
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) :=
    (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun _ ↦ by ring
  have hlam_sum : Summable lam := by
    have hr_lt : √(1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    refine Summable.of_nonneg_of_le (fun k ↦ (hlam_pos k).le) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hr_lt)
    dsimp only [lam, ceEigenval]
    conv_lhs => rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2), ← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hr_lt.le (by omega)
  have hφ_bound (k : ℕ) (t : ℝ) : |φ k t| ≤ √(2 / T) := by
    simp only [φ, ceEigenfun, ContinuousMap.coe_mk, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    split_ifs <;> [exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _);
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)]
  have hterm_bound (k : ℕ) (p : ℝ × ℝ) : ‖lam k * φ k p.1 * φ k p.2‖ ≤ (2 / T) * lam k := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hlam_pos k)]
    have hmul := (mul_le_mul (hφ_bound k p.1) (hφ_bound k p.2) (abs_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
    linarith [mul_le_mul_of_nonneg_left hmul (hlam_pos k).le]
  have hdom (p : ℝ × ℝ) : Summable fun k : ℕ ↦ |lam k * φ k p.1 * φ k p.2| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hterm_bound · p) (hlam_sum.mul_left (2 / T))
  have hker_eq (t₁ t₂ : ℝ) : (∑' k : ℕ, lam k * φ k t₁ * φ k t₂) = ceKernel T t₁ t₂ := by
    have hpair_eq (m : ℕ) : lam (2 * m) * φ (2 * m) t₁ * φ (2 * m) t₂ +
        lam (2 * m + 1) * φ (2 * m + 1) t₁ * φ (2 * m + 1) t₂ =
        (2 / T) * ((1 / 2 : ℝ) ^ (m + 1) *
          Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (t₁ - t₂) / T)) := by
      simp only [lam, φ, ceEigenval, ceEigenfun, ContinuousMap.coe_mk,
        show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 ≠ 0 by omega,
        show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, ↓reduceIte]
      rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (t₁ - t₂) / T = 2 * Real.pi * ((m + 1 : ℕ) : ℝ) *
        t₁ / T - 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₂ / T by ring, Real.cos_sub,
        mul_assoc ((1 / 2 : ℝ) ^ (m + 1)), mul_assoc ((1 / 2 : ℝ) ^ (m + 1)),
        mul_sqrt_two_div_eq hT, mul_sqrt_two_div_eq hT]; ring
    have hpair_sum : Summable fun m : ℕ ↦ (2 / T) * ((1 / 2 : ℝ) ^ (m + 1) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (t₁ - t₂) / T)) :=
      (Summable.of_norm_bounded hgeom fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).mul_left (2 / T)
    rw [tsum_nat_pair (hdom (t₁, t₂)).of_abs (hpair_sum.congr fun m ↦ (hpair_eq m).symm)]
    simp_rw [hpair_eq, tsum_mul_left]
  have hunif_ker : TendstoUniformlyOn
      (fun f : Finset ℕ ↦ fun p : ℝ × ℝ ↦ ∑ k ∈ f, lam k * φ k p.1 * φ k p.2)
      (fun p : ℝ × ℝ ↦ ceKernel T p.1 p.2) atTop Set.univ := by
    simpa [hker_eq] using
      tendstoUniformlyOn_tsum (hlam_sum.mul_left (2 / T)) fun k p _ ↦ hterm_bound k p
  have hcont_ker : Continuous (fun p : ℝ × ℝ ↦ ceKernel T p.1 p.2) :=
    continuousOn_univ.1 <| hunif_ker.continuousOn <| Frequently.of_forall fun _ ↦
      (by fun_prop : Continuous _).continuousOn
  have hhasSum (t₁ t₂ : ℝ) : HasSum (fun k : ℕ ↦ lam k * φ k t₁ * φ k t₂) (ceKernel T t₁ t₂) :=
    hker_eq t₁ t₂ ▸ (hdom (t₁, t₂)).of_abs.hasSum
  have heig (k : ℕ) (t₁ : ℝ) (_ : t₁ ∈ Set.Icc (0 : ℝ) T) :
      (∫ t₂ in (0 : ℝ)..T, ceKernel T t₁ t₂ * φ k t₂) = lam k * φ k t₁ := by
    have hunif_prod : TendstoUniformlyOn
        (fun f : Finset ℕ ↦ fun t₂ ↦ ∑ j ∈ f, lam j * φ j t₁ * φ j t₂ * φ k t₂)
        (fun t₂ ↦ ceKernel T t₁ t₂ * φ k t₂) atTop (Set.Icc 0 T) := by
      simpa only [tsum_mul_right, hker_eq] using tendstoUniformlyOn_tsum (s := Set.Icc 0 T)
        (f := fun j t₂ ↦ lam j * φ j t₁ * φ j t₂ * φ k t₂)
        ((hlam_sum.mul_left (2 / T)).mul_right √(2 / T)) fun j t₂ _ ↦ by
          rw [norm_mul]; exact mul_le_mul (hterm_bound j (t₁, t₂))
            (by rw [Real.norm_eq_abs]; exact hφ_bound k t₂) (norm_nonneg _) (by positivity)
    have hlim_int := tendsto_intervalIntegral_of_tendstoUniformlyOn hT hunif_prod
      (fun _ ↦ Continuous.continuousOn (by fun_prop))
      (((hcont_ker.comp (continuous_const.prodMk continuous_id)).mul (φ k).continuous).continuousOn)
    refine tendsto_nhds_unique hlim_int ((tendsto_const_nhds (x := lam k * φ k t₁)).congr' ?_)
    filter_upwards [eventually_ge_atTop {k}] with f hfk
    rw [intervalIntegral_finset_sum f hT.le fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 T]
    have hterm (j : ℕ) (_ : j ∈ f) : (∫ t₂ in (0 : ℝ)..T, lam j * φ j t₁ * φ j t₂ * φ k t₂) =
        if j = k then lam k * φ k t₁ else 0 := by
      rw [show (fun t₂ ↦ lam j * φ j t₁ * φ j t₂ * φ k t₂) =
        fun t₂ ↦ (lam j * φ j t₁) * (φ j t₂ * φ k t₂) by ext t₂; ring,
        intervalIntegral.integral_const_mul, orthonormal_ceEigenfun hT j k]
      split_ifs with hjk <;> [subst hjk; skip] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.singleton_subset_iff.1 hfk]
  exact ⟨fun _ ↦ posSemidef_of_mercer_hasSum (fun k ↦ (hlam_pos k).le) (fun a b ↦ hhasSum a.1 b.1),
    hcont_ker, ⟨hlam_pos, hlam_sum, orthonormal_ceEigenfun hT, heig,
      fun t₁ _ t₂ _ ↦ hhasSum t₁ t₂, fun t₁ _ t₂ _ ↦ hdom (t₁, t₂),
      hunif_ker.mono (Set.subset_univ _)⟩⟩

/-- **Appendix A square-matrix counterexample (`L405`, `L430`)**: stationary Gaussian process whose
square Mercer matrix `Φ_n` has a zero column at all even `n`, so `‖(T/n) Φ_nᵀ Φ_n - I_n‖_2 ↛ 0`
(`L405`) and step `(b)`'s sandwiched matrix is singular while `det(I_n + (2T/(nn₀)) K_X) ≥ 1`. -/
theorem appendixA_square_mercerMatrix_not_asymptotically_orthogonal {T n₀ : ℝ}
    (hT : 0 < T) (hn₀ : 0 < n₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ) (r : ℝ → ℝ) (lam : ℕ → ℝ) (φ : ℕ → C(ℝ, ℝ)),
      let Φ := mercerSquareSampleMatrix T φ
      IsStationaryGaussianProcess X P r ∧
      IsMercerExpansionOnWindow (processAutocorr X P) T lam φ ∧
      (∀ m : ℕ, ∀ i : Fin (2 * (m + 1)), Φ (2 * (m + 1)) i ⟨2 * m + 1, by omega⟩ = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n) - 1)‖)
          atTop (𝓝 0) ∧
      (∀ m : ℕ, let n := 2 * (m + 1)
        (((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n) + (1 / (n₀ / 2)) • ((T / (n : ℝ)) ^ 2 •
          ((Φ n)ᵀ * sampleCovMatrix (processAutocorr X P) (uniformGrid T n) * Φ n))).det = 0) ∧
        1 ≤ ((1 : Matrix (Fin n) (Fin n) ℝ) + ((2 * T) / ((n : ℝ) * n₀)) •
          sampleCovMatrix (processAutocorr X P) (uniformGrid T n)).det) := by
  obtain ⟨hcov, _, hM⟩ := isMercer_ce hT
  obtain ⟨Ω, mΩ, P, hP, X, _, hX_stat, _, _⟩ := exists_stationary_additiveGaussianChannel hcov hcov
  rw [← (funext fun t₁ ↦ funext fun t₂ ↦ hX_stat.autocorr_eq t₁ t₂ :
    processAutocorr X P = ceKernel T)] at hM
  let Φ := mercerSquareSampleMatrix T (ceEigenfun T)
  have hcol_zero (m : ℕ) (i : Fin (2 * (m + 1))) : Φ (2 * (m + 1)) i ⟨2 * m + 1, by omega⟩ = 0 := by
    dsimp only [Φ]; rw [mercerSquareSampleMatrix_apply, uniformGrid_apply]
    simp only [ceEigenfun, ContinuousMap.coe_mk, show (2 * m + 1) % 2 ≠ 0 by omega,
      show (2 * m + 1) / 2 = m by omega, ↓reduceIte]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ((i : ℝ) * T / ((2 * (m + 1) : ℕ) : ℝ)) / T =
      (i : ℕ) * Real.pi by push_cast; field_simp [hT.ne', hm_ne], Real.sin_nat_mul_pi, mul_zero]
  have hmul_col (m : ℕ) (B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
      (i : Fin (2 * (m + 1))) : (B * Φ (2 * (m + 1))) i ⟨2 * m + 1, by omega⟩ = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hcol_zero m k, mul_zero]
  have hnot_tendsto : ¬ Tendsto (fun n : ℕ ↦ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((T / (n : ℝ)) • ((Φ n)ᵀ * Φ n) - 1)‖) atTop (𝓝 0) := fun hlim ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by positivity)
    let M := 2 * (N + 1); let j₀ : Fin M := ⟨2 * N + 1, by omega⟩
    let e : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun k ↦ if k = j₀ then (1 : ℝ) else 0
    let A : Matrix (Fin M) (Fin M) ℝ := (T / (M : ℝ)) • ((Φ M)ᵀ * Φ M) - 1
    let L := Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℝ) A
    have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
    have hAj0 : A j₀ j₀ = -1 := by
      simp only [A, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      rw [hmul_col N _ j₀, mul_zero, zero_sub]
    have hinner : ⟪e, L e⟫_ℝ = -1 := by
      rw [Matrix.inner_toEuclideanCLM]; simp [e, dotProduct, Matrix.mulVec, hAj0]
    have hcs := abs_real_inner_le_norm e (L e); rw [hinner, abs_neg, abs_one, he_norm] at hcs
    have hop := L.le_opNorm e; rw [he_norm, mul_one] at hop; have hd := hN M (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd; linarith
  refine ⟨Ω, mΩ, P, hP, X, ceLag T, ceEigenval, ceEigenfun T, hX_stat, hM, hcol_zero,
    hnot_tendsto, fun m ↦ ?_⟩
  let n := 2 * (m + 1)
  refine ⟨Matrix.det_eq_zero_of_column_eq_zero ⟨2 * m + 1, by omega⟩ fun i ↦ ?_,
    ((posSemidef_sampleCovMatrix_of_isCovarianceKernel
      hX_stat.zeroMean.isCovarianceKernel_processAutocorr (uniformGrid T n)).smul
      (by positivity : 0 ≤ (2 * T) / ((n : ℝ) * n₀))).one_le_det_one_add⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (T / (n : ℝ)) * ((Φ n)ᵀ * Φ n) i _ + (1 / (n₀ / 2)) * ((T / (n : ℝ)) ^ 2 *
    ((Φ n)ᵀ * sampleCovMatrix (processAutocorr X P) (uniformGrid T n) * Φ n) i _) = 0
  rw [hmul_col m _ i, hmul_col m _ i]; ring

end Papers.arxiv_2111_00444
end
