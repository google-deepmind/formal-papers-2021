module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Minimization of Stochastic
   First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization",
   arXiv:2112.07163 (v2), https://arxiv.org/abs/2112.07163. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07163.Defs
public import Papers.arxiv_2112_07163.DescentLemmas

/-!
# Main Expected-Gap Bounds for Algorithm 1

Formalization of Appendix Theorem A.1 and Theorem A.2
establishing upper and lower bounds on the expected variational inequality gap `V(K, θ)` for the
unified adaptive stochastic optimizer (Algorithm 1) in `arXiv:2112.07163v2`.

## Main declarations

* `DeepLearningOptimizer.gammaTerm_le`: upper bound `Γ_K ≤ d · Dist(θ) · H` under `(A1)`--`(A2)`
  and `(L2)`.
* `DeepLearningOptimizer.aTerm_le`: upper bound `A_K ≤ K · (σ² / b + P²) / ((1 - γ)² h_0^*)`
  under `(S1)`--`(S3)`, `(A1)`, and `(L1)`.
* `DeepLearningOptimizer.bTerm_le`: upper bound
  `B_K ≤ K · √(d · Dist(θ)) · √(σ² / b + P²)` under `(S1)`--`(S3)`, `(L1)`, and `(L2)`.
* `DeepLearningOptimizer.theorem_main`, `DeepLearningOptimizer.theorem_main_of_init`:
  Appendix Theorem A.1, non-asymptotic upper bound on `V(K, θ)`.
* `DeepLearningOptimizer.gammaTerm_ge`, `DeepLearningOptimizer.aTerm_ge`,
  `DeepLearningOptimizer.bTerm_ge`: lower bounds on `Γ_K`, `A_K`, and `B_K` under `(A1)` and
  `(U1)`--`(U3)`.
* `DeepLearningOptimizer.theorem_main2`: Appendix Theorem A.2,
  non-asymptotic lower bound on `V(K, θ^*)`.

## Source correspondence

* Appendix A.1 (`iiduka2021.tex`, lines 1185--1346): `gammaTerm_le`, `aTerm_le`, `bTerm_le`,
  `theorem_main`, `theorem_main_of_init`.
* Appendix A.1 (`iiduka2021.tex`, lines 1348--1389): `gammaTerm_ge`, `aTerm_ge`, `bTerm_ge`,
  `theorem_main2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

namespace DeepLearningOptimizer

section Helpers

private lemma sum_Icc_sub_rearrange (I : ℕ → ℕ → ℝ) (g : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, g k * (I k k - I (k + 1) k) =
      g 1 * I 1 1 +
        ∑ k ∈ Finset.Icc 2 K, (g k * I k k - g (k - 1) * I k (k - 1)) -
        g K * I (K + 1) K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    have hK' : 1 ≤ 1 + m := by omega
    have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega : 1 ≤ (1 + m) + 1),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ (1 + m) + 1), ih hK']
    have hm1 : (1 + m) + 1 - 1 = 1 + m := by omega
    rw [hm1]
    ring

private lemma sum_Icc_telescope (J : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    J 1 + ∑ k ∈ Finset.Icc 2 K, (J k - J (k - 1)) = J K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hK' : 1 ≤ 1 + m := by omega
    have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega : 2 ≤ (1 + m) + 1)]
    have hm1 : (1 + m) + 1 - 1 = 1 + m := by omega
    rw [hm1]
    linarith [ih hK']

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_ae : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have hf_int : Integrable f μ := by
    refine ((integrable_const (1 : ℝ)).add hf2).div_const 2 |>.mono' hf_ae ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1)]
  set c : ℝ := ∫ ω, f ω ∂μ
  have hsq_nonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * f ω) μ :=
    hf2.sub (hf_int.const_mul (2 * c))
  have hrew : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * c) * f ω) + c ^ 2 := by
    funext ω; ring
  have hconst : ∫ _ : Ω, c ^ 2 ∂μ = c ^ 2 := by simp
  rw [hrew, integral_add h1 (integrable_const (c ^ 2)), integral_sub hf2 (hf_int.const_mul (2 * c)),
    integral_const_mul, hconst] at hsq_nonneg
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma norm_sq_eq_sum_coords {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_eq_sum_coords {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine (hf2.add hg2).div_const 2 |>.mono' (hf.mul hg) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

private lemma aestronglyMeasurable_coord_val {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : AEStronglyMeasurable v μ)
    (j : Fin d) :
    AEStronglyMeasurable (fun ω ↦ v ω j) μ :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_aestronglyMeasurable hv

private lemma integrable_coord_sq_val {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : AEStronglyMeasurable v μ)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) (j : Fin d) :
    Integrable (fun ω ↦ (v ω j) ^ 2) μ := by
  refine hv2.mono' ((aestronglyMeasurable_coord_val hv j).pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_eq_sum_coords]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v ω i)) (Finset.mem_univ j)

private lemma integrable_inner_of_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ := by
  have hsum : (fun ω ↦ inner ℝ (u ω) (v ω)) = fun ω ↦ ∑ j : Fin d, u ω j * v ω j := by
    ext ω; exact inner_eq_sum_coords (u ω) (v ω)
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact integrable_mul_of_sq (aestronglyMeasurable_coord_val hu j)
    (aestronglyMeasurable_coord_val hv j) (integrable_coord_sq_val hu hu2 j)
    (integrable_coord_sq_val hv hv2 j)

private lemma theta_sub_norm_sq_int {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ} {opt : DeepLearningOptimizer d b Ω Ξ}
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖θ - opt.θ k ω‖ ^ 2) μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ θ - opt.θ k ω) μ :=
    aestronglyMeasurable_const.sub ((hS2.θ_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
  refine ((integrable_const (2 * ‖θ‖ ^ 2)).add ((hS2.θ_norm_sq_integrable k).const_mul 2)).mono'
    (hae.norm.pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have htri : ‖θ - opt.θ k ω‖ ≤ ‖θ‖ + ‖opt.θ k ω‖ := norm_sub_le θ (opt.θ k ω)
  nlinarith [norm_nonneg (θ - opt.θ k ω), sq_nonneg (‖θ‖ - ‖opt.θ k ω‖)]

end Helpers

section UpperBound

variable {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (opt : DeepLearningOptimizer d b Ω Ξ) {ℱ : ℕ → MeasurableSpace Ω} {σSq P : ℝ}
  {H : Fin d → ℝ} {dist : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Upper bound `Γ_K ≤ d · Dist(θ) · H` on the telescoping distance sum. -/
theorem gammaTerm_le [NeZero d] (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hA1 : opt.SatisfiesA1) (hA2 : opt.SatisfiesA2 μ H) (hL2 : opt.SatisfiesL2 dist)
    {K : ℕ} (hK : 1 ≤ K) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.gammaTerm μ K θ ≤ (d : ℝ) * dist θ * hMax H := by
  rw [opt.satisfiesA1_iff] at hA1
  rw [opt.satisfiesA2_iff] at hA2
  rw [opt.satisfiesL2_iff] at hL2
  obtain ⟨hdist_pos, hdist_le⟩ := hL2 θ hθ
  let I : ℕ → ℕ → ℝ := fun a j ↦
    ∫ ω, weightedNormSq (opt.precondMatrix j ω) (opt.θ a ω - θ) ∂μ
  let J : ℕ → Fin d → ℝ := fun k i ↦ ∫ ω, opt.hDiag k ω i ∂μ
  have hI_nonneg : ∀ a j, 0 ≤ I a j := fun a j ↦
    integral_nonneg fun ω ↦ by
      rw [opt.precondMatrix_def]
      exact weightedNormSq_nonneg_of_diagonal (fun i ↦ le_of_lt (opt.hDiag_pos j ω i)) _
  have hJ_nonneg : ∀ k i, 0 ≤ J k i := fun k i ↦
    integral_nonneg fun ω ↦ le_of_lt (opt.hDiag_pos k ω i)
  have hgam_nonneg : ∀ k, 0 ≤ gammaTildeSeq opt.γ k := fun k ↦
    le_of_lt (gammaTildeSeq_pos opt.hγ₀ opt.hγ₁ k)
  have hrew : opt.gammaTerm μ K θ =
      gammaTildeSeq opt.γ 1 * I 1 1 +
        ∑ k ∈ Finset.Icc 2 K,
          (gammaTildeSeq opt.γ k * I k k - gammaTildeSeq opt.γ (k - 1) * I k (k - 1)) -
        gammaTildeSeq opt.γ K * I (K + 1) K := by
    rw [opt.gammaTerm_def]
    exact sum_Icc_sub_rearrange I (gammaTildeSeq opt.γ) hK
  have hI1 : I 1 1 ≤ dist θ * ∑ i : Fin d, J 1 i := by
    have hpt : ∀ ω,
        weightedNormSq (opt.precondMatrix 1 ω) (opt.θ 1 ω - θ) ≤
          dist θ * ∑ i : Fin d, opt.hDiag 1 ω i := fun ω ↦ by
      rw [opt.precondMatrix_def, weightedNormSq_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, mul_comm (dist θ)]
      exact mul_le_mul_of_nonneg_left (hdist_le 1 ω i) (le_of_lt (opt.hDiag_pos 1 ω i))
    have hsum_int : Integrable (fun ω ↦ dist θ * ∑ i : Fin d, opt.hDiag 1 ω i) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hA2.2.1 1 i).const_mul (dist θ)
    have hmono := integral_mono (hS2.weighted_curr_integrable 1 θ) hsum_int hpt
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hA2.2.1 1 i] at hmono
    exact hmono
  have hstep : ∀ k ∈ Finset.Icc 2 K,
      gammaTildeSeq opt.γ k * I k k - gammaTildeSeq opt.γ (k - 1) * I k (k - 1) ≤
        dist θ * ∑ i : Fin d,
          (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hm1 : 1 ≤ m := by omega
    have hcurr := (hS2.weighted_curr_integrable (m + 1) θ).const_mul (gammaTildeSeq opt.γ (m + 1))
    have hprev := (hS2.weighted_next_integrable m θ).const_mul (gammaTildeSeq opt.γ m)
    have hint_lhs :
        gammaTildeSeq opt.γ (m + 1) * I (m + 1) (m + 1) -
          gammaTildeSeq opt.γ m * I (m + 1) m =
          ∫ ω,
            (gammaTildeSeq opt.γ (m + 1) *
                weightedNormSq (opt.precondMatrix (m + 1) ω) (opt.θ (m + 1) ω - θ) -
              gammaTildeSeq opt.γ m *
                weightedNormSq (opt.precondMatrix m ω) (opt.θ (m + 1) ω - θ)) ∂μ := by
      dsimp only [I]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hcurr hprev]
    have hpt : ∀ ω,
        gammaTildeSeq opt.γ (m + 1) *
            weightedNormSq (opt.precondMatrix (m + 1) ω) (opt.θ (m + 1) ω - θ) -
          gammaTildeSeq opt.γ m *
            weightedNormSq (opt.precondMatrix m ω) (opt.θ (m + 1) ω - θ) ≤
          dist θ * ∑ i : Fin d,
            (gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i -
              gammaTildeSeq opt.γ m * opt.hDiag m ω i) := by
      intro ω
      simp only [opt.precondMatrix_def, weightedNormSq_diagonal, Finset.mul_sum,
        ← Finset.sum_sub_distrib, PiLp.sub_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoef :
          0 ≤ gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i -
            gammaTildeSeq opt.γ m * opt.hDiag m ω i := by
        have hgm : gammaTildeSeq opt.γ m ≤ gammaTildeSeq opt.γ (m + 1) :=
          gammaTildeSeq_mono opt.hγ₀ (le_of_lt opt.hγ₁) (Nat.le_succ m)
        have hhm : opt.hDiag m ω i ≤ opt.hDiag (m + 1) ω i := hA1 m ω i
        have hmul :
            gammaTildeSeq opt.γ m * opt.hDiag m ω i ≤
              gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i :=
          mul_le_mul hgm hhm (le_of_lt (opt.hDiag_pos m ω i)) (hgam_nonneg (m + 1))
        linarith
      have hlhs :
          gammaTildeSeq opt.γ (m + 1) * (opt.hDiag (m + 1) ω i * (opt.θ (m + 1) ω i - θ i) ^ 2) -
            gammaTildeSeq opt.γ m * (opt.hDiag m ω i * (opt.θ (m + 1) ω i - θ i) ^ 2) =
            (gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i -
              gammaTildeSeq opt.γ m * opt.hDiag m ω i) * (opt.θ (m + 1) ω i - θ i) ^ 2 := by
        ring
      rw [hlhs, mul_comm (dist θ)]
      exact mul_le_mul_of_nonneg_left (hdist_le (m + 1) ω i) hcoef
    have hrhs_int :
        Integrable (fun ω ↦ dist θ * ∑ i : Fin d,
          (gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i -
            gammaTildeSeq opt.γ m * opt.hDiag m ω i)) μ := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (dist θ)
      exact ((hA2.2.1 (m + 1) i).const_mul _).sub ((hA2.2.1 m i).const_mul _)
    have hint_rhs :
        ∫ ω, dist θ * ∑ i : Fin d,
          (gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i -
            gammaTildeSeq opt.γ m * opt.hDiag m ω i) ∂μ =
          dist θ * ∑ i : Fin d,
            (gammaTildeSeq opt.γ (m + 1) * J (m + 1) i - gammaTildeSeq opt.γ m * J m i) := by
      rw [integral_const_mul, integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_sub ((hA2.2.1 (m + 1) i).const_mul _) ((hA2.2.1 m i).const_mul _),
          integral_const_mul, integral_const_mul]
      · intro i _
        exact ((hA2.2.1 (m + 1) i).const_mul _).sub ((hA2.2.1 m i).const_mul _)
    rw [hint_lhs, ← hint_rhs]
    exact integral_mono (hcurr.sub hprev) hrhs_int hpt
  have hsum_step := Finset.sum_le_sum hstep
  have hlast_nonneg : 0 ≤ gammaTildeSeq opt.γ K * I (K + 1) K :=
    mul_nonneg (hgam_nonneg K) (hI_nonneg (K + 1) K)
  have hfirst :
      gammaTildeSeq opt.γ 1 * I 1 1 ≤ dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ 1 * J 1 i := by
    calc
      gammaTildeSeq opt.γ 1 * I 1 1
          ≤ gammaTildeSeq opt.γ 1 * (dist θ * ∑ i : Fin d, J 1 i) :=
            mul_le_mul_of_nonneg_left hI1 (hgam_nonneg 1)
      _ = dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ 1 * J 1 i := by
            rw [mul_left_comm, Finset.mul_sum]
  have htel :
      dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ 1 * J 1 i +
        ∑ k ∈ Finset.Icc 2 K, dist θ * ∑ i : Fin d,
          (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i) =
        dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i := by
    have hpull :
        ∑ k ∈ Finset.Icc 2 K, dist θ * ∑ i : Fin d,
          (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i) =
          dist θ * ∑ k ∈ Finset.Icc 2 K, ∑ i : Fin d,
            (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i) := by
      rw [← Finset.mul_sum]
    calc
      dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ 1 * J 1 i +
          ∑ k ∈ Finset.Icc 2 K, dist θ * ∑ i : Fin d,
            (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i)
          = dist θ * (∑ i : Fin d, gammaTildeSeq opt.γ 1 * J 1 i +
              ∑ k ∈ Finset.Icc 2 K, ∑ i : Fin d,
                (gammaTildeSeq opt.γ k * J k i - gammaTildeSeq opt.γ (k - 1) * J (k - 1) i)) := by
            rw [hpull, ← mul_add]
      _ = dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i := by
            congr 1
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact sum_Icc_telescope (fun k ↦ gammaTildeSeq opt.γ k * J k i) hK
  have hJK :
      dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i ≤ (d : ℝ) * dist θ * hMax H := by
    have hsum_le : ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i ≤ (d : ℝ) * hMax H := by
      calc
        ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i
            ≤ ∑ i : Fin d, 1 * H i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul (gammaTildeSeq_le_one opt.hγ₀ K) (hA2.2.2 K i)
                (hJ_nonneg K i) zero_le_one
        _ ≤ ∑ _ : Fin d, hMax H := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [one_mul]
              exact le_hMax H i
        _ = (d : ℝ) * hMax H := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      dist θ * ∑ i : Fin d, gammaTildeSeq opt.γ K * J K i
          ≤ dist θ * ((d : ℝ) * hMax H) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt hdist_pos)
      _ = (d : ℝ) * dist θ * hMax H := by ring
  linarith

/-- Upper bound `A_K ≤ K · (σ² / b + P²) / ((1 - γ)² · h_0^*)`. -/
theorem aTerm_le [IsProbabilityMeasure μ] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1) (hL1 : opt.SatisfiesL1 μ P)
    {h0Star : ℝ} (hh0_pos : 0 < h0Star) (hh0 : ∀ ω i, h0Star ≤ opt.hDiag 0 ω i) (K : ℕ) :
    opt.aTerm μ K ≤ (K : ℝ) * ((1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2)) := by
  rw [opt.aTerm_def]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      gammaTildeSeq opt.γ k *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ ≤
        (1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2) := by
    intro k _
    have hnn : 0 ≤ ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
      integral_nonneg fun ω ↦ by
        rw [opt.precondMatrix_def]
        exact weightedNormSq_nonneg_of_diagonal (fun i ↦ le_of_lt (opt.hDiag_pos k ω i)) _
    have hbdd := opt.lemma_bdd_dir hS1 hS2 hA1 hL1 hh0_pos hh0 k
    calc
      gammaTildeSeq opt.γ k *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ
          ≤ 1 * ((1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2)) :=
            mul_le_mul (gammaTildeSeq_le_one opt.hγ₀ k) hbdd hnn zero_le_one
      _ = (1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2) := one_mul _
  calc
    ∑ k ∈ Finset.Icc 1 K,
        gammaTildeSeq opt.γ k *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ
        ≤ ∑ _ ∈ Finset.Icc 1 K,
          ((1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2)) :=
          Finset.sum_le_sum hterm
    _ = (K : ℝ) * ((1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Upper bound `B_K ≤ K · √(d · Dist(θ)) · √(σ² / b + P²)`. -/
theorem bTerm_le [IsProbabilityMeasure μ] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hL1 : opt.SatisfiesL1 μ P) (hL2 : opt.SatisfiesL2 dist)
    (K : ℕ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.bTerm μ K θ ≤
      (K : ℝ) * (Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2)) := by
  rw [opt.satisfiesL2_iff] at hL2
  obtain ⟨hdist_pos, hdist_le⟩ := hL2 θ hθ
  rw [opt.bTerm_def]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ ≤
        Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub_ae : AEStronglyMeasurable (fun ω ↦ θ - opt.θ k ω) μ :=
      aestronglyMeasurable_const.sub ((hS2.θ_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
    have hsub2 := theta_sub_norm_sq_int hS2 k θ
    have hm_ae : AEStronglyMeasurable (opt.prevMomentum k) μ :=
      ((hS2.prevMomentum_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
    have hint_lhs : Integrable (fun ω ↦ inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω)) μ :=
      integrable_inner_of_norm_sq hsub_ae hm_ae hsub2 (hS2.prevMomentum_norm_sq_integrable k)
    have hm_norm_int : Integrable (fun ω ↦ ‖opt.prevMomentum k ω‖) μ := by
      refine ((integrable_const (1 : ℝ)).add
        (hS2.prevMomentum_norm_sq_integrable k)).div_const 2 |>.mono' hm_ae.norm ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖opt.prevMomentum k ω‖ - 1)]
    have hnorm_le : ∀ ω, ‖θ - opt.θ k ω‖ ≤ Real.sqrt ((d : ℝ) * dist θ) := by
      intro ω
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_sq_eq_sum_coords]
      calc
        ∑ i : Fin d, ((θ - opt.θ k ω) i) ^ 2 = ∑ i : Fin d, (opt.θ k ω i - θ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.sub_apply]
          ring
        _ ≤ ∑ _ : Fin d, dist θ := Finset.sum_le_sum fun i _ ↦ hdist_le k ω i
        _ = (d : ℝ) * dist θ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpt : ∀ ω,
        inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ≤
          Real.sqrt ((d : ℝ) * dist θ) * ‖opt.prevMomentum k ω‖ := by
      intro ω
      calc
        inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω)
            ≤ ‖θ - opt.θ k ω‖ * ‖opt.prevMomentum k ω‖ := real_inner_le_norm _ _
        _ ≤ Real.sqrt ((d : ℝ) * dist θ) * ‖opt.prevMomentum k ω‖ :=
            mul_le_mul_of_nonneg_right (hnorm_le ω) (norm_nonneg _)
    have hmono := integral_mono hint_lhs (hm_norm_int.const_mul _) hpt
    rw [integral_const_mul] at hmono
    have hm_norm_sq :
        (fun ω ↦ ‖opt.prevMomentum k ω‖ ^ 2) = fun ω ↦ ‖opt.m (k - 1) ω‖ ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      funext ω
      simp only [Nat.add_sub_cancel, DeepLearningOptimizer.prevMomentum_succ]
    have hjensen :
        ∫ ω, ‖opt.prevMomentum k ω‖ ∂μ ≤ Real.sqrt (σSq / (b : ℝ) + P ^ 2) := by
      have h1 := integral_le_sqrt_integral_sq hm_ae.norm (by
        simpa using hS2.prevMomentum_norm_sq_integrable k)
      have h2 : ∫ ω, ‖opt.prevMomentum k ω‖ ^ 2 ∂μ ≤ σSq / (b : ℝ) + P ^ 2 := by
        rw [hm_norm_sq]
        exact opt.lemma_bdd_momentum hS1 hS2 hL1 (k - 1)
      exact le_trans h1 (Real.sqrt_le_sqrt h2)
    exact le_trans hmono (mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg _))
  calc
    ∑ k ∈ Finset.Icc 1 K, ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ
        ≤ ∑ _ ∈ Finset.Icc 1 K,
          (Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2)) :=
          Finset.sum_le_sum hterm
    _ = (K : ℝ) * (Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Appendix Theorem A.1: non-asymptotic upper bound on the expected
variational inequality gap `V(K, θ)` for Algorithm 1 given a uniform positive lower bound
`h_0^* ≤ h_{0,i}`. -/
theorem theorem_main [NeZero d] [IsProbabilityMeasure μ] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1) (hA2 : opt.SatisfiesA2 μ H)
    (hL1 : opt.SatisfiesL1 μ P) (hL2 : opt.SatisfiesL2 dist) {h0Star : ℝ}
    (hh0_pos : 0 < h0Star) (hh0 : ∀ ω i, h0Star ≤ opt.hDiag 0 ω i) {K : ℕ} (hK : 1 ≤ K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.expectedGap μ K θ ≤
      (d : ℝ) * dist θ * hMax H / (2 * opt.α * betaTilde opt.β * (K : ℝ)) +
        (opt.α / (2 * betaTilde opt.β * (gammaTilde opt.γ) ^ 2 * h0Star)) *
          (σSq / (b : ℝ) + P ^ 2) +
        (opt.β * Real.sqrt ((d : ℝ) * dist θ) / betaTilde opt.β) *
          Real.sqrt (σSq / (b : ℝ) + P ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have hα_pos : 0 < opt.α := opt.hα
  have hβ_pos : 0 < betaTilde opt.β := betaTilde_pos opt.hβ₁
  have hγ_pos : 0 < gammaTilde opt.γ := gammaTilde_pos opt.hγ₁
  have hc1_nonneg : 0 ≤ 1 / (2 * opt.α * betaTilde opt.β * (K : ℝ)) := by positivity
  have hc2_nonneg : 0 ≤ opt.α / (2 * betaTilde opt.β * (K : ℝ)) := by positivity
  have hc3_nonneg : 0 ≤ opt.β / (betaTilde opt.β * (K : ℝ)) :=
    div_nonneg opt.hβ₀ (mul_nonneg (le_of_lt hβ_pos) (le_of_lt hK_pos))
  have h1 := mul_le_mul_of_nonneg_left
    (opt.gammaTerm_le hS2 hA1 hA2 hL2 hK hθ) hc1_nonneg
  have h2 := mul_le_mul_of_nonneg_left
    (opt.aTerm_le hS1 hS2 hA1 hL1 hh0_pos hh0 K) hc2_nonneg
  have h3 := mul_le_mul_of_nonneg_left
    (opt.bTerm_le hS1 hS2 hL1 hL2 K hθ) hc3_nonneg
  rw [opt.expectedGap_eq_sum hS1 hS2 hK θ]
  have hid1 :
      (1 / (2 * opt.α * betaTilde opt.β * (K : ℝ))) * ((d : ℝ) * dist θ * hMax H) =
        (d : ℝ) * dist θ * hMax H / (2 * opt.α * betaTilde opt.β * (K : ℝ)) := by
    ring
  have hid2 :
      (opt.α / (2 * betaTilde opt.β * (K : ℝ))) *
          ((K : ℝ) * ((1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2))) =
        (opt.α / (2 * betaTilde opt.β * (gammaTilde opt.γ) ^ 2 * h0Star)) *
          (σSq / (b : ℝ) + P ^ 2) := by
    rw [gammaTilde_def]
    field_simp [hK_ne, ne_of_gt hβ_pos, ne_of_gt (sub_pos.mpr opt.hγ₁), ne_of_gt hh0_pos]
  have hid3 :
      (opt.β / (betaTilde opt.β * (K : ℝ))) *
          ((K : ℝ) * (Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2))) =
        (opt.β * Real.sqrt ((d : ℝ) * dist θ) / betaTilde opt.β) *
          Real.sqrt (σSq / (b : ℝ) + P ^ 2) := by
    field_simp [hK_ne, ne_of_gt hβ_pos]
  linarith

/-- Appendix Theorem A.1 specialized to deterministic initial diagonal
`hDiag 0 ω = h0` with `h_0^* = h0Min h0`. -/
theorem theorem_main_of_init [NeZero d] [IsProbabilityMeasure μ] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1) (hA2 : opt.SatisfiesA2 μ H)
    (hL1 : opt.SatisfiesL1 μ P) (hL2 : opt.SatisfiesL2 dist) (h0 : Fin d → ℝ)
    (hh0_pos : ∀ i, 0 < h0 i) (hh0_eq : ∀ ω, opt.hDiag 0 ω = h0) {K : ℕ} (hK : 1 ≤ K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.expectedGap μ K θ ≤
      (d : ℝ) * dist θ * hMax H / (2 * opt.α * betaTilde opt.β * (K : ℝ)) +
        (opt.α / (2 * betaTilde opt.β * (gammaTilde opt.γ) ^ 2 * h0Min h0)) *
          (σSq / (b : ℝ) + P ^ 2) +
        (opt.β * Real.sqrt ((d : ℝ) * dist θ) / betaTilde opt.β) *
          Real.sqrt (σSq / (b : ℝ) + P ^ 2) :=
  opt.theorem_main hS1 hS2 hA1 hA2 hL1 hL2 (h0Min_pos hh0_pos)
    (fun ω i ↦ by rw [hh0_eq ω]; exact h0Min_le h0 i) hK hθ

end UpperBound

section LowerBound

variable {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (opt : DeepLearningOptimizer d b Ω Ξ) {ℱ : ℕ → MeasurableSpace Ω}
  {σSq P c1 c2 X : ℝ} {θStar : EuclideanSpace ℝ (Fin d)}

/-- Lower bound `Γ_K ≥ X(θ^*)` under `(S2)`, `(A1)`, and `(U3)`. -/
theorem gammaTerm_ge (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1)
    (hU3 : opt.SatisfiesU3 μ θStar X) {K : ℕ} (hK : 1 ≤ K) :
    X ≤ opt.gammaTerm μ K θStar := by
  rw [opt.satisfiesA1_iff] at hA1
  rw [opt.satisfiesU3_iff] at hU3
  let I : ℕ → ℕ → ℝ := fun a j ↦
    ∫ ω, weightedNormSq (opt.precondMatrix j ω) (opt.θ a ω - θStar) ∂μ
  have hI_nonneg : ∀ a j, 0 ≤ I a j := fun a j ↦
    integral_nonneg fun ω ↦ by
      rw [opt.precondMatrix_def]
      exact weightedNormSq_nonneg_of_diagonal (fun i ↦ le_of_lt (opt.hDiag_pos j ω i)) _
  have hrew : opt.gammaTerm μ K θStar =
      gammaTildeSeq opt.γ 1 * I 1 1 +
        ∑ k ∈ Finset.Icc 2 K,
          (gammaTildeSeq opt.γ k * I k k - gammaTildeSeq opt.γ (k - 1) * I k (k - 1)) -
        gammaTildeSeq opt.γ K * I (K + 1) K := by
    rw [opt.gammaTerm_def]
    exact sum_Icc_sub_rearrange I (gammaTildeSeq opt.γ) hK
  have hmid_nonneg :
      0 ≤ ∑ k ∈ Finset.Icc 2 K,
        (gammaTildeSeq opt.γ k * I k k - gammaTildeSeq opt.γ (k - 1) * I k (k - 1)) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hcurr := (hS2.weighted_curr_integrable (m + 1) θStar).const_mul
      (gammaTildeSeq opt.γ (m + 1))
    have hprev := (hS2.weighted_next_integrable m θStar).const_mul (gammaTildeSeq opt.γ m)
    have hpt : ∀ ω,
        gammaTildeSeq opt.γ m *
            weightedNormSq (opt.precondMatrix m ω) (opt.θ (m + 1) ω - θStar) ≤
          gammaTildeSeq opt.γ (m + 1) *
            weightedNormSq (opt.precondMatrix (m + 1) ω) (opt.θ (m + 1) ω - θStar) := by
      intro ω
      simp only [opt.precondMatrix_def, weightedNormSq_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgm : gammaTildeSeq opt.γ m ≤ gammaTildeSeq opt.γ (m + 1) :=
        gammaTildeSeq_mono opt.hγ₀ (le_of_lt opt.hγ₁) (Nat.le_succ m)
      have hhm : opt.hDiag m ω i ≤ opt.hDiag (m + 1) ω i := hA1 m ω i
      have hsq : 0 ≤ (opt.θ (m + 1) ω i - θStar i) ^ 2 := sq_nonneg _
      have h1 :
          gammaTildeSeq opt.γ m * opt.hDiag m ω i ≤
            gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i :=
        mul_le_mul hgm hhm (le_of_lt (opt.hDiag_pos m ω i))
          (le_of_lt (gammaTildeSeq_pos opt.hγ₀ opt.hγ₁ (m + 1)))
      calc
        gammaTildeSeq opt.γ m * (opt.hDiag m ω i * (opt.θ (m + 1) ω i - θStar i) ^ 2)
            = (gammaTildeSeq opt.γ m * opt.hDiag m ω i) *
                (opt.θ (m + 1) ω i - θStar i) ^ 2 := by ring
        _ ≤ (gammaTildeSeq opt.γ (m + 1) * opt.hDiag (m + 1) ω i) *
              (opt.θ (m + 1) ω i - θStar i) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hsq
        _ = gammaTildeSeq opt.γ (m + 1) *
              (opt.hDiag (m + 1) ω i * (opt.θ (m + 1) ω i - θStar i) ^ 2) := by ring
    have hmono := integral_mono hprev hcurr hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    exact sub_nonneg.mpr hmono
  have hfirst : (1 - opt.γ) * I 1 1 ≤ gammaTildeSeq opt.γ 1 * I 1 1 := by
    have hgam : 1 - opt.γ ≤ gammaTildeSeq opt.γ 1 := by
      rw [← gammaTilde_def]
      exact gammaTilde_le_gammaTildeSeq opt.hγ₀ (le_of_lt opt.hγ₁) 1
    exact mul_le_mul_of_nonneg_right hgam (hI_nonneg 1 1)
  have hlast : gammaTildeSeq opt.γ K * I (K + 1) K ≤ I (K + 1) K := by
    calc
      gammaTildeSeq opt.γ K * I (K + 1) K ≤ 1 * I (K + 1) K :=
        mul_le_mul_of_nonneg_right (gammaTildeSeq_le_one opt.hγ₀ K) (hI_nonneg (K + 1) K)
      _ = I (K + 1) K := one_mul _
  have hU3K := hU3.2.2 K hK
  dsimp only [I] at hfirst hlast hrew hmid_nonneg
  linarith

/-- Lower bound `A_K ≥ K · (1 - γ) · c₁ · σ² / b` under `(U1)`. -/
theorem aTerm_ge (hU1 : opt.SatisfiesU1 μ σSq c1) (K : ℕ) :
    (K : ℝ) * (gammaTilde opt.γ * (c1 * σSq / (b : ℝ))) ≤ opt.aTerm μ K := by
  rw [opt.satisfiesU1_iff] at hU1
  rw [opt.aTerm_def]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      gammaTilde opt.γ * (c1 * σSq / (b : ℝ)) ≤
        gammaTildeSeq opt.γ k *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ := by
    intro k _
    have hnn : 0 ≤ ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
      integral_nonneg fun ω ↦ by
        rw [opt.precondMatrix_def]
        exact weightedNormSq_nonneg_of_diagonal (fun i ↦ le_of_lt (opt.hDiag_pos k ω i)) _
    have hgam_le := gammaTilde_le_gammaTildeSeq opt.hγ₀ (le_of_lt opt.hγ₁) k
    have hgam_pos : 0 ≤ gammaTilde opt.γ := le_of_lt (gammaTilde_pos opt.hγ₁)
    calc
      gammaTilde opt.γ * (c1 * σSq / (b : ℝ))
          ≤ gammaTilde opt.γ *
              ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
            mul_le_mul_of_nonneg_left (hU1.2.2 k) hgam_pos
      _ ≤ gammaTildeSeq opt.γ k *
            ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
          mul_le_mul_of_nonneg_right hgam_le hnn
  calc
    (K : ℝ) * (gammaTilde opt.γ * (c1 * σSq / (b : ℝ)))
        = ∑ _ ∈ Finset.Icc 1 K, (gammaTilde opt.γ * (c1 * σSq / (b : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          gammaTildeSeq opt.γ k *
            ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
        Finset.sum_le_sum hterm

/-- Lower bound `B_K ≥ -K · c₂ · (σ² / b + P²)` under `(U2)`. -/
theorem bTerm_ge (hU2 : opt.SatisfiesU2 μ σSq P c2 θStar) (K : ℕ) :
    (K : ℝ) * -(c2 * (σSq / (b : ℝ) + P ^ 2)) ≤ opt.bTerm μ K θStar := by
  rw [opt.satisfiesU2_iff] at hU2
  rw [opt.bTerm_def]
  calc
    (K : ℝ) * -(c2 * (σSq / (b : ℝ) + P ^ 2))
        = ∑ _ ∈ Finset.Icc 1 K, -(c2 * (σSq / (b : ℝ) + P ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, inner ℝ (θStar - opt.θ k ω) (opt.prevMomentum k ω) ∂μ :=
        Finset.sum_le_sum fun k _ ↦ hU2.2.2 k

/-- Appendix Theorem A.2: non-asymptotic lower bound on the expected
variational inequality gap `V(K, θ^*)` for Algorithm 1. -/
theorem theorem_main2 [IsProbabilityMeasure μ] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1) (hU1 : opt.SatisfiesU1 μ σSq c1)
    (hU2 : opt.SatisfiesU2 μ σSq P c2 θStar) (hU3 : opt.SatisfiesU3 μ θStar X)
    {K : ℕ} (hK : 1 ≤ K) :
    X / (2 * opt.α * betaTilde opt.β * (K : ℝ)) +
        σSq * (c1 * opt.α * gammaTilde opt.γ - 2 * c2 * opt.β) /
          (2 * betaTilde opt.β * (b : ℝ)) -
        c2 * opt.β * P ^ 2 / betaTilde opt.β ≤
      opt.expectedGap μ K θStar := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt opt.hb)
  have hα_pos : 0 < opt.α := opt.hα
  have hβ_pos : 0 < betaTilde opt.β := betaTilde_pos opt.hβ₁
  have hβ_ne : betaTilde opt.β ≠ 0 := ne_of_gt hβ_pos
  have hc1_nonneg : 0 ≤ 1 / (2 * opt.α * betaTilde opt.β * (K : ℝ)) := by positivity
  have hc2_nonneg : 0 ≤ opt.α / (2 * betaTilde opt.β * (K : ℝ)) := by positivity
  have hc3_nonneg : 0 ≤ opt.β / (betaTilde opt.β * (K : ℝ)) :=
    div_nonneg opt.hβ₀ (mul_nonneg (le_of_lt hβ_pos) (le_of_lt hK_pos))
  have h1 := mul_le_mul_of_nonneg_left (opt.gammaTerm_ge hS2 hA1 hU3 hK) hc1_nonneg
  have h2 := mul_le_mul_of_nonneg_left (opt.aTerm_ge hU1 K) hc2_nonneg
  have h3 := mul_le_mul_of_nonneg_left (opt.bTerm_ge hU2 K) hc3_nonneg
  rw [opt.expectedGap_eq_sum hS1 hS2 hK θStar]
  have hid :
      (1 / (2 * opt.α * betaTilde opt.β * (K : ℝ))) * X +
          (opt.α / (2 * betaTilde opt.β * (K : ℝ))) *
            ((K : ℝ) * (gammaTilde opt.γ * (c1 * σSq / (b : ℝ)))) +
          (opt.β / (betaTilde opt.β * (K : ℝ))) *
            ((K : ℝ) * -(c2 * (σSq / (b : ℝ) + P ^ 2))) =
        X / (2 * opt.α * betaTilde opt.β * (K : ℝ)) +
          σSq * (c1 * opt.α * gammaTilde opt.γ - 2 * c2 * opt.β) /
            (2 * betaTilde opt.β * (b : ℝ)) -
          c2 * opt.β * P ^ 2 / betaTilde opt.β := by
    field_simp [hK_ne, hb_ne, ne_of_gt hα_pos, hβ_ne]
    ring
  linarith

end LowerBound

end DeepLearningOptimizer

end Papers.arxiv_2112_07163
