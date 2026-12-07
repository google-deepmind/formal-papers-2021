module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_10846.Defs
public import Papers.arxiv_2109_10846.BoundedPointEvaluation
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Analytic Cauchy Dual Criterion and Weighted-Shift Infrastructure

Foundational Hilbert-space and $\ell^2(\iota)$ operator infrastructure used for the weighted
shift examples in Section 3 of Shailesh Trivedi, *Bounded point evaluation for operators with the
wandering subspace property* (`arXiv:2109.10846v2`):

1. **Analytic Cauchy dual implies wandering subspace property** (`Shimorin [S, Proposition 2.7]`):
   for any left-invertible operator $T$ on a complex Hilbert space, if $T' = T (T^* T)^{-1}$ is
   analytic, then $T$ has the wandering subspace property
   (`IsLeftInvertible.hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual`).
2. **Local spectral radius criterion for $\mathrm{bpe}(T)$**: for a left-invertible operator $T$,
   any $w \in \mathbb{C}$ satisfying $|w| < r_{T'}(x)^{-1}$ for all $x \in \ker T^*$ lies in
   $\mathrm{bpe}(T)$ (`eball_inv_localSpectralRadius_subset_bpe`).
3. **Bounded operators on $\ell^2(\iota)$**: constructors `mkLp2Op` and `mkDiagLp2Op` and the
   diagonal $T^* T$ left-invertibility and Cauchy-dual formula
   `isLeftInvertible_and_cauchyDual_of_diag`.

## Main declarations

* `Papers.arxiv_2109_10846.IsLeftInvertible.`
  `hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual`
* `Papers.arxiv_2109_10846.eball_inv_localSpectralRadius_subset_bpe`
* `Papers.arxiv_2109_10846.mkLp2Op`, `Papers.arxiv_2109_10846.mkDiagLp2Op`,
  `Papers.arxiv_2109_10846.isLeftInvertible_and_cauchyDual_of_diag`,
  `Papers.arxiv_2109_10846.lp2_norm_sq_eq_tsum`,
  `Papers.arxiv_2109_10846.lp2_summable_norm_sq`,
  `Papers.arxiv_2109_10846.lp2_norm_le_of_tsum_sq_le`,
  `Papers.arxiv_2109_10846.lp2_adjoint_eq_of_inner`

## Source correspondence

* Section 3, Example 3.7 (`arXiv:2109.10846v2`, `main.tex`, line 861,
  citing `[S, Proposition 2.7]`):
  `IsLeftInvertible.hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

section AnalyticCauchyDualWsp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isClosed_range_of_isLeftInvertible' {A : H →L[ℂ] H} (hA : IsLeftInvertible A) :
    IsClosed (LinearMap.range A.toLinearMap : Set H) := by
  obtain ⟨L, hL⟩ := isLeftInvertible_iff.mp hA
  change IsClosed (Set.range A); rw [← isSeqClosed_iff_isClosed]
  rintro u z hu htend; choose y hy using hu
  have hbound : ∀ a b : H, ‖a - b‖ ≤ ‖L‖ * ‖A a - A b‖ := fun a b ↦ by
    have h1 : L (A (a - b)) = a - b := by simpa [comp_apply] using DFunLike.congr_fun hL (a - b)
    rw [← h1, map_sub]; exact L.le_opNorm _
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let C : ℝ := max 1 ‖L‖; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; simp only [dist_eq_norm] at hN ⊢
    calc ‖y m - y n‖ ≤ ‖L‖ * ‖A (y m) - A (y n)‖ := hbound (y m) (y n)
      _ ≤ C * ‖A (y m) - A (y n)‖ := by gcongr; exact le_max_right 1 _
      _ < C * (ε / C) := by gcongr; simpa only [hy] using hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨y₀, tendsto_nhds_unique
    (by simpa only [Function.comp_def, hy] using (A.continuous.tendsto y₀).comp hy₀) htend⟩

private lemma inner_pow_left_eq_inner_adjoint_pow_right (T : H →L[ℂ] H) (n : ℕ) (x y : H) :
    ⟪(T ^ n) x, y⟫_ℂ = ⟪x, (T.adjoint ^ n) y⟫_ℂ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_right, ih]

private lemma adjoint_pow_mem_range_of_mem_orthogonal_cyclicSpan
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) {y : H}
    (hy : y ∈ (cyclicSpan T (LinearMap.ker T.adjoint.toLinearMap))ᗮ) (n : ℕ) :
    (T.adjoint ^ n) y ∈ LinearMap.range T.toLinearMap := by
  have horth_ker : (T.adjoint ^ n) y ∈ (LinearMap.ker T.adjoint.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']; intro x hx
    have hTn : (T ^ n) x ∈ cyclicSpan T (LinearMap.ker T.adjoint.toLinearMap) := by
      rw [cyclicSpan_def]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ⟨x, hx, rfl⟩)
    have hinner := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ y).mp hy ((T ^ n) x) hTn)
    rw [inner_pow_left_eq_inner_adjoint_pow_right] at hinner; exact inner_eq_zero_symm.mp hinner
  rwa [← T.orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure,
    (isClosed_range_of_isLeftInvertible' hleft).submodule_topologicalClosure_eq] at horth_ker

private lemma cauchyDual_adjoint_apply_of_mem_range
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) {w : H}
    (hw : w ∈ LinearMap.range T.toLinearMap) : cauchyDual T (T.adjoint w) = w := by
  rcases hw with ⟨u, rfl⟩; have hu := (isLeftInvertible_iff_isUnit_adjoint_comp_self T).mp hleft
  rw [cauchyDual_def, comp_apply]
  change T ((Ring.inverse (T.adjoint.comp T) * (T.adjoint.comp T)) u) = T u
  rw [Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

/-- If $T$ is left-invertible and its Cauchy dual $T' = T (T^* T)^{-1}$ is analytic, then $T$ has
the wandering subspace property. -/
theorem IsLeftInvertible.hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hana' : IsAnalyticOperator (cauchyDual T)) :
    HasWanderingSubspaceProperty T := by
  rw [hasWanderingSubspaceProperty_iff, cyclicSpan_def]
  set M : Submodule ℂ H :=
    (⨆ n : ℕ, (LinearMap.ker T.adjoint.toLinearMap).map (T ^ n).toLinearMap).topologicalClosure
  have horth : Mᗮ = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hy' : y ∈ (cyclicSpan T (LinearMap.ker T.adjoint.toLinearMap))ᗮ := by rwa [cyclicSpan_def]
    have hpow : ∀ n : ℕ, ((cauchyDual T) ^ n) ((T.adjoint ^ n) y) = y := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          cauchyDual_adjoint_apply_of_mem_range hleft
            (adjoint_pow_mem_range_of_mem_orthogonal_cyclicSpan hleft hy' n), ih]
    exact isAnalyticOperator_iff.mp hana' y fun n ↦ ⟨(T.adjoint ^ n) y, hpow n⟩
  have hcl : M.topologicalClosure = M :=
    (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
  rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]

/-- Pointwise containment in $\mathrm{bpe}(T)$ whenever $|w| < r_{T'}(x)^{-1}$ for all
$x \in \ker T^*$. -/
lemma eball_inv_localSpectralRadius_subset_bpe
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) {w : ℂ}
    (hw : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
      (‖w‖₊ : ℝ≥0∞) < (localSpectralRadius (cauchyDual T) (x : H))⁻¹) : w ∈ bpe T := by
  let F : ℕ → ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] H := fun N ↦ ∑ k ∈ Finset.range N,
    (star w ^ k) • (((cauchyDual T) ^ k).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL)
  have hpt : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap), ∃ C : ℝ, ∀ N : ℕ, ‖F N x‖ ≤ C :=
    fun x ↦ by
    have hlt : (‖star w‖₊ : ℝ≥0∞) < (localSpectralRadius (cauchyDual T) (x : H))⁻¹ := by
      simpa [nnNorm_star] using hw x
    have htend : Tendsto (fun N : ℕ ↦ F N x) atTop
        (𝓝 (∑' k : ℕ, star w ^ k • ((cauchyDual T) ^ k) (x : H))) :=
      (summable_pow_smul_of_nnnorm_lt_inv_localSpectralRadius hlt).hasSum.tendsto_sum_nat.congr
        fun N ↦ by simp [F]
    obtain ⟨C, hC⟩ := htend.norm.bddAbove_range; exact ⟨C, fun N ↦ hC ⟨N, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg (F 0)) (hC 0)
  rw [mem_bpe_iff, isBoundedPointEvaluation_def]; refine ⟨C + 1, by linarith, fun p ↦ ?_⟩
  let N : ℕ := p.support.sup id + 1
  have hinner : ⟪F N (evalKerPoly T w p), evalOpKerPoly T p⟫_ℂ =
      ⟪(evalKerPoly T w p : H), (evalKerPoly T w p : H)⟫_ℂ := by
    have hFN : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
        F N x = ∑ k ∈ Finset.range N, star w ^ k • ((cauchyDual T) ^ k) (x : H) := by
      intro x; simp [F]
    rw [hFN, evalOpKerPoly_def]
    change ⟪∑ k ∈ Finset.range N, star w ^ k • ((cauchyDual T) ^ k) (evalKerPoly T w p : H),
      ∑ j ∈ p.support, (T ^ j) (p j : H)⟫_ℂ = _
    rw [inner_sum]
    have hsum_j : ∑ j ∈ p.support,
          ⟪∑ k ∈ Finset.range N, star w ^ k • ((cauchyDual T) ^ k) (evalKerPoly T w p : H),
            (T ^ j) (p j : H)⟫_ℂ =
        ∑ j ∈ p.support, w ^ j * ⟪(evalKerPoly T w p : H), (p j : H)⟫_ℂ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsi : ⟪∑ k ∈ Finset.range N, star w ^ k • ((cauchyDual T) ^ k) (evalKerPoly T w p : H),
          (T ^ j) (p j : H)⟫_ℂ =
          ∑ k ∈ Finset.range N,
            ⟪star w ^ k • ((cauchyDual T) ^ k) (evalKerPoly T w p : H), (T ^ j) (p j : H)⟫_ℂ :=
        sum_inner _ _ _
      rw [hsi]; simp only [inner_smul_left, starRingEnd_apply, star_pow, star_star]
      have hjN : j ∈ Finset.range N :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      rw [Finset.sum_eq_single j]
      · rw [hleft.inner_cauchyDual_pow_pow_mem_ker (evalKerPoly T w p).2 (p j).2 j j, ite_eq_left]
        rfl
      · intro k _ hkj
        rw [hleft.inner_cauchyDual_pow_pow_mem_ker (evalKerPoly T w p).2 (p j).2 k j,
          ite_eq_right, mul_zero]; exact hkj
      · intro hnot; exact absurd hjN hnot
    have heval : (evalKerPoly T w p : H) = ∑ j ∈ p.support, w ^ j • (p j : H) := by
      rw [evalKerPoly_def, Finsupp.sum, Submodule.coe_sum]; simp
    calc ∑ j ∈ p.support,
          ⟪∑ k ∈ Finset.range N, star w ^ k • ((cauchyDual T) ^ k) (evalKerPoly T w p : H),
            (T ^ j) (p j : H)⟫_ℂ
        = ∑ j ∈ p.support, w ^ j * ⟪(evalKerPoly T w p : H), (p j : H)⟫_ℂ := hsum_j
      _ = ∑ j ∈ p.support, ⟪(evalKerPoly T w p : H), w ^ j • (p j : H)⟫_ℂ :=
          Finset.sum_congr rfl fun j _ ↦ (inner_smul_right _ _ _).symm
      _ = ⟪(evalKerPoly T w p : H), ∑ j ∈ p.support, w ^ j • (p j : H)⟫_ℂ :=
          (inner_sum _ _ _).symm
      _ = ⟪(evalKerPoly T w p : H), (evalKerPoly T w p : H)⟫_ℂ := by rw [← heval]
  have hnorm_sq : ‖evalKerPoly T w p‖ ^ 2 ≤ C * ‖evalKerPoly T w p‖ * ‖evalOpKerPoly T p‖ := by
    have hre : ‖evalKerPoly T w p‖ ^ 2 =
        Complex.re ⟪F N (evalKerPoly T w p), evalOpKerPoly T p⟫_ℂ := by
      rw [hinner, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hre]
    calc Complex.re ⟪F N (evalKerPoly T w p), evalOpKerPoly T p⟫_ℂ
          ≤ ‖⟪F N (evalKerPoly T w p), evalOpKerPoly T p⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖F N (evalKerPoly T w p)‖ * ‖evalOpKerPoly T p‖ := norm_inner_le_norm _ _
      _ ≤ (C * ‖evalKerPoly T w p‖) * ‖evalOpKerPoly T p‖ := by
          gcongr
          exact ((F N).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC N) (norm_nonneg _))
  by_cases hp0 : ‖evalKerPoly T w p‖ = 0
  · rw [hp0]; positivity
  · have hp_pos : 0 < ‖evalKerPoly T w p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
    rw [sq] at hnorm_sq; have hle : ‖evalKerPoly T w p‖ ≤ C * ‖evalOpKerPoly T p‖ := by nlinarith
    calc ‖evalKerPoly T w p‖ ≤ C * ‖evalOpKerPoly T p‖ := hle
      _ ≤ (C + 1) * ‖evalOpKerPoly T p‖ := by gcongr; linarith

end AnalyticCauchyDualWsp

section Lp2AndSpectralHelpers

@[simp] lemma lp_coe_add {ι : Type*} (f g : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (f + g) i = f i + g i := rfl

@[simp] lemma lp_coe_sub {ι : Type*} (f g : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (f - g) i = f i - g i := rfl

@[simp] lemma lp_coe_smul {ι : Type*} (c : ℂ) (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (c • f) i = c * f i := rfl

/-- Construct a bounded linear operator on $\ell^2(\iota)$ from a coordinate map with a global
$\ell^2$ norm bound. -/
@[expose] noncomputable def mkLp2Op {ι : Type*} (F : (ι → ℂ) → (ι → ℂ))
    (hadd : ∀ f g i, F (f + g) i = F f i + F g i)
    (hsmul : ∀ (c : ℂ) f i, F (c • f) i = c * F f i) {C : ℝ}
    (hmem : ∀ f : lp (fun _ : ι ↦ ℂ) 2, Memℓp (F f) 2)
    (hnorm : ∀ f : lp (fun _ : ι ↦ ℂ) 2, ‖(⟨F f, hmem f⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ C * ‖f‖) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨F f, hmem f⟩
      map_add' := fun f g ↦ lp.ext (funext fun i ↦ hadd f g i)
      map_smul' := fun c f ↦ lp.ext (funext fun i ↦ hsmul c f i) } C hnorm

@[simp] lemma mkLp2Op_apply {ι : Type*} (F : (ι → ℂ) → (ι → ℂ))
    (hadd : ∀ f g i, F (f + g) i = F f i + F g i)
    (hsmul : ∀ (c : ℂ) f i, F (c • f) i = c * F f i) {C : ℝ}
    (hmem : ∀ f : lp (fun _ : ι ↦ ℂ) 2, Memℓp (F f) 2)
    (hnorm : ∀ f : lp (fun _ : ι ↦ ℂ) 2, ‖(⟨F f, hmem f⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ C * ‖f‖)
    (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : mkLp2Op F hadd hsmul hmem hnorm f i = F f i := rfl

lemma lp2_norm_sq_eq_tsum {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

lemma lp2_summable_norm_sq {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun i ↦ ‖f i‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

lemma memℓp2_of_summable_norm_sq {ι : Type*} {g : ι → ℂ}
    (hg : Summable (fun i ↦ ‖g i‖ ^ 2)) : Memℓp g 2 := by refine memℓp_gen ?_; simpa using hg

lemma lp2_norm_le_of_tsum_sq_le {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) {B : ℝ}
    (hB : 0 ≤ B) (hsq : ∑' i, ‖f i‖ ^ 2 ≤ B ^ 2) : ‖f‖ ≤ B := by
  rw [← lp2_norm_sq_eq_tsum] at hsq; nlinarith [norm_nonneg f]

lemma lp2_adjoint_eq_of_inner {ι : Type*}
    (T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (h : ∀ f g : lp (fun _ : ι ↦ ℂ) 2, ⟪S f, g⟫_ℂ = ⟪f, T g⟫_ℂ) : T.adjoint = S :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ by rw [adjoint_inner_left, h f g]

/-- Bounded diagonal multiplication operator on $\ell^2(\iota)$. -/
noncomputable def mkDiagLp2Op {ι : Type*} (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  mkLp2Op (fun f i ↦ d i * f i) (fun f g i ↦ by simp [mul_add])
    (fun c f i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun f ↦ memℓp2_of_summable_norm_sq <|
      ((lp2_summable_norm_sq f).mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ by
        rw [norm_mul, mul_pow]; have := hd i; gcongr)
    (fun f ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) <| by
      rw [mul_pow, lp2_norm_sq_eq_tsum, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (((lp2_summable_norm_sq f).mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          fun i ↦ by rw [norm_mul, mul_pow]; have := hd i; gcongr)
        ((lp2_summable_norm_sq f).mul_left (C ^ 2))
      rw [norm_mul, mul_pow]; have := hd i; gcongr)

@[simp] theorem mkDiagLp2Op_apply {ι : Type*} (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    mkDiagLp2Op d C hC hd f i = d i * f i := by
  simp [mkDiagLp2Op]

/-- Left-invertibility and explicit Cauchy dual $T' = T (T^* T)^{-1}$ when $T^* T$ is diagonal
with bounded inverse. -/
lemma isLeftInvertible_and_cauchyDual_of_diag {ι : Type*}
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (d dInv : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hdC : ∀ i, ‖dInv i‖ ≤ C) (hdiag : ∀ f i, T.adjoint (T f) i = d i * f i)
    (hinv : ∀ i, dInv i * d i = 1) :
    IsLeftInvertible T ∧ cauchyDual T = T.comp (mkDiagLp2Op dInv C hC hdC) := by
  let D := mkDiagLp2Op dInv C hC hdC; have hleft : IsLeftInvertible T := by
    rw [isLeftInvertible_iff]; refine ⟨D.comp T.adjoint, ?_⟩
    rw [comp_assoc]; ext f i; simp only [D, mkDiagLp2Op, comp_apply, mkLp2Op_apply, id_apply]
    rw [hdiag, ← mul_assoc, hinv, one_mul]
  refine ⟨hleft, ?_⟩; rw [cauchyDual_def]; congr 1; change Ring.inverse (T.adjoint.comp T) = D
  have hmul : (T.adjoint.comp T) * D = 1 := by
    ext f i; rw [mul_apply_eq_comp, comp_apply]; change T.adjoint (T (D f)) i = f i
    rw [hdiag]; simp only [D, mkDiagLp2Op, mkLp2Op_apply]; rw [← mul_assoc, mul_comm (d i), hinv,
      one_mul]
  obtain ⟨u, hu⟩ := (isLeftInvertible_iff_isUnit_adjoint_comp_self T).mp hleft
  rw [← hu] at hmul ⊢; rw [Ring.inverse_unit]
  calc (u⁻¹ : (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)ˣ).val
        = ((u⁻¹ : _ˣ).val * (u : _)) * D := by rw [mul_assoc, hmul, mul_one]
    _ = D := by rw [Units.inv_mul, one_mul]

lemma tendsto_const_rpow_one_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  simpa [Function.comp_def, one_div] using
    ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

lemma tendsto_ofReal_const_rpow_mul {a r : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (a ^ (1 / (N : ℝ)) * r)) atTop (𝓝 (ENNReal.ofReal r)) := by
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  simpa using (tendsto_const_rpow_one_div_nat ha).mul_const r

lemma nnnorm_rpow_one_div_le_ofReal {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {B : ℝ} (N : ℕ) (h : ‖x‖ ^ (1 / (N : ℝ)) ≤ B) :
    (‖x‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

lemma real_pow_rpow_one_div {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

lemma ennreal_pow_rpow_one_div (x : ℝ≥0∞) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
    ENNReal.rpow_one]

lemma eball_ssubset_of_inv_lt {r1 r2 : ℝ≥0∞} (h : r1⁻¹ < r2⁻¹) :
    Metric.eball (0 : ℂ) r1⁻¹ ⊂ Metric.eball (0 : ℂ) r2⁻¹ := by
  refine ⟨Metric.eball_subset_eball h.le, fun hnot ↦ ?_⟩
  obtain ⟨r0, hr0_gt, hr0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  let z0 : ℂ := ((r0 : ℝ) : ℂ)
  have hz0_en : edist z0 0 = r0 := by
    rw [edist_dist, dist_zero_right]
    simp only [z0, Complex.norm_real, Real.norm_of_nonneg r0.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hz0_mem := hnot (by rw [Metric.mem_eball, hz0_en]; exact hr0_lt)
  rw [Metric.mem_eball, hz0_en] at hz0_mem
  exact absurd hz0_mem (not_lt.mpr hr0_gt.le)

lemma localSpectralRadius_smul_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (c : ℂ) (x : H) {B : ℝ} (hB : 0 ≤ B)
    (hT : localSpectralRadius T x ≤ ENNReal.ofReal B) :
    localSpectralRadius T (c • x) ≤ ENNReal.ofReal B := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  rw [localSpectralRadius_def] at hT ⊢; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := min 1 ((ε : ℝ) / (B + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hε) (by linarith))
  have hev1 : ∀ᶠ n : ℕ in atTop, ‖c‖ ^ (1 / (n : ℝ)) < 1 + δ :=
    (tendsto_const_rpow_one_div_nat hc_pos).eventually (gt_mem_nhds (by linarith))
  have hlt_bd : ENNReal.ofReal B < ENNReal.ofReal (B + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hev2 := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hT hlt_bd)
  have hlimsup_le : Filter.limsup
      (fun n : ℕ ↦ (‖(T ^ n) (c • x)‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤
      ENNReal.ofReal ((1 + δ) * (B + δ)) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev1, hev2, eventually_ne_atTop 0] with N hN1 hN2 _
    have h1 : (‖c‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) ≤ ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos hc_pos]
      exact ENNReal.ofReal_le_ofReal hN1.le
    calc (‖(T ^ N) (c • x)‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ))
          = (‖c‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) * (‖(T ^ N) x‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) := by
              rw [map_smul, nnNorm_smul, ENNReal.coe_mul,
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (B + δ) := mul_le_mul' h1 hN2.le
        _ = ENNReal.ofReal ((1 + δ) * (B + δ)) := (ENNReal.ofReal_mul (by linarith)).symm
  have hmul_le : δ * (B + 2) ≤ (ε : ℝ) := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  calc Filter.limsup (fun n : ℕ ↦ (‖(T ^ n) (c • x)‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
        ≤ ENNReal.ofReal ((1 + δ) * (B + δ)) := hlimsup_le
    _ ≤ ENNReal.ofReal (B + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [NNReal.coe_nonneg ε])
    _ = ENNReal.ofReal B + ε := by
        rw [ENNReal.ofReal_add hB (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

lemma prod_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc a c, f j =
      (∏ j ∈ Finset.Icc a b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) := by
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega)]

lemma Icc_insert_succ {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

lemma Icc_insert_left {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

end Lp2AndSpectralHelpers

end Papers.arxiv_2109_10846
