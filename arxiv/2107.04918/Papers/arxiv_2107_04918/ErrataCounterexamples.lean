module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import Papers.arxiv_2107_04918.ConvergenceCorollaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Errata Counterexamples

Provides compiling Lean 4 counterexamples and positive-probability proof-gap witnesses on genuine
carriers satisfying every standing assumption for four mathematical discrepancies in Burke and Lin
(`arXiv:2107.04918v1`):

1. `erratum_lemma4_stepFun_not_locallyLsc` (`lem:pointed`, Section 2.1, lines 826–832):
   under Definition 1 (`IsDirectionallyLipschitzAt`), `f(x) = if x ≤ 0 then 1 else -1` is finite
   and directionally Lipschitz at `0` (with `u = 1`, `ε = 1/2`, `M = 0`), yet fails to be locally
   lower semicontinuous at `0`.
2. `erratum1_cantor_frechet_not_in_gradHull` (`lem:grad and rsg`, Section 2.4, lines 1039–1049):
   for the Cantor function `f = TauCeti.cantorFunction` and `Q = B_1(0) \ cantorSet`, `f` is
   continuous on `B_1(0)`, `Q` is open and of full Lebesgue measure in `B_1(0)`, and `f` is `C^∞` on
   `Q` with `∇f ≡ 0` on `Q` (so `G_1(0) = {0}`), yet `1/2 ∈ ∂̂ f(0)`.
3. `erratum2_large_eps_no_armijo_step` (`lem:stepsize`, Section 3.1, lines 1448–1471): for
   `f(x) = x ^ 2` at `x̄ = 1` with `ε = 2` (violating `ε ≤ η`), all standing assumptions `ℋ` and
   all three regularity conditions in `(11)` hold, yet for every `δ > 0` and `τ ∈ (0, ε / 3)`
   there is a nonempty open `Vbar ⊆ ⋂_{x ∈ B_τ(1)} V_ε(1, x, δ)` whose samples yield `d = +1` and
   no Armijo descent step at `x = 1`.
4. `erratum3_pos_tol_nubar_below_nuOpt` (`cor:convergence1` (c), Section 3.1, lines 1670–1716): for
   `f(x) = x ^ 2 / 8` (`C^∞`, locally Lipschitz, directionally Lipschitz, and `IsACOnSegmentsOn`)
   with `ε_{opt} = 1`, `ν_{opt} = 1/5`, `ε_0 = 4`, `ν_0 = 1/4`, `θ_ε = 1/2`, `θ_ν = 6/7`, `m = 2`,
   there is an adapted GS run `IsAdaptedGSRun R` that drops `ν_2 = 9/49 < 1/5 = ν_{opt}` (while
   `ε_0, ε_1 > ε_{opt}`) on an event of strictly positive `gsProductMeasure` probability,
   refuting the proof claim at `main.tex:1713–1716` that step `(iv)` keeps `ν_k > ν_{opt}`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

section ErrataAndNonVacuity

private lemma innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ContDiff ℝ 1 f) (x : H) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = {gradient f x} := by
  have hstrict : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
    have h1 :=
      hf.contDiffAt.hasStrictFDerivAt (hf.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
    have hgrad : fderiv ℝ f x = innerSL ℝ (gradient f x) := by
      ext v
      rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hgrad] at h1
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf.locallyLipschitz x
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
    hstrict.clarkeGradSubdiff_eq_singleton]

/-! ### Erratum 1: `lem:grad and rsg` (`main.tex` lines 1039–1049) -/

private lemma tail_geom_tsum {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc0 : 0 ≤ c) (m : ℕ) :
    (∑' i : ℕ, if m ≤ i then c * r ^ (i + 1) else 0) = c * r ^ (m + 1) * (1 - r)⁻¹ := by
  have hgeom : Summable (fun i : ℕ ↦ c * r ^ (i + 1)) := by
    have h1 := (summable_geometric_of_lt_one hr0 hr1).mul_left (c * r)
    convert h1 using 1
    funext i; rw [pow_succ']; ring
  have hsum : Summable (fun i : ℕ ↦ if m ≤ i then c * r ^ (i + 1) else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by
        split_ifs
        · exact le_rfl
        · positivity) hgeom
  rw [← hsum.sum_add_tsum_nat_add m]
  have hzero : ∑ i ∈ Finset.range m, (if m ≤ i then c * r ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      ite_eq_right (fun h ↦ absurd h (not_le.2 (Finset.mem_range.1 hi)))
  rw [hzero, zero_add]
  have hshift : (fun k : ℕ ↦ if m ≤ k + m then c * r ^ (k + m + 1) else 0) =
      fun k : ℕ ↦ (c * r ^ (m + 1)) * r ^ k := by
    funext k
    simp only [Nat.le_add_left, ↓reduceIte]
    have hexp : k + m + 1 = (m + 1) + k := by omega
    rw [hexp, pow_add]
    ring
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma half_mul_le_cantorFunction_of_lt_one {z : ℝ} (hz : z < 1) :
    (1 / 2 : ℝ) * z ≤ TauCeti.cantorFunction z := by
  by_cases hz0 : z ≤ 0
  · rw [TauCeti.cantorFunction_of_nonpos hz0]
    linarith
  push Not at hz0
  have hex : ∃ n : ℕ, 1 / (3 : ℝ) ^ (n + 1) ≤ z := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 3 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hz0)).exists
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    linarith
  classical
  let n : ℕ := Nat.find hex
  have hn_le : 1 / (3 : ℝ) ^ (n + 1) ≤ z := Nat.find_spec hex
  have hz_lt : z < 1 / (3 : ℝ) ^ n := by
    cases hn_eq : n with
    | zero => simp; linarith
    | succ m =>
      by_contra hnot
      push Not at hnot
      have hlt : m < n := by omega
      exact Nat.find_min hex hlt hnot
  let sn : ℕ → Bool := fun i ↦ decide (n + 1 ≤ i)
  have hsn_t : (cantorSetEquivNatToBool.symm sn : ℝ) = 1 / (3 : ℝ) ^ (n + 1) := by
    change Real.ofDigits (fun i ↦ cond (sn i) (2 : Fin 3) 0) = 1 / (3 : ℝ) ^ (n + 1)
    rw [Real.ofDigits]
    have hfun : (fun i : ℕ ↦ Real.ofDigitsTerm (fun j ↦ cond (sn j) (2 : Fin 3) 0) i) =
        fun i : ℕ ↦ if n + 1 ≤ i then (2 : ℝ) * (1 / 3 : ℝ) ^ (i + 1) else 0 := by
      funext i
      by_cases hi : n + 1 ≤ i
      · simp [sn, hi, Real.ofDigitsTerm, div_eq_mul_inv, show n < i by omega]
      · simp [sn, hi, Real.ofDigitsTerm]
        omega
    rw [hfun, tail_geom_tsum (by norm_num) (by norm_num) (by norm_num), one_div_pow]
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (n + 2) := by positivity
    rw [pow_succ']
    field_simp [hpos3.ne']
    ring
  have hsn_d : Real.ofDigits (fun i ↦ cond (sn i) (1 : Fin 2) 0) = 1 / (2 : ℝ) ^ (n + 1) := by
    rw [Real.ofDigits]
    have hfun : (fun i : ℕ ↦ Real.ofDigitsTerm (fun j ↦ cond (sn j) (1 : Fin 2) 0) i) =
        fun i : ℕ ↦ if n + 1 ≤ i then (1 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) else 0 := by
      funext i
      by_cases hi : n + 1 ≤ i
      · simp [sn, hi, Real.ofDigitsTerm, div_eq_mul_inv, show n < i by omega]
      · simp [sn, hi, Real.ofDigitsTerm]
        omega
    rw [hfun, tail_geom_tsum (by norm_num) (by norm_num) (by norm_num), one_div_pow]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    rw [pow_succ']
    field_simp [hpos2.ne']
    ring
  have hcf_ge : 1 / (2 : ℝ) ^ (n + 1) ≤ TauCeti.cantorFunction z := by
    have := TauCeti.monotone_cantorFunction hn_le
    rwa [← hsn_t, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm, hsn_d] at this
  have h23_nat : (2 : ℕ) ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h23R : ((2 : ℝ) ^ n) ≤ (3 : ℝ) ^ n := by exact_mod_cast h23_nat
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hmul_le : (1 / 2 : ℝ) * z ≤ (1 / 2 : ℝ) * (1 / (3 : ℝ) ^ n) := by linarith
  have hid : (1 / 2 : ℝ) * (1 / (3 : ℝ) ^ n) = 1 / (2 * (3 : ℝ) ^ n) := by ring
  have hdiv : 1 / (2 * (3 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- **Counterexample to Lemma `lem:grad and rsg` (`main.tex` lines 1039–1049)**:
For `f = TauCeti.cantorFunction` and `Q = B_1(0) \ cantorSet`, `f` is continuous on `B_1(0)`,
`Q` is open and of full Lebesgue measure in `B_1(0)`, and `f` is `C^∞` on `Q` with `∇f ≡ 0` on
`Q` (so `G_1(0) = {0}`), yet `1/2 ∈ ∂̂ f(0)`. -/
theorem erratum1_cantor_frechet_not_in_gradHull :
    ContinuousOn TauCeti.cantorFunction (Metric.ball 0 1) ∧
    IsOpen (Metric.ball (0 : ℝ) 1 \ cantorSet) ∧
    volume (Metric.ball (0 : ℝ) 1 \ (Metric.ball (0 : ℝ) 1 \ cantorSet)) = 0 ∧
    ContDiffOn ℝ 1 TauCeti.cantorFunction (Metric.ball (0 : ℝ) 1 \ cantorSet) ∧
    (1 / 2 : ℝ) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun z : ℝ ↦ (TauCeti.cantorFunction z : EReal)) 0 ∧
    (1 / 2 : ℝ) ∉ gradHull TauCeti.cantorFunction (Metric.ball (0 : ℝ) 1 \ cantorSet) 1 0 := by
  refine ⟨TauCeti.continuous_cantorFunction.continuousOn,
    Metric.isOpen_ball.sdiff isClosed_cantorSet, ?_, ?_, ?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) TauCeti.volume_cantorSet
    exact by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
  · intro x hx
    have hconst : ContDiffAt ℝ 1 (fun _ : ℝ ↦ TauCeti.cantorFunction x) x := contDiffAt_const
    exact (hconst.congr_of_eventuallyEq
      (TauCeti.cantorFunction_eventuallyEq_of_notMem hx.2)).contDiffWithinAt
  · rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
    have hle := half_mul_le_cantorFunction_of_lt_one hz.2
    simp only [TauCeti.cantorFunction_zero, EReal.coe_zero, EReal.toReal_zero, sub_zero,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [EReal.coe_le_coe_iff]
    have hpos : 0 ≤ c * ‖z‖ := mul_nonneg hc.le (norm_nonneg z)
    linarith
  · have hsub : gradHull TauCeti.cantorFunction (Metric.ball 0 1 \ cantorSet) 1 0 ⊆
        ({0} : Set ℝ) := by
      rw [gradHull_def]
      refine isClosed_singleton.closure_subset_iff.2 (convexHull_min ?_ (convex_singleton (0 : ℝ)))
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_singleton_iff]
      exact (TauCeti.hasDerivAt_cantorFunction_of_notMem hx.2.2).hasGradientAt.gradient
    intro hmem
    have h0 := hsub hmem
    rw [mem_singleton_iff] at h0
    norm_num at h0

/-! ### Erratum 2: `lem:stepsize` (`main.tex` lines 1448–1471) -/

/-- **Counterexample to Lemma `lem:stepsize` (`main.tex` lines 1448–1471)**:
For `f(x) = x ^ 2` at `x̄ = 1` with `β = γ = 1/2`, `m = 2`, and `ε = 2`, all standing assumptions
`ℋ` and all three regularity conditions in `(11)` hold at `x̄ = 1`, yet for every `δ > 0` and
every `τ ∈ (0, ε / 3)` there exists a nonempty open set `Vbar ⊆ ⋂_{x ∈ B_τ(1)} V_ε(1, x, δ)`
such that at `x = 1 ∈ B_τ(1)`, for every `y ∈ Vbar` and every `j : ℕ`, the Armijo inequality
`f(x + γ^j d) < f(x) - β γ^j ‖g‖` fails. -/
theorem erratum2_large_eps_no_armijo_step :
    SatisfiesHypothesisH (fun x : ℝ ↦ x ^ 2) univ ∧
    IsACOnSegmentsOn (fun x : ℝ ↦ x ^ 2) univ ∧
    (0 : ℝ) ∉ VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1 ∧
    (VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1).Nonempty ∧
    (-projConvex (VariationalAnalysis.innerErealClarkeSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1) 0 ∈
      interior (polarSet (innerErealClarkeHorizonSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1))) ∧
    ∀ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) ((2 : ℝ) / 3), ∃ Vbar : Set (Fin 2 → ℝ),
      IsOpen Vbar ∧ Vbar.Nonempty ∧
      (∀ x ∈ Metric.ball (1 : ℝ) τ,
        Vbar ⊆ approxDescentSet (fun x : ℝ ↦ x ^ 2) univ 2 2 δ 1 x) ∧
      ∀ y ∈ Vbar, ∀ j : ℕ,
        (1 : ℝ) ^ 2 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j) *
            ‖projConvex (convexHull ℝ
              (range (fun i : Fin 2 ↦ gradient (fun x : ℝ ↦ x ^ 2) (y i)))) 0‖ ≤
          (1 + ((1 / 2 : ℝ) ^ j) • (-‖projConvex (convexHull ℝ
            (range (fun i : Fin 2 ↦ gradient (fun x : ℝ ↦ x ^ 2) (y i)))) 0‖⁻¹ •
            projConvex (convexHull ℝ
              (range (fun i : Fin 2 ↦ gradient (fun x : ℝ ↦ x ^ 2) (y i)))) 0)) ^ 2 := by
  have hf_diff : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x)
  have hf_grad : ∀ x : ℝ, gradient (fun z : ℝ ↦ z ^ 2) x = 2 * x := fun x ↦
    (hf_diff x).hasGradientAt.gradient
  have hf_cd : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ 2) := contDiff_id.pow 2
  have hf_lip : LocallyLipschitz (fun z : ℝ ↦ z ^ 2) := fun z ↦ hf_cd.locallyLipschitz z
  have hclarke1 :
      VariationalAnalysis.innerErealClarkeSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1 = {2} := by
    rw [innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff hf_cd 1, hf_grad]
    norm_num
  have hhor1 :
      innerErealClarkeHorizonSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1 = {0} := by
    rw [(horizonCone_innerErealClarkeSubdiff_eq ⟨2, hclarke1 ▸ mem_singleton 2⟩).symm, hclarke1]
    exact horizonCone_eq_singleton_zero_of_isBounded
      (singleton_nonempty 2) Bornology.isBounded_singleton
  refine ⟨⟨hf_cd.continuous, isOpen_univ, hf_cd.contDiffOn, by simp⟩,
    LocallyLipschitz.isACOnSegmentsOn hf_lip, ?_, ?_, ?_, ?_⟩
  · rw [hclarke1]; simp
  · rw [hclarke1]; exact singleton_nonempty 2
  · rw [hclarke1, hhor1]
    have hp : projConvex ({2} : Set ℝ) 0 = 2 :=
      projConvex_mem isClosed_singleton (convex_singleton 2) (singleton_nonempty 2) 0
    have hpol : polarSet ({0} : Set ℝ) = univ := by
      ext v; simp [mem_polarSet_iff]
    rw [hp, hpol, interior_univ]
    exact mem_univ _
  · intro δ hδ τ hτ
    let r : ℝ := min (1 / 4 : ℝ) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
    let Vbar : Set (Fin 2 → ℝ) := Set.pi univ (fun _ ↦ Ioo (-r) (-r / 2))
    refine ⟨Vbar, isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo),
      ⟨fun _ ↦ -3 * r / 4, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · intro x hx y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hrho_nonneg : 0 ≤ rhoEps (fun z : ℝ ↦ z ^ 2) univ 2 1 := Metric.infDist_nonneg
      refine ⟨fun i _ ↦ ⟨?_, mem_univ _⟩, ?_⟩
      · obtain ⟨hy1, hy2⟩ := hy i (mem_univ i)
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have hr_le : r ≤ 1 / 4 := min_le_left _ _
        refine ⟨by linarith [hτ.2], by linarith [hτ.2]⟩
      · have hmem_ch : gradient (fun z : ℝ ↦ z ^ 2) (y 0) ∈
            convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i))) :=
          subset_convexHull ℝ _ (mem_range_self 0)
        have hdist_le : Metric.infDist 0
            (convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)))) ≤
            dist 0 (gradient (fun z : ℝ ↦ z ^ 2) (y 0)) :=
          Metric.infDist_le_dist_of_mem hmem_ch
        obtain ⟨hy01, hy02⟩ := hy 0 (mem_univ 0)
        rw [hf_grad, dist_zero_left, Real.norm_eq_abs, abs_of_neg (by linarith)] at hdist_le
        have hr_le_d : r ≤ δ / 2 := min_le_right _ _
        linarith
    · intro y hy
      set K : Set ℝ := convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)))
      have hKne : K.Nonempty := ⟨gradient (fun z : ℝ ↦ z ^ 2) (y 0),
        subset_convexHull ℝ _ (mem_range_self 0)⟩
      have hKcl : IsClosed K := ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hKconv : Convex ℝ K := convex_convexHull ℝ _
      have hg_mem : projConvex K 0 ∈ K := projConvex_mem hKcl hKconv hKne 0
      have hK_neg : ∀ v ∈ K, v < 0 := by
        have hsub : range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)) ⊆ Iio 0 := by
          rintro _ ⟨i, rfl⟩
          dsimp only
          rw [hf_grad, mem_Iio]
          have := (hy i (mem_univ i)).2
          linarith
        exact convexHull_min hsub (convex_Iio (0 : ℝ))
      have hg_neg : projConvex K 0 < 0 := hK_neg _ hg_mem
      have hg_norm : ‖projConvex K 0‖ = -projConvex K 0 := Real.norm_of_nonpos hg_neg.le
      have hdir : -‖projConvex K 0‖⁻¹ • projConvex K 0 = (1 : ℝ) := by
        rw [smul_eq_mul, hg_norm]
        have hne : projConvex K 0 ≠ 0 := hg_neg.ne
        field_simp [hne]
      intro j
      rw [hdir, smul_eq_mul, mul_one]
      have ht_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      have hge1 : (1 : ℝ) ≤ (1 + (1 / 2) ^ j) ^ 2 := by nlinarith
      have hpos : 0 ≤ 1 / 2 * (1 / 2 : ℝ) ^ j * ‖projConvex K 0‖ := by positivity
      linarith

/-! ### Lemma 4 (`lem:pointed`, `main.tex` lines 826–832): Local Lower Semicontinuity Hypothesis -/

/-- **Counterexample to Lemma 4 (`main.tex` lines 826–832) without local lower semicontinuity**:
Under Definition 1 (`IsDirectionallyLipschitzAt`), `f(x) = if x ≤ 0 then 1 else -1` is finite at
`0` and directionally Lipschitz at `0` (with `u = 1`, `ε = 1/2`, `M = 0`), yet fails to be locally
lower semicontinuous at `0`. Hence `isDirectionallyLipschitzAt_iff_isPointedCone` keeps
`IsLocallyLowerSemicontinuousAt` as an explicit hypothesis rather than asserting it on the RHS. -/
theorem erratum_lemma4_stepFun_not_locallyLsc :
    ((fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) 0 ≠ ⊥) ∧
    ((fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) 0 ≠ ⊤) ∧
    IsDirectionallyLipschitzAt (fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) 0 ∧
    ¬ VariationalAnalysis.IsLocallyLowerSemicontinuousAt
        (fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_, ?_⟩
  · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, 1 / 2, 0, norm_one, by norm_num, ?_⟩
    intro v z t _ _ _ _ hdiff _
    have h0 : ((fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) 0).toReal = 1 := by
      simp
    have hz_le : z ≤ 0 := by
      by_contra hgt
      have hfz :
          ((fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) z).toReal = -1 := by
        simp [hgt]
      rw [hfz, h0] at hdiff
      norm_num at hdiff
    have hfz :
        ((fun z : ℝ ↦ ((if z ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal)) z).toReal = 1 := by
      simp [hz_le]
    rw [hfz, mul_zero, add_zero, EReal.coe_le_coe_iff]
    split_ifs <;> norm_num
  · intro hlsc
    rcases (VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.1 hlsc).2.2 with ⟨ε, hε, hcl⟩
    have hS : IsClosed {v : ℝ | ‖v - 0‖ ≤ ε ∧
        ((if v ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)} :=
      hcl 0 (by simp; linarith)
    let r : ℝ := min ε 1
    have hr_pos : 0 < r := lt_min hε zero_lt_one
    have htend : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hmem : ∀ n : ℕ, r / ((n : ℝ) + 2) ∈
        {v : ℝ | ‖v - 0‖ ≤ ε ∧
          ((if v ≤ 0 then (1 : ℝ) else -1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)} := by
      intro n
      have hv_pos : 0 < r / ((n : ℝ) + 2) := div_pos hr_pos (by positivity)
      have hv_le_r : r / ((n : ℝ) + 2) ≤ r := div_le_self hr_pos.le (by linarith)
      refine ⟨?_, ?_⟩
      · rw [sub_zero, Real.norm_of_nonneg hv_pos.le]
        exact hv_le_r.trans (min_le_left ε 1)
      · have hnot : ¬ (r / ((n : ℝ) + 2) ≤ 0) := not_le.2 hv_pos
        simp [hnot]
    have h0_mem := hS.mem_of_tendsto htend (Eventually.of_forall hmem)
    simp at h0_mem
    norm_num at h0_mem

/-! ### Erratum 3: `cor:convergence1` (c) (`main.tex` lines 1670–1716) -/

private noncomputable def quadEighth (x : ℝ) : ℝ := x ^ 2 / 8

private lemma quadEighth_contDiff : ContDiff ℝ 1 quadEighth :=
  ((contDiff_id (𝕜 := ℝ)).pow 2).div_const 8

private lemma quadEighth_hasDerivAt (x : ℝ) : HasDerivAt quadEighth (x / 4) x := by
  change HasDerivAt (fun z : ℝ ↦ z ^ 2 / 8) (x / 4) x
  convert (hasDerivAt_pow 2 x).div_const 8 using 1
  ring

private lemma quadEighth_gradient (x : ℝ) : gradient quadEighth x = x / 4 := by
  rw [(quadEighth_hasDerivAt x).hasGradientAt.gradient]
  simp

private lemma quadEighth_hypothesisH : SatisfiesHypothesisH quadEighth univ where
  continuous_f := quadEighth_contDiff.continuous
  isOpen_D := isOpen_univ
  contDiffOn_D := quadEighth_contDiff.contDiffOn
  ae_mem_D := by simp

private lemma quadEighth_isDirectionallyLipschitz :
    IsDirectionallyLipschitz (fun z : ℝ ↦ (quadEighth z : EReal)) := by
  intro x
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, 1, (|x| + 2) / 2, norm_one, zero_lt_one, ?_⟩
  intro v z t hv hz _ _ _ ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv hz
  obtain ⟨ht0, ht1⟩ := ht
  have hv_abs : |v| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hz_abs : |z| ≤ |x| + 1 := abs_le.2
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have htv_abs : |2 * z + t * v| ≤ 2 * |x| + 4 := by
    calc |2 * z + t * v| ≤ |2 * z| + |t * v| := abs_add_le _ _
      _ = 2 * |z| + t * |v| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht0]
      _ ≤ 2 * (|x| + 1) + 1 * 2 := by nlinarith
      _ = 2 * |x| + 4 := by ring
  have hprod : |v * (2 * z + t * v)| ≤ 4 * (|x| + 2) := by
    rw [abs_mul]
    calc |v| * |2 * z + t * v| ≤ 2 * (2 * |x| + 4) :=
          mul_le_mul hv_abs htv_abs (abs_nonneg _) (by norm_num)
      _ = 4 * (|x| + 2) := by ring
  have hquot : v * (2 * z + t * v) / 8 ≤ (|x| + 2) / 2 := by
    have hle := le_trans (le_abs_self (v * (2 * z + t * v))) hprod
    linarith
  have hdiff : quadEighth (z + t • v) =
      quadEighth z + t * (v * (2 * z + t * v) / 8) := by
    dsimp [quadEighth]
    change (z + t * v) ^ 2 / 8 = z ^ 2 / 8 + t * (v * (2 * z + t * v) / 8)
    ring
  dsimp only
  rw [EReal.toReal_coe, hdiff, EReal.coe_le_coe_iff]
  nlinarith

private noncomputable def quadParams : GSParams ℝ where
  epsOpt := 1
  nuOpt := 1 / 5
  eps0 := 4
  nu0 := 1 / 4
  m := 2
  beta := 1 / 2
  gamma := 1 / 2
  thetaEps := 1 / 2
  thetaNu := 6 / 7
  hm := by simp
  hepsOpt := by norm_num
  hnuOpt := by norm_num
  heps0 := by norm_num
  heps0_pos := by norm_num
  hnu0 := by norm_num
  hbeta := ⟨by norm_num, by norm_num⟩
  hgamma := ⟨by norm_num, by norm_num⟩
  hthetaEps := ⟨by norm_num, by norm_num⟩
  hthetaNu := ⟨by norm_num, by norm_num⟩

private noncomputable def quadG (x eps : ℝ) (u : StepSample ℝ 2) : ℝ :=
  let s0 := x / 4
  let s1 := (x + eps * (u 0).1) / 4
  let s2 := (x + eps * (u 1).1) / 4
  max (min s0 (min s1 s2)) (min (max s0 (max s1 s2)) 0)

private lemma measurable_quadG :
    Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ quadG p.1.1 p.1.2 p.2) := by
  have hx : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have heps : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hu0 : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ (p.2 0).1) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
  have hu1 : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ (p.2 1).1) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply 1).comp measurable_snd)
  have hs0 : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.1 / 4) := hx.div_const 4
  have hs1 : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦
      (p.1.1 + p.1.2 * (p.2 0).1) / 4) := (hx.add (heps.mul hu0)).div_const 4
  have hs2 : Measurable (fun p : (ℝ × ℝ) × StepSample ℝ 2 ↦
      (p.1.1 + p.1.2 * (p.2 1).1) / 4) := (hx.add (heps.mul hu1)).div_const 4
  exact (hs0.min (hs1.min hs2)).max ((hs0.max (hs1.max hs2)).min measurable_const)

private lemma quadG_eq_projConvex (x eps : ℝ) (u : StepSample ℝ 2) :
    quadG x eps u = projConvex (convexHull ℝ (insert (gradient quadEighth x)
      (range (fun i : Fin 2 ↦ gradient quadEighth (x + eps • (u i).1))))) 0 := by
  let s0 := x / 4
  let s1 := (x + eps * (u 0).1) / 4
  let s2 := (x + eps * (u 1).1) / 4
  let l := min s0 (min s1 s2)
  let r := max s0 (max s1 s2)
  let S : Set ℝ := insert (gradient quadEighth x)
    (range (fun i : Fin 2 ↦ gradient quadEighth (x + eps • (u i).1)))
  have hs0_mem : s0 ∈ S := Or.inl (quadEighth_gradient x).symm
  have hs1_mem : s1 ∈ S := by
    refine Or.inr ⟨0, ?_⟩
    dsimp only
    rw [quadEighth_gradient, smul_eq_mul]
  have hs2_mem : s2 ∈ S := by
    refine Or.inr ⟨1, ?_⟩
    dsimp only
    rw [quadEighth_gradient, smul_eq_mul]
  have hl_mem : l ∈ convexHull ℝ S := by
    dsimp only [l]
    rcases min_choice s0 (min s1 s2) with h | h
    · rw [h]; exact subset_convexHull ℝ S hs0_mem
    · rcases min_choice s1 s2 with h' | h'
      · rw [h, h']; exact subset_convexHull ℝ S hs1_mem
      · rw [h, h']; exact subset_convexHull ℝ S hs2_mem
  have hr_mem : r ∈ convexHull ℝ S := by
    dsimp only [r]
    rcases max_choice s0 (max s1 s2) with h | h
    · rw [h]; exact subset_convexHull ℝ S hs0_mem
    · rcases max_choice s1 s2 with h' | h'
      · rw [h, h']; exact subset_convexHull ℝ S hs1_mem
      · rw [h, h']; exact subset_convexHull ℝ S hs2_mem
  have hS_sub : S ⊆ Icc l r := by
    rintro w (rfl | ⟨i, rfl⟩)
    · rw [quadEighth_gradient]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · dsimp only
      rw [quadEighth_gradient, smul_eq_mul]
      fin_cases i
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left _ _).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
  have hK_sub : convexHull ℝ S ⊆ Icc l r := convexHull_min hS_sub (convex_Icc l r)
  have hlr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  have hg_mem_Icc : quadG x eps u ∈ Icc l r := by
    change max l (min r 0) ∈ Icc l r
    exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
  have hg_mem_K : quadG x eps u ∈ convexHull ℝ S := by
    obtain ⟨hl_g, hg_r⟩ := hg_mem_Icc
    rcases eq_or_lt_of_le hlr with h_eq | h_lt
    · have : quadG x eps u = l := le_antisymm (hg_r.trans h_eq.symm.le) hl_g
      rwa [this]
    · have hpos : 0 < r - l := sub_pos.2 h_lt
      let a := (r - quadG x eps u) / (r - l)
      let b := (quadG x eps u - l) / (r - l)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hg_r) hpos.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hl_g) hpos.le
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hpos.ne']; ring
      have heq : a • l + b • r = quadG x eps u := by
        simp only [a, b, smul_eq_mul]
        field_simp [hpos.ne']
        ring
      rw [← heq]
      exact (convex_convexHull ℝ S) hl_mem hr_mem ha hb hab
  have hfin : S.Finite := (Set.finite_range _).insert _
  have hcl : IsClosed (convexHull ℝ S) := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hKne : (convexHull ℝ S).Nonempty := ⟨l, hl_mem⟩
  refine eq_projConvex_of_norm_le_infDist hcl hconv hg_mem_K ?_
  refine (Metric.le_infDist hKne).2 fun w hw ↦ ?_
  obtain ⟨hl_w, hw_r⟩ := hK_sub hw
  rw [dist_zero_left, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm_eq : quadG x eps u = max l (min r 0) := rfl
  rw [hm_eq]
  rcases le_or_gt r 0 with hr0 | hr0
  · have hm : max l (min r 0) = r := by rw [min_eq_left hr0, max_eq_right hlr]
    rw [hm, abs_of_nonpos hr0, abs_of_nonpos (hw_r.trans hr0)]
    linarith
  · rw [min_eq_right hr0.le]
    rcases le_or_gt l 0 with hl0 | hl0
    · rw [max_eq_right hl0, abs_zero]
      exact abs_nonneg w
    · rw [max_eq_left hl0.le, abs_of_pos hl0, abs_of_pos (hl0.trans_le hl_w)]
      exact hl_w

private lemma quadG_bounds_of_ne_zero {x eps : ℝ} {u : StepSample ℝ 2}
    (hg : quadG x eps u ≠ 0) :
    |quadG x eps u| ≤ |x| / 4 ∧
    (0 < quadG x eps u → 0 < x) ∧
    (quadG x eps u < 0 → x < 0) ∧
    (0 < 2 * |x| - 4 * |quadG x eps u|) := by
  let s0 := x / 4
  let s1 := (x + eps * (u 0).1) / 4
  let s2 := (x + eps * (u 1).1) / 4
  let l := min s0 (min s1 s2)
  let r := max s0 (max s1 s2)
  have hl_le : l ≤ x / 4 := min_le_left _ _
  have hle_r : x / 4 ≤ r := le_max_left _ _
  have hlr : l ≤ r := hl_le.trans hle_r
  have hg_cases : (0 < quadG x eps u ∧ quadG x eps u ≤ x / 4) ∨
      (x / 4 ≤ quadG x eps u ∧ quadG x eps u < 0) := by
    have hm_eq : quadG x eps u = max l (min r 0) := rfl
    rw [hm_eq] at hg ⊢
    rcases le_or_gt r 0 with hr0 | hr0
    · have hmin : min r 0 = r := min_eq_left hr0
      have hmax : max l (min r 0) = r := by rw [hmin, max_eq_right hlr]
      rw [hmax] at hg ⊢
      exact Or.inr ⟨hle_r, lt_of_le_of_ne hr0 hg⟩
    · rw [min_eq_right hr0.le] at hg ⊢
      rcases le_or_gt l 0 with hl0 | hl0
      · rw [max_eq_right hl0] at hg
        exact absurd rfl hg
      · rw [max_eq_left hl0.le]
        exact Or.inl ⟨hl0, hl_le⟩
  rcases hg_cases with ⟨hg_pos, hg_le⟩ | ⟨hg_ge, hg_neg⟩
  · have hx_pos : 0 < x := by linarith
    have habs_g : |quadG x eps u| = quadG x eps u := abs_of_pos hg_pos
    have habs_x : |x| = x := abs_of_pos hx_pos
    refine ⟨by rw [habs_g, habs_x]; exact hg_le, fun _ ↦ hx_pos,
      fun hneg ↦ absurd hneg (not_lt.2 hg_pos.le), ?_⟩
    rw [habs_g, habs_x]; linarith
  · have hx_neg : x < 0 := by linarith
    have habs_g : |quadG x eps u| = -quadG x eps u := abs_of_neg hg_neg
    have habs_x : |x| = -x := abs_of_neg hx_neg
    refine ⟨by rw [habs_g, habs_x]; linarith,
      fun hpos ↦ absurd hpos (not_lt.2 hg_neg.le), fun _ ↦ hx_neg, ?_⟩
    rw [habs_g, habs_x]; linarith

private lemma exists_half_pow_lt {a : ℝ} (ha : 0 < a) : ∃ j : ℕ, (1 / 2 : ℝ) ^ j < a :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds ha)).exists

private noncomputable def quadJ (x g : ℝ) : ℕ := by
  classical
  exact if h : 0 < 2 * |x| - 4 * |g| then Nat.find (exists_half_pow_lt h) else 0

private lemma quadJ_eq_iff (x g : ℝ) (j : ℕ) :
    quadJ x g = j ↔
      (j = 0 ∧ ¬ (0 < 2 * |x| - 4 * |g|)) ∨
        (0 < 2 * |x| - 4 * |g| ∧ (1 / 2 : ℝ) ^ j < 2 * |x| - 4 * |g| ∧
          ∀ j' < j, 2 * |x| - 4 * |g| ≤ (1 / 2 : ℝ) ^ j') := by
  classical
  by_cases h : 0 < 2 * |x| - 4 * |g|
  · have hd : quadJ x g = Nat.find (exists_half_pow_lt h) := by simp [quadJ, h]
    rw [hd, Nat.find_eq_iff]
    simp only [h, not_true_eq_false, and_false, false_or, true_and, not_lt]
  · have hd : quadJ x g = 0 := by simp [quadJ, h]
    simp only [hd, h, not_false_eq_true, and_true, false_and, or_false, eq_comm]

private lemma measurable_quadJ : Measurable (fun p : ℝ × ℝ ↦ quadJ p.1 p.2) := by
  intro s _
  have hpre : (fun p : ℝ × ℝ ↦ quadJ p.1 p.2) ⁻¹' s =
      ⋃ j ∈ s, {p : ℝ × ℝ | quadJ p.1 p.2 = j} := by
    ext p; simp
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun j _ ↦ ?_
  have hh : Measurable (fun p : ℝ × ℝ ↦ 2 * |p.1| - 4 * |p.2|) :=
    ((continuous_abs.comp continuous_fst).const_mul 2 |>.sub
      ((continuous_abs.comp continuous_snd).const_mul 4)).measurable
  have hset : {p : ℝ × ℝ | quadJ p.1 p.2 = j} =
      ({p : ℝ × ℝ | j = 0} ∩ {p : ℝ × ℝ | 2 * |p.1| - 4 * |p.2| ≤ 0}) ∪
      (({p : ℝ × ℝ | 0 < 2 * |p.1| - 4 * |p.2|} ∩
        {p : ℝ × ℝ | (1 / 2 : ℝ) ^ j < 2 * |p.1| - 4 * |p.2|}) ∩
        ⋂ j' ∈ Finset.range j,
          {p : ℝ × ℝ | 2 * |p.1| - 4 * |p.2| ≤ (1 / 2 : ℝ) ^ j'}) := by
    ext p
    simp only [Set.mem_ofPred_eq, quadJ_eq_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range, not_lt, and_assoc]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (measurableSet_le hh measurable_const)
    by_cases hj : j = 0 <;> simp [hj]
  · refine (MeasurableSet.inter (measurableSet_lt measurable_const hh)
      (measurableSet_lt measurable_const hh)).inter ?_
    exact Finset.measurableSet_biInter _ fun j' _ ↦ measurableSet_le hh measurable_const

private noncomputable def quadStep (s : Bool × ℝ × ℝ × ℝ) (u : StepSample ℝ 2) :
    Bool × ℝ × ℝ × ℝ :=
  let g := quadG s.2.1 s.2.2.1 u
  if s.1 = true ∧ ¬ (s.2.1 = 0 ∨ (|g| ≤ 1 / 5 ∧ s.2.2.1 ≤ 1)) then
    if |g| ≤ s.2.2.2 then
      (true, s.2.1, (1 / 2) * s.2.2.1, (6 / 7) * s.2.2.2)
    else
      let t := (1 / 2 : ℝ) ^ quadJ s.2.1 g
      let d := if 0 < g then (-1 : ℝ) else 1
      (true, s.2.1 + t * d, s.2.2.1, s.2.2.2)
  else
    (false, s.2.1, s.2.2.1, s.2.2.2)

private lemma measurable_quadStep :
    Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦ quadStep p.1 p.2) := by
  have hs1 : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hx : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have heps : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hnu : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦ p.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hg : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      quadG p.1.2.1 p.1.2.2.1 p.2) :=
    measurable_quadG.comp ((hx.prodMk heps).prodMk measurable_snd)
  have hg_abs : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      |quadG p.1.2.1 p.1.2.2.1 p.2|) :=
    continuous_abs.measurable.comp hg
  have hJ : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      quadJ p.1.2.1 (quadG p.1.2.1 p.1.2.2.1 p.2)) :=
    measurable_quadJ.comp (hx.prodMk hg)
  have ht : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      (1 / 2 : ℝ) ^ quadJ p.1.2.1 (quadG p.1.2.1 p.1.2.2.1 p.2)) :=
    (measurable_const.pow hJ)
  have hd : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      if 0 < quadG p.1.2.1 p.1.2.2.1 p.2 then (-1 : ℝ) else 1) :=
    Measurable.ite (measurableSet_lt measurable_const hg) measurable_const measurable_const
  have hcond_act : MeasurableSet {p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 |
      p.1.1 = true ∧ ¬ (p.1.2.1 = 0 ∨
        (|quadG p.1.2.1 p.1.2.2.1 p.2| ≤ 1 / 5 ∧ p.1.2.2.1 ≤ 1))} :=
    (hs1 (MeasurableSet.singleton true)).inter
      (((hx (MeasurableSet.singleton 0)).union
        ((measurableSet_le hg_abs measurable_const).inter
          (measurableSet_le heps measurable_const))).compl)
  have hcond_null : MeasurableSet {p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 |
      |quadG p.1.2.1 p.1.2.2.1 p.2| ≤ p.1.2.2.2} :=
    measurableSet_le hg_abs hnu
  have hbranch_null : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      (true, p.1.2.1, (1 / 2 : ℝ) * p.1.2.2.1, (6 / 7 : ℝ) * p.1.2.2.2)) :=
    measurable_const.prodMk (hx.prodMk ((heps.const_mul (1 / 2)).prodMk (hnu.const_mul (6 / 7))))
  have hbranch_armijo : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      (true, p.1.2.1 + ((1 / 2 : ℝ) ^ quadJ p.1.2.1 (quadG p.1.2.1 p.1.2.2.1 p.2)) *
        (if 0 < quadG p.1.2.1 p.1.2.2.1 p.2 then (-1 : ℝ) else 1),
        p.1.2.2.1, p.1.2.2.2)) :=
    measurable_const.prodMk ((hx.add (ht.mul hd)).prodMk (heps.prodMk hnu))
  have hbranch_stop : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      (false, p.1.2.1, p.1.2.2.1, p.1.2.2.2)) :=
    measurable_const.prodMk (hx.prodMk (heps.prodMk hnu))
  have hinner : Measurable (fun p : (Bool × ℝ × ℝ × ℝ) × StepSample ℝ 2 ↦
      if |quadG p.1.2.1 p.1.2.2.1 p.2| ≤ p.1.2.2.2 then
        (true, p.1.2.1, (1 / 2 : ℝ) * p.1.2.2.1, (6 / 7 : ℝ) * p.1.2.2.2)
      else
        (true, p.1.2.1 + ((1 / 2 : ℝ) ^ quadJ p.1.2.1 (quadG p.1.2.1 p.1.2.2.1 p.2)) *
          (if 0 < quadG p.1.2.1 p.1.2.2.1 p.2 then (-1 : ℝ) else 1),
          p.1.2.2.1, p.1.2.2.2)) :=
    Measurable.ite hcond_null hbranch_null hbranch_armijo
  exact Measurable.ite hcond_act hinner hbranch_stop

private noncomputable def quadStateSeq (ω : ℕ → StepSample ℝ 2) : ℕ → Bool × ℝ × ℝ × ℝ
  | 0 => (true, 1, 4, 1 / 4)
  | k + 1 => quadStep (quadStateSeq ω k) (ω k)

private lemma measurable_quadStateSeq (k : ℕ) :
    Measurable (fun ω : ℕ → StepSample ℝ 2 ↦ quadStateSeq ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_quadStep.comp (ih.prodMk (measurable_pi_apply k))

private lemma quadStateSeq_eps_nu_bounds (ω : ℕ → StepSample ℝ 2) (k : ℕ) :
    0 < (quadStateSeq ω k).2.2.1 ∧ 0 ≤ (quadStateSeq ω k).2.2.2 := by
  induction k with
  | zero => simp [quadStateSeq]
  | succ k ih =>
    rcases ih with ⟨heps, hnu⟩
    dsimp [quadStateSeq, quadStep]
    split_ifs <;> refine ⟨by positivity, by positivity⟩

private lemma quadEighth_armijo_algebra {x eps t : ℝ} {u : StepSample ℝ 2}
    (hg : quadG x eps u ≠ 0)
    (hx_pos : 0 < quadG x eps u → 0 < x) (hx_neg : quadG x eps u < 0 → x < 0)
    (ht_pos : 0 < t) :
    let d : ℝ := if 0 < quadG x eps u then -1 else 1
    (quadEighth (x + t * d) < quadEighth x - (1 / 2 : ℝ) * t * |quadG x eps u| ↔
      t < 2 * |x| - 4 * |quadG x eps u|) ∧
    (quadEighth x - (1 / 2 : ℝ) * t * |quadG x eps u| ≤ quadEighth (x + t * d) ↔
      2 * |x| - 4 * |quadG x eps u| ≤ t) := by
  intro d
  have hsq : (x + t * d) ^ 2 = x ^ 2 - 2 * t * |x| + t ^ 2 := by
    dsimp [d]
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · have hx := hx_neg hlt
      rw [ite_eq_right (not_lt.2 hlt.le), abs_of_neg hx]
      ring
    · have hx := hx_pos hgt
      rw [ite_eq_left hgt, abs_of_pos hx]
      ring
  have hdiff : quadEighth (x + t * d) - (quadEighth x - (1 / 2 : ℝ) * t * |quadG x eps u|) =
      t * (t - (2 * |x| - 4 * |quadG x eps u|)) / 8 := by
    dsimp [quadEighth]
    rw [hsq]
    ring
  refine ⟨?_, ?_⟩
  · rw [← sub_neg, hdiff, div_neg_iff]
    constructor
    · rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
      · linarith
      · exact sub_neg.1 ((mul_neg_iff.1 hnum).elim (fun h1 ↦ h1.2)
          (fun h2 ↦ absurd h2.1 (not_lt.2 ht_pos.le)))
    · intro hlt
      exact Or.inr ⟨mul_neg_of_pos_of_neg ht_pos (sub_neg.2 hlt), by norm_num⟩
  · rw [← sub_nonneg, hdiff, div_nonneg_iff]
    constructor
    · rintro (⟨hnum, _⟩ | ⟨_, hden⟩)
      · rcases mul_nonneg_iff.1 hnum with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact absurd h1 (not_le.2 ht_pos)
      · linarith
    · intro hle
      exact Or.inl ⟨mul_nonneg ht_pos.le (sub_nonneg.2 hle), by norm_num⟩

private noncomputable def quadRun (ω : ℕ → StepSample ℝ quadParams.m) :
    GSRun quadEighth univ quadParams where
  x k := (quadStateSeq ω k).2.1
  sample k i := (quadStateSeq ω k).2.1 + (quadStateSeq ω k).2.2.1 • (ω k i).1
  g k := quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)
  eps k := (quadStateSeq ω k).2.2.1
  nu k := (quadStateSeq ω k).2.2.2
  t k :=
    if (quadStateSeq ω (k + 1)).1 = true ∧
        (quadStateSeq ω k).2.2.2 < |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)|
    then (1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
      (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))
    else 0
  active := {k | (quadStateSeq ω k).1 = true}
  hx0 := mem_univ _
  heps0 := rfl
  hnu0 := rfl
  hactive0 := rfl
  hsample_ball := fun k i _ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have heps : 0 < (quadStateSeq ω k).2.2.1 := (quadStateSeq_eps_nu_bounds ω k).1
    have hball : |(ω k i).1| ≤ 1 := by
      have := (ω k i).2
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    rw [abs_of_pos heps]
    nlinarith
  hg_def := fun k _ ↦ quadG_eq_projConvex _ _ _
  hactive_succ := fun k ↦ by
    simp only [Set.mem_ofPred_eq, mem_univ]
    change (quadStep (quadStateSeq ω k) (ω k)).1 = true ↔ _
    dsimp [quadStep]
    have hgrad_iff :
        gradient quadEighth (quadStateSeq ω k).2.1 = 0 ↔ (quadStateSeq ω k).2.1 = 0 := by
      rw [quadEighth_gradient]
      exact div_eq_zero_iff.trans (or_iff_left (by norm_num))
    simp only [quadParams, hgrad_iff]
    split_ifs <;> simp_all
  hstep_null := fun k hk hgn ↦ by
    have hk_true : (quadStep (quadStateSeq ω k) (ω k)).1 = true := hk
    dsimp [quadStep] at hk_true
    by_cases hcond : (quadStateSeq ω k).1 = true ∧ ¬ ((quadStateSeq ω k).2.1 = 0 ∨
        (|quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ≤ 1 / 5 ∧
          (quadStateSeq ω k).2.2.1 ≤ 1))
    · have hle : |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ≤
          (quadStateSeq ω k).2.2.2 := by
        simpa [Real.norm_eq_abs] using hgn
      have hst : quadStateSeq ω (k + 1) =
          (true, (quadStateSeq ω k).2.1, (1 / 2 : ℝ) * (quadStateSeq ω k).2.2.1,
            (6 / 7 : ℝ) * (quadStateSeq ω k).2.2.2) := by
        change quadStep (quadStateSeq ω k) (ω k) = _
        dsimp only [quadStep]
        rw [ite_eq_left hcond, ite_eq_left hle]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hst]; rfl
      · rw [hst]; rfl
      · rw [ite_eq_right]
        intro ⟨_, hlt⟩
        exact absurd hlt (not_lt.2 hgn)
      · rw [hst]
    · rw [ite_eq_right hcond] at hk_true
      exact absurd hk_true (by simp)
  hstep_armijo := fun k hk hgt ↦ by
    have hk_true : (quadStep (quadStateSeq ω k) (ω k)).1 = true := hk
    dsimp [quadStep] at hk_true
    by_cases hcond : (quadStateSeq ω k).1 = true ∧ ¬ ((quadStateSeq ω k).2.1 = 0 ∨
        (|quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ≤ 1 / 5 ∧
          (quadStateSeq ω k).2.2.1 ≤ 1))
    swap
    · rw [ite_eq_right hcond] at hk_true
      exact absurd hk_true (by simp)
    · have hle : ¬ (|quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ≤
          (quadStateSeq ω k).2.2.2) :=
        not_le.2 (by simpa [Real.norm_eq_abs] using hgt)
      have heps : 0 < (quadStateSeq ω k).2.2.1 := (quadStateSeq_eps_nu_bounds ω k).1
      have hnu : 0 ≤ (quadStateSeq ω k).2.2.2 := (quadStateSeq_eps_nu_bounds ω k).2
      have hg_pos_abs : 0 < |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| :=
        lt_of_le_of_lt hnu hgt
      have hg_ne : quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k) ≠ 0 :=
        abs_pos.1 hg_pos_abs
      obtain ⟨_, hx_pos, hx_neg, hbound_pos⟩ := quadG_bounds_of_ne_zero hg_ne
      have ht_eq : (if (quadStateSeq ω (k + 1)).1 = true ∧
            (quadStateSeq ω k).2.2.2 <
              |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)|
          then (1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
            (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))
          else 0) =
          (1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
            (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)) :=
        ite_eq_left ⟨hk, hgt⟩
      have hdir :
          -(‖quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)‖⁻¹ •
            quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)) =
            if 0 < quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)
            then (-1 : ℝ) else 1 := by
        rw [smul_eq_mul, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hg_ne with hlt | hgt'
        · rw [ite_eq_right (not_lt.2 hlt.le), abs_of_neg hlt]
          field_simp [hlt.ne]
        · rw [ite_eq_left hgt', abs_of_pos hgt']
          field_simp [hgt'.ne']
      have hdir' :
          -‖quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)‖⁻¹ •
            quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k) =
            if 0 < quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)
            then (-1 : ℝ) else 1 := by
        simpa using hdir
      have hst : quadStateSeq ω (k + 1) =
          (true,
            (quadStateSeq ω k).2.1 +
              ((1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
                (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))) *
                (if 0 < quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)
                 then (-1 : ℝ) else 1),
            (quadStateSeq ω k).2.2.1, (quadStateSeq ω k).2.2.2) := by
        change quadStep (quadStateSeq ω k) (ω k) = _
        dsimp only [quadStep]
        rw [ite_eq_left hcond, ite_eq_right hle]
      have hx_succ : (quadStateSeq ω (k + 1)).2.1 =
          (quadStateSeq ω k).2.1 +
            ((1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
              (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))) •
              (-‖quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)‖⁻¹ •
                quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)) := by
        rw [hst, hdir', smul_eq_mul]
      have hj_spec := (quadJ_eq_iff (quadStateSeq ω k).2.1
        (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))
        (quadJ (quadStateSeq ω k).2.1
          (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)))).1 rfl
      have hj_props :
          (1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
            (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)) <
            2 * |(quadStateSeq ω k).2.1| -
              4 * |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ∧
          ∀ j' < quadJ (quadStateSeq ω k).2.1
            (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)),
            2 * |(quadStateSeq ω k).2.1| -
              4 * |quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)| ≤
              (1 / 2 : ℝ) ^ j' := by
        rcases hj_spec with ⟨_, hnot⟩ | ⟨_, hlt_j, hge_j'⟩
        · exact absurd hbound_pos hnot
        · exact ⟨hlt_j, hge_j'⟩
      have harm_j :
          quadEighth ((quadStateSeq ω k).2.1 +
            ((1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
              (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))) •
              (-‖quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)‖⁻¹ •
                quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))) <
            quadEighth (quadStateSeq ω k).2.1 -
              (1 / 2 : ℝ) *
                ((1 / 2 : ℝ) ^ quadJ (quadStateSeq ω k).2.1
                  (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k))) *
                ‖quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)‖ := by
        rw [hdir', smul_eq_mul, Real.norm_eq_abs]
        exact ((quadEighth_armijo_algebra (u := ω k) (eps := (quadStateSeq ω k).2.2.1)
          hg_ne hx_pos hx_neg (by positivity)).1).2 hj_props.1
      refine ⟨?_, ?_, ⟨quadJ (quadStateSeq ω k).2.1
          (quadG (quadStateSeq ω k).2.1 (quadStateSeq ω k).2.2.1 (ω k)),
          ht_eq, ?_, fun j' hj' ↦ ?_⟩, mem_univ _, fun _ ↦ ?_, ?_, ?_⟩
      · rw [hst]
      · rw [hst]
      · rw [ht_eq]; exact harm_j
      · rw [hdir', smul_eq_mul, Real.norm_eq_abs]
        exact ((quadEighth_armijo_algebra (u := ω k) (eps := (quadStateSeq ω k).2.2.1)
          hg_ne hx_pos hx_neg (pow_pos quadParams.hgamma.1 j')).2).2 (hj_props.2 j' hj')
      · rw [ht_eq]; exact hx_succ
      · rw [ht_eq, hx_succ]; exact harm_j
      · rw [ht_eq, hx_succ, sub_self, norm_zero]
        exact le_min (by positivity) heps.le

private lemma quadRun_adapted : IsAdaptedGSRun (P := quadParams) quadRun where
  driven := fun _ _ _ _ ↦ rfl
  meas_x := fun k ↦ measurable_fst.comp (measurable_snd.comp (measurable_quadStateSeq k))
  meas_eps := fun k ↦
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_quadStateSeq k)))
  meas_nu := fun k ↦
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_quadStateSeq k)))
  meas_active := fun k ↦ (measurable_quadStateSeq k) (measurable_fst (MeasurableSet.singleton true))
  nonanticipating := fun k ω₁ ω₂ hω ↦ by
    have hseq : quadStateSeq ω₁ k = quadStateSeq ω₂ k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp [quadStateSeq]
        rw [ih (fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)), hω k (Nat.lt_succ_self k)]
    simp [quadRun, hseq]

private lemma gsProductMeasure_two_cylinder_pos :
    0 < gsProductMeasure (H := ℝ) 2
      {ω | (ω 0 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2) ∧ (ω 1 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2)} := by
  let I : Set (Metric.closedBall (0 : ℝ) 1) := {z | z.1 ∈ Ioo (-1 : ℝ) (-1 / 2)}
  let J : Set (StepSample ℝ 2) := Set.pi univ (fun i : Fin 2 ↦ if i = 0 then I else univ)
  let K : Set (Fin 2 → StepSample ℝ 2) := Set.pi univ (fun _ : Fin 2 ↦ J)
  have hI_meas : MeasurableSet I := measurableSet_Ioo.preimage continuous_subtype_val.measurable
  have hJ_meas : MeasurableSet J := MeasurableSet.univ_pi fun i ↦ by split_ifs <;> simp [hI_meas]
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ hJ_meas
  have hproj_meas : Measurable (fun (ω : ℕ → StepSample ℝ 2) (j : Fin 2) ↦ ω j.1) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  have hpre :
      {ω : ℕ → StepSample ℝ 2 |
        (ω 0 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2) ∧ (ω 1 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2)} =
        (fun ω (j : Fin 2) ↦ ω j.1) ⁻¹' K := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, K, J, I, Set.mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨h0, h1⟩ j i
      fin_cases j <;> fin_cases i
      · exact h0
      · exact trivial
      · exact h1
      · exact trivial
    · intro h
      exact ⟨by simpa using h 0 0, by simpa using h 1 0⟩
  have hmap := infinitePi_map_fin (H := ℝ) 2 2
  have hmeas_eq :
      gsProductMeasure (H := ℝ) 2
        {ω | (ω 0 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2) ∧ (ω 1 0).1 ∈ Ioo (-1 : ℝ) (-1 / 2)} =
        prefixMeasure (H := ℝ) 2 2 K := by
    rw [hpre, ← Measure.map_apply hproj_meas hK_meas, hmap]
  rw [hmeas_eq]
  have hK_val : prefixMeasure (H := ℝ) 2 2 K = (stepSampleMeasure (H := ℝ) 2 J) ^ 2 := by
    let J₁ : Set (Fin 1 → StepSample ℝ 2) := {u | u 0 ∈ J}
    have hJ₁_meas : MeasurableSet J₁ := hJ_meas.preimage (measurable_pi_apply 0)
    have hstep1 : ∀ u : Fin 1 → StepSample ℝ 2,
        stepSampleMeasure (H := ℝ) 2 {z : StepSample ℝ 2 | Fin.snoc u z ∈ K} =
          J₁.indicator (fun _ ↦ stepSampleMeasure (H := ℝ) 2 J) u := by
      intro u
      by_cases hu : u ∈ J₁
      · rw [indicator_of_mem hu]
        congr 1; ext z
        simp only [Set.mem_ofPred_eq, K, Set.mem_pi, mem_univ, true_implies]
        constructor
        · intro h; simpa [Fin.snoc] using h 1
        · intro hz i; fin_cases i
          · simpa [J₁, Fin.snoc] using hu
          · simpa [Fin.snoc] using hz
      · rw [indicator_of_notMem hu]
        have hemp : {z : StepSample ℝ 2 | Fin.snoc u z ∈ K} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, K, Set.mem_pi, mem_univ, true_implies,
            mem_empty_iff_false, iff_false]
          intro h
          exact hu (by simpa [J₁, Fin.snoc] using h 0)
        rw [hemp, measure_empty]
    have hK1 : prefixMeasure (H := ℝ) 2 1 J₁ = stepSampleMeasure (H := ℝ) 2 J := by
      rw [prefixMeasure_succ_apply 2 0 hJ₁_meas]
      have hsnoc0 : ∀ u : Fin 0 → StepSample ℝ 2,
          {z : StepSample ℝ 2 | Fin.snoc u z ∈ J₁} = J := by
        intro u; ext z
        simp [J₁, Fin.snoc]
      simp_rw [hsnoc0, lintegral_const, measure_univ, mul_one]
    rw [prefixMeasure_succ_apply 2 1 hK_meas]
    simp_rw [hstep1, lintegral_indicator_const hJ₁_meas, hK1, sq]
  have hJ_val : stepSampleMeasure (H := ℝ) 2 J = unitBallUniformMeasure (H := ℝ) I := by
    rw [stepSampleMeasure_def, Measure.pi_pi]
    simp [Fin.prod_univ_two, measure_univ]
  have hI_pos : 0 < unitBallUniformMeasure (H := ℝ) I := by
    rw [unitBallUniformMeasure_def]
    simp only [smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_closedBall
    rw [hemb.comap_apply]
    have himg : Subtype.val '' I = Ioo (-1 : ℝ) (-1 / 2) := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
      · have hz_cb : z ∈ Metric.closedBall (0 : ℝ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          exact ⟨hz.1.le, by linarith [hz.2]⟩
        exact ⟨⟨z, hz_cb⟩, hz, rfl⟩
    rw [himg, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 measure_closedBall_lt_top.ne) (by norm_num)
  rw [hK_val, hJ_val]
  exact ENNReal.pow_pos hI_pos 2

/-- **Proof-Gap Witness for Corollary `cor:convergence1` (c) (`main.tex` lines 1670–1716)**:
On `f(x) = x ^ 2 / 8` (`C^∞`, hence locally Lipschitz, directionally Lipschitz, and segmentwise
absolutely continuous) with `D = univ`, `ε_{opt} = 1`, `ν_{opt} = 1/5`, `ε_0 = 4`, `ν_0 = 1/4`,
`θ_ε = 1/2`, `θ_ν = 6/7`, `m = 2`, there exists an adapted GS run `IsAdaptedGSRun R` that drops
`ν_2 = 9/49 < 1/5 = ν_{opt}` on an event of strictly positive `gsProductMeasure` probability
(because null steps while `ε_k > ε_{opt}` update `ν_{k+1} = θ_ν ν_k` without triggering step `(iv)`
termination), refuting the proof claim at `main.tex:1713–1716` that non-termination keeps
`ν_k > ν_{opt}`. -/
theorem erratum3_pos_tol_nubar_below_nuOpt :
    ∃ (P : GSParams ℝ)
      (R : (ℕ → StepSample ℝ P.m) → GSRun (fun x : ℝ ↦ x ^ 2 / 8) univ P),
      SatisfiesHypothesisH (fun x : ℝ ↦ x ^ 2 / 8) univ ∧
      IsDirectionallyLipschitz (fun z : ℝ ↦ ((z ^ 2 / 8 : ℝ) : EReal)) ∧
      IsACOnSegmentsOn (fun x : ℝ ↦ x ^ 2 / 8) univ ∧
      P.m = 2 ∧
      0 < P.epsOpt ∧ 0 < P.nuOpt ∧
      P.thetaEps ∈ Ioo (0 : ℝ) 1 ∧ P.thetaNu ∈ Ioo (0 : ℝ) 1 ∧
      IsAdaptedGSRun R ∧
      0 < gsProductMeasure (H := ℝ) P.m
        {ω | 2 ∈ (R ω).active ∧ (R ω).nu 2 < P.nuOpt ∧
          ∀ k ≥ 2, k ∈ (R ω).active → (R ω).nu k < P.nuOpt} := by
  have hf_ac : IsACOnSegmentsOn quadEighth univ :=
    LocallyLipschitz.isACOnSegmentsOn fun z ↦ quadEighth_contDiff.locallyLipschitz z
  refine ⟨quadParams, quadRun, quadEighth_hypothesisH, quadEighth_isDirectionallyLipschitz, hf_ac,
    rfl, by dsimp [quadParams]; norm_num, by dsimp [quadParams]; norm_num,
    ⟨by dsimp [quadParams]; norm_num, by dsimp [quadParams]; norm_num⟩,
    ⟨by dsimp [quadParams]; norm_num, by dsimp [quadParams]; norm_num⟩,
    quadRun_adapted, ?_⟩
  change 0 < gsProductMeasure (H := ℝ) 2 _
  refine lt_of_lt_of_le gsProductMeasure_two_cylinder_pos (measure_mono ?_)
  rintro ω ⟨hω0, hω1⟩
  have hg0 : quadG 1 4 (ω 0) = 0 := by
    dsimp [quadG]
    have hlt : (1 + 4 * (ω 0 0).1) / 4 < 0 := by linarith [hω0.2]
    have hl_le : min (1 / 4 : ℝ) (min ((1 + 4 * (ω 0 0).1) / 4) ((1 + 4 * (ω 0 1).1) / 4)) ≤
        0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans hlt.le)
    have hr_ge : (0 : ℝ) ≤
        max (1 / 4 : ℝ) (max ((1 + 4 * (ω 0 0).1) / 4) ((1 + 4 * (ω 0 1).1) / 4)) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_left _ _)
    rw [min_eq_right hr_ge, max_eq_right hl_le]
  have hs1 : quadStateSeq ω 1 = (true, 1, 2, 3 / 14) := by
    simp only [quadStateSeq, quadStep, hg0]
    norm_num
  have hg1 : quadG 1 2 (ω 1) = 0 := by
    dsimp [quadG]
    have hlt : (1 + 2 * (ω 1 0).1) / 4 < 0 := by linarith [hω1.2]
    have hl_le : min (1 / 4 : ℝ) (min ((1 + 2 * (ω 1 0).1) / 4) ((1 + 2 * (ω 1 1).1) / 4)) ≤
        0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans hlt.le)
    have hr_ge : (0 : ℝ) ≤
        max (1 / 4 : ℝ) (max ((1 + 2 * (ω 1 0).1) / 4) ((1 + 2 * (ω 1 1).1) / 4)) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_left _ _)
    rw [min_eq_right hr_ge, max_eq_right hl_le]
  have hs2 : quadStateSeq ω 2 = (true, 1, 1, 9 / 49) := by
    change quadStep (quadStateSeq ω 1) (ω 1) = (true, 1, 1, 9 / 49)
    rw [hs1]
    simp only [quadStep, hg1]
    norm_num
  have h2_act : 2 ∈ (quadRun ω).active := by
    change (quadStateSeq ω 2).1 = true
    rw [hs2]
  have h2_nu : (quadRun ω).nu 2 = 9 / 49 := by
    change (quadStateSeq ω 2).2.2.2 = 9 / 49
    rw [hs2]
  have hnu_antitone : ∀ k ≥ 2, k ∈ (quadRun ω).active → (quadRun ω).nu k ≤ (quadRun ω).nu 2 := by
    intro k hk hact
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hm_act : 2 + m ∈ (quadRun ω).active :=
        ((quadRun ω).hactive_succ (2 + m)).1 hact |>.1
      have hstep : (quadRun ω).nu (2 + m + 1) ≤ (quadRun ω).nu (2 + m) :=
        (quadRun ω).nu_antitone (2 + m) (by simpa [add_assoc] using hact)
      exact hstep.trans (ih hm_act)
  refine ⟨h2_act, ?_, fun k hk hact ↦ ?_⟩
  · rw [h2_nu]; dsimp [quadParams]; norm_num
  · have hle := hnu_antitone k hk hact
    rw [h2_nu] at hle
    dsimp [quadParams]
    linarith

end ErrataAndNonVacuity

end Papers.arxiv_2107_04918
