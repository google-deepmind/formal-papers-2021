module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.Dimension.HausdorffDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2104_02358.SeparatedPacking
public import Papers.arxiv_2104_02358.SuperPolynomial

import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Lower Box-Counting Dimension Formulas and Super-Polynomial Separation Growth

This module formalizes the lower box-counting dimension asymptotics and scale-change
super-polynomiality results of Enhui Shi and Hui Xu, *A dynamical argument for a Ramsey property*
(`arXiv:2104.02358v3`), building on `Papers.arxiv_2104_02358.SeparatedPacking` and
`Papers.arxiv_2104_02358.SuperPolynomial`:

1. **Lower box-counting dimension via diameter covering and separation numbers**: connecting
   `Metric.coveringNumber` and `Metric.packingNumber` to `Metric.diamCoveringNumber` and
   `maxSeparatedCard` to prove Eq. (1.1), Eq. (1.2), and Eq. (1.3) for `Metric.lowerBoxDim`.
2. **Topological dimension vs compatible-metric box dimension**: comparing `coveringDim X` to
   `Metric.lowerBoxDim Set.univ` under any topologically compatible metric on `X`.
3. **Super-polynomial separation growth (Lemma 1.3 and scale changes)**: proving that when
   `coveringDim X = ⊤` on a compact metric space `X`, `n ↦ (maxSeparatedCard (1 / n) X : ℝ)`,
   `n ↦ (maxSeparatedCard (α ^ (-(⌊log n⌋₊ + 1))) X : ℝ)`, and
   `n ↦ (maxSeparatedCard (α ^ (-((⌊√(log n)⌋₊ + 1) ^ 2))) X : ℝ)` are super-polynomial.

## Main declarations

- `Papers.arxiv_2104_02358.coveringNumber_univ_le_diamCoveringNumber`,
  `Papers.arxiv_2104_02358.maxSeparatedCard_le_packingNumber_univ`,
  `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich`,
  `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_liminf_diamCoveringNumber`,
  `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_liminf_maxSeparatedCard`,
  `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat`
- `Papers.arxiv_2104_02358.toENNReal_unbotD_coveringDim_le_lowerBoxDim_of_compatible_metric`,
  `Papers.arxiv_2104_02358.lowerBoxDim_univ_eq_top_of_coveringDim_eq_top_of_compatible_metric`
- `Papers.arxiv_2104_02358.liminf_log_maxSeparatedCard_one_div_eq_top_of_coveringDim_eq_top`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_maxSeparatedCard_one_div_of_coveringDim_eq_top`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_maxSeparatedCard_zpow_neg_log_floor`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_maxSeparatedCard_zpow_neg_sq_sqrt_log_floor`

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Section 1 (lines 146–160, Eqs. (1.1)–(1.3)): `coveringNumber_univ_le_diamCoveringNumber`,
  `maxSeparatedCard_le_packingNumber_univ`,
  `lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich`,
  `lowerBoxDim_univ_eq_liminf_diamCoveringNumber`,
  `lowerBoxDim_univ_eq_liminf_maxSeparatedCard`,
  `lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat`.
- Section 1 (line 162): `toENNReal_unbotD_coveringDim_le_lowerBoxDim_of_compatible_metric`,
  `lowerBoxDim_univ_eq_top_of_coveringDim_eq_top_of_compatible_metric`.
- Section 1 (lines 178–187, Lemma 1.3 and Eq. (1.4)):
  `liminf_log_maxSeparatedCard_one_div_eq_top_of_coveringDim_eq_top`,
  `isSuperPolynomial_maxSeparatedCard_one_div_of_coveringDim_eq_top`.
- Sections 2 & 3 (lines 206, 245): `isSuperPolynomial_maxSeparatedCard_zpow_neg_log_floor`,
  `isSuperPolynomial_maxSeparatedCard_zpow_neg_sq_sqrt_log_floor`.

## Formalization Notes

- Section 1, line 150 states $N(\varepsilon) \le S(\varepsilon) \le N(\varepsilon / 2)$, which is
  sharpened and disproved at finite scale in `Papers.arxiv_2104_02358.SeparatedPacking`; the
  sharp sandwich $N(2\varepsilon) \le S(\varepsilon) \le N(\varepsilon / 2)$ implies the same
  logarithmic `liminf` formula (`lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich`,
  `lowerBoxDim_univ_eq_liminf_maxSeparatedCard`).
-/

public section

namespace Papers.arxiv_2104_02358

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal Topology

section LowerBoxAsymptotics
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, the internal ball covering number at radius `ε > 0` is at most
`Metric.diamCoveringNumber ε (Set.univ : Set X)`. -/
theorem coveringNumber_univ_le_diamCoveringNumber {ε : ℝ} (hε : 0 < ε) :
    coveringNumber (Real.toNNReal ε) (Set.univ : Set X) ≤
      diamCoveringNumber ε (Set.univ : Set X) :=
  (coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
    (Real.toNNReal_pos.mpr hε) isCompact_univ.totallyBounded).trans_eq
    (by rw [Real.coe_toNNReal ε hε.le])

/-- For `0 ≤ δ < ε` on a compact pseudometric space, `(maxSeparatedCard ε X : ℕ∞)` is at most
`Metric.packingNumber (Real.toNNReal δ) Set.univ`. -/
theorem maxSeparatedCard_le_packingNumber_univ {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε) :
    (maxSeparatedCard ε X : ℕ∞) ≤ packingNumber (Real.toNNReal δ) (Set.univ : Set X) := by
  obtain ⟨V, hVmax, hVcard⟩ := exists_maximal_finset_card_eq_maxSeparatedCard (X := X)
    (hδ.trans_lt hδε)
  rw [← hVcard, ← Set.encard_coe_eq_coe_finsetCard]
  exact (hVmax.prop.isSeparated_of_lt hδ hδε).encard_le_packingNumber (subset_univ _)

/-- Any `S : ℝ → ℕ` satisfying
`diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ S ε ≤
diamCoveringNumber (ε / 2) (Set.univ : Set X)` (`ε > 0`) computes `Metric.lowerBoxDim Set.univ` on
a compact pseudometric space `X`. -/
theorem lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich {S : ℝ → ℕ}
    (hS : ∀ ε : ℝ, 0 < ε →
      diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ S ε ∧
        S ε ≤ diamCoveringNumber (ε / 2) (Set.univ : Set X)) :
    Metric.lowerBoxDim (Set.univ : Set X) =
      Filter.liminf (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (S ε : ℝ) / Real.log (1 / ε)))
        (𝓝[>] 0) := by
  have hlo : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      coveringNumber (Real.toNNReal (2 * ρ)) (Set.univ : Set X) ≤ S ρ := fun ρ hρ ↦
    (coveringNumber_univ_le_diamCoveringNumber (mul_pos two_pos hρ.1)).trans
      (ENat.natCast_le_natCast.mpr (hS ρ hρ.1).1)
  have hhi : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (S ρ : ℕ∞) ≤ packingNumber (Real.toNNReal ((1 / 6 : ℝ) * ρ)) (Set.univ : Set X) :=
    fun ρ hρ ↦ by
      have hρ4 : 0 < ρ / 4 := by linarith [hρ.1]
      have h2 : diamCoveringNumber (ρ / 2) (Set.univ : Set X) ≤ maxSeparatedCard (ρ / 4) X := by
        simpa [show 2 * (ρ / 4) = ρ / 2 by ring] using
          (diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half (X := X) hρ4).1
      exact (ENat.natCast_le_natCast.mpr (((hS ρ hρ.1).2).trans h2)).trans
        (maxSeparatedCard_le_packingNumber_univ (by linarith [hρ.1]) (by linarith [hρ.1]))
  rw [lowerBoxDim_eq_liminf_log_div_neg_log isCompact_univ.isBounded
    (by norm_num : (0 : ℝ) < 1 / 6) two_pos one_pos hlo hhi]
  congr 1; ext ε; rw [one_div, Real.log_inv]

/-- Lower box-counting dimension of a compact pseudometric space `X` via
`Metric.diamCoveringNumber`. -/
theorem lowerBoxDim_univ_eq_liminf_diamCoveringNumber :
    Metric.lowerBoxDim (Set.univ : Set X) =
      Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal
          (Real.log (diamCoveringNumber ε (Set.univ : Set X) : ℝ) / Real.log (1 / ε)))
        (𝓝[>] 0) :=
  lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich fun _ hε ↦
    ⟨diamCoveringNumber_univ_anti hε (by linarith),
      diamCoveringNumber_univ_anti (half_pos hε) (by linarith)⟩

/-- Lower box-counting dimension of a compact pseudometric space `X` via `maxSeparatedCard`. -/
theorem lowerBoxDim_univ_eq_liminf_maxSeparatedCard :
    Metric.lowerBoxDim (Set.univ : Set X) =
      Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal (Real.log (maxSeparatedCard ε X : ℝ) / Real.log (1 / ε))) (𝓝[>] 0) :=
  lowerBoxDim_univ_eq_liminf_of_diamCoveringNumber_sandwich fun _ hε ↦
    diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half hε

private lemma log_nat_mono {m k : ℕ} (h : m ≤ k) : Real.log (m : ℝ) ≤ Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simpa using Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private lemma tendsto_one_div_nat_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact one_div_pos.mpr (by positivity))

/-- Reciprocal-integer discretization of lower box-counting dimension on a compact pseudometric
space `X`: `Metric.lowerBoxDim Set.univ = liminf_{n → ∞} log S(1 / n) / log n`. -/
theorem lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat :
    Metric.lowerBoxDim (Set.univ : Set X) =
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ)))
        Filter.atTop := by
  rw [lowerBoxDim_univ_eq_liminf_maxSeparatedCard]
  set f : ℝ → ℝ≥0∞ :=
    fun ε ↦ ENNReal.ofReal (Real.log (maxSeparatedCard ε X : ℝ) / Real.log (1 / ε))
  set g : ℕ → ℝ≥0∞ :=
    fun n ↦ ENNReal.ofReal (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ))
  have hgf : g = f ∘ (fun n : ℕ ↦ 1 / (n : ℝ)) := by ext n; simp [f, g]
  refine le_antisymm (by rw [hgf]; exact tendsto_one_div_nat_nhdsGT_zero.liminf_le_liminf_comp) ?_
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  rcases eventually_atTop.mp (eventually_lt_of_lt_liminf ha (by isBoundedDefault)) with ⟨N₁, hN₁⟩
  let u : ℕ → ℝ := fun N₀ ↦ (1 + (Real.log (N₀ : ℝ))⁻¹)⁻¹
  have hstep : ∀ N₀ : ℕ, max N₁ 2 ≤ N₀ → ENNReal.ofReal (u N₀) * a ≤ liminf f (𝓝[>] 0) :=
    fun N₀ hN₀ ↦ by
      have hN₀2 : 2 ≤ N₀ := (le_max_right N₁ 2).trans hN₀
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
      have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
      have hu_pos : 0 < u N₀ := by dsimp [u]; positivity
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hN₀_pos)] with ε hε
      let n : ℕ := ⌊1 / ε⌋₊
      have hN₀_le_n : N₀ ≤ n := Nat.le_floor ((lt_one_div hN₀_pos hε.1).mpr hε.2).le
      have hn_pos : (0 : ℝ) < (n : ℝ) := hN₀_pos.trans_le (Nat.cast_le.mpr hN₀_le_n)
      have hn_le_inv : (n : ℝ) ≤ 1 / ε := Nat.floor_le (one_div_nonneg.mpr hε.1.le)
      have hinv_lt_succ : 1 / ε < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_n_pos : 0 < Real.log (n : ℝ) :=
        hlogN₀_pos.trans_le (Real.log_le_log hN₀_pos (Nat.cast_le.mpr hN₀_le_n))
      have hlog_inv_pos : 0 < Real.log (1 / ε) :=
        hlog_n_pos.trans_le (Real.log_le_log hn_pos hn_le_inv)
      have hlog_succ_pos : 0 < Real.log ((n : ℝ) + 1) :=
        hlog_inv_pos.trans (Real.log_lt_log (one_div_pos.mpr hε.1) hinv_lt_succ)
      have hu_le_ratio : u N₀ ≤ Real.log (n : ℝ) / Real.log ((n : ℝ) + 1) := by
        have hexp_le : (n : ℝ) + 1 ≤ Real.exp 1 * (n : ℝ) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        have h1 : Real.log ((n : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) :=
          (Real.log_le_log (by positivity) hexp_le).trans_eq
            (by rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp])
        have hinv_anti : (Real.log (n : ℝ))⁻¹ ≤ (Real.log (N₀ : ℝ))⁻¹ :=
          inv_anti₀ hlogN₀_pos (Real.log_le_log hN₀_pos (Nat.cast_le.mpr hN₀_le_n))
        have hself := mul_inv_cancel₀ hlog_n_pos.ne'
        rw [le_div_iff₀ hlog_succ_pos]; dsimp [u]
        exact (inv_mul_le_iff₀ (by positivity)).mpr
          (by linarith [mul_le_mul_of_nonneg_left hinv_anti hlog_n_pos.le])
      have hS_mono := log_nat_mono (maxSeparatedCard_anti (X := X) hε.1
        ((le_one_div hε.1 hn_pos).mpr hn_le_inv))
      have hS_nn : 0 ≤ Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) := by
        simpa using log_nat_mono (Nat.zero_le (maxSeparatedCard (1 / (n : ℝ)) X))
      have hreal_le : u N₀ * (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ)) ≤
          Real.log (maxSeparatedCard ε X : ℝ) / Real.log (1 / ε) := calc
        _ ≤ (Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) *
              (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hu_le_ratio (div_nonneg hS_nn hlog_n_pos.le)
        _ = Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log ((n : ℝ) + 1) := by
            field_simp [hlog_n_pos.ne', hlog_succ_pos.ne']
        _ ≤ Real.log (maxSeparatedCard ε X : ℝ) / Real.log ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right hS_mono hlog_succ_pos.le
        _ ≤ Real.log (maxSeparatedCard ε X : ℝ) / Real.log (1 / ε) :=
            div_le_div_of_nonneg_left (hS_nn.trans hS_mono) hlog_inv_pos
              (Real.log_le_log (one_div_pos.mpr hε.1) hinv_lt_succ.le)
      calc ENNReal.ofReal (u N₀) * a
          ≤ ENNReal.ofReal (u N₀) * g n := mul_le_mul_of_nonneg_left
            (hN₁ n ((le_max_left N₁ 2).trans (hN₀.trans hN₀_le_n))).le zero_le
        _ = ENNReal.ofReal (u N₀ *
              (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ))) := by
            rw [ENNReal.ofReal_mul hu_pos.le]
        _ ≤ f ε := ENNReal.ofReal_le_ofReal hreal_le
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    have h1 : Tendsto (fun N₀ : ℕ ↦ 1 + (Real.log (N₀ : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [u] using h1.inv₀ one_ne_zero
  have hof : Tendsto (fun N₀ : ℕ ↦ ENNReal.ofReal (u N₀)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hu_tendsto
  exact le_of_tendsto
    (by simpa only [one_mul] using ENNReal.Tendsto.mul_const hof (Or.inr ha.ne_top))
    (eventually_atTop.mpr ⟨max N₁ 2, hstep⟩)

end LowerBoxAsymptotics

section CompatibleMetricDimension

/-- For any metric `mD` on `X` compatible with `tX` (`mD.toUniformSpace.toTopologicalSpace = tX`),
Lebesgue covering dimension is bounded above by lower box-counting dimension under `mD`. -/
theorem toENNReal_unbotD_coveringDim_le_lowerBoxDim_of_compatible_metric
    {X : Type*} [tX : TopologicalSpace X] (mD : MetricSpace X)
    (hcompat : mD.toUniformSpace.toTopologicalSpace = tX) :
    ((coveringDim X).unbotD 0).toENNReal ≤
      @Metric.lowerBoxDim X mD.toPseudoMetricSpace (Set.univ : Set X) := by
  subst hcompat; exact @PaperLib.Topology.toENNReal_unbotD_coveringDim_le_lowerBoxDim_univ X mD

/-- If `coveringDim X = ⊤`, then for every topologically compatible metric `mD` on `X`, the lower
box-counting dimension of `X` under `mD` is `⊤`. -/
theorem lowerBoxDim_univ_eq_top_of_coveringDim_eq_top_of_compatible_metric
    {X : Type*} [tX : TopologicalSpace X] (mD : MetricSpace X)
    (hcompat : mD.toUniformSpace.toTopologicalSpace = tX) (hdim : coveringDim X = ⊤) :
    @Metric.lowerBoxDim X mD.toPseudoMetricSpace (Set.univ : Set X) = ⊤ := by
  subst hcompat; exact @PaperLib.Topology.lowerBoxDim_univ_eq_top_of_coveringDim_eq_top X mD hdim

end CompatibleMetricDimension

section SuperPolynomialSeparation
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- On a compact metric space `X` with `coveringDim X = ⊤`,
`liminf_{n → ∞} log S(1 / n) / log n = ⊤`. -/
theorem liminf_log_maxSeparatedCard_one_div_eq_top_of_coveringDim_eq_top
    (hdim : coveringDim X = ⊤) :
    Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (maxSeparatedCard (1 / (n : ℝ)) X : ℝ) / Real.log (n : ℝ)))
      Filter.atTop = ⊤ := by
  rw [← lowerBoxDim_univ_eq_liminf_maxSeparatedCard_one_div_nat]
  exact PaperLib.Topology.lowerBoxDim_univ_eq_top_of_coveringDim_eq_top hdim

private lemma isSuperPolynomial_maxSeparatedCard_of_log_one_div_ge
    (hdim : coveringDim X = ⊤) {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝[>] 0))
    {c : ℝ} (hc : 0 < c) (hscale : ∀ᶠ n : ℕ in atTop, c * Real.log (n : ℝ) ≤ Real.log (1 / ε n)) :
    IsSuperPolynomial (fun n : ℕ ↦ (maxSeparatedCard (ε n) X : ℝ)) := by
  have hliminf_top : Filter.liminf
      (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (maxSeparatedCard ρ X : ℝ) / Real.log (1 / ρ)))
      (𝓝[>] 0) = ⊤ := by
    rw [← lowerBoxDim_univ_eq_liminf_maxSeparatedCard]
    exact PaperLib.Topology.lowerBoxDim_univ_eq_top_of_coveringDim_eq_top hdim
  rw [isSuperPolynomial_iff_pow]; intro k
  let M : ℝ := ((k : ℝ) + 1) / c
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_lt : ENNReal.ofReal M < ⊤ := ENNReal.ofReal_lt_top
  rw [← hliminf_top] at hM_lt
  have hev_n := hε_lim.eventually
    ((eventually_lt_of_lt_liminf hM_lt (by isBoundedDefault)).and (Ioo_mem_nhdsGT one_pos))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [hev_n, hscale, eventually_ge_atTop 2] with n ⟨hgt, hε0, hε1⟩ hsc hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_inv_pos : 0 < Real.log (1 / ε n) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hdiv_gt : M < Real.log (maxSeparatedCard (ε n) X : ℝ) / Real.log (1 / ε n) := by
    by_contra! hle; exact hgt.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hlogS_gt : ((k : ℝ) + 1) * Real.log (n : ℝ) < Real.log (maxSeparatedCard (ε n) X : ℝ) := calc
    ((k : ℝ) + 1) * Real.log (n : ℝ) = M * (c * Real.log (n : ℝ)) := by dsimp [M]; field_simp
    _ ≤ M * Real.log (1 / ε n) := mul_le_mul_of_nonneg_left hsc hM_pos.le
    _ < Real.log (maxSeparatedCard (ε n) X : ℝ) := (lt_div_iff₀ hlog_inv_pos).mp hdiv_gt
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hS_pos : (0 : ℝ) < (maxSeparatedCard (ε n) X : ℝ) := by
    rcases Nat.eq_zero_or_pos (maxSeparatedCard (ε n) X) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero] at hlogS_gt
      linarith [mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hlog_n_pos]
    · exact Nat.cast_pos.mpr hpos
  have hexp := Real.exp_le_exp.mpr hlogS_gt.le
  rw [Real.exp_log hS_pos, mul_comm, Real.exp_mul, Real.exp_log hn_pos,
    ← Nat.cast_add_one, Real.rpow_natCast] at hexp
  rw [abs_of_pos hS_pos, le_div_iff₀ (pow_pos hn_pos k), ← pow_succ']; exact hexp

/-- If `(X, d)` is a compact metric space with `coveringDim X = ⊤`, then
`n ↦ (maxSeparatedCard (1 / n) X : ℝ)` is super-polynomial. -/
theorem isSuperPolynomial_maxSeparatedCard_one_div_of_coveringDim_eq_top
    (hdim : coveringDim X = ⊤) :
    IsSuperPolynomial (fun n : ℕ ↦ (maxSeparatedCard (1 / (n : ℝ)) X : ℝ)) :=
  isSuperPolynomial_maxSeparatedCard_of_log_one_div_ge hdim tendsto_one_div_nat_nhdsGT_zero
    one_pos (Eventually.of_forall fun _ ↦ by simp)

private lemma tendsto_zpow_neg_nat_nhdsGT_zero {α : ℝ} (hα : 1 < α) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) : Tendsto (fun n : ℕ ↦ α ^ (-(m n : ℤ))) atTop (𝓝[>] 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have heq : (fun n : ℕ ↦ α ^ (-(m n : ℤ))) = fun n : ℕ ↦ (α⁻¹) ^ (m n) := by
    ext n; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [heq]; exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hα0.le)
      (inv_lt_one_of_one_lt₀ hα)).comp hm)
    (Eventually.of_forall fun n ↦ pow_pos (inv_pos.mpr hα0) (m n))

/-- On a compact metric space `X` with `coveringDim X = ⊤` (`α > 1`),
`n ↦ (maxSeparatedCard (α ^ (-(⌊log n⌋₊ + 1))) X : ℝ)` is super-polynomial. -/
theorem isSuperPolynomial_maxSeparatedCard_zpow_neg_log_floor {α : ℝ}
    (hdim : coveringDim X = ⊤) (hα : 1 < α) :
    IsSuperPolynomial
      (fun n : ℕ ↦ (maxSeparatedCard (α ^ (-((⌊Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℤ))) X : ℝ)) := by
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hm_lim : Tendsto (fun n : ℕ ↦ ⌊Real.log (n : ℝ)⌋₊ + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M : ℝ))
      exact ⟨N, fun n hn ↦ le_trans (Nat.le_floor (hN n hn)) (Nat.le_succ _)⟩
  refine isSuperPolynomial_maxSeparatedCard_of_log_one_div_ge hdim
    (tendsto_zpow_neg_nat_nhdsGT_zero hα hm_lim) hlogα ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [one_div, zpow_neg, inv_inv, zpow_natCast, Real.log_pow, mul_comm (Real.log α)]
  exact mul_le_mul_of_nonneg_right (by push_cast; exact (Nat.lt_floor_add_one _).le) hlogα.le

/-- On a compact metric space `X` with `coveringDim X = ⊤` (`α > 1`),
`n ↦ (maxSeparatedCard (α ^ (-((⌊√(log n)⌋₊ + 1) ^ 2))) X : ℝ)` is super-polynomial. -/
theorem isSuperPolynomial_maxSeparatedCard_zpow_neg_sq_sqrt_log_floor {α : ℝ}
    (hdim : coveringDim X = ⊤) (hα : 1 < α) :
    IsSuperPolynomial (fun n : ℕ ↦ (maxSeparatedCard
      (α ^ (-((((⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) ^ 2 : ℕ) : ℤ)))) X : ℝ)) := by
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hm_lim : Tendsto (fun n : ℕ ↦ (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) ^ 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop ((M : ℝ) ^ 2))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hs : (M : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg M)]; exact Real.sqrt_le_sqrt (hN n hn)
      have := le_trans (Nat.le_floor hs) (Nat.le_succ _); nlinarith
  refine isSuperPolynomial_maxSeparatedCard_of_log_one_div_ge hdim
    (tendsto_zpow_neg_nat_nhdsGT_zero hα hm_lim) hlogα ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [one_div, zpow_neg, inv_inv, zpow_natCast, Real.log_pow, mul_comm (Real.log α)]
  refine mul_le_mul_of_nonneg_right ?_ hlogα.le
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsqrt_le :
      Real.sqrt (Real.log (n : ℝ)) ≤ ((⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  calc Real.log (n : ℝ) = (Real.sqrt (Real.log (n : ℝ))) ^ 2 := (Real.sq_sqrt hlog_nn).symm
    _ ≤ (((⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = (((⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl

end SuperPolynomialSeparation

end Papers.arxiv_2104_02358

end
