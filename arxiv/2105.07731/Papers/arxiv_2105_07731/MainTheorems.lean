module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Kartun-Giles, Kostas Koufos,
   Nicolas Privault, "Connectivity of 1d random geometric graphs", arXiv:2105.07731 (v2),
   https://arxiv.org/abs/2105.07731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_07731.PathEnumeration
public import Papers.arxiv_2105_07731.RandomGeometricGraph

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Homogeneous Poisson Point Process Bridge and Multi-Hop Connectivity Theorems

This module formalizes under standard Lean axioms the homogeneous Poisson point process
$\mathcal{P}_\lambda \subset [0, 1]$ on `ProbabilityTheory.PointConfig ℝ`, its interval and lens
count laws and spatial independence, the conditional spatial-permutation bridge under
`ProbabilityTheory.cond` to `fixedLensSampleMeasure`, and the conditional and unconditional
probability mass functions and probability generating functions of the $k$-hop path count
$\sigma_k$ between $0$ and $1$ (`arXiv:2105.07731v2`).

## Main declarations (`namespace Papers.arxiv_2105_07731`)

- `pppUnitInterval`, `isProbabilityMeasure_pppUnitInterval`, `pppUnitInterval_zero`,
  `isPoissonRandomMeasure_toMeasure_pppUnitInterval`, `intervalCount`, `hasLaw_intervalCount`,
  `prob_intervalCount_eq`, `iIndepFun_ncard_inter_of_disjoint`,
  `indepFun_intervalCount_of_disjoint`, `lensCount`, `hasLaw_lensCount`, `iIndepFun_lensCount`,
  `hasLaw_lensCount_pi`, `prob_lensCount_eq_pos`, `lensCountEvent`: homogeneous PPP on $[0, 1]$ and
  disjoint window and lens counts.
- `measurable_oneHopCount_pts`, `prob_pppUnitInterval_oneHopCount`,
  `integral_pppUnitInterval_pow_oneHopCount`, `oneHopCount_discrepancy_at_one`,
  `measurable_kHopCount_pts`, `hasLaw_twoHopCount`, `prob_pppUnitInterval_twoHopCount_eq`,
  `twoHopCount_missing_lambda_counterexample`, `cond_twoHopCount_pmf`, `cond_twoHopCount_eq`,
  `cond_twoHopPGF_ne_coeffExtract_formula`, `integrable_pppUnitInterval_pow_twoHopCount`,
  `integral_pppUnitInterval_pow_twoHopCount`: Giry measurability and $k = 1, 2$ boundary laws.
- `cond_pppUnitInterval_kHopCount_eq_fixedLensSampleMeasure`,
  `integrable_cond_pppUnitInterval_pow_kHopCount`, `integral_cond_pppUnitInterval_pow_kHopCount`:
  conditional PPP spatial-permutation bridge to `fixedLensSampleMeasure`.
- `thm1_cond_kHopCount_pmf`, `thm1_cond_kHopCount_pmf_expanded`, `summable_uncond_kHopCount_pmf`,
  `thm1_uncond_kHopCount_pmf`, `thm2_cond_kHopCount_pgf`, `thm2_cond_kHopCount_pgf_expanded`,
  `integrable_pow_kHopCount_of_abs_le_one`, `summable_uncond_kHopCount_pgf`,
  `thm2_uncond_kHopCount_pgf`, `cor1_cond_threeHop_pmf`, `cor1_uncond_threeHop_pmf`,
  `cor2_cond_threeHop_pgf_coeffExtract`, `cor2_cond_threeHop_pgf_qBinom`, `cor2_cond_threeHop_pgf`,
  `cor2_uncond_threeHop_pgf`, `nonvacuity_fourHop_benchmark`: multi-hop PMF/PGF theorems, three-hop
  Ferrers/$q$-binomial corollaries, and four-hop $[4 \times 4 \times 4]$ benchmark non-vacuity.

## Source correspondence (`1d.tex`, `arXiv:2105.07731v2`)

- Section 3.1 (`1d.tex:300-306`) & Section 4.1.1, Eq. (4.2) (`1d.tex:533-546`):
  `pppUnitInterval`, `intervalCount`, `prob_intervalCount_eq`, `indepFun_intervalCount_of_disjoint`,
  `lensCount`, `hasLaw_lensCount`, `iIndepFun_lensCount`.
- Section 2.2 & Proofs (`1d.tex:231, 553, 623`): `prob_pppUnitInterval_oneHopCount`,
  `hasLaw_twoHopCount`, `prob_pppUnitInterval_twoHopCount_eq`, `cond_twoHopCount_eq`,
  `integral_pppUnitInterval_pow_twoHopCount`.
- Theorem 1, Eq. (2.6) (`1d.tex:232-238`), Theorem 2, Eq. (2.7) (`1d.tex:242-251`),
  Corollaries 1--2, Eqs. (2.8)--(2.9) (`1d.tex:256-268`), Section 3.4 (`1d.tex:471-485`):
  `thm1_cond_kHopCount_pmf`, `thm1_uncond_kHopCount_pmf`, `thm2_cond_kHopCount_pgf`,
  `thm2_uncond_kHopCount_pgf`, `cor1_cond_threeHop_pmf`, `cor1_uncond_threeHop_pmf`,
  `cor2_cond_threeHop_pgf`, `cor2_uncond_threeHop_pgf`, `nonvacuity_fourHop_benchmark`.

## Formalization Notes

- In lines 231, 553, and 623 of `1d.tex` (`arXiv:2105.07731v2`), $\sigma_1$ is written
  $\mathbf{1}_{\{r_0 \ge 1\}}$ whereas strict adjacency $|x - y| < r_0$ gives $\sigma_1 = 0$ almost
  surely at $r_0 = 1$ (`oneHopCount_discrepancy_at_one`), and $\sigma_2$ is written
  $\mathrm{Poisson}(2 r_0 - 1)$ omitting $\lambda$ (`twoHopCount_missing_lambda_counterexample`;
  sharp law `hasLaw_twoHopCount`).
- In Theorem 2 (`1d.tex:242-250`), Eq. (2.7) is stated for $k \ge 2$ rather than $k \ge 3$; for
  $k = 2$ and $m_1 \ge 1$, the conditional PGF on `pppUnitInterval lam` equals $q^{m_1}$ and is
  strictly smaller than the extracted negative-binomial product on $q \in (0, 1)$ when $S_0 = 0$
  (`cond_twoHopPGF_ne_coeffExtract_formula`), while $k \ge 3$ holds sharply
  (`thm2_cond_kHopCount_pgf`, `thm2_uncond_kHopCount_pgf`).
-/

public section

open Bornology Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Polynomial PowerSeries

namespace Papers.arxiv_2105_07731

/-! ### 1. Homogeneous Poisson Point Process on `[0, 1]` and Disjoint Window Counts -/

/-- Homogeneous Poisson point process $\mathcal{P}_\lambda \subset [0, 1]$ of intensity
$\lambda \ge 0$ times Lebesgue measure, realized on `ProbabilityTheory.PointConfig ℝ`. -/
noncomputable def pppUnitInterval (lam : ℝ) : Measure (PointConfig ℝ) :=
  windowPoissonConfigMeasure (Real.toNNReal lam) (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)

/-- Explicit definition of `pppUnitInterval`. -/
theorem pppUnitInterval_def (lam : ℝ) :
    pppUnitInterval lam =
      windowPoissonConfigMeasure (Real.toNNReal lam) (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) :=
  (rfl)

/-- `pppUnitInterval lam` is a probability measure on `PointConfig ℝ` for every `lam : ℝ`. -/
instance isProbabilityMeasure_pppUnitInterval (lam : ℝ) :
    IsProbabilityMeasure (pppUnitInterval lam) := by
  rw [pppUnitInterval_def]; infer_instance

/-- At zero intensity $\lambda = 0$, `pppUnitInterval 0` concentrates on the empty configuration. -/
@[simp]
theorem pppUnitInterval_zero : pppUnitInterval 0 = Measure.dirac PointConfig.empty := by
  rw [pppUnitInterval_def, Real.toNNReal_zero, windowPoissonConfigMeasure_zero_left]

/-- Under `pppUnitInterval lam`, `PointConfig.toMeasure` is a Poisson random measure with intensity
`((Real.toNNReal lam) • volume).restrict [0, 1]`. -/
theorem isPoissonRandomMeasure_toMeasure_pppUnitInterval (lam : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure (pppUnitInterval lam) PointConfig.toMeasure
      (((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [pppUnitInterval_def]
  exact isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure
    (Real.toNNReal lam) (volume : Measure ℝ) measurableSet_Icc

private theorem natFloor_toMeasure_eq_ncard {A : Set ℝ} (hAb : IsBounded A) (hAm : MeasurableSet A)
    (ω : PointConfig ℝ) : ⌊(ω.toMeasure A).toNNReal⌋₊ = (ω.pts ∩ A).ncard := by
  rw [ω.toMeasure_apply hAm, ← (ω.finite_inter hAb).cast_ncard_eq, ENat.toENNReal_coe,
    ENNReal.toNNReal_natCast, Nat.floor_natCast]

private theorem intensity_pppUnitInterval_lt_top (lam : ℝ) (A : Set ℝ) :
    (((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)) A < ∞ := by
  calc (((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)) A
      ≤ (((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)) Set.univ :=
        measure_mono (Set.subset_univ A)
    _ = (Real.toNNReal lam : ℝ≥0∞) * volume (Set.Icc (0 : ℝ) 1) := by
        rw [Measure.restrict_apply_univ, smul_apply, ENNReal.smul_def, smul_eq_mul]
    _ < ∞ := by
        rw [Real.volume_Icc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

private theorem toNNReal_intensity_of_subset_Icc {lam w : ℝ} (hlam : 0 ≤ lam) {A : Set ℝ}
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) (hvol : volume A = ENNReal.ofReal w) :
    ((((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)) A).toNNReal =
      Real.toNNReal (lam * w) := by
  rw [Measure.restrict_eq_self _ hsub, smul_apply, ENNReal.smul_def, smul_eq_mul, hvol,
    show ENNReal.ofReal w = (w.toNNReal : ℝ≥0∞) from rfl, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, ← Real.toNNReal_mul hlam]

private theorem hasLaw_ncard_inter_of_subset_Icc {lam w : ℝ} (hlam : 0 ≤ lam) {A : Set ℝ}
    (hAb : IsBounded A) (hAm : MeasurableSet A) (hsub : A ⊆ Set.Icc (0 : ℝ) 1)
    (hvol : volume A = ENNReal.ofReal w) :
    HasLaw (fun ω : PointConfig ℝ ↦ (ω.pts ∩ A).ncard)
      (poissonMeasure (Real.toNNReal (lam * w))) (pppUnitInterval lam) := by
  have hlaw := (isPoissonRandomMeasure_toMeasure_pppUnitInterval lam).hasLaw_natFloor hAm
    (intensity_pppUnitInterval_lt_top lam A)
  rwa [toNNReal_intensity_of_subset_Icc hlam hsub hvol,
    show (fun ω : PointConfig ℝ ↦ ⌊(ω.toMeasure A).toNNReal⌋₊) =
      fun ω ↦ (ω.pts ∩ A).ncard from funext (natFloor_toMeasure_eq_ncard hAb hAm)] at hlaw

/-- Number of configuration points $N(a, b] = \#(\omega \cap (a, b])$ in the half-open interval
$(a, b] \subseteq \mathbb{R}$. -/
noncomputable def intervalCount (a b : ℝ) (ω : PointConfig ℝ) : ℕ := (ω.pts ∩ Set.Ioc a b).ncard

/-- Explicit definition of `intervalCount`. -/
theorem intervalCount_def (a b : ℝ) (ω : PointConfig ℝ) :
    intervalCount a b ω = (ω.pts ∩ Set.Ioc a b).ncard := (rfl)

/-- Measurability of `intervalCount a b` on `PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_intervalCount (a b : ℝ) : Measurable (intervalCount a b) := by
  rw [funext (intervalCount_def a b)]
  exact measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioc a b) measurableSet_Ioc

/-- For $\lambda \ge 0$, $0 \le a$, and $b \le 1$, `intervalCount a b` has law
`poissonMeasure (Real.toNNReal (lam * (b - a)))` under `pppUnitInterval lam`. -/
theorem hasLaw_intervalCount {lam a b : ℝ} (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : b ≤ 1) :
    HasLaw (intervalCount a b) (poissonMeasure (Real.toNNReal (lam * (b - a))))
      (pppUnitInterval lam) := by
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have h := hasLaw_ncard_inter_of_subset_Icc hlam (Metric.isBounded_Ioc a b) measurableSet_Ioc hsub
    Real.volume_Ioc
  rwa [← funext (intervalCount_def a b)] at h

private theorem measureReal_eq_of_hasLaw_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {ν : Measure ℕ} (hX : Measurable X) (hLaw : HasLaw X ν P) (n : ℕ) :
    P.real {ω | X ω = n} = ν.real {n} := by
  rw [measureReal_def, measureReal_def, ← hLaw.map_eq,
    Measure.map_apply hX (measurableSet_singleton n)]; rfl

/-- Explicit Poisson probability mass formula for `intervalCount a b` on $[0, 1]$: for
$\lambda \ge 0$ and $0 \le a \le b \le 1$,
$\mathbb{P}(N(a, b] = n) = \frac{(\lambda (b - a))^n}{n!} e^{-\lambda (b - a)}$. -/
theorem prob_intervalCount_eq {lam a b : ℝ} (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (n : ℕ) :
    (pppUnitInterval lam).real {ω | intervalCount a b ω = n} =
      (lam * (b - a)) ^ n / (n.factorial : ℝ) * Real.exp (-(lam * (b - a))) := by
  rw [measureReal_eq_of_hasLaw_nat (measurable_intervalCount a b)
      (hasLaw_intervalCount hlam ha hb) n,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hlam (sub_nonneg.mpr hab))]
  ring

/-- Point counts `ω ↦ (ω.pts ∩ A i).ncard` in any family of pairwise-disjoint bounded measurable
subsets of $\mathbb{R}$ are mutually independent under `pppUnitInterval lam`. -/
theorem iIndepFun_ncard_inter_of_disjoint (lam : ℝ) {ι : Type*} {A : ι → Set ℝ}
    (hAb : ∀ i, IsBounded (A i)) (hAm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) :
    iIndepFun (fun i (ω : PointConfig ℝ) ↦ (ω.pts ∩ A i).ncard) (pppUnitInterval lam) := by
  have hind := ((isPoissonRandomMeasure_toMeasure_pppUnitInterval lam).iIndepFun_eval hAm hd).comp
    (fun _ (x : ℝ≥0∞) ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ by fun_prop)
  convert hind using 1; ext i ω; exact (natFloor_toMeasure_eq_ncard (hAb i) (hAm i) ω).symm

/-- Point counts `intervalCount a₁ b₁` and `intervalCount a₂ b₂` in disjoint half-open intervals
$(a_1, b_1]$ and $(a_2, b_2]$ are independent under `pppUnitInterval lam`. -/
theorem indepFun_intervalCount_of_disjoint (lam : ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (hd : Disjoint (Set.Ioc a₁ b₁) (Set.Ioc a₂ b₂)) :
    IndepFun (intervalCount a₁ b₁) (intervalCount a₂ b₂) (pppUnitInterval lam) := by
  let A : Bool → Set ℝ := fun c ↦ _root_.cond c (Set.Ioc a₁ b₁) (Set.Ioc a₂ b₂)
  have hAb : ∀ c, IsBounded (A c) := fun c ↦
    Bool.rec (Metric.isBounded_Ioc a₂ b₂) (Metric.isBounded_Ioc a₁ b₁) c
  have hAm : ∀ c, MeasurableSet (A c) := fun c ↦ Bool.rec measurableSet_Ioc measurableSet_Ioc c
  have hi := (iIndepFun_ncard_inter_of_disjoint lam hAb hAm
    (pairwise_disjoint_on_bool.mpr hd)).indepFun (i := true) (j := false) (by decide)
  dsimp only [A, _root_.cond] at hi
  rwa [← funext (intervalCount_def a₁ b₁), ← funext (intervalCount_def a₂ b₂)] at hi

private theorem isBounded_lens (k j : ℕ) (r₀ : ℝ) : IsBounded (lens k j r₀) := by
  rw [lens_def]; exact Metric.isBounded_ball.subset Set.inter_subset_left

/-- Point count $m_{j+1} = \#(\omega \cap L_{j+1})$ in `lens k (j + 1) r₀` for `j : Fin (k - 1)`. -/
noncomputable def lensCount (k : ℕ) (r₀ : ℝ) (j : Fin (k - 1)) (ω : PointConfig ℝ) : ℕ :=
  (ω.pts ∩ lens k (j.1 + 1) r₀).ncard

/-- Explicit definition of `lensCount`. -/
theorem lensCount_def (k : ℕ) (r₀ : ℝ) (j : Fin (k - 1)) (ω : PointConfig ℝ) :
    lensCount k r₀ j ω = (ω.pts ∩ lens k (j.1 + 1) r₀).ncard := (rfl)

/-- Measurability of `lensCount k r₀ j` on `PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_lensCount (k : ℕ) (r₀ : ℝ) (j : Fin (k - 1)) :
    Measurable (lensCount k r₀ j) := by
  rw [funext (lensCount_def k r₀ j)]
  exact measurable_ncard_inter_of_isBounded (isBounded_lens k (j.1 + 1) r₀)
    (measurableSet_lens k (j.1 + 1) r₀)

/-- In the non-overlapping regime $2 \le k$ and $1 / k < r_0 < 1 / (k - 1)$, each per-lens count
`lensCount k r₀ j` has law $\mathrm{Poisson}(\lambda (k r_0 - 1))$ under `pppUnitInterval lam`
for $\lambda \ge 0$. -/
theorem hasLaw_lensCount {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (j : Fin (k - 1)) :
    HasLaw (lensCount k r₀ j)
      (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))) (pppUnitInterval lam) := by
  have hsub : lens k (j.1 + 1) r₀ ⊆ Set.Icc (0 : ℝ) 1 :=
    (lens_subset_Ioo_zero_one hk hr_lo hr_hi (by omega) (by omega)).trans Set.Ioo_subset_Icc_self
  have h := hasLaw_ncard_inter_of_subset_Icc hlam (isBounded_lens k (j.1 + 1) r₀)
    (measurableSet_lens k (j.1 + 1) r₀) hsub (volume_lens hk hr_lo hr_hi (by omega) (by omega))
  rwa [← funext (lensCount_def k r₀ j)] at h

/-- Mutual independence of `lensCount k r₀` across all $k - 1$ lenses in the non-overlapping regime
$2 \le k$ and $1 / k < r_0 < 1 / (k - 1)$. -/
theorem iIndepFun_lensCount (lam : ℝ) {r₀ : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    iIndepFun (lensCount k r₀) (pppUnitInterval lam) := by
  convert iIndepFun_ncard_inter_of_disjoint lam
    (fun j : Fin (k - 1) ↦ isBounded_lens k (j.1 + 1) r₀)
    (fun j : Fin (k - 1) ↦ measurableSet_lens k (j.1 + 1) r₀)
    (fun i j hij ↦ disjoint_lens_of_ne hk hr_lo hr_hi (by omega) (by omega) (by omega) (by omega)
      fun heq ↦ hij (Fin.ext (Nat.add_right_cancel heq))) using 1
  ext j ω; exact lensCount_def k r₀ j ω

/-- Joint product Poisson law of `ω ↦ (fun j ↦ lensCount k r₀ j ω)` under `pppUnitInterval lam` in
the non-overlapping regime for $\lambda \ge 0$. -/
theorem hasLaw_lensCount_pi {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    HasLaw (fun ω (j : Fin (k - 1)) ↦ lensCount k r₀ j ω)
      (Measure.pi fun _ : Fin (k - 1) ↦
        poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))))
      (pppUnitInterval lam) :=
  iIndepFun.hasLaw_pi (hasLaw_lensCount hlam hk hr_lo hr_hi)
    (iIndepFun_lensCount lam hk hr_lo hr_hi)

/-- Event `{ω | ∀ j, lensCount k r₀ j ω = m j}` prescribing the exact point count $m_j$ in each
intermediate lens $L_1, \dots, L_{k-1}$. -/
def lensCountEvent (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) : Set (PointConfig ℝ) :=
  {ω | ∀ j : Fin (k - 1), lensCount k r₀ j ω = m j}

/-- Explicit definition of `lensCountEvent`. -/
theorem lensCountEvent_def (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    lensCountEvent k r₀ m = {ω | ∀ j : Fin (k - 1), lensCount k r₀ j ω = m j} := (rfl)

/-- Membership characterization for `lensCountEvent k r₀ m`. -/
@[simp, grind =]
theorem mem_lensCountEvent {k : ℕ} {r₀ : ℝ} {m : Fin (k - 1) → ℕ} {ω : PointConfig ℝ} :
    ω ∈ lensCountEvent k r₀ m ↔ ∀ j : Fin (k - 1), lensCount k r₀ j ω = m j := Iff.rfl

/-- Measurability of `lensCountEvent k r₀ m` in `PointConfig ℝ`. -/
theorem measurableSet_lensCountEvent (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    MeasurableSet (lensCountEvent k r₀ m) := by
  rw [show lensCountEvent k r₀ m = ⋂ j : Fin (k - 1), lensCount k r₀ j ⁻¹' {m j} by ext ω; simp]
  exact MeasurableSet.iInter fun j ↦ measurable_lensCount k r₀ j (measurableSet_singleton (m j))

private theorem lensCountEvent_eq_vec (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    lensCountEvent k r₀ m = {ω | (fun j ↦ lensCount k r₀ j ω) = m} := by ext ω; simp [funext_iff]

/-- Exact probability of `lensCountEvent k r₀ m` in `ℝ≥0∞` under `pppUnitInterval lam` in the
non-overlapping regime for $\lambda \ge 0$. -/
theorem prob_lensCountEvent_eq {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) :
    (pppUnitInterval lam) (lensCountEvent k r₀ m) =
      ∏ j : Fin (k - 1), poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))) {m j} := by
  have hmeas : Measurable (fun (ω : PointConfig ℝ) (j : Fin (k - 1)) ↦ lensCount k r₀ j ω) :=
    measurable_pi_iff.mpr (measurable_lensCount k r₀)
  have hset : lensCountEvent k r₀ m =
      (fun ω j ↦ lensCount k r₀ j ω) ⁻¹' (Set.univ.pi fun j ↦ {m j}) := by ext ω; simp
  rw [hset, ← Measure.map_apply hmeas
      (MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (m j)),
    (hasLaw_lensCount_pi hlam hk hr_lo hr_hi).map_eq, Measure.pi_pi]

/-- Real-valued probability of `lensCountEvent k r₀ m` under `pppUnitInterval lam` in the
non-overlapping regime for $\lambda \ge 0$. -/
theorem probReal_lensCountEvent_eq {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) :
    (pppUnitInterval lam).real (lensCountEvent k r₀ m) =
      ∏ j : Fin (k - 1),
        (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j} := by
  rw [measureReal_def, prob_lensCountEvent_eq hlam hk hr_lo hr_hi m, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- Nonvanishing and strict positivity of `(pppUnitInterval lam) (lensCountEvent k r₀ m)` when
$\lambda > 0$ in the non-overlapping regime. -/
theorem prob_lensCountEvent_ne_zero {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) :
    (pppUnitInterval lam) (lensCountEvent k r₀ m) ≠ 0 ∧
      0 < (pppUnitInterval lam).real (lensCountEvent k r₀ m) := by
  have hr_pos : 0 < Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)) :=
    Real.toNNReal_pos.mpr (mul_pos hlam (lens_width_pos (by omega) hr_lo))
  have hpos : 0 < (pppUnitInterval lam).real (lensCountEvent k r₀ m) := by
    rw [probReal_lensCountEvent_eq hlam.le hk hr_lo hr_hi m]
    exact Finset.prod_pos fun j _ ↦ poissonMeasure_real_singleton_pos (m j) hr_pos
  exact ⟨fun hz ↦ hpos.ne' (by simp [measureReal_def, hz]), hpos⟩

/-- Every prescribed lens-count vector `m : Fin (k - 1) → ℕ` occurs with strictly positive
probability under `pppUnitInterval lam` when $\lambda > 0$ in the non-overlapping regime. -/
theorem prob_lensCount_eq_pos {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) :
    (pppUnitInterval lam) {ω | (fun j ↦ lensCount k r₀ j ω) = m} ≠ 0 ∧
      0 < (pppUnitInterval lam).real {ω | (fun j ↦ lensCount k r₀ j ω) = m} := by
  rw [← lensCountEvent_eq_vec]; exact prob_lensCountEvent_ne_zero hlam hk hr_lo hr_hi m

/-- Conditioning `pppUnitInterval lam` on `lensCountEvent k r₀ m` yields a probability measure when
$\lambda > 0$ in the non-overlapping regime. -/
theorem isProbabilityMeasure_cond_lensCountEvent {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam)
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)) :=
  ProbabilityTheory.cond_isProbabilityMeasure (prob_lensCountEvent_ne_zero hlam hk hr_lo hr_hi m).1

/-! ### 2. Giry Measurability of `kHopCount` and Boundary Cases $k = 1, 2$ -/

/-- Measurability of the one-hop path count `ω ↦ kHopCount ω.pts r₀ 1` on `PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_oneHopCount_pts (r₀ : ℝ) :
    Measurable (fun ω : PointConfig ℝ ↦ kHopCount ω.pts r₀ 1) := by
  rw [show (fun ω : PointConfig ℝ ↦ kHopCount ω.pts r₀ 1) =
      fun _ ↦ if 1 < r₀ then 1 else 0 from funext fun ω ↦ oneHopCount_eq ω.pts r₀]
  exact measurable_const

/-- Exact probability mass function of $\sigma_1$ under `pppUnitInterval lam`. -/
theorem prob_pppUnitInterval_oneHopCount (lam r₀ : ℝ) (n : ℕ) :
    (pppUnitInterval lam).real {ω | kHopCount ω.pts r₀ 1 = n} =
      if n = (if 1 < r₀ then 1 else 0) then 1 else 0 := by
  simp_rw [oneHopCount_eq]
  by_cases hn : n = (if 1 < r₀ then 1 else 0)
  · rw [ite_eq_left hn, show {ω : PointConfig ℝ | (if 1 < r₀ then 1 else 0) = n} = Set.univ by
      ext ω; simp [hn]]; exact probReal_univ
  · rw [ite_eq_right hn, show {ω : PointConfig ℝ | (if 1 < r₀ then 1 else 0) = n} = ∅ by
      ext ω; simp [Ne.symm hn]]; exact measureReal_empty

/-- Exact probability generating function of $\sigma_1$ under `pppUnitInterval lam`. -/
theorem integral_pppUnitInterval_pow_oneHopCount (lam r₀ q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 1 ∂(pppUnitInterval lam) = if 1 < r₀ then q else 1 := by
  simp_rw [oneHopCount_eq]; rw [integral_const, probReal_univ, one_smul]; split_ifs <;> simp

/-- Boundary discrepancy witness at $r_0 = 1$ on `pppUnitInterval lam`: under strict edge adjacency
$|x - y| < r_0$, $\sigma_1 = 0$ almost surely at $r_0 = 1$, whereas
$\mathbf{1}_{\{r_0 \ge 1\}} = 1$. -/
theorem oneHopCount_discrepancy_at_one (lam : ℝ) :
    (pppUnitInterval lam).real {ω | kHopCount ω.pts 1 1 = 0} = 1 ∧
      (if (1 : ℝ) ≤ 1 then (1 : ℕ) else 0) = 1 := by
  refine ⟨?_, by norm_num⟩; rw [prob_pppUnitInterval_oneHopCount]; norm_num

private def chainSet (k : ℕ) (r₀ : ℝ) : Set (Fin (k - 1) → ℝ) :=
  {x | (∀ j : Fin (k - 1), x j ∈ lens k (j.1 + 1) r₀) ∧
    ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀}

private theorem measurableSet_chainSet (k : ℕ) (r₀ : ℝ) : MeasurableSet (chainSet k r₀) := by
  have h1 : MeasurableSet {x : Fin (k - 1) → ℝ | ∀ j, x j ∈ lens k (j.1 + 1) r₀} := by
    rw [show {x : Fin (k - 1) → ℝ | ∀ j, x j ∈ lens k (j.1 + 1) r₀} =
        ⋂ j : Fin (k - 1), (fun x : Fin (k - 1) → ℝ ↦ x j) ⁻¹' lens k (j.1 + 1) r₀ by ext x; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_lens k (j.1 + 1) r₀).preimage (measurable_pi_apply j)
  let I := {j : ℕ // j + 1 < k - 1}
  have : Finite I := Finite.of_injective (fun j : I ↦ (⟨j.1, by omega⟩ : Fin (k - 1)))
    fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  have h2 : MeasurableSet {x : Fin (k - 1) → ℝ |
      ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀} := by
    rw [show {x : Fin (k - 1) → ℝ |
          ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀} =
        ⋂ p : I, {x : Fin (k - 1) → ℝ | x ⟨p.1 + 1, p.2⟩ - x ⟨p.1, by omega⟩ < r₀} by
      ext x; simp [I]]
    exact MeasurableSet.iInter fun p ↦ measurableSet_lt
      ((measurable_pi_apply (⟨p.1 + 1, p.2⟩ : Fin (k - 1))).sub
        (measurable_pi_apply (⟨p.1, by omega⟩ : Fin (k - 1)))) measurable_const
  exact h1.inter h2

private noncomputable def iterFinLIntegral :
    ∀ {d : ℕ}, ((Fin d → ℝ) → ℝ≥0∞) → (Fin d → Measure ℝ) → ℝ≥0∞
  | 0, f, _ => f Fin.elim0
  | _ + 1, f, ξ =>
    {ν : Measure ℝ | ν Set.univ < ∞}.indicator
      (fun ν ↦ ∫⁻ x₀ in Set.univ,
        iterFinLIntegral (fun tail ↦ f (Fin.cons x₀ tail)) (Fin.tail ξ) ∂ν) (ξ 0)

private theorem measurable_finCons_pair {α : Type*} [MeasurableSpace α] {d : ℕ}
    {u : α → ℝ} {v : α → Fin d → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.cons (α := fun _ ↦ ℝ) (u a) (v a) :=
  measurable_pi_iff.mpr fun j ↦ Fin.cases hu (fun i ↦ (measurable_pi_apply i).comp hv) j

private theorem measurable_iterFinLIntegral_param :
    ∀ {d : ℕ} {α : Type*} [MeasurableSpace α] {F : α × (Fin d → ℝ) → ℝ≥0∞}, Measurable F →
      Measurable fun p : α × (Fin d → Measure ℝ) ↦ iterFinLIntegral (fun x ↦ F (p.1, x)) p.2
  | 0, _, _, _, hF =>
    hF.comp (measurable_fst.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → ℝ))))
  | d + 1, α, _, F, hF => by
    let F' : ((α × (Fin d → Measure ℝ)) × ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
      fun q ↦ F (q.1.1.1, Fin.cons q.1.2 q.2)
    have hF' : Measurable F' := hF.comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_finCons_pair (measurable_snd.comp measurable_fst) measurable_snd))
    let H : (α × (Fin d → Measure ℝ)) × ℝ → ℝ≥0∞ :=
      fun r ↦ iterFinLIntegral (fun tail ↦ F' (r, tail)) r.1.2
    have hH : Measurable H := (measurable_iterFinLIntegral_param hF').comp
      (measurable_id.prodMk (measurable_snd.comp measurable_fst))
    have hstep := Measure.measurable_indicator_lt_top_setLIntegral_param
      (α := α × (Fin d → Measure ℝ)) MeasurableSet.univ
      (g := fun q : (α × (Fin d → Measure ℝ)) × ℝ × Measure ℝ ↦ H (q.1, q.2.1))
      (hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have htail : Measurable fun p : α × (Fin (d + 1) → Measure ℝ) ↦ Fin.tail p.2 :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd
    convert hstep.comp ((measurable_fst.prodMk htail).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)) using 1
    ext ⟨_, _⟩; rfl

private theorem finset_sum_dirac_apply {ι : Type*} (s : Finset ι) (x : ι → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (∑ i ∈ s, Measure.dirac (x i)) B = ∑ i ∈ s, B.indicator (1 : ℝ → ℝ≥0∞) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ hB, ih, Finset.sum_insert ha]

private theorem lintegral_sum_finset_dirac {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' (x a) hg, ih,
      Finset.sum_insert ha]

private theorem iterFinLIntegral_sum_dirac :
    ∀ {d : ℕ} (m : Fin d → ℕ) (X : ∀ j : Fin d, Fin (m j) → ℝ)
      {f : (Fin d → ℝ) → ℝ≥0∞}, Measurable f →
      iterFinLIntegral f (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)) =
        ∑ idx : (∀ j : Fin d, Fin (m j)), f (fun j ↦ X j (idx j))
  | 0, m, X, f, _ => by
    let idx₀ : ∀ j : Fin 0, Fin (m j) := fun j ↦ Fin.elim0 j
    rw [Finset.sum_eq_single idx₀
      (fun _ _ hne ↦ False.elim (hne (funext fun j ↦ Fin.elim0 j)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ idx₀)))]
    exact congrArg f (funext fun j ↦ Fin.elim0 j)
  | d + 1, m, X, f, hf => by
    let ξ₀ : Measure ℝ := ∑ i : Fin (m 0), Measure.dirac (X 0 i)
    have hlt : ξ₀ ∈ {ν : Measure ℝ | ν Set.univ < ∞} := by
      change ξ₀ Set.univ < ∞; rw [finset_sum_dirac_apply _ _ MeasurableSet.univ]
      simp [ENNReal.natCast_lt_top]
    let G : ℝ → ℝ≥0∞ := fun x₀ ↦
      iterFinLIntegral (fun tail ↦ f (Fin.cons x₀ tail))
        (fun j : Fin d ↦ ∑ i : Fin (m j.succ), Measure.dirac (X j.succ i))
    have hG_meas : Measurable G :=
      (measurable_iterFinLIntegral_param (α := ℝ)
        (F := fun q : ℝ × (Fin d → ℝ) ↦ f (Fin.cons q.1 q.2))
        (hf.comp (measurable_finCons_pair measurable_fst measurable_snd))).comp
        (measurable_id.prodMk measurable_const)
    change {ν : Measure ℝ | ν Set.univ < ∞}.indicator (fun ν ↦ ∫⁻ x₀ in Set.univ, G x₀ ∂ν) ξ₀ = _
    rw [Set.indicator_of_mem hlt, Measure.restrict_univ,
      lintegral_sum_finset_dirac Finset.univ (X 0) hG_meas]
    have hih : ∀ i₀ : Fin (m 0), G (X 0 i₀) =
        ∑ idx : (∀ j : Fin d, Fin (m j.succ)),
          f (Fin.cons (X 0 i₀) (fun j ↦ X j.succ (idx j))) := fun i₀ ↦
      iterFinLIntegral_sum_dirac (Fin.tail m) (fun j ↦ X j.succ)
        (hf.comp (measurable_finCons_pair measurable_const measurable_id))
    simp_rw [hih, ← Fintype.sum_prod_type']
    rw [← (Fin.consEquiv (fun j ↦ Fin (m j))).sum_comp (fun idx ↦ f (fun j ↦ X j (idx j)))]
    exact Finset.sum_congr rfl fun p _ ↦ congrArg f
      (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)

private noncomputable def chainCountMeasure (k : ℕ) (r₀ : ℝ) (ξ : Fin (k - 1) → Measure ℝ) : ℕ :=
  ⌊(iterFinLIntegral ((chainSet k r₀).indicator 1) ξ).toNNReal⌋₊

private theorem measurable_chainCountMeasure (k : ℕ) (r₀ : ℝ) :
    Measurable (chainCountMeasure k r₀) := by
  have hF : Measurable fun p : Unit × (Fin (k - 1) → ℝ) ↦
      (chainSet k r₀).indicator (1 : (Fin (k - 1) → ℝ) → ℝ≥0∞) p.2 :=
    (measurable_one.indicator (measurableSet_chainSet k r₀)).comp measurable_snd
  exact ((measurable_iterFinLIntegral_param hF).comp
    ((measurable_const (a := ())).prodMk measurable_id)).ennreal_toNNReal.nat_floor

private theorem chainCountMeasure_sum_dirac_eq_kHopCount {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {m : Fin (k - 1) → ℕ} {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ} {S : Set ℝ}
    (hinj : ∀ j, Function.Injective (X j))
    (hrange : ∀ j : Fin (k - 1), S ∩ lens k (j.1 + 1) r₀ = Set.range (X j)) :
    chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)) = kHopCount S r₀ k := by
  classical
  have hsum := iterFinLIntegral_sum_dirac m X
    (measurable_one.indicator (measurableSet_chainSet k r₀))
  let validIdx : Finset (∀ j : Fin (k - 1), Fin (m j)) :=
    Finset.univ.filter fun idx ↦ (fun j ↦ X j (idx j)) ∈ chainSet k r₀
  have hsum_card : (∑ idx : (∀ j : Fin (k - 1), Fin (m j)),
      (chainSet k r₀).indicator (1 : (Fin (k - 1) → ℝ) → ℝ≥0∞) (fun j ↦ X j (idx j))) =
      (validIdx.card : ℝ≥0∞) := by
    rw [← Finset.sum_filter_of_ne fun _ _ h ↦ h]
    have heq_f : (Finset.univ.filter fun idx : ∀ j : Fin (k - 1), Fin (m j) ↦
        (chainSet k r₀).indicator (1 : (Fin (k - 1) → ℝ) → ℝ≥0∞) (fun j ↦ X j (idx j)) ≠ 0) =
        validIdx := by
      ext idx; by_cases hc : (fun j ↦ X j (idx j)) ∈ chainSet k r₀ <;> simp [validIdx, hc]
    rw [heq_f, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun idx hidx ↦
        (Set.indicator_of_mem (Finset.mem_filter.mp hidx).2 _).trans (Pi.one_apply _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  let invX (j : Fin (k - 1)) (y : ℝ) (hy : y ∈ S ∩ lens k (j.1 + 1) r₀) : Fin (m j) :=
    (Equiv.ofInjective (X j) (hinj j)).symm ⟨y, hrange j ▸ hy⟩
  have hinvX : ∀ j y hy, X j (invX j y hy) = y := fun j y hy ↦
    congrArg Subtype.val ((Equiv.ofInjective (X j) (hinj j)).apply_symm_apply ⟨y, hrange j ▸ hy⟩)
  have hmem_X : ∀ j (i : Fin (m j)), X j i ∈ S ∩ lens k (j.1 + 1) r₀ := fun j i ↦
    (hrange j).symm ▸ ⟨i, rfl⟩
  let φ : validIdx ≃ {x : Fin (k - 1) → ℝ //
      (∀ j : Fin (k - 1), x j ∈ S ∩ lens k (j.1 + 1) r₀) ∧
        ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀} :=
    { toFun := fun idx ↦ ⟨fun j ↦ X j (idx.1 j),
        ⟨fun j ↦ hmem_X j (idx.1 j), (Finset.mem_filter.mp idx.2).2.2⟩⟩
      invFun := fun x ↦ ⟨fun j ↦ invX j (x.1 j) (x.2.1 j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ by dsimp only; rw [hinvX j (x.1 j) (x.2.1 j)]; exact (x.2.1 j).2,
        fun j hj ↦ by
          dsimp only; rw [hinvX ⟨j + 1, hj⟩ (x.1 ⟨j + 1, hj⟩) (x.2.1 ⟨j + 1, hj⟩),
            hinvX ⟨j, by omega⟩ (x.1 ⟨j, by omega⟩) (x.2.1 ⟨j, by omega⟩)]; exact x.2.2 j hj⟩⟩
      left_inv := fun idx ↦ Subtype.ext <| funext fun j ↦
        hinj j (hinvX j (X j (idx.1 j)) (hmem_X j (idx.1 j)))
      right_inv := fun x ↦ Subtype.ext <| funext fun j ↦ hinvX j (x.1 j) (x.2.1 j) }
  have hcard_eq : validIdx.card = kHopCount S r₀ k := by
    rw [kHopCount_def, ← Set.ncard_coe_finset validIdx]
    exact (Set.ncard_congr' ((kHopPathsEquivLensChains S hk hr_lo hr_hi).trans φ.symm)).symm
  dsimp only [chainCountMeasure]
  rw [hsum, hsum_card, hcard_eq, ENNReal.toNNReal_natCast, Nat.floor_natCast]

private theorem restrict_toMeasure_eq_sum_dirac {A : Set ℝ} (hAb : IsBounded A)
    (hAm : MeasurableSet A) (ω : PointConfig ℝ) :
    ∃ (n : ℕ) (f : Fin n → ℝ), Function.Injective f ∧ ω.pts ∩ A = Set.range f ∧
      ω.toMeasure.restrict A = ∑ i : Fin n, Measure.dirac (f i) := by
  classical
  let F : Finset ℝ := (ω.finite_inter hAb).toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h), ?_, ?_⟩
  · ext x; simp only [Set.mem_range]
    exact ⟨fun hx ↦ ⟨e.symm ⟨x, (ω.finite_inter hAb).mem_toFinset.mpr hx⟩, by simp⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (ω.finite_inter hAb).mem_toFinset.mp (e i).2⟩
  · ext B hB
    rw [Measure.restrict_apply hB, ω.toMeasure_apply (hB.inter hAm),
      ← (ω.finite_inter (hAb.subset Set.inter_subset_right)).cast_ncard_eq, ENat.toENNReal_coe,
      finset_sum_dirac_apply Finset.univ (fun i ↦ (e i).1) hB]
    have hset : ω.pts ∩ (B ∩ A) = (fun i : Fin F.card ↦ (e i).1) '' {i | (e i).1 ∈ B} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hxω, hxB, hxA⟩ ↦ ⟨e.symm ⟨x, (ω.finite_inter hAb).mem_toFinset.mpr ⟨hxω, hxA⟩⟩,
        by simpa using hxB, by simp⟩, fun ⟨i, hiB, hix⟩ ↦ ?_⟩
      obtain ⟨hxω, hxA⟩ := (ω.finite_inter hAb).mem_toFinset.mp (e i).2
      exact ⟨hix ▸ hxω, hix ▸ hiB, hix ▸ hxA⟩
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ e.injective (Subtype.ext h)),
      show {i : Fin F.card | (e i).1 ∈ B} = ↑(Finset.univ.filter fun i : Fin F.card ↦ (e i).1 ∈ B)
        by ext i; simp, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : (e i).1 ∈ B <;> simp [hi]

private theorem chainCountMeasure_restrict_toMeasure {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (ω : PointConfig ℝ) :
    chainCountMeasure k r₀ (fun j ↦ ω.toMeasure.restrict (lens k (j.1 + 1) r₀)) =
      kHopCount ω.pts r₀ k := by
  choose m X hinj hrange hmeas_eq using fun j : Fin (k - 1) ↦ restrict_toMeasure_eq_sum_dirac
    (isBounded_lens k (j.1 + 1) r₀) (measurableSet_lens k (j.1 + 1) r₀) ω
  simp_rw [hmeas_eq]; exact chainCountMeasure_sum_dirac_eq_kHopCount hk hr_lo hr_hi hinj hrange

private theorem measurable_restrict_lenses_toMeasure (k : ℕ) (r₀ : ℝ) :
    Measurable fun (ω : PointConfig ℝ) (j : Fin (k - 1)) ↦
      ω.toMeasure.restrict (lens k (j.1 + 1) r₀) :=
  measurable_pi_iff.mpr fun j ↦ Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA, Function.comp_def] using
      (Measure.measurable_coe (hA.inter (measurableSet_lens k (j.1 + 1) r₀))).comp
        PointConfig.measurable_toMeasure

/-- Measurability of `ω ↦ kHopCount ω.pts r₀ k` on `PointConfig ℝ` for $2 \le k$ and
$1 / k < r_0 < 1 / (k - 1)$. -/
@[fun_prop]
theorem measurable_kHopCount_pts {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    Measurable (fun ω : PointConfig ℝ ↦ kHopCount ω.pts r₀ k) := by
  have hcomp := (measurable_chainCountMeasure k r₀).comp (measurable_restrict_lenses_toMeasure k r₀)
  rwa [show chainCountMeasure k r₀ ∘
      (fun (ω : PointConfig ℝ) (j : Fin (k - 1)) ↦ ω.toMeasure.restrict (lens k (j.1 + 1) r₀)) =
      fun ω ↦ kHopCount ω.pts r₀ k from
    funext (chainCountMeasure_restrict_toMeasure hk hr_lo hr_hi)] at hcomp

/-- Exact two-hop ($k = 2$) Poisson law: for $\lambda \ge 0$ and $1 / 2 < r_0 < 1$, $\sigma_2$ has
law $\mathrm{Poisson}(\lambda (2 r_0 - 1))$ under `pppUnitInterval lam`. -/
theorem hasLaw_twoHopCount {lam r₀ : ℝ} (hlam : 0 ≤ lam) (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) :
    HasLaw (fun ω : PointConfig ℝ ↦ kHopCount ω.pts r₀ 2)
      (poissonMeasure (Real.toNNReal (lam * (2 * r₀ - 1)))) (pppUnitInterval lam) := by
  have h := hasLaw_lensCount (k := 2) hlam (by decide) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi) 0
  have hfun : lensCount 2 r₀ 0 = fun ω : PointConfig ℝ ↦ kHopCount ω.pts r₀ 2 :=
    funext fun ω ↦ (lensCount_def 2 r₀ 0 ω).trans (twoHopCount_eq_ncard_lens ω.pts hr_lo hr_hi).symm
  rwa [hfun, show ((2 : ℕ) : ℝ) * r₀ - 1 = 2 * r₀ - 1 by norm_num] at h

/-- Explicit Poisson PMF for $\sigma_2$ under `pppUnitInterval lam` ($\lambda \ge 0$,
$1 / 2 < r_0 < 1$). -/
theorem prob_pppUnitInterval_twoHopCount_eq {lam r₀ : ℝ} (hlam : 0 ≤ lam)
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) (n : ℕ) :
    (pppUnitInterval lam).real {ω | kHopCount ω.pts r₀ 2 = n} =
      (lam * (2 * r₀ - 1)) ^ n / (n.factorial : ℝ) * Real.exp (-(lam * (2 * r₀ - 1))) := by
  rw [measureReal_eq_of_hasLaw_nat (measurable_kHopCount_pts (k := 2) (by decide)
      (by norm_num; exact hr_lo) (by norm_num; exact hr_hi))
      (hasLaw_twoHopCount hlam hr_lo hr_hi) n,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hlam (by linarith))]; ring

/-- Counterexample on `pppUnitInterval 2` at $r_0 = 3 / 4 \in (1 / 2, 1)$ witnessing the necessity
of $\lambda$ in $\sigma_2 \sim \mathrm{Poisson}(\lambda (2 r_0 - 1))$. -/
theorem twoHopCount_missing_lambda_counterexample :
    (pppUnitInterval 2).real {ω | kHopCount ω.pts (3 / 4) 2 = 0} = Real.exp (-1) ∧
      (poissonMeasure (Real.toNNReal (2 * (3 / 4 : ℝ) - 1))).real {0} = Real.exp (-(1 / 2)) ∧
      (pppUnitInterval 2).real {ω | kHopCount ω.pts (3 / 4) 2 = 0} ≠
        (poissonMeasure (Real.toNNReal (2 * (3 / 4 : ℝ) - 1))).real {0} := by
  have h1 : (pppUnitInterval 2).real {ω | kHopCount ω.pts (3 / 4) 2 = 0} = Real.exp (-1) := by
    rw [prob_pppUnitInterval_twoHopCount_eq (by norm_num) (by norm_num) (by norm_num) 0]; norm_num
  have h2 : (poissonMeasure (Real.toNNReal (2 * (3 / 4 : ℝ) - 1))).real {0} =
      Real.exp (-(1 / 2)) := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (by norm_num)]; norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have := Real.exp_injective (h1.symm.trans (heq.trans h2)); norm_num at this

private theorem isProb_and_ae_cond_twoHopCount {lam r₀ : ℝ} (hlam : 0 < lam)
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) (m₁ : ℕ) :
    IsProbabilityMeasure
        (ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}) ∧
      ∀ᵐ ω ∂(ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}),
        kHopCount ω.pts r₀ 2 = m₁ := by
  have heq : {ω : PointConfig ℝ | lensCount 2 r₀ 0 ω = m₁} = lensCountEvent 2 r₀ ![m₁] := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_lensCountEvent]
    exact ⟨fun h j ↦ by fin_cases j; exact h, fun h ↦ h 0⟩
  have hne : (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁} ≠ 0 := by
    rw [heq]; exact (prob_lensCountEvent_ne_zero (k := 2) hlam (by decide)
      (by norm_num; exact hr_lo) (by norm_num; exact hr_hi) ![m₁]).1
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure hne,
    ProbabilityTheory.ae_cond_of_forall_mem (μ := pppUnitInterval lam)
      (measurable_lensCount 2 r₀ 0 (measurableSet_singleton m₁)) fun ω hω ↦
        (twoHopCount_eq_ncard_lens ω.pts hr_lo hr_hi).trans
          ((lensCount_def 2 r₀ 0 ω).symm.trans hω)⟩

/-- Conditional PMF of $\sigma_2$ given `lensCount 2 r₀ 0 ω = m₁` under `pppUnitInterval lam`
($\lambda > 0$, $1 / 2 < r_0 < 1$): $\sigma_2 = m_1$ with probability $1$. -/
theorem cond_twoHopCount_pmf {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1)
    (m₁ n : ℕ) :
    (ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}).real
        {ω | kHopCount ω.pts r₀ 2 = n} = if n = m₁ then 1 else 0 := by
  obtain ⟨hprob, hae⟩ := isProb_and_ae_cond_twoHopCount hlam hr_lo hr_hi m₁
  let _ := hprob
  by_cases hn : n = m₁
  · subst hn
    rw [ite_eq_left rfl, measureReal_congr (t := Set.univ)
      (hae.mono fun _ hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩), probReal_univ]
  · rw [ite_eq_right hn, measureReal_congr (t := ∅)
      (hae.mono fun _ (hω : kHopCount _ r₀ 2 = m₁) ↦
        ⟨fun (h : kHopCount _ r₀ 2 = n) ↦ hn (h.symm.trans hω), False.elim⟩),
      measureReal_empty]

/-- Conditional two-hop PGF under `pppUnitInterval lam` given `lensCount 2 r₀ 0 ω = m₁`
($\lambda > 0$, $1 / 2 < r_0 < 1$): $\mathbb{E}[q^{\sigma_2} \mid m_1] = q^{m_1}$ for all $q$. -/
theorem cond_twoHopCount_eq {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1)
    (m₁ : ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 2
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}) = q ^ m₁ := by
  obtain ⟨hprob, hae⟩ := isProb_and_ae_cond_twoHopCount hlam hr_lo hr_hi m₁
  let _ := hprob
  rw [integral_congr_ae (hae.mono fun _ h ↦ congrArg (q ^ ·) h), integral_const, probReal_univ,
    one_smul]

/-- Boundary discrepancy on `pppUnitInterval lam` at $k = 2$: for $\lambda > 0$, $1 / 2 < r_0 < 1$,
$m_1 \ge 1$, $q \in (0, 1)$, and $S_0 = 0$, the conditional two-hop PGF equals $q^{m_1}$ and is
strictly smaller than the extracted negative-binomial coefficient formula. -/
theorem cond_twoHopPGF_ne_coeffExtract_formula {lam r₀ : ℝ} (hlam : 0 < lam)
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m₀ : ℕ) (S c : ℕ → ℕ) (hS0 : S 0 = 0) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 2
          ∂(ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}) = q ^ m₁ ∧
      ∫ ω, q ^ kHopCount ω.pts r₀ 2
          ∂(ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}) <
        (1 / (Nat.multinomial Finset.univ ![m₁] : ℝ)) * coeffExtract ℝ m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) ∧
      ∫ ω, q ^ kHopCount ω.pts r₀ 2
          ∂(ProbabilityTheory.cond (pppUnitInterval lam) {ω | lensCount 2 r₀ 0 ω = m₁}) ≠
        (1 / (Nat.multinomial Finset.univ ![m₁] : ℝ)) * coeffExtract ℝ m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) := by
  have heq := cond_twoHopCount_eq hlam hr_lo hr_hi m₁ q
  have hlt := (two_hop_pgf_formula_discrepancy hm₁ hq m₀ S c hS0 zero_lt_one).2.2.2.1
  exact ⟨heq, heq.symm ▸ hlt, heq.symm ▸ hlt.ne⟩

/-- Integrability of $q^{\sigma_2}$ under `pppUnitInterval lam` for all $\lambda \ge 0$,
$1 / 2 < r_0 < 1$, and all $q \in \mathbb{R}$. -/
theorem integrable_pppUnitInterval_pow_twoHopCount {lam r₀ : ℝ} (hlam : 0 ≤ lam)
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) (q : ℝ) :
    Integrable (fun ω : PointConfig ℝ ↦ q ^ kHopCount ω.pts r₀ 2) (pppUnitInterval lam) := by
  let r : ℝ≥0 := Real.toNNReal (lam * (2 * r₀ - 1))
  have hint_po : Integrable (fun n : ℕ ↦ q ^ n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [norm_pow, Real.norm_eq_abs] using
      (TauCeti.Probability.hasSum_pow_poissonMeasure r |q|).summable
  have hlaw := hasLaw_twoHopCount hlam hr_lo hr_hi
  rw [← hlaw.map_eq] at hint_po
  exact (integrable_map_measure (measurable_id.const_pow q).aestronglyMeasurable
    hlaw.aemeasurable).mp hint_po

/-- Unconditional two-hop PGF under `pppUnitInterval lam`: for $\lambda \ge 0$, $1 / 2 < r_0 < 1$,
and every $q \in \mathbb{R}$, $\mathbb{E}[q^{\sigma_2}] = \exp(\lambda (2 r_0 - 1) (q - 1))$. -/
theorem integral_pppUnitInterval_pow_twoHopCount {lam r₀ : ℝ} (hlam : 0 ≤ lam)
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 2 ∂(pppUnitInterval lam) =
      Real.exp (lam * (2 * r₀ - 1) * (q - 1)) := by
  rw [← TauCeti.Probability.pgf_def,
    TauCeti.Probability.HasLaw.pgf_eq (hasLaw_twoHopCount hlam hr_lo hr_hi),
    TauCeti.Probability.pgf_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hlam (by linarith))]

/-! ### 3. Conditional PPP Spatial-Permutation Bridge (`ProbabilityTheory.cond`) -/

private theorem isPoissonRandomMeasure_finitePoissonLaw (r : ℝ≥0) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    TauCeti.Probability.IsPoissonRandomMeasure
      (TauCeti.Probability.finitePoissonLaw r Q) id ((r : ℝ≥0∞) • Q) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ TauCeti.Probability.laplaceFunctional_finitePoissonLaw r Q hf

private theorem map_restrict_lenses_pppUnitInterval {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam)
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    (pppUnitInterval lam).map
        (fun (ω : PointConfig ℝ) (j : Fin (k - 1)) ↦
          ω.toMeasure.restrict (lens k (j.1 + 1) r₀)) =
      Measure.pi fun j : Fin (k - 1) ↦
        TauCeti.Probability.finitePoissonLaw
          (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))) (uniformLensMeasure k (j.1 + 1) r₀) := by
  let r : ℝ≥0 := Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))
  let Q (j : Fin (k - 1)) : Measure ℝ := uniformLensMeasure k (j.1 + 1) r₀
  let _ (j : Fin (k - 1)) : IsProbabilityMeasure (Q j) :=
    isProbabilityMeasure_uniformLensMeasure hk hr_lo hr_hi (by omega) (by omega)
  let M (j : Fin (k - 1)) (ω : PointConfig ℝ) : Measure ℝ :=
    ω.toMeasure.restrict (lens k (j.1 + 1) r₀)
  have hprm := isPoissonRandomMeasure_toMeasure_pppUnitInterval lam
  have hind : iIndepFun M (pppUnitInterval lam) :=
    hprm.iIndepFun_restrict (fun j ↦ measurableSet_lens k (j.1 + 1) r₀)
      fun i j hij ↦ disjoint_lens_of_ne hk hr_lo hr_hi (by omega) (by omega) (by omega) (by omega)
        fun heq ↦ hij (Fin.ext (Nat.add_right_cancel heq))
  have hlaw : ∀ j : Fin (k - 1), HasLaw (M j)
      (TauCeti.Probability.finitePoissonLaw r (Q j)) (pppUnitInterval lam) := fun j ↦ by
    have hres := hprm.restrict (measurableSet_lens k (j.1 + 1) r₀)
    have hsub : lens k (j.1 + 1) r₀ ⊆ Set.Icc (0 : ℝ) 1 :=
      (lens_subset_Ioo_zero_one hk hr_lo hr_hi (by omega) (by omega)).trans Set.Ioo_subset_Icc_self
    have hcoe : (Real.toNNReal lam : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) * r₀ - 1) = (r : ℝ≥0∞) := by
      rw [show ENNReal.ofReal ((k : ℝ) * r₀ - 1) = (((k : ℝ) * r₀ - 1).toNNReal : ℝ≥0∞) from rfl,
        ← ENNReal.coe_mul, ← Real.toNNReal_mul hlam]
    have hint_eq :
        (((Real.toNNReal lam) • (volume : Measure ℝ)).restrict (Set.Icc (0 : ℝ) 1)).restrict
          (lens k (j.1 + 1) r₀) = (r : ℝ≥0∞) • Q j := by
      rw [Measure.restrict_restrict (measurableSet_lens k (j.1 + 1) r₀),
        Set.inter_eq_left.mpr hsub, Measure.restrict_smul,
        ← smul_uniformLensMeasure (j.1 + 1) (by omega : 1 ≤ k) hr_lo, ENNReal.smul_def, smul_smul,
        hcoe]
    rw [hint_eq] at hres
    refine ⟨hres.measurable.aemeasurable, ?_⟩
    simpa only [Measure.map_id] using hres.map_eq (isPoissonRandomMeasure_finitePoissonLaw r (Q j))
  exact (iIndepFun.hasLaw_pi hlaw hind).map_eq

private theorem measurePreserving_trunc_infinitePi (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (n : ℕ) :
    MeasurePreserving (fun (y : ℕ → ℝ) (i : Fin n) ↦ y i.1)
      (Measure.infinitePi fun _ : ℕ ↦ Q) (Measure.pi fun _ : Fin n ↦ Q) := by
  have hmeas : Measurable (fun (y : ℕ → ℝ) (i : Fin n) ↦ y i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hind : iIndepFun (fun (i : Fin n) (y : ℕ → ℝ) ↦ y i.1)
      (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) fun _ ↦ measurable_id).precomp Fin.val_injective
  have hlaw : ∀ i : Fin n, HasLaw (fun y : ℕ → ℝ ↦ y i.1) Q
      (Measure.infinitePi fun _ : ℕ ↦ Q) := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i.1).hasLaw
  exact ⟨hmeas, (iIndepFun.hasLaw_pi hlaw hind).map_eq⟩

private theorem map_restrict_countBox_eq_smul_fixedLensSampleMeasure (r : ℝ≥0) {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    ((Measure.pi fun j : Fin (k - 1) ↦
        (poissonMeasure r).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformLensMeasure k (j.1 + 1) r₀)).restrict
        (Set.univ.pi fun j ↦ ({m j} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℝ)))).map
      (fun (p : Fin (k - 1) → ℕ × (ℕ → ℝ)) (j : Fin (k - 1)) (i : Fin (m j)) ↦ (p j).2 i.1) =
    (∏ j : Fin (k - 1), poissonMeasure r {m j}) • fixedLensSampleMeasure k r₀ m := by
  let _ (j : Fin (k - 1)) : IsProbabilityMeasure (uniformLensMeasure k (j.1 + 1) r₀) :=
    isProbabilityMeasure_uniformLensMeasure hk hr_lo hr_hi (by omega) (by omega)
  let B : Set (∀ j : Fin (k - 1), ℕ × (ℕ → ℝ)) :=
    Set.univ.pi fun j ↦ ({m j} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℝ))
  let trunc : (∀ j : Fin (k - 1), ℕ × (ℕ → ℝ)) → (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
    fun p j i ↦ (p j).2 i.1
  have htrunc : Measurable trunc :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.1).comp (measurable_snd.comp (measurable_pi_apply j))
  let _ : IsProbabilityMeasure (fixedLensSampleMeasure k r₀ m) :=
    isProbabilityMeasure_fixedLensSampleMeasure hk hr_lo hr_hi m
  have hc_lt : (∏ j : Fin (k - 1), poissonMeasure r {m j}) < ∞ :=
    ENNReal.prod_lt_top fun j _ ↦ measure_lt_top (poissonMeasure r) {m j}
  let _ : IsFiniteMeasure
      ((∏ j : Fin (k - 1), poissonMeasure r {m j}) • fixedLensSampleMeasure k r₀ m) :=
    (fixedLensSampleMeasure k r₀ m).smul_finite hc_lt.ne
  symm
  refine Measure.ext_pi fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, fixedLensSampleMeasure_def, Measure.pi_pi,
    Measure.map_apply htrunc (MeasurableSet.univ_pi hs),
    Measure.restrict_apply (htrunc (MeasurableSet.univ_pi hs))]
  have hpre : trunc ⁻¹' Set.univ.pi s ∩ B =
      Set.univ.pi fun j ↦
        ({m j} : Set ℕ) ×ˢ ((fun (y : ℕ → ℝ) (i : Fin (m j)) ↦ y i.1) ⁻¹' s j) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      B, Set.mem_prod, Set.mem_singleton_iff, trunc, and_true]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h2 j, h1 j⟩, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ (h j).1⟩⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Measure.prod_prod,
    (measurePreserving_trunc_infinitePi (uniformLensMeasure k (j.1 + 1) r₀) (m j)).measure_preimage
      (hs j).nullMeasurableSet]

private theorem injective_of_ncard_range_eq {n : ℕ} {f : Fin n → ℝ}
    (hcard : (Set.range f).ncard = n) : Function.Injective f := by
  classical
  have hf_fin : (Set.range f).Finite := Set.finite_range f
  have himg : hf_fin.toFinset = Finset.univ.image f := by ext x; simp
  have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
    rw [← himg, ← Set.ncard_eq_toFinset_card _ hf_fin, hcard, Finset.card_fin]
  have hinjOn := Finset.injOn_of_card_image_eq hc
  exact fun i₁ i₂ heq ↦ hinjOn (Finset.mem_univ i₁) (Finset.mem_univ i₂) heq

private theorem iUnion_range_inter_lens_eq {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {m : Fin (k - 1) → ℕ} {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ}
    (hsub : ∀ j : Fin (k - 1), Set.range (X j) ⊆ lens k (j.1 + 1) r₀) (j : Fin (k - 1)) :
    (⋃ j', Set.range (X j')) ∩ lens k (j.1 + 1) r₀ = Set.range (X j) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_range]
  refine ⟨fun ⟨⟨j', i', hx⟩, hxl⟩ ↦ ?_, fun ⟨i, hx⟩ ↦ ⟨⟨j, i, hx⟩, hsub j ⟨i, hx⟩⟩⟩
  by_cases hjj : j' = j
  · subst hjj; exact ⟨i', hx⟩
  · exact absurd hxl <| Set.disjoint_left.mp
      (disjoint_lens_of_ne hk hr_lo hr_hi (by omega) (by omega) (by omega) (by omega)
        fun h ↦ hjj (Fin.ext (Nat.add_right_cancel h))) (hsub j' ⟨i', hx⟩)

private theorem measurable_chainCount_dirac (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    Measurable fun X : ∀ j : Fin (k - 1), Fin (m j) → ℝ ↦
      chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)) :=
  (measurable_chainCountMeasure k r₀).comp (measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum _ fun i _ ↦
      (Measure.measurable_dirac.comp ((measurable_pi_apply i).comp (measurable_pi_apply j)) :
        Measurable fun X : ∀ j' : Fin (k - 1), Fin (m j') → ℝ ↦ Measure.dirac (X j i)))

private theorem ae_chainCountMeasure_eq_kHopCount_fixedLensSampleMeasure {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    (fun X : ∀ j : Fin (k - 1), Fin (m j) → ℝ ↦
        chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i))) =ᵐ[
      fixedLensSampleMeasure k r₀ m]
      fun X ↦ kHopCount (⋃ j, Set.range (X j)) r₀ k :=
  (ae_ncard_range_fixedLensSampleMeasure hk hr_lo hr_hi m).mono fun _ hX ↦
    chainCountMeasure_sum_dirac_eq_kHopCount hk hr_lo hr_hi
      (fun j ↦ injective_of_ncard_range_eq (hX j).1)
      (iUnion_range_inter_lens_eq hk hr_lo hr_hi fun j ↦ (hX j).2)

private theorem setLIntegral_lensCountEvent_kHopCount {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ)
    {g : ℕ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in lensCountEvent k r₀ m, g (kHopCount ω.pts r₀ k) ∂(pppUnitInterval lam) =
      (∏ j : Fin (k - 1),
          poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))) {m j}) *
        ∫⁻ X, g (kHopCount (⋃ j, Set.range (X j)) r₀ k) ∂(fixedLensSampleMeasure k r₀ m) := by
  let r : ℝ≥0 := Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))
  let Q (j : Fin (k - 1)) : Measure ℝ := uniformLensMeasure k (j.1 + 1) r₀
  let _ : ∀ j, IsProbabilityMeasure (Q j) := fun j ↦
    isProbabilityMeasure_uniformLensMeasure hk hr_lo hr_hi (by omega) (by omega)
  let M (ω : PointConfig ℝ) (j : Fin (k - 1)) : Measure ℝ :=
    ω.toMeasure.restrict (lens k (j.1 + 1) r₀)
  let massSet : Set (Fin (k - 1) → Measure ℝ) :=
    {ξ | ∀ j : Fin (k - 1), ξ j Set.univ = (m j : ℝ≥0∞)}
  have hmass_meas : MeasurableSet massSet := by
    rw [show massSet = ⋂ j : Fin (k - 1),
        {ξ : Fin (k - 1) → Measure ℝ | ξ j Set.univ = (m j : ℝ≥0∞)} by ext ξ; simp [massSet]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_pi_apply j)) measurable_const
  let H : (Fin (k - 1) → Measure ℝ) → ℝ≥0∞ :=
    massSet.indicator fun ξ ↦ g (chainCountMeasure k r₀ ξ)
  have hH_meas : Measurable H := (hg.comp (measurable_chainCountMeasure k r₀)).indicator hmass_meas
  have hlhs : ∫⁻ ω in lensCountEvent k r₀ m, g (kHopCount ω.pts r₀ k) ∂(pppUnitInterval lam) =
      ∫⁻ ω, H (M ω) ∂(pppUnitInterval lam) := by
    rw [← lintegral_indicator (measurableSet_lensCountEvent k r₀ m)]
    refine lintegral_congr fun ω ↦ ?_
    have hmem_iff : ω ∈ lensCountEvent k r₀ m ↔ M ω ∈ massSet := by
      simp only [mem_lensCountEvent, massSet, Set.mem_ofPred_eq, M, lensCount_def,
        Measure.restrict_apply_univ, ω.toMeasure_apply (measurableSet_lens k _ r₀),
        ← (ω.finite_inter (isBounded_lens k _ r₀)).cast_ncard_eq, ENat.toENNReal_coe, Nat.cast_inj]
    by_cases hω : ω ∈ lensCountEvent k r₀ m
    · rw [Set.indicator_of_mem hω, show H (M ω) = g (chainCountMeasure k r₀ (M ω)) from
        Set.indicator_of_mem (hmem_iff.mp hω) _,
        chainCountMeasure_restrict_toMeasure hk hr_lo hr_hi ω]
    · rw [Set.indicator_of_notMem hω,
        show H (M ω) = 0 from Set.indicator_of_notMem (mt hmem_iff.mpr hω) _]
  let ν (j : Fin (k - 1)) := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q j)
  let Φ : ℕ × (ℕ → ℝ) → Measure ℝ := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hΦ_meas : Measurable Φ := measurable_from_prod_countable_right fun n ↦ by
    dsimp only [Φ]; exact Finset.measurable_sum _ fun i _ ↦
      (Measure.measurable_dirac.comp (measurable_pi_apply i) :
        Measurable fun y : ℕ → ℝ ↦ Measure.dirac (y i))
  have hmp_Φ : MeasurePreserving (fun (p : ∀ j : Fin (k - 1), ℕ × (ℕ → ℝ)) j ↦ Φ (p j))
      (Measure.pi ν) (Measure.pi fun j ↦ TauCeti.Probability.finitePoissonLaw r (Q j)) :=
    measurePreserving_pi _ _ fun j ↦
      ⟨hΦ_meas, (TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi r (Q j)).symm⟩
  rw [hlhs, ← lintegral_map hH_meas (measurable_restrict_lenses_toMeasure k r₀),
    map_restrict_lenses_pppUnitInterval hlam hk hr_lo hr_hi, ← hmp_Φ.lintegral_comp hH_meas]
  let B : Set (∀ j : Fin (k - 1), ℕ × (ℕ → ℝ)) :=
    Set.univ.pi fun j ↦ ({m j} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℝ))
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton _).prod MeasurableSet.univ
  let trunc : (∀ j : Fin (k - 1), ℕ × (ℕ → ℝ)) → (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
    fun p j i ↦ (p j).2 i.1
  have htrunc_meas : Measurable trunc := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr
    fun i ↦ (measurable_pi_apply i.1).comp (measurable_snd.comp (measurable_pi_apply j))
  let G : (∀ j : Fin (k - 1), Fin (m j) → ℝ) → ℝ≥0∞ :=
    fun X ↦ g (chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)))
  have hcomp_eq : (fun p : ∀ j : Fin (k - 1), ℕ × (ℕ → ℝ) ↦ H (fun j ↦ Φ (p j))) =
      B.indicator (fun p ↦ G (trunc p)) := by
    ext p
    have hΦ_mass : ∀ j : Fin (k - 1), Φ (p j) Set.univ = ((p j).1 : ℝ≥0∞) := fun j ↦ by
      rw [finset_sum_dirac_apply (Finset.range (p j).1) (p j).2 MeasurableSet.univ]; simp
    have hp_iff : (fun j ↦ Φ (p j)) ∈ massSet ↔ p ∈ B := by simp [massSet, B, hΦ_mass]
    by_cases hp : p ∈ B
    · have hp_eq : ∀ j : Fin (k - 1), (p j).1 = m j := fun j ↦ (hp j trivial).1
      have hdirac : (fun j : Fin (k - 1) ↦ Φ (p j)) =
          fun j ↦ ∑ i : Fin (m j), Measure.dirac (trunc p j i) := funext fun j ↦ by
        dsimp only [Φ, trunc]
        rw [hp_eq j, ← Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac ((p j).2 i)) (m j)]
      rw [Set.indicator_of_mem hp]
      change massSet.indicator (fun ξ ↦ g (chainCountMeasure k r₀ ξ)) (fun j ↦ Φ (p j)) = _
      rw [Set.indicator_of_mem (hp_iff.mpr hp), hdirac]
    · rw [Set.indicator_of_notMem hp]
      change massSet.indicator (fun ξ ↦ g (chainCountMeasure k r₀ ξ)) (fun j ↦ Φ (p j)) = 0
      exact Set.indicator_of_notMem (mt hp_iff.mp hp) _
  have hG_meas : Measurable G := hg.comp (measurable_chainCount_dirac k r₀ m)
  change ∫⁻ p, H (fun j ↦ Φ (p j)) ∂Measure.pi ν = _
  rw [hcomp_eq, lintegral_indicator hB_meas, ← lintegral_map hG_meas htrunc_meas,
    map_restrict_countBox_eq_smul_fixedLensSampleMeasure r hk hr_lo hr_hi m,
    lintegral_smul_measure, smul_eq_mul]
  congr 1; exact lintegral_congr_ae
    ((ae_chainCountMeasure_eq_kHopCount_fixedLensSampleMeasure hk hr_lo hr_hi m).fun_comp g)

private theorem measure_lensCountEvent_inter_kHopCount_eq {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (pppUnitInterval lam) (lensCountEvent k r₀ m ∩ {ω | kHopCount ω.pts r₀ k = n}) =
      (∏ j : Fin (k - 1), poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1))) {m j}) *
        (fixedLensSampleMeasure k r₀ m) {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n} := by
  have hstep := setLIntegral_lensCountEvent_kHopCount hlam hk hr_lo hr_hi m
    (measurable_one.indicator (measurableSet_singleton n))
  have hm_n : MeasurableSet {ω : PointConfig ℝ | kHopCount ω.pts r₀ k = n} :=
    measurable_kHopCount_pts hk hr_lo hr_hi (measurableSet_singleton n)
  have hlhs : ∫⁻ ω in lensCountEvent k r₀ m,
        ({n} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (kHopCount ω.pts r₀ k) ∂(pppUnitInterval lam) =
      (pppUnitInterval lam) (lensCountEvent k r₀ m ∩ {ω | kHopCount ω.pts r₀ k = n}) := by
    rw [lintegral_congr fun ω ↦ show ({n} : Set ℕ).indicator 1 (kHopCount ω.pts r₀ k) =
        {ω' : PointConfig ℝ | kHopCount ω'.pts r₀ k = n}.indicator 1 ω by
          by_cases h : kHopCount ω.pts r₀ k = n <;> simp [h],
      lintegral_indicator_one hm_n, Measure.restrict_apply hm_n, Set.inter_comm]
  have hrhs : ∫⁻ X, ({n} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (kHopCount (⋃ j, Set.range (X j)) r₀ k)
        ∂(fixedLensSampleMeasure k r₀ m) =
      (fixedLensSampleMeasure k r₀ m) {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n} := by
    let S_meas : Set (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
      {X | chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)) = n}
    have hSm : MeasurableSet S_meas :=
      measurable_chainCount_dirac k r₀ m (measurableSet_singleton n)
    have hae := ae_chainCountMeasure_eq_kHopCount_fixedLensSampleMeasure hk hr_lo hr_hi m
    have hae_ind : (fun X : ∀ j : Fin (k - 1), Fin (m j) → ℝ ↦
          ({n} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (kHopCount (⋃ j, Set.range (X j)) r₀ k)) =ᵐ[
        fixedLensSampleMeasure k r₀ m] S_meas.indicator 1 :=
      hae.mono fun X (hX : chainCountMeasure k r₀ _ = kHopCount _ r₀ k) ↦ by
        dsimp only [S_meas]; rw [← hX]
        by_cases h : chainCountMeasure k r₀ (fun j ↦ ∑ i, Measure.dirac (X j i)) = n <;> simp [h]
    have hae_set : ({X : ∀ j : Fin (k - 1), Fin (m j) → ℝ |
          kHopCount (⋃ j, Set.range (X j)) r₀ k = n} : Set _) =ᵐ[
        fixedLensSampleMeasure k r₀ m] S_meas :=
      hae.mono fun X (hX : chainCountMeasure k r₀ _ = kHopCount _ r₀ k) ↦
        (show kHopCount (⋃ j, Set.range (X j)) r₀ k = n ↔
          chainCountMeasure k r₀ (fun j ↦ ∑ i : Fin (m j), Measure.dirac (X j i)) = n by
          rw [hX])
    rw [lintegral_congr_ae hae_ind, lintegral_indicator_one hSm, measure_congr hae_set]
  rwa [hlhs, hrhs] at hstep

/-- **Conditional PPP Spatial-Permutation Distribution Bridge**: for $\lambda > 0$, $2 \le k$,
$1 / k < r_0 < 1 / (k - 1)$, `m : Fin (k - 1) → ℕ`, and `n : ℕ`, the conditional probability of
$\sigma_k = n$ under `pppUnitInterval lam` given `lensCountEvent k r₀ m` equals its probability
under `fixedLensSampleMeasure k r₀ m`. -/
theorem cond_pppUnitInterval_kHopCount_eq_fixedLensSampleMeasure {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 < lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)).real
        {ω | kHopCount ω.pts r₀ k = n} =
      (fixedLensSampleMeasure k r₀ m).real
        {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n} := by
  have hne := (prob_lensCountEvent_ne_zero hlam hk hr_lo hr_hi m).1
  have htop : (pppUnitInterval lam) (lensCountEvent k r₀ m) ≠ ∞ :=
    measure_ne_top (pppUnitInterval lam) _
  rw [measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply (measurableSet_lensCountEvent k r₀ m),
    measure_lensCountEvent_inter_kHopCount_eq hlam.le hk hr_lo hr_hi m n,
    ← prob_lensCountEvent_eq hlam.le hk hr_lo hr_hi m,
    ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]

private theorem kHopCount_le_prod_of_mem_lensCountEvent {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {m : Fin (k - 1) → ℕ} {ω : PointConfig ℝ} (hω : ω ∈ lensCountEvent k r₀ m) :
    kHopCount ω.pts r₀ k ≤ ∏ j : Fin (k - 1), m j :=
  (kHopCount_le_prod_ncard_lenses hk hr_lo hr_hi
    fun j ↦ ω.finite_inter (isBounded_lens k (j.1 + 1) r₀)).trans_eq
    (Finset.prod_congr rfl fun j _ ↦ (lensCount_def k r₀ j ω).symm.trans (hω j))

private theorem integrable_and_integral_pow_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y Z : Ω → ℕ} (hZ : Measurable Z)
    (hYZ : Y =ᵐ[μ] Z) {N : ℕ} (hle : ∀ᵐ ω ∂μ, Y ω ≤ N) (q : ℝ) :
    Integrable (fun ω ↦ q ^ Y ω) μ ∧
      ∫ ω, q ^ Y ω ∂μ = ∑ n ∈ Finset.range (N + 1), μ.real {ω | Y ω = n} * q ^ n := by
  have hint_bnd : Integrable (fun ω ↦ q ^ Y ω) μ := by
    refine (integrable_const ((max |q| 1) ^ N)).mono'
      ((hZ.const_pow q).aestronglyMeasurable.congr (hYZ.symm.fun_comp (q ^ ·)))
      (hle.mono fun ω hω ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg q) (le_max_left |q| 1) (Y ω)).trans
      (pow_le_pow_right₀ (le_max_right |q| 1) hω)
  let term (n : ℕ) (ω : Ω) : ℝ := {ω' : Ω | Z ω' = n}.indicator (fun _ ↦ q ^ n) ω
  have hZm : ∀ n, MeasurableSet {ω' : Ω | Z ω' = n} := fun n ↦ hZ (measurableSet_singleton n)
  have hterm_int : ∀ n ∈ Finset.range (N + 1), Integrable (term n) μ := fun n _ ↦
    (integrable_const (q ^ n)).indicator (hZm n)
  have hae_sum : (fun ω ↦ q ^ Y ω) =ᵐ[μ] fun ω ↦ ∑ n ∈ Finset.range (N + 1), term n ω := by
    refine (hYZ.and hle).mono fun ω ⟨(h_eq : Y ω = Z ω), h_le⟩ ↦ ?_
    dsimp only [term]; rw [h_eq]
    have hlt : Z ω ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h_eq ▸ h_le))
    rw [Finset.sum_eq_single (Z ω)
      (fun _ _ hne ↦ Set.indicator_of_notMem (Ne.symm hne) _)
      (fun hnot ↦ False.elim (hnot hlt)), Set.indicator_of_mem rfl]
  refine ⟨hint_bnd, ?_⟩
  rw [integral_congr_ae hae_sum, integral_finsetSum (Finset.range (N + 1)) hterm_int]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hae_set : {ω' : Ω | Z ω' = n} =ᵐ[μ] {ω' : Ω | Y ω' = n} :=
    hYZ.symm.mono fun _ (h : Z _ = Y _) ↦ by simp [h]
  rw [show term n = {ω' : Ω | Z ω' = n}.indicator (fun _ ↦ q ^ n) from rfl,
    integral_indicator_const _ (hZm n), smul_eq_mul, measureReal_congr hae_set]

private theorem setIntegral_lensCountEvent_pow_kHopCount {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    ∫ ω in lensCountEvent k r₀ m, q ^ kHopCount ω.pts r₀ k ∂(pppUnitInterval lam) =
      (∏ j : Fin (k - 1),
          (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
        ∑ n ∈ Finset.range ((∏ j : Fin (k - 1), m j) + 1),
          (fixedLensSampleMeasure k r₀ m).real
            {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n} * q ^ n := by
  have hE : MeasurableSet (lensCountEvent k r₀ m) := measurableSet_lensCountEvent k r₀ m
  have hle : ∀ᵐ ω ∂((pppUnitInterval lam).restrict (lensCountEvent k r₀ m)),
      kHopCount ω.pts r₀ k ≤ ∏ j : Fin (k - 1), m j :=
    (ae_restrict_mem hE).mono fun _ hω ↦ kHopCount_le_prod_of_mem_lensCountEvent hk hr_lo hr_hi hω
  rw [(integrable_and_integral_pow_of_ae_le (measurable_kHopCount_pts hk hr_lo hr_hi)
    Filter.EventuallyEq.rfl hle q).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm_n : MeasurableSet {ω : PointConfig ℝ | kHopCount ω.pts r₀ k = n} :=
    measurable_kHopCount_pts hk hr_lo hr_hi (measurableSet_singleton n)
  rw [measureReal_def, Measure.restrict_apply hm_n, Set.inter_comm,
    measure_lensCountEvent_inter_kHopCount_eq hlam hk hr_lo hr_hi m n,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ← measureReal_def, mul_assoc]; rfl

/-- Integrability of $q^{\sigma_k}$ under the conditional measure
`ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)` for $\lambda > 0$,
$2 \le k$, $1 / k < r_0 < 1 / (k - 1)$, and **every** $q \in \mathbb{R}$. -/
theorem integrable_cond_pppUnitInterval_pow_kHopCount {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 < lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    Integrable (fun ω : PointConfig ℝ ↦ q ^ kHopCount ω.pts r₀ k)
      (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)) := by
  let _ := isProbabilityMeasure_cond_lensCountEvent hlam hk hr_lo hr_hi m
  have hle := (ProbabilityTheory.ae_cond_mem (μ := pppUnitInterval lam)
    (measurableSet_lensCountEvent k r₀ m)).mono
      fun _ hω ↦ kHopCount_le_prod_of_mem_lensCountEvent hk hr_lo hr_hi hω
  exact (integrable_and_integral_pow_of_ae_le (measurable_kHopCount_pts hk hr_lo hr_hi)
    Filter.EventuallyEq.rfl hle q).1

/-- **Conditional PPP Spatial-Permutation Generating Function Bridge**: for $\lambda > 0$,
$2 \le k$, $1 / k < r_0 < 1 / (k - 1)$, `m : Fin (k - 1) → ℕ`, and **every** $q \in \mathbb{R}$,
the conditional expectation of $q^{\sigma_k}$ under `pppUnitInterval lam` given
`lensCountEvent k r₀ m` equals its expectation under `fixedLensSampleMeasure k r₀ m`. -/
theorem integral_cond_pppUnitInterval_pow_kHopCount {lam r₀ : ℝ} {k : ℕ}
    (hlam : 0 < lam) (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ k
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)) =
      ∫ X, q ^ kHopCount (⋃ j, Set.range (X j)) r₀ k ∂(fixedLensSampleMeasure k r₀ m) := by
  let _ := isProbabilityMeasure_cond_lensCountEvent hlam hk hr_lo hr_hi m
  let _ := isProbabilityMeasure_fixedLensSampleMeasure hk hr_lo hr_hi m
  have hle₁ := (ProbabilityTheory.ae_cond_mem (μ := pppUnitInterval lam)
    (measurableSet_lensCountEvent k r₀ m)).mono
      fun _ hω ↦ kHopCount_le_prod_of_mem_lensCountEvent hk hr_lo hr_hi hω
  have hle₂ : ∀ᵐ X ∂(fixedLensSampleMeasure k r₀ m),
      kHopCount (⋃ j, Set.range (X j)) r₀ k ≤ ∏ j : Fin (k - 1), m j :=
    (ae_ncard_range_fixedLensSampleMeasure hk hr_lo hr_hi m).mono fun X hX ↦ by
      have hrange := iUnion_range_inter_lens_eq hk hr_lo hr_hi fun j ↦ (hX j).2
      refine (kHopCount_le_prod_ncard_lenses hk hr_lo hr_hi fun j ↦ ?_).trans_eq
        (Finset.prod_congr rfl fun j _ ↦ by rw [hrange j, (hX j).1])
      rw [hrange j]; exact Set.finite_range (X j)
  rw [(integrable_and_integral_pow_of_ae_le (measurable_kHopCount_pts hk hr_lo hr_hi)
      Filter.EventuallyEq.rfl hle₁ q).2,
    (integrable_and_integral_pow_of_ae_le (measurable_chainCount_dirac k r₀ m)
      (ae_chainCountMeasure_eq_kHopCount_fixedLensSampleMeasure hk hr_lo hr_hi m).symm hle₂ q).2]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [cond_pppUnitInterval_kHopCount_eq_fixedLensSampleMeasure hlam hk hr_lo hr_hi m n]

/-! ### 4. Headline Multi-Hop Connectivity Theorems ($k \ge 3$) and Three-Hop Corollaries -/

private theorem pairwise_disjoint_lensCountEvent (k : ℕ) (r₀ : ℝ) :
    Pairwise (Disjoint on lensCountEvent k r₀) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun j ↦ (h1 j).symm.trans (h2 j))

private theorem iUnion_lensCountEvent_eq_univ (k : ℕ) (r₀ : ℝ) :
    (⋃ m : Fin (k - 1) → ℕ, lensCountEvent k r₀ m) = Set.univ := by
  ext ω; simp only [Set.mem_iUnion, mem_lensCountEvent, Set.mem_univ, iff_true]
  exact ⟨fun j ↦ lensCount k r₀ j ω, fun _ ↦ rfl⟩

/-- **Conditional $k$-Hop Path Distribution**: for $\lambda > 0$, $k \ge 3$,
$1 / k < r_0 < 1 / (k - 1)$, `m : Fin (k - 1) → ℕ`, and `n : ℕ`, the conditional probability of
$\sigma_k = n$ under `pppUnitInterval lam` given `lensCountEvent k r₀ m` equals
`kHopPMFFormula hk m n`. -/
theorem thm1_cond_kHopCount_pmf {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)).real
        {ω | kHopCount ω.pts r₀ k = n} = kHopPMFFormula hk m n := by
  rw [cond_pppUnitInterval_kHopCount_eq_fixedLensSampleMeasure hlam (by omega) hr_lo hr_hi m n,
    prob_fixedLensSampleMeasure_kHopCount_eq (by omega) hr_lo hr_hi m n,
    uniform_boxLatticePaths_pmf_eq hk m n]

/-- Expanded binomial-product form of the conditional $k$-hop PMF ($k \ge 3$) on
`pppUnitInterval lam`. -/
theorem thm1_cond_kHopCount_pmf_expanded {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)).real
        {ω | kHopCount ω.pts r₀ k = n} =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
          ∑ w₂ ∈ (boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]).filter
              (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
                (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) = n),
            ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
              (Nat.choose
                ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0 +
                  ∑ l : Fin (k - 3), (partMult (m ⟨k - 3, by omega⟩)
                    (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0)
                ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0) : ℝ) := by
  rw [thm1_cond_kHopCount_pmf hlam hk hr_lo hr_hi m n, kHopPMFFormula_def]

private theorem hasSum_uncond_kHopCount_pmf {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (n : ℕ) :
    HasSum (fun m : Fin (k - 1) → ℕ ↦
        (∏ j : Fin (k - 1),
            (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
          kHopPMFFormula hk m n)
      ((pppUnitInterval lam).real {ω | kHopCount ω.pts r₀ k = n}) := by
  let A : Set (PointConfig ℝ) := {ω | kHopCount ω.pts r₀ k = n}
  have hAm : MeasurableSet A :=
    measurable_kHopCount_pts (by omega) hr_lo hr_hi (measurableSet_singleton n)
  have hf_int : IntegrableOn (A.indicator (1 : PointConfig ℝ → ℝ))
      (⋃ m : Fin (k - 1) → ℕ, lensCountEvent k r₀ m) (pppUnitInterval lam) := by
    rw [iUnion_lensCountEvent_eq_univ, integrableOn_univ]
    exact (integrable_const (1 : ℝ)).indicator hAm
  have hsum := hasSum_integral_iUnion (measurableSet_lensCountEvent k r₀)
    (pairwise_disjoint_lensCountEvent k r₀) hf_int
  rw [iUnion_lensCountEvent_eq_univ, Measure.restrict_univ, integral_indicator_one hAm] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [integral_indicator_one hAm, measureReal_def, Measure.restrict_apply hAm, Set.inter_comm,
    measure_lensCountEvent_inter_kHopCount_eq hlam (by omega) hr_lo hr_hi m n,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ← measureReal_def,
    prob_fixedLensSampleMeasure_kHopCount_eq (by omega) hr_lo hr_hi m n,
    uniform_boxLatticePaths_pmf_eq hk m n]; rfl

/-- Summability of the unconditional Poisson-mixture series for $\mathbb{P}(\sigma_k = n)$ over
`m : Fin (k - 1) → ℕ` for $\lambda \ge 0$, $k \ge 3$, and $1 / k < r_0 < 1 / (k - 1)$. -/
theorem summable_uncond_kHopCount_pmf {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (n : ℕ) :
    Summable fun m : Fin (k - 1) → ℕ ↦
      (∏ j : Fin (k - 1),
          (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
        kHopPMFFormula hk m n :=
  (hasSum_uncond_kHopCount_pmf hlam hk hr_lo hr_hi n).summable

/-- **Unconditional $k$-Hop Path Distribution**: for $\lambda \ge 0$ (including $\lambda = 0$),
$k \ge 3$, $1 / k < r_0 < 1 / (k - 1)$, and `n : ℕ`, $\mathbb{P}(\sigma_k = n)$ under
`pppUnitInterval lam` equals the Poisson mixture of `kHopPMFFormula hk m n`. -/
theorem thm1_uncond_kHopCount_pmf {lam r₀ : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (n : ℕ) :
    (pppUnitInterval lam).real {ω | kHopCount ω.pts r₀ k = n} =
      ∑' m : Fin (k - 1) → ℕ,
        (∏ j : Fin (k - 1),
            (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
          kHopPMFFormula hk m n :=
  (hasSum_uncond_kHopCount_pmf hlam hk hr_lo hr_hi n).tsum_eq.symm

/-- **Conditional $k$-Hop Probability Generating Function**: for $\lambda > 0$, $k \ge 3$,
$1 / k < r_0 < 1 / (k - 1)$, `m : Fin (k - 1) → ℕ`, and **every** $q \in \mathbb{R}$,
$\mathbb{E}[q^{\sigma_k} \mid m]$ under `pppUnitInterval lam` equals `kHopPGFFormula hk m q`. -/
theorem thm2_cond_kHopCount_pgf {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ k
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)) =
      kHopPGFFormula hk m q := by
  rw [integral_cond_pppUnitInterval_pow_kHopCount hlam (by omega) hr_lo hr_hi m q,
    integral_fixedLensSampleMeasure_pow_kHopCount (by omega) hr_lo hr_hi m q,
    uniform_boxLatticePaths_pgf_eq hk m q]

/-- Expanded formal-power-series coefficient-extraction form of the conditional $k$-hop PGF
($k \ge 3$) on `pppUnitInterval lam`. -/
theorem thm2_cond_kHopCount_pgf_expanded {lam r₀ : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ k
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent k r₀ m)) =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) * coeffExtract ℝ (m ⟨k - 2, by omega⟩)
        (∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
          ∏ t ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
            (((1 - PowerSeries.C (q ^ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) *
                  PowerSeries.X : ℝ⟦X⟧) ^
                (1 + ∑ l : Fin (k - 3), (partMult (m ⟨k - 3, by omega⟩)
                  (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0))⁻¹)) := by
  rw [thm2_cond_kHopCount_pgf hlam hk hr_lo hr_hi m q, kHopPGFFormula_def]

/-- Integrability of $q^{\sigma_k}$ under `pppUnitInterval lam` when $2 \le k$,
$1 / k < r_0 < 1 / (k - 1)$, and $|q| \le 1$. -/
theorem integrable_pow_kHopCount_of_abs_le_one (lam : ℝ) {k : ℕ} {r₀ q : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hq : |q| ≤ 1) :
    Integrable (fun ω : PointConfig ℝ ↦ q ^ kHopCount ω.pts r₀ k) (pppUnitInterval lam) :=
  TauCeti.Probability.integrable_pow_of_abs_le_one
    (measurable_kHopCount_pts hk hr_lo hr_hi).aemeasurable hq

private theorem hasSum_uncond_kHopCount_pgf {lam r₀ q : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (hq : |q| ≤ 1) :
    HasSum (fun m : Fin (k - 1) → ℕ ↦
        (∏ j : Fin (k - 1),
            (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
          kHopPGFFormula hk m q)
      (∫ ω, q ^ kHopCount ω.pts r₀ k ∂(pppUnitInterval lam)) := by
  have hf_int : IntegrableOn (fun ω : PointConfig ℝ ↦ q ^ kHopCount ω.pts r₀ k)
      (⋃ m : Fin (k - 1) → ℕ, lensCountEvent k r₀ m) (pppUnitInterval lam) := by
    rw [iUnion_lensCountEvent_eq_univ, integrableOn_univ]
    exact integrable_pow_kHopCount_of_abs_le_one lam (by omega) hr_lo hr_hi hq
  have hsum := hasSum_integral_iUnion (measurableSet_lensCountEvent k r₀)
    (pairwise_disjoint_lensCountEvent k r₀) hf_int
  rw [iUnion_lensCountEvent_eq_univ, Measure.restrict_univ] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [setIntegral_lensCountEvent_pow_kHopCount hlam (by omega) hr_lo hr_hi m q]; congr 1
  rw [kHopPGFFormula_eq_sum_kHopPMFFormula hk m q]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [prob_fixedLensSampleMeasure_kHopCount_eq (by omega) hr_lo hr_hi m n,
    uniform_boxLatticePaths_pmf_eq hk m n]

/-- Summability of the unconditional Poisson-mixture series for $\mathbb{E}[q^{\sigma_k}]$ over
`m : Fin (k - 1) → ℕ` for $\lambda \ge 0$, $k \ge 3$, $1 / k < r_0 < 1 / (k - 1)$, and
$|q| \le 1$. -/
theorem summable_uncond_kHopCount_pgf {lam r₀ q : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (hq : |q| ≤ 1) :
    Summable fun m : Fin (k - 1) → ℕ ↦
      (∏ j : Fin (k - 1),
          (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
        kHopPGFFormula hk m q :=
  (hasSum_uncond_kHopCount_pgf hlam hk hr_lo hr_hi hq).summable

/-- **Unconditional $k$-Hop Probability Generating Function**: for $\lambda \ge 0$, $k \ge 3$,
$1 / k < r_0 < 1 / (k - 1)$, and $|q| \le 1$, $\mathbb{E}[q^{\sigma_k}]$ under `pppUnitInterval lam`
equals the Poisson mixture of `kHopPGFFormula hk m q` over `m : Fin (k - 1) → ℕ`. -/
theorem thm2_uncond_kHopCount_pgf {lam r₀ q : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hk : 3 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (hq : |q| ≤ 1) :
    ∫ ω, q ^ kHopCount ω.pts r₀ k ∂(pppUnitInterval lam) =
      ∑' m : Fin (k - 1) → ℕ,
        (∏ j : Fin (k - 1),
            (poissonMeasure (Real.toNNReal (lam * ((k : ℝ) * r₀ - 1)))).real {m j}) *
          kHopPGFFormula hk m q :=
  (hasSum_uncond_kHopCount_pgf hlam hk hr_lo hr_hi hq).tsum_eq.symm

/-! #### Three-Hop Specializations ($k = 3$) -/

private theorem fin_two_vec_eta (m : Fin 2 → ℕ) : ![m 0, m 1] = m := by ext i; fin_cases i <;> rfl

/-- **Conditional Three-Hop Path Distribution** ($\lambda > 0$, $1 / 3 < r_0 < 1 / 2$): normalized
count of $2$-dimensional paths in `boxLatticePaths ![m₁, m₂]` with Ferrers partition sum `n`. -/
theorem cor1_cond_threeHop_pmf {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (m₁ m₂ n : ℕ) :
    (ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent 3 r₀ ![m₁, m₂])).real
        {ω | kHopCount ω.pts r₀ 3 = n} = (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) *
      ∑ w ∈ boxLatticePaths ![m₁, m₂] with
        seqDot (List.range (m₁ + 1)) (partMult m₁ (ferrersSeq2D w)) = n, (1 : ℝ) := by
  rw [thm1_cond_kHopCount_pmf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
      (by norm_num; exact hr_hi) ![m₁, m₂] n, kHopPMFFormula_three_eq_sum_filter m₁ m₂ n]

/-- Summability of the unconditional three-hop Poisson-mixture series over `m : Fin 2 → ℕ`. -/
theorem summable_uncond_threeHop_pmf {lam r₀ : ℝ} (hlam : 0 ≤ lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (n : ℕ) :
    Summable fun m : Fin 2 → ℕ ↦
      (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 0} *
        (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 1} *
        ((1 / (Nat.choose (m 0 + m 1) (m 0) : ℝ)) * ∑ w ∈ boxLatticePaths ![m 0, m 1] with
          seqDot (List.range (m 0 + 1)) (partMult (m 0) (ferrersSeq2D w)) = n, (1 : ℝ)) := by
  refine (summable_uncond_kHopCount_pmf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi) n).congr fun m ↦ ?_
  rw [Fin.prod_univ_two, show ((3 : ℕ) : ℝ) * r₀ - 1 = 3 * r₀ - 1 by norm_num,
    ← fin_two_vec_eta m, kHopPMFFormula_three_eq_sum_filter (m 0) (m 1) n]; simp

/-- **Unconditional Three-Hop Path Distribution** ($\lambda \ge 0$, $1 / 3 < r_0 < 1 / 2$):
bivariate $\mathrm{Poisson}(\lambda (3 r_0 - 1))$ mixture of $2$-dimensional Ferrers path counts. -/
theorem cor1_uncond_threeHop_pmf {lam r₀ : ℝ} (hlam : 0 ≤ lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (n : ℕ) :
    (pppUnitInterval lam).real {ω | kHopCount ω.pts r₀ 3 = n} = ∑' m : Fin 2 → ℕ,
      (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 0} *
        (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 1} *
        ((1 / (Nat.choose (m 0 + m 1) (m 0) : ℝ)) * ∑ w ∈ boxLatticePaths ![m 0, m 1] with
          seqDot (List.range (m 0 + 1)) (partMult (m 0) (ferrersSeq2D w)) = n, (1 : ℝ)) := by
  rw [thm1_uncond_kHopCount_pmf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi) n]; refine tsum_congr fun m ↦ ?_
  rw [Fin.prod_univ_two, show ((3 : ℕ) : ℝ) * r₀ - 1 = 3 * r₀ - 1 by norm_num,
    ← fin_two_vec_eta m, kHopPMFFormula_three_eq_sum_filter (m 0) (m 1) n]; simp

/-- **Conditional Three-Hop PGF** (Cauchy product coefficient-extraction form) for $\lambda > 0$,
$1 / 3 < r_0 < 1 / 2$, $m_1, m_2 \in \mathbb{N}$, and $q \in \mathbb{R}$. -/
theorem cor2_cond_threeHop_pgf_coeffExtract {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (m₁ m₂ : ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 3
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent 3 r₀ ![m₁, m₂])) =
      (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) * coeffExtract ℝ m₂
        (∏ t ∈ Finset.range (m₁ + 1), (1 - PowerSeries.C (q ^ t) * PowerSeries.X : ℝ⟦X⟧)⁻¹) := by
  rw [thm2_cond_kHopCount_pgf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
      (by norm_num; exact hr_hi) ![m₁, m₂] q, kHopPGFFormula_three_eq_coeffExtract m₁ m₂ q]

/-- **Conditional Three-Hop PGF** (normalized Gaussian $q$-binomial form) for $\lambda > 0$,
$1 / 3 < r_0 < 1 / 2$, $m_1, m_2 \in \mathbb{N}$, and $q \in \mathbb{R}$. -/
theorem cor2_cond_threeHop_pgf_qBinom {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (m₁ m₂ : ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 3
        ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent 3 r₀ ![m₁, m₂])) =
      (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) * QAnalogue.qBinom q (m₁ + m₂) m₁ := by
  rw [thm2_cond_kHopCount_pgf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
      (by norm_num; exact hr_hi) ![m₁, m₂] q, kHopPGFFormula_three_eq_qBinom m₁ m₂ q]

/-- **Conditional Three-Hop PGF** (combined Cauchy product and Gaussian $q$-binomial identities)
for $\lambda > 0$, $1 / 3 < r_0 < 1 / 2$, $m_1, m_2 \in \mathbb{N}$, and $q \in \mathbb{R}$. -/
theorem cor2_cond_threeHop_pgf {lam r₀ : ℝ} (hlam : 0 < lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (m₁ m₂ : ℕ) (q : ℝ) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 3
          ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent 3 r₀ ![m₁, m₂])) =
        (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) * coeffExtract ℝ m₂
          (∏ t ∈ Finset.range (m₁ + 1), (1 - PowerSeries.C (q ^ t) * PowerSeries.X : ℝ⟦X⟧)⁻¹) ∧
      ∫ ω, q ^ kHopCount ω.pts r₀ 3
          ∂(ProbabilityTheory.cond (pppUnitInterval lam) (lensCountEvent 3 r₀ ![m₁, m₂])) =
        (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) * QAnalogue.qBinom q (m₁ + m₂) m₁ :=
  ⟨cor2_cond_threeHop_pgf_coeffExtract hlam hr_lo hr_hi m₁ m₂ q,
    cor2_cond_threeHop_pgf_qBinom hlam hr_lo hr_hi m₁ m₂ q⟩

/-- Summability of the unconditional three-hop $q$-binomial Poisson-mixture series over
`m : Fin 2 → ℕ` for $\lambda \ge 0$, $1 / 3 < r_0 < 1 / 2$, and $|q| \le 1$. -/
theorem summable_uncond_threeHop_pgf {lam r₀ q : ℝ} (hlam : 0 ≤ lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (hq : |q| ≤ 1) :
    Summable fun m : Fin 2 → ℕ ↦
      (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 0} *
        (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 1} *
        ((1 / (Nat.choose (m 0 + m 1) (m 0) : ℝ)) * QAnalogue.qBinom q (m 0 + m 1) (m 0)) := by
  refine (summable_uncond_kHopCount_pgf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi) hq).congr fun m ↦ ?_
  rw [Fin.prod_univ_two, show ((3 : ℕ) : ℝ) * r₀ - 1 = 3 * r₀ - 1 by norm_num,
    ← fin_two_vec_eta m, kHopPGFFormula_three_eq_qBinom (m 0) (m 1) q]; simp

/-- **Unconditional Three-Hop PGF**: for $\lambda \ge 0$, $1 / 3 < r_0 < 1 / 2$, and $|q| \le 1$,
$\mathbb{E}[q^{\sigma_3}]$ under `pppUnitInterval lam` equals the bivariate
$\mathrm{Poisson}(\lambda (3 r_0 - 1))$ mixture of normalized Gaussian $q$-binomials. -/
theorem cor2_uncond_threeHop_pgf {lam r₀ q : ℝ} (hlam : 0 ≤ lam) (hr_lo : 1 / 3 < r₀)
    (hr_hi : r₀ < 1 / 2) (hq : |q| ≤ 1) :
    ∫ ω, q ^ kHopCount ω.pts r₀ 3 ∂(pppUnitInterval lam) = ∑' m : Fin 2 → ℕ,
      (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 0} *
        (poissonMeasure (Real.toNNReal (lam * (3 * r₀ - 1)))).real {m 1} *
        ((1 / (Nat.choose (m 0 + m 1) (m 0) : ℝ)) * QAnalogue.qBinom q (m 0 + m 1) (m 0)) := by
  rw [thm2_uncond_kHopCount_pgf hlam (le_rfl : 3 ≤ 3) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi) hq]; refine tsum_congr fun m ↦ ?_
  rw [Fin.prod_univ_two, show ((3 : ℕ) : ℝ) * r₀ - 1 = 3 * r₀ - 1 by norm_num,
    ← fin_two_vec_eta m, kHopPGFFormula_three_eq_qBinom (m 0) (m 1) q]; simp

/-! ### 5. Intended-Domain Four-Hop Benchmark Non-Vacuity ($k = 4, \lambda = 2, r_0 = 7/24$) -/

/-- **Intended-Domain Four-Hop Benchmark Non-Vacuity**: on `pppUnitInterval 2` at $k = 4$,
$r_0 = 7 / 24 \in (1 / 4, 1 / 3)$, $m = (4, 4, 4)$, and $n = 20$, both the conditional probability
$\mathbb{P}(\sigma_4 = 20 \mid m = (4, 4, 4))$ and the unconditional probability
$\mathbb{P}(\sigma_4 = 20)$ lie strictly inside $(0, 1)$. -/
theorem nonvacuity_fourHop_benchmark :
    0 < (ProbabilityTheory.cond (pppUnitInterval 2) (lensCountEvent 4 (7 / 24) ![4, 4, 4])).real
          {ω | kHopCount ω.pts (7 / 24) 4 = 20} ∧
      (ProbabilityTheory.cond (pppUnitInterval 2) (lensCountEvent 4 (7 / 24) ![4, 4, 4])).real
          {ω | kHopCount ω.pts (7 / 24) 4 = 20} < 1 ∧
      0 < (pppUnitInterval 2).real {ω | kHopCount ω.pts (7 / 24) 4 = 20} ∧
      (pppUnitInterval 2).real {ω | kHopCount ω.pts (7 / 24) 4 = 20} < 1 := by
  have hr_lo : 1 / ((4 : ℕ) : ℝ) < (7 / 24 : ℝ) := by norm_num
  have hr_hi : (7 / 24 : ℝ) < 1 / ((4 - 1 : ℕ) : ℝ) := by norm_num
  have hcond_eq := thm1_cond_kHopCount_pmf (by norm_num : (0 : ℝ) < 2) (by omega : 3 ≤ 4)
    hr_lo hr_hi ![4, 4, 4] 20
  have huncond_pos : 0 < (pppUnitInterval 2).real {ω | kHopCount ω.pts (7 / 24) 4 = 20} := by
    rw [thm1_uncond_kHopCount_pmf (by norm_num : (0 : ℝ) ≤ 2) (by omega : 3 ≤ 4) hr_lo hr_hi 20]
    let r : ℝ≥0 := Real.toNNReal (2 * (((4 : ℕ) : ℝ) * (7 / 24) - 1))
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr (by norm_num)
    exact lt_of_lt_of_le (mul_pos (Finset.prod_pos fun _ _ ↦
        poissonMeasure_real_singleton_pos _ hr_pos) kHopPMFFormula_four_example_pos) <|
      Summable.le_tsum (summable_uncond_kHopCount_pmf (by norm_num : (0 : ℝ) ≤ 2)
        (by omega : 3 ≤ 4) hr_lo hr_hi 20) (![4, 4, 4] : Fin 3 → ℕ) fun m _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
          (kHopPMFFormula_nonneg (by omega : 3 ≤ 4) m 20)
  have huncond_lt : (pppUnitInterval 2).real {ω | kHopCount ω.pts (7 / 24) 4 = 20} < 1 := by
    let A : Set (PointConfig ℝ) := {ω | kHopCount ω.pts (7 / 24) 4 = 20}
    let B : Set (PointConfig ℝ) := lensCountEvent 4 (7 / 24) ![0, 0, 0]
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ by
      have hle := kHopCount_le_prod_of_mem_lensCountEvent (by omega : 2 ≤ 4) hr_lo hr_hi hB
      have hprod0 : (∏ j : Fin 3, (![0, 0, 0] : Fin 3 → ℕ) j) = 0 := by decide
      rw [hprod0] at hle; have hA' : kHopCount ω.pts (7 / 24) 4 = 20 := hA; omega
    have hunion_le : (pppUnitInterval 2).real A + (pppUnitInterval 2).real B ≤ 1 := by
      rw [← measureReal_union hdisj (measurableSet_lensCountEvent 4 (7 / 24) ![0, 0, 0]),
        ← probReal_univ (μ := pppUnitInterval 2)]; exact measureReal_mono (Set.subset_univ _)
    have hB_pos := (prob_lensCountEvent_ne_zero (by norm_num : (0 : ℝ) < 2) (by omega : 2 ≤ 4)
      hr_lo hr_hi ![0, 0, 0]).2
    linarith
  exact ⟨hcond_eq.symm ▸ kHopPMFFormula_four_example_pos,
    hcond_eq.symm ▸ kHopPMFFormula_four_example_lt_one, huncond_pos, huncond_lt⟩

end Papers.arxiv_2105_07731
