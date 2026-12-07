module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v2),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08139.Hamiltonian
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Exponential

/-!
# Terminal Power Utility, Log-Wealth Itô Decomposition, and Girsanov Density

This module formalizes the combined absolute-and-relative terminal power utility functional
$\mathcal{U} = V(T)^{1-\gamma}\prod_{j=1}^k V_j(T)^{-\gamma_j}$, its relative-wealth and
log-exponential representations, the Itô semimartingale decomposition of the weighted log-wealth
process, and the Girsanov Radon–Nikodym factorization on an arbitrary filtered probability space
`(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying an `M`-dimensional
independent filtered continuous Brownian motion `W`, from `arXiv:2105.08139v2` (Andrey
Sarantsev, "Optimal Portfolio with Power Utility of Absolute and Relative Wealth"), Section 2.2
and Section 3.1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.terminalUtility`,
  `Papers.arxiv_2105_08139.expectedTerminalUtility`: combined absolute-and-relative terminal
  power utility and its expectation under the ambient probability measure `P`.
* `Papers.arxiv_2105_08139.terminalUtility_eq_relative`,
  `Papers.arxiv_2105_08139.terminalUtility_eq_exp`: relative-wealth product factorization and
  log-exponential identity (Eq. (3) and Section 3.1).
* `Papers.arxiv_2105_08139.weightedLogWealth`, `Papers.arxiv_2105_08139.girsanovWeight`,
  `Papers.arxiv_2105_08139.isMultiLocalItoProcess_weightedLog`: weighted log-wealth process and
  its localized Itô SDE $\mathrm{d}L(t) = F(\pi(t))\,\mathrm{d}t + \mathrm{d}\mathcal{M}(t)$
  (Eq. (16)).
* `Papers.arxiv_2105_08139.terminalUtility_eq_exp_integral_mul_stochasticExp`: almost-sure
  Radon–Nikodym factorization $\mathcal{U} = \exp\bigl(\int_0^T H(s, \pi(s))\,\mathrm{d}s\bigr)
  \mathcal{E}(\mathcal{M})_T$.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.2 (Eq. (3) and surrounding displays) and Section 3.1 (Eq. (16) and surrounding proof).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

/-! ### 1. Terminal Power Utility of Absolute and Relative Wealth -/

section UtilityDefinitions

/-- Combined terminal power utility of absolute wealth and relative wealth against `k` benchmark
portfolios: $\mathcal{U} = V(T)^{1 - \gamma} \prod_{j=1}^k V_j(T)^{-\gamma_j}$. -/
def terminalUtility {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω) : ℝ :=
  wealthProcess hW mkt π T ω ^ (1 - γ) *
    ∏ j : Fin k, wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω ^ (-γBench j)

/-- Definitional formula for `terminalUtility`. -/
theorem terminalUtility_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) :
    terminalUtility hW mkt γ γBench ρ T π = fun ω ↦
      wealthProcess hW mkt π T ω ^ (1 - γ) *
        ∏ j : Fin k, wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω ^ (-γBench j) := by rfl

/-- Pointwise evaluation of `terminalUtility`. -/
@[simp, grind =]
theorem terminalUtility_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω) :
    terminalUtility hW mkt γ γBench ρ T π ω =
      wealthProcess hW mkt π T ω ^ (1 - γ) *
        ∏ j : Fin k, wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω ^ (-γBench j) := by rfl

/-- Expected terminal utility $\mathbb{E}[\mathcal{U}]$ under the ambient probability measure
`P`. -/
def expectedTerminalUtility {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) : ℝ :=
  ∫ ω, terminalUtility hW mkt γ γBench ρ T π ω ∂P

/-- Definitional formula for `expectedTerminalUtility`. -/
theorem expectedTerminalUtility_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) :
    expectedTerminalUtility hW mkt γ γBench ρ T π =
      ∫ ω, terminalUtility hW mkt γ γBench ρ T π ω ∂P := by rfl

private lemma prod_rpow_eq_rpow_sum {k : ℕ} {V : ℝ} (hV : 0 < V) (f : Fin k → ℝ) :
    (∏ j : Fin k, V ^ f j) = V ^ (∑ j : Fin k, f j) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun j ↦ f j.castSucc),
      ← Real.rpow_add hV]

/-- Relative-wealth product factorization of `terminalUtility`:
$\mathcal{U} = V(T)^{1 - \gamma - \sum_j \gamma_j} \prod_{j=1}^k (V(T) / V_j(T))^{\gamma_j}$. -/
theorem terminalUtility_eq_relative {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω) :
    terminalUtility hW mkt γ γBench ρ T π ω =
      wealthProcess hW mkt π T ω ^ (1 - γ - ∑ j : Fin k, γBench j) *
        ∏ j : Fin k,
          (wealthProcess hW mkt π T ω /
            wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω) ^ γBench j := by
  set V := wealthProcess hW mkt π T ω
  have hV : 0 < V := wealthProcess_pos hW mkt π T ω
  have hVj (j : Fin k) : 0 < wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω :=
    wealthProcess_pos hW mkt (fun t _ ↦ ρ j t) T ω
  have hterm (j : Fin k) :
      (V / wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω) ^ γBench j =
        V ^ γBench j * wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω ^ (-γBench j) := by
    rw [Real.div_rpow hV.le (hVj j).le, Real.rpow_neg (hVj j).le, div_eq_mul_inv]
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [prod_rpow_eq_rpow_sum hV γBench, ← mul_assoc, ← Real.rpow_add hV]
  have hexp : 1 - γ - ∑ j : Fin k, γBench j + ∑ j : Fin k, γBench j = 1 - γ := by ring
  rw [hexp, terminalUtility_apply]

/-- Weighted log-wealth process
$L(t) = (1 - \gamma) \ln V(t) - \sum_{j=1}^k \gamma_j \ln V_j(t)$ from Eq. (16). -/
def weightedLogWealth {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 - γ) * Real.log (wealthProcess hW mkt π t ω) -
    ∑ j : Fin k, γBench j * Real.log (wealthProcess hW mkt (fun s _ ↦ ρ j s) t ω)

/-- Definitional formula for `weightedLogWealth`. -/
theorem weightedLogWealth_def {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    weightedLogWealth hW mkt γ γBench ρ π = fun t ω ↦
      (1 - γ) * Real.log (wealthProcess hW mkt π t ω) -
        ∑ j : Fin k, γBench j * Real.log (wealthProcess hW mkt (fun s _ ↦ ρ j s) t ω) := by rfl

/-- Pointwise evaluation of `weightedLogWealth`. -/
@[simp, grind =]
theorem weightedLogWealth_apply {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) :
    weightedLogWealth hW mkt γ γBench ρ π t ω =
      (1 - γ) * Real.log (wealthProcess hW mkt π t ω) -
        ∑ j : Fin k, γBench j * Real.log (wealthProcess hW mkt (fun s _ ↦ ρ j s) t ω) := by rfl

/-- Log-exponential representation of `terminalUtility`:
$\mathcal{U} = \exp\bigl((1 - \gamma)\ln V(T) - \sum_{j=1}^k \gamma_j \ln V_j(T)\bigr)$. -/
theorem terminalUtility_eq_exp {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (T : ℝ≥0) (π : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω) :
    terminalUtility hW mkt γ γBench ρ T π ω =
      Real.exp ((1 - γ) * Real.log (wealthProcess hW mkt π T ω) -
        ∑ j : Fin k, γBench j * Real.log (wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω)) := by
  set V := wealthProcess hW mkt π T ω
  have hV : 0 < V := wealthProcess_pos hW mkt π T ω
  have hVj (j : Fin k) : 0 < wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω :=
    wealthProcess_pos hW mkt (fun t _ ↦ ρ j t) T ω
  rw [terminalUtility_apply, Real.rpow_def_of_pos hV (1 - γ)]
  have hterm (j : Fin k) :
      wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω ^ (-γBench j) =
        Real.exp (-(γBench j * Real.log (wealthProcess hW mkt (fun t _ ↦ ρ j t) T ω))) := by
    rw [Real.rpow_def_of_pos (hVj j) (-γBench j)]
    ring_nf
  simp_rw [hterm, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.sum_neg_distrib]
  ring

end UtilityDefinitions

/-! ### 2. Girsanov Weight, Weighted Log-Wealth SDE, and Radon–Nikodym Factorization -/

section GirsanovFactorization

/-- Multi-Brownian Girsanov drift weight
$\theta_m(s, \omega) = (1 - \gamma)\sum_i \pi_i(s, \omega)\Sigma_{im}(s) -
\sum_{j=1}^k \gamma_j \sum_i \rho_{ji}(s)\Sigma_{im}(s)$. -/
def girsanovWeight {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (m : Fin M) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (1 - γ) * portfolioDiffRate mkt π m s ω -
    ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω

/-- Definitional formula for `girsanovWeight`. -/
theorem girsanovWeight_def {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    girsanovWeight mkt γ γBench ρ π = fun m s ω ↦
      (1 - γ) * portfolioDiffRate mkt π m s ω -
        ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω := by rfl

/-- Pointwise evaluation of `girsanovWeight`. -/
@[simp, grind =]
theorem girsanovWeight_apply {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (m : Fin M) (s : ℝ≥0) (ω : Ω) :
    girsanovWeight mkt γ γBench ρ π m s ω =
      (1 - γ) * portfolioDiffRate mkt π m s ω -
        ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω := by rfl

private lemma dotProduct_cov_mulVec_eq {N M : ℕ} (mkt : ContinuousMarket N M) (s : ℝ≥0)
    (p q : Fin N → ℝ) :
    p ⬝ᵥ (mkt.cov s).mulVec q =
      ∑ m : Fin M, (∑ i : Fin N, p i * mkt.vol s i m) * (∑ i : Fin N, q i * mkt.vol s i m) := by
  simp only [dotProduct, Matrix.mulVec, ContinuousMarket.cov_apply]
  have hs1 (i l : Fin N) :
      p i * ((∑ m : Fin M, mkt.vol s i m * mkt.vol s l m) * q l) =
        ∑ m : Fin M, (p i * mkt.vol s i m) * (q l * mkt.vol s l m) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [Finset.mul_sum, hs1]
  have hswap1 (i : Fin N) :
      (∑ l : Fin N, ∑ m : Fin M, (p i * mkt.vol s i m) * (q l * mkt.vol s l m)) =
        ∑ m : Fin M, ∑ l : Fin N, (p i * mkt.vol s i m) * (q l * mkt.vol s l m) :=
    Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma portfolioDriftRate_eq_dot {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (ω : Ω) :
    portfolioDriftRate mkt π s ω =
      (π s ω) ⬝ᵥ mkt.drift s + (1 - ∑ i : Fin N, π s ω i) * mkt.rate s -
        (1 / 2 : ℝ) * ((π s ω) ⬝ᵥ (mkt.cov s).mulVec (π s ω)) := by
  rw [portfolioDriftRate_apply, dotProduct_cov_mulVec_eq]
  simp only [dotProduct, sq]

private lemma girsanovWeight_eq_sum_vol {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (m : Fin M) (s : ℝ≥0) (ω : Ω) :
    girsanovWeight mkt γ γBench ρ π m s ω =
      ∑ i : Fin N, terminalDiffVector γ γBench ρ s (π s ω) i * mkt.vol s i m := by
  have hswap : (∑ j : Fin k, ∑ i : Fin N, γBench j * (ρ j s i * mkt.vol s i m)) =
      ∑ i : Fin N, ∑ j : Fin k, γBench j * (ρ j s i * mkt.vol s i m) := Finset.sum_comm
  rw [girsanovWeight_apply]
  simp only [portfolioDiffRate_apply, terminalDiffVector_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, hswap]

private lemma sum_sq_girsanovWeight_eq {N M : ℕ} {Ω : Type*} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (π : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (ω : Ω) :
    (∑ m : Fin M, (girsanovWeight mkt γ γBench ρ π m s ω) ^ 2) =
      terminalDiffTerm mkt γ γBench ρ s (π s ω) := by
  simp_rw [girsanovWeight_eq_sum_vol, sq]
  rw [terminalDiffTerm_apply, quadDiffSlice_def, dotProduct_cov_mulVec_eq]
  simp [terminalDiffVector_apply, quadDiffVecSlice_apply]

/-- Strong predictability of each coordinate of `girsanovWeight mkt γ γBench ρ π`. -/
theorem isStronglyPredictable_girsanovWeight {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsPortfolio ℱ N π) (m : Fin M) :
    IsStronglyPredictable ℱ (girsanovWeight mkt γ γBench ρ π m) := by
  have hvol (i : Fin N) : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ mkt.vol s i m) :=
    (((measurable_pi_apply m).comp ((measurable_pi_apply i).comp mkt.measurable_vol)).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  have hdiff_π : IsStronglyPredictable ℱ (portfolioDiffRate mkt π m) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (portfolioDiffRate mkt π m) =
        ∑ i : Fin N, Function.uncurry (fun s ω ↦ π s ω i * mkt.vol s i m) by
      ext ⟨s, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      ((isPortfolio_iff ℱ N π).mp hπ i).mul (hvol i)
  have hdiff_ρ (j : Fin k) : IsStronglyPredictable ℱ
      (portfolioDiffRate mkt (fun t _ ↦ ρ j t) m) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (portfolioDiffRate mkt (fun t (_ : Ω) ↦ ρ j t) m) =
        ∑ i : Fin N, Function.uncurry (fun s (_ : Ω) ↦ ρ j s i * mkt.vol s i m) by
      ext ⟨s, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      ((isPortfolio_iff ℱ N _).mp ((hρ j).isBoundedPortfolio ℱ).isPortfolio i).mul (hvol i)
  have hsum : IsStronglyPredictable ℱ
      (fun s ω ↦ ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun s ω ↦
        ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω) =
        ∑ j : Fin k, Function.uncurry (fun s ω ↦
          γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω) by ext ⟨s, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ (hdiff_ρ j).const_mul (γBench j)
  exact (hdiff_π.const_mul (1 - γ)).sub hsum

/-- Uniform bound on `girsanovWeight mkt γ γBench ρ π` for bounded portfolios and benchmarks. -/
theorem exists_bound_girsanovWeight {N M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    ∃ K : ℝ, ∀ (m : Fin M) (s : ℝ≥0) (ω : Ω),
      |girsanovWeight mkt γ γBench ρ π m s ω| ≤ K := by
  obtain ⟨Cπ, hCπ⟩ := hπ.exists_bound
  obtain ⟨Cσ, hCσ⟩ := mkt.bounded_vol
  choose Cρ hCρ using fun j : Fin k ↦ ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).2
  let Cπ' := max 0 Cπ
  let Cσ' := max 0 Cσ
  let Cρ' := fun j : Fin k ↦ max 0 (Cρ j)
  let K : ℝ := |1 - γ| * ((N : ℝ) * (Cπ' * Cσ')) +
    ∑ j : Fin k, |γBench j| * ((N : ℝ) * (Cρ' j * Cσ'))
  refine ⟨K, fun m s ω ↦ ?_⟩
  rw [girsanovWeight_apply]
  have hdiff_bdd (q : Fin N → ℝ) {Cq : ℝ} (hCq0 : 0 ≤ Cq) (hq : ∀ i : Fin N, |q i| ≤ Cq) :
      |∑ i : Fin N, q i * mkt.vol s i m| ≤ (N : ℝ) * (Cq * Cσ') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |q i * mkt.vol s i m|
        ≤ ∑ _i : Fin N, Cq * Cσ' := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hq i) ((hCσ s i m).trans (le_max_right 0 Cσ)) (abs_nonneg _) hCq0
      _ = (N : ℝ) * (Cq * Cσ') := by simp
  have h1 : |(1 - γ) * portfolioDiffRate mkt π m s ω| ≤ |1 - γ| * ((N : ℝ) * (Cπ' * Cσ')) := by
    rw [abs_mul, portfolioDiffRate_apply]
    exact mul_le_mul_of_nonneg_left
      (hdiff_bdd (π s ω) (le_max_left 0 Cπ) fun i ↦ (hCπ s ω i).trans (le_max_right 0 Cπ))
      (abs_nonneg _)
  have h2 : |∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω| ≤
      ∑ j : Fin k, |γBench j| * ((N : ℝ) * (Cρ' j * Cσ')) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, portfolioDiffRate_apply]
    exact mul_le_mul_of_nonneg_left
      (hdiff_bdd (ρ j s) (le_max_left 0 (Cρ j))
        fun i ↦ (hCρ j s i).trans (le_max_right 0 (Cρ j)))
      (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Uniform pointwise bound on the single-portfolio log-wealth quadratic drift slice. -/
theorem abs_quadSlice_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) (r : ℝ)
    {CA Cg Cr Cq : ℝ} (hCA0 : 0 ≤ CA) (hCq0 : 0 ≤ Cq)
    (hA : ∀ i l : Fin N, |A i l| ≤ CA) (hg : ∀ i : Fin N, |g i| ≤ Cg) (hr : |r| ≤ Cr)
    {q : Fin N → ℝ} (hq : ∀ i : Fin N, |q i| ≤ Cq) :
    |q ⬝ᵥ g + (1 - ∑ i : Fin N, q i) * r - (1 / 2 : ℝ) * (q ⬝ᵥ A.mulVec q)| ≤
      (N : ℝ) * (Cq * Cg) + (1 + (N : ℝ) * Cq) * Cr +
        (1 / 2 : ℝ) * ((N : ℝ) * (Cq * ((N : ℝ) * (CA * Cq)))) := by
  have hdot : |q ⬝ᵥ g| ≤ (N : ℝ) * (Cq * Cg) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |q i * g i|
        ≤ ∑ _i : Fin N, Cq * Cg := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hq i) (hg i) (abs_nonneg _) hCq0
      _ = (N : ℝ) * (Cq * Cg) := by simp
  have hr_term : |(1 - ∑ i : Fin N, q i) * r| ≤ (1 + (N : ℝ) * Cq) * Cr := by
    rw [abs_mul]
    have h1q : |1 - ∑ i : Fin N, q i| ≤ 1 + (N : ℝ) * Cq := by
      calc |1 - ∑ i : Fin N, q i|
          ≤ |1| + |∑ i : Fin N, q i| := abs_sub _ _
        _ ≤ 1 + ∑ i : Fin N, |q i| := by
            rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 1 + ∑ _i : Fin N, Cq := by gcongr with i _; exact hq i
        _ = 1 + (N : ℝ) * Cq := by simp
    exact mul_le_mul h1q hr (abs_nonneg _) (by positivity)
  have hqAq : |q ⬝ᵥ A.mulVec q| ≤ (N : ℝ) * (Cq * ((N : ℝ) * (CA * Cq))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |q i * A.mulVec q i|
        ≤ ∑ _i : Fin N, Cq * ((N : ℝ) * (CA * Cq)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hq i) ?_ (abs_nonneg _) hCq0
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l : Fin N, |A i l * q l|
              ≤ ∑ _l : Fin N, CA * Cq := Finset.sum_le_sum fun l _ ↦ by
                rw [abs_mul]; exact mul_le_mul (hA i l) (hq l) (abs_nonneg _) hCA0
            _ = (N : ℝ) * (CA * Cq) := by simp
      _ = (N : ℝ) * (Cq * ((N : ℝ) * (CA * Cq))) := by simp
  have hhalf : |(1 / 2 : ℝ) * (q ⬝ᵥ A.mulVec q)| = (1 / 2 : ℝ) * |q ⬝ᵥ A.mulVec q| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  calc |q ⬝ᵥ g + (1 - ∑ i : Fin N, q i) * r - (1 / 2 : ℝ) * (q ⬝ᵥ A.mulVec q)|
      ≤ |q ⬝ᵥ g + (1 - ∑ i : Fin N, q i) * r| +
        |(1 / 2 : ℝ) * (q ⬝ᵥ A.mulVec q)| := abs_sub _ _
    _ ≤ (|q ⬝ᵥ g| + |(1 - ∑ i : Fin N, q i) * r|) +
        |(1 / 2 : ℝ) * (q ⬝ᵥ A.mulVec q)| := add_le_add (abs_add_le _ _) le_rfl
    _ = |q ⬝ᵥ g| + |(1 - ∑ i : Fin N, q i) * r| +
        (1 / 2 : ℝ) * |q ⬝ᵥ A.mulVec q| := by rw [hhalf]
    _ ≤ _ := by gcongr

/-- Measurability of the time-indexed quadratic drift slice along a measurable vector path `q`. -/
theorem measurable_quadSlice {N M : ℕ} (mkt : ContinuousMarket N M)
    {q : ℝ≥0 → Fin N → ℝ} (hq : ∀ i, Measurable (fun s ↦ q s i)) :
    Measurable (fun s ↦ q s ⬝ᵥ mkt.drift s + (1 - ∑ i : Fin N, q s i) * mkt.rate s -
      (1 / 2 : ℝ) * (q s ⬝ᵥ (mkt.cov s).mulVec (q s))) := by
  have h1 : Measurable (fun s ↦ q s ⬝ᵥ mkt.drift s) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (hq i).mul ((measurable_pi_apply i).comp mkt.measurable_drift)
  have h2 : Measurable (fun s ↦ (1 - ∑ i : Fin N, q s i) * mkt.rate s) :=
    (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hq i)).mul
      mkt.measurable_rate
  have h3 : Measurable (fun s ↦ (1 / 2 : ℝ) * (q s ⬝ᵥ (mkt.cov s).mulVec (q s))) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hq i).mul (Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp mkt.measurable_cov)).mul
          (hq l)))
  exact (h1.add h2).sub h3

private lemma locallyBrownianIntegrable_portfolioDiffRate {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π)
    (m : Fin M) :
    LocallyBrownianIntegrable ℱ P (portfolioDiffRate mkt π m) :=
  (isMultiLocalItoProcess_wealthLogProcess hW hcW mkt hπ).locallyBrownianIntegrable_diff m

private lemma locallyBrownianIntegrable_finsetSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ι : Type*} (s : Finset ι)
    (b : ι → ℝ≥0 → Ω → ℝ)
    (hb : ∀ j ∈ s, LocallyBrownianIntegrable ℱ P (b j)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ j ∈ s, b j t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hb j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))

private lemma multiLocalItoIntegral_sum_indist {M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {ι : Type*} (s : Finset ι) (b : ι → Fin M → ℝ≥0 → Ω → ℝ)
    (hb : ∀ j ∈ s, ∀ m : Fin M, LocallyBrownianIntegrable ℱ P (b j m)) :
    multiLocalItoIntegral hW (fun m t ω ↦ ∑ j ∈ s, b j m t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ j ∈ s, multiLocalItoIntegral hW (b j) t ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun m : Fin M ↦
      (hW.coord_isFilteredPreBrownianReal m).localItoIntegral_zero_indist (hcW m)] with ω hω t
    simp only [Finset.sum_empty, multiLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun m _ ↦ hω m t
  | @insert j s hj ih =>
    have hb_j := hb j (Finset.mem_insert_self j s)
    have hb_s := ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hb_sum : ∀ m : Fin M, LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, b i m t ω) :=
      fun m ↦ locallyBrownianIntegrable_finsetSum s (fun i ↦ b i m)
        fun i hi ↦ hb i (Finset.mem_insert_of_mem hi) m
    have hadd := hW.multiLocalItoIntegral_add_indist hcW hb_j hb_sum
    filter_upwards [hadd, hb_s] with ω hωadd hωs t
    simp only [Finset.sum_insert hj]
    have h1 := hωadd t
    exact h1.trans (by rw [hωs t])

private lemma multiLocalItoIntegral_girsanovWeight_indist {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    multiLocalItoIntegral hW (girsanovWeight mkt γ γBench ρ π) ≡ᵐ[P]
      fun t ω ↦ (1 - γ) * multiLocalItoIntegral hW (portfolioDiffRate mkt π) t ω -
        ∑ j : Fin k, γBench j *
          multiLocalItoIntegral hW (portfolioDiffRate mkt (fun s _ ↦ ρ j s)) t ω := by
  have hbπ := locallyBrownianIntegrable_portfolioDiffRate hW hcW mkt hπ
  have hbρ (j : Fin k) :=
    locallyBrownianIntegrable_portfolioDiffRate hW hcW mkt ((hρ j).isBoundedPortfolio ℱ)
  have hterm1 := hW.multiLocalItoIntegral_const_mul_indist hcW (1 - γ) hbπ
  have hterm2_j (j : Fin k) := hW.multiLocalItoIntegral_const_mul_indist hcW (γBench j) (hbρ j)
  have hterm2 := multiLocalItoIntegral_sum_indist hW hcW Finset.univ
    (fun j m s ω ↦ γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω)
    fun j _ m ↦ (hbρ j m).const_mul (γBench j)
  have hloc1 : ∀ m : Fin M, LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (1 - γ) * portfolioDiffRate mkt π m s ω) :=
    fun m ↦ (hbπ m).const_mul (1 - γ)
  have hloc2 : ∀ m : Fin M, LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω) :=
    fun m ↦ locallyBrownianIntegrable_finsetSum Finset.univ
      (fun j s ω ↦ γBench j * portfolioDiffRate mkt (fun t _ ↦ ρ j t) m s ω)
      fun j _ ↦ (hbρ j m).const_mul (γBench j)
  have hsub := hW.multiLocalItoIntegral_sub_indist hcW hloc1 hloc2
  filter_upwards [hsub, hterm1, hterm2, ae_all_iff.mpr hterm2_j] with ω hωsub hω1 hω2 hω2j t
  have h0 : girsanovWeight mkt γ γBench ρ π = fun m s ω ↦
      (1 - γ) * portfolioDiffRate mkt π m s ω -
        ∑ j : Fin k, γBench j * portfolioDiffRate mkt (fun r _ ↦ ρ j r) m s ω := by rfl
  rw [h0]
  have hs := hωsub t
  rw [hs, hω1 t, hω2 t]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hω2j j t

/-- Eq. (16): for any bounded portfolio `π` and deterministic bounded benchmarks `ρ`, the weighted
log-wealth process `weightedLogWealth hW mkt γ γBench ρ π` is a filtered multi-Brownian Itô process
starting at `0` with drift `terminalDriftTerm` and diffusion vector `girsanovWeight`. -/
theorem isMultiLocalItoProcess_weightedLog {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    IsFilteredMultiItoProcess ℱ W P (weightedLogWealth hW mkt γ γBench ρ π) (fun _ ↦ 0)
      (fun s ω ↦ terminalDriftTerm mkt γ γBench ρ s (π s ω))
      (girsanovWeight mkt γ γBench ρ π) := by
  have hXπ := (isMultiLocalItoProcess_wealthLogProcess hW hcW mkt hπ).smul (1 - γ)
  have hBench : ∀ m : ℕ, (hm : m ≤ k) →
      IsFilteredMultiItoProcess ℱ W P
        (fun t ω ↦ ∑ j : Fin m,
          γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            wealthLogProcess hW mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) t ω)
        (fun _ ↦ 0)
        (fun t ω ↦ ∑ j : Fin m,
          γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            portfolioDriftRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) t ω)
        (fun l t ω ↦ ∑ j : Fin m,
          γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            portfolioDiffRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) l t ω) := by
    intro m
    induction m with
    | zero =>
      intro _
      convert IsFilteredMultiItoProcess.const hW hcW (ξ := fun _ ↦ (0 : ℝ))
        stronglyMeasurable_const
      all_goals simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hterm := (isMultiLocalItoProcess_wealthLogProcess hW hcW mkt
        ((hρ ⟨m, hm⟩).isBoundedPortfolio ℱ)).smul (γBench ⟨m, hm⟩)
      have hadd := (ih hm').add hterm
      rwa [show (fun t ω ↦ ∑ j : Fin m, γBench ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ *
            wealthLogProcess hW mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ s) t ω) +
          (fun t ω ↦ γBench ⟨m, hm⟩ *
            wealthLogProcess hW mkt (fun s _ ↦ ρ ⟨m, hm⟩ s) t ω) =
          fun t ω ↦ ∑ j : Fin (m + 1), γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            wealthLogProcess hW mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) t ω
          by ext t ω; simp [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last],
        show (fun _ : Ω ↦ (0 : ℝ)) +
          (fun _ : Ω ↦ γBench ⟨m, hm⟩ * 0) = fun _ ↦ 0
          by ext; simp,
        show (fun t ω ↦ ∑ j : Fin m, γBench ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ *
            portfolioDriftRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ s) t ω) +
          (fun t ω ↦ γBench ⟨m, hm⟩ *
            portfolioDriftRate mkt (fun s _ ↦ ρ ⟨m, hm⟩ s) t ω) =
          fun t ω ↦ ∑ j : Fin (m + 1), γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            portfolioDriftRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) t ω
          by ext t ω; simp [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last],
        show (fun l t ω ↦ (∑ j : Fin m, γBench ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ *
            portfolioDiffRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ s) l t ω) +
          γBench ⟨m, hm⟩ *
            portfolioDiffRate mkt (fun s _ ↦ ρ ⟨m, hm⟩ s) l t ω) =
          fun l t ω ↦ ∑ j : Fin (m + 1), γBench ⟨j.1, lt_of_lt_of_le j.2 hm⟩ *
            portfolioDiffRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ s) l t ω
          by ext l t ω; simp [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]] at hadd
  have hSub := hXπ.sub (hBench k le_rfl)
  rwa [show (fun t ω ↦ (1 - γ) * wealthLogProcess hW mkt π t ω) -
      (fun t ω ↦ ∑ j : Fin k, γBench ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ *
        wealthLogProcess hW mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ s) t ω) =
      weightedLogWealth hW mkt γ γBench ρ π
      by ext t ω; simp [weightedLogWealth_apply, wealthProcess_apply],
    show (fun _ : Ω ↦ (1 - γ) * 0) -
      (fun _ : Ω ↦ (0 : ℝ)) = fun _ ↦ 0
      by ext; simp,
    show (fun t ω ↦ (1 - γ) * portfolioDriftRate mkt π t ω) -
      (fun t ω ↦ ∑ j : Fin k, γBench ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ *
        portfolioDriftRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ s) t ω) =
      fun s ω ↦ terminalDriftTerm mkt γ γBench ρ s (π s ω)
      by ext s ω
         simp only [Pi.sub_apply, terminalDriftTerm_apply, quadDriftSlice_def,
           portfolioDriftRate_eq_dot],
    show (fun l t ω ↦ (1 - γ) * portfolioDiffRate mkt π l t ω -
      ∑ j : Fin k, γBench ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ *
        portfolioDiffRate mkt (fun s _ ↦ ρ ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ s) l t ω) =
      girsanovWeight mkt γ γBench ρ π
      by ext l s ω; simp [girsanovWeight_apply]] at hSub

/-- Almost-sure Radon–Nikodym factorization of `terminalUtility`:
$\mathcal{U} = \exp\bigl(\int_0^T H(s, \pi(s))\,\mathrm{d}s\bigr)\,\mathcal{E}(\mathcal{M})_T$. -/
theorem terminalUtility_eq_exp_integral_mul_stochasticExp {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    ∀ᵐ ω ∂P,
      terminalUtility hW mkt γ γBench ρ T π ω =
        Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) *
          indepStochasticExp hW (girsanovWeight mkt γ γBench ρ π) T ω := by
  let θ := girsanovWeight mkt γ γBench ρ π
  have hθ_pred := isStronglyPredictable_girsanovWeight ℱ mkt γ γBench hρ hπ.isPortfolio
  obtain ⟨Kθ, hKθ⟩ := exists_bound_girsanovWeight mkt γ γBench hρ hπ
  have hIto := multiLocalItoIntegral_girsanovWeight_indist hW hcW mkt γ γBench hρ hπ
  filter_upwards [hIto.ae_eq_eval T] with ω hω
  have hqv_int (m : Fin M) :
      IntegrableOn (fun s ↦ (θ m s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
    have hmeas : Measurable (fun s ↦ (θ m s ω) ^ 2) :=
      ((((hθ_pred m).mono ℱ.predictable_le_prod).measurable).comp
        (measurable_id.prodMk measurable_const)).pow_const 2
    exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      hmeas.aestronglyMeasurable ((max 0 Kθ) ^ 2) (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hKθ m s ω).trans (le_max_right 0 Kθ)) 2)
  have hstoch_exp :
      indepStochasticExp hW θ T ω =
        Real.exp (multiLocalItoIntegral hW θ T ω -
          (1 / 2 : ℝ) * ∫ s in Set.Ioc 0 T,
            terminalDiffTerm mkt γ γBench ρ s (π s ω) ∂nnvolume) := by
    rw [indepStochasticExp_eq_exp_multiLocalItoIntegral]
    congr 3
    rw [multiItoQuadVar_apply]
    have hqv_eq : (∑ m : Fin M, itoQuadVar (θ m) T ω) =
        ∑ m : Fin M, ∫ s in Set.Ioc 0 T, (θ m s ω) ^ 2 ∂nnvolume := by
      simp_rw [itoQuadVar_apply]
    rw [hqv_eq, ← integral_finsetSum Finset.univ fun m _ ↦ hqv_int m]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      sum_sq_girsanovWeight_eq mkt γ γBench ρ π s ω
  obtain ⟨CA, hCA⟩ := mkt.bounded_cov
  obtain ⟨Cg, hCg⟩ := mkt.bounded_drift
  obtain ⟨Cr, hCr⟩ := mkt.bounded_rate
  have hint_q {q : ℝ≥0 → Fin N → ℝ} (hq_meas : ∀ i, Measurable (fun s ↦ q s i))
      {Cq : ℝ} (hCq0 : 0 ≤ Cq) (hq_bdd : ∀ s i, |q s i| ≤ Cq) :
      IntegrableOn (fun s ↦ q s ⬝ᵥ mkt.drift s + (1 - ∑ i : Fin N, q s i) * mkt.rate s -
        (1 / 2 : ℝ) * (q s ⬝ᵥ (mkt.cov s).mulVec (q s))) (Set.Ioc 0 T) nnvolume := by
    refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; simp)
      (measurable_quadSlice mkt hq_meas).aestronglyMeasurable
      ((N : ℝ) * (Cq * max 0 Cg) + (1 + (N : ℝ) * Cq) * max 0 Cr +
        (1 / 2 : ℝ) * ((N : ℝ) * (Cq * ((N : ℝ) * (max 0 CA * Cq)))))
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_quadSlice_le (mkt.cov s) (mkt.drift s) (mkt.rate s) (le_max_left 0 CA)
      hCq0
      (fun i l ↦ (hCA s i l).trans (le_max_right 0 CA))
      (fun i ↦ (hCg s i).trans (le_max_right 0 Cg))
      ((hCr s).trans (le_max_right 0 Cr)) (hq_bdd s)
  obtain ⟨Cπ, hCπ⟩ := hπ.exists_bound
  have hint_π := hint_q
    (fun i ↦
      ((((isPortfolio_iff ℱ N π).mp hπ.isPortfolio i).mono ℱ.predictable_le_prod).measurable).comp
        (measurable_id.prodMk measurable_const))
    (le_max_left 0 Cπ) (fun s i ↦ (hCπ s ω i).trans (le_max_right 0 Cπ))
  have hint_ρ (j : Fin k) : IntegrableOn (fun s ↦ ρ j s ⬝ᵥ mkt.drift s +
      (1 - ∑ i : Fin N, ρ j s i) * mkt.rate s -
      (1 / 2 : ℝ) * (ρ j s ⬝ᵥ (mkt.cov s).mulVec (ρ j s))) (Set.Ioc 0 T) nnvolume := by
    obtain ⟨hρ_meas, Cj, hCj⟩ := (isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)
    exact hint_q hρ_meas (le_max_left 0 Cj) fun s i ↦ (hCj s i).trans (le_max_right 0 Cj)
  have hint_F : IntegrableOn (fun s ↦ terminalDriftTerm mkt γ γBench ρ s (π s ω))
      (Set.Ioc 0 T) nnvolume := by
    simp only [terminalDriftTerm_apply, quadDriftSlice_def]
    exact (hint_π.const_mul (1 - γ)).sub
      (integrable_finsetSum Finset.univ fun j _ ↦ (hint_ρ j).const_mul (γBench j))
  have hint_G : IntegrableOn (fun s ↦ terminalDiffTerm mkt γ γBench ρ s (π s ω))
      (Set.Ioc 0 T) nnvolume := by
    have hsum_eq : (fun s ↦ ∑ m : Fin M, (θ m s ω) ^ 2) =
        fun s ↦ terminalDiffTerm mkt γ γBench ρ s (π s ω) :=
      funext fun s ↦ sum_sq_girsanovWeight_eq mkt γ γBench ρ π s ω
    exact hsum_eq ▸ integrable_finsetSum Finset.univ fun m _ ↦ hqv_int m
  have hF_int :
      (∫ s in Set.Ioc 0 T, terminalDriftTerm mkt γ γBench ρ s (π s ω) ∂nnvolume) =
        (1 - γ) * (∫ s in Set.Ioc 0 T, portfolioDriftRate mkt π s ω ∂nnvolume) -
          ∑ j : Fin k, γBench j *
            (∫ s in Set.Ioc 0 T, portfolioDriftRate mkt (fun t _ ↦ ρ j t) s ω ∂nnvolume) := by
    simp only [terminalDriftTerm_apply, quadDriftSlice_def, portfolioDriftRate_eq_dot]
    have hsub := integral_sub (hint_π.const_mul (1 - γ))
      (integrable_finsetSum Finset.univ fun j _ ↦ (hint_ρ j).const_mul (γBench j))
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hint_ρ j).const_mul (γBench j)] at hsub
    simp_rw [integral_const_mul] at hsub
    exact hsub
  have hH_int :
      (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) =
        (∫ s in Set.Ioc 0 T, terminalDriftTerm mkt γ γBench ρ s (π s ω) ∂nnvolume) +
          (1 / 2 : ℝ) *
            (∫ s in Set.Ioc 0 T, terminalDiffTerm mkt γ γBench ρ s (π s ω) ∂nnvolume) := by
    have hadd := integral_add hint_F (hint_G.const_mul (1 / 2 : ℝ))
    rw [integral_const_mul] at hadd
    simpa only [terminalHamiltonian_apply, quadHamiltonianSlice_def, terminalDriftTerm_apply,
      terminalDiffTerm_apply] using hadd
  have hsum_split :
      (∑ j : Fin k, γBench j *
        (∫ s in Set.Ioc 0 T, portfolioDriftRate mkt (fun t _ ↦ ρ j t) s ω ∂nnvolume +
          multiLocalItoIntegral hW (portfolioDiffRate mkt (fun t _ ↦ ρ j t)) T ω)) =
      (∑ j : Fin k, γBench j *
        ∫ s in Set.Ioc 0 T, portfolioDriftRate mkt (fun t _ ↦ ρ j t) s ω ∂nnvolume) +
      (∑ j : Fin k, γBench j *
        multiLocalItoIntegral hW (portfolioDiffRate mkt (fun t _ ↦ ρ j t)) T ω) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [terminalUtility_eq_exp, hstoch_exp, ← Real.exp_add]
  congr 1
  simp only [wealthProcess_apply, Real.log_exp, wealthLogProcess_apply]
  rw [hH_int, hF_int, hω, hsum_split]
  ring

end GirsanovFactorization

end Papers.arxiv_2105_08139

end
