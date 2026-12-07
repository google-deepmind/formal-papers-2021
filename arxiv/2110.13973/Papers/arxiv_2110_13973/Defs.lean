module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto
public import PaperLib.InformationTheory.RateDistortion.Duality
public import PaperLib.Probability.Concentration.EmpiricalL1

/-!
# Measure-Theoretic and Plug-In Rate-Distortion Carriers

General measure-theoretic rate-distortion functions, Lagrangian dual objectives, Blahut–Arimoto
alternating-minimization functionals, Radon–Nikodym tilted updates, discrete positive-distortion
gaps, and empirical plug-in rate-distortion estimators for `arXiv:2110.13973v1` (*The Value of
Information When Deciding What to Learn*, Dilip Arumugam and Benjamin Van Roy), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.rdJointSet`, `Papers.arxiv_2110_13973.expectedDistortionENNReal`,
  `Papers.arxiv_2110_13973.expectedDistortionMeasure`,
  `Papers.arxiv_2110_13973.rdConstrainedSet`,
  `Papers.arxiv_2110_13973.measureRateDistortion`,
  `Papers.arxiv_2110_13973.measureRateDistortionReal`,
  `Papers.arxiv_2110_13973.rdDualObjective`,
  `Papers.arxiv_2110_13973.rdDualObjectiveReal`.
- `Papers.arxiv_2110_13973.baFunctional`, `Papers.arxiv_2110_13973.baFunctionalReal`,
  `Papers.arxiv_2110_13973.baNormFactor`, `Papers.arxiv_2110_13973.baUpdateDensity`,
  `Papers.arxiv_2110_13973.baJointUpdate`, `Papers.arxiv_2110_13973.baMeasureMargSeq`,
  `Papers.arxiv_2110_13973.baMeasureJointSeq`.
- `Papers.arxiv_2110_13973.posDistortionPairs`,
  `Papers.arxiv_2110_13973.globalMinPosDistortion`,
  `Papers.arxiv_2110_13973.posteriorPosDistortionPairs`,
  `Papers.arxiv_2110_13973.posteriorMinPosDistortion`,
  `Papers.arxiv_2110_13973.empiricalPosteriorPMF`,
  `Papers.arxiv_2110_13973.pluginRateDistortion`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.3 (`Eq. (1)`, `Eq. (2)`, `Eq. (3)`, lines 157–230) & Appendix B (lines 401–453):
  `rdJointSet`, `expectedDistortionENNReal`, `expectedDistortionMeasure`, `rdConstrainedSet`,
  `measureRateDistortion`, `rdDualObjective`, `baFunctional`, `baNormFactor`, `baUpdateDensity`,
  `baJointUpdate`, `baMeasureMargSeq`, `baMeasureJointSeq`.
- Section 3.1 (lines 250–275): `posDistortionPairs`, `globalMinPosDistortion`,
  `posteriorPosDistortionPairs`, `posteriorMinPosDistortion`, `empiricalPosteriorPMF`,
  `pluginRateDistortion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section MeasureRateDistortion

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Joint probability measures $\rho$ on $\Sigma \times \Xi$ whose first marginal equals the
source environment distribution `P_E`. -/
def rdJointSet (P_E : Measure Θ) : Set (Measure (Θ × Ξ)) :=
  {ρ | IsProbabilityMeasure ρ ∧ ρ.fst = P_E}

lemma rdJointSet_def (P_E : Measure Θ) :
    rdJointSet (Ξ := Ξ) P_E = {ρ | IsProbabilityMeasure ρ ∧ ρ.fst = P_E} := by rfl

@[simp, grind =]
theorem mem_rdJointSet_iff {P_E : Measure Θ} {ρ : Measure (Θ × Ξ)} :
    ρ ∈ rdJointSet P_E ↔ IsProbabilityMeasure ρ ∧ ρ.fst = P_E := by rfl

/-- Extended-nonnegative expected distortion $\int^- \mathrm{ofReal}(d(z)) \, d\rho(z)$. -/
def expectedDistortionENNReal (ρ : Measure (Θ × Ξ)) (d : Θ × Ξ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (d z) ∂ρ

lemma expectedDistortionENNReal_def (ρ : Measure (Θ × Ξ)) (d : Θ × Ξ → ℝ) :
    expectedDistortionENNReal ρ d = ∫⁻ z, ENNReal.ofReal (d z) ∂ρ := by rfl

@[simp, grind =]
theorem expectedDistortionENNReal_zero_measure (d : Θ × Ξ → ℝ) :
    expectedDistortionENNReal (0 : Measure (Θ × Ξ)) d = 0 := by
  simp [expectedDistortionENNReal]

/-- Real Bochner expected distortion $\mathbb{E}_\rho[d(\mathcal{E}, \chi)] = \int d \, d\rho$. -/
def expectedDistortionMeasure (ρ : Measure (Θ × Ξ)) (d : Θ × Ξ → ℝ) : ℝ :=
  ∫ z, d z ∂ρ

lemma expectedDistortionMeasure_def (ρ : Measure (Θ × Ξ)) (d : Θ × Ξ → ℝ) :
    expectedDistortionMeasure ρ d = ∫ z, d z ∂ρ := by rfl

@[simp, grind =]
theorem expectedDistortionMeasure_zero_measure (d : Θ × Ξ → ℝ) :
    expectedDistortionMeasure (0 : Measure (Θ × Ξ)) d = 0 := by
  simp [expectedDistortionMeasure]

/-- For an integrable almost-everywhere nonnegative distortion function, the extended-nonnegative
and Bochner expected distortions agree via `ENNReal.ofReal`. -/
theorem expectedDistortionENNReal_eq_ofReal {ρ : Measure (Θ × Ξ)} {d : Θ × Ξ → ℝ}
    (hint : Integrable d ρ) (hd : ∀ᵐ z ∂ρ, 0 ≤ d z) :
    expectedDistortionENNReal ρ d = ENNReal.ofReal (expectedDistortionMeasure ρ d) := by
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hd).symm

/-- Distortion-constrained feasible joint distribution set
$\{\rho \in \Lambda \mid d \in L^1(\rho) \wedge \mathbb{E}_\rho[d] \le D\}$. -/
def rdConstrainedSet (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) : Set (Measure (Θ × Ξ)) :=
  {ρ ∈ rdJointSet P_E | Integrable d ρ ∧ expectedDistortionMeasure ρ d ≤ D}

lemma rdConstrainedSet_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    rdConstrainedSet P_E d D =
      {ρ ∈ rdJointSet P_E | Integrable d ρ ∧ expectedDistortionMeasure ρ d ≤ D} := by rfl

@[simp, grind =]
theorem mem_rdConstrainedSet_iff {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {D : ℝ}
    {ρ : Measure (Θ × Ξ)} :
    ρ ∈ rdConstrainedSet P_E d D ↔
      ρ ∈ rdJointSet P_E ∧ Integrable d ρ ∧ expectedDistortionMeasure ρ d ≤ D := by rfl

/-- Every distortion-constrained feasible coupling belongs to `rdJointSet P_E`. -/
theorem rdConstrainedSet_subset_rdJointSet (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    rdConstrainedSet P_E d D ⊆ rdJointSet P_E := by
  exact fun _ h ↦ h.1

/-- Extended-real measure-theoretic rate-distortion function
$\mathcal{R}(D) = \inf_{\rho \in \Lambda_D} \mathbb{I}(\rho)$. -/
def measureRateDistortion (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ rdConstrainedSet P_E d D, InformationTheory.mutualInfo ρ

lemma measureRateDistortion_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    measureRateDistortion P_E d D =
      ⨅ ρ ∈ rdConstrainedSet P_E d D, InformationTheory.mutualInfo ρ := by rfl

/-- Real-valued projection of `measureRateDistortion`. -/
def measureRateDistortionReal (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) : ℝ :=
  (measureRateDistortion P_E d D).toReal

lemma measureRateDistortionReal_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    measureRateDistortionReal P_E d D = (measureRateDistortion P_E d D).toReal := by rfl

/-- Extended-real rate-distortion Lagrangian dual intercept
$\mathcal{F}(\beta) = \inf_{\rho \in \Lambda} (\mathbb{I}(\rho) + \beta \mathbb{E}_\rho[d])$. -/
def rdDualObjective (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ rdJointSet P_E,
    (InformationTheory.mutualInfo ρ + ENNReal.ofReal β * expectedDistortionENNReal ρ d)

lemma rdDualObjective_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    rdDualObjective P_E d β =
      ⨅ ρ ∈ rdJointSet P_E,
        (InformationTheory.mutualInfo ρ +
          ENNReal.ofReal β * expectedDistortionENNReal ρ d) := by rfl

/-- Real-valued projection of `rdDualObjective`. -/
def rdDualObjectiveReal (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) : ℝ :=
  (rdDualObjective P_E d β).toReal

lemma rdDualObjectiveReal_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    rdDualObjectiveReal P_E d β = (rdDualObjective P_E d β).toReal := by rfl

/-- Extended-real Blahut–Arimoto alternating-minimization functional
$\mathcal{J}(P, Q_\chi, \beta) = D_{\mathrm{KL}}(P \parallel P_E \times Q_\chi) +
\beta \mathbb{E}_P[d]$. -/
def baFunctional (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (P : Measure (Θ × Ξ))
    (Q_χ : Measure Ξ) : ℝ≥0∞ :=
  InformationTheory.klDiv P (P_E.prod Q_χ) + ENNReal.ofReal β * expectedDistortionENNReal P d

lemma baFunctional_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (P : Measure (Θ × Ξ))
    (Q_χ : Measure Ξ) :
    baFunctional P_E d β P Q_χ =
      InformationTheory.klDiv P (P_E.prod Q_χ) +
        ENNReal.ofReal β * expectedDistortionENNReal P d := by rfl

/-- Real-valued projection of `baFunctional`. -/
def baFunctionalReal (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (P : Measure (Θ × Ξ))
    (Q_χ : Measure Ξ) : ℝ :=
  (baFunctional P_E d β P Q_χ).toReal

lemma baFunctionalReal_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (P : Measure (Θ × Ξ))
    (Q_χ : Measure Ξ) :
    baFunctionalReal P_E d β P Q_χ = (baFunctional P_E d β P Q_χ).toReal := by rfl

end MeasureRateDistortion

section BANormAndDensity

variable {Θ Ξ : Type*} [MeasurableSpace Ξ]

/-- Environment-wise Blahut–Arimoto partition normalization factor
$\alpha_{Q_\chi, \beta}(e) = (\int \exp(-\beta d(e, x)) \, dQ_\chi(x))^{-1}$. -/
def baNormFactor (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (e : Θ) : ℝ :=
  (∫ x, Real.exp (-β * d (e, x)) ∂Q_χ)⁻¹

lemma baNormFactor_def (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (e : Θ) :
    baNormFactor Q_χ d β e = (∫ x, Real.exp (-β * d (e, x)) ∂Q_χ)⁻¹ := by rfl

/-- The normalization factor `baNormFactor` is always nonnegative. -/
theorem baNormFactor_nonneg (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (e : Θ) :
    0 ≤ baNormFactor Q_χ d β e := by
  exact inv_nonneg.mpr (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- On a finite target alphabet equipped with measurable singletons, `baNormFactor` with respect
to `q.toMeasure` coincides with the inverse discrete `InformationTheory.baPartitionFn`. -/
theorem baNormFactor_toMeasure_eq_inv_baPartitionFn [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (q : PMF Ξ) (d : Θ → Ξ → ℝ) (β : ℝ) (e : Θ) :
    baNormFactor q.toMeasure (Function.uncurry d) β e =
      (InformationTheory.baPartitionFn d β q e)⁻¹ := by
  rw [baNormFactor_def, InformationTheory.baPartitionFn_def,
    integral_fintype Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real_def, q.toMeasure_apply_singleton y (measurableSet_singleton y),
    smul_eq_mul, Function.uncurry_apply_pair]

/-- Radon–Nikodym update density $\alpha_{Q_\chi, \beta}(e) \exp(-\beta d(e, x))$ as an
`ℝ≥0∞`-valued function on `Θ × Ξ`. -/
def baUpdateDensity (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (z : Θ × Ξ) : ℝ≥0∞ :=
  ENNReal.ofReal (baNormFactor Q_χ d β z.1 * Real.exp (-β * d z))

lemma baUpdateDensity_def (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    baUpdateDensity Q_χ d β =
      fun z ↦ ENNReal.ofReal (baNormFactor Q_χ d β z.1 * Real.exp (-β * d z)) := by rfl

@[simp, grind =]
theorem baUpdateDensity_apply (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (z : Θ × Ξ) :
    baUpdateDensity Q_χ d β z =
      ENNReal.ofReal (baNormFactor Q_χ d β z.1 * Real.exp (-β * d z)) := by rfl

end BANormAndDensity

section BAJointIterates

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Updated joint measure $dQ_{\mathcal{E}, \chi} = \alpha_{Q_\chi, \beta}(\mathcal{E})
\exp(-\beta d(\mathcal{E}, \chi)) \, d(P_E \times Q_\chi)$. -/
def baJointUpdate (P_E : Measure Θ) (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    Measure (Θ × Ξ) :=
  (P_E.prod Q_χ).withDensity (baUpdateDensity Q_χ d β)

lemma baJointUpdate_def (P_E : Measure Θ) (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    baJointUpdate P_E Q_χ d β =
      (P_E.prod Q_χ).withDensity (baUpdateDensity Q_χ d β) := by rfl

/-- Measure-theoretic Blahut–Arimoto sequence of target marginals $Q_\chi^{(k)}$ starting from
initial target marginal `Q₁`. -/
def baMeasureMargSeq (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (Q₁ : Measure Ξ) :
    ℕ → Measure Ξ
  | 0 => Q₁
  | k + 1 => (baJointUpdate P_E (baMeasureMargSeq P_E d β Q₁ k) d β).snd

@[simp, grind =]
theorem baMeasureMargSeq_zero (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (Q₁ : Measure Ξ) :
    baMeasureMargSeq P_E d β Q₁ 0 = Q₁ := by rfl

@[simp, grind =]
theorem baMeasureMargSeq_succ (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (Q₁ : Measure Ξ)
    (k : ℕ) :
    baMeasureMargSeq P_E d β Q₁ (k + 1) =
      (baJointUpdate P_E (baMeasureMargSeq P_E d β Q₁ k) d β).snd := by rfl

/-- Measure-theoretic Blahut–Arimoto sequence of updated joint distributions
$Q_{\mathcal{E}, \chi}^{(k)}$ induced by `baMeasureMargSeq`. -/
def baMeasureJointSeq (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (Q₁ : Measure Ξ) (k : ℕ) :
    Measure (Θ × Ξ) :=
  baJointUpdate P_E (baMeasureMargSeq P_E d β Q₁ k) d β

lemma baMeasureJointSeq_def (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) (Q₁ : Measure Ξ)
    (k : ℕ) :
    baMeasureJointSeq P_E d β Q₁ k =
      baJointUpdate P_E (baMeasureMargSeq P_E d β Q₁ k) d β := by rfl

/-- Each marginal iterate `baMeasureMargSeq ... (k + 1)` is the second marginal of
`baMeasureJointSeq ... k`. -/
theorem baMeasureMargSeq_succ_eq_snd (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ)
    (Q₁ : Measure Ξ) (k : ℕ) :
    baMeasureMargSeq P_E d β Q₁ (k + 1) = (baMeasureJointSeq P_E d β Q₁ k).snd := by rfl

end BAJointIterates

section MinPosDistortion

variable {Θ Ξ : Type*}

/-- Environment-target pairs `(e, x)` with strictly positive distortion `0 < d e x`. -/
def posDistortionPairs (d : Θ → Ξ → ℝ) : Set (Θ × Ξ) :=
  {z | 0 < d z.1 z.2}

lemma posDistortionPairs_def (d : Θ → Ξ → ℝ) :
    posDistortionPairs d = {z | 0 < d z.1 z.2} := by rfl

@[simp, grind =]
theorem mem_posDistortionPairs_iff {d : Θ → Ξ → ℝ} {z : Θ × Ξ} :
    z ∈ posDistortionPairs d ↔ 0 < d z.1 z.2 := by rfl

/-- Global minimum positive distortion $\widetilde{D} = \inf_{(e, x) : d(e, x) > 0} d(e, x)$. -/
def globalMinPosDistortion (d : Θ → Ξ → ℝ) : ℝ :=
  sInf ((fun z : Θ × Ξ ↦ d z.1 z.2) '' posDistortionPairs d)

lemma globalMinPosDistortion_def (d : Θ → Ξ → ℝ) :
    globalMinPosDistortion d =
      sInf ((fun z : Θ × Ξ ↦ d z.1 z.2) '' posDistortionPairs d) := by rfl

/-- Environment-target pairs `(e, x)` in the posterior support `p e ≠ 0` with `0 < d e x`. -/
def posteriorPosDistortionPairs (p : PMF Θ) (d : Θ → Ξ → ℝ) : Set (Θ × Ξ) :=
  {z | p z.1 ≠ 0 ∧ 0 < d z.1 z.2}

lemma posteriorPosDistortionPairs_def (p : PMF Θ) (d : Θ → Ξ → ℝ) :
    posteriorPosDistortionPairs p d = {z | p z.1 ≠ 0 ∧ 0 < d z.1 z.2} := by rfl

@[simp, grind =]
theorem mem_posteriorPosDistortionPairs_iff {p : PMF Θ} {d : Θ → Ξ → ℝ} {z : Θ × Ξ} :
    z ∈ posteriorPosDistortionPairs p d ↔ p z.1 ≠ 0 ∧ 0 < d z.1 z.2 := by rfl

/-- Posterior-supported minimum positive distortion
$D(\mathbb{P}_{\mathcal{E}}) = \inf_{e : p(e) > 0, \, x : d(e, x) > 0} d(e, x)$. -/
def posteriorMinPosDistortion (p : PMF Θ) (d : Θ → Ξ → ℝ) : ℝ :=
  sInf ((fun z : Θ × Ξ ↦ d z.1 z.2) '' posteriorPosDistortionPairs p d)

lemma posteriorMinPosDistortion_def (p : PMF Θ) (d : Θ → Ξ → ℝ) :
    posteriorMinPosDistortion p d =
      sInf ((fun z : Θ × Ξ ↦ d z.1 z.2) '' posteriorPosDistortionPairs p d) := by rfl

/-- Every positive distortion value on the support of `p` bounds `posteriorMinPosDistortion` from
above. -/
theorem posteriorMinPosDistortion_le_of_pos {p : PMF Θ} {d : Θ → Ξ → ℝ} {e : Θ} {x : Ξ}
    (hp : p e ≠ 0) (hd : 0 < d e x) :
    posteriorMinPosDistortion p d ≤ d e x := by
  refine csInf_le ⟨0, ?_⟩ ⟨(e, x), ⟨hp, hd⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2.le

/-- Over finite environment and target alphabets, `posteriorMinPosDistortion p d` is strictly
positive whenever `posteriorPosDistortionPairs p d` is nonempty. -/
theorem posteriorMinPosDistortion_pos [Finite Θ] [Finite Ξ] {p : PMF Θ} {d : Θ → Ξ → ℝ}
    (hne : (posteriorPosDistortionPairs p d).Nonempty) :
    0 < posteriorMinPosDistortion p d := by
  let S : Set ℝ := (fun z : Θ × Ξ ↦ d z.1 z.2) '' posteriorPosDistortionPairs p d
  have hfin : S.Finite := Set.toFinite S
  let m := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr (hne.image _))
  have hm : m ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  rcases hm with ⟨z, hz, hm_eq⟩
  have hm_pos : 0 < m := hm_eq ▸ hz.2
  rw [posteriorMinPosDistortion_def]
  exact hm_pos.trans_le (le_csInf (hne.image _) fun x hx ↦
    Finset.min'_le _ x (hfin.mem_toFinset.mpr hx))

/-- Whenever `posteriorPosDistortionPairs p d` is nonempty, `globalMinPosDistortion d` is at most
`posteriorMinPosDistortion p d`. -/
theorem globalMinPosDistortion_le_posteriorMinPosDistortion {p : PMF Θ} {d : Θ → Ξ → ℝ}
    (hne : (posteriorPosDistortionPairs p d).Nonempty) :
    globalMinPosDistortion d ≤ posteriorMinPosDistortion p d := by
  refine csInf_le_csInf ⟨0, ?_⟩ (hne.image _) (Set.image_mono fun _ h ↦ h.2)
  rintro _ ⟨z, hz, rfl⟩
  exact hz.le

end MinPosDistortion

section PluginRateDistortion

variable {Ω Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Empirical posterior probability mass function $\widehat{\mathbb{P}}_{\mathcal{E}}$ formed
from `z` environment samples `samples : Fin z → Ω → Θ` at outcome `ω`. -/
def empiricalPosteriorPMF {z : ℕ} (hz : 0 < z) (samples : Fin z → Ω → Θ) (ω : Ω) : PMF Θ :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (ProbabilityTheory.empiricalFreq samples ω e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun e _ ↦ ProbabilityTheory.empiricalFreq_nonneg samples ω e),
      ProbabilityTheory.sum_empiricalFreq hz samples ω, ENNReal.ofReal_one])

lemma empiricalPosteriorPMF_def {z : ℕ} (hz : 0 < z) (samples : Fin z → Ω → Θ) (ω : Ω) :
    empiricalPosteriorPMF hz samples ω =
      PMF.ofFintype (fun e ↦ ENNReal.ofReal (ProbabilityTheory.empiricalFreq samples ω e)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg
            (fun e _ ↦ ProbabilityTheory.empiricalFreq_nonneg samples ω e),
          ProbabilityTheory.sum_empiricalFreq hz samples ω, ENNReal.ofReal_one]) := by rfl

lemma empiricalPosteriorPMF_apply {z : ℕ} (hz : 0 < z) (samples : Fin z → Ω → Θ) (ω : Ω)
    (e : Θ) :
    empiricalPosteriorPMF hz samples ω e =
      ENNReal.ofReal (ProbabilityTheory.empiricalFreq samples ω e) := by
  simp [empiricalPosteriorPMF]

@[simp, grind =]
theorem toReal_empiricalPosteriorPMF_apply {z : ℕ} (hz : 0 < z) (samples : Fin z → Ω → Θ)
    (ω : Ω) (e : Θ) :
    (empiricalPosteriorPMF hz samples ω e).toReal =
      ProbabilityTheory.empiricalFreq samples ω e := by
  rw [empiricalPosteriorPMF_apply,
    ENNReal.toReal_ofReal (ProbabilityTheory.empiricalFreq_nonneg samples ω e)]

/-- The $\ell_1$ distance between a posterior `p : PMF Θ` and `empiricalPosteriorPMF` equals
`ProbabilityTheory.empiricalL1Dist`. -/
theorem pmfL1Dist_empiricalPosteriorPMF (p : PMF Θ) {z : ℕ} (hz : 0 < z)
    (samples : Fin z → Ω → Θ) (ω : Ω) :
    InformationTheory.pmfL1Dist p (empiricalPosteriorPMF hz samples ω) =
      ProbabilityTheory.empiricalL1Dist samples (fun e ↦ (p e).toReal) ω := by
  rw [InformationTheory.pmfL1Dist_def, ProbabilityTheory.empiricalL1Dist_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [toReal_empiricalPosteriorPMF_apply, abs_sub_comm]

/-- Plug-in rate-distortion estimator $\widehat{\mathcal{R}}(D) =
\mathcal{R}(\widehat{\mathbb{P}}_{\mathcal{E}}, d, D)$ evaluated at outcome `ω`. -/
def pluginRateDistortion {Ξ : Type*} [Fintype Ξ] {z : ℕ} (hz : 0 < z)
    (samples : Fin z → Ω → Θ) (d : Θ → Ξ → ℝ) (D : ℝ) (ω : Ω) : ℝ :=
  InformationTheory.rateDistortion (empiricalPosteriorPMF hz samples ω) d D

lemma pluginRateDistortion_def {Ξ : Type*} [Fintype Ξ] {z : ℕ} (hz : 0 < z)
    (samples : Fin z → Ω → Θ) (d : Θ → Ξ → ℝ) (D : ℝ) (ω : Ω) :
    pluginRateDistortion hz samples d D ω =
      InformationTheory.rateDistortion (empiricalPosteriorPMF hz samples ω) d D := by rfl

/-- Strong Lagrangian duality representation of `pluginRateDistortion` whenever a feasible
discrete channel exists for the empirical posterior. -/
theorem pluginRateDistortion_eq_sSup_dual {Ξ : Type*} [Fintype Ξ] {z : ℕ} (hz : 0 < z)
    (samples : Fin z → Ω → Θ) (d : Θ → Ξ → ℝ) {D : ℝ} {ω : Ω}
    (hfeas : (InformationTheory.rdFeasibleChannels
      (empiricalPosteriorPMF hz samples ω) d D).Nonempty) :
    pluginRateDistortion hz samples d D ω =
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
        v = InformationTheory.rdDualInf (empiricalPosteriorPMF hz samples ω) d β - β * D} := by
  exact InformationTheory.rateDistortion_eq_iSup_dual hfeas

end PluginRateDistortion

end Papers.arxiv_2110_13973

end

end
