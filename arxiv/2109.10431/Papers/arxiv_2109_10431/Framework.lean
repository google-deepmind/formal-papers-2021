module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haewon Jeong, Hao Wang, Flavio P. Calmon,
   "Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing
   Values", arXiv:2109.10431 (v2), https://arxiv.org/abs/2109.10431. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional

/-!
# Framework for Fair Prediction and Imputation with Missing Values

This module formalizes the probabilistic supervised learning, group fairness, data missingness,
and imputation framework from Section 2 and Section 3 of Jeong, Wang, and Calmon
(`arXiv:2109.10431v2`):

- Population risk `popRisk`, empirical risk `empRisk`, group-conditional risk `groupRisk`,
  discrimination risk `discRisk`, 0-1 misclassification loss `zeroOneLoss`, and squared loss
  `sqLoss` (`\eqref{eq::min_emp_risk}`, `\eqref{eq:disc}`).
- Observed incomplete feature vector `observeFeature` encoding missing entries via `Option`,
  together with the three missingness mechanisms (`IsMCAR`, `IsMAR`, `IsMNAR`) and their
  group-conditional counterparts (`IsGroupMCAR`, `IsGroupMAR`).
- Valid imputation maps `IsValidImputation` preserving observed coordinates, group-wise squared
  imputation error `groupImpRisk`, imputation discrimination risk `impDiscRisk`, and
  $(\varepsilon, \delta)$-conformal imputation `IsConformalImputation` (`Definition 1`,
  `Definition 2`, `\eqref{eq::sub_fair_opt_gen}`).

## Main declarations

- `Papers.arxiv_2109_10431.popRisk`, `Papers.arxiv_2109_10431.empRisk`,
  `Papers.arxiv_2109_10431.groupRisk`, `Papers.arxiv_2109_10431.discRisk`,
  `Papers.arxiv_2109_10431.zeroOneLoss`, `Papers.arxiv_2109_10431.sqLoss`: supervised
  learning risks and standard losses.
- `Papers.arxiv_2109_10431.observeFeature`, `Papers.arxiv_2109_10431.IsMCAR`,
  `Papers.arxiv_2109_10431.IsMAR`, `Papers.arxiv_2109_10431.IsMNAR`,
  `Papers.arxiv_2109_10431.IsGroupMCAR`, `Papers.arxiv_2109_10431.IsGroupMAR`: missing-value
  encoding and missingness mechanism predicates.
- `Papers.arxiv_2109_10431.IsValidImputation`, `Papers.arxiv_2109_10431.groupImpRisk`,
  `Papers.arxiv_2109_10431.impDiscRisk`, `Papers.arxiv_2109_10431.IsConformalImputation`:
  imputation validity, groupwise imputation MSE, and $(\varepsilon, \delta)$-conformality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.10431v2`, Sections 2–3):

- Section 2 (`\eqref{eq::min_emp_risk}`, `\eqref{eq:disc}`): `popRisk`, `empRisk`, `groupRisk`,
  `discRisk`, `zeroOneLoss`, `sqLoss`, `observeFeature`, `IsMCAR`, `IsMAR`, `IsMNAR`,
  `IsGroupMCAR`, `IsGroupMAR`.
- Section 3.1 (`Definition 1`): `IsValidImputation`, `groupImpRisk`, `impDiscRisk`.
- Section 3.3 (`\eqref{eq::sub_fair_opt_gen}`, `Definition 2` / ``):
  `IsConformalImputation`.

## Formalization Notes

In `main.tex` line 381 (`arXiv:2109.10431v2`), the inline definition of 0-1 loss is printed with a
typographical `=` in place of `\neq` ($\ell_{0\text{-}1}(\hat{y}, y) = \mathbb{I}[\hat{y} = y]$),
whereas Appendix A.3 (`Proofs.tex:127`), Appendix A.4 (`Proofs.tex:134-141`), and Appendix B
(`optimization.tex:44-47`, `\eqref{eq:ft_loss}`) consistently use standard misclassification loss
$\mathbf{1}[\hat{y} \neq y]$. `zeroOneLoss` formalizes $\mathbf{1}[\hat{y} \neq y]$, and
`literal_eq_indicator_refutes_appendix_a4` in `TaskAgnosticImputation.lean` verifies that the
literal equality indicator refutes the Appendix A.4 lower bound.
-/

@[expose] public section

namespace Papers.arxiv_2109_10431

open MeasureTheory ProbabilityTheory

section RiskDefinitions

variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]

/-- Zero-one misclassification loss $\ell_{0\text{-}1}(\hat{y}, y) = \mathbf{1}[\hat{y} \neq y]$
for classification tasks. -/
noncomputable def zeroOneLoss (yHat y : 𝒴) : ℝ := by
  classical
  exact if yHat = y then 0 else 1

/-- Definitional equality for `zeroOneLoss`. -/
lemma zeroOneLoss_def [DecidableEq 𝒴] (yHat y : 𝒴) :
    zeroOneLoss yHat y = if yHat = y then 0 else 1 := by
  classical
  simp [zeroOneLoss]

/-- Zero-one loss vanishes when prediction and label agree. -/
@[simp]
lemma zeroOneLoss_self (y : 𝒴) : zeroOneLoss y y = 0 := by
  classical
  simp [zeroOneLoss]

/-- Zero-one loss equals `1` when prediction and label differ. -/
@[simp]
lemma zeroOneLoss_of_ne {yHat y : 𝒴} (h : yHat ≠ y) : zeroOneLoss yHat y = 1 := by
  classical
  simp [zeroOneLoss, h]

/-- Zero-one loss is always nonnegative. -/
lemma zeroOneLoss_nonneg (yHat y : 𝒴) : 0 ≤ zeroOneLoss yHat y := by
  classical
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- Zero-one loss is always bounded above by `1`. -/
lemma zeroOneLoss_le_one (yHat y : 𝒴) : zeroOneLoss yHat y ≤ 1 := by
  classical
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- Zero-one loss is measurable on a discrete or countable-equality measurable target space. -/
lemma measurable_zeroOneLoss {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {f g : Ω → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ zeroOneLoss (f ω) (g ω)) := by
  classical
  simpa [zeroOneLoss] using
    Measurable.ite (measurableSet_eq_fun hf hg) measurable_const measurable_const

/-- Squared error loss $\ell_2(\hat{y}, y) = (\hat{y} - y)^2$ for real-valued regression. -/
def sqLoss (yHat y : ℝ) : ℝ :=
  (yHat - y) ^ 2

/-- Definitional equality for `sqLoss`. -/
lemma sqLoss_def (yHat y : ℝ) : sqLoss yHat y = (yHat - y) ^ 2 :=
  rfl

/-- Squared error loss is always nonnegative. -/
lemma sqLoss_nonneg (yHat y : ℝ) : 0 ≤ sqLoss yHat y :=
  sq_nonneg _

/-- Population risk $L(h) = \mathbb{E}[\ell(h(X), Y)]$ of a predictor $h : \mathcal{X} \to
\mathcal{Y}$ with respect to loss $\ell : \mathcal{Y} \times \mathcal{Y} \to \mathbb{R}$ under a
probability measure $\mu$. -/
noncomputable def popRisk (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ :=
  ∫ ω, ℓ (h (X ω)) (Y ω) ∂μ

/-- Definitional equality for `popRisk`. -/
lemma popRisk_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    popRisk μ X Y ℓ h = ∫ ω, ℓ (h (X ω)) (Y ω) ∂μ :=
  rfl

/-- Empirical risk $\frac{1}{n} \sum_{i=1}^n \ell(h(x_i), y_i)$ on a finite sample of size $n$. -/
noncomputable def empRisk {n : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (x i)) (y i)

/-- Definitional equality for `empRisk`. -/
lemma empRisk_def {n : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    empRisk x y ℓ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (x i)) (y i) :=
  rfl

/-- Group-conditional risk $L_s(h) = \mathbb{E}[\ell(h(X), Y) \mid S = s]$ for group
$s \in \{0, 1\}$, defined via the conditioned measure $\mu[\mid S^{-1}\{s\}]$. -/
noncomputable def groupRisk (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) (s : Fin 2) : ℝ :=
  ∫ ω, ℓ (h (X ω)) (Y ω) ∂(μ[|S ⁻¹' {s}])

/-- Definitional equality for `groupRisk`. -/
lemma groupRisk_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) (s : Fin 2) :
    groupRisk μ X Y S ℓ h s = ∫ ω, ℓ (h (X ω)) (Y ω) ∂(μ[|S ⁻¹' {s}]) :=
  rfl

/-- Discrimination risk $\mathsf{Disc}(h) = |L_0(h) - L_1(h)|$ across the two binary groups. -/
noncomputable def discRisk (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ :=
  |groupRisk μ X Y S ℓ h 0 - groupRisk μ X Y S ℓ h 1|

/-- Definitional equality for `discRisk`. -/
lemma discRisk_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    discRisk μ X Y S ℓ h = |groupRisk μ X Y S ℓ h 0 - groupRisk μ X Y S ℓ h 1| :=
  rfl

/-- Discrimination risk is always nonnegative. -/
lemma discRisk_nonneg (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    0 ≤ discRisk μ X Y S ℓ h :=
  abs_nonneg _

/-- Discrimination risk vanishes if and only if the two group risks coincide. -/
@[simp]
lemma discRisk_eq_zero_iff (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    discRisk μ X Y S ℓ h = 0 ↔
      groupRisk μ X Y S ℓ h 0 = groupRisk μ X Y S ℓ h 1 :=
  abs_eq_zero.trans sub_eq_zero

end RiskDefinitions

section MissingnessObservation

variable {Ω 𝒳_obs 𝒳_ms : Type*}

/-- Incomplete feature vector $\tilde{X} = (X_{\mathrm{obs}}, \tilde{X}_{\mathrm{ms}})$ where
$\tilde{X}_{\mathrm{ms}} = \mathrm{some}(X_{\mathrm{ms}})$ if $M = 0$ and $\mathrm{none}$ ($*$) if
$M = 1$. -/
def observeFeature (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (ω : Ω) :
    𝒳_obs × Option 𝒳_ms :=
  (X_obs ω, if M ω = 0 then some (X_ms ω) else none)

/-- Definitional equality for `observeFeature`. -/
lemma observeFeature_def (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) :
    observeFeature X_obs X_ms M =
      fun ω ↦ (X_obs ω, if M ω = 0 then some (X_ms ω) else none) :=
  rfl

/-- When $M(\omega) = 0$, `observeFeature` reveals `some (X_ms ω)`. -/
@[simp]
lemma observeFeature_of_zero {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {M : Ω → Fin 2} {ω : Ω}
    (hM : M ω = 0) :
    observeFeature X_obs X_ms M ω = (X_obs ω, some (X_ms ω)) := by
  simp [observeFeature, hM]

/-- When $M(\omega) = 1$, `observeFeature` masks the missing feature as `none`. -/
@[simp]
lemma observeFeature_of_one {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {M : Ω → Fin 2} {ω : Ω}
    (hM : M ω = 1) :
    observeFeature X_obs X_ms M ω = (X_obs ω, none) := by
  simp [observeFeature, hM]

end MissingnessObservation

section MissingnessMechanisms

variable {Ω 𝒳 𝒳_obs 𝒳_ms : Type*} [MeasurableSpace Ω]

/-- Missing Completely at Random (MCAR): the missingness indicator $M$ is independent of the
complete feature vector $X$ under $\mu$. -/
def IsMCAR [MeasurableSpace 𝒳] (X : Ω → 𝒳) (M : Ω → Fin 2) (μ : Measure Ω) : Prop :=
  IndepFun X M μ

/-- Definitional equality for `IsMCAR`. -/
lemma isMCAR_def [MeasurableSpace 𝒳] (X : Ω → 𝒳) (M : Ω → Fin 2) (μ : Measure Ω) :
    IsMCAR X M μ ↔ IndepFun X M μ :=
  Iff.rfl

/-- Missing at Random (MAR): $M$ is conditionally independent of the missing component
$X_{\mathrm{ms}}$ given the observed component $X_{\mathrm{obs}}$ under $\mu$, expressed via
conditional expectation factorization over $\sigma(X_{\mathrm{obs}})$. -/
def IsMAR [mObs : MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (μ : Measure Ω) : Prop :=
  ∀ (A : Set 𝒳_ms) (B : Set (Fin 2)), MeasurableSet A → MeasurableSet B →
    μ[(X_ms ⁻¹' A ∩ M ⁻¹' B).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs] =ᵐ[μ]
      μ[(X_ms ⁻¹' A).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs] *
        μ[(M ⁻¹' B).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs]

/-- Definitional characterization of `IsMAR`. -/
lemma isMAR_iff [mObs : MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (μ : Measure Ω) :
    IsMAR X_obs X_ms M μ ↔
      ∀ (A : Set 𝒳_ms) (B : Set (Fin 2)), MeasurableSet A → MeasurableSet B →
        μ[(X_ms ⁻¹' A ∩ M ⁻¹' B).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs] =ᵐ[μ]
          μ[(X_ms ⁻¹' A).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs] *
            μ[(M ⁻¹' B).indicator (1 : Ω → ℝ) | MeasurableSpace.comap X_obs mObs] :=
  Iff.rfl

/-- On a standard Borel space under a finite measure, `IsMAR` is equivalent to Mathlib's
conditional independence `CondIndepFun` of `X_ms` and `M` given `X_obs`. -/
theorem isMAR_iff_condIndepFun [StandardBorelSpace Ω] [mObs : MeasurableSpace 𝒳_obs]
    [MeasurableSpace 𝒳_ms] {X_obs : Ω → 𝒳_obs} (hObs : Measurable X_obs)
    {X_ms : Ω → 𝒳_ms} (hMs : Measurable X_ms) {M : Ω → Fin 2} (hM : Measurable M)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMAR X_obs X_ms M μ ↔
      CondIndepFun (MeasurableSpace.comap X_obs mObs) hObs.comap_le X_ms M μ := by
  rw [isMAR_iff, condIndepFun_iff _ _ _ _ hMs hM μ]
  constructor
  · intro h t₁ t₂ ht₁ ht₂
    obtain ⟨A, hA, rfl⟩ := ht₁
    obtain ⟨B, hB, rfl⟩ := ht₂
    exact h A B hA hB
  · intro h A B hA hB
    exact h (X_ms ⁻¹' A) (M ⁻¹' B) ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩

/-- Missing Not at Random (MNAR): neither MCAR nor MAR holds for
$(X_{\mathrm{obs}}, X_{\mathrm{ms}})$ and $M$. -/
def IsMNAR [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (μ : Measure Ω) : Prop :=
  ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧ ¬ IsMAR X_obs X_ms M μ

/-- Definitional characterization of `IsMNAR`. -/
lemma isMNAR_iff [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (μ : Measure Ω) :
    IsMNAR X_obs X_ms M μ ↔
      ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧ ¬ IsMAR X_obs X_ms M μ :=
  Iff.rfl

/-- Group-wise MCAR: for every group $s \in \{0, 1\}$ with nonzero probability
$\mu(S^{-1}\{s\}) \neq 0$, the data within group $s$ satisfy MCAR. -/
def IsGroupMCAR [MeasurableSpace 𝒳] (X : Ω → 𝒳) (S M : Ω → Fin 2) (μ : Measure Ω) : Prop :=
  ∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0 → IsMCAR X M (μ[|S ⁻¹' {s}])

/-- Definitional characterization of `IsGroupMCAR`. -/
lemma isGroupMCAR_iff [MeasurableSpace 𝒳] (X : Ω → 𝒳) (S M : Ω → Fin 2) (μ : Measure Ω) :
    IsGroupMCAR X S M μ ↔ ∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0 → IsMCAR X M (μ[|S ⁻¹' {s}]) :=
  Iff.rfl

/-- Group-wise MAR: for every group $s \in \{0, 1\}$ with nonzero probability
$\mu(S^{-1}\{s\}) \neq 0$, the data within group $s$ satisfy MAR. -/
def IsGroupMAR [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (S M : Ω → Fin 2) (μ : Measure Ω) : Prop :=
  ∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0 → IsMAR X_obs X_ms M (μ[|S ⁻¹' {s}])

/-- Definitional characterization of `IsGroupMAR`. -/
lemma isGroupMAR_iff [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (S M : Ω → Fin 2) (μ : Measure Ω) :
    IsGroupMAR X_obs X_ms S M μ ↔
      ∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0 → IsMAR X_obs X_ms M (μ[|S ⁻¹' {s}]) :=
  Iff.rfl

/-- When $\mathcal{X}_{\mathrm{obs}}$ is subsingleton, MCAR for
$(X_{\mathrm{obs}}, X_{\mathrm{ms}})$ is equivalent to MCAR for $X_{\mathrm{ms}}$. -/
theorem isMCAR_pair_iff_right_of_subsingleton [mObs : MeasurableSpace 𝒳_obs]
    [mMs : MeasurableSpace 𝒳_ms] [Subsingleton 𝒳_obs]
    (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2) (μ : Measure Ω) :
    IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ↔ IsMCAR X_ms M μ := by
  have hcomap :
      MeasurableSpace.comap (fun ω ↦ (X_obs ω, X_ms ω)) Prod.instMeasurableSpace =
        MeasurableSpace.comap X_ms mMs := by
    refine le_antisymm ?_ ?_
    · rcases isEmpty_or_nonempty Ω with hE | hNE
      · intro s _
        rw [Set.eq_empty_of_isEmpty s]
        exact @MeasurableSet.empty Ω (MeasurableSpace.comap X_ms mMs)
      · obtain ⟨ω₀⟩ := hNE
        have hcomp : (fun ω ↦ (X_obs ω, X_ms ω)) = (fun z ↦ (X_obs ω₀, z)) ∘ X_ms := by
          ext ω
          · exact Subsingleton.elim (X_obs ω) (X_obs ω₀)
          · rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_const.prodMk measurable_id).comap_le
    · have hcomp : X_ms = Prod.snd ∘ (fun ω ↦ (X_obs ω, X_ms ω)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
  rw [IsMCAR, IsMCAR, IndepFun, IndepFun, Kernel.IndepFun, Kernel.IndepFun, hcomap]

/-- When the observed feature space $\mathcal{X}_{\mathrm{obs}}$ is subsingleton (modeling trivial
or empty observed features), MAR is equivalent to MCAR. -/
theorem isMAR_iff_isMCAR_of_subsingleton [mObs : MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    [Subsingleton 𝒳_obs] (X_obs : Ω → 𝒳_obs) (X_ms : Ω → 𝒳_ms) (M : Ω → Fin 2)
    (hX : Measurable X_ms) (hM : Measurable M) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsMAR X_obs X_ms M μ ↔ IsMCAR X_ms M μ := by
  have hcomap : MeasurableSpace.comap X_obs mObs = ⊥ := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
    constructor
    · rintro ⟨t, -, rfl⟩
      rcases (Set.subsingleton_of_subsingleton (s := t)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · exact Or.inl rfl
      · by_cases h : ∃ ω, X_obs ω = x
        · obtain ⟨ω₀, rfl⟩ := h
          right
          ext ω
          simp [Subsingleton.elim (X_obs ω) (X_obs ω₀)]
        · left
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hω ↦ h ⟨ω, hω⟩
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, rfl⟩
      · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
  rw [IsMAR, isMCAR_def, indepFun_iff_measure_inter_preimage_eq_mul]
  simp only [hcomap, condExp_bot]
  constructor
  · intro h A B hA hB
    obtain ⟨_, hAB⟩ := (h A B hA hB).exists
    simp only [Pi.mul_apply, integral_indicator_one (hX hA |>.inter (hM hB)),
      integral_indicator_one (hX hA), integral_indicator_one (hM hB)] at hAB
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)),
      ENNReal.toReal_mul]
    exact hAB
  · intro h A B hA hB
    refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
    simp only [Pi.mul_apply, integral_indicator_one (hX hA |>.inter (hM hB)),
      integral_indicator_one (hX hA), integral_indicator_one (hM hB), Measure.real]
    rw [h A B hA hB, ENNReal.toReal_mul]

end MissingnessMechanisms

section ImputationDefinitions

variable {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*} [MeasurableSpace Ω]

/-- An imputation map $f_{\mathrm{imp}} : \mathcal{X}_{\mathrm{obs}} \times
\mathrm{Option}\,\mathcal{X}_{\mathrm{ms}} \to \mathcal{X}_{\mathrm{obs}} \times
\mathcal{X}_{\mathrm{ms}}$ is valid if it preserves the observed features $x_{\mathrm{obs}}$ and
leaves already-observed entries $\mathrm{some}(x_{\mathrm{ms}})$ unchanged. -/
def IsValidImputation (f_imp : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms) : Prop :=
  (∀ x_obs x_ms, f_imp (x_obs, some x_ms) = (x_obs, x_ms)) ∧
    (∀ x_obs, (f_imp (x_obs, none)).1 = x_obs)

/-- Definitional characterization of `IsValidImputation`. -/
lemma isValidImputation_iff (f_imp : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms) :
    IsValidImputation f_imp ↔
      (∀ x_obs x_ms, f_imp (x_obs, some x_ms) = (x_obs, x_ms)) ∧
        (∀ x_obs, (f_imp (x_obs, none)).1 = x_obs) :=
  Iff.rfl

/-- Group-conditional imputation squared-error performance
$L_s(f_{\mathrm{imp}}) = \mathbb{E}[\|f_{\mathrm{imp}}(\tilde{X}) - X\|_2^2 \mid M = 1, S = s]$. -/
noncomputable def groupImpRisk {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) (s : Fin 2) : ℝ :=
  ∫ ω, ‖f_imp (X_tilde ω) - X ω‖ ^ 2 ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}])

/-- Definitional equality for `groupImpRisk`. -/
lemma groupImpRisk_def {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) (s : Fin 2) :
    groupImpRisk μ X X_tilde S M f_imp s =
      ∫ ω, ‖f_imp (X_tilde ω) - X ω‖ ^ 2 ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) :=
  rfl

/-- Imputation discrimination risk
$\mathsf{Disc}(f_{\mathrm{imp}}) = |L_0(f_{\mathrm{imp}}) - L_1(f_{\mathrm{imp}})|$. -/
noncomputable def impDiscRisk {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) : ℝ :=
  |groupImpRisk μ X X_tilde S M f_imp 0 - groupImpRisk μ X X_tilde S M f_imp 1|

/-- Definitional equality for `impDiscRisk`. -/
lemma impDiscRisk_def {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) :
    impDiscRisk μ X X_tilde S M f_imp =
      |groupImpRisk μ X X_tilde S M f_imp 0 - groupImpRisk μ X X_tilde S M f_imp 1| :=
  rfl

/-- Imputation discrimination risk is always nonnegative. -/
lemma impDiscRisk_nonneg {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) :
    0 ≤ impDiscRisk μ X X_tilde S M f_imp :=
  abs_nonneg _

/-- Imputation discrimination risk vanishes iff the two group imputation risks coincide. -/
@[simp]
lemma impDiscRisk_eq_zero_iff {E : Type*} [Norm E] [Sub E]
    (μ : Measure Ω) (X : Ω → E) (X_tilde : Ω → 𝒳_obs × Option 𝒳_ms)
    (S M : Ω → Fin 2) (f_imp : 𝒳_obs × Option 𝒳_ms → E) :
    impDiscRisk μ X X_tilde S M f_imp = 0 ↔
      groupImpRisk μ X X_tilde S M f_imp 0 = groupImpRisk μ X X_tilde S M f_imp 1 :=
  abs_eq_zero.trans sub_eq_zero

/-- An imputation method $f_{\mathrm{imp}}$ is $(\varepsilon, \delta)$-conformal with respect to a
hypothesis class $\mathcal{H}$, data distribution $\mu$, and loss $\ell$ if there exists
$h \in \mathcal{H}$ achieving discrimination risk at most $\varepsilon$ and population risk at most
$\delta$ on the imputed features $f_{\mathrm{imp}}(\tilde{X})$. -/
def IsConformalImputation {𝒳_tilde 𝒳 : Type*}
    (μ : Measure Ω) (X_tilde : Ω → 𝒳_tilde) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℋ : Set (𝒳 → 𝒴)) (ε δ : ℝ) (f_imp : 𝒳_tilde → 𝒳) : Prop :=
  ∃ h ∈ ℋ,
    discRisk μ (f_imp ∘ X_tilde) Y S ℓ h ≤ ε ∧
      popRisk μ (f_imp ∘ X_tilde) Y ℓ h ≤ δ

/-- Definitional equality for `IsConformalImputation`. -/
lemma isConformalImputation_def {𝒳_tilde 𝒳 : Type*}
    (μ : Measure Ω) (X_tilde : Ω → 𝒳_tilde) (Y : Ω → 𝒴) (S : Ω → Fin 2)
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℋ : Set (𝒳 → 𝒴)) (ε δ : ℝ) (f_imp : 𝒳_tilde → 𝒳) :
    IsConformalImputation μ X_tilde Y S ℓ ℋ ε δ f_imp ↔
      ∃ h ∈ ℋ,
        discRisk μ (f_imp ∘ X_tilde) Y S ℓ h ≤ ε ∧
          popRisk μ (f_imp ∘ X_tilde) Y ℓ h ≤ δ :=
  Iff.rfl

/-- When the fairness-constrained population risk set over $\mathcal{H}$ attains a minimum value
$v$ (`IsLeast`), an imputation method $f_{\mathrm{imp}}$ is $(\varepsilon, \delta)$-conformal if
and only if $v \le \delta$. -/
theorem isConformalImputation_iff_of_isLeast {𝒳_tilde 𝒳 : Type*}
    {μ : Measure Ω} {X_tilde : Ω → 𝒳_tilde} {Y : Ω → 𝒴} {S : Ω → Fin 2}
    {ℓ : 𝒴 → 𝒴 → ℝ} {ℋ : Set (𝒳 → 𝒴)} {ε δ v : ℝ} {f_imp : 𝒳_tilde → 𝒳}
    (hLeast : IsLeast
      {r : ℝ | ∃ h ∈ ℋ, discRisk μ (f_imp ∘ X_tilde) Y S ℓ h ≤ ε ∧
        r = popRisk μ (f_imp ∘ X_tilde) Y ℓ h} v) :
    IsConformalImputation μ X_tilde Y S ℓ ℋ ε δ f_imp ↔ v ≤ δ := by
  constructor
  · rintro ⟨h, hh, hdisc, hpop⟩
    exact (hLeast.2 ⟨h, hh, hdisc, rfl⟩).trans hpop
  · intro hv
    obtain ⟨h, hh, hdisc, rfl⟩ := hLeast.1
    exact ⟨h, hh, hdisc, hv⟩

end ImputationDefinitions

end Papers.arxiv_2109_10431
