module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Galvis, Freddy Hernández-Romero,
   Francisco Gómez, "A note on averaging prediction accuracy, Green's functions and other
   kernels", arXiv:2111.08146 (v2), https://arxiv.org/abs/2111.08146. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging Prediction Accuracy

This module formalizes Section 2 ("Averaging prediction accuracy") of J. Galvis,
F. Hernández-Romero, and F. Gómez, *"A note on averaging prediction accuracy, Green's functions
and other kernels"*, `arXiv:2111.08146v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08146.superlevelSet`: the superlevel set
  $[\psi > r] = \{z \mid \psi(z) > r\} = \psi^{-1}((r, +\infty))$ and its basic properties
  (`superlevelSet_def`, `mem_superlevelSet_iff`, `superlevelSet_eq_preimage_Ioi`,
  `superlevelSet_antitone`, `measurableSet_superlevelSet`).
* `Papers.arxiv_2111_08146.hitRate` and `Papers.arxiv_2111_08146.pai`: the hit rate
  $H_\phi(B) = (\int_B \phi) / (\int_A \phi)$ and Prediction Accuracy Index
  $\mathrm{PAI}_\phi(B) = H_\phi(B) / (|B| / |A|)$, its equivalent characterizations via volume
  ratios and set averages (`pai_eq_volume_div_mul_integral_div`, `pai_eq_setAverage_div`),
  benchmark values (`pai_self`, `pai_eq_one_of_ratio_eq_half`, `pai_eq_four_of_ratio_eq_fifth`),
  and the three maximization properties (`setAverage_le_of_forall_le`, `pai_le_div_setAverage`,
  `maximizerSet`, `setAverage_eq_of_subset_maximizerSet`,
  `pai_eq_div_setAverage_of_subset_maximizerSet`, `pai_le_pai_of_subset_maximizerSet`,
  `setAverage_lt_of_measure_maximizerSet_eq_zero`, `pai_strict_subregion_of_superlevel_slice`,
  `exists_strict_subregion_pai_lt`).
* `Papers.arxiv_2111_08146.ppai`, `Papers.arxiv_2111_08146.ppaiPow`,
  `Papers.arxiv_2111_08146.avgPPAI`, and `Papers.arxiv_2111_08146.layeredKernel`: penalized
  PAI (`ppaiPow_eq_rpow_one_sub_mul_pai`), average of PPAIs over nested subregions, the piecewise
  constant layered function (`layeredKernel_eq_on_layer`), and the layered cake integral identity
  (`avgPPAI_eq_integral_layeredKernel`).
* `Papers.arxiv_2111_08146.levelThreshold`, `Papers.arxiv_2111_08146.levelSubregion`,
  `Papers.arxiv_2111_08146.levelPPAI`, `Papers.arxiv_2111_08146.discreteAvgPPAI`, and
  `Papers.arxiv_2111_08146.avgLevelPPAI`: level-$s$ threshold $r(s)$, hot spot subregion
  $B_s(\psi) = [\psi > r(s)] \cap A$, level-$s$ PPAI $p(s; \psi, \phi)$ (`levelPPAI_eq`), the
  five unpenalized properties (`levelPPAI_one_le`, `div_setAverage_le_levelPPAI_self`,
  `levelPPAI_self_bounds`, `levelPPAI_eq_of_levelSubregion_subset_maximizerSet`,
  `levelPPAI_self_lt_of_strict_subregion`, `levelThreshold_zero_of_eq_superlevelSet`,
  `levelSubregion_zero_of_eq_superlevelSet`, `levelPPAI_zero_self_eq_one`), and the discrete and
  continuous averages $P_N(\psi, \phi)$ and $P(\psi, \phi)$.
* `Papers.arxiv_2111_08146.densityKernel`: the layered density kernel $K_\psi$, the Fubini
  inner-product representation (`avgLevelPPAI_eq_integral_densityKernel`), and the level-set
  integral reduction (`densityKernel_eq_setIntegral_Icc`, `densityKernel_eq_intervalIntegral`).
* `Papers.arxiv_2111_08146.example1Density`, `Papers.arxiv_2111_08146.example1Threshold`,
  `Papers.arxiv_2111_08146.example1KernelIntegral`,
  `Papers.arxiv_2111_08146.example1KernelFormula`, and
  `Papers.arxiv_2111_08146.example1KernelPrintedRHS`: the one-dimensional density
  $\psi(x) = \frac{1}{2} p (1 - |x|)^{p-1}$ on $[-1, 1]$ from Example 1, its normalization,
  superlevel sets, thresholds, subregions, and exact kernel integral formula.

## Source correspondence

* Equation (1) (`main.tex:107-109`): `superlevelSet`, `superlevelSet_eq_preimage_Ioi`.
* Section 2.1 (`main.tex:121-240`): `hitRate`, `pai`, `pai_eq_volume_div_mul_integral_div`,
  `pai_eq_setAverage_div`, `pai_self`, `pai_eq_one_of_ratio_eq_half`,
  `pai_eq_four_of_ratio_eq_fifth`, `setAverage_le_of_forall_le`, `pai_le_div_setAverage`,
  `maximizerSet`, `pai_eq_div_setAverage_of_subset_maximizerSet`,
  `pai_le_pai_of_subset_maximizerSet`, `pai_strict_subregion_of_superlevel_slice`,
  `exists_strict_subregion_pai_lt`, `ppai`, `ppaiPow`, `ppaiPow_eq_rpow_one_sub_mul_pai`,
  `avgPPAI`, `layeredKernel`, `layeredKernel_eq_on_layer`, and Equation (2)
  (`main.tex:232-234`) in `avgPPAI_eq_integral_layeredKernel`.
* Section 2.2 (`main.tex:245-297`): Equation (3) (`main.tex:250-253`) in `levelThreshold`,
  Equation (4) (`main.tex:255-257`) in `levelSubregion`, Equation (5) (`main.tex:259-262`) in
  `levelPPAI` and `levelPPAI_eq`, the five bulleted observations (`main.tex:273-286`),
  Equation (6) (`main.tex:290`) in `discreteAvgPPAI`, and Equation (7) (`main.tex:295-297`) in
  `avgLevelPPAI`.
* Section 2.3 (`main.tex:306-426`): `densityKernel`, Equation (8) (`main.tex:345-348`) in
  `avgLevelPPAI_eq_integral_densityKernel`, `densityKernel_eq_setIntegral_Icc`, and Example 1
  (`main.tex:365-419`, Equation (11)).

## Formalization Notes

* In Section 2.2 Bullet 3 (`main.tex:277`), the paper claims that $|B^*| > 0 \implies
  p(1; \phi, \phi) = R / \fint_A \phi$. Under the strict-inequality definition $B_s = [\psi > r(s)]
  \cap A$ of Equation (4), when $0 \le \phi \le R$ on $A$, $R > 0$, and $|B^*| > 0$, one has
  $r(1) = R$ (`levelThreshold_one_eq_of_maximizerSet_pos`), whence $B_1(\phi) = [\phi > R] \cap A =
  \emptyset$ (`levelSubregion_one_eq_empty_of_maximizerSet_pos`) and $p(1; \phi, \phi)$ is
  undefined ($0/0$, evaluating to $0$ in Lean) rather than $R / \fint_A \phi$
  (`levelPPAI_one_self_ne_of_maximizerSet_pos`, `example_levelPPAI_one_self_ne`). Replacing
  $B_1$ by the non-strict superlevel set $[\phi \ge r(1)] \cap A = B^*$ restores the identity
  (`pai_nonstrictLevelSubregion_one_eq`).
* In Section 2.2 Bullet 4 (`main.tex:278-281`), existence of $\varepsilon > 0$ with
  $B_s \subsetneq B_{s - \varepsilon}$ and $p(s - \varepsilon; \phi, \phi) < p(s; \phi, \phi)$ is
  proved in `exists_eps_levelPPAI_self_lt` under level-set nullness
  $\forall r \in [0, R],\, |[\phi = r] \cap A| = 0$ (which prevents jump discontinuities in
  $r \mapsto \int_{[\phi > r] \cap A} \phi$).
* In Example 1 (`main.tex:365-419`, Equation (11)), the prose writes $p > 0$ while the closed-form
  inversion $(2r/p)^{1/(p-1)}$ and maximum $p/2$ require $p > 1$; Equation (11) evaluates under
  $u = 1 - s^{1/p} \in [y, 1]$ to `example1KernelFormula`
  (`example1KernelIntegral_eq_example1KernelFormula`), whereas the printed RHS
  (`example1KernelPrintedRHS`) writes $x^\ell$ in place of $1 - y^\ell$
  (`example1KernelIntegral_ne_example1KernelPrintedRHS_at_one`,
  `example1KernelIntegral_ne_example1KernelPrintedRHS_three_at_one`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2111_08146

/-! ### Superlevel sets and maximizer sets -/

/-- The superlevel set $[\psi > r] = \{z \mid \psi(z) > r\}$ of a real-valued function $\psi$ at
threshold $r \in \mathbb{R}$. -/
def superlevelSet {α : Type*} (ψ : α → ℝ) (r : ℝ) : Set α :=
  {z | r < ψ z}

theorem superlevelSet_def {α : Type*} (ψ : α → ℝ) (r : ℝ) :
    superlevelSet ψ r = {z | r < ψ z} := by
  rfl

@[simp]
theorem mem_superlevelSet_iff {α : Type*} (ψ : α → ℝ) (r : ℝ) (z : α) :
    z ∈ superlevelSet ψ r ↔ r < ψ z := by
  rfl

/-- The superlevel set $[\psi > r]$ coincides with the preimage $\psi^{-1}((r, +\infty))$. -/
theorem superlevelSet_eq_preimage_Ioi {α : Type*} (ψ : α → ℝ) (r : ℝ) :
    superlevelSet ψ r = ψ ⁻¹' Set.Ioi r := by
  rfl

/-- The family of superlevel sets $r \mapsto [\psi > r]$ is antitone in the threshold $r$. -/
theorem superlevelSet_antitone {α : Type*} (ψ : α → ℝ) :
    Antitone (superlevelSet ψ) := by
  exact fun _ _ hle _ hz ↦ lt_of_le_of_lt hle hz

/-- If $\psi$ is measurable, every superlevel set $[\psi > r]$ is measurable. -/
theorem measurableSet_superlevelSet {α : Type*} [MeasurableSpace α] {ψ : α → ℝ}
    (hψ : Measurable ψ) (r : ℝ) :
    MeasurableSet (superlevelSet ψ r) := by
  exact hψ measurableSet_Ioi

/-- The maximizer locus $B^* = \phi^{-1}(R) \cap A = \{z \in A \mid \phi(z) = R\}$. -/
def maximizerSet {α : Type*} (A : Set α) (ϕ : α → ℝ) (R : ℝ) : Set α :=
  ϕ ⁻¹' {R} ∩ A

theorem maximizerSet_def {α : Type*} (A : Set α) (ϕ : α → ℝ) (R : ℝ) :
    maximizerSet A ϕ R = ϕ ⁻¹' {R} ∩ A := by
  rfl

@[simp]
theorem mem_maximizerSet_iff {α : Type*} (A : Set α) (ϕ : α → ℝ) (R : ℝ) (z : α) :
    z ∈ maximizerSet A ϕ R ↔ ϕ z = R ∧ z ∈ A := by
  rfl

/-! ### PAI of a subregion -/

section MeasureSpace

variable {α : Type*} [MeasureSpace α]

/-- The hit rate $H_\phi(B) = (\int_B \phi) / (\int_A \phi)$ of a candidate subregion $B$ inside a
study region $A$ with respect to a density $\phi$. -/
noncomputable def hitRate (A : Set α) (ϕ : α → ℝ) (B : Set α) : ℝ :=
  (∫ x in B, ϕ x) / (∫ x in A, ϕ x)

theorem hitRate_def (A : Set α) (ϕ : α → ℝ) (B : Set α) :
    hitRate A ϕ B = (∫ x in B, ϕ x) / (∫ x in A, ϕ x) := by
  rfl

@[simp]
theorem hitRate_self {A : Set α} {ϕ : α → ℝ} (hA : ∫ x in A, ϕ x ≠ 0) :
    hitRate A ϕ A = 1 := by
  exact div_self hA

@[simp]
theorem hitRate_empty (A : Set α) (ϕ : α → ℝ) :
    hitRate A ϕ ∅ = 0 := by
  simp [hitRate]

/-- The Prediction Accuracy Index $\mathrm{PAI}_\phi(B) = H_\phi(B) / (|B| / |A|)$ of a subregion
$B$ relative to a study region $A$ and density $\phi$. -/
noncomputable def pai (A : Set α) (ϕ : α → ℝ) (B : Set α) : ℝ :=
  hitRate A ϕ B / (volume.real B / volume.real A)

theorem pai_def (A : Set α) (ϕ : α → ℝ) (B : Set α) :
    pai A ϕ B = hitRate A ϕ B / (volume.real B / volume.real A) := by
  rfl

/-- Factorization of $\mathrm{PAI}_\phi(B)$ as $(|A| / \int_A \phi) \cdot ((\int_B \phi) / |B|)$. -/
theorem pai_eq_volume_div_mul_integral_div (A : Set α) (ϕ : α → ℝ) (B : Set α) :
    pai A ϕ B = (volume.real A / ∫ x in A, ϕ x) * ((∫ x in B, ϕ x) / volume.real B) := by
  simp only [pai_def, hitRate_def, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Characterization of $\mathrm{PAI}_\phi(B)$ as the ratio of set averages
$(\fint_B \phi) / (\fint_A \phi)$. -/
theorem pai_eq_setAverage_div (A : Set α) (ϕ : α → ℝ) (B : Set α) :
    pai A ϕ B = (⨍ x in B, ϕ x) / (⨍ x in A, ϕ x) := by
  simp only [pai_def, hitRate_def, MeasureTheory.setAverage_eq, smul_eq_mul,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- When $B = A$ has positive finite volume and nonzero total mass, $\mathrm{PAI}_\phi(A) = 1$. -/
theorem pai_self {A : Set α} {ϕ : α → ℝ} (hvol : 0 < volume.real A) (hint : ∫ x in A, ϕ x ≠ 0) :
    pai A ϕ A = 1 := by
  rw [pai_def, hitRate_self hint, div_self hvol.ne', div_one]

/-- If the volume proportion $|B| / |A|$ is $1/2$ and the hit rate $H_\phi(B)$ is $1/2$, then
$\mathrm{PAI}_\phi(B) = 1$. -/
theorem pai_eq_one_of_ratio_eq_half {A B : Set α} {ϕ : α → ℝ}
    (hvol : volume.real B / volume.real A = 1 / 2) (hhit : hitRate A ϕ B = 1 / 2) :
    pai A ϕ B = 1 := by
  rw [pai_def, hvol, hhit]
  norm_num

/-- If the volume proportion $|B| / |A|$ is $1/5$ ($20\%$) and the hit rate $H_\phi(B)$ is $4/5$
($80\%$), then $\mathrm{PAI}_\phi(B) = 4$. -/
theorem pai_eq_four_of_ratio_eq_fifth {A B : Set α} {ϕ : α → ℝ}
    (hvol : volume.real B / volume.real A = 1 / 5) (hhit : hitRate A ϕ B = 4 / 5) :
    pai A ϕ B = 4 := by
  rw [pai_def, hvol, hhit]
  norm_num

private theorem volume_ne_zero_of_volume_real_pos {B : Set α} (hB : 0 < volume.real B) :
    volume B ≠ 0 := by
  rintro h
  simp [Measure.real, h] at hB

private theorem volume_ne_top_of_volume_real_pos {B : Set α} (hB : 0 < volume.real B) :
    volume B ≠ ⊤ := by
  rintro h
  simp [Measure.real, h] at hB

/-- If $\phi(z) \le R$ for all $z \in B$ on a region $B$ of positive finite volume, then the set
average satisfies $\fint_B \phi \le R$. -/
theorem setAverage_le_of_forall_le {B : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hB : 0 < volume.real B) (hϕ : IntegrableOn ϕ B) (hR : ∀ z ∈ B, ϕ z ≤ R) :
    (⨍ z in B, ϕ z) ≤ R := by
  obtain ⟨x, hx, hle⟩ :=
    exists_setAverage_le (volume_ne_zero_of_volume_real_pos hB)
      (volume_ne_top_of_volume_real_pos hB) hϕ
  exact hle.trans (hR x hx)

/-- If $r \le \phi(z)$ for all $z \in B$ on a region $B$ of positive finite volume, then the set
average satisfies $r \le \fint_B \phi$. -/
theorem le_setAverage_of_forall_ge {B : Set α} {ϕ : α → ℝ} {r : ℝ}
    (hB : 0 < volume.real B) (hϕ : IntegrableOn ϕ B) (hr : ∀ z ∈ B, r ≤ ϕ z) :
    r ≤ ⨍ z in B, ϕ z := by
  obtain ⟨x, hx, hle⟩ :=
    exists_le_setAverage (volume_ne_zero_of_volume_real_pos hB)
      (volume_ne_top_of_volume_real_pos hB) hϕ
  exact (hr x hx).trans hle

/-- If $r < \phi(z)$ for all $z \in B$ on a region $B$ of positive finite volume, then the set
average satisfies $r < \fint_B \phi$. -/
theorem lt_setAverage_of_forall_gt {B : Set α} {ϕ : α → ℝ} {r : ℝ}
    (hB : 0 < volume.real B) (hϕ : IntegrableOn ϕ B) (hr : ∀ z ∈ B, r < ϕ z) :
    r < ⨍ z in B, ϕ z := by
  obtain ⟨x, hx, hle⟩ :=
    exists_le_setAverage (volume_ne_zero_of_volume_real_pos hB)
      (volume_ne_top_of_volume_real_pos hB) hϕ
  exact (hr x hx).trans_le hle

/-- Upper bound $\mathrm{PAI}_\phi(B) \le R / \fint_A \phi$ when $\phi \le R$ on $B$ and
$\fint_A \phi > 0$. -/
theorem pai_le_div_setAverage {A B : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hB : 0 < volume.real B) (hA : 0 < ⨍ z in A, ϕ z) (hϕ : IntegrableOn ϕ B)
    (hR : ∀ z ∈ B, ϕ z ≤ R) :
    pai A ϕ B ≤ R / (⨍ z in A, ϕ z) := by
  rw [pai_eq_setAverage_div]
  exact div_le_div_of_nonneg_right (setAverage_le_of_forall_le hB hϕ hR) hA.le

/-- On any measurable subregion $\widetilde{B} \subseteq B^* = \phi^{-1}(R) \cap A$ of positive
finite volume, the set average $\fint_{\widetilde{B}} \phi$ equals $R$. -/
theorem setAverage_eq_of_subset_maximizerSet {A Btilde : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeas : MeasurableSet Btilde) (hsub : Btilde ⊆ maximizerSet A ϕ R)
    (hvol : 0 < volume.real Btilde) :
    (⨍ z in Btilde, ϕ z) = R := by
  have hcongr : (⨍ z in Btilde, ϕ z) = ⨍ _ in Btilde, R :=
    setAverage_congr_fun hmeas (Eventually.of_forall fun z hz ↦ (hsub hz).1)
  rw [hcongr,
    setAverage_const (volume_ne_zero_of_volume_real_pos hvol)
      (volume_ne_top_of_volume_real_pos hvol)]

/-- For any measurable subregion $\widetilde{B} \subseteq B^* = \phi^{-1}(R) \cap A$ of positive
finite volume, $\mathrm{PAI}_\phi(\widetilde{B}) = R / \fint_A \phi$. -/
theorem pai_eq_div_setAverage_of_subset_maximizerSet {A Btilde : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeas : MeasurableSet Btilde) (hsub : Btilde ⊆ maximizerSet A ϕ R)
    (hvol : 0 < volume.real Btilde) :
    pai A ϕ Btilde = R / (⨍ z in A, ϕ z) := by
  rw [pai_eq_setAverage_div, setAverage_eq_of_subset_maximizerSet hmeas hsub hvol]

/-- Any positive-measure measurable subset $\widetilde{B} \subseteq B^* = \phi^{-1}(R) \cap A$
maximizes $\mathrm{PAI}_\phi$ over all positive-measure subregions $B \subseteq A$. -/
theorem pai_le_pai_of_subset_maximizerSet {A B Btilde : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hA : 0 < ⨍ z in A, ϕ z) (hR : ∀ z ∈ A, ϕ z ≤ R)
    (hmeas : MeasurableSet Btilde) (hsub : Btilde ⊆ maximizerSet A ϕ R)
    (hvol_tilde : 0 < volume.real Btilde)
    (hBA : B ⊆ A) (hvol_B : 0 < volume.real B) (hϕB : IntegrableOn ϕ B) :
    pai A ϕ B ≤ pai A ϕ Btilde := by
  rw [pai_eq_div_setAverage_of_subset_maximizerSet hmeas hsub hvol_tilde]
  exact pai_le_div_setAverage hvol_B hA hϕB (fun z hz ↦ hR z (hBA hz))

/-- When the maximizer locus $B^* = \phi^{-1}(R) \cap A$ has measure zero, any positive-measure
measurable subregion $B \subseteq A$ on which $\phi \le R$ has strict set average
$\fint_B \phi < R$. -/
theorem setAverage_lt_of_measure_maximizerSet_eq_zero {A B : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hnull : volume (maximizerSet A ϕ R) = 0) (hBA : B ⊆ A) (hmeas : MeasurableSet B)
    (hvol : 0 < volume.real B) (hϕ : IntegrableOn ϕ B) (hR : ∀ z ∈ B, ϕ z ≤ R) :
    (⨍ z in B, ϕ z) < R := by
  have hB₀ : volume B ≠ 0 := volume_ne_zero_of_volume_real_pos hvol
  have hB₁ : volume B ≠ ⊤ := volume_ne_top_of_volume_real_pos hvol
  have : Fact (volume B < ⊤) := ⟨hB₁.lt_top⟩
  have hμ_ne : (volume : Measure α).restrict B ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact hB₀
  have hN : ((volume : Measure α).restrict B) (maximizerSet A ϕ R ∪ Bᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le B _).trans hnull.le)
    · rw [Measure.restrict_apply hmeas.compl, compl_inter_self, measure_empty]
  obtain ⟨x, hxN, hle⟩ := exists_notMem_null_average_le hμ_ne hϕ hN
  simp only [mem_union, not_or, notMem_compl_iff] at hxN
  have hne : ϕ x ≠ R := fun hEq ↦ hxN.1 ⟨hEq, hBA hxN.2⟩
  exact hle.trans_lt (lt_of_le_of_ne (hR x hxN.2) hne)

/-- If $|B^*| = 0$ and $\widetilde{B} \subseteq A$ is a measurable subregion with
$|\widetilde{B}| > 0$ and $B^* \subsetneq \widetilde{B}$, then for any threshold $r$ satisfying
$\fint_{\widetilde{B}} \phi \le r < R$ such that the superlevel slice
$\widehat{B} = \widetilde{B} \cap [\phi > r]$ is measurable with $|\widehat{B}| > 0$, we have
$B^* \subsetneq \widehat{B} \subsetneq \widetilde{B}$ and
$\mathrm{PAI}_\phi(\widetilde{B}) < \mathrm{PAI}_\phi(\widehat{B}) < R / \fint_A \phi$. -/
theorem pai_strict_subregion_of_superlevel_slice {A Btilde : Set α} {ϕ : α → ℝ} {R r : ℝ}
    (hnull : volume (maximizerSet A ϕ R) = 0) (hA : 0 < ⨍ z in A, ϕ z)
    (hBA : Btilde ⊆ A) (hϕ : IntegrableOn ϕ Btilde) (hR : ∀ z ∈ Btilde, ϕ z ≤ R)
    (hBstar : maximizerSet A ϕ R ⊆ Btilde)
    (hr_low : (⨍ z in Btilde, ϕ z) ≤ r) (hr_high : r < R)
    (hmeas_hat : MeasurableSet (Btilde ∩ superlevelSet ϕ r))
    (hvol_hat : 0 < volume.real (Btilde ∩ superlevelSet ϕ r)) :
    let Bhat := Btilde ∩ superlevelSet ϕ r
    maximizerSet A ϕ R ⊂ Bhat ∧ Bhat ⊂ Btilde ∧
      pai A ϕ Btilde < pai A ϕ Bhat ∧ pai A ϕ Bhat < R / (⨍ z in A, ϕ z) := by
  intro Bhat
  have hϕ_hat : IntegrableOn ϕ Bhat := hϕ.mono_set inter_subset_left
  have h_gt : ∀ z ∈ Bhat, r < ϕ z := fun _ hz ↦ hz.2
  have h_avg_gt : r < ⨍ z in Bhat, ϕ z := lt_setAverage_of_forall_gt hvol_hat hϕ_hat h_gt
  have h_avg_lt_hat : (⨍ z in Btilde, ϕ z) < ⨍ z in Bhat, ϕ z := hr_low.trans_lt h_avg_gt
  have h_hat_lt_R : (⨍ z in Bhat, ϕ z) < R :=
    setAverage_lt_of_measure_maximizerSet_eq_zero hnull (inter_subset_left.trans hBA) hmeas_hat
      hvol_hat hϕ_hat (fun z hz ↦ hR z hz.1)
  have h_Bstar_sub : maximizerSet A ϕ R ⊆ Bhat := by
    intro z hz
    refine ⟨hBstar hz, ?_⟩
    rw [mem_superlevelSet_iff, hz.1]
    exact hr_high
  have h_Bstar_ssub : maximizerSet A ϕ R ⊂ Bhat := by
    refine ssubset_iff_subset_ne.mpr ⟨h_Bstar_sub, ?_⟩
    intro hEq
    have h0 : volume Bhat = 0 := hEq ▸ hnull
    exact (volume_ne_zero_of_volume_real_pos hvol_hat) h0
  have h_Bhat_ssub : Bhat ⊂ Btilde := by
    refine ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
    intro hEq
    rw [hEq] at h_avg_lt_hat
    exact lt_irrefl _ h_avg_lt_hat
  refine ⟨h_Bstar_ssub, h_Bhat_ssub, ?_, ?_⟩
  · rw [pai_eq_setAverage_div, pai_eq_setAverage_div]
    exact div_lt_div_of_pos_right h_avg_lt_hat hA
  · rw [pai_eq_setAverage_div]
    exact div_lt_div_of_pos_right h_hat_lt_R hA

/-- In a topological measure space where open sets have positive measure, if $|B^*| = 0$,
$\widetilde{B} \subseteq A$ is measurable with $|\widetilde{B}| > 0$, $\phi$ is measurable and
continuous at a maximizer $x_0 \in B^* \cap \mathrm{int}(\widetilde{B})$, and $\phi \le R$ on
$\widetilde{B}$, then there exists a measurable subregion $\widehat{B}$ with $|\widehat{B}| > 0$
and $B^* \subsetneq \widehat{B} \subsetneq \widetilde{B}$ such that
$\mathrm{PAI}_\phi(\widetilde{B}) < \mathrm{PAI}_\phi(\widehat{B}) < R / \fint_A \phi$. -/
theorem exists_strict_subregion_pai_lt [TopologicalSpace α]
    [Measure.IsOpenPosMeasure (volume : Measure α)]
    {A Btilde : Set α} {ϕ : α → ℝ} {R : ℝ} {x₀ : α}
    (hnull : volume (maximizerSet A ϕ R) = 0) (hA : 0 < ⨍ z in A, ϕ z)
    (hBA : Btilde ⊆ A) (hmeas : MeasurableSet Btilde) (hvol : 0 < volume.real Btilde)
    (hϕ_meas : Measurable ϕ) (hϕ : IntegrableOn ϕ Btilde) (hR : ∀ z ∈ Btilde, ϕ z ≤ R)
    (hBstar : maximizerSet A ϕ R ⊆ Btilde)
    (hx₀ : x₀ ∈ maximizerSet A ϕ R ∩ interior Btilde) (hcont : ContinuousAt ϕ x₀) :
    ∃ Bhat : Set α, MeasurableSet Bhat ∧ 0 < volume.real Bhat ∧
      maximizerSet A ϕ R ⊂ Bhat ∧ Bhat ⊂ Btilde ∧
      pai A ϕ Btilde < pai A ϕ Bhat ∧ pai A ϕ Bhat < R / (⨍ z in A, ϕ z) := by
  have h_avg_lt : (⨍ z in Btilde, ϕ z) < R :=
    setAverage_lt_of_measure_maximizerSet_eq_zero hnull hBA hmeas hvol hϕ hR
  let r := ⨍ z in Btilde, ϕ z
  let Bhat := Btilde ∩ superlevelSet ϕ r
  have hmeas_hat : MeasurableSet Bhat := hmeas.inter (measurableSet_superlevelSet hϕ_meas r)
  have hvol_hat : 0 < volume.real Bhat := by
    have h_nhds : superlevelSet ϕ r ∈ 𝓝 x₀ := by
      rw [superlevelSet_eq_preimage_Ioi]
      exact hcont.preimage_mem_nhds (Ioi_mem_nhds (hx₀.1.1.symm ▸ h_avg_lt))
    obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp h_nhds
    let V := interior Btilde ∩ U
    have hV_open : IsOpen V := isOpen_interior.inter hU_open
    have hV_nonempty : V.Nonempty := ⟨x₀, hx₀.2, hx₀U⟩
    have hV_sub : V ⊆ Bhat := fun z hz ↦ ⟨interior_subset hz.1, hU_sub hz.2⟩
    have hV_pos : 0 < (volume : Measure α) V :=
      hV_open.measure_pos (volume : Measure α) hV_nonempty
    have hBhat_pos : 0 < volume Bhat := hV_pos.trans_le (measure_mono hV_sub)
    have hBhat_lt_top : volume Bhat < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (volume_ne_top_of_volume_real_pos hvol).lt_top
    exact ENNReal.toReal_pos hBhat_pos.ne' hBhat_lt_top.ne
  obtain ⟨h1, h2, h3, h4⟩ :=
    pai_strict_subregion_of_superlevel_slice hnull hA hBA hϕ hR hBstar le_rfl h_avg_lt
      hmeas_hat hvol_hat
  exact ⟨Bhat, hmeas_hat, hvol_hat, h1, h2, h3, h4⟩

/-! ### Penalized PAI and layered cake representation -/

/-- Penalized Prediction Accuracy Index $\mathrm{PPAI}_\phi(B) = \lambda(B) \mathrm{PAI}_\phi(B)$
with general weight function $\lambda$. -/
noncomputable def ppai (A : Set α) (lam : Set α → ℝ) (ϕ : α → ℝ) (B : Set α) : ℝ :=
  lam B * pai A ϕ B

theorem ppai_def (A : Set α) (lam : Set α → ℝ) (ϕ : α → ℝ) (B : Set α) :
    ppai A lam ϕ B = lam B * pai A ϕ B := by
  rfl

/-- Power-penalized Prediction Accuracy Index
$\mathrm{PPAI}_\phi(B) = H_\phi(B) / (|B| / |A|)^{\alpha(B)}$. -/
noncomputable def ppaiPow (A : Set α) (α_exp : Set α → ℝ) (ϕ : α → ℝ) (B : Set α) : ℝ :=
  hitRate A ϕ B / (volume.real B / volume.real A) ^ (α_exp B)

theorem ppaiPow_def (A : Set α) (α_exp : Set α → ℝ) (ϕ : α → ℝ) (B : Set α) :
    ppaiPow A α_exp ϕ B = hitRate A ϕ B / (volume.real B / volume.real A) ^ (α_exp B) := by
  rfl

/-- Equivalence between power-penalized PAI and weight-penalized PAI with weight
$\lambda(B) = (|B| / |A|)^{1 - \alpha(B)}$. -/
theorem ppaiPow_eq_rpow_one_sub_mul_pai {A B : Set α} (α_exp : Set α → ℝ) (ϕ : α → ℝ)
    (hpos : 0 < volume.real B / volume.real A) :
    ppaiPow A α_exp ϕ B = (volume.real B / volume.real A) ^ (1 - α_exp B) * pai A ϕ B := by
  rw [ppaiPow_def, pai_def, Real.rpow_sub hpos, Real.rpow_one]
  rw [div_mul_div_comm, mul_comm (volume.real B / volume.real A), ← div_mul_div_comm,
    div_self hpos.ne', mul_one]

/-- The average $\mathrm{av}\,P = \frac{1}{N} \sum_{i=0}^{N-1} \mathrm{PPAI}_\phi(B_i)$ of penalized
PAI values across $N$ subregions. -/
noncomputable def avgPPAI (A : Set α) (lam : Set α → ℝ) (ϕ : α → ℝ) (N : ℕ)
    (B : ℕ → Set α) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ppai A lam ϕ (B i)

theorem avgPPAI_def (A : Set α) (lam : Set α → ℝ) (ϕ : α → ℝ) (N : ℕ) (B : ℕ → Set α) :
    avgPPAI A lam ϕ N B = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ppai A lam ϕ (B i) := by
  rfl

/-- The piecewise constant layered kernel
$K(x) = \frac{1}{N} \sum_{i=0}^{N-1} \frac{\lambda(B_i)}{|B_i|} \mathbf{1}_{B_i}(x)$. -/
noncomputable def layeredKernel (lam : Set α → ℝ) (N : ℕ) (B : ℕ → Set α) (x : α) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
    (B i).indicator (fun _ ↦ lam (B i) / volume.real (B i)) x

theorem layeredKernel_def (lam : Set α → ℝ) (N : ℕ) (B : ℕ → Set α) (x : α) :
    layeredKernel lam N B x =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
        (B i).indicator (fun _ ↦ lam (B i) / volume.real (B i)) x := by
  rfl

/-- For a nested antitone sequence of subregions $B_0 \supseteq B_1 \supseteq \cdots$ and a point
$x \in B_k$ that does not belong to $B_i$ for $k < i < N$ (for instance $x \in B_k \setminus
B_{k+1}$), the layered kernel evaluates to
$K(x) = \frac{1}{N} \sum_{i=0}^{k} \frac{\lambda(B_i)}{|B_i|}$. -/
theorem layeredKernel_eq_on_layer {lam : Set α → ℝ} {N k : ℕ} {B : ℕ → Set α} {x : α}
    (hB : ∀ ⦃i j⦄, i ≤ j → B j ⊆ B i) (hk : k < N)
    (hx_in : x ∈ B k) (hx_out : ∀ i, k < i → i < N → x ∉ B i) :
    layeredKernel lam N B x =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), lam (B i) / volume.real (B i) := by
  rw [layeredKernel_def]
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk)]
  have h1 :
      ∑ i ∈ Finset.range (k + 1),
        (B i).indicator (fun _ ↦ lam (B i) / volume.real (B i)) x =
      ∑ i ∈ Finset.range (k + 1), lam (B i) / volume.real (B i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact Set.indicator_of_mem (hB hi hx_in) _
  have h2 :
      ∑ i ∈ Finset.Ico (k + 1) N,
        (B i).indicator (fun _ ↦ lam (B i) / volume.real (B i)) x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact Set.indicator_of_notMem (hx_out i hi.1 hi.2) _
  rw [h1, h2, add_zero]

/-- Specialization of `layeredKernel_eq_on_layer` to points $x \in B_k \setminus B_{k+1}$ for an
antitone family of subregions. -/
theorem layeredKernel_eq_of_mem_diff {lam : Set α → ℝ} {N k : ℕ} {B : ℕ → Set α} {x : α}
    (hB : ∀ ⦃i j⦄, i ≤ j → B j ⊆ B i) (hk : k < N) (hx : x ∈ B k \ B (k + 1)) :
    layeredKernel lam N B x =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), lam (B i) / volume.real (B i) := by
  exact layeredKernel_eq_on_layer hB hk hx.1 fun _ hi _ hxi ↦ hx.2 (hB hi hxi)

/-- Layered cake representation: the average of penalized PAI values over subregions $B_i$ equals
$(|A| / \int_A \phi) \int \phi(x) K(x) \, dx$. -/
theorem avgPPAI_eq_integral_layeredKernel {A : Set α} {lam : Set α → ℝ} {ϕ : α → ℝ}
    {N : ℕ} {B : ℕ → Set α}
    (hB : ∀ i < N, MeasurableSet (B i)) (hϕ : ∀ i < N, IntegrableOn ϕ (B i)) :
    avgPPAI A lam ϕ N B =
      (volume.real A / ∫ x in A, ϕ x) * ∫ x, ϕ x * layeredKernel lam N B x := by
  have h_rewrite :
      (fun x ↦ ϕ x * layeredKernel lam N B x) =
      fun x ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
        (B i).indicator (fun y ↦ (lam (B i) / volume.real (B i)) * ϕ y) x := by
    ext x
    rw [layeredKernel_def, ← mul_assoc, mul_comm (ϕ x) (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ B i <;> simp [hx, mul_comm]
  rw [h_rewrite, integral_const_mul]
  have h_int_sum :
      (∫ x : α, ∑ i ∈ Finset.range N,
        (B i).indicator (fun y ↦ (lam (B i) / volume.real (B i)) * ϕ y) x) =
      ∑ i ∈ Finset.range N,
        ∫ x : α, (B i).indicator (fun y ↦ (lam (B i) / volume.real (B i)) * ϕ y) x := by
    refine integral_finsetSum (Finset.range N) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact IntegrableOn.integrable_indicator ((hϕ i hi).const_mul _) (hB i hi)
  rw [h_int_sum, avgPPAI_def]
  rw [← mul_assoc, mul_comm (volume.real A / ∫ x in A, ϕ x) (N : ℝ)⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [integral_indicator (hB i hi), integral_const_mul, ppai_def,
    pai_eq_volume_div_mul_integral_div]
  ring

/-! ### PAI of a random variable -/

/-- The level-$s$ threshold
$r(s) = \inf \{r \ge 0 \mid \int_{[\psi > r] \cap A} \psi = (1 - s) \int_A \psi\}$. -/
noncomputable def levelThreshold (A : Set α) (ψ : α → ℝ) (s : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∫ z in superlevelSet ψ r ∩ A, ψ z = (1 - s) * ∫ z in A, ψ z}

theorem levelThreshold_def (A : Set α) (ψ : α → ℝ) (s : ℝ) :
    levelThreshold A ψ s =
      sInf {r : ℝ | 0 ≤ r ∧ ∫ z in superlevelSet ψ r ∩ A, ψ z = (1 - s) * ∫ z in A, ψ z} := by
  rfl

/-- The level-$s$ hot spot subregion $B_s(\psi) = [\psi > r(s)] \cap A$. -/
noncomputable def levelSubregion (A : Set α) (ψ : α → ℝ) (s : ℝ) : Set α :=
  superlevelSet ψ (levelThreshold A ψ s) ∩ A

theorem levelSubregion_def (A : Set α) (ψ : α → ℝ) (s : ℝ) :
    levelSubregion A ψ s = superlevelSet ψ (levelThreshold A ψ s) ∩ A := by
  rfl

@[simp]
theorem mem_levelSubregion_iff (A : Set α) (ψ : α → ℝ) (s : ℝ) (z : α) :
    z ∈ levelSubregion A ψ s ↔ levelThreshold A ψ s < ψ z ∧ z ∈ A := by
  rfl

theorem levelSubregion_subset (A : Set α) (ψ : α → ℝ) (s : ℝ) :
    levelSubregion A ψ s ⊆ A := by
  exact inter_subset_right

/-- The level-$s$ prediction accuracy index $p(s; \psi, \phi) = \mathrm{PPAI}_\phi(B_s(\psi))$. -/
noncomputable def levelPPAI (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (s : ℝ) : ℝ :=
  ppai A lam ϕ (levelSubregion A ψ s)

theorem levelPPAI_def (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (s : ℝ) :
    levelPPAI A lam ψ ϕ s = ppai A lam ϕ (levelSubregion A ψ s) := by
  rfl

/-- Explicit volume-and-integral expansion of the level-$s$ prediction accuracy index
$p(s; \psi, \phi) = \frac{|A|}{\int_A \phi} \lambda(B_s) \frac{\int_{B_s} \phi}{|B_s|}$. -/
theorem levelPPAI_eq (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (s : ℝ) :
    levelPPAI A lam ψ ϕ s =
      (volume.real A / ∫ z in A, ϕ z) * lam (levelSubregion A ψ s) *
        ((∫ z in levelSubregion A ψ s, ϕ z) / volume.real (levelSubregion A ψ s)) := by
  rw [levelPPAI_def, ppai_def, pai_eq_volume_div_mul_integral_div]
  ring

/-- Expression of the level-$s$ prediction accuracy index via set averages:
$p(s; \psi, \phi) = \lambda(B_s) (\fint_{B_s} \phi) / (\fint_A \phi)$. -/
theorem levelPPAI_eq_mul_setAverage_div (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (s : ℝ) :
    levelPPAI A lam ψ ϕ s =
      lam (levelSubregion A ψ s) * ((⨍ z in levelSubregion A ψ s, ϕ z) / (⨍ z in A, ϕ z)) := by
  rw [levelPPAI_def, ppai_def, pai_eq_setAverage_div]

@[simp]
theorem levelPPAI_one (A : Set α) (ψ ϕ : α → ℝ) (s : ℝ) :
    levelPPAI A (fun _ ↦ 1) ψ ϕ s = pai A ϕ (levelSubregion A ψ s) := by
  simp [levelPPAI_def, ppai_def]

/-- Unpenalized upper bound: for $\lambda = 1$, $p(s; \psi, \phi) \le R / \fint_A \phi$. -/
theorem levelPPAI_one_le {A : Set α} {ψ ϕ : α → ℝ} {s R : ℝ}
    (hvol : 0 < volume.real (levelSubregion A ψ s)) (hA : 0 < ⨍ z in A, ϕ z)
    (hϕ : IntegrableOn ϕ (levelSubregion A ψ s)) (hR : ∀ z ∈ A, ϕ z ≤ R) :
    levelPPAI A (fun _ ↦ 1) ψ ϕ s ≤ R / (⨍ z in A, ϕ z) := by
  rw [levelPPAI_one]
  exact pai_le_div_setAverage hvol hA hϕ (fun z hz ↦ hR z hz.2)

/-- Unpenalized self-prediction lower bound: for $\psi = \phi$ and $\lambda = 1$,
$r(s) / \fint_A \phi \le p(s; \phi, \phi)$. -/
theorem div_setAverage_le_levelPPAI_self {A : Set α} {ϕ : α → ℝ} {s : ℝ}
    (hvol : 0 < volume.real (levelSubregion A ϕ s)) (hA : 0 < ⨍ z in A, ϕ z)
    (hϕ : IntegrableOn ϕ (levelSubregion A ϕ s)) :
    levelThreshold A ϕ s / (⨍ z in A, ϕ z) ≤ levelPPAI A (fun _ ↦ 1) ϕ ϕ s := by
  rw [levelPPAI_one, pai_eq_setAverage_div]
  refine div_le_div_of_nonneg_right ?_ hA.le
  exact le_setAverage_of_forall_ge hvol hϕ fun _ hz ↦ hz.1.le

/-- Unpenalized self-prediction two-sided bounds: for $\psi = \phi$ and $\lambda = 1$,
$r(s) / \fint_A \phi \le p(s; \phi, \phi) \le R / \fint_A \phi$. -/
theorem levelPPAI_self_bounds {A : Set α} {ϕ : α → ℝ} {s R : ℝ}
    (hvol : 0 < volume.real (levelSubregion A ϕ s)) (hA : 0 < ⨍ z in A, ϕ z)
    (hϕ : IntegrableOn ϕ (levelSubregion A ϕ s)) (hR : ∀ z ∈ A, ϕ z ≤ R) :
    levelThreshold A ϕ s / (⨍ z in A, ϕ z) ≤ levelPPAI A (fun _ ↦ 1) ϕ ϕ s ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ s ≤ R / (⨍ z in A, ϕ z) := by
  exact ⟨div_setAverage_le_levelPPAI_self hvol hA hϕ, levelPPAI_one_le hvol hA hϕ hR⟩

/-- If $B_s(\phi)$ is a measurable positive-measure subset of the maximizer locus $B^*$, then
$p(s; \phi, \phi) = R / \fint_A \phi$. -/
theorem levelPPAI_eq_of_levelSubregion_subset_maximizerSet {A : Set α} {ϕ : α → ℝ} {s R : ℝ}
    (hmeas : MeasurableSet (levelSubregion A ϕ s))
    (hsub : levelSubregion A ϕ s ⊆ maximizerSet A ϕ R)
    (hvol : 0 < volume.real (levelSubregion A ϕ s)) :
    levelPPAI A (fun _ ↦ 1) ϕ ϕ s = R / (⨍ z in A, ϕ z) := by
  rw [levelPPAI_one]
  exact pai_eq_div_setAverage_of_subset_maximizerSet hmeas hsub hvol

/-- Under strict superlevel sets $B_s = [\phi > r(s)] \cap A$, if $|B^*| > 0$, $0 \le \phi \le R$
on $A$, and $R > 0$, then $r(1) = R$. -/
theorem levelThreshold_one_eq_of_maximizerSet_pos {A : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeasA : MeasurableSet A) (hϕ_meas : Measurable ϕ)
    (hvol_max : 0 < volume.real (maximizerSet A ϕ R)) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R) (hR : 0 < R) :
    levelThreshold A ϕ 1 = R := by
  rw [levelThreshold_def, sub_self, zero_mul]
  have hmeas_max : MeasurableSet (maximizerSet A ϕ R) :=
    (hϕ_meas (measurableSet_singleton R)).inter hmeasA
  have hset : {r : ℝ | 0 ≤ r ∧ ∫ z in superlevelSet ϕ r ∩ A, ϕ z = 0} = Set.Ici R := by
    ext r; refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hr ↦ ⟨hR.le.trans hr, ?_⟩⟩
    · by_contra hnot
      have hlt : r < R := lt_of_not_ge hnot
      have hsub : maximizerSet A ϕ R ⊆ superlevelSet ϕ r ∩ A :=
        fun z hz ↦ ⟨show r < ϕ z from hz.1.symm ▸ hlt, hz.2⟩
      have h_int_max : ∫ z in maximizerSet A ϕ R, ϕ z = R * volume.real (maximizerSet A ϕ R) := by
        rw [setIntegral_congr_fun hmeas_max fun _ hz ↦ hz.1, setIntegral_const, smul_eq_mul,
          mul_comm]
      have hm := (measurableSet_superlevelSet hϕ_meas r).inter hmeasA
      have hle := setIntegral_mono_set (hϕ_int.mono_set inter_subset_right)
        (ae_restrict_of_forall_mem hm fun _ hz ↦ hϕ_nonneg _ hz.2)
        (Eventually.of_forall fun _ hz ↦ hsub hz)
      exact ((mul_pos hR hvol_max).trans_le (h_int_max ▸ hle)).ne' hr
    · have hempty : superlevelSet ϕ r ∩ A = ∅ := by
        ext z; simp only [mem_inter_iff, mem_superlevelSet_iff, mem_empty_iff_false, iff_false,
          not_and]; exact fun hz hA ↦ (hϕ_le z hA).not_gt (lt_of_le_of_lt hr hz)
      rw [hempty, setIntegral_empty]
  rw [hset, csInf_Ici]

/-- Consequently $B_1(\phi) = [\phi > r(1)] \cap A = \emptyset$ whenever $|B^*| > 0$,
$0 \le \phi \le R$ on $A$, and $R > 0$. -/
theorem levelSubregion_one_eq_empty_of_maximizerSet_pos {A : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeasA : MeasurableSet A) (hϕ_meas : Measurable ϕ)
    (hvol_max : 0 < volume.real (maximizerSet A ϕ R)) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R) (hR : 0 < R) :
    levelSubregion A ϕ 1 = ∅ := by
  rw [levelSubregion_def,
    levelThreshold_one_eq_of_maximizerSet_pos hmeasA hϕ_meas hvol_max hϕ_int hϕ_nonneg hϕ_le hR]
  ext z; simp only [mem_inter_iff, mem_superlevelSet_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hz hA ↦ (hϕ_le z hA).not_gt hz

/-- Refutation of Section 2.2 Bullet 3 under strict superlevel sets: when $|B^*| > 0$,
$0 \le \phi \le R$ on $A$, $R > 0$, and $\fint_A \phi > 0$, we have
$p(1; \phi, \phi) = 0 \ne R / \fint_A \phi$. -/
theorem levelPPAI_one_self_ne_of_maximizerSet_pos {A : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeasA : MeasurableSet A) (hϕ_meas : Measurable ϕ)
    (hvol_max : 0 < volume.real (maximizerSet A ϕ R)) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R) (hR : 0 < R)
    (hA : 0 < ⨍ z in A, ϕ z) :
    levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 = 0 ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 ≠ R / (⨍ z in A, ϕ z) := by
  have hempty := levelSubregion_one_eq_empty_of_maximizerSet_pos
    hmeasA hϕ_meas hvol_max hϕ_int hϕ_nonneg hϕ_le hR
  have h0 : levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 = 0 := by
    simp [levelPPAI_one, pai_def, hitRate_def, hempty]
  exact ⟨h0, h0.symm ▸ (div_pos hR hA).ne⟩

/-- Sharp repair of Section 2.2 Bullet 3: using the non-strict superlevel set
$[\phi \ge r(1)] \cap A$ recovers $B^*$ and $\mathrm{PAI}_\phi([\phi \ge r(1)] \cap A) =
R / \fint_A \phi$. -/
theorem pai_nonstrictLevelSubregion_one_eq {A : Set α} {ϕ : α → ℝ} {R : ℝ}
    (hmeasA : MeasurableSet A) (hϕ_meas : Measurable ϕ)
    (hvol_max : 0 < volume.real (maximizerSet A ϕ R)) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R) (hR : 0 < R) :
    {z ∈ A | levelThreshold A ϕ 1 ≤ ϕ z} = maximizerSet A ϕ R ∧
      pai A ϕ {z ∈ A | levelThreshold A ϕ 1 ≤ ϕ z} = R / (⨍ z in A, ϕ z) := by
  have hr1 :=
    levelThreshold_one_eq_of_maximizerSet_pos hmeasA hϕ_meas hvol_max hϕ_int hϕ_nonneg hϕ_le hR
  have hset : {z ∈ A | levelThreshold A ϕ 1 ≤ ϕ z} = maximizerSet A ϕ R := by
    ext z; simp only [mem_ofPred_eq, mem_maximizerSet_iff, hr1]
    exact ⟨fun ⟨hzA, hzR⟩ ↦ ⟨le_antisymm (hϕ_le z hzA) hzR, hzA⟩,
      fun ⟨hzR, hzA⟩ ↦ ⟨hzA, hzR.ge⟩⟩
  have hmeas_max : MeasurableSet (maximizerSet A ϕ R) :=
    (hϕ_meas (measurableSet_singleton R)).inter hmeasA
  exact ⟨hset, hset ▸ pai_eq_div_setAverage_of_subset_maximizerSet hmeas_max Subset.rfl hvol_max⟩

/-- If $B_s(\phi) \subsetneq B_{s-\varepsilon}(\phi)$ with both $B_s(\phi)$ and the difference
$B_{s-\varepsilon}(\phi) \setminus B_s(\phi)$ having positive finite volume, then
$p(s - \varepsilon; \phi, \phi) < p(s; \phi, \phi)$. -/
theorem levelPPAI_self_lt_of_strict_subregion {A : Set α} {ϕ : α → ℝ} {s ε : ℝ}
    (hA : 0 < ⨍ z in A, ϕ z)
    (hsub : levelSubregion A ϕ s ⊆ levelSubregion A ϕ (s - ε))
    (hmeas_s : MeasurableSet (levelSubregion A ϕ s))
    (hvol_s : 0 < volume.real (levelSubregion A ϕ s))
    (hvol_diff : 0 < volume.real (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s))
    (hϕ : IntegrableOn ϕ (levelSubregion A ϕ (s - ε))) :
    levelPPAI A (fun _ ↦ 1) ϕ ϕ (s - ε) < levelPPAI A (fun _ ↦ 1) ϕ ϕ s := by
  let S₁ := levelSubregion A ϕ s
  let S₂ := levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s
  have hϕ₁ : IntegrableOn ϕ S₁ := hϕ.mono_set hsub
  have hϕ₂ : IntegrableOn ϕ S₂ := hϕ.mono_set sdiff_subset
  have h_gt : levelThreshold A ϕ s < ⨍ z in S₁, ϕ z :=
    lt_setAverage_of_forall_gt hvol_s hϕ₁ fun _ hz ↦ hz.1
  have h_le : (⨍ z in S₂, ϕ z) ≤ levelThreshold A ϕ s := by
    refine setAverage_le_of_forall_le hvol_diff hϕ₂ fun z hz ↦ ?_
    have hzA : z ∈ A := hz.1.2
    have hz_not : z ∉ levelSubregion A ϕ s := hz.2
    rw [mem_levelSubregion_iff, not_and_or] at hz_not
    rcases hz_not with hnot_lt | hnot_A
    · exact le_of_not_gt hnot_lt
    · exact False.elim (hnot_A hzA)
  have h_lt : (⨍ z in S₂, ϕ z) < ⨍ z in S₁, ϕ z := h_le.trans_lt h_gt
  have h_union : S₁ ∪ S₂ = levelSubregion A ϕ (s - ε) := union_sdiff_cancel hsub
  have h_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have h_avg_union :
      (⨍ z in levelSubregion A ϕ (s - ε), ϕ z) =
        (volume.real S₁ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₁, ϕ z) +
          (volume.real S₂ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₂, ϕ z) := by
    rw [← h_union, union_comm]
    have := average_union h_disj.symm.aedisjoint hmeas_s.nullMeasurableSet
      (volume_ne_top_of_volume_real_pos hvol_diff) (volume_ne_top_of_volume_real_pos hvol_s)
      hϕ₂ hϕ₁
    simpa [smul_eq_mul, add_comm] using this
  have h_sum_pos : 0 < volume.real S₁ + volume.real S₂ := add_pos hvol_s hvol_diff
  have h_union_lt : (⨍ z in levelSubregion A ϕ (s - ε), ϕ z) < ⨍ z in S₁, ϕ z := by
    rw [h_avg_union]
    calc
      (volume.real S₁ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₁, ϕ z) +
          (volume.real S₂ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₂, ϕ z)
        < (volume.real S₁ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₁, ϕ z) +
          (volume.real S₂ / (volume.real S₁ + volume.real S₂)) * (⨍ z in S₁, ϕ z) := by
        gcongr
      _ = ((volume.real S₁ + volume.real S₂) / (volume.real S₁ + volume.real S₂)) *
          (⨍ z in S₁, ϕ z) := by ring
      _ = ⨍ z in S₁, ϕ z := by rw [div_self h_sum_pos.ne', one_mul]
  rw [levelPPAI_one, levelPPAI_one, pai_eq_setAverage_div, pai_eq_setAverage_div]
  exact div_lt_div_of_pos_right h_union_lt hA

/-- If $A = [\phi > 0]$, then the level-$0$ threshold satisfies $r(0) = 0$. -/
theorem levelThreshold_zero_of_eq_superlevelSet {A : Set α} {ϕ : α → ℝ}
    (hA : A = superlevelSet ϕ 0) :
    levelThreshold A ϕ 0 = 0 := by
  rw [levelThreshold_def]
  refine IsLeast.csInf_eq ⟨⟨le_rfl, ?_⟩, fun _ hr ↦ hr.1⟩
  rw [← hA, inter_self, sub_zero, one_mul]

/-- If $A = [\phi > 0]$, then the level-$0$ subregion satisfies $B_0(\phi) = A$. -/
theorem levelSubregion_zero_of_eq_superlevelSet {A : Set α} {ϕ : α → ℝ}
    (hA : A = superlevelSet ϕ 0) :
    levelSubregion A ϕ 0 = A := by
  rw [levelSubregion_def, levelThreshold_zero_of_eq_superlevelSet hA, ← hA, inter_self]

/-- If $A = [\phi > 0]$ has positive finite volume and nonzero total mass, then
$p(0; \phi, \phi) = 1$ when $\lambda = 1$. -/
theorem levelPPAI_zero_self_eq_one {A : Set α} {ϕ : α → ℝ}
    (hA : A = superlevelSet ϕ 0) (hvol : 0 < volume.real A) (hint : ∫ z in A, ϕ z ≠ 0) :
    levelPPAI A (fun _ ↦ 1) ϕ ϕ 0 = 1 := by
  rw [levelPPAI_one, levelSubregion_zero_of_eq_superlevelSet hA, pai_self hvol hint]

/-- The discrete average prediction accuracy index
$P_N(\psi, \phi) = \frac{1}{N} \sum_{i=1}^N p(i / N; \psi, \phi)$. -/
noncomputable def discreteAvgPPAI (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, levelPPAI A lam ψ ϕ ((i : ℝ) / (N : ℝ))

theorem discreteAvgPPAI_def (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) (N : ℕ) :
    discreteAvgPPAI A lam ψ ϕ N =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, levelPPAI A lam ψ ϕ ((i : ℝ) / (N : ℝ)) := by
  rfl

/-- The continuous average prediction accuracy index
$P(\psi, \phi) = \int_{[0, 1]} p(s; \psi, \phi) \, ds$. -/
noncomputable def avgLevelPPAI (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, levelPPAI A lam ψ ϕ s

theorem avgLevelPPAI_def (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) :
    avgLevelPPAI A lam ψ ϕ = ∫ s in Set.Icc (0 : ℝ) 1, levelPPAI A lam ψ ϕ s := by
  rfl

/-- Equivalence between the set integral over $[0, 1]$ and the interval integral
$\int_0^1 p(s; \psi, \phi) \, ds$. -/
theorem avgLevelPPAI_eq_intervalIntegral (A : Set α) (lam : Set α → ℝ) (ψ ϕ : α → ℝ) :
    avgLevelPPAI A lam ψ ϕ = ∫ s in (0 : ℝ)..1, levelPPAI A lam ψ ϕ s := by
  rw [avgLevelPPAI_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ### Average PAI and kernels -/

/-- The layered density kernel
$K_\psi(y) = \int_{[0, 1]} \frac{\lambda(B_s(\psi))}{|B_s(\psi)|} \mathbf{1}_{B_s(\psi)}(y) \, ds$.
-/
noncomputable def densityKernel (A : Set α) (lam : Set α → ℝ) (ψ : α → ℝ) (y : α) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1,
    (levelSubregion A ψ s).indicator
      (fun _ ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) y

theorem densityKernel_def (A : Set α) (lam : Set α → ℝ) (ψ : α → ℝ) (y : α) :
    densityKernel A lam ψ y =
      ∫ s in Set.Icc (0 : ℝ) 1,
        (levelSubregion A ψ s).indicator
          (fun _ ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) y := by
  rfl

/-- Equivalence between the set integral over $[0, 1]$ and the interval integral for $K_\psi(y)$. -/
theorem densityKernel_eq_intervalIntegral (A : Set α) (lam : Set α → ℝ) (ψ : α → ℝ) (y : α) :
    densityKernel A lam ψ y =
      ∫ s in (0 : ℝ)..1,
        (levelSubregion A ψ s).indicator
          (fun _ ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) y := by
  rw [densityKernel_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Fubini inner-product representation of the average prediction accuracy index:
$P(\psi, \phi) = (\fint_A \phi)^{-1} \int \phi(y) K_\psi(y) \, dy$. -/
theorem avgLevelPPAI_eq_integral_densityKernel [SigmaFinite (volume : Measure α)]
    {A : Set α} {lam : Set α → ℝ} {ψ ϕ : α → ℝ}
    (hmeas : ∀ s ∈ Set.Icc (0 : ℝ) 1, MeasurableSet (levelSubregion A ψ s))
    (hint : Integrable
      (fun p : ℝ × α ↦ ϕ p.2 *
        (levelSubregion A ψ p.1).indicator
          (fun _ ↦ lam (levelSubregion A ψ p.1) / volume.real (levelSubregion A ψ p.1)) p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure α))) :
    avgLevelPPAI A lam ψ ϕ = (⨍ z in A, ϕ z)⁻¹ * ∫ y, ϕ y * densityKernel A lam ψ y := by
  rw [avgLevelPPAI_def]
  have h_congr :
      (∫ s in Set.Icc (0 : ℝ) 1, levelPPAI A lam ψ ϕ s) =
      ∫ s in Set.Icc (0 : ℝ) 1,
        (⨍ z in A, ϕ z)⁻¹ *
          ∫ y, ϕ y * (levelSubregion A ψ s).indicator
            (fun _ ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) y := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have h_ind :
        (fun y ↦ ϕ y * (levelSubregion A ψ s).indicator
          (fun _ ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) y) =
        (levelSubregion A ψ s).indicator
          (fun y ↦ (lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)) * ϕ y) := by
      ext y
      by_cases hy : y ∈ levelSubregion A ψ s <;> simp [hy, mul_comm]
    rw [h_ind, integral_indicator (hmeas s hs), integral_const_mul,
      levelPPAI_eq_mul_setAverage_div, MeasureTheory.setAverage_eq (volume : Measure α) ϕ
        (levelSubregion A ψ s), smul_eq_mul]
    ring
  rw [h_congr, integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [integral_const_mul, ← densityKernel_def]

/-- When a level-set inversion function $t(y) \in [0, 1]$ satisfies
$y \in B_s(\psi) \iff s \le t(y)$ for all $s \in [0, 1]$, the density kernel reduces to
$K_\psi(y) = \int_{[0, t(y)]} \frac{\lambda(B_s(\psi))}{|B_s(\psi)|} \, ds$. -/
theorem densityKernel_eq_setIntegral_Icc {A : Set α} {lam : Set α → ℝ} {ψ : α → ℝ}
    {t : α → ℝ} {y : α} (ht : t y ∈ Set.Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, y ∈ levelSubregion A ψ s ↔ s ≤ t y) :
    densityKernel A lam ψ y =
      ∫ s in Set.Icc 0 (t y),
        lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s) := by
  let g : ℝ → ℝ := fun s ↦ lam (levelSubregion A ψ s) / volume.real (levelSubregion A ψ s)
  have h_congr :
      (∫ s in Set.Icc (0 : ℝ) 1, (levelSubregion A ψ s).indicator (fun _ ↦ g s) y) =
      ∫ s in Set.Icc (0 : ℝ) 1, (Set.Iic (t y)).indicator g s := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    by_cases hsy : s ≤ t y
    · have hy : y ∈ levelSubregion A ψ s := (hmem s hs).mpr hsy
      simp [hy, hsy]
    · have hy : y ∉ levelSubregion A ψ s := fun h ↦ hsy ((hmem s hs).mp h)
      simp [hy, hsy]
  rw [densityKernel_def]
  change (∫ s in Set.Icc (0 : ℝ) 1, (levelSubregion A ψ s).indicator (fun _ ↦ g s) y) =
    ∫ s in Set.Icc 0 (t y), g s
  rw [h_congr, setIntegral_indicator measurableSet_Iic]
  have h_inter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (t y) = Set.Icc 0 (t y) := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hty⟩ ↦ ⟨h0, hty⟩, fun ⟨h0, hty⟩ ↦ ⟨⟨h0, hty.trans ht.2⟩, hty⟩⟩
  rw [h_inter]

end MeasureSpace

/-! ### Example 1: explicit one-dimensional density and singular kernel -/

/-- The one-dimensional model density $\psi_p(x) = \frac{1}{2} p (1 - |x|)^{p-1}$ on $[-1, 1)$
(and $0$ outside $[-1, 1)$). -/
noncomputable def example1Density (p : ℝ) (x : ℝ) : ℝ :=
  if x < -1 then 0 else if x < 1 then (1 / 2) * p * (1 - |x|) ^ (p - 1) else 0

theorem example1Density_def (p : ℝ) (x : ℝ) :
    example1Density p x =
      if x < -1 then 0 else if x < 1 then (1 / 2) * p * (1 - |x|) ^ (p - 1) else 0 := by
  rfl

theorem example1Density_of_lt_neg_one {p x : ℝ} (hx : x < -1) :
    example1Density p x = 0 := by
  simp [example1Density, hx]

theorem example1Density_of_mem_Ico {p x : ℝ} (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    example1Density p x = (1 / 2) * p * (1 - |x|) ^ (p - 1) := by
  have h1 : ¬ x < -1 := not_lt.mpr hx.1
  simp [example1Density, h1, hx.2]

theorem example1Density_of_one_le {p x : ℝ} (hx : 1 ≤ x) :
    example1Density p x = 0 := by
  have h1 : ¬ x < -1 := by linarith
  have h2 : ¬ x < 1 := not_lt.mpr hx
  simp [example1Density, h1, h2]

/-- For $p > 0$, the density $\psi_p$ is nonnegative everywhere on $\mathbb{R}$. -/
theorem example1Density_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ example1Density p x := by
  rw [example1Density_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have h_abs : |x| ≤ 1 := abs_le.mpr ⟨not_lt.mp h1, h2.le⟩
    have h_sub : 0 ≤ 1 - |x| := sub_nonneg.mpr h_abs
    positivity
  · exact le_rfl

/-- At $x = 0$, the density $\psi_p(0)$ takes the value $p / 2$. -/
@[simp]
theorem example1Density_zero (p : ℝ) :
    example1Density p 0 = p / 2 := by
  rw [example1Density_of_mem_Ico ⟨by norm_num, by norm_num⟩]
  simp [Real.one_rpow]
  ring

/-- For $p \ge 1$, $\psi_p(x) \le p / 2 = \psi_p(0)$ for all $x \in \mathbb{R}$. -/
theorem example1Density_le_half_mul {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    example1Density p x ≤ p / 2 := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  rw [example1Density_def]
  split_ifs with h1 h2
  · positivity
  · have h_abs : |x| ≤ 1 := abs_le.mpr ⟨not_lt.mp h1, h2.le⟩
    have h_sub0 : 0 ≤ 1 - |x| := sub_nonneg.mpr h_abs
    have h_sub1 : 1 - |x| ≤ 1 := sub_le_self 1 (abs_nonneg x)
    have h_rpow : (1 - |x|) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one h_sub0 h_sub1 (sub_nonneg.mpr hp)
    calc
      (1 / 2) * p * (1 - |x|) ^ (p - 1) ≤ (1 / 2) * p * 1 := by gcongr
      _ = p / 2 := by ring
  · positivity

private theorem ae_ne_real (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  rw [ae_iff]
  have h_eq : {x : ℝ | ¬ x ≠ c} = {c} := by
    ext x
    simp
  rw [h_eq, Real.volume_singleton]

private theorem integral_example1Density_subinterval {p δ : ℝ} (hp : 0 < p)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ x in Set.Ioo (-1 + δ) (1 - δ), example1Density p x = 1 - δ ^ p := by
  have h_le : -1 + δ ≤ 1 - δ := by linarith
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h_le]
  have h01 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h10 : -1 + δ ≤ 0 := by linarith
  have h_right :
      ∫ x in (0 : ℝ)..(1 - δ), example1Density p x = (1 / 2) * (1 - δ ^ p) := by
    have h_congr :
        ∫ x in (0 : ℝ)..(1 - δ), example1Density p x =
        ∫ x in (0 : ℝ)..(1 - δ), (1 / 2) * p * (1 - x) ^ (p - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le h01]
      filter_upwards [ae_ne_real (1 - δ)] with x hx_ne hx_mem
      have hx_lt : x < 1 - δ := lt_of_le_of_ne hx_mem.2 hx_ne
      rw [example1Density_of_mem_Ico ⟨by linarith [hx_mem.1], by linarith⟩,
        abs_of_pos hx_mem.1]
    rw [h_congr, intervalIntegral.integral_const_mul]
    have h_sub :=
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (p - 1)) 1 (a := 0) (b := 1 - δ)
    simp only [sub_sub_cancel, sub_zero] at h_sub
    rw [h_sub, intervalIntegral.integral_symm,
      integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    have hp_ne : p ≠ 0 := hp.ne'
    simp only [sub_add_cancel, Real.one_rpow]
    field_simp
    ring
  have h_left :
      ∫ x in (-1 + δ)..(0 : ℝ), example1Density p x = (1 / 2) * (1 - δ ^ p) := by
    have h_congr :
        ∫ x in (-1 + δ)..(0 : ℝ), example1Density p x =
        ∫ x in (-1 + δ)..(0 : ℝ), (1 / 2) * p * (x + 1) ^ (p - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le h10]
      filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
      have hx_lt : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
      rw [example1Density_of_mem_Ico ⟨by linarith [hx_mem.1], by linarith⟩,
        abs_of_neg hx_lt]
      ring_nf
    rw [h_congr, intervalIntegral.integral_const_mul]
    have h_add :=
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (p - 1)) 1 (a := -1 + δ) (b := 0)
    have h_end1 : -1 + δ + 1 = δ := by ring
    have h_end2 : (0 : ℝ) + 1 = 1 := by ring
    rw [h_end1, h_end2] at h_add
    rw [h_add, integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    have hp_ne : p ≠ 0 := hp.ne'
    simp only [sub_add_cancel, Real.one_rpow]
    field_simp
  have h_int_left : IntervalIntegrable (example1Density p) volume (-1 + δ) 0 := by
    have h_rpow : IntervalIntegrable (fun x : ℝ ↦ (x + 1) ^ (p - 1)) volume (-1 + δ) 0 :=
      (IntervalIntegrable.comp_add_right_iff (f := fun u : ℝ ↦ u ^ (p - 1)) (c := 1)).mpr
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1))
    have h_base : IntervalIntegrable (fun x : ℝ ↦ (1 / 2) * p * (x + 1) ^ (p - 1))
        volume (-1 + δ) 0 := h_rpow.const_mul ((1 / 2) * p)
    refine h_base.congr_ae ?_
    rw [uIoc_of_le h10]
    have h_ae : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (-1 + δ) 0), x ≠ 0 :=
      ae_restrict_of_ae (ae_ne_real 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae] with x hx_mem hx_ne
    have hx_lt : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    rw [example1Density_of_mem_Ico ⟨by linarith [hx_mem.1], by linarith⟩, abs_of_neg hx_lt]
    ring_nf
  have h_int_right : IntervalIntegrable (example1Density p) volume 0 (1 - δ) := by
    have h_rpow₀ : IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 1)) volume (1 - 0) (1 - (1 - δ)) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
    have h_rpow : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (p - 1)) volume 0 (1 - δ) := by
      simpa only [sub_sub_cancel] using h_rpow₀.comp_sub_left 1
    have h_base : IntervalIntegrable (fun x : ℝ ↦ (1 / 2) * p * (1 - x) ^ (p - 1))
        volume 0 (1 - δ) := h_rpow.const_mul ((1 / 2) * p)
    refine h_base.congr_ae ?_
    rw [uIoc_of_le h01]
    have h_ae : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 (1 - δ)), x ≠ 1 - δ :=
      ae_restrict_of_ae (ae_ne_real (1 - δ))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae] with x hx_mem hx_ne
    have hx_lt : x < 1 - δ := lt_of_le_of_ne hx_mem.2 hx_ne
    rw [example1Density_of_mem_Ico ⟨by linarith [hx_mem.1], by linarith⟩, abs_of_pos hx_mem.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals h_int_left h_int_right, h_left, h_right]
  ring

/-- For $p > 0$, the density $\psi_p$ integrates to $1$ on $[-1, 1]$. -/
theorem integral_example1Density_Icc {p : ℝ} (hp : 0 < p) :
    ∫ x in Set.Icc (-1 : ℝ) 1, example1Density p x = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  simpa [Real.zero_rpow hp.ne'] using
    integral_example1Density_subinterval hp (le_refl (0 : ℝ)) zero_le_one

/-- For $p > 0$, the density $\psi_p$ integrates to $1$ over $\mathbb{R}$. -/
theorem integral_example1Density {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, example1Density p x = 1 := by
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (-1 : ℝ) 1)]
  · exact integral_example1Density_Icc hp
  · intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · exact example1Density_of_lt_neg_one hlt
    · exact example1Density_of_one_le hgt.le

/-- For $p > 1$ and $r \in [0, p / 2]$, the superlevel set $[\psi_p > r]$ is the open interval
$\left(-1 + (2r/p)^{1/(p-1)}, 1 - (2r/p)^{1/(p-1)}\right)$. -/
theorem superlevelSet_example1Density {p r : ℝ} (hp : 1 < p) (hr : r ∈ Set.Icc 0 (p / 2)) :
    superlevelSet (example1Density p) r =
      Set.Ioo (-1 + (2 * r / p) ^ (1 / (p - 1))) (1 - (2 * r / p) ^ (1 / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let δ := (2 * r / p) ^ (1 / (p - 1))
  have h2r_nonneg : 0 ≤ 2 * r / p := by
    have := hr.1
    positivity
  have h2r_le_one : 2 * r / p ≤ 1 := by
    rw [div_le_iff₀ hp0]
    linarith [hr.2]
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg h2r_nonneg _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one h2r_nonneg h2r_le_one (by positivity)
  ext x
  rw [mem_superlevelSet_iff, mem_Ioo]
  constructor
  · intro hrx
    have hx_ge : -1 ≤ x := by
      by_contra! hlt
      rw [example1Density_of_lt_neg_one hlt] at hrx
      linarith [hr.1]
    have hx_lt : x < 1 := by
      by_contra! hge
      rw [example1Density_of_one_le hge] at hrx
      linarith [hr.1]
    rw [example1Density_of_mem_Ico ⟨hx_ge, hx_lt⟩] at hrx
    have h_ineq : 2 * r / p < (1 - |x|) ^ (p - 1) := by
      rw [div_lt_iff₀ hp0]
      linarith
    have h_sub_nonneg : 0 ≤ 1 - |x| := sub_nonneg.mpr (abs_le.mpr ⟨hx_ge, hx_lt.le⟩)
    have h_δ_lt : δ < 1 - |x| := by
      calc
        δ = (2 * r / p) ^ (1 / (p - 1)) := rfl
        _ < ((1 - |x|) ^ (p - 1)) ^ (1 / (p - 1)) :=
          Real.rpow_lt_rpow h2r_nonneg h_ineq (one_div_pos.mpr hp1)
        _ = 1 - |x| := by
          rw [← Real.rpow_mul h_sub_nonneg, mul_one_div_cancel hp1.ne', Real.rpow_one]
    have h_abs : |x| < 1 - δ := by linarith
    rw [abs_lt] at h_abs
    exact ⟨by linarith [h_abs.1], h_abs.2⟩
  · rintro ⟨h_left, h_right⟩
    have h_abs : |x| < 1 - δ := abs_lt.mpr ⟨by linarith, h_right⟩
    have hx_ge : -1 ≤ x := by linarith
    have hx_lt : x < 1 := by linarith
    rw [example1Density_of_mem_Ico ⟨hx_ge, hx_lt⟩]
    have h_δ_lt : δ < 1 - |x| := by linarith
    have h_ineq : 2 * r / p < (1 - |x|) ^ (p - 1) := by
      calc
        2 * r / p = δ ^ (p - 1) := by
          dsimp [δ]
          rw [← Real.rpow_mul h2r_nonneg, one_div_mul_cancel hp1.ne', Real.rpow_one]
        _ < (1 - |x|) ^ (p - 1) := Real.rpow_lt_rpow hδ0 h_δ_lt hp1
    rw [div_lt_iff₀ hp0] at h_ineq
    linarith

/-- For $p > 1$ and $r \in [0, p / 2]$, the mass of the superlevel set $[\psi_p > r]$ is
$\int_{[\psi_p > r]} \psi_p = 1 - (2r / p)^{p / (p - 1)}$. -/
theorem integral_superlevelSet_example1Density {p r : ℝ} (hp : 1 < p)
    (hr : r ∈ Set.Icc 0 (p / 2)) :
    ∫ x in superlevelSet (example1Density p) r, example1Density p x =
      1 - (2 * r / p) ^ (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2r_nonneg : 0 ≤ 2 * r / p := by
    have := hr.1
    positivity
  have h2r_le_one : 2 * r / p ≤ 1 := by
    rw [div_le_iff₀ hp0]
    linarith [hr.2]
  let δ := (2 * r / p) ^ (1 / (p - 1))
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg h2r_nonneg _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one h2r_nonneg h2r_le_one (by positivity)
  rw [superlevelSet_example1Density hp hr, integral_example1Density_subinterval hp0 hδ0 hδ1]
  congr 1
  dsimp [δ]
  rw [← Real.rpow_mul h2r_nonneg, one_div_mul_eq_div]

/-- The explicit threshold function $r_p(s) = \frac{1}{2} p s^{(p-1)/p}$ for Example 1. -/
noncomputable def example1Threshold (p s : ℝ) : ℝ :=
  (1 / 2) * p * s ^ ((p - 1) / p)

theorem example1Threshold_def (p s : ℝ) :
    example1Threshold p s = (1 / 2) * p * s ^ ((p - 1) / p) := by
  rfl

/-- For $p > 1$ and $s \in [0, 1]$, the level-$s$ hot spot region
$[\psi_p > r_p(s)] \cap [-1, 1]$ equals the open interval $(-1 + s^{1/p}, 1 - s^{1/p})$. -/
theorem superlevelSet_example1Threshold_inter_Icc {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    superlevelSet (example1Density p) (example1Threshold p s) ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Ioo (-1 + s ^ (1 / p)) (1 - s ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h_exp_nonneg : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
  have hr_mem : example1Threshold p s ∈ Set.Icc 0 (p / 2) := by
    rw [example1Threshold_def]
    refine ⟨by have := hs.1; positivity, ?_⟩
    have h_le : s ^ ((p - 1) / p) ≤ 1 := Real.rpow_le_one hs.1 hs.2 h_exp_nonneg
    calc
      (1 / 2) * p * s ^ ((p - 1) / p) ≤ (1 / 2) * p * 1 := by gcongr
      _ = p / 2 := by ring
  rw [superlevelSet_example1Density hp hr_mem]
  have h_simp : (2 * example1Threshold p s / p) ^ (1 / (p - 1)) = s ^ (1 / p) := by
    have h_inner : 2 * example1Threshold p s / p = s ^ ((p - 1) / p) := by
      rw [example1Threshold_def]
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp
    rw [h_inner, ← Real.rpow_mul hs.1]
    congr 1
    have hp1_ne : p - 1 ≠ 0 := hp1.ne'
    field_simp
  rw [h_simp]
  have hs_nonneg : 0 ≤ s ^ (1 / p) := Real.rpow_nonneg hs.1 _
  refine inter_eq_self_of_subset_left ?_
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For $p > 1$ and $s \in [0, 1]$, the Lebesgue measure of the level-$s$ hot spot region
$[\psi_p > r_p(s)] \cap [-1, 1]$ is $2(1 - s^{1/p})$. -/
theorem volume_real_superlevelSet_example1Threshold {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    volume.real
      (superlevelSet (example1Density p) (example1Threshold p s) ∩ Set.Icc (-1 : ℝ) 1) =
      2 * (1 - s ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [superlevelSet_example1Threshold_inter_Icc hp hs, Real.volume_real_Ioo]
  have hs_le : s ^ (1 / p) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by positivity)
  rw [max_eq_left (by linarith)]
  ring

/-- The definite integral $\int_0^{(1-y)^p} \frac{1}{2(1 - s^{1/p})} \, ds$ representing the
density kernel $K_{\psi_p}(y)$ for $y \in (0, 1]$ and $\lambda = 1$ in Example 1. -/
noncomputable def example1KernelIntegral (p y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(1 - y) ^ p, 1 / (2 * (1 - s ^ (1 / p)))

theorem example1KernelIntegral_def (p y : ℝ) :
    example1KernelIntegral p y = ∫ s in (0 : ℝ)..(1 - y) ^ p, 1 / (2 * (1 - s ^ (1 / p))) := by
  rfl

/-- The exact closed-form evaluation of `example1KernelIntegral` for integer $p \ge 1$ and
$y \in (0, 1]$:
$\frac{1}{2} p \left( -\log y + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell} \frac{(-1)^\ell}{\ell}
  (1 - y^\ell) \right)$. -/
noncomputable def example1KernelFormula (p : ℕ) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p : ℝ) *
    (-Real.log y +
      ∑ l ∈ Finset.Icc 1 (p - 1),
        (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * (1 - y ^ l))

theorem example1KernelFormula_def (p : ℕ) (y : ℝ) :
    example1KernelFormula p y =
      (1 / 2 : ℝ) * (p : ℝ) *
        (-Real.log y +
          ∑ l ∈ Finset.Icc 1 (p - 1),
            (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * (1 - y ^ l)) := by
  rfl

/-- The literal printed right-hand side of Equation (11) in the source
paper, which writes $y^\ell$ in place of $1 - y^\ell$. -/
noncomputable def example1KernelPrintedRHS (p : ℕ) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p : ℝ) *
    (-Real.log y +
      ∑ l ∈ Finset.Icc 1 (p - 1),
        (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * y ^ l)

theorem example1KernelPrintedRHS_def (p : ℕ) (y : ℝ) :
    example1KernelPrintedRHS p y =
      (1 / 2 : ℝ) * (p : ℝ) *
        (-Real.log y +
          ∑ l ∈ Finset.Icc 1 (p - 1),
            (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * y ^ l) := by
  rfl

@[simp]
theorem example1KernelFormula_one_right (p : ℕ) :
    example1KernelFormula p 1 = 0 := by
  simp [example1KernelFormula]

private theorem hasDerivAt_example1KernelFormula (p : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (example1KernelFormula p) (-(p : ℝ) * (1 - v) ^ (p - 1) / (2 * v)) v := by
  have h_log : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-v⁻¹) v :=
    (Real.hasDerivAt_log hv.ne').neg
  have h_sum :
      HasDerivAt
        (fun x : ℝ ↦ ∑ l ∈ Finset.Icc 1 (p - 1),
          (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * (1 - x ^ l))
        (∑ l ∈ Finset.Icc 1 (p - 1),
          -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1)) v := by
    refine HasDerivAt.fun_sum fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_pow : HasDerivAt (fun x : ℝ ↦ 1 - x ^ l) (-(l : ℝ) * v ^ (l - 1)) v := by
      simpa using (hasDerivAt_pow l v).const_sub (1 : ℝ)
    convert HasDerivAt.const_mul
      ((Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ))) h_pow using 1
    field_simp
  have h_add :
      HasDerivAt
        (fun x : ℝ ↦ -Real.log x + ∑ l ∈ Finset.Icc 1 (p - 1),
          (Nat.choose (p - 1) l : ℝ) * ((-1 : ℝ) ^ l / (l : ℝ)) * (1 - x ^ l))
        (-v⁻¹ + ∑ l ∈ Finset.Icc 1 (p - 1),
          -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1)) v :=
    h_log.add h_sum
  have h_comb : HasDerivAt (example1KernelFormula p)
      ((1 / 2 : ℝ) * (p : ℝ) *
        (-v⁻¹ + ∑ l ∈ Finset.Icc 1 (p - 1),
          -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1))) v :=
    HasDerivAt.const_mul ((1 / 2 : ℝ) * (p : ℝ)) h_add
  refine h_comb.congr_deriv ?_
  have h_binom : (1 - v) ^ (p - 1) =
      1 + ∑ l ∈ Finset.Icc 1 (p - 1), (Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ l := by
    have h_exp := add_pow (-v) 1 (p - 1)
    have h_sub : -v + 1 = 1 - v := by ring
    rw [h_sub] at h_exp
    rw [h_exp, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (p - 1))]
    simp only [Nat.choose_zero_right, pow_zero, one_pow, mul_one, Nat.cast_one]
    congr 1
    have h_Ico : Finset.Ico 1 (p - 1 + 1) = Finset.Icc 1 (p - 1) := rfl
    rw [h_Ico]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_eq_neg_one_mul v, mul_pow]
    ring
  have hv_ne : v ≠ 0 := hv.ne'
  have h_v_mul :
      v * (∑ l ∈ Finset.Icc 1 (p - 1),
        -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1)) =
      -∑ l ∈ Finset.Icc 1 (p - 1), (Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ l := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hl0 : l ≠ 0 := by omega
    have h_vpow : v * v ^ (l - 1) = v ^ l := mul_pow_sub_one hl0 v
    calc
      v * (-(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1))
        = -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * (v * v ^ (l - 1)) := by ring
      _ = -((Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ l) := by rw [h_vpow]; ring
  apply mul_right_cancel₀ hv_ne
  calc
    (1 / 2 : ℝ) * (p : ℝ) *
        (-v⁻¹ + ∑ l ∈ Finset.Icc 1 (p - 1),
          -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1)) * v
      = (1 / 2 : ℝ) * (p : ℝ) *
          (-(v * v⁻¹) + v * ∑ l ∈ Finset.Icc 1 (p - 1),
            -(Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ (l - 1)) := by ring
    _ = -(p : ℝ) * (1 + ∑ l ∈ Finset.Icc 1 (p - 1),
          (Nat.choose (p - 1) l : ℝ) * (-1 : ℝ) ^ l * v ^ l) / 2 := by
        rw [mul_inv_cancel₀ hv_ne, h_v_mul]
        ring
    _ = -(p : ℝ) * (1 - v) ^ (p - 1) / (2 * v) * v := by
        rw [← h_binom]
        field_simp

/-- For every integer $p \ge 1$ and $y \in (0, 1]$, the kernel integral
$\int_0^{(1-y)^p} \frac{1}{2(1 - s^{1/p})} \, ds$ equals `example1KernelFormula p y`. -/
theorem example1KernelIntegral_eq_example1KernelFormula {p : ℕ} (hp : 1 ≤ p)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    example1KernelIntegral (p : ℝ) y = example1KernelFormula p y := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne_zero : p ≠ 0 := by omega
  let f : ℝ → ℝ := fun v ↦ (1 - v) ^ p
  let f' : ℝ → ℝ := fun v ↦ -(p : ℝ) * (1 - v) ^ (p - 1)
  let g : ℝ → ℝ := fun s ↦ 1 / (2 * (1 - s ^ (1 / (p : ℝ))))
  have hf_deriv : ∀ v : ℝ, HasDerivAt f (f' v) v := by
    intro v
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
    refine (h1.pow p).congr_deriv ?_
    dsimp [f']
    ring
  have hf_cont : ContinuousOn f (Set.uIcc 1 y) :=
    ((continuous_const.sub continuous_id).pow p).continuousOn
  have hf'_nonpos : ∀ v ∈ Ioo (min 1 y) (max 1 y), f' v ≤ 0 := by
    intro v hv
    rw [min_eq_right hy.2, max_eq_left hy.2] at hv
    dsimp [f']
    have h_sub : 0 ≤ 1 - v := by linarith [hv.2]
    have h_nonneg : 0 ≤ (p : ℝ) * (1 - v) ^ (p - 1) := by positivity
    linarith
  have h_subst :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 1) (b := y)
      (g := g) hf_cont (fun v _ ↦ hf_deriv v) hf'_nonpos
  have hf1 : f 1 = 0 := by
    dsimp [f]
    rw [sub_self, zero_pow hp_ne_zero]
  have hfy : f y = (1 - y) ^ (p : ℝ) := by
    dsimp [f]
    rw [Real.rpow_natCast]
  rw [example1KernelIntegral_def]
  change (∫ s in (0 : ℝ)..(1 - y) ^ (p : ℝ), g s) = example1KernelFormula p y
  rw [← hf1, ← hfy, ← h_subst]
  have h_congr :
      (∫ v in (1 : ℝ)..y, (g ∘ f) v * f' v) =
      ∫ v in (1 : ℝ)..y, -(p : ℝ) * (1 - v) ^ (p - 1) / (2 * v) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_ge hy.2] at hv
    have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    have h_rpow : ((1 - v) ^ p) ^ (1 / (p : ℝ)) = 1 - v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1v, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    dsimp [g, f, f']
    rw [h_rpow, sub_sub_cancel]
    ring
  rw [h_congr]
  have h_ftc :
      (∫ v in (1 : ℝ)..y, -(p : ℝ) * (1 - v) ^ (p - 1) / (2 * v)) =
      example1KernelFormula p y - example1KernelFormula p 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv ↦ ?_) ?_
    · rw [uIcc_of_ge hy.2] at hv
      exact hasDerivAt_example1KernelFormula p (hy.1.trans_le hv.1)
    · refine (ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id) ?_).intervalIntegrable
      · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow (p - 1))
      · intro v hv
        rw [uIcc_of_ge hy.2] at hv
        have hv_pos : 0 < v := hy.1.trans_le hv.1
        exact mul_ne_zero two_ne_zero hv_pos.ne'
  rw [h_ftc, example1KernelFormula_one_right, sub_zero]

/-- Counterexample to the literal printed right-hand side of Equation (11) at $p = 2$, $y = 1$:
the kernel integral is $0$, whereas the printed formula evaluates to $-1 \ne 0$. -/
theorem example1KernelIntegral_ne_example1KernelPrintedRHS_at_one :
    example1KernelIntegral 2 1 = 0 ∧
      example1KernelPrintedRHS 2 1 = -1 ∧
      example1KernelIntegral 2 1 ≠ example1KernelPrintedRHS 2 1 := by
  have h1 : example1KernelIntegral 2 1 = 0 := by
    have h1' :=
      example1KernelIntegral_eq_example1KernelFormula (p := 2) (by decide) ⟨zero_lt_one, le_rfl⟩
    rw [example1KernelFormula_one_right] at h1'
    simpa using h1'
  have h2 : example1KernelPrintedRHS 2 1 = -1 := by
    rw [example1KernelPrintedRHS_def]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Counterexample to the literal printed right-hand side of Equation (11) at $p = 3$ (illustrated
in Figure 1 of the source paper), $y = 1$: the kernel integral is $0$, whereas the printed formula
evaluates to $-9 / 4 \ne 0$. -/
theorem example1KernelIntegral_ne_example1KernelPrintedRHS_three_at_one :
    example1KernelIntegral 3 1 = 0 ∧
      example1KernelPrintedRHS 3 1 = -9 / 4 ∧
      example1KernelIntegral 3 1 ≠ example1KernelPrintedRHS 3 1 := by
  have h1 : example1KernelIntegral 3 1 = 0 := by
    have h1' :=
      example1KernelIntegral_eq_example1KernelFormula (p := 3) (by decide) ⟨zero_lt_one, le_rfl⟩
    rw [example1KernelFormula_one_right] at h1'
    simpa using h1'
  have h2 : example1KernelPrintedRHS 3 1 = -9 / 4 := by
    rw [example1KernelPrintedRHS_def]
    have h_Icc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := rfl
    rw [h_Icc, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Papers.arxiv_2111_08146
