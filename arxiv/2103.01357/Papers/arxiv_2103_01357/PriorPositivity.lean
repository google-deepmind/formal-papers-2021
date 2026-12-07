module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Tang, Claudia Kirch, Jeong Eun Lee,
   Renate Meyer, "Posterior consistency for the spectral density of non-Gaussian stationary time
   series", arXiv:2103.01357, https://arxiv.org/abs/2103.01357. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.DirichletProcess
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import Papers.arxiv_2103_01357.CorrectedWhittle

/-!
# Bernstein--Dirichlet Process Prior and Sup-Norm Neighborhood Positivity

This module formalizes Section 3.4.1 and Appendix C of Tang, Kirch, Lee, and Meyer
(`arXiv:2103.01357v3`):

- **Bernstein--Dirichlet process prior (`Section 3.4.1`)**:
  `dpBin`, `bernsteinDirichletCorrection` (`eq:c`), `bernsteinDirichletSpectral`
  (`eq_connection_spectral_correction`), `implicitSpectralPrior` ($\Pi_C$),
  `restrictedSpectralPrior` ($\Pi_0$), and `BernsteinDirichletPrior`.
- **Dirichlet simplex support (`Appendix C`)**:
  `dirichletMeasure_box_pos`, proving strictly positive probability on $\ell_\infty$-boxes
  around interior points of the finite-dimensional probability simplex.
- **Prior positivity on sup-norm neighborhoods (`Section 3.4.1` & `Appendix C`)**:
  `Assumption31` (`eq_ass_param_space`), `remark_3_1_a`, `proposition_3_2`
  (`proposition:3.2`), `proposition_3_2_of_C1` (`rem_param_space` (b)),
  `isProbabilityMeasure_restrictedSpectralPrior`, and `restrictedSpectralPrior_ballParam_pos`.

## Source correspondence

- `JTSA_arxiv.tex` (`arXiv:2103.01357v3`):
  - Section 3.4.1 (`\label{section:3.4.1}`): `\label{eq_connection_spectral_correction}`,
    `\label{eq_c}`, `\label{eq_ass_param_space}`, `\label{rem_param_space}`,
    `\label{proposition:3.2}`, and `\label{eq:3.3}`.
  - Appendix C (`\label{appendix:C}`): proof of `\label{proposition:3.2}` and
    `\label{rem_param_space}`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2103_01357

/-- Local Borel measurable space instance on `C(I, ℝ)`. -/
noncomputable local instance instMeasurableSpaceContinuousUnitInterval :
    MeasurableSpace C(I, ℝ) :=
  borel C(I, ℝ)

local instance instBorelSpaceContinuousUnitInterval : BorelSpace C(I, ℝ) :=
  ⟨rfl⟩

/-! ### Section 3.4.1: Bernstein--Dirichlet Process Prior -/

section BernsteinDirichletModel

/-- Partition intervals `((i - 1)/k, i/k]` (with `0` included in `i = 0`) on `[0, 1]`. -/
def dpBin (k : ℕ) (i : Fin k) : Set I :=
  if i.1 = 0 then
    {x : I | (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (k : ℝ)}
  else
    {x : I | ((i.1 : ℝ) / (k : ℝ)) < (x : ℝ) ∧ (x : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (k : ℝ)}

theorem measurableSet_dpBin (k : ℕ) (i : Fin k) : MeasurableSet (dpBin k i) := by
  unfold dpBin
  split_ifs
  · exact (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
      (measurableSet_le continuous_subtype_val.measurable measurable_const)
  · exact (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
      (measurableSet_le continuous_subtype_val.measurable measurable_const)

theorem pairwise_disjoint_dpBin (k : ℕ) : Pairwise (Disjoint on dpBin k) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  rcases Nat.lt_or_gt.mp hne with hlt | hgt
  · have hup : (x : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      unfold dpBin at hxi; split_ifs at hxi <;> exact hxi.2
    have hlow : ((j.1 : ℝ) / (k : ℝ)) < (x : ℝ) := by
      have hj0 : j.1 ≠ 0 := by omega
      unfold dpBin at hxj; rw [ite_eq_right hj0] at hxj; exact hxj.1
    have hmid : ((i.1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (j.1 : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
    linarith
  · have hup : (x : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      unfold dpBin at hxj; split_ifs at hxj <;> exact hxj.2
    have hlow : ((i.1 : ℝ) / (k : ℝ)) < (x : ℝ) := by
      have hi0 : i.1 ≠ 0 := by omega
      unfold dpBin at hxi; rw [ite_eq_right hi0] at hxi; exact hxi.1
    have hmid : ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (i.1 : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
    linarith

theorem iUnion_dpBin_eq_univ {k : ℕ} (hk : 1 ≤ k) :
    (⋃ i : Fin k, dpBin k i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hx0 : (x : ℝ) = 0
  · refine ⟨⟨0, hk⟩, ?_⟩
    unfold dpBin
    simp only [↓reduceIte, Set.mem_ofPred_eq, hx0, le_refl, zero_add, Nat.cast_one, true_and]
    positivity
  · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    let c : ℕ := Nat.ceil ((x : ℝ) * (k : ℝ))
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun hc0 ↦ by
      have hle : (x : ℝ) * (k : ℝ) ≤ 0 := by
        simpa [c, hc0] using Nat.le_ceil ((x : ℝ) * (k : ℝ))
      linarith [mul_pos hx_pos hk_pos]
    have hc_le_k : c ≤ k := Nat.ceil_le.mpr (mul_le_of_le_one_left hk_pos.le x.2.2)
    let r : ℕ := c - 1
    have hr_lt : r < k := by omega
    have hr_lt_mul : (r : ℝ) < (x : ℝ) * (k : ℝ) := by
      by_contra hle
      push Not at hle
      have hc_le_r : c ≤ r := Nat.ceil_le.mpr hle
      omega
    have hmul_le_r1 : (x : ℝ) * (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      have hr1 : r + 1 = c := by omega
      rw [hr1]
      exact Nat.le_ceil ((x : ℝ) * (k : ℝ))
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    unfold dpBin
    split_ifs with hr0
    · simp only [Set.mem_ofPred_eq, x.2.1, true_and]
      exact (le_div_iff₀ hk_pos).mpr hmul_le_r1
    · simp only [Set.mem_ofPred_eq]
      exact ⟨(div_lt_iff₀ hk_pos).mpr hr_lt_mul, (le_div_iff₀ hk_pos).mpr hmul_le_r1⟩

/-- Bernstein--Dirichlet correction function `c(x) = τ b(x; k, w_k(μ))` (`(3.5)`). -/
noncomputable def bernsteinDirichletCorrection (τ : ℝ) (k : ℕ) (μ : Measure I) : C(I, ℝ) :=
  τ • bernsteinBetaPoly k (fun i : Fin k ↦ μ.real (dpBin k i))

theorem bernsteinDirichletCorrection_def (τ : ℝ) (k : ℕ) (μ : Measure I) :
    bernsteinDirichletCorrection τ k μ =
      τ • bernsteinBetaPoly k (fun i : Fin k ↦ μ.real (dpBin k i)) :=
  rfl

/-- Spectral density `φ(x) = c(x) φ_par^δ(x)` induced by the Bernstein--Dirichlet correction
and parametric working model (`(3.4)`). -/
noncomputable def bernsteinDirichletSpectral (φ_par : C(I, ℝ)) (δ : ℝ)
    (τ : ℝ) (k : ℕ) (μ : Measure I) : C(I, ℝ) :=
  bernsteinDirichletCorrection τ k μ * rpowC φ_par δ

theorem bernsteinDirichletSpectral_def (φ_par : C(I, ℝ)) (δ : ℝ)
    (τ : ℝ) (k : ℕ) (μ : Measure I) :
    bernsteinDirichletSpectral φ_par δ τ k μ =
      bernsteinDirichletCorrection τ k μ * rpowC φ_par δ :=
  rfl

private lemma measurable_bernsteinDirichletSpectral (φ_par : C(I, ℝ)) (δ : ℝ) :
    Measurable (fun p : (ℝ × ℕ) × Measure I ↦
      bernsteinDirichletSpectral φ_par δ p.1.1 p.1.2 p.2) := by
  have h_fixed_k : ∀ k : ℕ, Measurable (fun μ : Measure I ↦
      bernsteinBetaPoly k (fun i : Fin k ↦ μ.real (dpBin k i))) := by
    intro k
    have hw : Measurable (fun μ : Measure I ↦ fun i : Fin k ↦ μ.real (dpBin k i)) := by
      rw [measurable_pi_iff]
      intro i
      exact ENNReal.measurable_toReal.comp (Measure.measurable_coe (measurableSet_dpBin k i))
    have hb_cont : Continuous (fun w : Fin k → ℝ ↦ bernsteinBetaPoly k w) := by
      refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
      rcases eq_zero_or_pos k with rfl | hk
      · refine ⟨1, zero_lt_one, fun w' _ ↦ ?_⟩
        have heq : bernsteinBetaPoly 0 w' = bernsteinBetaPoly 0 w := by
          ext x; simp [bernsteinBetaPoly_apply]
        simpa [heq] using hε
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
        refine ⟨ε / (2 * (k : ℝ)), div_pos hε (by positivity), fun w' hw' ↦ ?_⟩
        rw [dist_eq_norm]
        have hsub : bernsteinBetaPoly k w' - bernsteinBetaPoly k w =
            bernsteinBetaPoly k (w' - w) := by
          ext x
          simp only [ContinuousMap.sub_apply, bernsteinBetaPoly_apply,
            Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        have hle := proposition_B_2_a hk (w' - w)
        have hsup_le : (⨆ j : Fin k, |(w' - w) j|) ≤ dist w' w := by
          refine ciSup_le fun j ↦ ?_
          simpa [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist w' w j
        calc ‖bernsteinBetaPoly k (w' - w)‖
            ≤ (k : ℝ) * (⨆ j : Fin k, |(w' - w) j|) := hle
          _ ≤ (k : ℝ) * dist w' w := mul_le_mul_of_nonneg_left hsup_le hk_pos.le
          _ < (k : ℝ) * (ε / (2 * (k : ℝ))) := mul_lt_mul_of_pos_left hw' hk_pos
          _ = ε / 2 := by field_simp [hk_pos.ne']
          _ < ε := half_lt_self hε
    exact hb_cont.measurable.comp hw
  have h_pair : Measurable (Function.uncurry fun (k : ℕ) (μ : Measure I) ↦
      bernsteinBetaPoly k (fun i : Fin k ↦ μ.real (dpBin k i))) :=
    measurable_from_prod_countable_right h_fixed_k
  have h_smul : Continuous (fun p : ℝ × C(I, ℝ) ↦ (p.1 • p.2) * rpowC φ_par δ) :=
    (continuous_fst.smul continuous_snd).mul continuous_const
  exact h_smul.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      (h_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

private lemma isClosed_paramSpace_range (m_low M_up : ℝ) :
    IsClosed {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M_up ∧ ∀ x : I, m_low ≤ φ x} := by
  let _ : CompactSpace
      {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M_up ∧ ∀ x : I, m_low ≤ φ x} :=
    proposition_3_1 m_low M_up
  have heq : {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M_up ∧ ∀ x : I, m_low ≤ φ x} =
      Set.range (Subtype.val :
        {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M_up ∧ ∀ x : I, m_low ≤ φ x} → C(I, ℝ)) :=
    Subtype.range_val.symm
  rw [heq]
  exact (isCompact_range continuous_subtype_val).isClosed

private lemma measurableSet_ballParam_ambient (m_low M_up : ℝ) (φ₀ : C(I, ℝ)) (r : ℝ) :
    MeasurableSet {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M_up ∧
      (∀ x : I, m_low ≤ φ x) ∧ dist φ φ₀ < r} := by
  have heq : {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M_up ∧
      (∀ x : I, m_low ≤ φ x) ∧ dist φ φ₀ < r} =
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M_up ∧ ∀ x : I, m_low ≤ φ x} ∩
      {φ : C(I, ℝ) | dist φ φ₀ < r} := by
    ext φ; simp [and_assoc]
  rw [heq]
  exact (isClosed_paramSpace_range m_low M_up).measurableSet.inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet

/-- Implicit prior `Π_C` induced on `C([0, 1], ℝ)` by `(τ, K, G)` (`Section 3.4.1`). -/
noncomputable def implicitSpectralPrior {Ω_p : Type*} [MeasurableSpace Ω_p]
    (P_p : Measure Ω_p) (φ_par : C(I, ℝ)) (δ : ℝ)
    (τ : Ω_p → ℝ) (K : Ω_p → ℕ) (G : Ω_p → Measure I) : Measure C(I, ℝ) :=
  P_p.map (fun ω ↦ bernsteinDirichletSpectral φ_par δ (τ ω) (K ω) (G ω))

/-- Prior `Π₀(A) = Π_C(A ∩ Θ) / Π_C(Θ)` restricted to `ParamSpace m M` (`Section 3.4.1`). -/
noncomputable def restrictedSpectralPrior (Pi_C : Measure C(I, ℝ)) (m M : ℝ) :
    Measure (ParamSpace m M) :=
  ((Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})⁻¹ • Pi_C).comap
    Subtype.val

/-- Standing assumptions on the Bernstein--Dirichlet process prior `(τ, K, G)`
(`Section 3.4.1`). -/
structure BernsteinDirichletPrior {Ω_p : Type*} [MeasurableSpace Ω_p]
    (P_p : Measure Ω_p) (α_base : Measure I)
    (τ : Ω_p → ℝ) (K : Ω_p → ℕ) (G : Ω_p → Measure I) : Prop where
  isProb : IsProbabilityMeasure P_p
  τ_meas : Measurable τ
  K_meas : Measurable K
  dp : ProbabilityTheory.IsDirichletProcess P_p G α_base
  base_bin_pos : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin k, 0 < α_base.real (dpBin k i)
  ae_τ_pos : ∀ᵐ ω ∂P_p, 0 < τ ω
  ae_K_pos : ∀ᵐ ω ∂P_p, 1 ≤ K ω
  τ_support : ∀ τ₀ M₂ : ℝ, 0 < τ₀ → 0 < M₂ → 0 < P_p {ω | |τ ω - τ₀| ≤ M₂}
  K_support : ∀ k : ℕ, 1 ≤ k → 0 < P_p {ω | K ω = k}
  indep : ∀ (A_τ : Set ℝ) (A_K : Set ℕ) (A_G : Set (Measure I)),
    MeasurableSet A_τ → MeasurableSet A_K → MeasurableSet A_G →
    P_p ({ω | τ ω ∈ A_τ} ∩ {ω | K ω ∈ A_K} ∩ {ω | G ω ∈ A_G}) =
      P_p {ω | τ ω ∈ A_τ} * P_p {ω | K ω ∈ A_K} * P_p {ω | G ω ∈ A_G}

end BernsteinDirichletModel

/-! ### Dirichlet Simplex Open-Box Positivity -/

section DirichletSupport

/-- A Dirichlet distribution with strictly positive concentration parameters assigns strictly
positive probability to every `ℓ∞`-box around any interior simplex point `w₀`. -/
theorem dirichletMeasure_box_pos {k : ℕ} [NeZero k] {a w₀ : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hw₀_pos : ∀ i, 0 < w₀ i) (hw₀_sum : ∑ i, w₀ i = 1)
    {M₃ : ℝ} (hM₃ : 0 < M₃) :
    0 < TauCeti.Probability.dirichletMeasure a
      {w : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |w i - w₀ i| ≤ M₃} := by
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  let U_open : Set (EuclideanSpace ℝ (Fin k)) :=
    {w | ∀ i : Fin k, |w i - w₀ i| < M₃}
  let U_closed : Set (EuclideanSpace ℝ (Fin k)) :=
    {w | ∀ i : Fin k, |w i - w₀ i| ≤ M₃}
  have hU_sub : U_open ⊆ U_closed := fun w hw i ↦ (hw i).le
  have hU_open : IsOpen U_open := by
    have heq : U_open = ⋂ i : Fin k, {w : EuclideanSpace ℝ (Fin k) | |w i - w₀ i| < M₃} := by
      ext w; simp [U_open]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have heval : Continuous (fun w : EuclideanSpace ℝ (Fin k) ↦ w i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact isOpen_lt (heval.sub continuous_const).abs continuous_const
  have hU_closed_meas : MeasurableSet U_closed := by
    have heq : U_closed = ⋂ i : Fin k, {w : EuclideanSpace ℝ (Fin k) | |w i - w₀ i| ≤ M₃} := by
      ext w; simp [U_closed]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have heval : Continuous (fun w : EuclideanSpace ℝ (Fin k) ↦ w i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isClosed_le (heval.sub continuous_const).abs continuous_const).measurableSet
  let V : Set ({i : Fin k // i ≠ i₀} → ℝ) :=
    TauCeti.Probability.dirichletChartRegion i₀ ∩
      (TauCeti.Probability.dirichletChart i₀) ⁻¹' U_open
  have hV_open : IsOpen V :=
    (TauCeti.Probability.isOpen_dirichletChartRegion i₀).inter
      (hU_open.preimage TauCeti.Probability.continuous_dirichletChart)
  let x₀ : {i : Fin k // i ≠ i₀} → ℝ := fun j ↦ w₀ j.1
  have hx₀_reg : x₀ ∈ TauCeti.Probability.dirichletChartRegion i₀ := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff]
    refine ⟨fun j ↦ hw₀_pos j.1, ?_⟩
    have hsplit : ∑ i : Fin k, w₀ i = w₀ i₀ + ∑ j : {i : Fin k // i ≠ i₀}, w₀ j.1 :=
      Fintype.sum_eq_add_sum_subtype_ne w₀ i₀
    have hi₀_pos : 0 < w₀ i₀ := hw₀_pos i₀
    linarith
  have hx₀_chart : TauCeti.Probability.dirichletChart i₀ x₀ =
      (EuclideanSpace.equiv (Fin k) ℝ).symm w₀ := by
    have h1 := (TauCeti.Probability.dirichletChart_eq_self_iff i₀
      ((EuclideanSpace.equiv (Fin k) ℝ).symm w₀)).2 (by simpa using hw₀_sum)
    simpa [x₀] using h1
  have hx₀_U : TauCeti.Probability.dirichletChart i₀ x₀ ∈ U_open := by
    rw [hx₀_chart]
    intro i
    simpa [sub_self, abs_zero] using hM₃
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x₀, ⟨hx₀_reg, hx₀_U⟩⟩
  have hV_sub_pre : V ⊆ (TauCeti.Probability.dirichletChart i₀) ⁻¹' U_closed := fun x hx ↦
    hU_sub hx.2
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    Measure.map_apply TauCeti.Probability.measurable_dirichletChart hU_closed_meas,
    withDensity_apply _ (TauCeti.Probability.measurable_dirichletChart hU_closed_meas)]
  have h_pos_lint : 0 < ∫⁻ x in V, TauCeti.Probability.dirichletChartPDF a i₀ x := by
    rw [setLIntegral_pos_iff (TauCeti.Probability.measurable_dirichletChartPDF a i₀)]
    have hae_pos : ∀ x ∈ V, 0 < TauCeti.Probability.dirichletChartPDF a i₀ x := by
      intro x hx
      have hx_reg := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx.1
      rw [TauCeti.Probability.dirichletChartPDF_of_mem a hx.1, ENNReal.ofReal_pos]
      have hΓ : 0 < Real.Gamma (∑ i, a i) :=
        Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) ⟨i₀, Finset.mem_univ i₀⟩)
      have hΓ' : 0 < ∏ i, Real.Gamma (a i) :=
        Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i)
      have h1 : 0 < ∏ j : {i : Fin k // i ≠ i₀}, x j ^ (a j.1 - 1) :=
        Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx_reg.1 j) _
      have h2 : 0 < (1 - ∑ j, x j) ^ (a i₀ - 1) :=
        Real.rpow_pos_of_pos (sub_pos.mpr hx_reg.2) _
      positivity
    refine lt_of_lt_of_le hV_pos (measure_mono fun x hx ↦ ⟨?_, hx⟩)
    rw [Function.mem_support]
    exact (hae_pos x hx).ne'
  exact lt_of_lt_of_le h_pos_lint (lintegral_mono_set hV_sub_pre)

end DirichletSupport

/-! ### Assumption 3.1, Remark 3.1, and Proposition 3.2 (`Appendix C`) -/

section PriorPositivity

/-- Parameter-space prior compatibility condition (`Assumption 3.1`, `(3.6)`):
`inf_{x ∈ [0, 1]} φ₀(x) > m` and `‖φ₀ / φ_par^δ‖_Lip * ‖φ_par^δ‖_Lip < M`. -/
def Assumption31 (φ₀ φ_par : C(I, ℝ)) (δ m M : ℝ) : Prop :=
  (∀ x : I, m < φ₀ x) ∧ IsLip φ₀ ∧
    lipNorm (φ₀ * invC (rpowC φ_par δ)) * lipNorm (rpowC φ_par δ) < M

/-- `Remark 3.1(a)`: for `δ = 0`, the Lipschitz inequality in `Assumption 3.1` reduces to
`‖φ₀‖_Lip < M`. -/
theorem remark_3_1_a (φ₀ φ_par : C(I, ℝ)) :
    lipNorm (φ₀ * invC (rpowC φ_par 0)) * lipNorm (rpowC φ_par 0) = lipNorm φ₀ := by
  have hr0 : rpowC φ_par 0 = 1 := by
    ext x
    rw [rpowC_apply_of_nonneg φ_par le_rfl, Real.rpow_zero]
    rfl
  have hi0 : invC (1 : C(I, ℝ)) = 1 := by
    ext x
    rw [invC_apply fun _ ↦ one_ne_zero]
    simp
  rw [hr0, hi0, mul_one, lipNorm_one_eq_one, mul_one]

private lemma smul_isLip_and_lipNorm (c : ℝ) {f : C(I, ℝ)} (hf : IsLip f) :
    IsLip (c • f) ∧ lipNorm (c • f) ≤ |c| * lipNorm f := by
  obtain ⟨Kf, hKf⟩ := (isLip_iff_exists_lipschitzWith f).mp hf
  have hlip_cf : IsLip (c • f) :=
    isLip_of_forall_abs_sub_le (C := |c| * Kf) fun x y ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hKf.dist_le_mul x y) (abs_nonneg c)
  have hlc_cf : lipConst (c • f) ≤ |c| * lipConst f :=
    lipConst_le_of_forall_abs_sub_le fun x y ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist hf x y) (abs_nonneg c)
  refine ⟨hlip_cf, ?_⟩
  rw [lipNorm_def, lipNorm_def, norm_smul, Real.norm_eq_abs, mul_add]
  exact add_le_add_right hlc_cf _

private lemma add_isLip_and_lipNorm {f g : C(I, ℝ)} (hf : IsLip f) (hg : IsLip g) :
    IsLip (f + g) ∧ lipNorm (f + g) ≤ lipNorm f + lipNorm g := by
  have hlip_fg : IsLip (f + g) :=
    isLip_of_forall_abs_sub_le (C := lipConst f + lipConst g) fun x y ↦ by
      simp only [ContinuousMap.add_apply]
      calc |(f x + g x) - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
        _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
        _ ≤ lipConst f * dist x y + lipConst g * dist x y :=
            add_le_add (abs_sub_le_lipConst_mul_dist hf x y) (abs_sub_le_lipConst_mul_dist hg x y)
        _ = (lipConst f + lipConst g) * dist x y := by ring
  have hlc_fg : lipConst (f + g) ≤ lipConst f + lipConst g :=
    lipConst_le_of_forall_abs_sub_le fun x y ↦ by
      simp only [ContinuousMap.add_apply]
      calc |(f x + g x) - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
        _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
        _ ≤ lipConst f * dist x y + lipConst g * dist x y :=
            add_le_add (abs_sub_le_lipConst_mul_dist hf x y) (abs_sub_le_lipConst_mul_dist hg x y)
        _ = (lipConst f + lipConst g) * dist x y := by ring
  refine ⟨hlip_fg, ?_⟩
  rw [lipNorm_def, lipNorm_def, lipNorm_def]
  linarith [norm_add_le f g]

private lemma mul_norm_le_unitInterval (f g : C(I, ℝ)) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  ContinuousMap.norm_le _ (by positivity) |>.mpr fun x ↦ by
    simpa [ContinuousMap.mul_apply, Real.norm_eq_abs, abs_mul] using
      mul_le_mul (ContinuousMap.norm_coe_le_norm f x) (ContinuousMap.norm_coe_le_norm g x)
        (abs_nonneg _) (norm_nonneg f)

private lemma pos_of_workingModelAssumptions {φ_par : C(I, ℝ)}
    (hpar : WorkingModelAssumptions φ_par) : ∀ x : I, 0 < φ_par x := by
  obtain ⟨β_par, hβ_par, hpar_low⟩ := hpar.pos_lower
  exact fun x ↦ hβ_par.trans_le (hpar_low x)

private lemma priorTilt_pos_and_lip {φ₀ φ_par : C(I, ℝ)} (hpar : WorkingModelAssumptions φ_par)
    {δ m : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hφ₀_low : ∀ x : I, m < φ₀ x) :
    (∀ x : I, 0 < rpowC φ_par δ x) ∧
      IsLip (rpowC φ_par δ) ∧
      (∀ x : I, 0 < (φ₀ * invC (rpowC φ_par δ)) x) := by
  have hpar_pos : ∀ x : I, 0 < φ_par x := pos_of_workingModelAssumptions hpar
  have hφd_pos : ∀ x : I, 0 < rpowC φ_par δ x := fun x ↦ rpowC_pos hpar_pos δ x
  refine ⟨hφd_pos, proposition_B_1_a_rpow hpar.lip hpar_pos ⟨hδ0, hδ1⟩, fun x ↦ ?_⟩
  exact mul_pos (hm.trans (hφ₀_low x)) (invC_pos hφd_pos x)

private lemma implicitSpectralPrior_ball_pos_of_kantorovich {Ω_p : Type*} [MeasurableSpace Ω_p]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {φ₀ φ_par : C(I, ℝ)} (hpar : WorkingModelAssumptions φ_par)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hφ₀_low : ∀ x : I, m < φ₀ x) (hφ₀_lip : IsLip φ₀)
    (h_kantorovich_lt : ∃ N₀ : ℕ, ∃ L_b : ℝ, L_b < M ∧ ∀ k : ℕ, N₀ ≤ k →
      lipNorm (((∫ t in (0 : ℝ)..1, (φ₀ * invC (rpowC φ_par δ)) (projUnit t)) •
        bernsteinBetaPoly k
          (kantorovichWeights ((∫ t in (0 : ℝ)..1, (φ₀ * invC (rpowC φ_par δ)) (projUnit t))⁻¹ •
            (φ₀ * invC (rpowC φ_par δ))) k)) * rpowC φ_par δ) ≤ L_b)
    {r : ℝ} (hr : 0 < r) :
    0 < implicitSpectralPrior P_p φ_par δ τ K G
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀ < r} := by
  let _ : IsProbabilityMeasure P_p := hprior.isProb
  obtain ⟨hφd_pos, hφd_lip, hqu_pos⟩ := priorTilt_pos_and_lip hpar hm hδ0 hδ1 hφ₀_low
  let φ_d : C(I, ℝ) := rpowC φ_par δ
  let q_unnorm : C(I, ℝ) := φ₀ * invC φ_d
  have hqu_lip : IsLip q_unnorm :=
    (proposition_B_1_b hφ₀_lip (proposition_B_1_a_inv hφd_lip hφd_pos)).1
  let τ₀ : ℝ := ∫ t in (0 : ℝ)..1, q_unnorm (projUnit t)
  have hqu_cont : Continuous (fun t : ℝ ↦ q_unnorm (projUnit t)) :=
    q_unnorm.continuous.comp continuous_projUnit
  have hτ₀_pos : 0 < τ₀ := by
    refine intervalIntegral.integral_pos zero_lt_one hqu_cont.continuousOn
      (fun t _ ↦ (hqu_pos (projUnit t)).le) ?_
    exact ⟨(0 : ℝ), ⟨by norm_num, by norm_num⟩, hqu_pos _⟩
  let q₀ : C(I, ℝ) := τ₀⁻¹ • q_unnorm
  have hq₀_pos : ∀ x : I, 0 < q₀ x := fun x ↦ mul_pos (inv_pos.mpr hτ₀_pos) (hqu_pos x)
  have hq₀_lip : IsLip q₀ := (smul_isLip_and_lipNorm τ₀⁻¹ hqu_lip).1
  have hφ₀_eq : φ₀ = τ₀ • q₀ * φ_d := by
    ext x
    simp only [q₀, q_unnorm, φ_d, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [invC_apply fun y ↦ (hφd_pos y).ne', mul_inv_cancel_left₀ hτ₀_pos.ne',
      mul_assoc, inv_mul_cancel₀ (hφd_pos x).ne', mul_one]
  obtain ⟨N₀, L_b, hLb_lt, hLb_bound⟩ := h_kantorovich_lt
  let L_base : ℝ := max L_b 0
  have hL_base_nonneg : 0 ≤ L_base := le_max_right _ _
  have h0_le_Lb : 0 ≤ L_b := (lipNorm_nonneg _).trans (hLb_bound N₀ le_rfl)
  have hM_pos : 0 < M := lt_of_le_of_lt h0_le_Lb hLb_lt
  have hL_base_lt : L_base < M := max_lt hLb_lt hM_pos
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty φ₀.continuous.continuousOn
  have hgap_m : 0 < φ₀ x_min - m := sub_pos.mpr (hφ₀_low x_min)
  let ε : ℝ := min r ((φ₀ x_min - m) / 2)
  have hε_pos : 0 < ε := lt_min hr (half_pos hgap_m)
  let η : ℝ := M - L_base
  have hη_pos : 0 < η := sub_pos.mpr hL_base_lt
  let C₁ : ℝ := 3 * τ₀ * lipConst q₀ * (‖φ_d‖ + 1)
  have hC₁_nonneg : 0 ≤ C₁ := by have := lipConst_nonneg q₀; positivity
  let M₁ : ℕ := max N₀ (Nat.ceil ((C₁ / (ε / 3)) ^ 2) + 1)
  have hM₁_pos : 1 ≤ M₁ := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁_pos
  have hM₁_Lb : lipNorm ((τ₀ • bernsteinBetaPoly M₁ (kantorovichWeights q₀ M₁)) * φ_d) ≤
      L_base :=
    (hLb_bound M₁ (le_max_left _ _)).trans (le_max_left _ _)
  have hM₁_bound : τ₀ * (3 * lipConst q₀ / Real.sqrt M₁) * ‖φ_d‖ < ε / 3 := by
    have hsq_lt : (C₁ / (ε / 3)) ^ 2 < (M₁ : ℝ) := by
      have h1 : (C₁ / (ε / 3)) ^ 2 ≤ (Nat.ceil ((C₁ / (ε / 3)) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((C₁ / (ε / 3)) ^ 2) : ℝ) < (M₁ : ℝ) := by
        have hle : Nat.ceil ((C₁ / (ε / 3)) ^ 2) + 1 ≤ M₁ := le_max_right _ _
        have hle' : ((Nat.ceil ((C₁ / (ε / 3)) ^ 2) + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) :=
          Nat.cast_le.mpr hle
        push_cast at hle'; linarith
      exact lt_of_le_of_lt h1 h2
    have hsqrt_gt : C₁ / (ε / 3) < Real.sqrt M₁ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C₁ / (ε / 3))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hdiv_lt : C₁ / Real.sqrt M₁ < ε / 3 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM₁_pos))]
      rw [div_lt_iff₀ (by positivity)] at hsqrt_gt
      linarith
    calc τ₀ * (3 * lipConst q₀ / Real.sqrt M₁) * ‖φ_d‖
        = (3 * τ₀ * lipConst q₀ * ‖φ_d‖) / Real.sqrt M₁ := by ring
      _ ≤ C₁ / Real.sqrt M₁ := by
          have : 0 ≤ lipConst q₀ := lipConst_nonneg q₀
          gcongr
          dsimp only [C₁]
          nlinarith
      _ < ε / 3 := hdiv_lt
  let M₂ : ℝ := min 1 (min ((ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1)))
    ((η / 2) * τ₀ / (L_base + 1)))
  have hM₂_pos : 0 < M₂ := by positivity
  let M₃ : ℝ := min ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1)))
    ((η / 2) / (3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * (lipNorm φ_d + 1)))
  have hM₃_pos : 0 < M₃ := by
    have : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
    have : 0 ≤ lipNorm φ_d := lipNorm_nonneg φ_d
    positivity
  let E_τ : Set ℝ := {t : ℝ | |t - τ₀| ≤ M₂}
  let E_K : Set ℕ := {k : ℕ | k = M₁}
  let w₀ : Fin M₁ → ℝ := kantorovichWeights q₀ M₁
  let E_G : Set (Measure I) := {μ : Measure I | ∀ i : Fin M₁, |μ.real (dpBin M₁ i) - w₀ i| ≤ M₃}
  let target : Set C(I, ℝ) :=
    {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀ < r}
  have htarget_meas : MeasurableSet target :=
    measurableSet_ballParam_ambient m M φ₀ r
  have hE_sub : ({ω | τ ω ∈ E_τ} ∩ {ω | K ω ∈ E_K} ∩ {ω | G ω ∈ E_G}) ⊆
      (fun ω ↦ bernsteinDirichletSpectral φ_par δ (τ ω) (K ω) (G ω)) ⁻¹' target := by
    rintro ω ⟨⟨hω_τ, hω_K⟩, hω_G⟩
    simp only [E_τ, E_K, E_G, Set.mem_ofPred_eq] at hω_τ hω_K hω_G
    rw [Set.mem_preimage, hω_K]
    let wG : Fin M₁ → ℝ := fun i ↦ (G ω).real (dpBin M₁ i)
    let bG : C(I, ℝ) := bernsteinBetaPoly M₁ wG
    let bQ : C(I, ℝ) := bernsteinBetaPoly M₁ w₀
    have hτ_abs : |τ ω| ≤ τ₀ + M₂ := by
      have := abs_sub_abs_le_abs_sub (τ ω) τ₀
      rw [abs_of_pos hτ₀_pos] at this
      linarith
    have hb_diff_eq : bG - bQ = bernsteinBetaPoly M₁ (wG - w₀) := by
      ext x
      simp only [bG, bQ, ContinuousMap.sub_apply, bernsteinBetaPoly_apply,
        Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hsup_w : (⨆ j : Fin M₁, |(wG - w₀) j|) ≤ M₃ := ciSup_le fun j ↦ hω_G j
    have hb_diff_norm : ‖bG - bQ‖ ≤ (M₁ : ℝ) * M₃ := by
      rw [hb_diff_eq]
      exact (proposition_B_2_a hM₁_pos (wG - w₀)).trans
        (mul_le_mul_of_nonneg_left hsup_w (Nat.cast_nonneg M₁))
    have hbQ_norm : ‖bQ‖ ≤ ‖q₀‖ := by
      have hw₀_le : ∀ j : Fin M₁, |w₀ j| ≤ ‖q₀‖ / (M₁ : ℝ) := by
        intro j
        have hM₁_ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁_pos).ne'
        have hab : ((j : ℝ) / M₁) ≤ (((j : ℝ) + 1) / M₁) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M₁)
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) / M₁)
          (b := ((j : ℝ) + 1) / M₁) (C := ‖q₀‖)
          (f := fun t ↦ q₀ (projUnit t)) fun t _ ↦ ContinuousMap.norm_coe_le_norm q₀ (projUnit t)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
        calc |w₀ j| = |∫ t in ((j : ℝ) / M₁)..(((j : ℝ) + 1) / M₁), q₀ (projUnit t)| := rfl
          _ ≤ ‖q₀‖ * ((((j : ℝ) + 1) / M₁) - ((j : ℝ) / M₁)) := hint
          _ = ‖q₀‖ / (M₁ : ℝ) := by field_simp [hM₁_ne]; ring
      refine ContinuousMap.norm_le _ (norm_nonneg q₀) |>.mpr fun x ↦ ?_
      rw [Real.norm_eq_abs, bernsteinBetaPoly_apply]
      calc |∑ j : Fin M₁, w₀ j * ProbabilityTheory.bernsteinBetaPDFReal (M₁ - 1) j x|
          ≤ ∑ j : Fin M₁, |w₀ j * ProbabilityTheory.bernsteinBetaPDFReal (M₁ - 1) j x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M₁, (‖q₀‖ / (M₁ : ℝ)) *
              ProbabilityTheory.bernsteinBetaPDFReal (M₁ - 1) j x := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)]
            exact mul_le_mul_of_nonneg_right (hw₀_le j)
              (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)
        _ = ‖q₀‖ := by
            obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M₁ ≠ 0)
            have hsub : M₁ - 1 = m₁ := by omega
            have hsum_m₁ : ∑ j ∈ Finset.range (m₁ + 1),
                ProbabilityTheory.bernsteinBetaPDFReal m₁ j x = (m₁ : ℝ) + 1 := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun j : ℕ ↦ ProbabilityTheory.bernsteinBetaPDFReal m₁ j x)]
              exact ProbabilityTheory.sum_univ_bernsteinBetaPDFReal m₁ x
            have hsum : ∑ j : Fin M₁, ProbabilityTheory.bernsteinBetaPDFReal (M₁ - 1) j x =
                (M₁ : ℝ) := by
              rw [Fin.sum_univ_eq_sum_range
                (fun j : ℕ ↦ ProbabilityTheory.bernsteinBetaPDFReal (M₁ - 1) j x),
                hm₁, Nat.succ_sub_one, hsum_m₁]
              push_cast; ring
            rw [← Finset.mul_sum, hsum]
            have hM₁_ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁_pos).ne'
            field_simp [hM₁_ne]
    have hbQ_sub_q₀ : ‖bQ - q₀‖ ≤ 3 * lipConst q₀ / Real.sqrt M₁ := by
      rw [norm_sub_rev]
      exact proposition_B_3_a hq₀_lip hM₁_pos
    let φ_cand : C(I, ℝ) := bernsteinDirichletSpectral φ_par δ (τ ω) M₁ (G ω)
    have hsplit_diff : φ_cand - φ₀ =
        ((τ ω • (bG - bQ)) * φ_d) + (((τ ω - τ₀) • bQ) * φ_d) +
          ((τ₀ • (bQ - q₀)) * φ_d) := by
      change (τ ω • bG) * φ_d - φ₀ = _
      rw [hφ₀_eq]
      ext x
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    have hdist_lt_ε : dist φ_cand φ₀ < ε := by
      rw [dist_eq_norm, hsplit_diff]
      have ht1 : ‖(τ ω • (bG - bQ)) * φ_d‖ < ε / 3 := by
        have hM₃_1 : M₃ ≤ (ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1)) := min_le_left _ _
        have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
        have hφd_nn : 0 ≤ ‖φ_d‖ := norm_nonneg φ_d
        have hne1 : (τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1) ≠ 0 := by positivity
        have hlt1 : (τ₀ + M₂) * ((M₁ : ℝ) * M₃) * ‖φ_d‖ < ε / 3 := by
          have hstrict1 : (τ₀ + M₂) * (M₁ : ℝ) * M₃ * ‖φ_d‖ <
              (τ₀ + M₂) * (M₁ : ℝ) * ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1))) *
                (‖φ_d‖ + 1) := by
            calc (τ₀ + M₂) * (M₁ : ℝ) * M₃ * ‖φ_d‖
                ≤ (τ₀ + M₂) * (M₁ : ℝ) * ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1))) *
                    ‖φ_d‖ := by gcongr
              _ < (τ₀ + M₂) * (M₁ : ℝ) * ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1))) *
                    (‖φ_d‖ + 1) := by
                  have hposA : 0 < (τ₀ + M₂) * (M₁ : ℝ) *
                      ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1))) := by positivity
                  exact mul_lt_mul_of_pos_left (lt_add_one _) hposA
          have heq1 : (τ₀ + M₂) * (M₁ : ℝ) * ((ε / 3) / ((τ₀ + M₂) * (M₁ : ℝ) * (‖φ_d‖ + 1))) *
              (‖φ_d‖ + 1) = ε / 3 := by field_simp [hne1]
          linarith
        calc ‖(τ ω • (bG - bQ)) * φ_d‖
            ≤ ‖τ ω • (bG - bQ)‖ * ‖φ_d‖ := mul_norm_le_unitInterval _ _
          _ = |τ ω| * ‖bG - bQ‖ * ‖φ_d‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (τ₀ + M₂) * ((M₁ : ℝ) * M₃) * ‖φ_d‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hφd_nn
              exact mul_le_mul hτ_abs hb_diff_norm (norm_nonneg _) (by positivity)
          _ < ε / 3 := hlt1
      have ht2 : ‖((τ ω - τ₀) • bQ) * φ_d‖ < ε / 3 := by
        have hM₂_1 : M₂ ≤ (ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hq₀_nn : 0 ≤ ‖q₀‖ := norm_nonneg q₀
        have hφd_nn : 0 ≤ ‖φ_d‖ := norm_nonneg φ_d
        have hstep2 : ((ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1))) * (‖q₀‖ + 1) * (‖φ_d‖ + 1) =
            ε / 3 := by
          have hne2 : (‖q₀‖ + 1) * (‖φ_d‖ + 1) ≠ 0 := by positivity
          field_simp [hne2]
        have hlt_eps3 : M₂ * ‖q₀‖ * ‖φ_d‖ < ε / 3 := by
          have hstrict : M₂ * ‖q₀‖ * ‖φ_d‖ <
              ((ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1))) * (‖q₀‖ + 1) * (‖φ_d‖ + 1) := by
            calc M₂ * ‖q₀‖ * ‖φ_d‖
                ≤ ((ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1))) * ‖q₀‖ * ‖φ_d‖ := by gcongr
              _ < ((ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1))) * (‖q₀‖ + 1) * (‖φ_d‖ + 1) := by
                  have hpos1 : 0 < (ε / 3) / ((‖q₀‖ + 1) * (‖φ_d‖ + 1)) := by positivity
                  have hq1 : ‖q₀‖ < ‖q₀‖ + 1 := lt_add_one _
                  have hφ1 : ‖φ_d‖ < ‖φ_d‖ + 1 := lt_add_one _
                  have hφ1_pos : 0 < ‖φ_d‖ + 1 := by linarith
                  exact mul_lt_mul_of_nonneg_of_pos
                    (mul_lt_mul_of_pos_left hq1 hpos1) hφ1.le
                    (mul_nonneg hpos1.le hq₀_nn) hφ1_pos
          linarith
        calc ‖((τ ω - τ₀) • bQ) * φ_d‖
            ≤ ‖(τ ω - τ₀) • bQ‖ * ‖φ_d‖ := mul_norm_le_unitInterval _ _
          _ = |τ ω - τ₀| * ‖bQ‖ * ‖φ_d‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ M₂ * ‖q₀‖ * ‖φ_d‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hφd_nn
              exact mul_le_mul hω_τ hbQ_norm (norm_nonneg bQ) hM₂_pos.le
          _ < ε / 3 := hlt_eps3
      have ht3 : ‖(τ₀ • (bQ - q₀)) * φ_d‖ < ε / 3 := by
        calc ‖(τ₀ • (bQ - q₀)) * φ_d‖
            ≤ ‖τ₀ • (bQ - q₀)‖ * ‖φ_d‖ := mul_norm_le_unitInterval _ _
          _ = |τ₀| * ‖bQ - q₀‖ * ‖φ_d‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ τ₀ * (3 * lipConst q₀ / Real.sqrt M₁) * ‖φ_d‖ := by
              rw [abs_of_pos hτ₀_pos]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbQ_sub_q₀ hτ₀_pos.le) (norm_nonneg φ_d)
          _ < ε / 3 := hM₁_bound
      calc ‖((τ ω • (bG - bQ)) * φ_d) + (((τ ω - τ₀) • bQ) * φ_d) +
              ((τ₀ • (bQ - q₀)) * φ_d)‖
          ≤ ‖(τ ω • (bG - bQ)) * φ_d‖ + ‖((τ ω - τ₀) • bQ) * φ_d‖ +
              ‖(τ₀ • (bQ - q₀)) * φ_d‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add ht1 ht2) ht3
        _ = ε := by ring
    have hlow_m : ∀ x : I, m ≤ φ_cand x := by
      intro x
      have hdiff_x : |φ_cand x - φ₀ x| ≤ dist φ_cand φ₀ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ_cand) (g := φ₀) x
      have hmin_x : φ₀ x_min ≤ φ₀ x := hx_min (Set.mem_univ x)
      have hε_le : ε ≤ (φ₀ x_min - m) / 2 := min_le_right _ _
      linarith [(abs_sub_le_iff.mp hdiff_x).2]
    have hb_diff_lip_norm : lipNorm (bG - bQ) ≤ 3 * (M₁ : ℝ) ^ 2 * M₃ := by
      rw [hb_diff_eq, lipNorm_def]
      have h1 := (proposition_B_2_a hM₁_pos (wG - w₀)).trans
        (mul_le_mul_of_nonneg_left hsup_w (Nat.cast_nonneg M₁))
      have h2 := (proposition_B_2_b hM₁_pos (wG - w₀)).trans
        (mul_le_mul_of_nonneg_left hsup_w (by positivity))
      have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
      have hM₁_le_sq : (M₁ : ℝ) * M₃ ≤ (M₁ : ℝ) ^ 2 * M₃ := by
        calc (M₁ : ℝ) * M₃ = 1 * ((M₁ : ℝ) * M₃) := (one_mul _).symm
          _ ≤ (M₁ : ℝ) * ((M₁ : ℝ) * M₃) :=
              mul_le_mul_of_nonneg_right hM₁_ge1 (mul_nonneg (Nat.cast_nonneg M₁) hM₃_pos.le)
          _ = (M₁ : ℝ) ^ 2 * M₃ := by ring
      calc ‖bernsteinBetaPoly M₁ (wG - w₀)‖ + lipConst (bernsteinBetaPoly M₁ (wG - w₀))
          ≤ (M₁ : ℝ) * M₃ + 2 * (M₁ : ℝ) ^ 2 * M₃ := add_le_add h1 h2
        _ ≤ (M₁ : ℝ) ^ 2 * M₃ + 2 * (M₁ : ℝ) ^ 2 * M₃ := add_le_add_left hM₁_le_sq _
        _ = 3 * (M₁ : ℝ) ^ 2 * M₃ := by ring
    have hsplit_cand : φ_cand = (τ ω • bQ) * φ_d + (τ ω • (bG - bQ)) * φ_d := by
      change (τ ω • bG) * φ_d = _
      ext x
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    have hcand_lip_split := add_isLip_and_lipNorm
      (proposition_B_1_b (smul_isLip_and_lipNorm (τ ω) (isLip_bernsteinBetaPoly M₁ w₀)).1
        hφd_lip).1
      (proposition_B_1_b (smul_isLip_and_lipNorm (τ ω)
        (isLip_bernsteinBetaPoly M₁ (wG - w₀))).1 hφd_lip).1
    have hterm1_lip : lipNorm ((τ ω • bQ) * φ_d) ≤ L_base + η / 2 := by
      have hbQ_eq : (τ ω • bQ) * φ_d = (τ ω / τ₀) • ((τ₀ • bQ) * φ_d) := by
        ext x
        simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
        field_simp [hτ₀_pos.ne']
      rw [hbQ_eq]
      have h1 := (smul_isLip_and_lipNorm (τ ω / τ₀)
        (proposition_B_1_b (smul_isLip_and_lipNorm τ₀ (isLip_bernsteinBetaPoly M₁ w₀)).1
          hφd_lip).1).2
      have hdiv_abs : |τ ω / τ₀| ≤ 1 + M₂ / τ₀ := by
        rw [abs_div, abs_of_pos hτ₀_pos, div_le_iff₀ hτ₀_pos]
        calc |τ ω| ≤ τ₀ + M₂ := hτ_abs
          _ = (1 + M₂ / τ₀) * τ₀ := by field_simp [hτ₀_pos.ne']
      have hM₂_2 : M₂ ≤ (η / 2) * τ₀ / (L_base + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc lipNorm ((τ ω / τ₀) • ((τ₀ • bQ) * φ_d))
          ≤ |τ ω / τ₀| * lipNorm ((τ₀ • bQ) * φ_d) := h1
        _ ≤ (1 + M₂ / τ₀) * L_base :=
            mul_le_mul hdiv_abs hM₁_Lb (lipNorm_nonneg _) (by positivity)
        _ = L_base + (M₂ / τ₀) * L_base := by ring
        _ ≤ L_base + (((η / 2) * τ₀ / (L_base + 1)) / τ₀) * (L_base + 1) := by
            gcongr; linarith
        _ = L_base + η / 2 := by
            have hL1 : L_base + 1 ≠ 0 := by linarith
            field_simp [hτ₀_pos.ne', hL1]
    have hterm2_lip : lipNorm ((τ ω • (bG - bQ)) * φ_d) ≤ η / 2 := by
      rw [hb_diff_eq]
      rw [hb_diff_eq] at hb_diff_lip_norm
      have h1 := (proposition_B_1_b
        (smul_isLip_and_lipNorm (τ ω) (isLip_bernsteinBetaPoly M₁ (wG - w₀))).1 hφd_lip).2
      have h2 := (smul_isLip_and_lipNorm (τ ω) (isLip_bernsteinBetaPoly M₁ (wG - w₀))).2
      have hM₃_2 : M₃ ≤ (η / 2) / (3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * (lipNorm φ_d + 1)) :=
        min_le_right _ _
      have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
      have hφd_ln : 0 ≤ lipNorm φ_d := lipNorm_nonneg φ_d
      calc lipNorm (τ ω • bernsteinBetaPoly M₁ (wG - w₀) * φ_d)
          ≤ lipNorm (τ ω • bernsteinBetaPoly M₁ (wG - w₀)) * lipNorm φ_d := h1
        _ ≤ (|τ ω| * lipNorm (bernsteinBetaPoly M₁ (wG - w₀))) * lipNorm φ_d :=
            mul_le_mul_of_nonneg_right h2 (lipNorm_nonneg φ_d)
        _ ≤ ((τ₀ + M₂) * (3 * (M₁ : ℝ) ^ 2 * M₃)) * lipNorm φ_d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hτ_abs hb_diff_lip_norm (lipNorm_nonneg _) (by positivity))
              (lipNorm_nonneg φ_d)
        _ ≤ 3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 *
              ((η / 2) / (3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * (lipNorm φ_d + 1))) *
              (lipNorm φ_d + 1) := by
            calc ((τ₀ + M₂) * (3 * (M₁ : ℝ) ^ 2 * M₃)) * lipNorm φ_d
                = 3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * M₃ * lipNorm φ_d := by ring
              _ ≤ 3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 *
                    ((η / 2) / (3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * (lipNorm φ_d + 1))) *
                    (lipNorm φ_d + 1) := by gcongr; linarith
        _ = η / 2 := by
            have hne3 : 3 * (τ₀ + M₂) * (M₁ : ℝ) ^ 2 * (lipNorm φ_d + 1) ≠ 0 := by positivity
            field_simp [hne3]
    have hcand_lip_le_M : lipNorm φ_cand ≤ M := by
      rw [hsplit_cand, hb_diff_eq]
      have htot := hcand_lip_split.2
      dsimp only [η] at hterm1_lip hterm2_lip
      rw [hb_diff_eq] at hterm2_lip
      linarith
    have hcand_islip : IsLip (τ ω • bQ * φ_d + τ ω • (bG - bQ) * φ_d) := by
      rw [hb_diff_eq]
      exact hcand_lip_split.1
    have hcand_elip : elipNorm φ_cand ≤ ENNReal.ofReal M :=
      (elipNorm_le_ofReal_iff φ_cand hM_pos.le).mpr ⟨hsplit_cand ▸ hcand_islip, hcand_lip_le_M⟩
    exact ⟨hcand_elip, hlow_m, lt_of_lt_of_le hdist_lt_ε (min_le_left _ _)⟩
  have hEτ_meas : MeasurableSet E_τ :=
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hEK_meas : MeasurableSet E_K := MeasurableSet.singleton M₁
  have hEG_meas : MeasurableSet E_G := by
    have heq : E_G = ⋂ i : Fin M₁, {μ : Measure I | |μ.real (dpBin M₁ i) - w₀ i| ≤ M₃} := by
      ext μ; simp [E_G]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm_eval : Measurable (fun μ : Measure I ↦ μ.real (dpBin M₁ i)) :=
      ENNReal.measurable_toReal.comp (Measure.measurable_coe (measurableSet_dpBin M₁ i))
    exact measurableSet_le (hm_eval.sub measurable_const).norm measurable_const
  let _ : NeZero M₁ := ⟨Nat.pos_iff_ne_zero.mp hM₁_pos⟩
  have hlaw_G := hprior.dp.hasLaw_partition_fin (measurableSet_dpBin M₁)
    (pairwise_disjoint_dpBin M₁) (iUnion_dpBin_eq_univ hM₁_pos) (hprior.base_bin_pos M₁ hM₁_pos)
  let U_box : Set (EuclideanSpace ℝ (Fin M₁)) :=
    {w | ∀ i : Fin M₁, |w i - w₀ i| ≤ M₃}
  have hU_box_meas : MeasurableSet U_box := by
    have heq : U_box = ⋂ i : Fin M₁, {w : EuclideanSpace ℝ (Fin M₁) | |w i - w₀ i| ≤ M₃} := by
      ext w; simp [U_box]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have heval : Continuous (fun w : EuclideanSpace ℝ (Fin M₁) ↦ w i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isClosed_le (heval.sub continuous_const).abs continuous_const).measurableSet
  have hG_eq_dir : P_p {ω | G ω ∈ E_G} =
      TauCeti.Probability.dirichletMeasure (fun i : Fin M₁ ↦ α_base.real (dpBin M₁ i)) U_box := by
    have hpre : {ω | G ω ∈ E_G} =
        (fun ω ↦ (EuclideanSpace.equiv (Fin M₁) ℝ).symm
          fun i ↦ (G ω).real (dpBin M₁ i)) ⁻¹' U_box := by
      ext ω; simp [E_G, U_box]
    have hG_vec_meas : Measurable (fun ω ↦ (EuclideanSpace.equiv (Fin M₁) ℝ).symm
        fun i ↦ (G ω).real (dpBin M₁ i)) :=
      (EuclideanSpace.equiv (Fin M₁) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun i ↦
          ENNReal.measurable_toReal.comp
            ((Measure.measurable_coe (measurableSet_dpBin M₁ i)).comp hprior.dp.measurable))
    rw [hpre, ← Measure.map_apply hG_vec_meas hU_box_meas, hlaw_G.map_eq]
  have hw₀_pos : ∀ i : Fin M₁, 0 < w₀ i := by
    intro i
    have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
    have hab : ((i : ℝ) / M₁) < (((i : ℝ) + 1) / M₁) :=
      div_lt_div_of_pos_right (by linarith) hM₁_r
    refine intervalIntegral.integral_pos hab
      (q₀.continuous.comp continuous_projUnit).continuousOn
      (fun t _ ↦ (hq₀_pos (projUnit t)).le) ?_
    exact ⟨(((i : ℝ) / M₁) + (((i : ℝ) + 1) / M₁)) / 2,
      Set.Ioo_subset_Icc_self
        (Set.mem_Ioo.mpr ⟨left_lt_add_div_two.mpr hab, add_div_two_lt_right.mpr hab⟩),
      hq₀_pos _⟩
  have hw₀_sum : ∑ i : Fin M₁, w₀ i = 1 := by
    have hM₁_ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁_pos).ne'
    have hsum_int : ∑ i : Fin M₁, w₀ i = ∫ t in (0 : ℝ)..1, q₀ (projUnit t) := by
      simp_rw [w₀, kantorovichWeights_eq_sub_kantorovichCDF, ← Nat.cast_add_one]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        kantorovichCDF q₀ (((j + 1 : ℕ) : ℝ) / M₁) - kantorovichCDF q₀ ((j : ℝ) / M₁))]
      have htele := Finset.sum_range_sub (fun j : ℕ ↦ kantorovichCDF q₀ ((j : ℝ) / M₁)) M₁
      have h1 : (((M₁ : ℕ) : ℝ) / (M₁ : ℝ)) = 1 := div_self hM₁_ne
      have h0 : (((0 : ℕ) : ℝ) / (M₁ : ℝ)) = 0 := by simp
      rw [htele, h1, h0, kantorovichCDF_apply, kantorovichCDF_apply,
        intervalIntegral.integral_same, sub_zero]
    rw [hsum_int]
    simp only [q₀, ContinuousMap.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hτ₀_pos.ne']
  have hG_pos : 0 < P_p {ω | G ω ∈ E_G} := by
    rw [hG_eq_dir]
    exact dirichletMeasure_box_pos (hprior.base_bin_pos M₁ hM₁_pos) hw₀_pos hw₀_sum hM₃_pos
  have hmeas_bd : Measurable (fun ω ↦ bernsteinDirichletSpectral φ_par δ (τ ω) (K ω) (G ω)) :=
    (measurable_bernsteinDirichletSpectral φ_par δ).comp
      ((hprior.τ_meas.prodMk hprior.K_meas).prodMk hprior.dp.measurable)
  change 0 < (P_p.map (fun ω ↦ bernsteinDirichletSpectral φ_par δ (τ ω) (K ω) (G ω))) target
  rw [Measure.map_apply hmeas_bd htarget_meas]
  refine lt_of_lt_of_le ?_ (measure_mono hE_sub)
  rw [hprior.indep E_τ E_K E_G hEτ_meas hEK_meas hEG_meas]
  dsimp only [E_τ, E_K]
  exact ENNReal.mul_pos
    (ne_of_gt (ENNReal.mul_pos (ne_of_gt (hprior.τ_support τ₀ M₂ hτ₀_pos hM₂_pos))
      (ne_of_gt (hprior.K_support M₁ hM₁_pos))))
    (ne_of_gt hG_pos)

/-- Positive prior mass of every sup-norm ball `B(φ₀, r)` in `Θ` (`Proposition 3.2`,
`Appendix C`). -/
theorem proposition_3_2 {Ω_p : Type*} [MeasurableSpace Ω_p]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {φ₀ φ_par : C(I, ℝ)} (hpar : WorkingModelAssumptions φ_par)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hass : Assumption31 φ₀ φ_par δ m M)
    {r : ℝ} (hr : 0 < r) :
    0 < implicitSpectralPrior P_p φ_par δ τ K G
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀ < r} := by
  refine implicitSpectralPrior_ball_pos_of_kantorovich hprior hpar hm hδ0 hδ1
    hass.1 hass.2.1 ?_ hr
  obtain ⟨hφd_pos, hφd_lip, hqu_pos⟩ := priorTilt_pos_and_lip hpar hm hδ0 hδ1 hass.1
  let φ_d : C(I, ℝ) := rpowC φ_par δ
  let q_unnorm : C(I, ℝ) := φ₀ * invC φ_d
  have hqu_lip : IsLip q_unnorm :=
    (proposition_B_1_b hass.2.1 (proposition_B_1_a_inv hφd_lip hφd_pos)).1
  let τ₀ : ℝ := ∫ t in (0 : ℝ)..1, q_unnorm (projUnit t)
  have hτ₀_pos : 0 < τ₀ := intervalIntegral.integral_pos zero_lt_one
    (q_unnorm.continuous.comp continuous_projUnit).continuousOn
    (fun t _ ↦ (hqu_pos (projUnit t)).le)
    ⟨(0 : ℝ), ⟨by norm_num, by norm_num⟩, hqu_pos _⟩
  let q₀ : C(I, ℝ) := τ₀⁻¹ • q_unnorm
  have hq₀_lip : IsLip q₀ := (smul_isLip_and_lipNorm τ₀⁻¹ hqu_lip).1
  refine ⟨1, lipNorm q_unnorm * lipNorm φ_d, hass.2.2, fun k hk ↦ ?_⟩
  let bQ : C(I, ℝ) := bernsteinBetaPoly k (kantorovichWeights q₀ k)
  have hq₀_scale : τ₀ * lipNorm q₀ ≤ lipNorm q_unnorm := by
    have hB := (smul_isLip_and_lipNorm τ₀⁻¹ hqu_lip).2
    rw [abs_of_pos (inv_pos.mpr hτ₀_pos)] at hB
    calc τ₀ * lipNorm q₀ ≤ τ₀ * (τ₀⁻¹ * lipNorm q_unnorm) :=
          mul_le_mul_of_nonneg_left hB hτ₀_pos.le
      _ = lipNorm q_unnorm := mul_inv_cancel_left₀ hτ₀_pos.ne' _
  have hbQ_lip : IsLip bQ := isLip_bernsteinBetaPoly k (kantorovichWeights q₀ k)
  have h1 := (proposition_B_1_b (smul_isLip_and_lipNorm τ₀ hbQ_lip).1 hφd_lip).2
  have h2 := (smul_isLip_and_lipNorm τ₀ hbQ_lip).2
  rw [abs_of_pos hτ₀_pos] at h2
  calc lipNorm ((τ₀ • bQ) * φ_d)
      ≤ lipNorm (τ₀ • bQ) * lipNorm φ_d := h1
    _ ≤ (τ₀ * lipNorm bQ) * lipNorm φ_d :=
        mul_le_mul_of_nonneg_right h2 (lipNorm_nonneg φ_d)
    _ ≤ (τ₀ * lipNorm q₀) * lipNorm φ_d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (proposition_B_3_c hq₀_lip hk) hτ₀_pos.le)
          (lipNorm_nonneg φ_d)
    _ ≤ lipNorm q_unnorm * lipNorm φ_d :=
        mul_le_mul_of_nonneg_right hq₀_scale (lipNorm_nonneg φ_d)

/-- `Remark 3.1(b)`: if `φ₀` and `φ_par` are continuously differentiable on `[0, 1]`, the
Lipschitz condition in `Assumption 3.1` can be weakened to `lipNorm φ₀ < M` for any
`0 ≤ δ ≤ 1` (`Appendix C`). -/
theorem proposition_3_2_of_C1 {Ω_p : Type*} [MeasurableSpace Ω_p]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {φ₀ φ_par φ₀' φ_par' : C(I, ℝ)} (hpar : WorkingModelAssumptions φ_par)
    (hφ₀_c1 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ φ₀ (projUnit t)) (φ₀' (projUnit x)) (Icc 0 1) x)
    (hφpar_c1 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ φ_par (projUnit t)) (φ_par' (projUnit x)) (Icc 0 1) x)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hφ₀_low : ∀ x : I, m < φ₀ x) (hφ₀_lip : lipNorm φ₀ < M)
    {r : ℝ} (hr : 0 < r) :
    0 < implicitSpectralPrior P_p φ_par δ τ K G
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀ < r} := by
  have hφ₀_isLip : IsLip φ₀ :=
    (lipConst_le_of_hasDerivWithinAt_bound (norm_nonneg φ₀') hφ₀_c1 fun x _ ↦
      ContinuousMap.norm_coe_le_norm φ₀' (projUnit x)).1
  refine implicitSpectralPrior_ball_pos_of_kantorovich hprior hpar hm hδ0 hδ1
    hφ₀_low hφ₀_isLip ?_ hr
  have hpar_pos : ∀ x : I, 0 < φ_par x := pos_of_workingModelAssumptions hpar
  obtain ⟨hφd_pos, hφd_lip, hqu_pos⟩ := priorTilt_pos_and_lip hpar hm hδ0 hδ1 hφ₀_low
  let φ_d : C(I, ℝ) := rpowC φ_par δ
  let q_unnorm : C(I, ℝ) := φ₀ * invC φ_d
  have hqu_lip : IsLip q_unnorm :=
    (proposition_B_1_b hφ₀_isLip (proposition_B_1_a_inv hφd_lip hφd_pos)).1
  let τ₀ : ℝ := ∫ t in (0 : ℝ)..1, q_unnorm (projUnit t)
  have hτ₀_pos : 0 < τ₀ := intervalIntegral.integral_pos zero_lt_one
    (q_unnorm.continuous.comp continuous_projUnit).continuousOn
    (fun t _ ↦ (hqu_pos (projUnit t)).le)
    ⟨(0 : ℝ), ⟨by norm_num, by norm_num⟩, hqu_pos _⟩
  let q₀ : C(I, ℝ) := τ₀⁻¹ • q_unnorm
  have hq₀_lip : IsLip q₀ := (smul_isLip_and_lipNorm τ₀⁻¹ hqu_lip).1
  have hφ₀_eq : φ₀ = τ₀ • q₀ * φ_d := by
    ext x
    simp only [q₀, q_unnorm, φ_d, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [invC_apply fun y ↦ (hφd_pos y).ne', mul_inv_cancel_left₀ hτ₀_pos.ne',
      mul_assoc, inv_mul_cancel₀ (hφd_pos x).ne', mul_one]
  let φd'_fun : I → ℝ := fun x ↦ if δ = 0 then 0 else δ * (φ_par x) ^ (δ - 1) * φ_par' x
  have hφd'_cont : Continuous φd'_fun := by
    unfold φd'_fun
    split_ifs with h0
    · exact continuous_const
    · exact (continuous_const.mul (φ_par.continuous.rpow_const fun x ↦
        Or.inl (hpar_pos x).ne')).mul φ_par'.continuous
  let φd' : C(I, ℝ) := ⟨φd'_fun, hφd'_cont⟩
  have hφd_c1 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ φ_d (projUnit t)) (φd' (projUnit x)) (Icc 0 1) x := by
    intro x hx
    by_cases h0 : δ = 0
    · have hconst : (fun t ↦ φ_d (projUnit t)) = fun _ ↦ (1 : ℝ) := by
        funext t; simp [φ_d, h0]
      rw [hconst, show φd' (projUnit x) = 0 by simp [φd', φd'_fun, h0]]
      exact (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt
    · have hd1 := Real.hasDerivAt_rpow_const (p := δ) (Or.inl (hpar_pos (projUnit x)).ne')
      have hd2 := hd1.hasDerivWithinAt.comp x (hφpar_c1 x hx) (fun _ _ ↦ Set.mem_univ _)
      rw [show φd' (projUnit x) = δ * (φ_par (projUnit x)) ^ (δ - 1) * φ_par' (projUnit x) by
        simp [φd', φd'_fun, h0]]
      refine hd2.congr_of_mem (fun t _ ↦ ?_) hx
      simp [φ_d, rpowC_apply_of_pos hpar_pos]
  let q₀' : C(I, ℝ) := τ₀⁻¹ • ((φ₀' * φ_d - φ₀ * φd') * invC (φ_d * φ_d))
  have hq₀_c1 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ q₀ (projUnit t)) (q₀' (projUnit x)) (Icc 0 1) x := by
    intro x hx
    have hdiv := (hφ₀_c1 x hx).div (hφd_c1 x hx) (hφd_pos (projUnit x)).ne'
    have hsm := hdiv.const_mul τ₀⁻¹
    have hval : τ₀⁻¹ * ((φ₀' (projUnit x) * φ_d (projUnit x) -
        φ₀ (projUnit x) * φd' (projUnit x)) / φ_d (projUnit x) ^ 2) = q₀' (projUnit x) := by
      simp only [q₀', ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        smul_eq_mul]
      rw [invC_apply fun y ↦ mul_ne_zero (hφd_pos y).ne' (hφd_pos y).ne', ContinuousMap.mul_apply,
        sq, div_eq_mul_inv]
    rw [hval] at hsm
    refine hsm.congr_of_mem (fun t _ ↦ ?_) hx
    simp only [q₀, q_unnorm, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
    rw [invC_apply fun y ↦ (hφd_pos y).ne', div_eq_mul_inv]
    rfl
  let η : ℝ := M - lipNorm φ₀
  have hη_pos : 0 < η := sub_pos.mpr hφ₀_lip
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (proposition_B_3_b hq₀_c1)
    ((η / 2) / (τ₀ * (lipNorm φ_d + 1))) (by positivity [lipNorm_nonneg φ_d])
  refine ⟨N₀, lipNorm φ₀ + η / 2, by linarith, fun k hk ↦ ?_⟩
  let bQ : C(I, ℝ) := bernsteinBetaPoly k (kantorovichWeights q₀ k)
  have hdiff_lt : τ₀ * lipNorm (q₀ - bQ) * lipNorm φ_d ≤ η / 2 := by
    have h1 := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lipNorm_nonneg _)] at h1
    have hφd_ln : 0 ≤ lipNorm φ_d := lipNorm_nonneg φ_d
    calc τ₀ * lipNorm (q₀ - bQ) * lipNorm φ_d
        ≤ τ₀ * ((η / 2) / (τ₀ * (lipNorm φ_d + 1))) * (lipNorm φ_d + 1) := by gcongr; linarith
      _ = η / 2 := by
          have hne : τ₀ * (lipNorm φ_d + 1) ≠ 0 := by positivity
          field_simp [hne]
  have hsplit : (τ₀ • bQ) * φ_d = φ₀ + ((-τ₀) • (q₀ - bQ)) * φ_d := by
    rw [hφ₀_eq]
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hbQ_lip : IsLip bQ := isLip_bernsteinBetaPoly k (kantorovichWeights q₀ k)
  have hq₀_sub_lip : IsLip (q₀ - bQ) := by
    have heq : q₀ - bQ = q₀ + (-1 : ℝ) • bQ := by
      ext x; simp [sub_eq_add_neg]
    rw [heq]
    exact (add_isLip_and_lipNorm hq₀_lip (smul_isLip_and_lipNorm (-1) hbQ_lip).1).1
  have hsm := smul_isLip_and_lipNorm (-τ₀) hq₀_sub_lip
  have hprod := proposition_B_1_b hsm.1 hφd_lip
  have h1 := (add_isLip_and_lipNorm hφ₀_isLip hprod.1).2
  have h2 := hprod.2
  have h3 := hsm.2
  rw [abs_neg, abs_of_pos hτ₀_pos] at h3
  rw [hsplit]
  calc lipNorm (φ₀ + ((-τ₀) • (q₀ - bQ)) * φ_d)
      ≤ lipNorm φ₀ + lipNorm (((-τ₀) • (q₀ - bQ)) * φ_d) := h1
    _ ≤ lipNorm φ₀ + lipNorm ((-τ₀) • (q₀ - bQ)) * lipNorm φ_d := add_le_add_right h2 _
    _ ≤ lipNorm φ₀ + (τ₀ * lipNorm (q₀ - bQ)) * lipNorm φ_d :=
        add_le_add_right (mul_le_mul_of_nonneg_right h3 (lipNorm_nonneg φ_d)) _
    _ ≤ lipNorm φ₀ + η / 2 := by linarith

private lemma measurableEmbedding_paramSpace_val (m M : ℝ) :
    @MeasurableEmbedding (ParamSpace m M) C(I, ℝ)
      (inferInstance : MeasurableSpace (ParamSpace m M))
      (inferInstance : MeasurableSpace C(I, ℝ))
      (Subtype.val :
        {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x} → C(I, ℝ)) := by
  have hce : @Topology.IsClosedEmbedding (ParamSpace m M) C(I, ℝ)
      (inferInstance : TopologicalSpace (ParamSpace m M))
      (inferInstance : TopologicalSpace C(I, ℝ))
      (Subtype.val :
        {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x} → C(I, ℝ)) :=
    (isClosed_paramSpace_range m M).isClosedEmbedding_subtypeVal
  exact hce.measurableEmbedding

/-- Under `BernsteinDirichletPrior`, the induced prior `implicitSpectralPrior` is a probability
measure on `C([0, 1], ℝ)`. -/
theorem isProbabilityMeasure_implicitSpectralPrior {Ω_p : Type*} [MeasurableSpace Ω_p]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    (φ_par : C(I, ℝ)) (δ : ℝ) :
    IsProbabilityMeasure (implicitSpectralPrior P_p φ_par δ τ K G) := by
  let _ : IsProbabilityMeasure P_p := hprior.isProb
  have hm : Measurable (fun ω ↦ bernsteinDirichletSpectral φ_par δ (τ ω) (K ω) (G ω)) :=
    (measurable_bernsteinDirichletSpectral φ_par δ).comp
      ((hprior.τ_meas.prodMk hprior.K_meas).prodMk hprior.dp.measurable)
  exact ⟨by rw [implicitSpectralPrior, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- When `implicitSpectralPrior` assigns positive mass to `Θ`, `restrictedSpectralPrior` is a
probability measure on `ParamSpace m M` (`Section 3.4.1`). -/
theorem isProbabilityMeasure_restrictedSpectralPrior
    {Pi_C : Measure C(I, ℝ)} [IsFiniteMeasure Pi_C] {m M : ℝ}
    (hΘ_pos : 0 < Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x}) :
    IsProbabilityMeasure (restrictedSpectralPrior Pi_C m M) := by
  have hemb := measurableEmbedding_paramSpace_val m M
  refine ⟨?_⟩
  rw [restrictedSpectralPrior, MeasurableEmbedding.comap_apply hemb]
  have hset : ((Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})⁻¹ • Pi_C)
      (Subtype.val '' (Set.univ : Set (ParamSpace m M))) =
      ((Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})⁻¹ • Pi_C)
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x} := by
    congr 1
    ext φ
    exact ⟨by rintro ⟨ψ, _, rfl⟩; exact ψ.2, fun h ↦ ⟨⟨φ, h⟩, Set.mem_univ _, rfl⟩⟩
  refine hset.trans ?_
  rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (ne_of_gt hΘ_pos) (measure_ne_top Pi_C _)]

theorem restrictedSpectralPrior_ballParam_pos
    {Pi_C : Measure C(I, ℝ)} [IsFiniteMeasure Pi_C] {m M : ℝ}
    (φ₀ : ParamSpace m M) {r : ℝ} (_hr : 0 < r)
    (hball_pos : 0 < Pi_C
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀.1 < r}) :
    0 < restrictedSpectralPrior Pi_C m M (ballParam m M φ₀ r) := by
  have hemb := measurableEmbedding_paramSpace_val m M
  rw [restrictedSpectralPrior, MeasurableEmbedding.comap_apply hemb]
  have hset : ((Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})⁻¹ • Pi_C)
      (Subtype.val '' (ballParam m M φ₀ r : Set (ParamSpace m M))) =
      ((Pi_C {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})⁻¹ • Pi_C)
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀.1 < r} := by
    congr 1
    ext φ
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨ψ.2.1, ψ.2.2, hψ⟩
    · rintro ⟨h1, h2, hdist⟩
      exact ⟨⟨φ, h1, h2⟩, hdist, rfl⟩
  refine lt_of_lt_of_eq ?_ hset.symm
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top Pi_C _)) (ne_of_gt hball_pos)

end PriorPositivity

end Papers.arxiv_2103_01357
