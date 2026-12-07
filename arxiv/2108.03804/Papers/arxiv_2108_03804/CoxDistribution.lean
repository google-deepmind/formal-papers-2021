module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Binomial Line Processes:
   Distance Distributions", arXiv:2108.03804 (v2), https://arxiv.org/abs/2108.03804. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03804.CoxProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Binomial Line Cox Process Distance Distributions and Section III Notes (`arXiv:2108.03804v2`)

Exact void probability, spherical contact distribution, and nearest-point distance cumulative
distribution function (Theorem 2) for a Binomial Line Cox Process (BLCP), together with
genuine-carrier counterexamples for the four statement discrepancies in Section III of
`arXiv:2108.03804v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03804.blcp_voidProb_testDisk_ennreal`,
  `Papers.arxiv_2108_03804.blcp_voidProb_testDisk`,
  `Papers.arxiv_2108_03804.blcp_sphericalContact_testDisk`,
  `Papers.arxiv_2108_03804.cdf_nearestBlcpDist_eq`,
  `Papers.arxiv_2108_03804.cdf_nearestBlcpDist_of_neg`,
  `Papers.arxiv_2108_03804.cdf_nearestBlcpDist_canonical`: exact BLCP void probability, spherical
  contact distribution, and nearest-point distance CDF (`ProbabilityTheory.cdf` of
  `fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support`).
- `Papers.arxiv_2108_03804.printedBandChordIntegral`,
  `Papers.arxiv_2108_03804.printedBandChordIntegral_ne_blcpBandChordIntegral`,
  `Papers.arxiv_2108_03804.printedGeometricSum`,
  `Papers.arxiv_2108_03804.printedGeometricSum_two_lt_binomial`,
  `Papers.arxiv_2108_03804.printedNonTaggedSum`,
  `Papers.arxiv_2108_03804.printedNonTaggedSum_three_lt_binomial`,
  `Papers.arxiv_2108_03804.printedBoundaryChordFactor`,
  `Papers.arxiv_2108_03804.printedBlcpCdf`,
  `Papers.arxiv_2108_03804.printedBlcpCdf_neg_example`: genuine-carrier counterexamples for the
  discrepancies in Section III of `arXiv:2108.03804v2`.

## Source correspondence

- `main.tex` (Section III: unlabelled Theorem 2 at L423–452 and
  its proof at L453–472).

## Formalization notes

In Section III of `arXiv:2108.03804v2`, (i) L417–418 write $\max(0, \min(R, r_k(\theta)))$ rather
than $\max(-R, \min(R, r_k(\theta)))$ on $[-R, R]$; (ii) L432, L466, and L469 write $\lambda_B$
for the 1D Cox intensity $\lambda$; (iii) L468 omits the binomial coefficient $\binom{n_B - 1}{n}$
when conditioning on the number $n$ of lines in the domain band, producing the geometric-series
ratio in L427; and (iv) L426–428 and L436–438 multiply by a boundary-chord factor $\mathcal{P}_C$
that can exceed $1$ and make the printed CDF expression strictly negative. All discrepancies are
documented with concrete counterexamples in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Exact BLCP void probability, spherical contact distribution, and nearest-point CDF -/

section VoidContactAndCdf

private lemma singleLine_expNeg_lintegral {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) (x_t : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ℓ, (ENNReal.expNeg (planarLineIntensity lam ℓ (testDisk x_t t)) : ℝ≥0∞)
        ∂blcpLineLaw R) =
      ENNReal.ofReal
        ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
          (2 * Real.pi * R)) := by
  let g : PlanarLine → ℝ≥0∞ :=
    fun ℓ ↦ (ENNReal.expNeg (planarLineIntensity lam ℓ (testDisk x_t t)) : ℝ≥0∞)
  have hg : Measurable g :=
    (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
      ((Measure.measurable_coe (measurableSet_testDisk x_t t)).comp
        (measurable_planarLineIntensity lam))
  rw [blcpLineLaw_def, lintegral_map hg measurable_hesseLine, blcpCylinderLaw_def,
    lintegral_smul_measure]
  have hcongr : ∫⁻ p in cylinderDomain R, g (hesseLine p.1 p.2) =
      ∫⁻ p in cylinderDomain R,
        ENNReal.ofReal (Real.exp (-lam * chordLength x_t t p.2 p.1)) := by
    refine setLIntegral_congr_fun (measurableSet_cylinderDomain R) fun p hp ↦ ?_
    have hθ := (Set.mem_prod.mp (cylinderDomain_def R ▸ hp)).1
    have hnn : 0 ≤ lam * chordLength x_t t p.2 p.1 :=
      mul_nonneg hlam (chordLength_nonneg x_t t p.2 p.1)
    dsimp [g]
    rw [planarLineIntensity_hesseLine lam hθ.1 hθ.2, lineIntensityMeasure_testDisk hlam ht,
      ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hnn, neg_mul]
    rfl
  have hintD : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-lam * chordLength x_t t p.2 p.1))
      (cylinderDomain R) volume := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * chordLength x_t t p.2 p.1)) := by
      simp only [chordLength_def]; fun_prop
    have hsub : cylinderDomain R ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R := by
      rw [cylinderDomain_def]
      exact Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hintD
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_cylinderDomain_exp_neg_chordLength hR lam x_t ht]
  have hden_pos : 0 < 2 * Real.pi * R := by positivity
  rw [smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div]

private lemma iIndepFun_lintegral_finset_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ≥0∞}
    (hind : ProbabilityTheory.iIndepFun Z P) (hZ : ∀ i, AEMeasurable (Z i) P) (s : Finset ι) :
    (∫⁻ ω, ∏ i ∈ s, Z i ω ∂P) = ∏ i ∈ s, ∫⁻ ω, Z i ω ∂P := by
  let : DecidableEq ι := Classical.decEq ι
  let Z' : ι → Ω → ℝ≥0∞ := fun i ↦ (hZ i).mk (Z i)
  have hZ' : ∀ i, Measurable (Z' i) := fun i ↦ (hZ i).measurable_mk
  have hae_Z : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hZ i).ae_eq_mk
  have hind' : ProbabilityTheory.iIndepFun Z' P := hind.congr hae_Z
  have hind_Z' : ∀ t : Finset ι, (∫⁻ ω, ∏ i ∈ t, Z' i ω ∂P) = ∏ i ∈ t, ∫⁻ ω, Z' i ω ∂P := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hind_pair : ProbabilityTheory.IndepFun (Z' a) (fun ω ↦ ∏ i ∈ t, Z' i ω) P := by
        have hdisj : Disjoint ({a} : Finset ι) t := Finset.disjoint_singleton_left.mpr ha
        have hmeas_prod : Measurable (fun f : t → ℝ≥0∞ ↦ ∏ i : t, f i) :=
          Finset.univ.measurable_prod fun i _ ↦ measurable_pi_apply i
        have h1 := hind'.indepFun_finset ({a} : Finset ι) t hdisj hZ'
        have hcomp := h1.comp
          (φ := fun f : ({a} : Finset ι) → ℝ≥0∞ ↦ f ⟨a, Finset.mem_singleton_self a⟩)
          (ψ := fun f : t → ℝ≥0∞ ↦ ∏ i : t, f i)
          (measurable_pi_apply (X := fun _ : ({a} : Finset ι) ↦ ℝ≥0∞)
            ⟨a, Finset.mem_singleton_self a⟩)
          hmeas_prod
        convert hcomp using 1
        · rfl
        · ext ω
          exact (Finset.prod_attach t (fun i ↦ Z' i ω)).symm
      have hprod_meas : Measurable (fun ω ↦ ∏ i ∈ t, Z' i ω) :=
        Finset.measurable_fun_prod t fun i _ ↦ hZ' i
      change (∫⁻ ω, (Z' a * fun ω ↦ ∏ i ∈ t, Z' i ω) ω ∂P) = _
      rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hZ' a) hprod_meas hind_pair, ih]
  have hcongr_lhs : (∫⁻ ω, ∏ i ∈ s, Z i ω ∂P) = ∫⁻ ω, ∏ i ∈ s, Z' i ω ∂P := by
    refine lintegral_congr_ae ?_
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, Z i ω = Z' i ω :=
      (ae_ball_iff s.countable_toSet).mpr fun i _ ↦ hae_Z i
    exact hall.mono fun ω hω ↦ Finset.prod_congr rfl fun i hi ↦ hω i hi
  have hcongr_rhs : (∏ i ∈ s, ∫⁻ ω, Z i ω ∂P) = ∏ i ∈ s, ∫⁻ ω, Z' i ω ∂P :=
    Finset.prod_congr rfl fun i _ ↦ lintegral_congr_ae (hae_Z i)
  rw [hcongr_lhs, hcongr_rhs, hind_Z' s]

/-- `ℝ≥0∞`-valued void probability of `testDisk x_t t` for any `IsBinomialLineCoxProcess`. -/
theorem blcp_voidProb_testDisk_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine} {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {R lam : ℝ} (hB : IsBinomialLineCoxProcess P Ψ Ξ R lam) (hR : 0 < R) (hlam : 0 ≤ lam)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.voidProb Ξ (testDisk x_t t) =
      ENNReal.ofReal
        (((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
          (2 * Real.pi * R)) ^ n_B) := by
  obtain ⟨hP, hind, hlaw, hCox⟩ := isBinomialLineCoxProcess_iff.mp hB
  rw [hCox.voidProb_eq (measurableSet_testDisk x_t t)]
  let g : PlanarLine → ℝ≥0∞ :=
    fun ℓ ↦ (ENNReal.expNeg (planarLineIntensity lam ℓ (testDisk x_t t)) : ℝ≥0∞)
  have hg : Measurable g :=
    (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
      ((Measure.measurable_coe (measurableSet_testDisk x_t t)).comp
        (measurable_planarLineIntensity lam))
  have hcoe_prod (f : Fin n_B → ℝ≥0) :
      (∏ i : Fin n_B, (f i : ℝ≥0∞)) = ((∏ i : Fin n_B, f i : ℝ≥0) : ℝ≥0∞) := by
    induction (Finset.univ : Finset (Fin n_B)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.prod_insert ha, ENNReal.coe_mul, ih]
  have hprod_eq (ω : Ω) :
      (ENNReal.expNeg (blcpDirectingMeasure lam (Ψ ω) (testDisk x_t t)) : ℝ≥0∞) =
        ∏ i : Fin n_B, g (Ψ ω i) := by
    rw [blcpDirectingMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply _ (measurableSet_testDisk x_t t), tsum_fintype,
      ENNReal.expNeg_sum, hcoe_prod]
  simp_rw [hprod_eq]
  have hind_g : ProbabilityTheory.iIndepFun (fun i ω ↦ g (Ψ ω i)) P :=
    hind.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hZ_ae (i : Fin n_B) : AEMeasurable (fun ω ↦ g (Ψ ω i)) P :=
    hg.comp_aemeasurable (hlaw i).aemeasurable
  rw [iIndepFun_lintegral_finset_prod hind_g hZ_ae Finset.univ]
  have hterm (i : Fin n_B) :
      (∫⁻ ω, g (Ψ ω i) ∂P) =
        ENNReal.ofReal
          ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
            (2 * Real.pi * R)) := by
    rw [← lintegral_map' hg.aemeasurable (hlaw i).aemeasurable, (hlaw i).map_eq,
      singleLine_expNeg_lintegral hR hlam x_t ht]
  have hbase_nn : 0 ≤ (blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R -
      blpDomainArea R x_t t) / (2 * Real.pi * R) := by
    rw [← integral_cylinderDomain_exp_neg_chordLength hR lam x_t ht]
    exact div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hbase_nn]

/-- **Theorem 2 (`arXiv:2108.03804v2`, Section III, real-valued void probability):** For any
BLCP of $n_B$ lines on $\mathcal{D}_R$ ($R > 0$) with 1D intensity $\lambda \ge 0$, the void
probability that no BLCP point lies in $\mathcal{B}((x_t, 0), t)$ ($t \ge 0$) equals
$\left(\frac{\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}
\right)^{n_B}$. -/
theorem blcp_voidProb_testDisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine} {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {R lam : ℝ} (hB : IsBinomialLineCoxProcess P Ψ Ξ R lam) (hR : 0 < R) (hlam : 0 ≤ lam)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (P.voidProb Ξ (testDisk x_t t)).toReal =
      ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
        (2 * Real.pi * R)) ^ n_B := by
  rw [blcp_voidProb_testDisk_ennreal hB hR hlam x_t ht, ENNReal.toReal_ofReal]
  refine pow_nonneg (div_nonneg ?_ (by positivity)) n_B
  rw [← integral_cylinderDomain_exp_neg_chordLength hR lam x_t ht]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- **Theorem 2 (`arXiv:2108.03804v2`, Section III, spherical contact distribution):** For any
BLCP of $n_B$ lines on $\mathcal{D}_R$ ($R > 0$) with 1D intensity $\lambda \ge 0$, the spherical
contact probability at $(x_t, 0)$ for radius $t \ge 0$ equals
$1 - \left(\frac{\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}
\right)^{n_B}$. -/
theorem blcp_sphericalContact_testDisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine} {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {R lam : ℝ} (hB : IsBinomialLineCoxProcess P Ψ Ξ R lam) (hR : 0 < R) (hlam : 0 ≤ lam)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (P.sphericalContact Ξ !₂[x_t, 0] t).toReal =
      1 - ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
        (2 * Real.pi * R)) ^ n_B := by
  obtain ⟨hP, _, _, hCox⟩ := isBinomialLineCoxProcess_iff.mp hB
  have hle : P.voidProb Ξ (testDisk x_t t) ≤ 1 := by
    rw [Measure.voidProb_def]
    exact prob_le_one
  rw [P.sphericalContact_eq_one_sub_voidProb hCox.measurable_left !₂[x_t, 0] t,
    ← testDisk_def, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    blcp_voidProb_testDisk hB hR hlam x_t ht]

private lemma measurable_infDist_support (c : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ Metric.infDist c μ.support) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t < 0
  · have hemp : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | Metric.infDist c μ.support ≤ t} = ∅ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le Metric.infDist_nonneg
    change MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin 2)) | Metric.infDist c μ.support ≤ t}
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at ht
    let r (k : ℕ) : ℝ := t + 1 / ((k : ℝ) + 1)
    have hset_eq : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | Metric.infDist c μ.support ≤ t} =
        {μ : Measure (EuclideanSpace ℝ (Fin 2)) | μ Set.univ = 0} ∪
          ⋂ k : ℕ, {μ : Measure (EuclideanSpace ℝ (Fin 2)) | 0 < μ (Metric.ball c (r k))} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter]
      by_cases hμ0 : μ = 0
      · subst hμ0
        simp [ht]
      · have hne_univ : μ Set.univ ≠ 0 := fun h ↦ hμ0 (Measure.measure_univ_eq_zero.mp h)
        have hsupp_ne : μ.support.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have huniv : μ Set.univ = 0 := by
            have hc := Measure.measure_compl_support (μ := μ)
            rwa [hemp, Set.compl_empty] at hc
          exact hne_univ huniv
        simp only [hne_univ, false_or]
        constructor
        · intro hle k
          have hlt : Metric.infDist c μ.support < r k := by
            have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            dsimp [r]; linarith
          obtain ⟨y, hy_supp, hy_dist⟩ := (Metric.infDist_lt_iff hsupp_ne).1 hlt
          by_contra h0
          push Not at h0
          have h0' : μ (Metric.ball c (r k)) = 0 := le_antisymm h0 bot_le
          exact hy_supp (Filter.eventually_smallSets.mpr
            ⟨Metric.ball c (r k),
              Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_comm]; exact hy_dist)),
              fun s hs ↦ not_lt_of_ge ((measure_mono hs).trans (le_of_eq h0'))⟩)
        · intro hall
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1k : 1 / ((k : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ hkpos]
            have h1 : 1 < ε * (k : ℝ) := by
              rw [mul_comm]
              exact (div_lt_iff₀ hε).1 hk
            nlinarith
          have hpos := hall k
          have hnonempty : (Metric.ball c (r k) ∩ μ.support).Nonempty := by
            by_contra hemp
            have hemp_sub : Metric.ball c (r k) ⊆ μ.supportᶜ :=
              fun y hy hy_supp ↦ hemp ⟨y, hy, hy_supp⟩
            have hle0 : μ (Metric.ball c (r k)) ≤ 0 :=
              (measure_mono hemp_sub).trans (le_of_eq Measure.measure_compl_support)
            exact (not_lt_of_ge hle0) hpos
          obtain ⟨y, hy_ball, hy_supp⟩ := hnonempty
          have hdist : Metric.infDist c μ.support ≤ dist c y :=
            Metric.infDist_le_dist_of_mem hy_supp
          have hball : dist c y < r k := Metric.mem_ball'.1 hy_ball
          dsimp [r] at hball
          linarith
    change MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin 2)) | Metric.infDist c μ.support ≤ t}
    rw [hset_eq]
    exact ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)).union
      (MeasurableSet.iInter fun k ↦
        (Measure.measurable_coe Metric.isOpen_ball.measurableSet) (measurableSet_Ioi))

private lemma ae_cox_univ_eq_top {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Ξ Λ : Ω → Measure X} (hCox : ProbabilityTheory.IsCoxProcess P Ξ Λ)
    (huniv : ∀ ω, Λ ω Set.univ = ∞) :
    ∀ᵐ ω ∂P, Ξ ω Set.univ = ∞ := by
  have hlap := hCox.laplaceFunctional_eq (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [Measure.laplaceFunctional_def, lintegral_const, one_mul, huniv] at hlap
  have hc_ne : (1 : ℝ≥0∞) - (ENNReal.expNeg (1 : ℝ≥0∞) : ℝ≥0∞) ≠ 0 := by
    intro h
    have hle : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (ENNReal.expNeg ((1 : ℝ≥0) : ℝ≥0∞) : ℝ≥0∞) :=
      tsub_eq_zero_iff_le.mp h
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le] at hle
    norm_num at hle
  rw [ENNReal.mul_top hc_ne, ENNReal.expNeg_top, ENNReal.coe_zero, zero_mul] at hlap
  have hm : Measurable (fun ω ↦ (ENNReal.expNeg (Ξ ω Set.univ) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
      ((Measure.measurable_coe MeasurableSet.univ).comp hCox.measurable_left)
  have hae := (lintegral_eq_zero_iff hm).1 hlap
  filter_upwards [hae] with ω hω
  exact ENNReal.expNeg_eq_zero_iff.1 (ENNReal.coe_eq_zero.1 hω)

private lemma infDist_support_le_iff_closedBall_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (huniv : μ Set.univ = ∞) (x_t : ℝ) {t : ℝ}
    (hfin : μ (Metric.ball !₂[x_t, 0] (t + 1)) < ∞)
    (hint : ∀ k : ℕ, ∃ m : ℕ, μ (Metric.ball !₂[x_t, 0] (t + 1 / ((k : ℝ) + 1))) = m) :
    Metric.infDist !₂[x_t, 0] μ.support ≤ t ↔ μ (Metric.closedBall !₂[x_t, 0] t) ≠ 0 := by
  set c := (!₂[x_t, 0] : EuclideanSpace ℝ (Fin 2))
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : μ Set.univ = 0 := by
      have hc := Measure.measure_compl_support (μ := μ)
      rwa [hemp, Set.compl_empty] at hc
    rw [huniv] at h0
    exact ENNReal.top_ne_zero h0
  constructor
  · intro hle hzero
    let B (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball c (t + 1 / ((k : ℝ) + 1))
    have hanti : Antitone B := by
      intro a b hab
      refine Metric.ball_subset_ball ?_
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le ha hb
      linarith
    have hinter : (⋂ k : ℕ, B k) = Metric.closedBall c t := by
      ext y
      simp only [B, Set.mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
      constructor
      · intro hall
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1k : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hkpos]
          have h1 : 1 < ε * (k : ℝ) := by
            rw [mul_comm]
            exact (div_lt_iff₀ hε).1 hk
          nlinarith
        linarith [hall k]
      · intro hy k
        have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hB0_fin : μ (B 0) ≠ ∞ := by
      have h0eq : B 0 = Metric.ball c (t + 1) := by simp [B]
      rw [h0eq]
      exact hfin.ne
    have htend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (Metric.isOpen_ball.measurableSet : MeasurableSet (B k)).nullMeasurableSet)
      hanti ⟨0, hB0_fin⟩
    rw [hinter, hzero] at htend
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds zero_lt_one))
    obtain ⟨m, hm⟩ := hint k₀
    have hm_lt : (m : ℝ≥0∞) < 1 := hm ▸ hk₀ k₀ le_rfl
    have hm0 : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hm_lt)
    have hBk0 : μ (B k₀) = 0 := by rw [hm, hm0, Nat.cast_zero]
    have hlt_rk0 : Metric.infDist c μ.support < t + 1 / ((k₀ : ℝ) + 1) := by
      have hkpos : (0 : ℝ) < 1 / ((k₀ : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, hy_supp, hy_dist⟩ := (Metric.infDist_lt_iff hsupp_ne).1 hlt_rk0
    exact hy_supp (Filter.eventually_smallSets.mpr
      ⟨B k₀, Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_comm]; exact hy_dist)),
        fun s hs ↦ not_lt_of_ge ((measure_mono hs).trans (le_of_eq hBk0))⟩)
  · intro hne
    have hnonempty : (Metric.closedBall c t ∩ μ.support).Nonempty := by
      by_contra hemp
      have hemp_sub : Metric.closedBall c t ⊆ μ.supportᶜ :=
        fun y hy hy_supp ↦ hemp ⟨y, hy, hy_supp⟩
      have hle0 : μ (Metric.closedBall c t) ≤ 0 :=
        (measure_mono hemp_sub).trans (le_of_eq Measure.measure_compl_support)
      exact hne (le_antisymm hle0 bot_le)
    obtain ⟨y, hy_ball, hy_supp⟩ := hnonempty
    exact (Metric.infDist_le_dist_of_mem hy_supp).trans (Metric.mem_closedBall'.1 hy_ball)

/-- **Theorem 2 (`arXiv:2108.03804v2`, Section III, nearest-point distance CDF):** For any BLCP
of $n_B > 0$ lines on $\mathcal{D}_R$ ($R > 0$) with 1D intensity $\lambda > 0$, the cumulative
distribution function `ProbabilityTheory.cdf` of the distance from $(x_t, 0)$ to the nearest
BLCP point equals
$1 - \left(\frac{\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}
\right)^{n_B}$
for every $t \ge 0$. -/
theorem cdf_nearestBlcpDist_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} [NeZero n_B] {Ψ : Ω → Fin n_B → PlanarLine}
    {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {R lam : ℝ} (hB : IsBinomialLineCoxProcess P Ψ Ξ R lam) (hR : 0 < R) (hlam : 0 < lam)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (P.map fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) t =
      1 - ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
        (2 * Real.pi * R)) ^ n_B := by
  obtain ⟨hP, _, _, hCox⟩ := isBinomialLineCoxProcess_iff.mp hB
  have hm : Measurable (fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) :=
    (measurable_infDist_support !₂[x_t, 0]).comp hCox.measurable_left
  have : AEMeasurable (fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) P := hm.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) :=
    inferInstance
  have hae_univ := ae_cox_univ_eq_top hCox fun ω ↦ blcpDirectingMeasure_univ_eq_top hlam (Ψ ω)
  have hae_fin : ∀ᵐ ω ∂P, Ξ ω (Metric.ball !₂[x_t, 0] (t + 1)) < ∞ :=
    hCox.ae_lt_top (Metric.isOpen_ball.measurableSet :
        MeasurableSet (Metric.ball !₂[x_t, 0] (t + 1)))
      (ae_of_all _ fun ω ↦ (measure_mono Metric.ball_subset_closedBall).trans_lt
        (blcpDirectingMeasure_closedBall_lt_top lam (Ψ ω) !₂[x_t, 0] (t + 1)))
  have hae_int : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ m : ℕ,
      Ξ ω (Metric.ball !₂[x_t, 0] (t + 1 / ((k : ℝ) + 1))) = m := by
    rw [ae_all_iff]
    intro k
    exact hCox.ae_exists_eq_natCast
      (Metric.isOpen_ball.measurableSet :
        MeasurableSet (Metric.ball !₂[x_t, 0] (t + 1 / ((k : ℝ) + 1))))
      (ae_of_all _ fun ω ↦ (measure_mono Metric.ball_subset_closedBall).trans_lt
        (blcpDirectingMeasure_closedBall_lt_top lam (Ψ ω) !₂[x_t, 0] (t + 1 / ((k : ℝ) + 1))))
  have hae_iff : ∀ᵐ ω ∂P,
      Metric.infDist !₂[x_t, 0] (Ξ ω).support ≤ t ↔
        Ξ ω (Metric.closedBall !₂[x_t, 0] t) ≠ 0 := by
    filter_upwards [hae_univ, hae_fin, hae_int] with ω hu hf hi
    exact infDist_support_le_iff_closedBall_ne_zero hu x_t hf hi
  have hmeas_eq : P {ω | Metric.infDist !₂[x_t, 0] (Ξ ω).support ≤ t} =
      P {ω | Ξ ω (Metric.closedBall !₂[x_t, 0] t) ≠ 0} :=
    measure_congr hae_iff
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  change (P {ω | Metric.infDist !₂[x_t, 0] (Ξ ω).support ≤ t}).toReal = _
  rw [hmeas_eq, ← Measure.sphericalContact_def]
  exact blcp_sphericalContact_testDisk hB hR hlam.le x_t ht

/-- For $t < 0$, the CDF of the distance from $(x_t, 0)$ to the nearest BLCP point vanishes. -/
theorem cdf_nearestBlcpDist_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine}
    {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {R lam : ℝ} (hB : IsBinomialLineCoxProcess P Ψ Ξ R lam) (x_t : ℝ) {t : ℝ} (ht : t < 0) :
    ProbabilityTheory.cdf (P.map fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) t = 0 := by
  obtain ⟨hP, _, _, hCox⟩ := isBinomialLineCoxProcess_iff.mp hB
  have hm : Measurable (fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) :=
    (measurable_infDist_support !₂[x_t, 0]).comp hCox.measurable_left
  have : AEMeasurable (fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) P := hm.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) :=
    inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    ← measureReal_def]
  have hemp : (fun ω ↦ Metric.infDist !₂[x_t, 0] (Ξ ω).support) ⁻¹' Set.Iic t = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact ht.trans_le Metric.infDist_nonneg
  rw [hemp, measureReal_empty]

/-- Canonical-space specialization of Theorem 2 under `canonicalBlcpMeasure n_B R lam`. -/
theorem cdf_nearestBlcpDist_canonical (n_B : ℕ) [NeZero n_B] {R lam : ℝ} (hR : 0 < R)
    (hlam : 0 < lam) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf
        ((canonicalBlcpMeasure n_B R lam).map fun ω ↦
          Metric.infDist !₂[x_t, 0] (canonicalBlcpProcess n_B ω).support) t =
      1 - ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
        (2 * Real.pi * R)) ^ n_B :=
  cdf_nearestBlcpDist_eq (isBinomialLineCoxProcess_canonicalBlcp n_B hR) hR hlam x_t ht

end VoidContactAndCdf

/-! ### 2. Counterexamples to the printed Section III expressions -/

section SectionIIICounterexamples

/-- Literal transcription of the chord Laplace integral from `arXiv:2108.03804v2` (L417–418,
L432) using lower clipping limit $\max(0, \min(R, r_2(\theta)))$ instead of
$\max(-R, \min(R, r_2(\theta)))$. -/
def printedBandChordIntegral (R lam x_t t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    ∫ r in max 0 (min R (x_t * Real.cos θ - t))..max 0 (min R (x_t * Real.cos θ + t)),
      Real.exp (-lam * chordLength x_t t r θ)

/-- **Counterexample 3a (unclipped negative-$r$ half-band in $\mathcal{T}$):** At $R = 1$,
$\lambda = 1$, $x_t = 0$, $t = 1$, `printedBandChordIntegral 1 1 0 1` integrates only over
$r \in [0, 1]$ rather than $r \in [-1, 1]$, strictly underestimating `blcpBandChordIntegral 1 1 0 1`
by at least $\pi e^{-2} > 0$. -/
theorem printedBandChordIntegral_ne_blcpBandChordIntegral :
    printedBandChordIntegral 1 1 0 1 < blcpBandChordIntegral 1 1 0 1 ∧
      printedBandChordIntegral 1 1 0 1 ≠ blcpBandChordIntegral 1 1 0 1 := by
  rw [blcpBandChordIntegral_eq_iteratedIntegral zero_le_one 1 0 zero_le_one]
  let g : ℝ → ℝ := fun r ↦ Real.exp (-1 * chordLength 0 1 r 0)
  have hg_cont : Continuous g := by
    dsimp only [g]
    simp only [chordLength_def]
    fun_prop
  have hinner_eq (θ : ℝ) :
      (∫ r in clippedLowerR 1 0 1 θ..clippedUpperR 1 0 1 θ,
        Real.exp (-1 * chordLength 0 1 r θ)) =
      (∫ r in (-1 : ℝ)..0, g r) + (∫ r in (0 : ℝ)..1, g r) := by
    have hlo : clippedLowerR 1 0 1 θ = -1 := by
      rw [clippedLowerR_def]; norm_num
    have hhi : clippedUpperR 1 0 1 θ = 1 := by
      rw [clippedUpperR_def]; norm_num
    have hch (r : ℝ) : chordLength 0 1 r θ = chordLength 0 1 r 0 := by
      simp [chordLength_def]
    rw [hlo, hhi]
    simp_rw [hch]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)).symm
  have hprinted_eq : printedBandChordIntegral 1 1 0 1 =
      ∫ _ in (0 : ℝ)..Real.pi, (∫ r in (0 : ℝ)..1, g r) := by
    rw [printedBandChordIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hlo : max (0 : ℝ) (min 1 (0 * Real.cos θ - 1)) = 0 := by norm_num
    have hhi : max (0 : ℝ) (min 1 (0 * Real.cos θ + 1)) = 1 := by norm_num
    have hch (r : ℝ) : chordLength 0 1 r θ = chordLength 0 1 r 0 := by
      simp [chordLength_def]
    rw [hlo, hhi]
    simp_rw [hch]
    rfl
  simp_rw [hinner_eq]
  rw [hprinted_eq, intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, smul_eq_mul]
  have hneg_pos : 0 < ∫ r in (-1 : ℝ)..0, g r := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-2)) volume (-1) 0)
      (hg_cont.intervalIntegrable (-1) 0)
      fun r _ ↦ by
        dsimp [g]
        refine Real.exp_le_exp.mpr ?_
        have hle : chordLength 0 1 r 0 ≤ 2 * 1 := chordLength_le_two_mul zero_le_one r 0
        linarith
    rw [intervalIntegral.integral_const, zero_sub, neg_neg, smul_eq_mul, one_mul] at hmono
    exact lt_of_lt_of_le (Real.exp_pos _) hmono
  have hlt : Real.pi * (∫ r in (0 : ℝ)..1, g r) <
      Real.pi * ((∫ r in (-1 : ℝ)..0, g r) + (∫ r in (0 : ℝ)..1, g r)) := by
    nlinarith [Real.pi_pos]
  exact ⟨hlt, hlt.ne⟩

/-- Literal transcription of the geometric-series factor in `arXiv:2108.03804v2` (L427)
arising from omitting $\binom{n_B - 1}{n}$. -/
def printedGeometricSum (n_B : ℕ) (R lam x_t t : ℝ) : ℝ :=
  (blcpBandChordIntegral R lam x_t t ^ n_B -
      (2 * Real.pi * R - blpDomainArea R x_t t) ^ n_B) /
    (blcpBandChordIntegral R lam x_t t - (2 * Real.pi * R - blpDomainArea R x_t t))

private lemma blcpBandChordIntegral_pos_and_lt_pi :
    0 < blcpBandChordIntegral 1 1 0 (1 / 2) ∧
      blcpBandChordIntegral 1 1 0 (1 / 2) < Real.pi := by
  let S := blpDomainBand 1 0 (1 / 2)
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-1 * chordLength 0 (1 / 2) p.2 p.1)
  have hS_meas : MeasurableSet S := measurableSet_blpDomainBand 1 0 (by norm_num)
  have hS_sub : S ⊆ cylinderDomain 1 := by
    dsimp only [S]; rw [blpDomainBand_def]; exact inter_subset_right
  have hintS : IntegrableOn g S volume := by
    have hcont : Continuous g := by dsimp only [g]; simp only [chordLength_def]; fun_prop
    have hsub_compact : S ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc (-1 : ℝ) 1 := by
      refine hS_sub.trans ?_
      rw [cylinderDomain_def]
      exact Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_compact
  have harea : blpDomainArea 1 0 (1 / 2) = Real.pi := by
    simp only [blpDomainArea_def]
    split_ifs <;> linarith [Real.pi_pos]
  have hvolS : (volume : Measure (ℝ × ℝ)).real S = Real.pi := by
    rw [volume_real_blpDomainBand zero_lt_one 0 (by norm_num), harea]
  have hS_fin : (volume : Measure (ℝ × ℝ)) S ≠ ∞ := by
    refine (measure_mono hS_sub).trans_lt ?_ |>.ne
    rw [cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · have hlow := setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-1)) (hs := hS_fin)) hintS hS_meas
      fun p _ ↦ by
        dsimp [g]
        refine Real.exp_le_exp.mpr ?_
        have hle := chordLength_le_two_mul (x_t := 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) p.2 p.1
        norm_num at hle
        rw [neg_one_mul]
        linarith
    rw [setIntegral_const, smul_eq_mul, mul_comm, hvolS, ← blcpBandChordIntegral_def] at hlow
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) Real.pi_pos) hlow
  · let S₀ : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
    have hS₀_meas : MeasurableSet S₀ := measurableSet_Ico.prod measurableSet_Icc
    have hS₀_sub : S₀ ⊆ S := by
      rintro ⟨θ, r⟩ ⟨hθ, hr⟩
      rw [mem_blpDomainBand_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simp only [Set.mem_Icc] at hr ⊢
      refine ⟨hθ, ?_, ?_⟩
      · have hmax : max (-1 : ℝ) (0 * Real.cos θ - 1 / 2) = -(1 / 2) := by norm_num
        linarith [hr.1]
      · have hmin : min (1 : ℝ) (0 * Real.cos θ + 1 / 2) = 1 / 2 := by norm_num
        linarith [hr.2]
    have hS₀_fin : (volume : Measure (ℝ × ℝ)) S₀ ≠ ∞ :=
      (measure_mono hS₀_sub).trans_lt hS_fin.lt_top |>.ne
    have hvolS₀ : (volume : Measure (ℝ × ℝ)).real S₀ = Real.pi / 2 := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le,
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    have hunion : S₀ ∪ (S \ S₀) = S := Set.union_sdiff_cancel hS₀_sub
    rw [blcpBandChordIntegral_def]
    change ∫ p in S, g p < Real.pi
    rw [← hunion, setIntegral_union disjoint_sdiff_right (hS_meas.diff hS₀_meas)
      (hintS.mono_set hS₀_sub) (hintS.mono_set Set.sdiff_subset)]
    have h1 : ∫ p in S₀, g p ≤ Real.exp (-(1 / 2)) * (Real.pi / 2) := by
      have hm := setIntegral_mono_on (hintS.mono_set hS₀_sub)
        (integrableOn_const (C := Real.exp (-(1 / 2))) (hs := hS₀_fin)) hS₀_meas
        fun p hp ↦ by
          dsimp [g]
          refine Real.exp_le_exp.mpr ?_
          have hr : |p.2| ≤ 1 / 4 := abs_le.mpr hp.2
          have hsq : p.2 ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
          have hch : 1 / 2 ≤ chordLength 0 (1 / 2) p.2 p.1 := by
            rw [chordLength_def]
            have h14 : (1 / 4 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 - (p.2 - 0 * Real.cos p.1) ^ 2) :=
              Real.le_sqrt_of_sq_le (by linarith)
            linarith
          linarith
      rwa [setIntegral_const, smul_eq_mul, hvolS₀, mul_comm] at hm
    have h2 : ∫ p in S \ S₀, g p ≤ 1 * (Real.pi / 2) := by
      have hm := setIntegral_mono_on (hintS.mono_set Set.sdiff_subset)
        (integrableOn_const (C := (1 : ℝ))
          (hs := (measure_mono Set.sdiff_subset).trans_lt hS_fin.lt_top |>.ne))
        (hS_meas.diff hS₀_meas)
        fun p _ ↦ by
          dsimp [g]
          exact Real.exp_le_one_iff.mpr (by nlinarith [chordLength_nonneg 0 (1 / 2) p.2 p.1])
      rw [setIntegral_const, smul_eq_mul,
        measureReal_sdiff hS₀_sub hS₀_meas hS_fin, hvolS, hvolS₀, mul_comm] at hm
      linarith
    have hexp_lt : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [Real.pi_pos]

/-- **Counterexample 3b (omitted binomial coefficient in geometric-series ratio):** At $n_B = 3$,
$R = 1$, $\lambda = 1$, $x_t = 0$, $t = 1/2$, omitting $\binom{n_B - 1}{n} = \binom{2}{1} = 2$
makes `printedGeometricSum 3 1 1 0 (1 / 2)` strictly smaller than the true binomial sum
$(\mathcal{T} + 2\pi R - \mathcal{A}_D)^2$. -/
theorem printedGeometricSum_two_lt_binomial :
    printedGeometricSum 3 1 1 0 (1 / 2) <
      (blcpBandChordIntegral 1 1 0 (1 / 2) + 2 * Real.pi * 1 -
        blpDomainArea 1 0 (1 / 2)) ^ 2 := by
  obtain ⟨hT_pos, hT_lt_pi⟩ := blcpBandChordIntegral_pos_and_lt_pi
  have harea : blpDomainArea 1 0 (1 / 2) = Real.pi := by
    simp only [blpDomainArea_def]
    split_ifs <;> linarith [Real.pi_pos]
  set T := blcpBandChordIntegral 1 1 0 (1 / 2)
  set B := 2 * Real.pi * 1 - blpDomainArea 1 0 (1 / 2)
  have hB : B = Real.pi := by dsimp [B]; rw [harea]; ring
  have hne : T - B ≠ 0 := by linarith
  have hrhs : (blcpBandChordIntegral 1 1 0 (1 / 2) + 2 * Real.pi * 1 -
      blpDomainArea 1 0 (1 / 2)) ^ 2 = (T + B) ^ 2 := by
    dsimp [T, B]; ring
  rw [hrhs, printedGeometricSum]
  change (T ^ 3 - B ^ 3) / (T - B) < (T + B) ^ 2
  have hfac : T ^ 3 - B ^ 3 = (T - B) * (T ^ 2 + T * B + B ^ 2) := by ring
  rw [hfac, mul_div_cancel_left₀ _ hne]
  nlinarith [Real.pi_pos]

/-- Literal transcription of the un-summed conditioning expression in `arXiv:2108.03804v2`
(L468–469) without the binomial coefficient $\binom{n_B - 1}{n}$. -/
def printedNonTaggedSum (n_B : ℕ) (R lam x_t t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range n_B,
    (blpDomainArea R x_t t / (2 * Real.pi * R)) ^ n *
      (1 - blpDomainArea R x_t t / (2 * Real.pi * R)) ^ (n_B - n - 1) *
      (blcpBandChordIntegral R lam x_t t / blpDomainArea R x_t t) ^ n

/-- **Counterexample 3c (omitted binomial coefficient in L468–469):** At $n_B = 3$, $R = 1$,
$\lambda = 1$, $x_t = 0$, $t = 1/2$, `printedNonTaggedSum 3 1 1 0 (1 / 2)` is strictly less than
the true binomial conditioning sum `blcp_binomial_conditioning_sum 2`. -/
theorem printedNonTaggedSum_three_lt_binomial :
    printedNonTaggedSum 3 1 1 0 (1 / 2) <
      ((blcpBandChordIntegral 1 1 0 (1 / 2) + 2 * Real.pi * 1 -
        blpDomainArea 1 0 (1 / 2)) / (2 * Real.pi * 1)) ^ 2 := by
  rw [← blcp_binomial_conditioning_sum 2 zero_lt_one zero_le_one 0 (by norm_num)]
  obtain ⟨hT_pos, _⟩ := blcpBandChordIntegral_pos_and_lt_pi
  have harea : blpDomainArea 1 0 (1 / 2) = Real.pi := by
    simp only [blpDomainArea_def]
    split_ifs <;> linarith [Real.pi_pos]
  rw [printedNonTaggedSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, harea]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hterm1 : 0 < (Real.pi / (2 * Real.pi * 1)) *
      (1 - Real.pi / (2 * Real.pi * 1)) *
      (blcpBandChordIntegral 1 1 0 (1 / 2) / Real.pi) := by
    have h1 : Real.pi / (2 * Real.pi * 1) = 1 / 2 := by field_simp
    rw [h1]
    positivity
  linarith

/-- Literal transcription of the boundary-chord factor $\mathcal{P}_C(x_t, t)$ from
`arXiv:2108.03804v2` (L436–438). -/
def printedBoundaryChordFactor (R lam x_t t : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2),
      (1 / blpDomainArea R x_t t) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (-lam * chordLength x_t t (boundaryLineOffset x_t t φ θ) θ)

/-- Literal transcription of the printed BLCP nearest-point CDF formula $F_d^{BLCP}(t)$ from
`arXiv:2108.03804v2` (L426–428). -/
def printedBlcpCdf (n_B : ℕ) (R lam x_t t : ℝ) : ℝ :=
  1 - printedBoundaryChordFactor R lam x_t t *
    (1 / (2 * Real.pi * R)) ^ (n_B - 1) *
    printedGeometricSum n_B R lam x_t t

/-- **Counterexample 3d ($\mathcal{P}_C$ factor makes printed CDF strictly negative):** At
$n_B = 2$, $R = 1$, $\lambda = 1$, $x_t = 0$, $t = 1/6$, we have $\mathcal{P}_C \ge 2$ and
`printedBlcpCdf 2 1 1 0 (1 / 6) < 0`. -/
theorem printedBlcpCdf_neg_example :
    printedBlcpCdf 2 1 1 0 (1 / 6) < 0 := by
  have harea : blpDomainArea 1 0 (1 / 6) = Real.pi / 3 := by
    simp only [blpDomainArea_def]
    split_ifs <;> linarith [Real.pi_pos]
  have hexp_ge : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
    have h1 := Real.add_one_le_exp (-(1 / 3 : ℝ))
    linarith
  have hPC : 2 ≤ printedBoundaryChordFactor 1 1 0 (1 / 6) := by
    rw [printedBoundaryChordFactor, harea]
    have hinner (φ : ℝ) : (2 / 3 : ℝ) * Real.pi ≤
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (-1 * chordLength 0 (1 / 6) (boundaryLineOffset 0 (1 / 6) φ θ) θ) := by
      have hcont : Continuous (fun θ : ℝ ↦
          Real.exp (-1 * chordLength 0 (1 / 6) (boundaryLineOffset 0 (1 / 6) φ θ) θ)) := by
        simp only [chordLength_def, boundaryLineOffset_def]
        fun_prop
      have hm := intervalIntegral.integral_mono_on Real.pi_pos.le
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (2 / 3 : ℝ)) volume 0 Real.pi)
        (hcont.intervalIntegrable 0 Real.pi)
        fun θ _ ↦ by
          refine hexp_ge.trans (Real.exp_le_exp.mpr ?_)
          have hle := chordLength_le_two_mul (x_t := 0) (by norm_num : (0 : ℝ) ≤ 1 / 6)
            (boundaryLineOffset 0 (1 / 6) φ θ) θ
          norm_num at hle
          rw [neg_one_mul]
          linarith
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hm
    have hmid (φ : ℝ) : 2 ≤ (1 / (Real.pi / 3)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (-1 * chordLength 0 (1 / 6) (boundaryLineOffset 0 (1 / 6) φ θ) θ) := by
      have h1 : (1 / (Real.pi / 3)) * ((2 / 3 : ℝ) * Real.pi) = 2 := by
        field_simp [Real.pi_pos.ne']
      calc (2 : ℝ) = (1 / (Real.pi / 3)) * ((2 / 3 : ℝ) * Real.pi) := h1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinner φ) (by positivity)
    have houter_cont : Continuous (fun φ : ℝ ↦ (1 / (Real.pi / 3)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (-1 * chordLength 0 (1 / 6) (boundaryLineOffset 0 (1 / 6) φ θ) θ)) := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 Real.pi)
      simp only [chordLength_def, boundaryLineOffset_def]
      fun_prop
    have houter := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume (Real.pi / 2) (3 * Real.pi / 2))
      (houter_cont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))
      fun φ _ ↦ hmid φ
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring] at houter
    calc (2 : ℝ) = (1 / Real.pi) * (Real.pi * 2) := by field_simp [Real.pi_pos.ne']
      _ ≤ (1 / Real.pi) * ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2),
          (1 / (Real.pi / 3)) * ∫ θ in (0 : ℝ)..Real.pi,
            Real.exp (-1 * chordLength 0 (1 / 6) (boundaryLineOffset 0 (1 / 6) φ θ) θ) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
  have hT_nonneg : 0 ≤ blcpBandChordIntegral 1 1 0 (1 / 6) :=
    blcpBandChordIntegral_nonneg 1 1 0 (1 / 6)
  have hT_le : blcpBandChordIntegral 1 1 0 (1 / 6) ≤ Real.pi / 3 := by
    rw [← harea]
    exact blcpBandChordIntegral_le_area zero_lt_one zero_le_one 0 (by norm_num)
  set T := blcpBandChordIntegral 1 1 0 (1 / 6)
  set B := 2 * Real.pi * 1 - blpDomainArea 1 0 (1 / 6)
  have hB : B = 5 * Real.pi / 3 := by dsimp [B]; rw [harea]; ring
  have hne : T - B ≠ 0 := by linarith [Real.pi_pos]
  have hgeom : printedGeometricSum 2 1 1 0 (1 / 6) = T + B := by
    rw [printedGeometricSum]
    change (T ^ 2 - B ^ 2) / (T - B) = T + B
    have hfac : T ^ 2 - B ^ 2 = (T - B) * (T + B) := by ring
    rw [hfac, mul_div_cancel_left₀ _ hne]
  rw [printedBlcpCdf, hgeom]
  simp only [one_div]
  have hTB : 5 * Real.pi / 3 ≤ T + B := by linarith
  have hprod : (5 / 6 : ℝ) ≤ (2 * Real.pi * 1)⁻¹ * (T + B) := by
    have h1 : (2 * Real.pi * 1)⁻¹ * (5 * Real.pi / 3) = 5 / 6 := by
      field_simp [Real.pi_pos.ne']
      norm_num
    calc (5 / 6 : ℝ) = (2 * Real.pi * 1)⁻¹ * (5 * Real.pi / 3) := h1.symm
      _ ≤ (2 * Real.pi * 1)⁻¹ * (T + B) :=
        mul_le_mul_of_nonneg_left hTB (by positivity)
  nlinarith

end SectionIIICounterexamples

end Papers.arxiv_2108_03804
