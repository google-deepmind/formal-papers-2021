module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06052.NormBasedSAS

/-!
# Genuine-Carrier Counterexamples and Hypothesis Sharpness for Probabilistic Scaling

Explicit low-dimensional counterexamples on genuine Euclidean, probability, and
chance-constrained set carriers establishing the sharpness of the closedness and convexity
hypotheses on the design parameter domain $\Theta$, the unconditional implication formulation of the
random-set scaling property when the order statistic can vanish, the implicit
$\Theta = \mathbb{R}^{n_\theta}$ specialization in Section 6 norm-based scaling and candidate
design, full row rank (`Function.Surjective H.mulVec`) in the zero-scaling interior criterion, and
origin-star-shapedness of the candidate shape $\mathbb{S}$ for nonconvex binary performance
specifications, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06052.counterexample_open_domain_scaling`: open bounded convex parameter
  domain $\Theta \cong (-1, 1)$ where no greatest feasible scaling radius exists, the supremum
  scaling factor is $2$, and the scaled approximating set escapes $\Theta$, giving containment
  probability $0 < 1 - \delta$.
- `Papers.arxiv_2101_06052.counterexample_nonconvex_domain_infinite_scaling`: closed discrete
  parameter domain $\Theta \cong \mathbb{Z}$ and compact convex singleton shape
  $\mathbb{S} = \{1\}$ where every integer scaling radius is feasible so the scaling factor is
  $\infty$, yet the ray $\theta_c \oplus \infty \mathbb{S}$ contains $1 / 2 \notin \Theta$, giving
  containment probability $0 < 1 - \delta$.
- `Papers.arxiv_2101_06052.counterexample_property1_conditional_probability`: closed convex
  domain $\Theta = \mathbb{R}$, compact convex symmetric shape $\mathbb{B}_\infty^1 = [-1, 1]$,
  and two-point uncertainty law where the positive-scaling event $\{\bar\gamma > 0\}$ has positive
  probability $1 / 4$, the joint event $\{\bar\gamma > 0 \wedge \mathbb{P}(\mathbb{S}(\bar\gamma)
  \nsubseteq \mathbb{X}) \le \varepsilon\}$ is empty (conditional probability $0 < 1 - \delta$),
  whereas the unconditional implication event holds with probability $3 / 4 \ge 1 - \delta$.
- `Papers.arxiv_2101_06052.counterexample_binary_extension_non_starShaped`: closed convex domain
  $\Theta = \mathbb{R}$, compact convex non-origin-containing shape $\mathbb{S} \cong [1, 2]$, and
  closed $\{0, 1\}$-valued performance specification where the sample order statistic fails to
  produce a valid $\varepsilon$-chance-constrained inner approximation on every sample path
  (containment probability $0 < 1 - \delta$).
- `Papers.arxiv_2101_06052.counterexample_norm_scaling_proper_domain`: closed convex proper
  domain $\Theta \cong [-1, 1] \subset \mathbb{R}$ with $\theta_c = 0 \in \mathrm{int}\,\mathbb{X}$,
  surjective $H = [2]$, and $F = [1], g = [4]$ refuting both Theorem 2's closed-form equality
  (`scalingFactor = 1 / 2 ≠ 2 = normScalingFactor`) and Section 6.2's candidate equivalence.
- `Papers.arxiv_2101_06052.counterexample_norm_zero_scaling_non_surjective`: unconstrained
  domain $\Theta = \mathbb{R}^2$ with $s = n_\theta = 2$, nonzero non-surjective
  $H = \mathrm{diag}(0, 1)$, and $F = I_2, g = [0, 1]$ where $\theta_c = 0 \notin \mathrm{int}\,
  \mathbb{X}$ yet `scalingFactor = normScalingFactor = 1 ≠ 0`.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
- Section 2 (`203`) and Section 4 (`659-689`, ``, ``;
  `740-745`, ``): `counterexample_open_domain_scaling`.
- Section 2 (`203`), Section 4 (`674-689`, ``), and Section 6 (`858-862`,
  ``, `\eqref{gammaell}`): `counterexample_nonconvex_domain_infinite_scaling`.
- Appendix A.2 (`1134-1142`, ``):
  `counterexample_property1_conditional_probability`.
- Section 8 (`1028-1050`, ``, `\eqref{spec}`):
  `counterexample_binary_extension_non_starShaped`.
- Section 2 (`203, 229`), Section 6 (`850-866, 895-903`), and Appendix A.3 (`1173-1176`):
  `counterexample_norm_scaling_proper_domain`.
- Section 6 (`840, 867-868`): `counterexample_norm_zero_scaling_non_surjective`.

## Formalization Notes

Documents compiling genuine-carrier counterexamples for six tacit or ambiguous hypotheses in
`arXiv:2101.06052v2` (`Prob_scaling_Automatica.tex`):
1. `IsClosed Θ` in Definition 3 (``, `659-667`), Theorem 1
   (``, `674-689`), and Corollary 1 (``, `740-745`),
   since Section 2 (`203`) only specifies $\Theta \subseteq \mathbb{R}^{n_\theta}$: see
   `counterexample_open_domain_scaling`.
2. `Convex ℝ Θ` in Theorem 1 (``, `674-689`) and Corollary 1
   (``, `740-745`) when $\gamma(w) = \infty$ (explicitly permitted by
   Theorem 2, `\eqref{gammaell}`, `858-862`): see
   `counterexample_nonconvex_domain_infinite_scaling`.
3. Conditional-probability versus material-implication reading of ``suppose $\bar\gamma =
   \gamma_{1+r:N} > 0$'' in Property 1 (``, `1134-1142`): see
   `counterexample_property1_conditional_probability`.
4. Origin-star-shapedness ($0 \in \mathbb{S}$ for convex $\mathbb{S}$) in Section 8's nonconvex
   binary performance extension (``, `1028-1050`): see
   `counterexample_binary_extension_non_starShaped`.
5. Implicit specialization $\Theta = \mathbb{R}^{n_\theta}$ in Theorem 2 (``,
   `850-866`), Section 6.2 (`895-903`), and Appendix A.3 (`1173-1176`): see
   `counterexample_norm_scaling_proper_domain`.
6. Full row rank (`Function.Surjective H.mulVec`) for the zero-scaling interior criterion
   (`840, 867-868`): see `counterexample_norm_zero_scaling_non_surjective`.
-/

public section

namespace Papers.arxiv_2101_06052

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### One-Dimensional Euclidean and Order-Statistic Helpers -/

private lemma fin1_eq_vecCons (θ : Fin 1 → ℝ) : θ = ![θ 0] := by
  ext i; fin_cases i; rfl

private lemma mem_image_vecCons_iff {A : Set ℝ} {θ : Fin 1 → ℝ} :
    θ ∈ (fun t : ℝ ↦ ![t]) '' A ↔ θ 0 ∈ A :=
  ⟨by rintro ⟨t, ht, rfl⟩; exact ht, fun h ↦ ⟨θ 0, h, (fin1_eq_vecCons θ).symm⟩⟩

private lemma convex_image_vecCons {A : Set ℝ} (hA : Convex ℝ A) :
    Convex ℝ ((fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' A) := by
  intro x hx y hy a b ha hb hab
  rw [mem_image_vecCons_iff] at hx hy ⊢
  exact hA hx hy ha hb hab

private lemma isCompact_image_vecCons {A : Set ℝ} (hA : IsCompact A) :
    IsCompact ((fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' A) :=
  hA.image (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

private lemma orderStatistic_fin1 {α : Type*} [LinearOrder α] (k : Fin 1) (x : Fin 1 → α) :
    TauCeti.orderStatistic k x = x 0 := by
  rw [TauCeti.orderStatistic_def, Subsingleton.elim (Tuple.sort x k) 0]

private lemma pi_fin1_measureReal_eq {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {B : Set 𝒲} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → 𝒲 | ω 0 ∈ B} = P.real B :=
  (measurePreserving_eval (fun _ : Fin 1 ↦ P) (0 : Fin 1)).hasLaw.measureReal_eq hB

/-! ### Open Parameter Domain Counterexample -/

/-- Counterexample showing that without `IsClosed Θ`, an open bounded convex parameter domain
`Θ = (-1, 1)` and compact convex origin-symmetric shape `𝕊 = [-1/2, 1/2] ⊆ Θ` admit no greatest
feasible scaling radius, have supremum scaling factor `2`, and fail the `(1 - δ)`
chance-constrained inner-approximation bound because the boundary point `![1]` escapes `Θ`. -/
theorem counterexample_open_domain_scaling :
    let Θ : Set (Fin 1 → ℝ) := (fun t : ℝ ↦ ![t]) '' Set.Ioo (-1) 1
    let θc : Fin 1 → ℝ := ![0]
    let 𝕊 : Set (Fin 1 → ℝ) := (fun t : ℝ ↦ ![t]) '' Set.Icc (-1 / 2) (1 / 2)
    let F : Unit → Fin 1 → Fin 1 → ℝ := fun _ _ ↦ ![0]
    let g : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let P : Measure Unit := Measure.dirac ()
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let r' : Fin 1 := ⟨0, by decide⟩
    IsProbabilityMeasure P ∧
      Convex ℝ Θ ∧
      𝕊 ⊆ Θ ∧
      IsCompact 𝕊 ∧
      Convex ℝ 𝕊 ∧
      (0 : Fin 1 → ℝ) ∈ 𝕊 ∧
      violationProb P F g θc = 0 ∧
      θc ∈ chanceConstrainedSet P Θ F g ε ∧
      ChanceConstrained.binomialCdf 0 1 ε ≤ δ ∧
      (¬ ∃ r₀ : ℝ≥0, IsGreatest {r : ℝ≥0 | scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g ()} r₀) ∧
      scalingFactor Θ 𝕊 θc F g () = ((2 : ℝ≥0) : ℝ≥0∞) ∧
      ![1] ∈ extScalableSAS θc 𝕊 ((2 : ℝ≥0) : ℝ≥0∞) ∧
      ![1] ∉ Θ ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            chanceConstrainedSet P Θ F g ε} = 0 ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            chanceConstrainedSet P Θ F g ε} < 1 - δ := by
  intro Θ θc 𝕊 F g P ε δ r'
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hΘ_conv : Convex ℝ Θ := convex_image_vecCons (convex_Ioo (-1) 1)
  have h𝕊_sub : 𝕊 ⊆ Θ := fun θ hθ ↦ by
    rw [mem_image_vecCons_iff] at hθ ⊢
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h𝕊_comp : IsCompact 𝕊 := isCompact_image_vecCons isCompact_Icc
  have h𝕊_conv : Convex ℝ 𝕊 := convex_image_vecCons (convex_Icc (-1 / 2) (1 / 2))
  have h0_mem : (0 : Fin 1 → ℝ) ∈ 𝕊 := mem_image_vecCons_iff.mpr ⟨by norm_num, by norm_num⟩
  have hviol : violationProb P F g θc = 0 := by
    rw [violationProb_def]
    have hemp : {w : Unit | ¬ ∀ ℓ : Fin 1, dotProduct (F w ℓ) θc ≤ g w ℓ} = ∅ := by
      ext w; simp [F, g, θc]
    rw [hemp, measureReal_empty]
  have hθc_Θ : θc ∈ Θ := mem_image_vecCons_iff.mpr ⟨by norm_num [θc], by norm_num [θc]⟩
  have hθc_ccs : θc ∈ chanceConstrainedSet P Θ F g ε :=
    mem_chanceConstrainedSet_iff.mpr ⟨hθc_Θ, by linarith [show (0 : ℝ) ≤ ε by norm_num [ε]]⟩
  have hBin : ChanceConstrained.binomialCdf 0 1 ε ≤ δ := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num [ε, δ]
  have hfeas_iff : ∀ r : ℝ≥0,
      scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g () ↔ r < (2 : ℝ≥0) := fun r ↦ by
    constructor
    · intro hsub
      have hs : (![1 / 2] : Fin 1 → ℝ) ∈ 𝕊 :=
        mem_image_vecCons_iff.mpr ⟨by norm_num, by norm_num⟩
      have hmem := (mem_scenarioSet_iff.mp
        (hsub (mem_scalableSAS_iff.mpr ⟨![1 / 2], hs, rfl⟩))).1
      rw [mem_image_vecCons_iff] at hmem
      have hlt : (r : ℝ) * (1 / 2) < 1 := by simpa [θc] using hmem.2
      rw [← NNReal.coe_lt_coe, NNReal.coe_ofNat]; linarith
    · intro hr θ hθ
      rcases mem_scalableSAS_iff.mp hθ with ⟨s, hs, rfl⟩
      rw [mem_image_vecCons_iff] at hs
      rw [mem_scenarioSet_iff, mem_image_vecCons_iff]
      have hr_nn : (0 : ℝ) ≤ r := r.coe_nonneg
      have hr_lt : (r : ℝ) < 2 := NNReal.coe_lt_coe.mpr hr
      refine ⟨⟨?_, ?_⟩, fun ℓ ↦ by fin_cases ℓ; simp [F, g]⟩
      · simp only [θc, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, zero_add, smul_eq_mul]
        nlinarith [hs.1, hs.2]
      · simp only [θc, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, zero_add, smul_eq_mul]
        nlinarith [hs.1, hs.2]
  have hno_max :
      ¬ ∃ r₀ : ℝ≥0, IsGreatest {r : ℝ≥0 | scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g ()} r₀ := by
    rintro ⟨r₀, hr₀_mem, hr₀_ub⟩
    have hr₀_lt : (r₀ : ℝ) < 2 := NNReal.coe_lt_coe.mpr ((hfeas_iff r₀).mp hr₀_mem)
    let r₁ : ℝ≥0 := ⟨((r₀ : ℝ) + 2) / 2, by positivity⟩
    have hr₁_mem : scalableSAS θc 𝕊 r₁ ⊆ scenarioSet Θ F g () :=
      (hfeas_iff r₁).mpr (NNReal.coe_lt_coe.mp (show ((r₀ : ℝ) + 2) / 2 < 2 by linarith))
    have hle : ((r₀ : ℝ) + 2) / 2 ≤ r₀ := NNReal.coe_le_coe.mpr (hr₀_ub hr₁_mem)
    linarith
  have hθc_scen : θc ∈ scenarioSet Θ F g () :=
    mem_scenarioSet_iff.mpr ⟨hθc_Θ, fun ℓ ↦ by fin_cases ℓ; simp [F, g]⟩
  have hscale : scalingFactor Θ 𝕊 θc F g () = ((2 : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm ?_ ?_
    · rw [scalingFactor_eq_iSup_of_mem hθc_scen]
      exact iSup₂_le fun r hr ↦ ENNReal.coe_le_coe.mpr ((hfeas_iff r).mp hr).le
    · by_contra! hlt
      lift scalingFactor Θ 𝕊 θc F g () to ℝ≥0 using
        (hlt.trans (ENNReal.coe_lt_top)).ne with s hs
      have hs_lt : (s : ℝ) < 2 := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
      let r₁ : ℝ≥0 := ⟨((s : ℝ) + 2) / 2, by positivity⟩
      have hr₁_feas : scalableSAS θc 𝕊 r₁ ⊆ scenarioSet Θ F g () :=
        (hfeas_iff r₁).mpr (NNReal.coe_lt_coe.mp (show ((s : ℝ) + 2) / 2 < 2 by linarith))
      have hle := hs ▸ le_scalingFactor_of_subset hθc_scen hr₁_feas
      have hle_real : ((s : ℝ) + 2) / 2 ≤ s :=
        NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)
      linarith
  have h1_mem_ext : ![1] ∈ extScalableSAS θc 𝕊 ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [extScalableSAS_coe, mem_scalableSAS_iff]
    refine ⟨![1 / 2], mem_image_vecCons_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i; simp [θc]
  have h1_notMem_Θ : ![1] ∉ Θ := by
    rw [mem_image_vecCons_iff]; simp
  have hevent_empty : {ω : Fin 1 → Unit |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          chanceConstrainedSet P Θ F g ε} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [orderStatistic_fin1, Subsingleton.elim (ω 0) (), hscale]
    intro hsub
    exact h1_notMem_Θ (mem_chanceConstrainedSet_iff.mp (hsub h1_mem_ext)).1
  have hprob_zero : (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          chanceConstrainedSet P Θ F g ε} = 0 := by
    rw [hevent_empty, measureReal_empty]
  exact ⟨hP, hΘ_conv, h𝕊_sub, h𝕊_comp, h𝕊_conv, h0_mem, hviol, hθc_ccs, hBin, hno_max, hscale,
    h1_mem_ext, h1_notMem_Θ, hprob_zero, by rw [hprob_zero]; norm_num [δ]⟩

/-! ### Closed Nonconvex Domain Infinite-Scaling Counterexample -/

private lemma isClosed_int_cast_range : IsClosed {t : ℝ | ∃ z : ℤ, t = (z : ℝ)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  let k : ℤ := ⌊t⌋
  have hk_lt : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun heq ↦ ht ⟨k, heq.symm⟩
  have ht_lt : t < ((k + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one t
  refine ⟨Set.Ioo (k : ℝ) ((k + 1 : ℤ) : ℝ), ?_, isOpen_Ioo, ⟨hk_lt, ht_lt⟩⟩
  rintro y ⟨hy1, hy2⟩ ⟨z, rfl⟩
  have hz1 : k < z := Int.cast_lt.mp hy1
  have hz2 : z < k + 1 := Int.cast_lt.mp hy2
  omega

/-- Counterexample showing that without `Convex ℝ Θ`, a closed discrete parameter domain
`Θ = ℤ` and compact convex singleton shape `𝕊 = {![1]} ⊆ Θ` yield an infinite realization scaling
factor `⊤`, while `![1 / 2] ∈ extScalableSAS θc 𝕊 ⊤ \ Θ` forces the inner-approximation event to
have probability `0 < 1 - δ`. -/
theorem counterexample_nonconvex_domain_infinite_scaling :
    let Θ : Set (Fin 1 → ℝ) := {θ : Fin 1 → ℝ | ∃ z : ℤ, θ = ![(z : ℝ)]}
    let θc : Fin 1 → ℝ := ![0]
    let 𝕊 : Set (Fin 1 → ℝ) := {![1]}
    let F : Unit → Fin 1 → Fin 1 → ℝ := fun _ _ ↦ ![0]
    let g : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let P : Measure Unit := Measure.dirac ()
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let r' : Fin 1 := ⟨0, by decide⟩
    IsProbabilityMeasure P ∧
      IsClosed Θ ∧
      𝕊 ⊆ Θ ∧
      IsCompact 𝕊 ∧
      Convex ℝ 𝕊 ∧
      violationProb P F g θc = 0 ∧
      θc ∈ chanceConstrainedSet P Θ F g ε ∧
      ChanceConstrained.binomialCdf 0 1 ε ≤ δ ∧
      scalingFactor Θ 𝕊 θc F g () = ⊤ ∧
      ![(1 / 2 : ℝ)] ∈ extScalableSAS θc 𝕊 ⊤ ∧
      ![(1 / 2 : ℝ)] ∉ Θ ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            chanceConstrainedSet P Θ F g ε} = 0 ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            chanceConstrainedSet P Θ F g ε} < 1 - δ := by
  intro Θ θc 𝕊 F g P ε δ r'
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hΘ_eq : Θ = (fun θ : Fin 1 → ℝ ↦ θ 0) ⁻¹' {t : ℝ | ∃ z : ℤ, t = (z : ℝ)} := by
    ext θ; simp only [Θ, mem_ofPred_eq, mem_preimage]
    exact ⟨by rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩,
      by rintro ⟨z, hz⟩; exact ⟨z, (fin1_eq_vecCons θ).trans (by rw [hz])⟩⟩
  have hΘ_closed : IsClosed Θ := hΘ_eq ▸ isClosed_int_cast_range.preimage (continuous_apply 0)
  have h𝕊_sub : 𝕊 ⊆ Θ := by
    rintro _ rfl; exact ⟨1, by ext i; fin_cases i; simp⟩
  have h𝕊_comp : IsCompact 𝕊 := isCompact_singleton
  have h𝕊_conv : Convex ℝ 𝕊 := convex_singleton ![1]
  have hviol : violationProb P F g θc = 0 := by
    rw [violationProb_def]
    have hemp : {w : Unit | ¬ ∀ ℓ : Fin 1, dotProduct (F w ℓ) θc ≤ g w ℓ} = ∅ := by
      ext w; simp [F, g, θc]
    rw [hemp, measureReal_empty]
  have hθc_Θ : θc ∈ Θ := ⟨0, by ext i; fin_cases i; simp [θc]⟩
  have hθc_ccs : θc ∈ chanceConstrainedSet P Θ F g ε :=
    mem_chanceConstrainedSet_iff.mpr ⟨hθc_Θ, by linarith [show (0 : ℝ) ≤ ε by norm_num [ε]]⟩
  have hBin : ChanceConstrained.binomialCdf 0 1 ε ≤ δ := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num [ε, δ]
  have hθc_scen : θc ∈ scenarioSet Θ F g () :=
    mem_scenarioSet_iff.mpr ⟨hθc_Θ, fun ℓ ↦ by fin_cases ℓ; simp [F, g]⟩
  have hscale_top : scalingFactor Θ 𝕊 θc F g () = ⊤ := by
    by_contra hne
    lift scalingFactor Θ 𝕊 θc F g () to ℝ≥0 using hne with R hR
    let n : ℕ := ⌊(R : ℝ)⌋₊ + 1
    have hn_feas : scalableSAS θc 𝕊 (n : ℝ≥0) ⊆ scenarioSet Θ F g () := by
      intro θ hθ
      rcases mem_scalableSAS_iff.mp hθ with ⟨s, hs, rfl⟩
      rw [mem_singleton_iff] at hs; subst hs
      refine mem_scenarioSet_iff.mpr ⟨⟨(n : ℤ), ?_⟩, fun ℓ ↦ by fin_cases ℓ; simp [F, g]⟩
      ext i; fin_cases i; simp [θc]
    have hle := hR ▸ le_scalingFactor_of_subset hθc_scen hn_feas
    have hle_real : (n : ℝ) ≤ R := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)
    have hlt_real : (R : ℝ) < n := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one (R : ℝ)
    linarith
  have hhalf_mem : ![(1 / 2 : ℝ)] ∈ extScalableSAS θc 𝕊 ⊤ := by
    rw [extScalableSAS_top, mem_iUnion]
    refine ⟨(1 / 2 : ℝ≥0), mem_scalableSAS_iff.mpr ⟨![1], rfl, ?_⟩⟩
    ext i; fin_cases i; norm_num [θc]
  have hhalf_notMem : ![(1 / 2 : ℝ)] ∉ Θ := by
    rintro ⟨z, hz⟩
    have h0 := congr_fun hz 0
    simp only [Matrix.cons_val_zero] at h0
    have hmul : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 2 * z = 1 := Int.cast_inj.mp hmul
    omega
  have hevent_empty : {ω : Fin 1 → Unit |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          chanceConstrainedSet P Θ F g ε} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [orderStatistic_fin1, Subsingleton.elim (ω 0) (), hscale_top]
    intro hsub
    exact hhalf_notMem (mem_chanceConstrainedSet_iff.mp (hsub hhalf_mem)).1
  have hprob_zero : (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Unit |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          chanceConstrainedSet P Θ F g ε} = 0 := by
    rw [hevent_empty, measureReal_empty]
  exact ⟨hP, hΘ_closed, h𝕊_sub, h𝕊_comp, h𝕊_conv, hviol, hθc_ccs, hBin, hscale_top, hhalf_mem,
    hhalf_notMem, hprob_zero, by rw [hprob_zero]; norm_num [δ]⟩

/-! ### Conditional-Probability versus Material-Implication Counterexample -/

/-- Counterexample distinguishing conditional probability given `0 < γBar` from unconditional
material implication `0 < γBar → P{θc ⊕ γBar 𝕊 ⊈ X} ≤ ε` on `Θ = Set.univ` with compact convex
origin-symmetric shape `𝕊 = lpUnitBall 1 ⊤`: the positive-scaling event `Pos` has probability
`1 / 4 > 0`, yet the intersection `{ω ∈ Pos | P{θc ⊕ γBar 𝕊 ⊈ X} ≤ ε}` is empty (conditional
probability `0 < 1 - δ = 1 / 2`), whereas the unconditional implication event has probability
`3 / 4 ≥ 1 - δ`. -/
theorem counterexample_property1_conditional_probability :
    let Θ : Set (Fin 1 → ℝ) := Set.univ
    let θc : Fin 1 → ℝ := ![0]
    let 𝕊 : Set (Fin 1 → ℝ) := lpUnitBall 1 ⊤
    let P : Measure Bool :=
      (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
    let F : Bool → Fin 1 → Fin 1 → ℝ := fun _ _ ↦ ![1]
    let g : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let r' : Fin 1 := ⟨0, by decide⟩
    let Pos : Set (Fin 1 → Bool) := {ω : Fin 1 → Bool |
      0 < TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))}
    IsProbabilityMeasure P ∧
      IsClosed Θ ∧
      Convex ℝ Θ ∧
      Convex ℝ 𝕊 ∧
      (0 : Fin 1 → ℝ) ∈ 𝕊 ∧
      violationProb P F g θc = 0 ∧
      θc ∈ chanceConstrainedSet P Θ F g ε ∧
      ChanceConstrained.binomialCdf 0 1 ε ≤ δ ∧
      scalingFactor Θ 𝕊 θc F g false = 0 ∧
      scalingFactor Θ 𝕊 θc F g true = 1 ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real Pos = 1 / 4 ∧
      {ω ∈ Pos | P.real {w : Bool |
        ¬ extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            scenarioSet Θ F g w} ≤ ε} = ∅ ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω ∈ Pos | P.real {w : Bool |
        ¬ extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
            scenarioSet Θ F g w} ≤ ε} /
          (Measure.pi fun _ : Fin 1 ↦ P).real Pos = 0 ∧
      1 - δ ≤ (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
        0 < TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i)) →
          P.real {w : Bool |
            ¬ extScalableSAS θc 𝕊
              (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
                scenarioSet Θ F g w} ≤ ε} ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
        0 < TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i)) →
          P.real {w : Bool |
            ¬ extScalableSAS θc 𝕊
              (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
                scenarioSet Θ F g w} ≤ ε} = 3 / 4 := by
  intro Θ θc 𝕊 P F g ε δ r' Pos
  have hP : IsProbabilityMeasure P := ⟨by
    suffices (3 / 4 : ℝ≥0∞) + 4⁻¹ = 1 by simp [P, this]
    rw [show (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (4⁻¹ : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add]
    norm_num⟩
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have h𝕊_conv : Convex ℝ 𝕊 := convex_lpUnitBall 1 ⊤
  have h0_𝕊 : (0 : Fin 1 → ℝ) ∈ 𝕊 := zero_mem_lpUnitBall 1 ⊤
  have h1_𝕊 : (![1] : Fin 1 → ℝ) ∈ 𝕊 := by
    rw [mem_lpUnitBall_iff, PiLp.norm_eq_ciSup]; simp
  have hviol : violationProb P F g θc = 0 := by
    rw [violationProb_def]
    have hemp : {w : Bool | ¬ ∀ ℓ : Fin 1, dotProduct (F w ℓ) θc ≤ g w ℓ} = ∅ := by
      ext b; cases b <;> simp [F, g, θc]
    rw [hemp, measureReal_empty]
  have hθc_ccs : θc ∈ chanceConstrainedSet P Θ F g ε :=
    mem_chanceConstrainedSet_iff.mpr ⟨trivial, by linarith [show (0 : ℝ) ≤ ε by norm_num [ε]]⟩
  have hBin : ChanceConstrained.binomialCdf 0 1 ε ≤ δ := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num [ε, δ]
  have hθc_false : θc ∈ scenarioSet Θ F g false :=
    mem_scenarioSet_iff.mpr ⟨trivial, fun ℓ ↦ by fin_cases ℓ; simp [F, g, θc]⟩
  have hθc_true : θc ∈ scenarioSet Θ F g true :=
    mem_scenarioSet_iff.mpr ⟨trivial, fun ℓ ↦ by fin_cases ℓ; simp [F, g, θc]⟩
  have hγ_false : scalingFactor Θ 𝕊 θc F g false = 0 := by
    rw [scalingFactor_eq_iSup_of_mem hθc_false]
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
    have hmem := (mem_scenarioSet_iff.mp (hr (mem_scalableSAS_iff.mpr ⟨![1], h1_𝕊, rfl⟩))).2 0
    have hr0 : (r : ℝ) ≤ 0 := by simpa [F, g, θc] using hmem
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hr0)
  have hsub_true1 : scalableSAS θc 𝕊 1 ⊆ scenarioSet Θ F g true := by
    intro θ hθ
    rcases mem_scalableSAS_iff.mp hθ with ⟨z, hz, rfl⟩
    refine mem_scenarioSet_iff.mpr ⟨trivial, fun ℓ ↦ ?_⟩
    fin_cases ℓ
    have hz0 : z 0 ≤ 1 := (le_abs_self _).trans ((Real.norm_eq_abs (z 0)).symm ▸
      (PiLp.norm_apply_le (WithLp.toLp ⊤ z) 0).trans (mem_lpUnitBall_iff.mp hz))
    simpa [F, g, θc, dotProduct] using hz0
  have hγ_true : scalingFactor Θ 𝕊 θc F g true = 1 := by
    refine le_antisymm ?_ (by simpa using le_scalingFactor_of_subset hθc_true hsub_true1)
    rw [scalingFactor_eq_iSup_of_mem hθc_true]
    refine iSup₂_le fun r hr ↦ ?_
    have hmem := (mem_scenarioSet_iff.mp (hr (mem_scalableSAS_iff.mpr ⟨![1], h1_𝕊, rfl⟩))).2 0
    have hr1 : (r : ℝ) ≤ 1 := by simpa [F, g, θc] using hmem
    simpa using ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hr1)
  have hPos_eq : Pos = {ω : Fin 1 → Bool | ω 0 ∈ ({true} : Set Bool)} := by
    ext ω; simp only [Pos, mem_ofPred_eq, orderStatistic_fin1, mem_singleton_iff]
    cases hω : ω 0 <;> simp [hγ_false, hγ_true]
  have hPos_prob : (Measure.pi fun _ : Fin 1 ↦ P).real Pos = 1 / 4 := by
    rw [hPos_eq, pi_fin1_measureReal_eq P (.of_discrete : MeasurableSet ({true} : Set Bool))]
    simp [P, measureReal_def]
  have hbad1_eq : {w : Bool | ¬ extScalableSAS θc 𝕊 1 ⊆ scenarioSet Θ F g w} = {false} := by
    ext b; cases b
    · simp only [mem_ofPred_eq, mem_singleton_iff, iff_true]
      intro hsub
      have h1_ext : (![1] : Fin 1 → ℝ) ∈ extScalableSAS θc 𝕊 1 := by
        rw [← ENNReal.coe_one, extScalableSAS_coe, mem_scalableSAS_iff]
        exact ⟨![1], h1_𝕊, by ext i; fin_cases i; simp [θc]⟩
      have hle := (mem_scenarioSet_iff.mp (hsub h1_ext)).2 0
      norm_num [F, g, dotProduct] at hle
    · simp only [mem_ofPred_eq, mem_singleton_iff, Bool.true_eq_false, iff_false, not_not]
      rwa [← ENNReal.coe_one, extScalableSAS_coe]
  have hbad1_prob :
      P.real {w : Bool | ¬ extScalableSAS θc 𝕊 1 ⊆ scenarioSet Θ F g w} = 3 / 4 := by
    rw [hbad1_eq]; simp [P, measureReal_def]
  have hinter_empty : {ω ∈ Pos | P.real {w : Bool |
      ¬ extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          scenarioSet Θ F g w} ≤ ε} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hωPos
    have hω_true : ω 0 = true := by rwa [hPos_eq, mem_ofPred_eq, mem_singleton_iff] at hωPos
    rw [orderStatistic_fin1, hω_true, hγ_true, hbad1_prob]
    norm_num [ε]
  have hcond_zero : (Measure.pi fun _ : Fin 1 ↦ P).real {ω ∈ Pos | P.real {w : Bool |
      ¬ extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
          scenarioSet Θ F g w} ≤ ε} / (Measure.pi fun _ : Fin 1 ↦ P).real Pos = 0 := by
    rw [hinter_empty, measureReal_empty, zero_div]
  have himp_eq : {ω : Fin 1 → Bool |
      0 < TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i)) →
        P.real {w : Bool |
          ¬ extScalableSAS θc 𝕊
            (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
              scenarioSet Θ F g w} ≤ ε} =
        {ω : Fin 1 → Bool | ω 0 ∈ ({false} : Set Bool)} := by
    ext ω; simp only [mem_ofPred_eq, orderStatistic_fin1, mem_singleton_iff]
    cases hω : ω 0
    · simp [hγ_false]
    · simp [hγ_true, hbad1_prob, ε]; norm_num
  have himp_prob : (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
      0 < TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i)) →
        P.real {w : Bool |
          ¬ extScalableSAS θc 𝕊
            (TauCeti.orderStatistic r' (fun i ↦ scalingFactor Θ 𝕊 θc F g (ω i))) ⊆
              scenarioSet Θ F g w} ≤ ε} = 3 / 4 := by
    rw [himp_eq, pi_fin1_measureReal_eq P (.of_discrete : MeasurableSet ({false} : Set Bool))]
    simp [P, measureReal_def]
  exact ⟨hP, isClosed_univ, convex_univ, h𝕊_conv, h0_𝕊, hviol, hθc_ccs, hBin, hγ_false, hγ_true,
    hPos_prob, hinter_empty, hcond_zero, by rw [himp_prob]; norm_num [δ], himp_prob⟩

/-! ### Non-Star-Shaped Binary Performance Extension Counterexample -/

/-- Counterexample showing that for nonconvex `{0, 1}`-valued performance specifications with
closed realization sets `binaryScenarioSet Θ φ w`, omitting origin-star-shapedness (`0 ∈ 𝕊`) on a
compact convex shape `𝕊 = [1, 2]` over `Θ = Set.univ` causes `extScalableSAS θc 𝕊 γBar` to fail
membership in `binaryChanceSet P Θ φ ε` on every sample path, giving containment probability
`0 < 1 - δ`. -/
theorem counterexample_binary_extension_non_starShaped :
    let Θ : Set (Fin 1 → ℝ) := Set.univ
    let θc : Fin 1 → ℝ := ![0]
    let 𝕊 : Set (Fin 1 → ℝ) := (fun t : ℝ ↦ ![t]) '' Set.Icc 1 2
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let φ : (Fin 1 → ℝ) → Bool → ℝ := fun θ w ↦
      if θ 0 = 0 ∨ (if w then 2 ≤ θ 0 ∧ θ 0 ≤ 4 else 1 ≤ θ 0 ∧ θ 0 ≤ 2) then 0 else 1
    let ε : ℝ := 3 / 10
    let δ : ℝ := 4 / 5
    let r' : Fin 1 := ⟨0, by decide⟩
    IsProbabilityMeasure P ∧
      IsClosed Θ ∧
      Convex ℝ Θ ∧
      Convex ℝ 𝕊 ∧
      IsCompact 𝕊 ∧
      𝕊 ⊆ Θ ∧
      (0 : Fin 1 → ℝ) ∉ 𝕊 ∧
      (∀ θ w, φ θ w = 0 ∨ φ θ w = 1) ∧
      (∀ w, IsClosed (binaryScenarioSet Θ φ w)) ∧
      (∀ θ, Measurable (φ θ)) ∧
      binaryViolationProb P φ θc = 0 ∧
      θc ∈ binaryChanceSet P Θ φ ε ∧
      ChanceConstrained.binomialCdf 0 1 ε ≤ δ ∧
      setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ false) = 1 ∧
      setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ true) = ((2 : ℝ≥0) : ℝ≥0∞) ∧
      (∀ ω : Fin 1 → Bool,
        ¬ (extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r'
            (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
          binaryChanceSet P Θ φ ε)) ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r'
            (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
          binaryChanceSet P Θ φ ε} = 0 ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
        extScalableSAS θc 𝕊
          (TauCeti.orderStatistic r'
            (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
          binaryChanceSet P Θ φ ε} < 1 - δ := by
  intro Θ θc 𝕊 P φ ε δ r'
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have h𝕊_conv : Convex ℝ 𝕊 := convex_image_vecCons (convex_Icc 1 2)
  have h𝕊_comp : IsCompact 𝕊 := isCompact_image_vecCons isCompact_Icc
  have h0_notMem_𝕊 : (0 : Fin 1 → ℝ) ∉ 𝕊 := by
    rw [mem_image_vecCons_iff]; simp
  have hφ_false : ∀ θ : Fin 1 → ℝ,
      φ θ false = if θ 0 = 0 ∨ (1 ≤ θ 0 ∧ θ 0 ≤ 2) then 0 else 1 := fun θ ↦ by simp [φ]
  have hφ_true : ∀ θ : Fin 1 → ℝ,
      φ θ true = if θ 0 = 0 ∨ (2 ≤ θ 0 ∧ θ 0 ≤ 4) then 0 else 1 := fun θ ↦ by simp [φ]
  have hφ_bin : ∀ θ w, φ θ w = 0 ∨ φ θ w = 1 := fun θ w ↦ by
    cases w <;> [rw [hφ_false]; rw [hφ_true]] <;> split_ifs <;> simp
  have hX_closed : ∀ w, IsClosed (binaryScenarioSet Θ φ w) := fun w ↦ by
    cases w
    · have heq : binaryScenarioSet Θ φ false =
          (fun θ : Fin 1 → ℝ ↦ θ 0) ⁻¹' ({0} ∪ Set.Icc 1 2) := by
        ext θ; simp only [Θ, mem_binaryScenarioSet_iff, mem_univ, true_and, hφ_false,
          ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not, mem_preimage, mem_union,
          mem_singleton_iff, mem_Icc]
      exact heq ▸ (isClosed_singleton.union isClosed_Icc).preimage (continuous_apply 0)
    · have heq : binaryScenarioSet Θ φ true =
          (fun θ : Fin 1 → ℝ ↦ θ 0) ⁻¹' ({0} ∪ Set.Icc 2 4) := by
        ext θ; simp only [Θ, mem_binaryScenarioSet_iff, mem_univ, true_and, hφ_true,
          ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not, mem_preimage, mem_union,
          mem_singleton_iff, mem_Icc]
      exact heq ▸ (isClosed_singleton.union isClosed_Icc).preimage (continuous_apply 0)
  have hφ_meas : ∀ θ, Measurable (φ θ) := fun _ ↦ .of_discrete
  have hviol : binaryViolationProb P φ θc = 0 := by
    rw [binaryViolationProb_def]
    have hemp : {w : Bool | φ θc w = 1} = ∅ := by ext w; simp [φ, θc]
    rw [hemp, measureReal_empty]
  have hθc_bcs : θc ∈ binaryChanceSet P Θ φ ε :=
    mem_binaryChanceSet_iff.mpr ⟨trivial, by linarith [show (0 : ℝ) ≤ ε by norm_num [ε]]⟩
  have hBin : ChanceConstrained.binomialCdf 0 1 ε ≤ δ := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num [ε, δ]
  have hs2 : (![2] : Fin 1 → ℝ) ∈ 𝕊 := mem_image_vecCons_iff.mpr ⟨by norm_num, by norm_num⟩
  have hθc_false : θc ∈ binaryScenarioSet Θ φ false :=
    mem_binaryScenarioSet_iff.mpr ⟨trivial, by simp [hφ_false, θc]⟩
  have hθc_true : θc ∈ binaryScenarioSet Θ φ true :=
    mem_binaryScenarioSet_iff.mpr ⟨trivial, by simp [hφ_true, θc]⟩
  have hγ_false : setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ false) = 1 := by
    have hfeas1 : scalableSAS θc 𝕊 1 ⊆ binaryScenarioSet Θ φ false := by
      intro θ hθ
      rcases mem_scalableSAS_iff.mp hθ with ⟨s, hs, rfl⟩
      rw [mem_image_vecCons_iff] at hs
      refine mem_binaryScenarioSet_iff.mpr ⟨trivial, ?_⟩
      rw [hφ_false]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inr ⟨by simp [θc, hs.1],
        by simp [θc, hs.2]⟩))
    refine le_antisymm ?_ (by simpa using le_setScalingFactor_of_subset hθc_false hfeas1)
    rw [setScalingFactor_eq_iSup_of_mem hθc_false]
    refine iSup₂_le fun r hr ↦ ?_
    have hmem := (mem_binaryScenarioSet_iff.mp
      (hr (mem_scalableSAS_iff.mpr ⟨![2], hs2, rfl⟩))).2
    rw [hφ_false] at hmem
    split_ifs at hmem with hcond
    · have hval : (θc + (r : ℝ) • (![2] : Fin 1 → ℝ)) 0 = (r : ℝ) * 2 := by simp [θc]
      rw [hval] at hcond
      have hr1 : (r : ℝ) ≤ 1 := by rcases hcond with h0 | ⟨_, h2⟩ <;> linarith
      simpa using ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hr1)
    · norm_num at hmem
  have hγ_true : setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ true) = ((2 : ℝ≥0) : ℝ≥0∞) := by
    have hfeas2 : scalableSAS θc 𝕊 2 ⊆ binaryScenarioSet Θ φ true := by
      intro θ hθ
      rcases mem_scalableSAS_iff.mp hθ with ⟨s, hs, rfl⟩
      rw [mem_image_vecCons_iff] at hs
      refine mem_binaryScenarioSet_iff.mpr ⟨trivial, ?_⟩
      rw [hφ_true]
      have hval : (θc + ((2 : ℝ≥0) : ℝ) • s) 0 = 2 * s 0 := by simp [θc]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim
        (hnot (Or.inr ⟨by linarith [hval, hs.1], by linarith [hval, hs.2]⟩))
    refine le_antisymm ?_ (le_setScalingFactor_of_subset hθc_true hfeas2)
    rw [setScalingFactor_eq_iSup_of_mem hθc_true]
    refine iSup₂_le fun r hr ↦ ?_
    have hmem := (mem_binaryScenarioSet_iff.mp
      (hr (mem_scalableSAS_iff.mpr ⟨![2], hs2, rfl⟩))).2
    rw [hφ_true] at hmem
    split_ifs at hmem with hcond
    · have hval : (θc + (r : ℝ) • (![2] : Fin 1 → ℝ)) 0 = (r : ℝ) * 2 := by simp [θc]
      rw [hval] at hcond
      have hr2 : (r : ℝ) ≤ 2 := by rcases hcond with h0 | ⟨_, h4⟩ <;> linarith
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hr2)
    · norm_num at hmem
  have hfail_all : ∀ ω : Fin 1 → Bool,
      ¬ (extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r'
          (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
        binaryChanceSet P Θ φ ε) := fun ω hsub ↦ by
    rw [orderStatistic_fin1] at hsub
    cases hω : ω 0
    · rw [hω, hγ_false, ← ENNReal.coe_one, extScalableSAS_coe] at hsub
      have h1_mem : (![1] : Fin 1 → ℝ) ∈ scalableSAS θc 𝕊 1 :=
        mem_scalableSAS_iff.mpr ⟨![1], mem_image_vecCons_iff.mpr ⟨by norm_num, by norm_num⟩,
          by ext i; fin_cases i; simp [θc]⟩
      have hv_le := (mem_binaryChanceSet_iff.mp (hsub h1_mem)).2
      have hv_eq : binaryViolationProb P φ ![1] = 1 / 2 := by
        rw [binaryViolationProb_def]
        have heq : {w : Bool | φ ![1] w = 1} = {true} := by
          ext b; cases b <;> norm_num [φ]
        rw [heq]; simp [P, measureReal_def]
      rw [hv_eq] at hv_le; norm_num [ε] at hv_le
    · rw [hω, hγ_true, extScalableSAS_coe] at hsub
      have h4_mem : (![4] : Fin 1 → ℝ) ∈ scalableSAS θc 𝕊 2 :=
        mem_scalableSAS_iff.mpr ⟨![2], hs2, by ext i; fin_cases i; norm_num [θc]⟩
      have hv_le := (mem_binaryChanceSet_iff.mp (hsub h4_mem)).2
      have hv_eq : binaryViolationProb P φ ![4] = 1 / 2 := by
        rw [binaryViolationProb_def]
        have heq : {w : Bool | φ ![4] w = 1} = {false} := by
          ext b; cases b <;> norm_num [φ]
        rw [heq]; simp [P, measureReal_def]
      rw [hv_eq] at hv_le; norm_num [ε] at hv_le
  have hevent_empty : {ω : Fin 1 → Bool |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r'
          (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
        binaryChanceSet P Θ φ ε} = ∅ := by
    ext ω; simp [hfail_all ω]
  have hprob_zero : (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Bool |
      extScalableSAS θc 𝕊
        (TauCeti.orderStatistic r'
          (fun i ↦ setScalingFactor θc 𝕊 (binaryScenarioSet Θ φ (ω i)))) ⊆
        binaryChanceSet P Θ φ ε} = 0 := by
    rw [hevent_empty, measureReal_empty]
  exact ⟨hP, isClosed_univ, convex_univ, h𝕊_conv, h𝕊_comp, subset_univ 𝕊, h0_notMem_𝕊, hφ_bin,
    hX_closed, hφ_meas, hviol, hθc_bcs, hBin, hγ_false, hγ_true, hfail_all, hprob_zero,
    by rw [hprob_zero]; norm_num [δ]⟩

/-! ### Section 6 Proper Parameter Domain Counterexample -/

/-- Counterexample showing that Theorem 2 (`th2`, closed-form scaling factor) and Section 6.2's
candidate dual-norm inclusion equivalence fail on a proper closed convex parameter domain
`Θ = [-1, 1] ⊂ ℝ` even when `θc = 0 ∈ interior (scenarioSet Θ F g ())`, `s = nθ = 1`, `F ≠ 0`,
and `H.mulVec` is surjective: `scalingFactor` equals `1 / 2` while `normScalingFactor` equals
`2`, and all dual-norm candidate inequalities hold strictly (`0 + 2 ≤ 4`) while
`scalableSAS θc (normBasedShape H 2) 1 = [-2, 2] ⊈ Θ`. -/
theorem counterexample_norm_scaling_proper_domain :
    let Θ : Set (Fin 1 → ℝ) := (fun t : ℝ ↦ ![t]) '' Set.Icc (-1) 1
    let θc : Fin 1 → ℝ := ![0]
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let F : Unit → Fin 1 → Fin 1 → ℝ := fun _ _ ↦ ![1]
    let g : Unit → Fin 1 → ℝ := fun _ _ ↦ 4
    let wDesign : Fin 1 → Unit := fun _ ↦ ()
    IsClosed Θ ∧
      Convex ℝ Θ ∧
      Function.Surjective H.mulVec ∧
      θc ∈ interior (scenarioSet Θ F g ()) ∧
      scalingFactor Θ (normBasedShape H 2) θc F g () = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      normScalingFactor H 2 θc (F ()) (g ()) = ((2 : ℝ≥0) : ℝ≥0∞) ∧
      scalingFactor Θ (normBasedShape H 2) θc F g () ≠
        normScalingFactor H 2 θc (F ()) (g ()) ∧
      (∀ (j : Fin 1) (ℓ : Fin 1), dotProduct (F (wDesign j) ℓ) θc +
        ‖WithLp.toLp 2 (H.transpose.mulVec (F (wDesign j) ℓ))‖ ≤ g (wDesign j) ℓ) ∧
      ¬ (scalableSAS θc (normBasedShape H 2) 1 ⊆ sampledConstraintSet Θ F g wDesign) := by
  intro Θ θc H F g wDesign
  have hΘ_closed : IsClosed Θ := (isCompact_image_vecCons isCompact_Icc).isClosed
  have hΘ_conv : Convex ℝ Θ := convex_image_vecCons (convex_Icc (-1) 1)
  have hH_surj : Function.Surjective H.mulVec := fun v ↦
    ⟨fun i ↦ (1 / 2 : ℝ) * v i, by ext i; fin_cases i; simp [H, Matrix.mulVec, dotProduct]⟩
  have hθc_int : θc ∈ interior (scenarioSet Θ F g ()) := by
    refine (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mpr
      ⟨1 / 2, by norm_num, fun θ hθ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    have h0 : |θ 0| < 1 / 2 := by
      simpa [θc, Real.norm_eq_abs] using (norm_le_pi_norm (θ - θc) 0).trans_lt hθ
    rcases abs_lt.mp h0 with ⟨hlo, hhi⟩
    refine mem_scenarioSet_iff.mpr ⟨mem_image_vecCons_iff.mpr ⟨by linarith, by linarith⟩,
      fun ℓ ↦ ?_⟩
    fin_cases ℓ; simp [F, g, dotProduct]; linarith
  have hθc_Θ : θc ∈ Θ := (mem_scenarioSet_iff.mp (interior_subset hθc_int)).1
  have hnorm2 : ‖WithLp.toLp 2 (![2] : Fin 1 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]; simp
  have hmul_1 : H.mulVec (![1] : Fin 1 → ℝ) = ![2] := by
    ext i; fin_cases i; simp [H, Matrix.mulVec, dotProduct]
  have hmul_F : H.transpose.mulVec (F () 0) = ![2] := by
    ext i; fin_cases i; simp [H, F, Matrix.mulVec, dotProduct]
  have hnormFactor : normScalingFactor H 2 θc (F ()) (g ()) = ((2 : ℝ≥0) : ℝ≥0∞) := by
    simp only [normScalingFactor_def, Finset.univ_unique, Fin.default_eq_zero, Finset.inf_singleton,
      normConstraintSlack_apply, normConstraintDualRadius_apply]
    change normConstraintFactor (g () 0 - dotProduct (F () 0) θc)
      ‖WithLp.toLp 2 (H.transpose.mulVec (F () 0))‖ = ((2 : ℝ≥0) : ℝ≥0∞)
    rw [hmul_F, hnorm2]
    have hτ : g () 0 - dotProduct (F () 0) θc = 4 := by simp [F, g, θc]
    rw [hτ, normConstraintFactor_of_nonneg_pos (by norm_num) (by norm_num),
      show (4 : ℝ) / 2 = ((2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have h1_ball : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]; simp
  have h2_shape : (![2] : Fin 1 → ℝ) ∈ normBasedShape H 2 :=
    mem_normBasedShape_iff.mpr ⟨![1], h1_ball, hmul_1⟩
  have hsetFactor : setScalingFactor θc (normBasedShape H 2) Θ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_setScalingFactor_of_subset hθc_Θ ?_)
    · rw [setScalingFactor_eq_iSup_of_mem hθc_Θ]
      refine iSup₂_le fun r hr ↦ ?_
      have hmem := hr (mem_scalableSAS_iff.mpr ⟨![2], h2_shape, rfl⟩)
      rw [mem_image_vecCons_iff] at hmem
      have hle : (r : ℝ) * 2 ≤ 1 := by simpa [θc] using hmem.2
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; linarith))
    · intro θ hθ
      rcases mem_scalableSAS_iff.mp hθ with ⟨v, hv, rfl⟩
      rcases mem_normBasedShape_iff.mp hv with ⟨z, hz, rfl⟩
      have hz0 : |z 0| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp 2 z) 0).trans hz
      rcases abs_le.mp hz0 with ⟨hz_lo, hz_hi⟩
      rw [mem_image_vecCons_iff]
      simp only [θc, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, zero_add, smul_eq_mul, H,
        Matrix.mulVec_diagonal]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hscale : scalingFactor Θ (normBasedShape H 2) θc F g () = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [scalingFactor_ellipsoidShape_eq, hsetFactor, hnormFactor]
    exact min_eq_left (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num)))
  have hne : scalingFactor Θ (normBasedShape H 2) θc F g () ≠
      normScalingFactor H 2 θc (F ()) (g ()) := by
    rw [hscale, hnormFactor]
    exact ENNReal.coe_ne_coe.mpr (mt (congrArg NNReal.toReal) (by norm_num))
  have hcand : ∀ (j : Fin 1) (ℓ : Fin 1), dotProduct (F (wDesign j) ℓ) θc +
      ‖WithLp.toLp 2 (H.transpose.mulVec (F (wDesign j) ℓ))‖ ≤ g (wDesign j) ℓ := by
    intro j ℓ; fin_cases j; fin_cases ℓ
    change dotProduct (F () 0) θc + ‖WithLp.toLp 2 (H.transpose.mulVec (F () 0))‖ ≤ g () 0
    rw [hmul_F, hnorm2]; norm_num [F, g, θc]
  have hnot_sub :
      ¬ (scalableSAS θc (normBasedShape H 2) 1 ⊆ sampledConstraintSet Θ F g wDesign) := by
    intro hsub
    have h2_mem : (![2] : Fin 1 → ℝ) ∈ scalableSAS θc (normBasedShape H 2) 1 :=
      mem_scalableSAS_iff.mpr ⟨![2], h2_shape, by ext i; fin_cases i; simp [θc]⟩
    have h2_Θ := (mem_sampledConstraintSet_iff.mp (hsub h2_mem)).1
    rw [mem_image_vecCons_iff] at h2_Θ; norm_num at h2_Θ
  exact ⟨hΘ_closed, hΘ_conv, hH_surj, hθc_int, hscale, hnormFactor, hne, hcand, hnot_sub⟩

/-! ### Section 6.1 Non-Surjective Shape Matrix Counterexample -/

/-- Counterexample showing that without `Function.Surjective H.mulVec`, Section 6.1's zero-scaling
interior criterion (`Prob_scaling_Automatica.tex`, lines 840 and 867–868) fails on `Θ = Set.univ`
with `s = nθ = 2`, nonzero `H = Matrix.diagonal ![0, 1]`, and `F = I₂`: `θc = 0` is not in
`interior (scenarioSet Set.univ F g ())`, yet both `scalingFactor` and `normScalingFactor` equal
`1 ≠ 0`. -/
theorem counterexample_norm_zero_scaling_non_surjective :
    let Θ : Set (Fin 2 → ℝ) := Set.univ
    let θc : Fin 2 → ℝ := 0
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let F : Unit → Fin 2 → Fin 2 → ℝ := fun _ ↦ ![![1, 0], ![0, 1]]
    let g : Unit → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    H ≠ 0 ∧
      ¬ Function.Surjective H.mulVec ∧
      θc ∈ scenarioSet Θ F g () ∧
      θc ∉ interior (scenarioSet Θ F g ()) ∧
      normScalingFactor H 2 θc (F ()) (g ()) = 1 ∧
      scalingFactor Θ (normBasedShape H 2) θc F g () = 1 ∧
      scalingFactor Θ (normBasedShape H 2) θc F g () ≠ 0 := by
  intro Θ θc H F g
  have hH_ne : H ≠ 0 := by
    intro h0; have h11 := congrFun (congrFun h0 1) 1; simp [H] at h11
  have hH_not_surj : ¬ Function.Surjective H.mulVec := by
    intro hsurj; obtain ⟨z, hz⟩ := hsurj ![1, 0]
    have h0 := congr_fun hz 0; simp [H, Matrix.mulVec_diagonal] at h0
  have hθc_scen : θc ∈ scenarioSet Θ F g () :=
    mem_scenarioSet_iff.mpr ⟨mem_univ _, fun ℓ ↦ by fin_cases ℓ <;> simp [F, g, θc]⟩
  have hθc_not_int : θc ∉ interior (scenarioSet Θ F g ()) := by
    intro hint
    obtain ⟨δ, hδ, hball⟩ := (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mp hint
    let θ : Fin 2 → ℝ := ![δ / 2, 0]
    have hθ_norm : ‖θ‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · dsimp only [θ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      · dsimp only [θ, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [norm_zero]; positivity
    have hθ_ball : θ ∈ Metric.ball θc δ := by
      dsimp only [θc]; rw [Metric.mem_ball, dist_eq_norm, sub_zero]; linarith
    have hle := (mem_scenarioSet_iff.mp (hball hθ_ball)).2 0
    simp [F, g, θ, dotProduct, Fin.sum_univ_two] at hle; linarith
  have hmul0 : H.transpose.mulVec (F () 0) = 0 := by
    ext i; fin_cases i <;> simp [H, F, Matrix.mulVec, dotProduct]
  have hmul1 : H.transpose.mulVec (F () 1) = ![0, 1] := by
    ext i; fin_cases i <;> simp [H, F, Matrix.mulVec, dotProduct]
  have hnorm0 : ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ = 0 := by
    rw [PiLp.norm_eq_of_L2]; simp
  have hnorm1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
  have hrow1 : normConstraintFactor (normConstraintSlack θc (F ()) (g ()) 1)
      (normConstraintDualRadius H 2 (F ()) 1) = 1 := by
    rw [normConstraintSlack_apply, normConstraintDualRadius_apply, hmul1, hnorm1]
    have hτ : g () 1 - dotProduct (F () 1) θc = 1 := by simp [F, g, θc]
    rw [hτ, normConstraintFactor_of_nonneg_pos zero_le_one zero_lt_one, div_one, ENNReal.ofReal_one]
  have hnormFactor : normScalingFactor H 2 θc (F ()) (g ()) = 1 := by
    rw [normScalingFactor_def]; refine le_antisymm (Finset.inf_le_of_le (Finset.mem_univ 1)
      hrow1.le) (Finset.le_inf fun ℓ _ ↦ ?_)
    fin_cases ℓ
    · rw [normConstraintSlack_apply, normConstraintDualRadius_apply]
      change 1 ≤ normConstraintFactor (g () 0 - dotProduct (F () 0) θc)
        ‖WithLp.toLp 2 (H.transpose.mulVec (F () 0))‖
      rw [hmul0, hnorm0]
      have hτ : g () 0 - dotProduct (F () 0) θc = 0 := by simp [F, g, θc]
      rw [hτ, normConstraintFactor_of_nonneg_zero le_rfl]; exact le_top
    · exact hrow1.ge
  have hscale : scalingFactor Θ (normBasedShape H 2) θc F g () = 1 := by
    rw [scalingFactor_ellipsoidShape_univ_eq, hnormFactor]
  exact ⟨hH_ne, hH_not_surj, hθc_scen, hθc_not_int, hnormFactor, hscale,
    by rw [hscale]; exact one_ne_zero⟩

end Papers.arxiv_2101_06052
