module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
public import Papers.arxiv_2101_08173.Quasirandom

import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback

/-!
# Chung–Graham–Wilson Equivalence, Quasirandom Sequences, and Forcing Families

This module formalizes the second half of Section 2 of Shapira and Tyomkyn (*Quasirandom Graphs
and the Pantograph Equation*, `arXiv:2101.08173v2`): the Chung–Graham–Wilson equivalence of `(P1)`,
`(P2)`, and `(P3)` (``), `p`-quasirandom and quasirandom graph sequences, the
linear-sized independent-set obstruction to `(P3)`, and forcing graph families together with the
forcing property of `{K₂, C₄}`.

## Main declarations

- `Papers.arxiv_2101_08173.chung_graham_wilson_cutDist_tfae`,
  `Papers.arxiv_2101_08173.chung_graham_wilson_tfae`,
  `Papers.arxiv_2101_08173.quasirandomP1_iff_quasirandomP2`,
  `Papers.arxiv_2101_08173.quasirandomP1_iff_quasirandomP3`,
  `Papers.arxiv_2101_08173.quasirandomP2_iff_quasirandomP3`: equivalence of `(P1)`, `(P2)`, and
  `(P3)` for `0 < p < 1` along sequences of graphs with `|V(G_k)| → ∞`, proved under standard Lean
  axioms via cut-distance convergence of associated step graphons to the constant graphon.
- `Papers.arxiv_2101_08173.IsPQuasirandomSeq`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_def`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_iff`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_iff_quasirandomP1`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_iff_quasirandomP2`,
  `Papers.arxiv_2101_08173.isPQuasirandomSeq_iff_quasirandomP3`,
  `Papers.arxiv_2101_08173.IsPQuasirandomSeq.congr_iso`,
  `Papers.arxiv_2101_08173.IsQuasirandomSeq`,
  `Papers.arxiv_2101_08173.isQuasirandomSeq_def`,
  `Papers.arxiv_2101_08173.isQuasirandomSeq_iff`,
  `Papers.arxiv_2101_08173.not_quasirandomP3_of_frequently_indepSet`,
  `Papers.arxiv_2101_08173.not_isPQuasirandomSeq_of_frequently_indepSet`: `p`-quasirandom and
  quasirandom sequences, and refutation of quasirandomness from frequent linear-sized independent
  sets.
- `Papers.arxiv_2101_08173.FinSimpleGraph`,
  `Papers.arxiv_2101_08173.IsForcingAt`,
  `Papers.arxiv_2101_08173.isForcingAt_def`,
  `Papers.arxiv_2101_08173.isForcingAt_iff`,
  `Papers.arxiv_2101_08173.isForcingAt_iff_forall_fintype`,
  `Papers.arxiv_2101_08173.IsForcingAt.mono`,
  `Papers.arxiv_2101_08173.IsForcing`,
  `Papers.arxiv_2101_08173.isForcing_def`,
  `Papers.arxiv_2101_08173.isForcing_iff`,
  `Papers.arxiv_2101_08173.IsForcing.mono`,
  `Papers.arxiv_2101_08173.edgeAndFourCycleFamily`,
  `Papers.arxiv_2101_08173.edgeAndFourCycleFamily_def`,
  `Papers.arxiv_2101_08173.mem_edgeAndFourCycleFamily_iff`,
  `Papers.arxiv_2101_08173.isForcingAt_edgeAndFourCycleFamily`,
  `Papers.arxiv_2101_08173.isForcing_edgeAndFourCycleFamily`: forcing graph families and the
  forcing property of `{K₂, C₄}`.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`) of `main.tex`
  (`arXiv:2101.08173v2`, lines 120–154):
  - `` (Theorem 1, lines 120–139): `chung_graham_wilson_cutDist_tfae`,
    `chung_graham_wilson_tfae`, `quasirandomP1_iff_quasirandomP2`,
    `quasirandomP1_iff_quasirandomP3`, `quasirandomP2_iff_quasirandomP3`, `IsPQuasirandomSeq`,
    `isPQuasirandomSeq_def`, `isPQuasirandomSeq_iff`, `isPQuasirandomSeq_iff_quasirandomP1`,
    `isPQuasirandomSeq_iff_quasirandomP2`, `isPQuasirandomSeq_iff_quasirandomP3`,
    `IsQuasirandomSeq`, `isQuasirandomSeq_def`, `isQuasirandomSeq_iff`,
    `not_quasirandomP3_of_frequently_indepSet`, `not_isPQuasirandomSeq_of_frequently_indepSet`.
  - Definition of forcing families and `{K₂, C₄}` corollary (lines 149–154): `FinSimpleGraph`,
    `IsForcingAt`, `isForcingAt_def`, `isForcingAt_iff`, `isForcingAt_iff_forall_fintype`,
    `IsForcingAt.mono`, `IsForcing`, `isForcing_def`, `isForcing_iff`, `IsForcing.mono`,
    `edgeAndFourCycleFamily`, `isForcingAt_edgeAndFourCycleFamily`,
    `isForcing_edgeAndFourCycleFamily`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped Finset Topology unitInterval

namespace Papers.arxiv_2101_08173

/-! ### 1. Step-graphon polarization and Proof of Theorem 1 (``) -/

section PolarizationAndCGW

private lemma rectIntegral_union_disjoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {A B T : Set Ω}
    (hB : MeasurableSet B) (hT : MeasurableSet T) (hd : Disjoint A B) :
    K.rectIntegral μ (A ∪ B) T = K.rectIntegral μ A T + K.rectIntegral μ B T := by
  have hdisj : Disjoint (A ×ˢ T) (B ×ˢ T) :=
    Set.disjoint_left.mpr fun p hpA hpB ↦ Set.disjoint_left.mp hd hpA.1 hpB.1
  rw [SymmKernel.rectIntegral_def, Set.union_prod,
    setIntegral_union hdisj (hB.prod hT) K.integrable_uncurry.integrableOn
      K.integrable_uncurry.integrableOn,
    ← SymmKernel.rectIntegral_def, ← SymmKernel.rectIntegral_def]

private lemma rectIntegral_union_disjoint_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {S A B : Set Ω}
    (hS : MeasurableSet S) (hB : MeasurableSet B) (hd : Disjoint A B) :
    K.rectIntegral μ S (A ∪ B) = K.rectIntegral μ S A + K.rectIntegral μ S B := by
  rw [K.rectIntegral_comm μ S (A ∪ B), rectIntegral_union_disjoint K hB hS hd,
    K.rectIntegral_comm μ A S, K.rectIntegral_comm μ B S]

/-- Symmetric polarization bound for rectangle integrals: if `|K.rectIntegral μ U U| ≤ M` for every
measurable set `U`, then `cutNorm μ K ≤ (11 / 2) * M`. -/
private lemma cutNorm_le_of_forall_abs_rectIntegral_diag_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {M : ℝ}
    (hdiag : ∀ U : Set Ω, MeasurableSet U → |K.rectIntegral μ U U| ≤ M) :
    cutNorm μ K ≤ (11 / 2 : ℝ) * M := by
  have hdisj_bound : ∀ {X Y : Set Ω}, MeasurableSet X → MeasurableSet Y → Disjoint X Y →
      |K.rectIntegral μ X Y| ≤ (3 / 2 : ℝ) * M := fun {X Y} hX hY hXY ↦ by
    have hexp : K.rectIntegral μ (X ∪ Y) (X ∪ Y) =
        K.rectIntegral μ X X + K.rectIntegral μ Y Y + 2 * K.rectIntegral μ X Y := by
      rw [rectIntegral_union_disjoint K hY (hX.union hY) hXY,
        rectIntegral_union_disjoint_right K hX hY hXY,
        rectIntegral_union_disjoint_right K hY hY hXY, K.rectIntegral_comm μ Y X]; ring
    have h1 := hdiag (X ∪ Y) (hX.union hY); have h2 := hdiag X hX; have h3 := hdiag Y hY
    rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  refine cutNorm_le μ fun S hS T hT ↦ ?_
  let A := S ∩ T; let B := S \ T; let C := T \ S
  have hA : MeasurableSet A := hS.inter hT
  have hB : MeasurableSet B := hS.diff hT
  have hC : MeasurableSet C := hT.diff hS
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB.2 hxA.2
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun _ hxA hxC ↦ hxC.2 hxA.1
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun _ hxB hxC ↦ hxB.2 hxC.1
  have hS_eq : S = A ∪ B := (Set.inter_union_sdiff S T).symm
  have hT_eq : T = A ∪ C := by
    dsimp only [A, C]; rw [Set.inter_comm]; exact (Set.inter_union_sdiff T S).symm
  have hdecomp : K.rectIntegral μ S T = K.rectIntegral μ A A + K.rectIntegral μ A C +
      K.rectIntegral μ B A + K.rectIntegral μ B C := by
    conv_lhs => rw [hS_eq, hT_eq]
    rw [rectIntegral_union_disjoint K hB (hA.union hC) hAB,
      rectIntegral_union_disjoint_right K hA hC hAC,
      rectIntegral_union_disjoint_right K hB hC hAC]; ring
  have hAA := hdiag A hA; have hAC_le := hdisj_bound hA hC hAC; have hBC_le := hdisj_bound hB hC hBC
  have hBA_le : |K.rectIntegral μ B A| ≤ (3 / 2 : ℝ) * M :=
    K.rectIntegral_comm μ B A ▸ hdisj_bound hA hB hAB
  rw [hdecomp]; rw [abs_le] at hAA hAC_le hBA_le hBC_le ⊢; constructor <;> linarith

/-- Exact diagonal rectangle-integral identity on `(Fin m, uniformOn Set.univ)` (`m > 0`) for the
centered step kernel `finiteGraphGraphonOnFin G - Graphon.const _ p`. -/
private lemma rectIntegral_finiteGraphGraphonOnFin_sub_const_diag {m : ℕ} [NeZero m]
    (G : SimpleGraph (Fin m)) (p : I) (S : Finset (Fin m)) :
    ((finiteGraphGraphonOnFin G).toSymmKernel -
        (Graphon.const (uniformOn Set.univ) p).toSymmKernel).rectIntegral
        (uniformOn Set.univ) (S : Set (Fin m)) (S : Set (Fin m)) =
      (((G.induce (S : Set (Fin m))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
        (p : ℝ) * (S.card : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
  classical
  rw [SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin,
    labelledCopyCount_induce_top_fin_two_eq_sum]
  congr 1
  simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
    finiteGraphGraphonOnFin_apply, Graphon.const_apply, Finset.sum_sub_distrib]
  congr 1; simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Equality of the cut distance of `finiteGraphGraphon G` to `Graphon.const ν p` and the finite
uniform-carrier cut norm on `Fin m` when `0 < m`. -/
private lemma cutDist_finiteGraphGraphon_const_eq_cutNorm_uniformOn {m : ℕ} [NeZero m]
    (G : SimpleGraph (Fin m)) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (p : I) :
    cutDist (finiteGraphGraphon G) (Graphon.const ν p) =
      cutNorm (uniformOn Set.univ) ((finiteGraphGraphonOnFin G).toSymmKernel -
        (Graphon.const (uniformOn Set.univ) p).toSymmKernel) := by
  rw [cutDist_const_right, finiteGraphGraphon_eq_comap]
  have hsub : ((finiteGraphGraphonOnFin G).comap (TauCeti.unitInterval.cellFin m)
      TauCeti.unitInterval.measurable_cellFin volume).toSymmKernel -
        (Graphon.const (volume : Measure I) p).toSymmKernel =
      ((finiteGraphGraphonOnFin G).toSymmKernel -
        (Graphon.const (uniformOn Set.univ) p).toSymmKernel).comap
        (TauCeti.unitInterval.cellFin m) TauCeti.unitInterval.measurable_cellFin volume := by
    ext x y; simp
  rw [hsub, cutNorm_comap TauCeti.unitInterval.measurePreserving_cellFin]

/-- On `Fin (m k)` with `m k → ∞` and `0 < p < 1`, Chung–Graham–Wilson property `(P3)` is equivalent
to cut-distance convergence of `finiteGraphGraphon (G k)` to `Graphon.const ν p`. -/
private lemma quasirandomP3_iff_tendsto_cutDist_finiteGraphGraphon {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (G : ∀ k, SimpleGraph (Fin (m k))) {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') [IsProbabilityMeasure ν] :
    QuasirandomP3 p G ↔
      Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k))
        (Graphon.const ν ⟨p, hp0.le, hp1.le⟩)) atTop (𝓝 0) := by
  set pI : I := ⟨p, hp0.le, hp1.le⟩
  constructor
  · rw [quasirandomP3_iff]; intro hP3; rw [Metric.tendsto_nhds]; intro δ hδ
    let c : ℝ := Real.sqrt (δ / 12)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = δ / 12 := Real.sq_sqrt (by positivity)
    let ε : ℝ := δ / (12 * p)
    have hε_pos : 0 < ε := div_pos hδ (mul_pos (by norm_num) hp0)
    filter_upwards [hP3 c hc_pos ε hε_pos, hm.eventually_gt_atTop 0] with k hk hm_pos
    have : NeZero (m k) := ⟨hm_pos.ne'⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDist_nonneg _ _),
      cutDist_finiteGraphGraphon_const_eq_cutNorm_uniformOn (G k) ν pI]
    set K := (finiteGraphGraphonOnFin (G k)).toSymmKernel -
      (Graphon.const (uniformOn Set.univ) pI).toSymmKernel
    have hmR2_pos : (0 : ℝ) < (m k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm_pos)
    have hdiag : ∀ U : Set (Fin (m k)), MeasurableSet U →
        |K.rectIntegral (uniformOn Set.univ) U U| ≤ δ / 12 := fun U _ ↦ by
      let S : Finset (Fin (m k)) := U.toFinite.toFinset
      rw [← U.toFinite.coe_toFinset, rectIntegral_finiteGraphGraphonOnFin_sub_const_diag (G k) pI S,
        abs_div, abs_of_pos hmR2_pos, div_le_iff₀ hmR2_pos]
      by_cases hSc : c * (m k : ℝ) ≤ (S.card : ℝ)
      · have hS2_le : (S.card : ℝ) ^ 2 ≤ (m k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ S)) 2
        calc |(((G k).induce (S : Set (Fin (m k)))).labelledCopyCount
                (⊤ : SimpleGraph (Fin 2)) : ℝ) - (pI : ℝ) * (S.card : ℝ) ^ 2|
            ≤ ε * (p * (S.card : ℝ) ^ 2) := hk S (by simpa using hSc)
          _ = (δ / 12) * (S.card : ℝ) ^ 2 := by dsimp only [ε]; field_simp [hp0.ne']
          _ ≤ (δ / 12) * (m k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hS2_le (by positivity)
      · push Not at hSc
        have hS2_lt : (S.card : ℝ) ^ 2 ≤ c ^ 2 * (m k : ℝ) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hSc.le 2
        have hcnt_nonneg : (0 : ℝ) ≤
            ((G k).induce (S : Set (Fin (m k)))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) :=
          Nat.cast_nonneg _
        have hcnt_le := labelledCopyCount_induce_top_fin_two_le_sq (G k) S
        have habs_le : |(((G k).induce (S : Set (Fin (m k)))).labelledCopyCount
            (⊤ : SimpleGraph (Fin 2)) : ℝ) - p * (S.card : ℝ) ^ 2| ≤ (S.card : ℝ) ^ 2 := by
          rw [abs_le]
          have hp_nonneg : 0 ≤ p * (S.card : ℝ) ^ 2 := mul_nonneg hp0.le (sq_nonneg _)
          have hp_le := mul_le_mul_of_nonneg_right hp1.le (sq_nonneg (S.card : ℝ))
          constructor <;> linarith
        exact habs_le.trans (hS2_lt.trans_eq (by rw [hc_sq]))
    linarith [cutNorm_le_of_forall_abs_rectIntegral_diag_le K hdiag]
  · intro hcut; rw [quasirandomP3_iff]; intro c hc ε hε
    have hrad : 0 < ε * p * c ^ 2 := mul_pos (mul_pos hε hp0) (sq_pos_of_pos hc)
    filter_upwards [Metric.tendsto_nhds.mp hcut (ε * p * c ^ 2) hrad,
      hm.eventually_gt_atTop 0] with k hk hm_pos S hSc
    have : NeZero (m k) := ⟨hm_pos.ne'⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDist_nonneg _ _),
      cutDist_finiteGraphGraphon_const_eq_cutNorm_uniformOn (G k) ν pI] at hk
    set K := (finiteGraphGraphonOnFin (G k)).toSymmKernel -
      (Graphon.const (uniformOn Set.univ) pI).toSymmKernel
    have hmR_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr hm_pos
    have hmR2_pos : (0 : ℝ) < (m k : ℝ) ^ 2 := sq_pos_of_pos hmR_pos
    have hrect_le := abs_rectIntegral_le_cutNorm (uniformOn Set.univ) K
      (S : Set (Fin (m k))) (S : Set (Fin (m k)))
    rw [rectIntegral_finiteGraphGraphonOnFin_sub_const_diag (G k) pI S,
      abs_div, abs_of_pos hmR2_pos, div_le_iff₀ hmR2_pos] at hrect_le
    have hSc2 : c ^ 2 * (m k : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc.le hmR_pos.le) (by simpa using hSc) 2
    calc |(((G k).induce (S : Set (Fin (m k)))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
          p * (S.card : ℝ) ^ 2|
        ≤ cutNorm (uniformOn Set.univ) K * (m k : ℝ) ^ 2 := hrect_le
      _ ≤ (ε * p * c ^ 2) * (m k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hk.le hmR2_pos.le
      _ = ε * p * (c ^ 2 * (m k : ℝ) ^ 2) := by ring
      _ ≤ ε * p * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hSc2 (mul_nonneg hε.le hp0.le)
      _ = ε * (p * (S.card : ℝ) ^ 2) := by ring

/-- **Sequential Chung–Graham–Wilson equivalence with cut-distance and cut-norm convergence** on
`Fin (m k)` when `m k → ∞` and `0 < p < 1`. -/
theorem chung_graham_wilson_cutDist_tfae {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (G : ∀ k, SimpleGraph (Fin (m k)))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] :
    List.TFAE [QuasirandomP1 p G,
      QuasirandomP2 p G,
      QuasirandomP3 p G,
      Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k))
        (Graphon.const ν ⟨p, hp0.le, hp1.le⟩)) atTop (𝓝 0),
      Tendsto (fun k ↦ cutNorm (volume : Measure I)
        ((finiteGraphGraphon (G k)).toSymmKernel -
          (Graphon.const (volume : Measure I) ⟨p, hp0.le, hp1.le⟩).toSymmKernel)) atTop (𝓝 0)] := by
  set pI : I := ⟨p, hp0.le, hp1.le⟩
  have hcard : Tendsto (fun k ↦ Fintype.card (Fin (m k))) atTop atTop := by simpa using hm
  obtain ⟨k₀, hk₀⟩ := (hm.eventually_gt_atTop 0).exists_forall_of_atTop
  let m' : ℕ → ℕ := fun k ↦ m (k + k₀)
  let G' : ∀ k, SimpleGraph (Fin (m' k)) := fun k ↦ G (k + k₀)
  have hm'_pos : ∀ k, 0 < m' k := fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)
  have htfae' := tendsto_cutDist_finiteGraphGraphon_const_tfae hm'_pos G' ν pI
  have h12' : Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G' k)) (Graphon.const ν pI))
      atTop (𝓝 0) ↔ ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        Tendsto (fun k ↦ homDensityFin F (G' k)) atTop (𝓝 ((pI : ℝ) ^ F.edgeFinset.card)) :=
    htfae'.out 1 2
  have h13' : Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G' k)) (Graphon.const ν pI))
      atTop (𝓝 0) ↔
      (Tendsto (fun k ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G' k)) atTop (𝓝 (pI : ℝ)) ∧
        Tendsto (fun k ↦ homDensityFin (SimpleGraph.cycleGraph 4) (G' k)) atTop
          (𝓝 ((pI : ℝ) ^ 4))) := htfae'.out 1 3
  tfae_have 4 ↔ 5 := by simp only [cutDist_const_right]
  tfae_have 3 ↔ 4 := quasirandomP3_iff_tendsto_cutDist_finiteGraphGraphon hm hp0 hp1 G ν
  tfae_have 2 → 1 := QuasirandomP2.quasirandomP1
  tfae_have 1 → 4 := fun hP1 ↦ by
    obtain ⟨he, hc4⟩ := quasirandomP1_iff.mp hP1
    have he_hom :=
      (hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin hcard (⊤ : SimpleGraph (Fin 2))).mp
        he
    rw [natCard_edgeSet_top_fin_two, pow_one] at he_hom
    have hc4_hom := (hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin hcard
      (SimpleGraph.cycleGraph 4)).mp hc4
    rw [natCard_edgeSet_cycleGraph_four] at hc4_hom
    exact (tendsto_add_atTop_iff_nat k₀).mp
      (h13'.mpr ⟨(tendsto_add_atTop_iff_nat k₀).mpr he_hom,
        (tendsto_add_atTop_iff_nat k₀).mpr hc4_hom⟩)
  tfae_have 4 → 2 := fun hcut ↦ quasirandomP2_iff.mpr fun r H ↦ by
    classical
    have hall : Tendsto (fun k ↦ homDensityFin H (G k)) atTop
        (𝓝 ((pI : ℝ) ^ H.edgeFinset.card)) :=
      (tendsto_add_atTop_iff_nat k₀).mp (h12'.mp ((tendsto_add_atTop_iff_nat k₀).mpr hcut) r H)
    have hcard_edge : H.edgeFinset.card = Nat.card H.edgeSet := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    rw [hcard_edge] at hall
    exact (hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin hcard H).mpr hall
  tfae_finish

/-- **Chung–Graham–Wilson Theorem (``):** for `0 < p < 1` and any sequence of finite
graphs `G k` on `V k` with `|V k| → ∞`, properties `(P1)`, `(P2)`, and `(P3)` are equivalent. -/
theorem chung_graham_wilson_tfae {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    List.TFAE [QuasirandomP1 p G, QuasirandomP2 p G, QuasirandomP3 p G] := by
  let eV : ∀ k, V k ≃ Fin (Fintype.card (V k)) := fun k ↦ Fintype.equivFin (V k)
  let G' : ∀ k, SimpleGraph (Fin (Fintype.card (V k))) := fun k ↦ (G k).comap (eV k).symm
  have eG : ∀ k, G k ≃g G' k := fun k ↦
    { toEquiv := eV k, map_rel_iff' := fun {a b} ↦ by simp [G'] }
  have hp1_eq : QuasirandomP1 p G ↔ QuasirandomP1 p G' :=
    ⟨fun h ↦ h.congr_iso eG, fun h ↦ h.congr_iso fun k ↦ (eG k).symm⟩
  have hp2_eq : QuasirandomP2 p G ↔ QuasirandomP2 p G' :=
    ⟨fun h ↦ h.congr_iso eG, fun h ↦ h.congr_iso fun k ↦ (eG k).symm⟩
  have hp3_eq : QuasirandomP3 p G ↔ QuasirandomP3 p G' :=
    ⟨fun h ↦ h.congr_iso eG, fun h ↦ h.congr_iso fun k ↦ (eG k).symm⟩
  have ht := chung_graham_wilson_cutDist_tfae hV hp0 hp1 G' (volume : Measure I)
  tfae_have 1 ↔ 2 := hp1_eq.trans ((ht.out 1 2).trans hp2_eq.symm)
  tfae_have 1 ↔ 3 := hp1_eq.trans ((ht.out 1 3).trans hp3_eq.symm)
  tfae_finish

/-- Equivalence of `(P1)` and `(P2)` for `0 < p < 1` when `|V k| → ∞`. -/
theorem quasirandomP1_iff_quasirandomP2 {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {G : ∀ k, SimpleGraph (V k)} (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    QuasirandomP1 p G ↔ QuasirandomP2 p G :=
  (chung_graham_wilson_tfae G hV hp0 hp1).out 1 2

/-- Equivalence of `(P1)` and `(P3)` for `0 < p < 1` when `|V k| → ∞`. -/
theorem quasirandomP1_iff_quasirandomP3 {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {G : ∀ k, SimpleGraph (V k)} (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    QuasirandomP1 p G ↔ QuasirandomP3 p G :=
  (chung_graham_wilson_tfae G hV hp0 hp1).out 1 3

/-- Equivalence of `(P2)` and `(P3)` for `0 < p < 1` when `|V k| → ∞`. -/
theorem quasirandomP2_iff_quasirandomP3 {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {G : ∀ k, SimpleGraph (V k)} (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    QuasirandomP2 p G ↔ QuasirandomP3 p G :=
  (chung_graham_wilson_tfae G hV hp0 hp1).out 2 3

end PolarizationAndCGW

/-! ### 2. `p`-Quasirandom sequences, quasirandomness, and independent-set obstruction -/

section QuasirandomSeq

/-- A sequence of finite graphs `G k` on `V k` is **`p`-quasirandom** if `|V k| → ∞` and `G`
satisfies property `(P2)` at density `p` (equivalently `(P1)` or `(P3)` when `0 < p < 1`). -/
def IsPQuasirandomSeq {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) : Prop :=
  Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP2 p G

/-- Defining equation of `IsPQuasirandomSeq`. -/
theorem isPQuasirandomSeq_def {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) :
    IsPQuasirandomSeq p G =
      (Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP2 p G) := by rfl
@[simp, grind =] theorem isPQuasirandomSeq_iff {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    IsPQuasirandomSeq p G ↔
      Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP2 p G := by rfl
/-- Characterization of `IsPQuasirandomSeq` via `(P2)`. -/
theorem isPQuasirandomSeq_iff_quasirandomP2 {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    IsPQuasirandomSeq p G ↔
      Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP2 p G := by rfl

/-- Characterization of `IsPQuasirandomSeq` via `(P1)` when `0 < p < 1`. -/
theorem isPQuasirandomSeq_iff_quasirandomP1 {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {G : ∀ k, SimpleGraph (V k)} :
    IsPQuasirandomSeq p G ↔
      Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP1 p G :=
  ⟨fun ⟨hV, h2⟩ ↦ ⟨hV, h2.quasirandomP1⟩,
    fun ⟨hV, h1⟩ ↦ ⟨hV, (quasirandomP1_iff_quasirandomP2 hV hp0 hp1).mp h1⟩⟩

/-- Characterization of `IsPQuasirandomSeq` via `(P3)` when `0 < p < 1`. -/
theorem isPQuasirandomSeq_iff_quasirandomP3 {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {G : ∀ k, SimpleGraph (V k)} :
    IsPQuasirandomSeq p G ↔
      Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧ QuasirandomP3 p G :=
  ⟨fun ⟨hV, h2⟩ ↦ ⟨hV, (quasirandomP2_iff_quasirandomP3 hV hp0 hp1).mp h2⟩,
    fun ⟨hV, h3⟩ ↦ ⟨hV, (quasirandomP2_iff_quasirandomP3 hV hp0 hp1).mpr h3⟩⟩

/-- Isomorphism invariance of `IsPQuasirandomSeq`. -/
theorem IsPQuasirandomSeq.congr_iso {V V' : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)]
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    (eG : ∀ k, G k ≃g G' k) (h : IsPQuasirandomSeq p G) : IsPQuasirandomSeq p G' :=
  ⟨by simpa [fun k ↦ Fintype.card_congr (eG k).toEquiv] using h.1, h.2.congr_iso eG⟩

/-- A sequence of finite graphs `G k` is **quasirandom** if it is `p`-quasirandom for some
`0 < p < 1`. -/
def IsQuasirandomSeq {V : ℕ → Type*} [∀ k, Fintype (V k)] (G : ∀ k, SimpleGraph (V k)) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ IsPQuasirandomSeq p G
/-- Defining equation of `IsQuasirandomSeq`. -/
theorem isQuasirandomSeq_def {V : ℕ → Type*} [∀ k, Fintype (V k)] (G : ∀ k, SimpleGraph (V k)) :
    IsQuasirandomSeq G = ∃ p : ℝ, 0 < p ∧ p < 1 ∧ IsPQuasirandomSeq p G := by rfl
@[simp, grind =] theorem isQuasirandomSeq_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {G : ∀ k, SimpleGraph (V k)} :
    IsQuasirandomSeq G ↔ ∃ p : ℝ, 0 < p ∧ p < 1 ∧ IsPQuasirandomSeq p G := by rfl

/-- **Linear-sized independent-set obstruction to `(P3)`:** if `0 < p`, `0 < c`, `|V k| → ∞`, and
frequently `G k` contains an independent set `S` of size `|S| ≥ c |V k|`, then `G` fails
`QuasirandomP3 p G`. -/
theorem not_quasirandomP3_of_frequently_indepSet {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {G : ∀ k, SimpleGraph (V k)}
    (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hind : ∃ᶠ k in atTop, ∃ S : Finset (V k),
      (G k).IsIndepSet (S : Set (V k)) ∧ c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ)) :
    ¬ QuasirandomP3 p G := fun hP3 ↦ by
  have hev := (quasirandomP3_iff.mp hP3 c hc (1 / 2) (by norm_num)).and (hV.eventually_gt_atTop 0)
  obtain ⟨k, ⟨S, hS_ind, hS_card⟩, hk_bound, hk_pos⟩ := (hind.and_eventually hev).exists
  have hS_pos := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hk_pos)) hS_card
  have hpS2_pos : 0 < p * (S.card : ℝ) ^ 2 := mul_pos hp (sq_pos_of_pos hS_pos)
  have hbound := hk_bound S hS_card
  rw [labelledCopyCount_induce_top_fin_two_eq_zero_of_isIndepSet hS_ind, Nat.cast_zero, zero_sub,
    abs_neg, abs_of_pos hpS2_pos] at hbound
  linarith

/-- **Linear-sized independent-set obstruction to `p`-quasirandomness:** if `0 < p < 1`, `0 < c`,
and frequently `G k` contains an independent set `S` of size `|S| ≥ c |V k|`, then `G` is not
`p`-quasirandom. -/
theorem not_isPQuasirandomSeq_of_frequently_indepSet {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) {G : ∀ k, SimpleGraph (V k)}
    (hind : ∃ᶠ k in atTop, ∃ S : Finset (V k),
      (G k).IsIndepSet (S : Set (V k)) ∧ c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ)) :
    ¬ IsPQuasirandomSeq p G := fun hqr ↦ by
  obtain ⟨hV, hP3⟩ := (isPQuasirandomSeq_iff_quasirandomP3 hp0 hp1).mp hqr
  exact not_quasirandomP3_of_frequently_indepSet hp0 hc hV hind hP3

end QuasirandomSeq

/-! ### 3. Graph families and forcing families -/

section ForcingFamilies

/-- A small concrete carrier for finite simple graphs on `Fin m`, used to represent graph families
`𝓕 : Set FinSimpleGraph` without universe polymorphism issues. -/
abbrev FinSimpleGraph : Type := Σ m : ℕ, SimpleGraph (Fin m)

/-- A family `𝓕 : Set FinSimpleGraph` is **forcing at density `p`** if every sequence of finite
graphs `G k` on `Fin (n k)` with `n k → ∞` that has the asymptotic labeled copy count
`(1 + o(1)) p ^ |E(F)| (n k) ^ |V(F)|` for every `F ∈ 𝓕` is `p`-quasirandom. -/
def IsForcingAt (p : ℝ) (𝓕 : Set FinSimpleGraph) : Prop :=
  ∀ ⦃n : ℕ → ℕ⦄, Tendsto n atTop atTop →
    ∀ (G : ∀ k, SimpleGraph (Fin (n k))),
      (∀ F ∈ 𝓕, HasAsymptoticLabelledCopyCount p G F.2) →
        IsPQuasirandomSeq p G

/-- Defining equation of `IsForcingAt`. -/
theorem isForcingAt_def (p : ℝ) (𝓕 : Set FinSimpleGraph) :
    IsForcingAt p 𝓕 =
      (∀ ⦃n : ℕ → ℕ⦄, Tendsto n atTop atTop →
        ∀ (G : ∀ k, SimpleGraph (Fin (n k))),
          (∀ F ∈ 𝓕, HasAsymptoticLabelledCopyCount p G F.2) →
            IsPQuasirandomSeq p G) := by rfl

@[simp, grind =] theorem isForcingAt_iff {p : ℝ} {𝓕 : Set FinSimpleGraph} :
    IsForcingAt p 𝓕 ↔
      ∀ ⦃n : ℕ → ℕ⦄, Tendsto n atTop atTop →
        ∀ (G : ∀ k, SimpleGraph (Fin (n k))),
          (∀ F ∈ 𝓕, HasAsymptoticLabelledCopyCount p G F.2) →
            IsPQuasirandomSeq p G := by rfl

/-- `IsForcingAt p 𝓕` is equivalent to quantifying over arbitrary `Fintype` vertex-type sequences
`V : ℕ → Type u` with `|V k| → ∞`. -/
theorem isForcingAt_iff_forall_fintype.{u} {p : ℝ} {𝓕 : Set FinSimpleGraph} :
    IsForcingAt p 𝓕 ↔
      ∀ {V : ℕ → Type u} [∀ k, Fintype (V k)],
        Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop →
          ∀ (G : ∀ k, SimpleGraph (V k)),
            (∀ F ∈ 𝓕, HasAsymptoticLabelledCopyCount p G F.2) →
              IsPQuasirandomSeq p G := by
  refine ⟨fun h {V} _ hV G hF ↦ ?_, fun h n hn G hF ↦ ?_⟩
  · let eV : ∀ k, V k ≃ Fin (Fintype.card (V k)) := fun k ↦ Fintype.equivFin (V k)
    let G' : ∀ k, SimpleGraph (Fin (Fintype.card (V k))) := fun k ↦ (G k).comap (eV k).symm
    have eG : ∀ k, G k ≃g G' k := fun k ↦
      { toEquiv := eV k, map_rel_iff' := fun {a b} ↦ by simp [G'] }
    exact (h hV G' fun F hmem ↦ (hF F hmem).congr_iso eG .refl).congr_iso fun k ↦ (eG k).symm
  · let V : ℕ → Type u := fun k ↦ ULift.{u} (Fin (n k))
    let G' : ∀ k, SimpleGraph (V k) := fun k ↦ (G k).comap Equiv.ulift
    have eG : ∀ k, G k ≃g G' k := fun k ↦
      { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
    have hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop := by simpa [V] using hn
    exact (h hV G' fun F hmem ↦ (hF F hmem).congr_iso eG .refl).congr_iso fun k ↦ (eG k).symm

/-- Enlarging a graph family preserves forcing at density `p`: if `𝓕₁ ⊆ 𝓕₂` and `𝓕₁` is forcing at
`p`, then `𝓕₂` is forcing at `p`. -/
theorem IsForcingAt.mono {p : ℝ} {𝓕₁ 𝓕₂ : Set FinSimpleGraph} (hsub : 𝓕₁ ⊆ 𝓕₂)
    (h₁ : IsForcingAt p 𝓕₁) : IsForcingAt p 𝓕₂ :=
  fun _ hn G hF ↦ h₁ hn G fun F hmem ↦ hF F (hsub hmem)

/-- A family `𝓕 : Set FinSimpleGraph` is **forcing** if `IsForcingAt p 𝓕` holds for every
`0 < p < 1`. -/
def IsForcing (𝓕 : Set FinSimpleGraph) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → IsForcingAt p 𝓕

/-- Defining equation of `IsForcing`. -/
theorem isForcing_def (𝓕 : Set FinSimpleGraph) :
    IsForcing 𝓕 = ∀ p : ℝ, 0 < p → p < 1 → IsForcingAt p 𝓕 := by rfl
@[simp, grind =] theorem isForcing_iff {𝓕 : Set FinSimpleGraph} :
    IsForcing 𝓕 ↔ ∀ p : ℝ, 0 < p → p < 1 → IsForcingAt p 𝓕 := by rfl

/-- Enlarging a graph family preserves the forcing property: if `𝓕₁ ⊆ 𝓕₂` and `𝓕₁` is forcing, then
`𝓕₂` is forcing. -/
theorem IsForcing.mono {𝓕₁ 𝓕₂ : Set FinSimpleGraph} (hsub : 𝓕₁ ⊆ 𝓕₂)
    (h₁ : IsForcing 𝓕₁) : IsForcing 𝓕₂ :=
  fun p hp0 hp1 ↦ (h₁ p hp0 hp1).mono hsub

/-- The Chung–Graham–Wilson two-graph family `{K₂, C₄}`. -/
def edgeAndFourCycleFamily : Set FinSimpleGraph :=
  {⟨2, ⊤⟩, ⟨4, SimpleGraph.cycleGraph 4⟩}
/-- Defining equation of `edgeAndFourCycleFamily`. -/
theorem edgeAndFourCycleFamily_def :
    edgeAndFourCycleFamily = ({⟨2, ⊤⟩, ⟨4, SimpleGraph.cycleGraph 4⟩} : Set FinSimpleGraph) := by
  rfl
@[simp, grind =] theorem mem_edgeAndFourCycleFamily_iff {F : FinSimpleGraph} :
    F ∈ edgeAndFourCycleFamily ↔ F = ⟨2, ⊤⟩ ∨ F = ⟨4, SimpleGraph.cycleGraph 4⟩ := by
  simp [edgeAndFourCycleFamily]

/-- For every `0 < p < 1`, the pair `{K₂, C₄}` is forcing at density `p`. -/
theorem isForcingAt_edgeAndFourCycleFamily {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsForcingAt p edgeAndFourCycleFamily := by
  intro n hn G hF
  have hcard : Tendsto (fun k ↦ Fintype.card (Fin (n k))) atTop atTop := by simpa using hn
  have hP1 : QuasirandomP1 p G := quasirandomP1_iff.mpr
    ⟨hF ⟨2, ⊤⟩ (by simp [edgeAndFourCycleFamily]),
      hF ⟨4, SimpleGraph.cycleGraph 4⟩ (by simp [edgeAndFourCycleFamily])⟩
  exact (isPQuasirandomSeq_iff_quasirandomP1 hp0 hp1).mpr ⟨hcard, hP1⟩

/-- **Chung–Graham–Wilson forcing corollary:** the two-graph family `{K₂, C₄}` is forcing. -/
theorem isForcing_edgeAndFourCycleFamily : IsForcing edgeAndFourCycleFamily :=
  fun _ hp0 hp1 ↦ isForcingAt_edgeAndFourCycleFamily hp0 hp1

end ForcingFamilies

end Papers.arxiv_2101_08173
