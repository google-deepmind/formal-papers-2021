module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07609.Section3TreeOrbit

/-!
# The Main Core Theorem for Two-Dimensional Banach Spaces (`arXiv:2102.07609v2`,
  Section 3.2)

Formalization (under standard Lean axioms) of the two-dimensional Hausdorff-Lipschitz bounds for
`F^[2]`, Theorem 1.9 (Eq. (1.5)–Eq. (1.9)), and source-divergence
disproofs from `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex` (`1395–1460`, `1550–1560`, `1626–1628`,
`3416–3899`). Specializations and the 2D Finiteness Principle live in
`Papers.arxiv_2102_07609.Section3Specializations`.

## Main declarations

- **Hausdorff-Lipschitz bounds**:
  `hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet`, `_two_banach`,
  `_two_hilbert`, `_two_hilbert_three` (in `Papers.arxiv_2102_07609`).
- **Main core theorems**:
  `isGammaCore_iteratedBalancedRefinement_two_banach`, `_banach_of_finrank_eq_two`,
  `_hilbert`, `_hilbert_of_finrank_eq_two` (in `Papers.arxiv_2102_07609`).
- **Source-divergence disproofs**:
  `not_hilbertCoreBound_one_three_twentyFive`, `hilbertCoreBound_one_three_thirty`,
  `exists_counterexample_main_rt_lambda1_zero`, `not_isGammaCore_main_rt_lambda1_zero`
  (in `Papers.arxiv_2102_07609`).

## Source correspondence

- Proposition 3.10, Eq. (3.28) →
  `hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet`, `_two_banach`,
  `_two_hilbert`, `_two_hilbert_three`.
- Theorem 1.9, Eq. (1.5), Eq. (1.6), Eq. (1.7), Eq. (1.8),
  Eq. (1.9) →
  `isGammaCore_iteratedBalancedRefinement_two_banach`, `_banach_of_finrank_eq_two`,
  `_hilbert`, `_hilbert_of_finrank_eq_two`.

## Formalization notes

1. Line `3885` asserts `(1, 3, 25)` satisfies Eq. (1.9): disproved in
   `not_hilbertCoreBound_one_three_twentyFive` (`γ = 30` works in
   `hilbertCoreBound_one_three_thirty`).
2. Theorem 1.9 (`1399–1447`) omits `0 < λ₁`: disproved on `{0, ⊤}` pseudometrics in
   `exists_counterexample_main_rt_lambda1_zero` and `not_isGammaCore_main_rt_lambda1_zero`.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### 3. Hausdorff-Lipschitz bounds for `F^[2]` (Proposition 3.10, Eq. (3.28)) -/

section HausdorffLipschitzTwoDim

private def ThreeSetInterHyp (lam₁ lam₂ : ℝ≥0) (θ : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ {C C₁ C₂ : Set X}, Convex ℝ C → Convex ℝ C₁ → Convex ℝ C₂ →
    ∀ {r ε : ℝ}, 0 ≤ r → (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty → 0 < ε →
      ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
        Metric.closedBall (0 : X) (θ * ε)

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

private lemma exists_global_lipschitzWith_four {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (x₁ x₂ x₃ x₄ : M) :
    ∃ g : M → X, LipschitzWith lam₁ g ∧
      g x₁ ∈ F x₁ ∧ g x₂ ∈ F x₂ ∧ g x₃ ∈ F x₃ ∧ g x₄ ∈ F x₄ := by
  classical
  let S : Finset M := {x₁, x₂, x₃, x₄}
  have hcard : S.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ Finset.card_le_two
  obtain ⟨f, hfF, hflip⟩ := hFS S hcard
  obtain ⟨g, hg_ext, hg_lip⟩ := exists_lipschitzWith_extension_of_lipschitzExtConst_le
    hlam₁ hext (fun x y : (S : Set M) ↦ hflip ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
  have hgF : ∀ x ∈ S, g x ∈ F x := fun x hx ↦ hg_ext ⟨x, hx⟩ ▸ hfF ⟨x, hx⟩
  exact ⟨g, by simpa only [mul_one] using hg_lip, hgF x₁ (by simp [S]),
    hgF x₂ (by simp [S]), hgF x₃ (by simp [S]), hgF x₄ (by simp [S])⟩

omit [FiniteDimensional ℝ X] in
private lemma twoDimTreeOrbit_convex {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 X) (lam₁ lam₂ : ℝ≥0) (x u u' u'' : M) :
    Convex ℝ (twoDimTreeOrbit lam₁ lam₂ F x u u' u'') := by
  rw [twoDimTreeOrbit_def]
  exact (((hF u').2.2.1.closedThickening _).inter
    ((hF u'').2.2.1.closedThickening _)).closedThickening _

private lemma twoDimTreeOrbit_eq_univ_of_edist_eq_top {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 0 < lam₂) {x u u' u'' : M}
    (htop : edist u x = ⊤) : twoDimTreeOrbit lam₁ lam₂ F x u u' u'' = Set.univ := by
  rw [twoDimTreeOrbit_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hlam₂.ne')]
  obtain ⟨g, hg, h1, h2, -, -⟩ := exists_global_lipschitzWith_four hFS hlam₁ hext u' u'' u' u'
  exact closedThickening_top_of_nonempty ⟨g u,
    mem_closedThickening_iff.mpr ⟨g u', h1, edist_comm u' u ▸ hg u u'⟩,
    mem_closedThickening_iff.mpr ⟨g u'', h2, edist_comm u'' u ▸ hg u u''⟩⟩

private lemma coe_mul_coe_eq_ofReal (a b : ℝ≥0) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) * (b : ℝ)) := by
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

omit [FiniteDimensional ℝ X] in
private lemma closedThickening_triangle_subset {F : M → Set X} {lam₁ rv : ℝ≥0} {x v z : M}
    (hrv : (rv : ℝ≥0∞) = edist v x) :
    closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z x) ⊆
      closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z v) +
        Metric.closedBall (0 : X) ((lam₁ : ℝ) * (rv : ℝ)) := by
  rw [← closedThickening_ofReal (by positivity), closedThickening_add,
    ← coe_mul_coe_eq_ofReal, hrv, ← mul_add]
  exact closedThickening_mono Subset.rfl (by gcongr; exact edist_triangle z v x)

private lemma iInter_twoDimTreeOrbit_subset {F : M → Set X}
    (hdim : Module.finrank ℝ X ≤ 2) (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (y u u' u'' : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F y ⊆ twoDimTreeOrbit lam₁ lam₂ F y u u' u'' := by
  rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁ hext y]
  exact Set.iInter_subset_of_subset u (Set.iInter_subset_of_subset u' (Set.iInter_subset _ u''))

private lemma subset_inter_treeOrbit_of_threeSet (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    {θ : ℝ} (hθ : 1 ≤ θ) (h3 : ThreeSetInterHyp lam₁ lam₂ θ X)
    {x y : M} {d : ℝ≥0} (hd : (d : ℝ≥0∞) = edist x y) (ε_arm : ℝ)
    (hε_pos : 0 < ε_arm) (hε_le : (lam₂ : ℝ) * (d : ℝ) ≤ ε_arm)
    {C : Set X} (hC_conv : Convex ℝ C) {w₁ w₂ : M}
    (hC_wit : ∀ g : M → X, LipschitzWith lam₁ g → g w₁ ∈ F w₁ → g w₂ ∈ F w₂ → g x ∈ C)
    (hC_top : iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening C (ENNReal.ofReal (θ * ε_arm)))
    (hC_arm : ∀ z : M, iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening (closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z x) ∩ C)
        (ENNReal.ofReal ε_arm))
    (v v' v'' : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening (C ∩ twoDimTreeOrbit lam₁ lam₂ F x v v' v'')
        (ENNReal.ofReal (θ * ε_arm)) := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have hlam₂_pos_nn : 0 < lam₂ := (mul_pos (by norm_num) hlam₁).trans_le hlam₂
  by_cases hvx : edist v x = ⊤
  · rw [twoDimTreeOrbit_eq_univ_of_edist_eq_top hFS hlam₁ hext hlam₂_pos_nn hvx, Set.inter_univ]
    exact hC_top
  · lift edist v x to ℝ≥0 using hvx with rv hrv
    let r : ℝ := (lam₁ : ℝ) * (rv : ℝ)
    have hLr_enn : (lam₂ : ℝ≥0∞) * (rv : ℝ≥0∞) =
        ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r) := by
      rw [show ((lam₂ : ℝ) / (lam₁ : ℝ)) * r = (lam₂ : ℝ) * (rv : ℝ) by
        dsimp [r]; field_simp [hlam₁_pos.ne'], coe_mul_coe_eq_ofReal]
    let C₁ : Set X := closedThickening (F v') ((lam₁ : ℝ≥0∞) * edist v' v)
    let C₂ : Set X := closedThickening (F v'') ((lam₁ : ℝ≥0∞) * edist v'' v)
    have hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty := by
      obtain ⟨g, hg, hw₁, hw₂, hv', hv''⟩ :=
        exists_global_lipschitzWith_four hFS hlam₁ hext w₁ w₂ v' v''
      refine ⟨g v, ⟨mem_closedThickening_iff.mpr ⟨g v', hv', edist_comm v' v ▸ hg v v'⟩,
        mem_closedThickening_iff.mpr ⟨g v'', hv'', edist_comm v'' v ▸ hg v v''⟩⟩, ?_⟩
      rw [← closedThickening_ofReal (by positivity), ← coe_mul_coe_eq_ofReal lam₁ rv, hrv]
      exact mem_closedThickening_iff.mpr ⟨g x, hC_wit g hg hw₁ hw₂, hg v x⟩
    have htarget : closedThickening (C ∩ twoDimTreeOrbit lam₁ lam₂ F x v v' v'')
        (ENNReal.ofReal (θ * ε_arm)) =
        (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
          Metric.closedBall (0 : X) (θ * ε_arm) := by
      rw [closedThickening_ofReal (by positivity), twoDimTreeOrbit_def, ← hrv, hLr_enn,
        closedThickening_ofReal (by positivity), Set.inter_comm C _]
    rw [htarget]
    refine Subset.trans ?_ (h3 hC_conv ((hF v').2.2.1.closedThickening _)
      ((hF v'').2.2.1.closedThickening _) (by positivity) hne hε_pos)
    have h_arm (z : M) : iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
        (((closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z v) + Metric.closedBall (0 : X) r) ∩ C) +
          Metric.closedBall (0 : X) ε_arm) := by
      refine (hC_arm z).trans ?_
      rw [closedThickening_ofReal hε_pos.le]
      exact Set.add_subset_add_right
        (Set.inter_subset_inter_left C (closedThickening_triangle_subset hrv))
    refine Set.subset_inter (Set.subset_inter ?_ (h_arm v')) (h_arm v'')
    refine (iInter_twoDimTreeOrbit_subset hdim hF hFS hlam₁ hext y v v' v'').trans ?_
    rw [twoDimTreeOrbit_def, ← closedThickening_ofReal (by positivity)]
    refine closedThickening_mono Subset.rfl ?_
    calc (lam₂ : ℝ≥0∞) * edist v y
        ≤ (lam₂ : ℝ≥0∞) * (edist v x + edist x y) := by gcongr; exact edist_triangle v x y
      _ ≤ ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε_arm) := by
          rw [mul_add, ← hrv, ← hd, hLr_enn, coe_mul_coe_eq_ofReal,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    {θ : ℝ} (hθ : 1 ≤ θ) (h3 : ThreeSetInterHyp lam₁ lam₂ θ X) (x y : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (ENNReal.ofReal ((lam₂ : ℝ) * θ ^ 2) * edist x y) := by
  have hlam₂_pos : (0 : ℝ) < lam₂ := by
    exact_mod_cast (mul_pos (by norm_num) hlam₁).trans_le hlam₂
  have hlam₁_le_lam₂ : lam₁ ≤ lam₂ :=
    (le_mul_of_one_le_left (zero_le (a := lam₁)) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hlam₂
  rcases eq_or_ne (edist x y) ⊤ with hxy_top | hxy_fin
  · rw [hxy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      closedThickening_top_of_nonempty
        (iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁ hext hlam₂ x)]
    exact Set.subset_univ _
  · rcases eq_or_ne (edist x y) 0 with hxy_zero | hxy_pos
    · have h_eq : iteratedBalancedRefinement [lam₁, lam₂] F y =
          iteratedBalancedRefinement [lam₁, lam₂] F x := by
        rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁ hext y,
          iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁ hext x]
        refine Set.iInter_congr fun u ↦ Set.iInter_congr fun u' ↦ Set.iInter_congr fun u'' ↦ ?_
        have hux : edist u y = edist u x := le_antisymm
          ((edist_triangle u x y).trans (by rw [hxy_zero, add_zero]))
          ((edist_triangle u y x).trans (by rw [edist_comm y x, hxy_zero, add_zero]))
        rw [twoDimTreeOrbit_def, twoDimTreeOrbit_def, hux]
      rw [hxy_zero, mul_zero, closedThickening_zero, h_eq]
    · lift edist x y to ℝ≥0 using hxy_fin with d hd
      have hd_pos : (0 : ℝ) < d := by
        exact_mod_cast ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hxy_pos)
      let ε₀ : ℝ := (lam₂ : ℝ) * (d : ℝ)
      let ε : ℝ := θ * ε₀
      have hε_pos : 0 < ε := by positivity
      have hcoef : ENNReal.ofReal ((lam₂ : ℝ) * θ ^ 2) * (d : ℝ≥0∞) = ENNReal.ofReal (θ * ε) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [ε, ε₀]; ring
      rw [iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two
        hdim hF hFS hlam₁ hext hlam₂ x, hcoef]
      refine Set.subset_iInter fun u ↦ Set.subset_iInter fun u' ↦ Set.subset_iInter fun u'' ↦
        Set.subset_iInter fun v ↦ Set.subset_iInter fun v' ↦ Set.subset_iInter fun v'' ↦ ?_
      rw [Set.inter_comm]
      have h_orbit (a b : M) : iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
          closedThickening (closedThickening (F a) ((lam₁ : ℝ≥0∞) * edist a x) ∩
            closedThickening (F b) ((lam₁ : ℝ≥0∞) * edist b x)) (ENNReal.ofReal ε₀) :=
        (iInter_twoDimTreeOrbit_subset hdim hF hFS hlam₁ hext y x a b).trans (by
          rw [twoDimTreeOrbit_def, ← hd, coe_mul_coe_eq_ofReal])
      have h_inner (w : M) : iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
          closedThickening (closedThickening (F w) ((lam₁ : ℝ≥0∞) * edist w x) ∩
            twoDimTreeOrbit lam₁ lam₂ F x v v' v'') (ENNReal.ofReal ε) :=
        subset_inter_treeOrbit_of_threeSet hdim hF hFS hlam₁ hext hlam₂ hθ h3 hd ε₀
          (by positivity) le_rfl ((hF w).2.2.1.closedThickening _) (w₁ := w) (w₂ := w)
          (fun g hg hw _ ↦ mem_closedThickening_iff.mpr ⟨g w, hw, edist_comm w x ▸ hg x w⟩)
          ((h_orbit w w).trans (by
            rw [Set.inter_self]
            exact closedThickening_mono Subset.rfl
              (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hθ))))
          (fun z ↦ h_orbit z w) v v' v''
      exact subset_inter_treeOrbit_of_threeSet hdim hF hFS hlam₁ hext hlam₂ hθ h3 hd ε hε_pos
        (le_mul_of_one_le_left (by positivity) hθ)
        (twoDimTreeOrbit_convex hF lam₁ lam₂ x v v' v'') (w₁ := v') (w₂ := v'')
        (fun g hg hv' hv'' ↦ mem_twoDimTreeOrbit_iff.mpr
          ⟨g v, g v', g v'', hv', hv'', hg v' v, hg v'' v, (hg v x).trans (by gcongr)⟩)
        ((h_inner x).trans (closedThickening_mono Set.inter_subset_right
          (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hε_pos.le hθ)))) h_inner u u' u''

/-- **Parametric two-dimensional Hausdorff-Lipschitz theorem for `F^[2]`** (Proposition 3.10,
Eq. (3.28)): for any `θ ≥ 1` satisfying the two-dimensional three-set neighborhood inclusion
at ratio `L = λ₂ / λ₁`,
`hausdorffEDist (F^[2] x) (F^[2] y) ≤ ENNReal.ofReal (λ₂ * θ ^ 2) * edist x y`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    {θ : ℝ} (hθ : 1 ≤ θ)
    (h3 : ∀ {C C₁ C₂ : Set X}, Convex ℝ C → Convex ℝ C₁ → Convex ℝ C₂ →
      ∀ {r ε : ℝ}, 0 < r → (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty → 0 < ε →
        ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε)) ∩
          (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
          (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
        (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
          Metric.closedBall (0 : X) (θ * ε))
    (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) * θ ^ 2) * edist x y := by
  have hsub := iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet
    hdim hF hFS hlam₁ hext hlam₂ hθ fun hC hC₁ hC₂ _ _ hr hne hε ↦ by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp only [mul_zero, zero_add, Metric.closedBall_zero, Set.add_singleton, add_zero,
          Set.image_id'] at hne ⊢
        exact inter_three_add_closedBall_subset_zero hdim hC hC₁ hC₂ hε.le hθ hne
      · exact h3 hC hC₁ hC₂ hr_pos hne hε
  exact hausdorffEDist_le_of_closedThickening (edist_comm y x ▸ hsub y x) (hsub x y)

/-- **Two-dimensional Banach Hausdorff-Lipschitz estimate for `F^[2]`** (Proposition 3.10,
Eq. (3.28), Eq. (1.5)):
`hausdorffEDist (F^[2] x) (F^[2] y) ≤
  ENNReal.ofReal (λ₂ * (3 * λ₂ + λ₁) ^ 2 / (λ₂ - λ₁) ^ 2) * edist x y`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_two_banach
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) ^ 2 /
        ((lam₂ : ℝ) - (lam₁ : ℝ)) ^ 2) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
  have hθ_ge_one : 1 ≤ banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) := by
    rw [banachBallInterFactor_def, one_le_div (by linarith)]; linarith
  have hconst : (lam₂ : ℝ) * banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) ^ 2 =
      (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) ^ 2 / ((lam₂ : ℝ) - (lam₁ : ℝ)) ^ 2 := by
    rw [banachBallInterFactor_def]
    have h1 : (lam₂ : ℝ) - (lam₁ : ℝ) ≠ 0 := by linarith
    have h2 : (lam₂ : ℝ) / (lam₁ : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hlam₁_pos.ne', h1, h2]
  rw [← hconst]
  exact hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet
    hdim hF hFS hlam₁ hext hlam₂ hθ_ge_one
    (fun hC hC₁ hC₂ _ _ hr hne hε ↦
      inter_three_add_closedBall_subset_banach hdim hC hC₁ hC₂ hr hne hL_gt_one hε) x y

end HausdorffLipschitzTwoDim

section HausdorffLipschitzTwoDimHilbert

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- **Two-dimensional Euclidean Hausdorff-Lipschitz estimate for `F^[2]`** (Proposition 3.10,
Eq. (1.9)):
`hausdorffEDist (F^[2] x) (F^[2] y) ≤
  ENNReal.ofReal (λ₂ * (1 + 2 * λ₂ / √(λ₂ ^ 2 - λ₁ ^ 2)) ^ 2) * edist x y`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_two_hilbert
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) * (1 + 2 * (lam₂ : ℝ) /
        Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2)) ^ 2) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
  have hθ_ge_one : 1 ≤ hilbertBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) := by
    rw [hilbertBallInterFactor_def]
    have hpos : 0 < 2 * ((lam₂ : ℝ) / (lam₁ : ℝ)) /
        Real.sqrt (((lam₂ : ℝ) / (lam₁ : ℝ)) ^ 2 - 1) :=
      div_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith))
    linarith
  have hconst : hilbertBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) =
      1 + 2 * (lam₂ : ℝ) / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) := by
    rw [hilbertBallInterFactor_def]
    have hdiff_pos : 0 < (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2 := by nlinarith
    have hdiv_eq : ((lam₂ : ℝ) / (lam₁ : ℝ)) ^ 2 - 1 =
        ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) / (lam₁ : ℝ) ^ 2 := by field_simp [hlam₁_pos.ne']
    rw [hdiv_eq, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hlam₁_pos.le]
    have hsqrt_ne := (Real.sqrt_pos.mpr hdiff_pos).ne'
    field_simp [hlam₁_pos.ne', hsqrt_ne]
  rw [← hconst]
  exact hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet
    hdim hF hFS hlam₁ hext hlam₂ hθ_ge_one
    (fun hC hC₁ hC₂ _ _ hr hne hε ↦
      inter_three_add_closedBall_subset_hilbert hdim hC hC₁ hC₂ hr hne hL_gt_one hε) x y

/-- **Sharp `L = 3` two-dimensional Euclidean Hausdorff-Lipschitz estimate for `F^[2]`**
(Proposition 3.10): at `λ₂ = 3 * λ₁`, combining
`inter_three_add_closedBall_subset_hilbert_three` (`θ = 5 / 2`) yields
`hausdorffEDist (F^[2] x) (F^[2] y) ≤ ENNReal.ofReal ((75 / 4) * λ₁) * edist x y`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_two_hilbert_three
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, 3 * lam₁] F x)
        (iteratedBalancedRefinement [lam₁, 3 * lam₁] F y) ≤
      ENNReal.ofReal ((75 / 4 : ℝ) * (lam₁ : ℝ)) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have hratio : ((3 * lam₁ : ℝ≥0) : ℝ) / (lam₁ : ℝ) = 3 := by push_cast; field_simp [hlam₁_pos.ne']
  rw [show (75 / 4 : ℝ) * (lam₁ : ℝ) = ((3 * lam₁ : ℝ≥0) : ℝ) * (5 / 2 : ℝ) ^ 2 by push_cast; ring]
  exact hausdorffEDist_iteratedBalancedRefinement_pair_le_of_threeSet
    hdim hF hFS hlam₁ hext le_rfl (by norm_num : (1 : ℝ) ≤ 5 / 2)
    (fun hC hC₁ hC₂ _ _ hr hne hε ↦ by
      rw [hratio]; exact inter_three_add_closedBall_subset_hilbert_three hdim hC hC₁ hC₂ hr hne hε)
    x y

end HausdorffLipschitzTwoDimHilbert

/-! ### 4. Main two-dimensional core theorems (Theorem 1.9) -/

section MainCoreBanach

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isGammaCore_two_of_pair_bound [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    {c : ℝ} (hc_pos : 0 < c) (hc : c ≤ (γ : ℝ))
    (hlip : ∀ x y : M, Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
      (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤ ENNReal.ofReal c * edist x y) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) :=
  ⟨by exact_mod_cast hc_pos.trans_le hc,
    fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe [lam₁, lam₂] hF
      (iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁ hext hlam₂ x),
    fun x ↦ iteratedBalancedRefinement_subset [lam₁, lam₂] F x, fun x y ↦ (hlip x y).trans <| by
      gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hc⟩

/-- **Main two-dimensional Banach core theorem** (Theorem 1.9, Eq. (1.5), standard Lean
axioms):
in a real normed vector space `X` of dimension at most `2`, if `F : M → compactConvexDimLe 2 X`
satisfies the `(4, 1)`-finite selection condition, `0 < λ₁`, `lipschitzExtConst M X ≤ λ₁`,
`3 * λ₁ ≤ λ₂`, and `λ₂ * (3 * λ₂ + λ₁) ^ 2 / (λ₂ - λ₁) ^ 2 ≤ γ`, then
`iteratedBalancedRefinement [λ₁, λ₂] F` is a `γ`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_two_banach [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) ^ 2 /
      ((lam₂ : ℝ) - (lam₁ : ℝ)) ^ 2 ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) := by
  have h1 : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have h2 : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  exact isGammaCore_two_of_pair_bound hdim hF hFS hlam₁ hext hlam₂
    (div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (sq_pos_of_pos (by linarith)))
    hγ (hausdorffEDist_iteratedBalancedRefinement_pair_le_two_banach hdim hF hFS hlam₁ hext hlam₂)

/-- Exact two-dimensional specialization (`Module.finrank ℝ X = 2`) of
`isGammaCore_iteratedBalancedRefinement_two_banach` (Theorem 1.9, Eq. (1.5),
standard Lean axioms). -/
theorem isGammaCore_iteratedBalancedRefinement_two_banach_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) ^ 2 /
      ((lam₂ : ℝ) - (lam₁ : ℝ)) ^ 2 ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) :=
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  isGammaCore_iteratedBalancedRefinement_two_banach hdim.le hF hFS hlam₁ hext hlam₂ hγ

end MainCoreBanach

section MainCoreHilbert

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Main two-dimensional Euclidean core theorem** (Theorem 1.9, Eq. (1.9),
standard Lean axioms): in a real inner product space `X` of dimension at most `2`, if
`F : M → compactConvexDimLe 2 X` satisfies the `(4, 1)`-finite selection condition, `0 < λ₁`,
`lipschitzExtConst M X ≤ λ₁`, `3 * λ₁ ≤ λ₂`, and
`λ₂ * (1 + 2 * λ₂ / √(λ₂ ^ 2 - λ₁ ^ 2)) ^ 2 ≤ γ`, then `iteratedBalancedRefinement [λ₁, λ₂] F` is
a `γ`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_two_hilbert [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (1 + 2 * (lam₂ : ℝ) /
      Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2)) ^ 2 ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) := by
  have h1 : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁
  have h2 : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hdiff : 0 < (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2 := by nlinarith
  exact isGammaCore_two_of_pair_bound hdim hF hFS hlam₁ hext hlam₂
    (mul_pos (by linarith) (sq_pos_of_pos (by positivity))) hγ
    (hausdorffEDist_iteratedBalancedRefinement_pair_le_two_hilbert hdim hF hFS hlam₁ hext hlam₂)

/-- Exact two-dimensional specialization (`Module.finrank ℝ X = 2`) of
`isGammaCore_iteratedBalancedRefinement_two_hilbert` (Theorem 1.9, Eq. (1.9),
standard Lean axioms). -/
theorem isGammaCore_iteratedBalancedRefinement_two_hilbert_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (1 + 2 * (lam₂ : ℝ) /
      Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2)) ^ 2 ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) :=
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  isGammaCore_iteratedBalancedRefinement_two_hilbert hdim.le hF hFS hlam₁ hext hlam₂ hγ

end MainCoreHilbert

/-! ### 5. Compiling source-divergence disproofs -/

section SourceDivergences

private lemma hilbertCoreBound_one_three_bounds :
    29 < (3 : ℝ) * (1 + 2 * 3 / Real.sqrt (3 ^ 2 - 1 ^ 2)) ^ 2 ∧
      (3 : ℝ) * (1 + 2 * 3 / Real.sqrt (3 ^ 2 - 1 ^ 2)) ^ 2 < 30 := by
  rw [show (3 : ℝ) ^ 2 - 1 ^ 2 = 8 by norm_num]
  have hs_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have heq : (3 : ℝ) * (1 + 2 * 3 / Real.sqrt 8) ^ 2 = (33 + 9 * Real.sqrt 8) / 2 := by
    field_simp [hs_pos.ne']; nlinarith
  rw [heq]; constructor <;> nlinarith

/-- **Formalization note (source divergence for Eq. (1.9))**: the triple
`(λ₁, λ₂, γ) = (1, 3, 25)` does not satisfy the algebraic inequality (1.9)
(`3 * (1 + 6 / √8) ^ 2 = 33/2 + 9√2 > 29 > 25`). -/
theorem not_hilbertCoreBound_one_three_twentyFive :
    ¬ ((3 : ℝ) * (1 + 2 * 3 / Real.sqrt (3 ^ 2 - 1 ^ 2)) ^ 2 ≤ 25) := by
  linarith [hilbertCoreBound_one_three_bounds.1]

/-- **Formalization note (sharp algebraic bound for Eq. (1.9))**: for `(λ₁, λ₂) = (1, 3)`,
`γ = 30` satisfies the algebraic inequality (1.9). -/
theorem hilbertCoreBound_one_three_thirty :
    (3 : ℝ) * (1 + 2 * 3 / Real.sqrt (3 ^ 2 - 1 ^ 2)) ^ 2 ≤ 30 :=
  hilbertCoreBound_one_three_bounds.2.le

@[instance_reducible]
private noncomputable def finTwoTopPseudoEMetric : PseudoEMetricSpace (Fin 2) where
  edist i j := if i = j then 0 else ⊤
  edist_self i := by simp
  edist_comm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  edist_triangle i j k := by by_cases hik : i = k <;> by_cases hij : i = j <;> simp_all

/-- **Formalization note (source divergence for Theorem 1.9 at `λ₁ = 0`)**: omitting
`0 < λ₁` from Eq. (1.5) and Eq. (1.9) fails on extended pseudometric spaces with
`e(M, X) = 0`. On `Fin 2` with `edist 0 1 = ⊤` and `X = EuclideanSpace ℝ (Fin 2)`, the parameters
`(λ₁, λ₂, γ) = (0, 1, 9)` satisfy both Eq. (1.5) and Eq. (1.9), yet
`iteratedBalancedRefinement [0, 1] F 0 = ∅`. -/
theorem exists_counterexample_main_rt_lambda1_zero :
    ∃ (inst : PseudoEMetricSpace (Fin 2)) (F : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x, F x ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2))) ∧
      @HasFinsetLipschitzSelection (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ F 4 1 ∧
      @lipschitzExtConst (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ ≤ ((0 : ℝ≥0) : ℝ≥0∞) ∧
      3 * (0 : ℝ≥0) ≤ (1 : ℝ≥0) ∧
      (1 : ℝ) * (3 * 1 + 0) ^ 2 / (1 - 0) ^ 2 ≤ 9 ∧
      (1 : ℝ) * (1 + 2 * 1 / Real.sqrt (1 ^ 2 - 0 ^ 2)) ^ 2 ≤ 9 ∧
      @iteratedBalancedRefinement (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ [0, 1] F 0 = ∅ := by
  let _ : PseudoEMetricSpace (Fin 2) := finTwoTopPseudoEMetric
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let F : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ if i = 0 then {0} else {e₀}
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have hF : ∀ x, F x ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2)) := fun x ↦ by
    dsimp only [F]; split_ifs <;> exact singleton_mem_compactConvexDimLe 2 _
  have hFS : HasFinsetLipschitzSelection F 4 1 := fun S _ ↦ ⟨fun s ↦ if s.1 = 0 then 0 else e₀,
    fun s ↦ by dsimp only [F]; split_ifs <;> simp,
    fun s t ↦ by change edist _ _ ≤ (1 : ℝ≥0∞) * (if s.1 = t.1 then 0 else ⊤)
                 by_cases hst : s.1 = t.1 <;> simp [hst]⟩
  have hext : lipschitzExtConst (Fin 2) (EuclideanSpace ℝ (Fin 2)) ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    rw [lipschitzExtConst_eq_zero_of_edist_eq_zero_or_top fun i j ↦ by
      change (if i = j then (0 : ℝ≥0∞) else ⊤) = 0 ∨ (if i = j then (0 : ℝ≥0∞) else ⊤) = ⊤
      by_cases h : i = j <;> simp [h]]
    simp
  have hempty : iteratedBalancedRefinement [0, 1] F 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv ↦ by
      have hv1 := balancedRefinement_subset 1 (balancedRefinement 0 F) 0 hv
      have hv0 := mem_balancedRefinement_iff.mp hv1 0
      have hv2 := mem_balancedRefinement_iff.mp hv1 1
      simp only [F, ↓reduceIte, ENNReal.coe_zero, zero_mul, closedThickening_zero,
        Set.mem_singleton_iff] at hv0 hv2
      exact he₀_ne (hv2.symm.trans hv0)
  refine ⟨finTwoTopPseudoEMetric, F, hF, hFS, hext, by norm_num, by norm_num, by norm_num, hempty⟩

/-- Corollary of `exists_counterexample_main_rt_lambda1_zero`: the `λ₁ = 0` counterexample also
refutes the `9`-core property `IsGammaCore 2 9 F (iteratedBalancedRefinement [0, 1] F)`. -/
theorem not_isGammaCore_main_rt_lambda1_zero :
    ∃ (inst : PseudoEMetricSpace (Fin 2)) (F : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x, F x ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2))) ∧
      @HasFinsetLipschitzSelection (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ F 4 1 ∧
      @lipschitzExtConst (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ ≤ ((0 : ℝ≥0) : ℝ≥0∞) ∧
      3 * (0 : ℝ≥0) ≤ (1 : ℝ≥0) ∧
      (1 : ℝ) * (3 * 1 + 0) ^ 2 / (1 - 0) ^ 2 ≤ 9 ∧
      (1 : ℝ) * (1 + 2 * 1 / Real.sqrt (1 ^ 2 - 0 ^ 2)) ^ 2 ≤ 9 ∧
      ¬ @IsGammaCore (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ _ 2 9 F
          (@iteratedBalancedRefinement (Fin 2) (EuclideanSpace ℝ (Fin 2)) inst _ [0, 1] F) := by
  obtain ⟨inst, F, hF, hFS, hext, h3, hB, hH, hempty⟩ := exists_counterexample_main_rt_lambda1_zero
  exact ⟨inst, F, hF, hFS, hext, h3, hB, hH, fun hcore ↦
    Set.not_nonempty_empty (hempty ▸ (hcore.2.1 0).1)⟩

end SourceDivergences

end

end Papers.arxiv_2102_07609
