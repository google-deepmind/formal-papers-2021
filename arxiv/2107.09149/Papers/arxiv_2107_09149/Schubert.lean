module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import PaperLib.Topology.Grassmannian.SchubertRank
public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2107_09149.GrassmannianCW
public import Papers.arxiv_2107_09149.Staircase
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Schubert Varieties, Singular Homology, and Homological Interpretations of $A_{\le k, n}$

This module develops the topological and homological theory of Schubert varieties
$X_\lambda = \overline{X^\circ_\lambda} \subseteq \mathrm{Gr}(k, \mathbb{C}^n)$ using the
unitary CW complex structure from `GrassmannianCW`:

1. **Schubert varieties as closures and CW subcomplexes**: we prove
   $X_\lambda = \{V \mid \forall r,\, r + 1 \le \dim(V \cap E_{p_r + 1})\} =$
   $\bigcup_{\mu \le \lambda} X^\circ_\mu$ via closed rank loci and explicit `flagEchelon`
   perturbations, deduce the Bruhat order closure equivalence
   $X^\circ_\mu \subseteq X_\lambda \iff \mu \le \lambda$, and equip each $X_\lambda$ with a
   finite CW subcomplex structure (`schubertVarietySubcomplex`).
2. **Integral singular homology and Poincaré polynomials**: because all Schubert cells have even
   real dimension $2|\mu|$, every cellular differential of $\mathrm{Gr}(k, \mathbb{C}^n)$ and
   $X_\lambda$ vanishes. Thus $H_i(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z})$ and
   $H_i(X_\lambda; \mathbb{Z})$ are free $\mathbb{Z}$-modules of ranks counting cells of size
   $i / 2$, yielding the Poincaré polynomial identities
   $\sum_{i=0}^{2k(n-k)} \mathrm{rank}(H_i(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z})) y^i =
   P_{(k)^{(n-k)}}(y^2) = \binom{n}{k}_{y^2}$ and
   $\sum_{i=0}^{2|\lambda|} \mathrm{rank}(H_i(X_\lambda; \mathbb{Z})) y^i = P_\lambda(y^2)$,
   as well as $\#[\emptyset, \lambda] = \mathrm{rank}_{\mathbb{Z}}(H_*(X_\lambda; \mathbb{Z}))$.
3. **Geometric and homological interpretations of $A_{\le k, n}$**: for $n \ge 1$ and
   $N \ge n + k$, `avgIntervalCardLe k n` equals both the average number of Schubert cells inside
   $X_\lambda$ and the average total integral homology rank of $X_\lambda$ over Schubert varieties
   of complex dimension $n$ in $\mathrm{Gr}(k, \mathbb{C}^N)$.

## Main declarations

- `Papers.«arxiv-2107.09149».schubertVariety`,
  `Papers.«arxiv-2107.09149».schubertVariety_eq_schubertRankLocus`,
  `Papers.«arxiv-2107.09149».schubertCell_subset_schubertVariety_iff`,
  `Papers.«arxiv-2107.09149».schubertVarietySubcomplex`: closure characterization and finite CW
  subcomplex structure of Schubert varieties.
- `Papers.«arxiv-2107.09149».free_singularHomology_grassmannian`,
  `Papers.«arxiv-2107.09149».finrank_singularHomology_grassmannian`,
  `Papers.«arxiv-2107.09149».poincarePoly_grassmannian`,
  `Papers.«arxiv-2107.09149».poincarePoly_grassmannian_eq_qBinom`: integral singular homology and
  Gaussian Poincaré polynomial of $\mathrm{Gr}(k, \mathbb{C}^n)$.
- `Papers.«arxiv-2107.09149».free_singularHomology_schubertVariety`,
  `Papers.«arxiv-2107.09149».finrank_singularHomology_schubertVariety`,
  `Papers.«arxiv-2107.09149».poincarePoly_schubertVariety`,
  `Papers.«arxiv-2107.09149».totalHomologySchubertVariety`,
  `Papers.«arxiv-2107.09149».card_Icc_bot_eq_finrank_totalHomology`: integral singular homology,
  Poincaré polynomial, and total homology rank of $X_\lambda$.
- `Papers.«arxiv-2107.09149».schubertVarietiesOfDim`,
  `Papers.«arxiv-2107.09149».avgIntervalCardLe_eq_avg_schubertCellCount`,
  `Papers.«arxiv-2107.09149».avgIntervalCardLe_eq_avg_totalHomologyRank`: geometric and homological
  interpretations of $A_{\le k, n}$ for $N \ge n + k$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2.1 (pp. 5–6, lines 323–336, `\label{SS:Grassmannian}`, items (1)–(2)):
  `schubertVariety`, `schubertVariety_eq_schubertRankLocus`,
  `schubertCell_subset_schubertVariety_iff`, `poincarePoly_grassmannian`,
  `poincarePoly_grassmannian_eq_qBinom`, `poincarePoly_schubertVariety`,
  `card_Icc_bot_eq_finrank_totalHomology`, `avgIntervalCardLe_eq_avg_schubertCellCount`,
  `avgIntervalCardLe_eq_avg_totalHomologyRank`.

## Formalization notes

None (beyond the line-322 Schubert cell definition documented in
`Papers.«arxiv-2107.09149».GrassmannianCW`).
-/

public section

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology
open scoped BigOperators DirectSum Polynomial

namespace Papers.arxiv_2107_09149

/-! ### 1. Schubert Varieties, Closure Relations, and CW Subcomplexes -/

/-- The Schubert variety
$X_\lambda = \overline{X^\circ_\lambda} \subseteq \mathrm{Gr}(k, \mathbb{C}^n)$
defined as the topological closure of the Schubert cell `schubertCell hkn lam`. -/
@[expose] noncomputable def schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : Set (TauCeti.finiteGrassmannian ℂ k n) :=
  closure (schubertCell hkn lam)

theorem schubertVariety_def {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertVariety hkn lam = closure (schubertCell hkn lam) := rfl

theorem schubertCell_subset_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertCell hkn lam ⊆ schubertVariety hkn lam :=
  subset_closure

theorem isClosed_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    IsClosed (schubertVariety hkn lam) :=
  isClosed_closure

private theorem finrank_inf_stdFlagSubspace_eq {k n : ℕ} (V : TauCeti.finiteGrassmannian ℂ k n)
    (d : ℕ) :
    Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n d) =
      Module.finrank ℂ ↥(V.toEuclidean ⊓
        TauCeti.finiteGrassmannian.coordSubspace ℂ n (prefixFinset n d)) := by
  let e := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  have hmap : Submodule.map e.toLinearMap
      (V.toEuclidean ⊓ TauCeti.finiteGrassmannian.coordSubspace ℂ n (prefixFinset n d)) =
      V.1 ⊓ stdFlagSubspace n d := by
    rw [← stdFlagSubspace_comap_toLp n d]; ext v
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, LinearEquiv.coe_coe,
      TauCeti.finiteGrassmannian.mem_toEuclidean]
    refine ⟨fun ⟨u, ⟨huV, huF⟩, hue⟩ ↦ hue ▸ ⟨huV, huF⟩, fun ⟨hvV, hvF⟩ ↦ ?_⟩
    exact ⟨e.symm v, ⟨by simpa [e] using hvV, by simpa [e] using hvF⟩, e.apply_symm_apply v⟩
  rw [← hmap, e.finrank_map_eq]

theorem schubertRankLocus_eq_iInter_rankLocus {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertRankLocus hkn lam =
      ⋂ r : Fin k, TauCeti.finiteGrassmannian.rankLocus ℂ k n (k - (r.1 + 1))
        (prefixFinset n ((schubertPivot hkn lam r : ℕ) + 1))ᶜ := by
  ext V
  simp only [mem_schubertRankLocus_iff, Set.mem_iInter,
    TauCeti.finiteGrassmannian.mem_rankLocus_iff]
  refine forall_congr' fun r ↦ ?_
  have hr : r.1 + 1 ≤ k := r.isLt
  rw [TauCeti.finiteGrassmannian.finrank_projCoordSpan_le_iff V (Nat.sub_le k (r.1 + 1)),
    compl_compl, finrank_inf_stdFlagSubspace_eq V _, show k - (k - (r.1 + 1)) = r.1 + 1 by omega]

theorem isClosed_schubertRankLocus {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    IsClosed (schubertRankLocus hkn lam) := by
  rw [schubertRankLocus_eq_iInter_rankLocus]
  exact isClosed_iInter fun r ↦ TauCeti.finiteGrassmannian.isClosed_rankLocus _ _

private theorem linearIndependent_and_flagPivots_of_upper {k n : ℕ}
    (p : Fin k ↪o Fin n) (g : Fin k → Fin n → ℂ)
    (hgt : ∀ r : Fin k, ∀ j : Fin n, (p r : ℕ) < j.1 → g r j = 0)
    (hpiv : ∀ r : Fin k, g r (p r) ≠ 0) :
    LinearIndependent ℂ g ∧
      (Pi.basisFun ℂ (Fin n)).flagPivots (Submodule.span ℂ (Set.range g)) =
        Finset.univ.image p := by
  have hvan : ∀ m ≤ k, ∀ c : Fin k → ℂ, (∀ r : Fin k, m ≤ r.1 → c r = 0) →
      (∀ s : Fin k, (∑ t : Fin k, c t • g t) (p s) = 0) → ∀ r : Fin k, c r = 0 := by
    intro m; induction m with
    | zero => intro _ c hc _ r; exact hc r (Nat.zero_le _)
    | succ m ih =>
      intro hm c hc hsum
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      let r₀ : Fin k := ⟨m, hm_lt⟩
      have hcoord : (∑ t : Fin k, c t • g t) (p r₀) = c r₀ * g r₀ (p r₀) := by
        rw [Finset.sum_apply, Finset.sum_eq_single r₀]
        · simp [smul_eq_mul]
        · intro t _ htr
          rcases lt_or_gt_of_ne htr with hlt | hgt'
          · rw [Pi.smul_apply, smul_eq_mul, hgt t (p r₀) (p.strictMono hlt), mul_zero]
          · have hge : m + 1 ≤ t.1 := by rw [Fin.lt_def] at hgt'; dsimp only [r₀] at hgt'; omega
            rw [hc t hge, zero_smul, Pi.zero_apply]
        · intro hnr; exact absurd (Finset.mem_univ r₀) hnr
      have hcr0 : c r₀ = 0 :=
        (mul_eq_zero.mp (hcoord.symm.trans (hsum r₀))).resolve_right (hpiv r₀)
      refine ih (Nat.le_of_succ_le hm) c (fun r hr ↦ ?_) hsum
      rcases eq_or_lt_of_le hr with heq | hlt
      · have : r = r₀ := Fin.ext heq.symm; exact this ▸ hcr0
      · exact hc r hlt
  have hli : LinearIndependent ℂ g := Fintype.linearIndependent_iff.mpr fun c hc r ↦
    hvan k le_rfl c (fun s hs ↦ absurd hs (not_le_of_gt s.isLt))
      (fun s ↦ by rw [hc, Pi.zero_apply]) r
  have hsub : Finset.univ.image p ⊆
      (Pi.basisFun ℂ (Fin n)).flagPivots (Submodule.span ℂ (Set.range g)) := by
    intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨r, -, rfl⟩
    rw [Module.Basis.mem_flagPivots]
    refine ⟨g r, Submodule.subset_span ⟨r, rfl⟩, ?_, by simpa using hpiv r⟩
    rw [Module.Basis.mem_flag_iff_repr_eq_zero]; intro j hj
    simpa using hgt r j (Fin.lt_def.mp (Fin.succ_le_castSucc_iff.mp hj))
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range g)) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hli, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [Module.Basis.card_flagPivots, hdim, Finset.card_image_of_injective _ p.injective,
    Finset.card_univ, Fintype.card_fin]

private theorem mem_closure_schubertCell_of_le {k n : ℕ} (hkn : k ≤ n)
    {μ lam : YoungDiagram.BoxDiagram k (n - k)} (hle : μ.1 ≤ lam.1)
    {V : TauCeti.finiteGrassmannian ℂ k n} (hV : V ∈ schubertCell hkn μ) :
    V ∈ closure (schubertCell hkn lam) := by
  let b := Pi.basisFun ℂ (Fin n); let pMu := schubertPivot hkn μ
  let pLam := schubertPivot hkn lam
  have hVpiv := (mem_schubertCell_iff_flagPivots hkn μ).mp hV
  have hpr : ∀ r : Fin k, pMu r ∈ b.flagPivots V.1 := fun r ↦
    hVpiv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
  let echelon : Fin k → Fin n → ℂ := fun r ↦ b.flagEchelon V.1 (pMu r)
  have hech_li : LinearIndependent ℂ echelon := ((b.linearIndependent_flagEchelon V.1).comp
    (fun r : Fin k ↦ (⟨pMu r, hpr r⟩ : b.flagPivots V.1))
    (fun r₁ r₂ h ↦ pMu.injective (congrArg Subtype.val h)))
  let frame0 : TauCeti.finiteFullRankFrame ℂ k n := ⟨echelon, hech_li⟩
  have hframe0 : TauCeti.finiteGrassmannian.frameSpan frame0 = V := by
    apply Subtype.ext; rw [TauCeti.finiteGrassmannian.coe_frameSpan]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r ↦
      b.flagEchelon_mem V.1 (pMu r))) ?_
    rw [finrank_span_eq_card hech_li, Fintype.card_fin, V.2]
  have hp_le : ∀ r : Fin k, (pMu r : ℕ) ≤ (pLam r : ℕ) :=
    (schubertPivot_le_iff hkn μ lam).mpr hle
  have hech_gt : ∀ r : Fin k, ∀ j : Fin n, (pLam r : ℕ) < j.1 → echelon r j = 0 := fun r j hj ↦ by
    have hj' : (pMu r : ℕ) < j.1 := lt_of_le_of_lt (hp_le r) hj
    have hmem_flag : b.flagEchelon V.1 (pMu r) ∈ b.flag (pMu r).succ :=
      b.flagEchelon_mem_flag V.1 (pMu r)
    simpa [echelon, b] using (b.mem_flag_iff_repr_eq_zero.mp hmem_flag)
      j (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr hj'))
  let c : Fin k → ℂ := fun r ↦ if echelon r (pLam r) = 0 then 1 else echelon r (pLam r)
  let gFun : ℕ → Fin k → Fin n → ℂ := fun m r ↦
    echelon r + ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ) * c r) • Pi.single (pLam r) (1 : ℂ)
  have hg_props : ∀ m : ℕ, LinearIndependent ℂ (gFun m) ∧
      b.flagPivots (Submodule.span ℂ (Set.range (gFun m))) = Finset.univ.image pLam :=
    fun m ↦ by
      refine linearIndependent_and_flagPivots_of_upper pLam (gFun m) (fun r j hj ↦ ?_) (fun r ↦ ?_)
      · dsimp only [gFun]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hech_gt r j hj,
          Pi.single_apply, ite_eq_right (Fin.ne_of_gt (Fin.lt_def.mpr hj)), mul_zero, add_zero]
      · have hm_pos : ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
        have hm_add : (1 : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) ≠ 0 := by
          have hpos : (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
          have heq : (1 : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) =
              ((1 + ((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [heq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
        dsimp only [gFun, c]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          ite_eq_left rfl, mul_one]
        split_ifs with h0
        · rw [h0, zero_add, mul_one]; exact hm_pos
        · have heq : echelon r (pLam r) + (((m + 1 : ℕ) : ℝ)⁻¹ : ℂ) * echelon r (pLam r) =
              (1 + (((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) * echelon r (pLam r) := by ring
          rw [heq]; exact mul_ne_zero hm_add h0
  let frames : ℕ → TauCeti.finiteFullRankFrame ℂ k n := fun m ↦ ⟨gFun m, (hg_props m).1⟩
  have hmem : ∀ m : ℕ, TauCeti.finiteGrassmannian.frameSpan (frames m) ∈ schubertCell hkn lam :=
    fun m ↦ (mem_schubertCell_iff_flagPivots hkn lam).mpr (by
      rw [TauCeti.finiteGrassmannian.coe_frameSpan]; exact (hg_props m).2)
  have htend_g : Filter.Tendsto (fun m : ℕ ↦ gFun m) Filter.atTop (nhds echelon) := by
    rw [tendsto_pi_nhds]; intro r
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h0 : Filter.Tendsto (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ) * c r))
        Filter.atTop (nhds (0 * c r)) := by
      have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul_const (c r)
      simpa using hc
    rw [zero_mul] at h0
    simpa [gFun] using tendsto_const_nhds.add (h0.smul_const (Pi.single (pLam r) (1 : ℂ)))
  have htend_frames : Filter.Tendsto frames Filter.atTop (nhds frame0) :=
    tendsto_subtype_rng.mpr htend_g
  have htend_V : Filter.Tendsto (fun m : ℕ ↦ TauCeti.finiteGrassmannian.frameSpan (frames m))
      Filter.atTop (nhds V) := by
    rw [← hframe0]
    exact TauCeti.finiteGrassmannian.continuous_frameSpan.continuousAt.tendsto.comp htend_frames
  exact mem_closure_of_tendsto htend_V (Filter.Eventually.of_forall hmem)

/-- **Bruhat closure formula for Schubert varieties**:
$X_\lambda = \overline{X^\circ_\lambda} = \bigcup_{\mu \le \lambda} X^\circ_\mu$. -/
theorem schubertVariety_eq_schubertRankLocus {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertVariety hkn lam = schubertRankLocus hkn lam := by
  refine subset_antisymm
    (closure_minimal ((schubertCell_subset_schubertRankLocus_iff hkn lam lam).mpr le_rfl)
      (isClosed_schubertRankLocus hkn lam)) ?_
  rw [schubertRankLocus_eq_biUnion_schubertCell]
  refine Set.iUnion₂_subset fun μ hle V hV ↦ mem_closure_schubertCell_of_le hkn hle hV

theorem schubertVariety_eq_biUnion_schubertCell {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertVariety hkn lam =
      ⋃ (μ : YoungDiagram.BoxDiagram k (n - k)) (_ : μ.1 ≤ lam.1), schubertCell hkn μ := by
  rw [schubertVariety_eq_schubertRankLocus, schubertRankLocus_eq_biUnion_schubertCell]

/-- **Closure relation for Schubert cells**:
$X^\circ_\mu \subseteq X_\lambda \iff \mu \le \lambda$. -/
theorem schubertCell_subset_schubertVariety_iff {k n : ℕ} (hkn : k ≤ n)
    (μ lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertCell hkn μ ⊆ schubertVariety hkn lam ↔ μ.1 ≤ lam.1 := by
  rw [schubertVariety_eq_schubertRankLocus, schubertCell_subset_schubertRankLocus_iff]

theorem schubertVariety_mono {k n : ℕ} (hkn : k ≤ n)
    {μ lam : YoungDiagram.BoxDiagram k (n - k)} (h : μ.1 ≤ lam.1) :
    schubertVariety hkn μ ⊆ schubertVariety hkn lam := by
  rw [schubertVariety_eq_biUnion_schubertCell, schubertVariety_eq_biUnion_schubertCell]
  exact Set.iUnion₂_subset fun ν hν ↦ Set.subset_iUnion₂_of_subset ν (hν.trans h) Subset.rfl

/-- Each Schubert variety $X_\lambda \subseteq \mathrm{Gr}(k, \mathbb{C}^n)$ as a CW subcomplex
of `grassmannianCWComplex hkn`, carrying all cells $\mu \le \lambda$. -/
@[expose] noncomputable def schubertVarietySubcomplex {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    let _ := grassmannianCWComplex hkn
    Topology.CWComplex.Subcomplex (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) :=
  let _ := grassmannianCWComplex hkn
  { carrier := schubertVariety hkn lam
    I := fun m ↦
      {c : Topology.RelCWComplex.cell (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) m |
        (c : SchubertCellIdx k n m).1.1 ≤ lam.1}
    closed' := isClosed_schubertVariety hkn lam
    union' := by
      simp only [Set.empty_union, schubertVariety_eq_biUnion_schubertCell]
      ext V; simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨m, c, hVc⟩ ↦ ?_, fun ⟨μ, hμ, hV⟩ ↦ ?_⟩
      · have hc : (c.1 : SchubertCellIdx k n m).1.1 ≤ lam.1 := c.2
        have hopen : Topology.RelCWComplex.openCell
            (C := (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))) m c.1 =
            schubertCell hkn (c.1 : SchubertCellIdx k n m).1 :=
          openCell_grassmannianCWComplex hkn c.1
        rw [hopen] at hVc
        exact ⟨c.1.1, hc, hVc⟩
      · let c₀ : Topology.RelCWComplex.cell (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))
            (2 * μ.1.card) := (⟨μ, rfl⟩ : SchubertCellIdx k n (2 * μ.1.card))
        refine ⟨2 * μ.1.card, ⟨c₀, hμ⟩, ?_⟩
        have hopen : Topology.RelCWComplex.openCell
            (C := (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))) (2 * μ.1.card) c₀ =
            schubertCell hkn μ :=
          openCell_grassmannianCWComplex hkn c₀
        rw [hopen]; exact hV }

@[simp]
theorem coe_schubertVarietySubcomplex {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    let _ := grassmannianCWComplex hkn
    ((schubertVarietySubcomplex hkn lam :
      Topology.CWComplex.Subcomplex (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))) :
        Set (TauCeti.finiteGrassmannian ℂ k n)) = schubertVariety hkn lam := rfl

theorem finite_schubertVarietySubcomplex {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    let _ := grassmannianCWComplex hkn
    let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
    Topology.RelCWComplex.Finite
      (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n)) := by
  let _ := grassmannianCWComplex hkn
  have := finite_grassmannianCWComplex hkn
  exact Topology.RelCWComplex.Subcomplex.finite_subcomplex_of_finite
    (schubertVarietySubcomplex hkn lam)

/-! ### 2. Integral Singular Homology and Poincaré Polynomials -/

section EvenCellHomology

private theorem isZero_cellularChainComplex_X_of_isEmpty {X : Type} [TopologicalSpace X]
    [T2Space X] (C : Set X) [Topology.CWComplex C] (R : ModuleCat.{0} ℤ) (m : ℕ)
    [IsEmpty (Topology.RelCWComplex.cell C m)] :
    IsZero ((TauCeti.cellularChainComplex C R).X m) := by
  rw [TauCeti.cellularChainComplex_X]
  exact TauCeti.isZero_cellularChainGroup C m R

private theorem cellularChainComplex_d_eq_zero_of_odd_isEmpty {X : Type} [TopologicalSpace X]
    [T2Space X] (C : Set X) [Topology.CWComplex C]
    (heven : ∀ m : ℕ, Odd m → IsEmpty (Topology.RelCWComplex.cell C m))
    (R : ModuleCat.{0} ℤ) (j m : ℕ) :
    (TauCeti.cellularChainComplex C R).d j m = 0 := by
  by_cases hjm : j = m + 1
  · subst hjm
    rcases Nat.even_or_odd m with hm | hm
    · have : IsEmpty (Topology.RelCWComplex.cell C (m + 1)) := heven (m + 1) hm.add_one
      exact (isZero_cellularChainComplex_X_of_isEmpty C R (m + 1)).eq_of_src _ _
    · have : IsEmpty (Topology.RelCWComplex.cell C m) := heven m hm
      exact (isZero_cellularChainComplex_X_of_isEmpty C R m).eq_of_tgt _ _
  · exact (TauCeti.cellularChainComplex C R).shape j m fun h ↦ hjm h.symm

private noncomputable def singularHomologyIsoCellularChainGroup_of_even {X : Type}
    [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C]
    (heven : ∀ m : ℕ, Odd m → IsEmpty (Topology.RelCWComplex.cell C m))
    (R : ModuleCat.{0} ℤ) (m : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj R).obj
        (TopCat.of C) ≅ TauCeti.cellularChainGroup C R m :=
  let K := TauCeti.cellularChainComplex C R
  have hd : ∀ a b : ℕ, K.d a b = 0 := cellularChainComplex_d_eq_zero_of_odd_isEmpty C heven R
  (TauCeti.cellularSingularHomologyIsoOfCWComplex C R m).symm ≪≫
    (K.isoHomologyπ _ m rfl (hd _ m)).symm ≪≫ K.iCyclesIso m _ rfl (hd m _) ≪≫
    eqToIso (TauCeti.cellularChainComplex_X C R m)

private noncomputable def isoCellularChainGroup_grassmannian {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    let _ := grassmannianCWComplex hkn
    ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.finiteGrassmannian ℂ k n)) ≅
      let _ := grassmannianCWComplex hkn
      TauCeti.cellularChainGroup (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))
        (ModuleCat.of ℤ ℤ) m :=
  let _ := grassmannianCWComplex hkn
  let K := TauCeti.cellularChainComplex
    (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) (ModuleCat.of ℤ ℤ)
  have hd : ∀ a b : ℕ, K.d a b = 0 := cellularChainComplex_d_eq_zero_of_odd_isEmpty
    (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))
    (fun _ hd ↦ isEmpty_schubertCellIdx_of_odd hd) (ModuleCat.of ℤ ℤ)
  (TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) m).symm ≪≫
    (K.isoHomologyπ _ m rfl (hd _ m)).symm ≪≫ K.iCyclesIso m _ rfl (hd m _) ≪≫
    eqToIso (TauCeti.cellularChainComplex_X
      (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) (ModuleCat.of ℤ ℤ) m)

private noncomputable def isoCellularChainGroup_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    let _ := grassmannianCWComplex hkn
    ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam)) ≅
      let _ := grassmannianCWComplex hkn
      let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
      TauCeti.cellularChainGroup
        (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n))
        (ModuleCat.of ℤ ℤ) m := by
  let _ := grassmannianCWComplex hkn
  let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
  have heven : ∀ d : ℕ, Odd d →
      IsEmpty (Topology.RelCWComplex.cell
        (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n)) d) :=
    fun d hd ↦ ⟨fun c ↦
      (isEmpty_schubertCellIdx_of_odd hd).false (c.1 : SchubertCellIdx k n d)⟩
  exact singularHomologyIsoCellularChainGroup_of_even
    (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n))
    heven (ModuleCat.of ℤ ℤ) m

end EvenCellHomology

/-- Every integral singular homology group $H_m(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z})$ is a
free $\mathbb{Z}$-module. -/
theorem free_singularHomology_grassmannian {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.finiteGrassmannian ℂ k n))) := by
  let _ := grassmannianCWComplex hkn
  exact Module.Free.of_equiv (isoCellularChainGroup_grassmannian hkn m).symm.toLinearEquiv

/-- Rank of $H_m(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z})$ as a free $\mathbb{Z}$-module:
it counts Schubert cells $\lambda \subseteq k \times (n - k)$ of size $|\lambda| = m / 2$. -/
theorem finrank_singularHomology_grassmannian {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.finiteGrassmannian ℂ k n))) =
      Nat.card (SchubertCellIdx k n m) := by
  let _ := grassmannianCWComplex hkn
  have hfin : _root_.Finite (SchubertCellIdx k n m) := schubertCellIdx_finite k n m
  rw [(isoCellularChainGroup_grassmannian hkn m).toLinearEquiv.finrank_eq,
    TauCeti.finrank_cellularChainGroup (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n))
      (ModuleCat.of ℤ ℤ) m]
  change Nat.card (SchubertCellIdx k n m) * Module.finrank ℤ ℤ = _
  rw [Module.finrank_self, mul_one]

theorem intervalPoly_transpose (lam : YoungDiagram) :
    intervalPoly lam.transpose = intervalPoly lam := by
  rw [intervalPoly_eq_sum, intervalPoly_eq_sum]
  refine Finset.sum_bij (fun ν _ ↦ ν.transpose)
    (fun ν hν ↦ Finset.mem_Icc.mpr ⟨bot_le,
      (YoungDiagram.transpose_mono (Finset.mem_Icc.mp hν).2).trans_eq
        (YoungDiagram.transpose_transpose lam)⟩)
    (fun _ _ _ _ h ↦ YoungDiagram.transpose_eq_iff.mp h)
    (fun μ hμ ↦ ⟨μ.transpose, Finset.mem_Icc.mpr
      ⟨bot_le, YoungDiagram.transpose_mono (Finset.mem_Icc.mp hμ).2⟩,
      YoungDiagram.transpose_transpose μ⟩)
    (fun ν _ ↦ by simp [YoungDiagram.card_transpose])

theorem rectDiagram_transpose (a b : ℕ) : (rectDiagram a b).transpose = rectDiagram b a := by
  rw [YoungDiagram.ext_iff, Finset.ext_iff]; rintro ⟨i, j⟩
  change (i, j) ∈ (rectDiagram a b).transpose ↔ (i, j) ∈ rectDiagram b a
  rw [YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, rowLen_rectDiagram, rowLen_rectDiagram]
  change i < (if j < a then b else 0) ↔ j < (if i < b then a else 0)
  by_cases hi : i < b <;> by_cases hj : j < a <;> simp [hi, hj]

theorem intervalPoly_rectDiagram_comm (a b : ℕ) :
    intervalPoly (rectDiagram a b) = intervalPoly (rectDiagram b a) := by
  rw [← rectDiagram_transpose a b, intervalPoly_transpose]

/-- **Poincaré polynomial of the complex Grassmannian**:
$\sum_{i=0}^{2k(n-k)} \mathrm{rank}(H_i(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z}))\, y^i =
P_{(k)^{(n-k)}}(y^2)$. -/
theorem poincarePoly_grassmannian {k n : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Finset.range (2 * (k * (n - k)) + 1),
      Polynomial.C (Module.finrank ℤ
        (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.finiteGrassmannian ℂ k n))) : ℤ) *
        Polynomial.X ^ i =
      (intervalPoly (rectDiagram (n - k) k)).comp (Polynomial.X ^ 2) := by
  classical
  simp_rw [finrank_singularHomology_grassmannian hkn]
  have hterm : ∀ i : ℕ, Polynomial.C (Nat.card (SchubertCellIdx k n i) : ℤ) * Polynomial.X ^ i =
      ∑ lam ∈ Finset.univ.filter (fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
        2 * lam.1.card = i), (Polynomial.X : ℤ[X]) ^ (2 * lam.1.card) := fun i ↦ by
    have hcard : Nat.card (SchubertCellIdx k n i) =
        (Finset.univ.filter fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
          2 * lam.1.card = i).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)])
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, map_sum, map_one,
      Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ hmem ↦ by rw [(Finset.mem_filter.mp hmem).2]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
      2 * lam.1.card) (t := Finset.range (2 * (k * (n - k)) + 1)) (fun lam _ ↦ by
    have hle : lam.1.card ≤ k * (n - k) := by
      simpa using Finset.card_le_card
        (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.BoxDiagram.le_boxTop lam))
    exact Finset.mem_range.mpr (by omega))]
  rw [← intervalPoly_rectDiagram_comm k (n - k), intervalPoly_eq_sum, Polynomial.sum_comp,
    ← Finset.sum_attach (Finset.Icc (⊥ : YoungDiagram) (rectDiagram k (n - k)))]
  symm; refine Fintype.sum_equiv (iccBotRectEquivBoxDiagram k (n - k)) _ _ fun _ ↦ ?_
  rw [Polynomial.X_pow_comp, ← pow_mul]; rfl

/-- **Gaussian Poincaré polynomial identity**:
$\sum_{i=0}^{2k(n-k)} \mathrm{rank}(H_i(\mathrm{Gr}(k, \mathbb{C}^n); \mathbb{Z}))\, y^i =
\binom{n}{k}_{y^2}$. -/
theorem poincarePoly_grassmannian_eq_qBinom {k n : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Finset.range (2 * (k * (n - k)) + 1),
      Polynomial.C (Module.finrank ℤ
        (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.finiteGrassmannian ℂ k n))) : ℤ) *
        Polynomial.X ^ i =
      (QAnalogue.polyQBinom ℤ n k).comp (Polynomial.X ^ 2) := by
  rw [poincarePoly_grassmannian hkn, ← intervalPoly_rectDiagram_comm,
    intervalPoly_rectDiagram, show (n - k) + k = n by omega]

/-- Every integral singular homology group $H_m(X_\lambda; \mathbb{Z})$ of a Schubert variety is
a free $\mathbb{Z}$-module. -/
theorem free_singularHomology_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) := by
  let _ := grassmannianCWComplex hkn
  exact Module.Free.of_equiv (isoCellularChainGroup_schubertVariety hkn lam m).symm.toLinearEquiv

private theorem finite_cell_schubertVarietySubcomplex {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    let _ := grassmannianCWComplex hkn
    let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
    _root_.Finite (Topology.RelCWComplex.cell
      (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n)) m) :=
  let _ := grassmannianCWComplex hkn
  let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
  have := finite_schubertVarietySubcomplex hkn lam
  Topology.RelCWComplex.FiniteType.finite_cell m

/-- Every integral singular homology group $H_m(X_\lambda; \mathbb{Z})$ of a Schubert variety is
finitely generated over $\mathbb{Z}$. -/
theorem finite_singularHomology_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) := by
  let _ := grassmannianCWComplex hkn
  let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
  let _ := finite_cell_schubertVarietySubcomplex hkn lam m
  exact Module.Finite.equiv (isoCellularChainGroup_schubertVariety hkn lam m).symm.toLinearEquiv

/-- Rank of $H_m(X_\lambda; \mathbb{Z})$ as a free $\mathbb{Z}$-module:
it counts partitions $\mu \in [\emptyset, \lambda]$ of size $|\mu| = m / 2$. -/
theorem finrank_singularHomology_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) =
      Nat.card {μ : YoungDiagram // μ ∈ Finset.Icc (⊥ : YoungDiagram) lam.1 ∧ 2 * μ.card = m} := by
  let _ := grassmannianCWComplex hkn
  let _ := Topology.CWComplex.Subcomplex.instCWComplex (schubertVarietySubcomplex hkn lam)
  let _ := finite_cell_schubertVarietySubcomplex hkn lam m
  rw [(isoCellularChainGroup_schubertVariety hkn lam m).toLinearEquiv.finrank_eq,
    TauCeti.finrank_cellularChainGroup
      (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n))
      (ModuleCat.of ℤ ℤ) m]
  change Nat.card (Topology.RelCWComplex.cell
    (schubertVarietySubcomplex hkn lam : Set (TauCeti.finiteGrassmannian ℂ k n)) m) *
      Module.finrank ℤ ℤ = _
  rw [Module.finrank_self, mul_one]
  refine Nat.card_congr
    { toFun := fun c ↦
        ⟨(c.1 : SchubertCellIdx k n m).1.1, Finset.mem_Icc.mpr ⟨bot_le, c.2⟩,
          (c.1 : SchubertCellIdx k n m).2⟩
      invFun := fun μ ↦ ⟨(⟨⟨μ.1, YoungDiagram.fitsInBox_iff.mpr
          ⟨(YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp μ.2.1).2 0).trans
              lam.colLen_zero_le,
            (YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp μ.2.1).2 0).trans
              (lam.rowLen_le 0)⟩⟩, μ.2.2⟩ : SchubertCellIdx k n m), (Finset.mem_Icc.mp μ.2.1).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Poincaré polynomial of a Schubert variety**:
$\sum_{i=0}^{2|\lambda|} \mathrm{rank}(H_i(X_\lambda; \mathbb{Z}))\, y^i = P_\lambda(y^2)$. -/
theorem poincarePoly_schubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    ∑ i ∈ Finset.range (2 * lam.1.card + 1),
      Polynomial.C (Module.finrank ℤ
        (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) : ℤ) *
        Polynomial.X ^ i =
      (intervalPoly lam.1).comp (Polynomial.X ^ 2) := by
  classical
  simp_rw [finrank_singularHomology_schubertVariety hkn lam]
  have hterm : ∀ i : ℕ, Polynomial.C (Nat.card
      {μ : YoungDiagram // μ ∈ Finset.Icc (⊥ : YoungDiagram) lam.1 ∧ 2 * μ.card = i} : ℤ) *
        Polynomial.X ^ i =
      ∑ μ ∈ (Finset.Icc (⊥ : YoungDiagram) lam.1).filter (fun μ ↦ 2 * μ.card = i),
        (Polynomial.X : ℤ[X]) ^ (2 * μ.card) := fun i ↦ by
    have hcard : Nat.card
        {μ : YoungDiagram // μ ∈ Finset.Icc (⊥ : YoungDiagram) lam.1 ∧ 2 * μ.card = i} =
        ((Finset.Icc (⊥ : YoungDiagram) lam.1).filter fun μ ↦ 2 * μ.card = i).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.mem_filter, and_comm])
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, map_sum, map_one,
      Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ hmem ↦ by rw [(Finset.mem_filter.mp hmem).2]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun μ : YoungDiagram ↦ 2 * μ.card)
    (t := Finset.range (2 * lam.1.card + 1)) (fun μ hμ ↦ Finset.mem_range.mpr (by
      have hle : μ.card ≤ lam.1.card := Finset.card_le_card
        (YoungDiagram.cells_subset_iff.mpr (Finset.mem_Icc.mp hμ).2)
      omega))]
  rw [intervalPoly_eq_sum, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp [← pow_mul, mul_comm]

/-- Total integral singular homology module
$H_*(X_\lambda, \mathbb{Z}) = \bigoplus_{i=0}^{2|\lambda|} H_i(X_\lambda, \mathbb{Z})$. -/
noncomputable abbrev totalHomologySchubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : Type :=
  ⨁ i : Fin (2 * lam.1.card + 1),
    ↥(((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i.1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam)))

/-- $H_*(X_\lambda, \mathbb{Z})$ is a free $\mathbb{Z}$-module. -/
theorem free_totalHomologySchubertVariety {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Module.Free ℤ (totalHomologySchubertVariety hkn lam) := by
  let _ := fun i : Fin (2 * lam.1.card + 1) ↦ free_singularHomology_schubertVariety hkn lam i.1
  convert Module.Free.directSum ℤ
    (fun i : Fin (2 * lam.1.card + 1) ↦
      ↥(((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i.1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))))
  exact Subsingleton.elim _ _

/-- Total homology rank formula:
$\#[\emptyset, \lambda] = P_\lambda(1) =
\sum_{i=0}^{2|\lambda|} \mathrm{rank}(H_i(X_\lambda; \mathbb{Z})) =
\mathrm{rank}_{\mathbb{Z}}(H_*(X_\lambda; \mathbb{Z}))$. -/
theorem card_Icc_bot_eq_finrank_totalHomology {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (Finset.Icc (⊥ : YoungDiagram) lam.1).card =
      Module.finrank ℤ (totalHomologySchubertVariety hkn lam) ∧
      ((Finset.Icc (⊥ : YoungDiagram) lam.1).card : ℤ) = (intervalPoly lam.1).eval 1 ∧
      (Finset.Icc (⊥ : YoungDiagram) lam.1).card = ∑ i ∈ Finset.range (2 * lam.1.card + 1),
        Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) := by
  have hev := congrArg (Polynomial.evalRingHom (1 : ℤ)) (poincarePoly_schubertVariety hkn lam)
  simp only [Polynomial.coe_evalRingHom, map_sum, map_mul, Polynomial.eval_C, map_pow,
    Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_comp] at hev
  rw [Polynomial.eval_pow, Polynomial.eval_X, one_pow, eval_intervalPoly_one lam.1] at hev
  have hsum : (Finset.Icc (⊥ : YoungDiagram) lam.1).card =
      ∑ i ∈ Finset.range (2 * lam.1.card + 1),
        Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) := by
    exact_mod_cast hev.symm
  have htot : Module.finrank ℤ (totalHomologySchubertVariety hkn lam) =
      ∑ i ∈ Finset.range (2 * lam.1.card + 1),
        Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))) := by
    let _ := fun i : Fin (2 * lam.1.card + 1) ↦ free_singularHomology_schubertVariety hkn lam i.1
    let _ := fun i : Fin (2 * lam.1.card + 1) ↦ finite_singularHomology_schubertVariety hkn lam i.1
    rw [← Fin.sum_univ_eq_sum_range]
    convert Module.finrank_directSum (R := ℤ)
      (fun i : Fin (2 * lam.1.card + 1) ↦
        ↥(((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) i.1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(schubertVariety hkn lam))))
    exact Subsingleton.elim _ _
  exact ⟨hsum.trans htot.symm, (eval_intervalPoly_one lam.1).symm, hsum⟩

/-! ### 3. Geometric and Homological Interpretations of $A_{\le k, n}$ for $N \ge n + k$ -/

/-- Finset of diagrams `lam ∈ BoxDiagram k (N - k)` indexing Schubert varieties of complex
dimension `n` (real dimension `2n`) in `Gr(k, ℂ^N)`. -/
@[expose] noncomputable def schubertVarietiesOfDim (k N n : ℕ) :
    Finset (YoungDiagram.BoxDiagram k (N - k)) :=
  Finset.univ.filter fun lam ↦ lam.1.card = n

theorem mem_schubertVarietiesOfDim_iff {k N n : ℕ} {lam : YoungDiagram.BoxDiagram k (N - k)} :
    lam ∈ schubertVarietiesOfDim k N n ↔ lam.1.card = n := by
  simp [schubertVarietiesOfDim]

private theorem colLen_pos_of_card_pos {lam : YoungDiagram} (h : 0 < lam.card) :
    0 < lam.colLen 0 := by
  by_contra h0
  have hcol : lam.colLen 0 = 0 := by omega
  have hbot : lam = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [YoungDiagram.rowLen_bot,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans_le (Nat.zero_le i))])
  subst hbot; simp at h

private theorem rowLen_zero_le_card (lam : YoungDiagram) : lam.rowLen 0 ≤ lam.card := by
  rw [← YoungDiagram.colLen_transpose, ← YoungDiagram.card_transpose]
  rw [YoungDiagram.card_eq_sum_range_rowLen lam.transpose le_rfl]
  calc lam.transpose.colLen 0 = ∑ _i ∈ Finset.range (lam.transpose.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (lam.transpose.colLen 0), lam.transpose.rowLen i :=
      Finset.sum_le_sum fun i hi ↦ YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))

private def lenLeEquivSchubertVarietiesOfDim {k N n : ℕ} (hn : 1 ≤ n) (hN : n + k ≤ N) :
    {lam : YoungDiagram // lam ∈ PartitionsOfLenLe k ∧ lam.card = n} ≃
      schubertVarietiesOfDim k N n where
  toFun lam := ⟨⟨lam.1, YoungDiagram.fitsInBox_iff.mpr
    ⟨lam.2.1, (rowLen_zero_le_card lam.1).trans (by rw [lam.2.2]; omega)⟩⟩,
    mem_schubertVarietiesOfDim_iff.mpr lam.2.2⟩
  invFun lam := ⟨lam.1.1, lam.1.colLen_zero_le, mem_schubertVarietiesOfDim_iff.mp lam.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_schubertVarietiesOfDim_eq {k N n : ℕ} (hn : 1 ≤ n) (hN : n + k ≤ N) :
    (schubertVarietiesOfDim k N n).card = ∑ j ∈ Finset.Icc 1 k, countPartitionsOfLen j n := by
  rw [sum_countPartitionsOfLen_Icc_eq_card_lenLe hn,
    Nat.card_congr (lenLeEquivSchubertVarietiesOfDim hn hN), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private theorem sum_card_Icc_schubertVarietiesOfDim_eq {k N n : ℕ} (hn : 1 ≤ n) (hN : n + k ≤ N) :
    ∑ lam ∈ schubertVarietiesOfDim k N n, (Finset.Icc (⊥ : YoungDiagram) lam.1).card =
      ∑ j ∈ Finset.Icc 1 k, sumIntervals j n := by
  simp_rw [sumIntervals_def, shiftedSumIntervals_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_bij (fun lam _ ↦ lam.1) (fun lam hlam ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_schubertVarietiesOfDim_iff] at hlam
      refine Finset.mem_biUnion.mpr ⟨lam.1.colLen 0, Finset.mem_Icc.mpr
        ⟨colLen_pos_of_card_pos (by omega), lam.colLen_zero_le⟩,
        mem_shiftedPartitionFinset_iff.mpr ⟨rfl, by simp [hlam]⟩⟩
    · rw [Finset.mem_biUnion] at hμ
      obtain ⟨j, hj, hmem⟩ := hμ
      obtain ⟨hcol, hcard⟩ := mem_shiftedPartitionFinset_iff.mp hmem
      simp only [zero_mul, add_zero] at hcard
      have hfit : μ.FitsInBox k (N - k) := YoungDiagram.fitsInBox_iff.mpr
        ⟨hcol ▸ (Finset.mem_Icc.mp hj).2, (rowLen_zero_le_card μ).trans (by omega)⟩
      exact ⟨⟨μ, hfit⟩, mem_schubertVarietiesOfDim_iff.mpr hcard, rfl⟩
  · intro i _ j _ hij
    simp only [Finset.disjoint_left, mem_shiftedPartitionFinset_iff]
    exact fun _ hxi hxj ↦ hij (hxi.1.symm.trans hxj.1)

/-- **Geometric interpretation of $A_{\le k, n}$**: for $n \ge 1$ and $N \ge n + k$,
`avgIntervalCardLe k n` is the average number of Schubert cells contained in the closure $X_\lambda$
over all Schubert varieties $X_\lambda \subseteq \mathrm{Gr}(k, \mathbb{C}^N)$ of complex
dimension $n$. -/
theorem avgIntervalCardLe_eq_avg_schubertCellCount {k N n : ℕ} (hn : 1 ≤ n) (hN : n + k ≤ N) :
    avgIntervalCardLe k n =
      (∑ lam ∈ schubertVarietiesOfDim k N n,
        (Nat.card {μ : YoungDiagram.BoxDiagram k (N - k) //
          schubertCell (by omega : k ≤ N) μ ⊆ schubertVariety (by omega : k ≤ N) lam} : ℝ)) /
        (schubertVarietiesOfDim k N n).card := by
  have hkn : k ≤ N := by omega
  have hcell : ∀ lam : YoungDiagram.BoxDiagram k (N - k),
      Nat.card {μ : YoungDiagram.BoxDiagram k (N - k) //
        schubertCell hkn μ ⊆ schubertVariety hkn lam} =
        (Finset.Icc (⊥ : YoungDiagram) lam.1).card := fun lam ↦ by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun μ ↦ ⟨μ.1.1, Finset.mem_Icc.mpr ⟨bot_le,
          (schubertCell_subset_schubertVariety_iff hkn μ.1 lam).mp μ.2⟩⟩
        invFun := fun ν ↦ ⟨⟨ν.1, YoungDiagram.fitsInBox_iff.mpr
          ⟨(YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp ν.2).2 0).trans lam.colLen_zero_le,
            (YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp ν.2).2 0).trans (lam.rowLen_le 0)⟩⟩,
          (schubertCell_subset_schubertVariety_iff hkn _ lam).mpr (Finset.mem_Icc.mp ν.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simp_rw [hcell]
  rw [avgIntervalCardLe_def, ← Nat.cast_sum, ← sum_card_Icc_schubertVarietiesOfDim_eq hn hN,
    ← Nat.cast_sum, card_schubertVarietiesOfDim_eq hn hN, Nat.cast_sum]

/-- **Homological interpretation of $A_{\le k, n}$**: for $n \ge 1$ and $N \ge n + k$,
`avgIntervalCardLe k n` is the average total integral homology rank
$\mathrm{rank}_{\mathbb{Z}}(H_*(X_\lambda; \mathbb{Z}))$ over all Schubert varieties
$X_\lambda \subseteq \mathrm{Gr}(k, \mathbb{C}^N)$ of complex dimension $n$. -/
theorem avgIntervalCardLe_eq_avg_totalHomologyRank {k N n : ℕ} (hn : 1 ≤ n) (hN : n + k ≤ N) :
    avgIntervalCardLe k n =
      (∑ lam ∈ schubertVarietiesOfDim k N n,
        (Module.finrank ℤ (totalHomologySchubertVariety (by omega : k ≤ N) lam) : ℝ)) /
        (schubertVarietiesOfDim k N n).card := by
  have hkn : k ≤ N := by omega
  have htot : ∀ lam : YoungDiagram.BoxDiagram k (N - k),
      Module.finrank ℤ (totalHomologySchubertVariety hkn lam) =
        (Finset.Icc (⊥ : YoungDiagram) lam.1).card :=
    fun lam ↦ (card_Icc_bot_eq_finrank_totalHomology hkn lam).1.symm
  simp_rw [htot]
  rw [avgIntervalCardLe_def, ← Nat.cast_sum, ← sum_card_Icc_schubertVarietiesOfDim_eq hn hN,
    ← Nat.cast_sum, card_schubertVarietiesOfDim_eq hn hN, Nat.cast_sum]

end Papers.arxiv_2107_09149
