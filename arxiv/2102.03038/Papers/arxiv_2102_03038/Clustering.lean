module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.MinimaxClustering
public import Papers.arxiv_2102_03038.Factors

/-!
# Multi-Product Personalized Pricing: Clustering Consumer Types

Formalization of Section 3 (``, lines 198–224) of Guillermo Gallego and
Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized Pricing"
(`arXiv:2102.03038v2`):

1. **Cluster-restricted profit functionals, spread, and per-cluster robust factor**:
   cluster weight `clusterSegmentWeight`, cluster personalized profit `clusterPersonalizedProfit`,
   cluster single-factor profit `clusterSingleFactorProfit`, cluster filtered and factor demands
   `clusterFilteredDemand` and `clusterFactorDemand`, normalized cluster price ratios
   `clusterMinPriceRatio` and `clusterMaxPriceRatio`, spread `clusterPriceRatioSpread`, bound
   factor `clusterBoundFactor`, per-cluster single-factor performance bound
   `clusterPersonalizedProfit_le_clusterBoundFactor_mul` (and its substitutes corollary
   `clusterPersonalizedProfit_le_clusterBoundFactor_of_substitutes`), and geometric-mean cluster
   robust factor `clusterRobustFactor` attaining `Optimization.clusterMaxRatio`
   (`clusterPriceRatioSpread_clusterRobustFactor_eq`,
   `one_add_log_clusterMaxRatio_le_clusterBoundFactor`).
2. **`K`-cluster partition performance guarantee and extreme regimes**:
   partition profit decomposition `optPersonalizedProfit_eq_sum_clusterPersonalizedProfit`,
   partition single-factor profit `partitionSingleFactorProfit`, the `K`-cluster robust pricing
   bound `optPersonalizedProfit_le_maxClusterRatio_bound_mul`, specialization to `K = 1`
   (`P = {Finset.univ}`) recovering Theorem 2 (`optPersonalizedProfit_le_singleton_univ_bound_mul`),
   and specialization to `K = Fintype.card M` (`P = Finset.univ.image singleton`) where
   `Optimization.maxClusterRatio pBar P = 1`,
   `1 + Real.log (Optimization.maxClusterRatio pBar P) = 1`,
   and `partitionSingleFactorProfit` recovers `optPersonalizedProfit` exactly.
3. **Product-segment graph equivalence and Farthest-Point-First (FPF) approximation**:
   product-segment vertex pair `ProductSegmentPair`, same-product adjacency `SameProductAdj`,
   edge price ratio `edgePriceRatio`, exact cluster-ratio graph equivalence
   `clusterMaxRatio_eq_sup_edgePriceRatio`, logarithmic `2`-approximation
   `clustering_fpf_log_two_approx`, worst-case bound-factor guarantee
   `clustering_fpf_boundFactor_approx`, end-to-end FPF cluster-pricing guarantee
   `optPersonalizedProfit_le_fpf_bound_mul`, and concrete counterexamples
   `clustering_pairwiseMaxRatio_not_triangle` and `clustering_fpf_not_two_approx_raw`.

## Main declarations

- `Papers.arxiv_2102_03038.clusterSegmentWeight`,
  `Papers.arxiv_2102_03038.clusterPersonalizedProfit`,
  `Papers.arxiv_2102_03038.clusterSingleFactorProfit`,
  `Papers.arxiv_2102_03038.clusterMinPriceRatio`,
  `Papers.arxiv_2102_03038.clusterMaxPriceRatio`,
  `Papers.arxiv_2102_03038.clusterPriceRatioSpread`,
  `Papers.arxiv_2102_03038.clusterBoundFactor`,
  `Papers.arxiv_2102_03038.clusterPersonalizedProfit_le_clusterBoundFactor_mul`,
  `Papers.arxiv_2102_03038.clusterRobustFactor`,
  `Papers.arxiv_2102_03038.clusterPriceRatioSpread_clusterRobustFactor_eq`,
  `Papers.arxiv_2102_03038.one_add_log_clusterMaxRatio_le_clusterBoundFactor`.
- `Papers.arxiv_2102_03038.optPersonalizedProfit_eq_sum_clusterPersonalizedProfit`,
  `Papers.arxiv_2102_03038.partitionSingleFactorProfit`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_maxClusterRatio_bound_mul`,
  `Papers.arxiv_2102_03038.maxClusterRatio_singleton_univ`,
  `Papers.arxiv_2102_03038.maxClusterRatio_image_singleton`,
  `Papers.arxiv_2102_03038.partitionSingleFactorProfit_image_singleton_eq`.
- `Papers.arxiv_2102_03038.ProductSegmentPair`,
  `Papers.arxiv_2102_03038.SameProductAdj`,
  `Papers.arxiv_2102_03038.edgePriceRatio`,
  `Papers.arxiv_2102_03038.clusterMaxRatio_eq_sup_edgePriceRatio`,
  `Papers.arxiv_2102_03038.clustering_pairwiseMaxRatio_not_triangle`,
  `Papers.arxiv_2102_03038.clustering_fpf_not_two_approx_raw`,
  `Papers.arxiv_2102_03038.clustering_fpf_log_two_approx`,
  `Papers.arxiv_2102_03038.clustering_fpf_boundFactor_approx`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_fpf_bound_mul`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Section 3
  (``, lines 198–224):
  - Cluster single-factor pricing and cluster robust factor (lines 200–203):
    `clusterPersonalizedProfit`, `clusterSingleFactorProfit`, `clusterBoundFactor`,
    `clusterPersonalizedProfit_le_clusterBoundFactor_mul`, `clusterRobustFactor`,
    `clusterPriceRatioSpread_clusterRobustFactor_eq`,
    `one_add_log_clusterMaxRatio_le_clusterBoundFactor`.
  - `K`-cluster partition performance guarantee and `K = 1` / `K = |M|` regimes (lines 200–203):
    `optPersonalizedProfit_eq_sum_clusterPersonalizedProfit`, `partitionSingleFactorProfit`,
    `optPersonalizedProfit_le_maxClusterRatio_bound_mul`, `maxClusterRatio_singleton_univ`,
    `optPersonalizedProfit_le_singleton_univ_bound_mul`, `maxClusterRatio_image_singleton`,
    `one_add_log_maxClusterRatio_image_singleton`, `partitionSingleFactorProfit_image_singleton_eq`.
  - Same-product graph equivalence and Farthest-Point-First approximation (lines 205–207):
    `ProductSegmentPair`, `SameProductAdj`, `edgePriceRatio`,
    `clusterMaxRatio_eq_sup_edgePriceRatio`, `clustering_fpf_log_two_approx`,
    `clustering_fpf_boundFactor_approx`, `optPersonalizedProfit_le_fpf_bound_mul`.

## Formalization Notes

- Section 3, line 205: in the edge ratio `max(p̄_{ij}, p^*_{il}) / min(p̄_{ij}, p^*_{il})`,
  `p^*_{il}` denotes the personalized optimal price `p̄_{il}`; furthermore, the raw multiplicative
  ratio `D(j, l) = max_i max(p̄_{ij}, p̄_{il}) / min(p̄_{ij}, p̄_{il})` satisfies the multiplicative
  triangle inequality (`Optimization.pairwiseMaxRatio_mul_triangle`) so `ln D` is a pseudometric
  (`Optimization.logRatioPseudoMetric`), whereas raw `D` fails the additive triangle inequality on
  `(1), (3), (9)` (`clustering_pairwiseMaxRatio_not_triangle`).
- Section 3, line 207: Gonzalez's Farthest-Point-First algorithm is a `2`-approximation for the
  logarithmic diameter `ln ρ*(P)` (`clustering_fpf_log_two_approx`), yielding `ρ*(P_FPF) ≤ ρ*(P)^2`
  and `1 + ln ρ*(P_FPF) ≤ 2 (1 + ln ρ*(P)) - 1` (`clustering_fpf_boundFactor_approx`), rather than
  a multiplicative `2`-approximation on raw `ρ*(P)` (`clustering_fpf_not_two_approx_raw`, where
  `32 > 2 * 8`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03038

open Finset Set PaperLib

/-! ### 1. Cluster-Restricted Profit Functionals, Spread, and Robust Factor -/

section ClusterFunctionals

variable {N M : Type*}

/-- Total probability mass `∑ j ∈ C, θ j` of customer segments in cluster `C`. -/
def clusterSegmentWeight (θ : M → ℝ) (C : Finset M) : ℝ := ∑ j ∈ C, θ j

/-- Definitional formula for `clusterSegmentWeight`. -/
theorem clusterSegmentWeight_def (θ : M → ℝ) (C : Finset M) :
    clusterSegmentWeight θ C = ∑ j ∈ C, θ j := rfl

variable [Fintype N]

/-- Optimal personalized profit `∑ j ∈ C, θ j * R^*_j` contributed by customer cluster `C`. -/
noncomputable def clusterPersonalizedProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (C : Finset M) : ℝ :=
  ∑ j ∈ C, θ j * optPersonalizedSegmentProfit d j

/-- Definitional formula for `clusterPersonalizedProfit`. -/
theorem clusterPersonalizedProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (C : Finset M) :
    clusterPersonalizedProfit d θ C = ∑ j ∈ C, θ j * optPersonalizedSegmentProfit d j := rfl

@[simp]
theorem clusterPersonalizedProfit_univ [Fintype M] (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) :
    clusterPersonalizedProfit d θ Finset.univ = optPersonalizedProfit d θ := rfl

/-- Optimal single-factor profit `sup_{q > 0} ∑ j ∈ C, θ j * R_j(q • f)` earned on cluster `C`
along factor `f : N → ℝ`. -/
noncomputable def clusterSingleFactorProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (C : Finset M) (f : N → ℝ) : ℝ :=
  sSup ((fun q : ℝ ↦ ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * f i)) '' Ioi 0)

/-- Definitional formula for `clusterSingleFactorProfit`. -/
theorem clusterSingleFactorProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (C : Finset M)
    (f : N → ℝ) :
    clusterSingleFactorProfit d θ C f =
      sSup ((fun q : ℝ ↦ ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * f i)) '' Ioi 0) := rfl

@[simp]
theorem clusterSingleFactorProfit_univ [Fintype M] (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (f : N → ℝ) : clusterSingleFactorProfit d θ Finset.univ f = singleFactorProfit d θ f := rfl

/-- Cluster-restricted filtered `f`-weighted demand `∑ j ∈ C, θ j * G_j(q)`. -/
noncomputable def clusterFilteredDemand (d : M → N → (N → ℝ) → ℝ) (pBar : M → N → ℝ)
    (θ : M → ℝ) (C : Finset M) (f : N → ℝ) (q : ℝ) : ℝ :=
  ∑ j ∈ C, θ j * filteredSegmentDemand d pBar f j q

/-- Definitional formula for `clusterFilteredDemand`. -/
theorem clusterFilteredDemand_def (d : M → N → (N → ℝ) → ℝ) (pBar : M → N → ℝ) (θ : M → ℝ)
    (C : Finset M) (f : N → ℝ) (q : ℝ) :
    clusterFilteredDemand d pBar θ C f q = ∑ j ∈ C, θ j * filteredSegmentDemand d pBar f j q := rfl

@[simp]
theorem clusterFilteredDemand_univ [Fintype M] (d : M → N → (N → ℝ) → ℝ) (pBar : M → N → ℝ)
    (θ : M → ℝ) (f : N → ℝ) (q : ℝ) :
    clusterFilteredDemand d pBar θ Finset.univ f q = filteredDemand d pBar θ f q := rfl

/-- Cluster-restricted `f`-weighted demand `∑ j ∈ C, θ j * ∑ i, f i * d j i (q • f)`. -/
def clusterFactorDemand (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (C : Finset M) (f : N → ℝ)
    (q : ℝ) : ℝ :=
  ∑ j ∈ C, θ j * ∑ i : N, f i * d j i (fun k ↦ q * f k)

/-- Definitional formula for `clusterFactorDemand`. -/
theorem clusterFactorDemand_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (C : Finset M) (f : N → ℝ)
    (q : ℝ) :
    clusterFactorDemand d θ C f q = ∑ j ∈ C, θ j * ∑ i : N, f i * d j i (fun k ↦ q * f k) := rfl

@[simp]
theorem clusterFactorDemand_univ [Fintype M] (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ)
    (q : ℝ) : clusterFactorDemand d θ Finset.univ f q = factorDemand d θ f q := rfl

/-- Cluster filtered demand is bounded above by cluster factor demand when weak substitutes and
aggregate `f`-monotonicity hold on `nonnegPriceSet N` for every segment in `C`. -/
theorem clusterFilteredDemand_le_clusterFactorDemand_on_nonneg [DecidableEq N]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {C : Finset M} {f : N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hθ : ∀ j ∈ C, 0 ≤ θ j)
    (hd : ∀ j ∈ C, ∀ i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p)
    (hpBar : ∀ j ∈ C, pBar j ∈ nonnegPriceSet N)
    (hP1 : ∀ j ∈ C, IsWeakSubstitutesOn (nonnegPriceSet N) (d j))
    (hP2 : ∀ j ∈ C, IsAggregateMonotoneAlongOn (nonnegPriceSet N) (d j) f) {q : ℝ} (hq : 0 ≤ q) :
    clusterFilteredDemand d pBar θ C f q ≤ clusterFactorDemand d θ C f q := by
  have hsub := filteredDemand_le_factorDemand_on_nonneg
    (M := ↥C) (d := fun j : ↥C ↦ d j.1) (θ := fun j : ↥C ↦ θ j.1)
    (pBar := fun j : ↥C ↦ pBar j.1) hf (fun j ↦ hθ j.1 j.2) (fun j ↦ hd j.1 j.2)
    (fun j ↦ hpBar j.1 j.2) (fun j ↦ hP1 j.1 j.2) (fun j ↦ hP2 j.1 j.2) hq
  rw [filteredDemand_def, factorDemand_def] at hsub
  change (∑ j : ↥C, θ j.1 * filteredSegmentDemand d pBar f j.1 q) ≤
    ∑ j : ↥C, θ j.1 * ∑ i : N, f i * d j.1 i (fun k ↦ q * f k) at hsub
  rwa [Finset.sum_coe_sort C (fun m ↦ θ m * filteredSegmentDemand d pBar f m q),
    Finset.sum_coe_sort C (fun m ↦ θ m * ∑ i : N, f i * d m i (fun k ↦ q * f k)),
    ← clusterFilteredDemand_def, ← clusterFactorDemand_def] at hsub

end ClusterFunctionals

section ClusterBounds

variable {N M : Type*} [Fintype N] [Nonempty N]

/-- Minimum normalized price ratio `min_{j ∈ C, i ∈ N} pBar j i / f i` on cluster `C` (equal to
`1` when `C` is empty). -/
noncomputable def clusterMinPriceRatio (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) : ℝ :=
  if hC : C.Nonempty then
    (C ×ˢ Finset.univ).inf' (hC.product Finset.univ_nonempty)
      fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2
  else 1

/-- Formula for `clusterMinPriceRatio` on a nonempty cluster `C`. -/
theorem clusterMinPriceRatio_eq_inf' (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    (f : N → ℝ) : clusterMinPriceRatio pBar C f =
      (C ×ˢ Finset.univ).inf' (hC.product Finset.univ_nonempty)
        fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2 := by
  simp only [clusterMinPriceRatio, hC, ↓reduceDIte]

/-- Maximum normalized price ratio `max_{j ∈ C, i ∈ N} pBar j i / f i` on cluster `C` (equal to
`1` when `C` is empty). -/
noncomputable def clusterMaxPriceRatio (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) : ℝ :=
  if hC : C.Nonempty then
    (C ×ˢ Finset.univ).sup' (hC.product Finset.univ_nonempty)
      fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2
  else 1

/-- Formula for `clusterMaxPriceRatio` on a nonempty cluster `C`. -/
theorem clusterMaxPriceRatio_eq_sup' (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    (f : N → ℝ) : clusterMaxPriceRatio pBar C f =
      (C ×ˢ Finset.univ).sup' (hC.product Finset.univ_nonempty)
        fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2 := by
  simp only [clusterMaxPriceRatio, hC, ↓reduceDIte]

/-- Normalized price-ratio spread `ρ(C, f) = q_{max}(C, f) / q_{min}(C, f)` on cluster `C`. -/
noncomputable def clusterPriceRatioSpread (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) : ℝ :=
  clusterMaxPriceRatio pBar C f / clusterMinPriceRatio pBar C f

/-- Definitional formula for `clusterPriceRatioSpread`. -/
theorem clusterPriceRatioSpread_def (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) :
    clusterPriceRatioSpread pBar C f =
      clusterMaxPriceRatio pBar C f / clusterMinPriceRatio pBar C f := rfl

/-- Worst-case single-factor performance guarantee `1 + Real.log (ρ(C, f))` for cluster `C` and
factor `f`. -/
noncomputable def clusterBoundFactor (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) : ℝ :=
  1 + Real.log (clusterPriceRatioSpread pBar C f)

/-- Definitional formula for `clusterBoundFactor`. -/
theorem clusterBoundFactor_def (pBar : M → N → ℝ) (C : Finset M) (f : N → ℝ) :
    clusterBoundFactor pBar C f = 1 + Real.log (clusterPriceRatioSpread pBar C f) := rfl

/-- Explicit `sup' / inf'` formula for `clusterBoundFactor` on a nonempty cluster `C`. -/
theorem clusterBoundFactor_eq_one_add_log (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    (f : N → ℝ) : clusterBoundFactor pBar C f =
      1 + Real.log (((C ×ˢ Finset.univ).sup' (hC.product Finset.univ_nonempty)
          fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2) /
        ((C ×ˢ Finset.univ).inf' (hC.product Finset.univ_nonempty)
          fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2)) := by
  rw [clusterBoundFactor_def, clusterPriceRatioSpread_def,
    clusterMaxPriceRatio_eq_sup' pBar hC f, clusterMinPriceRatio_eq_inf' pBar hC f]

private lemma minPriceRatio_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] (f : N → ℝ) :
    minPriceRatio (fun j : ↥C ↦ pBar j.1) f = clusterMinPriceRatio pBar C f := by
  rw [clusterMinPriceRatio_eq_inf' pBar hC f]
  refine le_antisymm (Finset.le_inf' (hC.product Finset.univ_nonempty) _ fun ji hji ↦ ?_)
    (Finset.le_inf' _ _ fun ji _ ↦ ?_)
  · exact minPriceRatio_le (fun m : ↥C ↦ pBar m.1) f ⟨ji.1, (Finset.mem_product.mp hji).1⟩ ji.2
  · have hmem : (ji.1.1, ji.2) ∈ C ×ˢ (Finset.univ : Finset N) :=
      Finset.mem_product.mpr ⟨ji.1.2, Finset.mem_univ ji.2⟩
    exact Finset.inf'_le (fun uv : M × N ↦ pBar uv.1 uv.2 / f uv.2) hmem

private lemma maxPriceRatio_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] (f : N → ℝ) :
    maxPriceRatio (fun j : ↥C ↦ pBar j.1) f = clusterMaxPriceRatio pBar C f := by
  rw [clusterMaxPriceRatio_eq_sup' pBar hC f]
  refine le_antisymm (Finset.sup'_le _ _ fun ji _ ↦ ?_)
    (Finset.sup'_le (hC.product Finset.univ_nonempty) _ fun ji hji ↦ ?_)
  · have hmem : (ji.1.1, ji.2) ∈ C ×ˢ (Finset.univ : Finset N) :=
      Finset.mem_product.mpr ⟨ji.1.2, Finset.mem_univ ji.2⟩
    exact Finset.le_sup' (fun uv : M × N ↦ pBar uv.1 uv.2 / f uv.2) hmem
  · exact le_maxPriceRatio (fun m : ↥C ↦ pBar m.1) f ⟨ji.1, (Finset.mem_product.mp hji).1⟩ ji.2

private lemma priceRatioSpread_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] (f : N → ℝ) :
    priceRatioSpread (fun j : ↥C ↦ pBar j.1) f = clusterPriceRatioSpread pBar C f := by
  rw [priceRatioSpread_def, clusterPriceRatioSpread_def,
    maxPriceRatio_subtype_eq pBar hC f, minPriceRatio_subtype_eq pBar hC f]

private lemma singleFactorBoundFactor_subtype_eq (pBar : M → N → ℝ) {C : Finset M}
    (hC : C.Nonempty) [Nonempty ↥C] (f : N → ℝ) :
    singleFactorBoundFactor (fun j : ↥C ↦ pBar j.1) f = clusterBoundFactor pBar C f := by
  rw [singleFactorBoundFactor_def, clusterBoundFactor_def, priceRatioSpread_subtype_eq pBar hC f]

/-- `1 ≤ clusterPriceRatioSpread pBar C f` when `C` is nonempty, `pBar > 0` on `C`, and `f > 0`. -/
theorem one_le_clusterPriceRatioSpread {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    {f : N → ℝ} (hpBar : ∀ j ∈ C, ∀ i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    1 ≤ clusterPriceRatioSpread pBar C f := by
  let _ : Nonempty ↥C := hC.to_subtype
  rw [← priceRatioSpread_subtype_eq pBar hC f]
  exact one_le_priceRatioSpread (pBar := fun j : ↥C ↦ pBar j.1) (fun j ↦ hpBar j.1 j.2) hf

/-- `1 ≤ clusterBoundFactor pBar C f` when `C` is nonempty, `pBar > 0` on `C`, and `f > 0`. -/
theorem one_le_clusterBoundFactor {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    {f : N → ℝ} (hpBar : ∀ j ∈ C, ∀ i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    1 ≤ clusterBoundFactor pBar C f :=
  le_add_of_nonneg_right (Real.log_nonneg (one_le_clusterPriceRatioSpread hC hpBar hf))

/-- Per-cluster single-factor performance guarantee: on any nonempty cluster `C` with positive
factor `f`, positive optimal prices `pBar` on `C`, cluster filtered-demand dominance, and bounded
single-factor objective, `clusterPersonalizedProfit d θ C` is at most
`clusterBoundFactor pBar C f * clusterSingleFactorProfit d θ C f`. -/
theorem clusterPersonalizedProfit_le_clusterBoundFactor_mul
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    {f : N → ℝ} (hf : ∀ i, 0 < f i) (hpBar_pos : ∀ j ∈ C, ∀ i, 0 < pBar j i)
    (hmax : ∀ j ∈ C, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q → clusterFilteredDemand d pBar θ C f q ≤ clusterFactorDemand d θ C f q)
    (hbdd : BddAbove ((fun q : ℝ ↦ ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * f i)) '' Ioi 0)) :
    clusterPersonalizedProfit d θ C ≤
      clusterBoundFactor pBar C f * clusterSingleFactorProfit d θ C f := by
  let _ : Nonempty ↥C := hC.to_subtype
  have hsum_agg : ∀ p : N → ℝ,
      aggregateProfit (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ θ j.1) p =
        ∑ j ∈ C, θ j * segmentProfit d j p := fun p ↦ by
    rw [aggregateProfit_def]; exact Finset.sum_coe_sort C (fun m ↦ θ m * segmentProfit d m p)
  have hA1_sub : ∀ q, 0 ≤ q →
      filteredDemand (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ pBar j.1) (fun j : ↥C ↦ θ j.1) f q ≤
        factorDemand (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ θ j.1) f q := fun q hq ↦ by
    rw [filteredDemand_def, factorDemand_def]
    change (∑ j : ↥C, θ j.1 * filteredSegmentDemand d pBar f j.1 q) ≤
      ∑ j : ↥C, θ j.1 * ∑ i : N, f i * d j.1 i (fun k ↦ q * f k)
    rw [Finset.sum_coe_sort C (fun m ↦ θ m * filteredSegmentDemand d pBar f m q),
      Finset.sum_coe_sort C (fun m ↦ θ m * ∑ i : N, f i * d m i (fun k ↦ q * f k))]
    exact hA1 q hq
  have hbdd_sub : BddAbove ((fun q : ℝ ↦
      aggregateProfit (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ θ j.1) (fun i ↦ q * f i)) '' Ioi 0) := by
    simpa only [hsum_agg] using hbdd
  have hbound := optPersonalizedProfit_le_singleFactorBoundFactor_mul
    (d := fun j : ↥C ↦ d j.1) (θ := fun j : ↥C ↦ θ j.1) (pBar := fun j : ↥C ↦ pBar j.1)
    hf (fun j ↦ hpBar_pos j.1 j.2) (fun j ↦ hmax j.1 j.2) hA1_sub hbdd_sub
  rw [singleFactorBoundFactor_subtype_eq pBar hC f] at hbound
  have hpers : optPersonalizedProfit (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ θ j.1) =
      clusterPersonalizedProfit d θ C := by
    rw [optPersonalizedProfit_def, clusterPersonalizedProfit_def]
    exact Finset.sum_coe_sort C (fun m ↦ θ m * optPersonalizedSegmentProfit d m)
  have hsf : singleFactorProfit (fun j : ↥C ↦ d j.1) (fun j : ↥C ↦ θ j.1) f =
      clusterSingleFactorProfit d θ C f := by
    simp only [singleFactorProfit_def, hsum_agg, clusterSingleFactorProfit_def]
  rwa [hpers, hsf] at hbound

/-- Per-cluster single-factor performance guarantee under weak substitutes and aggregate
`f`-monotonicity on `nonnegPriceSet N` for segments in `C`. -/
theorem clusterPersonalizedProfit_le_clusterBoundFactor_of_substitutes [DecidableEq N]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    {f : N → ℝ} (hf : ∀ i, 0 < f i) (hθ : ∀ j ∈ C, 0 ≤ θ j)
    (hd : ∀ j ∈ C, ∀ i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p)
    (hpBar_pos : ∀ j ∈ C, ∀ i, 0 < pBar j i)
    (hmax : ∀ j ∈ C, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hP1 : ∀ j ∈ C, IsWeakSubstitutesOn (nonnegPriceSet N) (d j))
    (hP2 : ∀ j ∈ C, IsAggregateMonotoneAlongOn (nonnegPriceSet N) (d j) f)
    (hbdd : BddAbove ((fun q : ℝ ↦ ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * f i)) '' Ioi 0)) :
    clusterPersonalizedProfit d θ C ≤
      clusterBoundFactor pBar C f * clusterSingleFactorProfit d θ C f :=
  clusterPersonalizedProfit_le_clusterBoundFactor_mul hC hf hpBar_pos hmax
    (fun _ hq ↦ clusterFilteredDemand_le_clusterFactorDemand_on_nonneg
      (fun i ↦ (hf i).le) hθ hd (fun j hj i ↦ (hpBar_pos j hj i).le) hP1 hP2 hq) hbdd

end ClusterBounds

section ClusterProductExtrema

variable {N M : Type*}

/-- Geometric-mean robust factor
`f^*_C(i) = √((max_{j ∈ C} pBar j i) * (min_{j ∈ C} pBar j i))` for cluster `C` (equal to `1`
when `C` is empty). -/
noncomputable def clusterRobustFactor (pBar : M → N → ℝ) (C : Finset M) (i : N) : ℝ :=
  if hC : C.Nonempty then
    Real.sqrt ((C.sup' hC fun j ↦ pBar j i) * (C.inf' hC fun j ↦ pBar j i))
  else 1

/-- Explicit `sup' * inf'` formula for `clusterRobustFactor` on a nonempty cluster `C`. -/
theorem clusterRobustFactor_eq_sqrt (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty) (i : N) :
    clusterRobustFactor pBar C i =
      Real.sqrt ((C.sup' hC fun j ↦ pBar j i) * (C.inf' hC fun j ↦ pBar j i)) := by
  simp only [clusterRobustFactor, hC, ↓reduceDIte]

private lemma productMaxPrice_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] (i : N) :
    productMaxPrice (fun j : ↥C ↦ pBar j.1) i = C.sup' hC (fun j ↦ pBar j i) :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun m ↦ pBar m i) j.2)
    (Finset.sup'_le hC _ fun j hj ↦ le_productMaxPrice (fun m : ↥C ↦ pBar m.1) ⟨j, hj⟩ i)

private lemma productMinPrice_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] (i : N) :
    productMinPrice (fun j : ↥C ↦ pBar j.1) i = C.inf' hC (fun j ↦ pBar j i) :=
  le_antisymm (Finset.le_inf' hC _ fun j hj ↦ productMinPrice_le (fun m : ↥C ↦ pBar m.1) ⟨j, hj⟩ i)
    (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun m ↦ pBar m i) j.2)

private lemma robustFactor_subtype_eq (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty)
    [Nonempty ↥C] : robustFactor (fun j : ↥C ↦ pBar j.1) = clusterRobustFactor pBar C := by
  ext i
  rw [robustFactor_def, clusterRobustFactor_eq_sqrt pBar hC i,
    productMaxPrice_subtype_eq pBar hC i, productMinPrice_subtype_eq pBar hC i, mul_comm]

/-- Positivity of `clusterRobustFactor pBar C i` when `pBar > 0` on a nonempty cluster `C`. -/
theorem clusterRobustFactor_pos {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    (hpBar : ∀ j ∈ C, ∀ i, 0 < pBar j i) (i : N) : 0 < clusterRobustFactor pBar C i := by
  let _ : Nonempty ↥C := hC.to_subtype
  rw [← robustFactor_subtype_eq pBar hC]
  exact robustFactor_pos (pBar := fun j : ↥C ↦ pBar j.1) (fun j ↦ hpBar j.1 j.2) i

/-- On `Finset.univ`, `clusterRobustFactor pBar Finset.univ` coincides with `robustFactor pBar`. -/
@[simp]
theorem clusterRobustFactor_univ [Fintype M] [Nonempty M] (pBar : M → N → ℝ) :
    clusterRobustFactor pBar Finset.univ = robustFactor pBar := by
  ext i; rw [clusterRobustFactor_eq_sqrt pBar Finset.univ_nonempty i, robustFactor_def, mul_comm]
  rfl

/-- On a singleton cluster `{j}` with `pBar j ≥ 0`, `clusterRobustFactor pBar {j} = pBar j`. -/
theorem clusterRobustFactor_singleton {pBar : M → N → ℝ} {j : M}
    (hpBar : pBar j ∈ nonnegPriceSet N) : clusterRobustFactor pBar ({j} : Finset M) = pBar j := by
  ext i
  rw [clusterRobustFactor_eq_sqrt pBar (Finset.singleton_nonempty j) i,
    Finset.sup'_singleton, Finset.inf'_singleton]
  exact Real.sqrt_mul_self (hpBar i)

end ClusterProductExtrema

section ClusterRobustSpread

variable {N M : Type*} [Fintype N] [Nonempty N]

private lemma robustPriceSpread_subtype_eq {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i)
    {C : Finset M} (hC : C.Nonempty) [Nonempty ↥C] :
    robustPriceSpread (fun j : ↥C ↦ pBar j.1) = Optimization.clusterMaxRatio pBar C := by
  rw [robustPriceSpread_def, Optimization.clusterMaxRatio_eq_sup_div_inf hpBar hC]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [productMaxPrice_subtype_eq pBar hC i, productMinPrice_subtype_eq pBar hC i]

/-- Lower bound `Optimization.clusterMaxRatio pBar C ≤ clusterPriceRatioSpread pBar C f` for every
positive factor `f` on a nonempty cluster `C`. -/
theorem clusterMaxRatio_le_clusterPriceRatioSpread {pBar : M → N → ℝ} {C : Finset M}
    (hC : C.Nonempty) {f : N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    Optimization.clusterMaxRatio pBar C ≤ clusterPriceRatioSpread pBar C f := by
  let _ : Nonempty ↥C := hC.to_subtype
  rw [← robustPriceSpread_subtype_eq hpBar hC, ← priceRatioSpread_subtype_eq pBar hC f]
  exact robustPriceSpread_le_priceRatioSpread
    (pBar := fun j : ↥C ↦ pBar j.1) (fun j ↦ hpBar j.1) hf

/-- Exact attainment of `Optimization.clusterMaxRatio pBar C` by `clusterRobustFactor pBar C` on
any nonempty cluster `C`. -/
theorem clusterPriceRatioSpread_clusterRobustFactor_eq {pBar : M → N → ℝ} {C : Finset M}
    (hC : C.Nonempty) (hpBar : ∀ j i, 0 < pBar j i) :
    clusterPriceRatioSpread pBar C (clusterRobustFactor pBar C) =
      Optimization.clusterMaxRatio pBar C := by
  let _ : Nonempty ↥C := hC.to_subtype
  rw [← robustFactor_subtype_eq pBar hC,
    ← priceRatioSpread_subtype_eq pBar hC (robustFactor fun j : ↥C ↦ pBar j.1),
    priceRatioSpread_robustFactor_eq (pBar := fun j : ↥C ↦ pBar j.1) (fun j ↦ hpBar j.1),
    robustPriceSpread_subtype_eq hpBar hC]

/-- Evaluation of `clusterBoundFactor` at `clusterRobustFactor pBar C`. -/
theorem clusterBoundFactor_clusterRobustFactor_eq {pBar : M → N → ℝ} {C : Finset M}
    (hC : C.Nonempty) (hpBar : ∀ j i, 0 < pBar j i) :
    clusterBoundFactor pBar C (clusterRobustFactor pBar C) =
      1 + Real.log (Optimization.clusterMaxRatio pBar C) := by
  rw [clusterBoundFactor_def, clusterPriceRatioSpread_clusterRobustFactor_eq hC hpBar]

/-- Minimax optimality of `1 + Real.log (Optimization.clusterMaxRatio pBar C)` among all positive
factors `f` on a nonempty cluster `C`. -/
theorem one_add_log_clusterMaxRatio_le_clusterBoundFactor {pBar : M → N → ℝ} {C : Finset M}
    (hC : C.Nonempty) {f : N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    1 + Real.log (Optimization.clusterMaxRatio pBar C) ≤ clusterBoundFactor pBar C f := by
  rw [clusterBoundFactor_def]
  exact add_le_add_right
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (Optimization.one_le_clusterMaxRatio hpBar C))
      (clusterMaxRatio_le_clusterPriceRatioSpread hC hpBar hf)) 1

/-- Per-cluster minimax single-factor profit guarantee using `clusterRobustFactor pBar C`. -/
theorem clusterPersonalizedProfit_le_clusterRobustBound_mul
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {C : Finset M} (hC : C.Nonempty)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j ∈ C, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q → clusterFilteredDemand d pBar θ C (clusterRobustFactor pBar C) q ≤
      clusterFactorDemand d θ C (clusterRobustFactor pBar C) q)
    (hbdd : BddAbove ((fun q : ℝ ↦
      ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * clusterRobustFactor pBar C i)) '' Ioi 0)) :
    clusterPersonalizedProfit d θ C ≤
      (1 + Real.log (Optimization.clusterMaxRatio pBar C)) *
        clusterSingleFactorProfit d θ C (clusterRobustFactor pBar C) := by
  have h := clusterPersonalizedProfit_le_clusterBoundFactor_mul hC
    (clusterRobustFactor_pos hC fun j _ ↦ hpBar_pos j) (fun j _ ↦ hpBar_pos j) hmax hA1 hbdd
  rwa [clusterBoundFactor_clusterRobustFactor_eq hC hpBar_pos] at h

end ClusterRobustSpread

/-! ### 2. K-Cluster Partition Performance Guarantee and Boundary Regimes -/

section PartitionGuarantee

variable {N M : Type*}

private lemma sum_partition_eq_univ [Fintype M] {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) (g : M → ℝ) :
    ∑ C ∈ P, ∑ j ∈ C, g j = ∑ j : M, g j := by
  classical
  have hdisj : (P : Set (Finset M)).PairwiseDisjoint id :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ hP.2.2.2.2 C₁ hC₁ C₂ hC₂ hne
  have hunion : P.biUnion id = Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hP.2.2.2.1 j (Finset.mem_univ j)
  exact (Finset.sum_biUnion hdisj).symm.trans (by rw [hunion])

/-- Partition additivity of customer segment weights across a `K`-partition `P` of `Finset.univ`. -/
theorem sum_clusterSegmentWeight_eq [Fintype M] {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) (θ : M → ℝ) :
    ∑ C ∈ P, clusterSegmentWeight θ C = ∑ j : M, θ j := sum_partition_eq_univ hP θ

variable [Fintype N]

/-- Decomposition of optimal personalized profit across a `K`-partition `P` of `Finset.univ`:
`optPersonalizedProfit d θ = ∑ C ∈ P, clusterPersonalizedProfit d θ C`. -/
theorem optPersonalizedProfit_eq_sum_clusterPersonalizedProfit [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    optPersonalizedProfit d θ = ∑ C ∈ P, clusterPersonalizedProfit d θ C :=
  (sum_partition_eq_univ hP fun j ↦ θ j * optPersonalizedSegmentProfit d j).symm

/-- Total single-factor profit `∑ C ∈ P, clusterSingleFactorProfit d θ C (f C)` earned across a
cluster family `P` when each cluster `C` prices along its own positive factor `f C`. -/
noncomputable def partitionSingleFactorProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (P : Finset (Finset M)) (f : Finset M → N → ℝ) : ℝ :=
  ∑ C ∈ P, clusterSingleFactorProfit d θ C (f C)

/-- Definitional formula for `partitionSingleFactorProfit`. -/
theorem partitionSingleFactorProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (P : Finset (Finset M)) (f : Finset M → N → ℝ) :
    partitionSingleFactorProfit d θ P f = ∑ C ∈ P, clusterSingleFactorProfit d θ C (f C) := rfl

/-- Partition bound for arbitrary positive per-cluster factors `f : Finset M → N → ℝ`:
`optPersonalizedProfit d θ ≤ ∑ C ∈ P, clusterBoundFactor pBar C (f C) * R^{f_C}_C`. -/
theorem optPersonalizedProfit_le_sum_clusterBoundFactor_mul [Nonempty N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) {f : Finset M → N → ℝ}
    (hf : ∀ C ∈ P, ∀ i, 0 < f C i) (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ C ∈ P, ∀ q, 0 ≤ q →
      clusterFilteredDemand d pBar θ C (f C) q ≤ clusterFactorDemand d θ C (f C) q)
    (hbdd : ∀ C ∈ P, BddAbove
      ((fun q : ℝ ↦ ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * f C i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤
      ∑ C ∈ P, clusterBoundFactor pBar C (f C) * clusterSingleFactorProfit d θ C (f C) := by
  rw [optPersonalizedProfit_eq_sum_clusterPersonalizedProfit hP]
  exact Finset.sum_le_sum fun C hC ↦
    clusterPersonalizedProfit_le_clusterBoundFactor_mul (hP.2.1 C hC) (hf C hC)
      (fun j _ ↦ hpBar_pos j) (fun j _ ↦ hmax j) (hA1 C hC) (hbdd C hC)

private lemma optPersonalizedSegmentProfit_nonneg_of_isMaxOn {d : M → N → (N → ℝ) → ℝ} {j : M}
    {pBar : N → ℝ} (hpBar : pBar ∈ nonnegPriceSet N)
    (hmax : IsMaxOn (segmentProfit d j) (nonnegPriceSet N) pBar) :
    0 ≤ optPersonalizedSegmentProfit d j := by
  rw [optPersonalizedSegmentProfit_eq_of_isMaxOn hpBar hmax]
  have hzero_val : segmentProfit d j (fun _ : N ↦ (0 : ℝ)) = 0 := by simp [segmentProfit_def]
  exact hzero_val ▸ hmax fun _ ↦ le_rfl

/-- Worst-case `K`-cluster single-factor performance guarantee using per-cluster robust factors:
for any `K`-partition `P` of `Finset.univ`, `optPersonalizedProfit d θ` is at most
`(1 + Real.log (Optimization.maxClusterRatio pBar P))` times
`partitionSingleFactorProfit d θ P (clusterRobustFactor pBar)`. -/
theorem optPersonalizedProfit_le_maxClusterRatio_bound_mul [Nonempty N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) (hθ : ∀ j, 0 ≤ θ j)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ C ∈ P, ∀ q, 0 ≤ q →
      clusterFilteredDemand d pBar θ C (clusterRobustFactor pBar C) q ≤
        clusterFactorDemand d θ C (clusterRobustFactor pBar C) q)
    (hbdd : ∀ C ∈ P, BddAbove ((fun q : ℝ ↦
      ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * clusterRobustFactor pBar C i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤
      (1 + Real.log (Optimization.maxClusterRatio pBar P)) *
        partitionSingleFactorProfit d θ P (clusterRobustFactor pBar) := by
  rw [optPersonalizedProfit_eq_sum_clusterPersonalizedProfit hP, partitionSingleFactorProfit_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hC_bound := clusterPersonalizedProfit_le_clusterRobustBound_mul (hP.2.1 C hC) hpBar_pos
    (fun j _ ↦ hmax j) (hA1 C hC) (hbdd C hC)
  have hpers_nn : 0 ≤ clusterPersonalizedProfit d θ C :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j)
      (optPersonalizedSegmentProfit_nonneg_of_isMaxOn (fun i ↦ (hpBar_pos j i).le) (hmax j))
  have hβC_pos : 0 < 1 + Real.log (Optimization.clusterMaxRatio pBar C) :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Real.log_nonneg (Optimization.one_le_clusterMaxRatio hpBar_pos C)))
  have hsf_nn : 0 ≤ clusterSingleFactorProfit d θ C (clusterRobustFactor pBar C) :=
    (mul_nonneg_iff_of_pos_left hβC_pos).mp (hpers_nn.trans hC_bound)
  have hβ_mono : 1 + Real.log (Optimization.clusterMaxRatio pBar C) ≤
      1 + Real.log (Optimization.maxClusterRatio pBar P) :=
    add_le_add_right
      (Real.log_le_log
        (lt_of_lt_of_le zero_lt_one (Optimization.one_le_clusterMaxRatio hpBar_pos C))
        (Optimization.clusterMaxRatio_le_maxClusterRatio pBar hC)) 1
  exact hC_bound.trans (mul_le_mul_of_nonneg_right hβ_mono hsf_nn)

/-- `K`-cluster robust pricing bound under weak substitutes and per-cluster aggregate monotonicity
on `nonnegPriceSet N`. -/
theorem optPersonalizedProfit_le_maxClusterRatio_bound_of_substitutes
    [Nonempty N] [DecidableEq N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {K : ℕ} {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p) (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet N) (d j))
    (hP2 : ∀ C ∈ P, ∀ j ∈ C,
      IsAggregateMonotoneAlongOn (nonnegPriceSet N) (d j) (clusterRobustFactor pBar C))
    (hbdd : ∀ C ∈ P, BddAbove ((fun q : ℝ ↦
      ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * clusterRobustFactor pBar C i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤
      (1 + Real.log (Optimization.maxClusterRatio pBar P)) *
        partitionSingleFactorProfit d θ P (clusterRobustFactor pBar) :=
  optPersonalizedProfit_le_maxClusterRatio_bound_mul hP hθ hpBar_pos hmax
    (fun C hC _ hq ↦ clusterFilteredDemand_le_clusterFactorDemand_on_nonneg
      (fun i ↦ (clusterRobustFactor_pos (hP.2.1 C hC) (fun j _ ↦ hpBar_pos j) i).le)
      (fun j _ ↦ hθ j) (fun j _ ↦ hd j) (fun j _ i ↦ (hpBar_pos j i).le)
      (fun j _ ↦ hP1 j) (hP2 C hC) hq) hbdd

end PartitionGuarantee

section PartitionRegimes

variable {N M : Type*}

/-- `{Finset.univ}` is a valid `1`-partition of `Finset.univ` when `M` is nonempty. -/
theorem isFinsetPartition_singleton_univ [Fintype M] [Nonempty M] :
    Metric.IsFinsetPartition (Finset.univ : Finset M) 1 {Finset.univ} := by
  refine ⟨by simp, fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ Finset.univ_nonempty,
    fun C _ ↦ Finset.subset_univ C, fun x hx ↦ ⟨Finset.univ, Finset.mem_singleton_self _, hx⟩,
    fun C₁ hC₁ C₂ hC₂ hne ↦ absurd ((Finset.mem_singleton.mp hC₁).trans
      (Finset.mem_singleton.mp hC₂).symm) hne⟩

/-- The singleton partition `Finset.univ.image singleton` is a valid `(Fintype.card M)`-partition
of `Finset.univ`. -/
theorem isFinsetPartition_image_singleton [Fintype M] [DecidableEq M] :
    Metric.IsFinsetPartition (Finset.univ : Finset M) (Fintype.card M)
      ((Finset.univ : Finset M).image singleton) := by
  refine ⟨Finset.card_image_le.trans_eq Finset.card_univ, ?_, fun C _ ↦ Finset.subset_univ C,
    fun j hj ↦ ⟨{j}, Finset.mem_image_of_mem singleton hj, Finset.mem_singleton_self j⟩, ?_⟩
  · rintro C hC; rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩; exact Finset.singleton_nonempty j
  · rintro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨j₂, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun hEq ↦ hne (congrArg singleton hEq)

variable [Fintype N]

/-- On `{Finset.univ}`, `partitionSingleFactorProfit` reduces to `singleFactorProfit`. -/
@[simp]
theorem partitionSingleFactorProfit_singleton_univ [Fintype M] (d : M → N → (N → ℝ) → ℝ)
    (θ : M → ℝ) (f : Finset M → N → ℝ) :
    partitionSingleFactorProfit d θ {Finset.univ} f = singleFactorProfit d θ (f Finset.univ) := by
  simp [partitionSingleFactorProfit_def]

/-- On the singleton partition `Finset.univ.image singleton` (`K = Fintype.card M`), per-cluster
single-factor pricing along `clusterRobustFactor pBar` recovers `optPersonalizedProfit d θ`
exactly. -/
theorem partitionSingleFactorProfit_image_singleton_eq [Fintype M] [DecidableEq M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (hpBar_nonneg : ∀ j, pBar j ∈ nonnegPriceSet N)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j)) :
    partitionSingleFactorProfit d θ ((Finset.univ : Finset M).image singleton)
      (clusterRobustFactor pBar) = optPersonalizedProfit d θ := by
  rw [partitionSingleFactorProfit_def,
    Finset.sum_image fun j₁ _ j₂ _ h ↦ Finset.singleton_injective h, optPersonalizedProfit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [clusterRobustFactor_singleton (hpBar_nonneg j), clusterSingleFactorProfit_def,
    optPersonalizedSegmentProfit_eq_of_isMaxOn (hpBar_nonneg j) (hmax j)]
  have hle_q : ∀ q ∈ Ioi (0 : ℝ),
      ∑ m ∈ ({j} : Finset M), θ m * segmentProfit d m (fun i ↦ q * pBar j i) ≤
        θ j * segmentProfit d j (pBar j) := fun q hq ↦ by
    rw [Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left
      (hmax j fun i ↦ mul_nonneg (le_of_lt hq) (hpBar_nonneg j i)) (hθ j)
  have hbdd : BddAbove ((fun q : ℝ ↦
      ∑ m ∈ ({j} : Finset M), θ m * segmentProfit d m (fun i ↦ q * pBar j i)) '' Ioi 0) :=
    ⟨θ j * segmentProfit d j (pBar j), fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hle_q q hq⟩
  refine le_antisymm
    (csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hle_q q hq) ?_
  simpa only [Finset.sum_singleton, one_mul] using le_csSup hbdd ⟨1, zero_lt_one, rfl⟩

variable [Nonempty N]

/-- For the single-cluster partition `{Finset.univ}`, `Optimization.maxClusterRatio` equals
`robustPriceSpread pBar`. -/
theorem maxClusterRatio_singleton_univ [Fintype M] [Nonempty M] {pBar : M → N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) :
    Optimization.maxClusterRatio pBar ({Finset.univ} : Finset (Finset M)) =
      robustPriceSpread pBar := by
  rw [Optimization.maxClusterRatio_eq_sup' (Finset.singleton_nonempty _), Finset.sup'_singleton,
    Optimization.clusterMaxRatio_eq_sup_div_inf hpBar Finset.univ_nonempty, robustPriceSpread_def]
  rfl

/-- Specializing the `K`-cluster bound to `K = 1` (`P = {Finset.univ}`) recovers the unclustered
robust performance bound `optPersonalizedProfit d θ ≤ (1 + Real.log ρ*) * R^{f*}`. -/
theorem optPersonalizedProfit_le_singleton_univ_bound_mul [Fintype M] [Nonempty M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q →
      filteredDemand d pBar θ (robustFactor pBar) q ≤ factorDemand d θ (robustFactor pBar) q)
    (hbdd : BddAbove
      ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * robustFactor pBar i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤
      (1 + Real.log (robustPriceSpread pBar)) * singleFactorProfit d θ (robustFactor pBar) := by
  have h := optPersonalizedProfit_le_maxClusterRatio_bound_mul
    (isFinsetPartition_singleton_univ (M := M)) hθ hpBar_pos hmax
    (fun C hC q hq ↦ by rw [Finset.mem_singleton.mp hC, clusterRobustFactor_univ]; exact hA1 q hq)
    (fun C hC ↦ by rw [Finset.mem_singleton.mp hC, clusterRobustFactor_univ]; exact hbdd)
  rwa [maxClusterRatio_singleton_univ hpBar_pos, partitionSingleFactorProfit_singleton_univ,
    clusterRobustFactor_univ] at h

/-- Every singleton cluster `{j}` satisfies `Optimization.clusterMaxRatio pBar {j} = 1` when
`pBar > 0`. -/
@[simp]
theorem clusterMaxRatio_singleton {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (j : M) :
    Optimization.clusterMaxRatio pBar ({j} : Finset M) = 1 := by
  rw [Optimization.clusterMaxRatio_eq_sup_div_inf hpBar (Finset.singleton_nonempty j)]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.le_sup' (fun i : N ↦
        ({j} : Finset M).sup' (Finset.singleton_nonempty j) (fun m ↦ pBar m i) /
          ({j} : Finset M).inf' (Finset.singleton_nonempty j) (fun m ↦ pBar m i))
      (Finset.mem_univ (Classical.arbitrary N)) |> le_trans (by simp [div_self (hpBar j _).ne']))
  simp [div_self (hpBar j i).ne']

/-- On the singleton partition `Finset.univ.image singleton` (`K = Fintype.card M`),
`Optimization.maxClusterRatio pBar P = 1`. -/
theorem maxClusterRatio_image_singleton [Fintype M] [DecidableEq M] {pBar : M → N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) :
    Optimization.maxClusterRatio pBar ((Finset.univ : Finset M).image singleton) = 1 := by
  refine le_antisymm (Optimization.maxClusterRatio_le le_rfl fun C hC ↦ ?_)
    (Optimization.one_le_maxClusterRatio hpBar _)
  rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
  rw [clusterMaxRatio_singleton hpBar j]

/-- On the singleton partition `Finset.univ.image singleton` (`K = Fintype.card M`), the worst-case
approximation factor `1 + Real.log (Optimization.maxClusterRatio pBar P)` equals `1`. -/
theorem one_add_log_maxClusterRatio_image_singleton [Fintype M] [DecidableEq M] {pBar : M → N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) :
    1 + Real.log
      (Optimization.maxClusterRatio pBar ((Finset.univ : Finset M).image singleton)) = 1 := by
  rw [maxClusterRatio_image_singleton hpBar, Real.log_one, add_zero]

end PartitionRegimes

/-! ### 3. Product-Segment Graph Equivalence, FPF Approximation, and Raw-Ratio Discrepancies -/

section GraphAndFPF

/-- Product-segment node `(i, j) ∈ N × M` in the same-product clustering network. -/
abbrev ProductSegmentPair (N M : Type*) : Type _ := N × M

/-- Same-product adjacency relation between two product-segment nodes `u, v : N × M`. -/
def SameProductAdj {N M : Type*} (u v : N × M) : Prop := u.1 = v.1

/-- Definitional expansion of `SameProductAdj`. -/
theorem sameProductAdj_def {N M : Type*} (u v : N × M) : SameProductAdj u v ↔ u.1 = v.1 := Iff.rfl

@[simp, grind =]
theorem sameProductAdj_iff {N M : Type*} {u v : N × M} : SameProductAdj u v ↔ u.1 = v.1 := Iff.rfl

/-- Edge price ratio `max(pBar u.2 u.1, pBar v.2 v.1) / min(pBar u.2 u.1, pBar v.2 v.1)` between
two product-segment nodes `u, v : N × M`. -/
noncomputable def edgePriceRatio {N M : Type*} (pBar : M → N → ℝ) (u v : N × M) : ℝ :=
  max (pBar u.2 u.1) (pBar v.2 v.1) / min (pBar u.2 u.1) (pBar v.2 v.1)

/-- Definitional formula for `edgePriceRatio`. -/
theorem edgePriceRatio_def {N M : Type*} (pBar : M → N → ℝ) (u v : N × M) :
    edgePriceRatio pBar u v =
      max (pBar u.2 u.1) (pBar v.2 v.1) / min (pBar u.2 u.1) (pBar v.2 v.1) := rfl

/-- Symmetry of `edgePriceRatio`. -/
theorem edgePriceRatio_comm {N M : Type*} (pBar : M → N → ℝ) (u v : N × M) :
    edgePriceRatio pBar u v = edgePriceRatio pBar v u := by
  simp only [edgePriceRatio_def, max_comm, min_comm]

/-- `1 ≤ edgePriceRatio pBar u v` when `pBar > 0`. -/
theorem one_le_edgePriceRatio {N M : Type*} {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i)
    (u v : N × M) : 1 ≤ edgePriceRatio pBar u v :=
  (one_le_div (lt_min (hpBar u.2 u.1) (hpBar v.2 v.1))).mpr min_le_max

/-- Multiplicative triangle inequality for `edgePriceRatio` along same-product edges. -/
theorem edgePriceRatio_mul_triangle {N M : Type*} {pBar : M → N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) {u v w : N × M}
    (huv : SameProductAdj u v) (hvw : SameProductAdj v w) :
    edgePriceRatio pBar u w ≤ edgePriceRatio pBar u v * edgePriceRatio pBar v w := by
  rcases u with ⟨i, j⟩; rcases v with ⟨i₁, l⟩; rcases w with ⟨i₂, r⟩
  have hi₁ : i₁ = i := huv.symm; have hi₂ : i₂ = i₁ := hvw.symm; subst i₁ i₂
  have htri := Optimization.pairwiseMaxRatio_mul_triangle
    (M := M) (N := Unit) (p := fun m _ ↦ pBar m i) (fun m _ ↦ hpBar m i) j l r
  simpa only [Optimization.pairwiseMaxRatio_def, Finset.univ_unique, Finset.sup'_singleton,
    edgePriceRatio_def] using htri

/-- Logarithmic triangle inequality `Real.log (edgePriceRatio pBar u w) ≤ ...` along same-product
edges. -/
theorem log_edgePriceRatio_triangle {N M : Type*} {pBar : M → N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) {u v w : N × M}
    (huv : SameProductAdj u v) (hvw : SameProductAdj v w) :
    Real.log (edgePriceRatio pBar u w) ≤
      Real.log (edgePriceRatio pBar u v) + Real.log (edgePriceRatio pBar v w) := by
  have hpos_uv := lt_of_lt_of_le zero_lt_one (one_le_edgePriceRatio hpBar u v)
  have hpos_vw := lt_of_lt_of_le zero_lt_one (one_le_edgePriceRatio hpBar v w)
  have hpos_uw := lt_of_lt_of_le zero_lt_one (one_le_edgePriceRatio hpBar u w)
  rw [← Real.log_mul hpos_uv.ne' hpos_vw.ne']
  exact Real.log_le_log hpos_uw (edgePriceRatio_mul_triangle hpBar huv hvw)

/-- Graph equivalence for the cluster ratio: on any nonempty cluster `C`,
`Optimization.clusterMaxRatio pBar C` equals the maximum same-product `edgePriceRatio` over all
`(i, (j, l)) ∈ Finset.univ ×ˢ (C ×ˢ C)`. -/
theorem clusterMaxRatio_eq_sup_edgePriceRatio {N M : Type*} [Fintype N] [Nonempty N]
    (pBar : M → N → ℝ) {C : Finset M} (hC : C.Nonempty) :
    Optimization.clusterMaxRatio pBar C =
      (Finset.univ ×ˢ (C ×ˢ C)).sup' (Finset.univ_nonempty.product (hC.product hC))
        (fun ijl ↦ edgePriceRatio pBar (ijl.1, ijl.2.1) (ijl.1, ijl.2.2)) := by
  rw [Optimization.clusterMaxRatio_eq_sup' hC]
  refine le_antisymm (Finset.sup'_le (hC.product hC) _ fun jl hjl ↦ ?_)
    (Finset.sup'_le (Finset.univ_nonempty.product (hC.product hC)) _ fun ijl hijl ↦ ?_)
  · rw [Optimization.pairwiseMaxRatio_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    have hmem : (i, jl) ∈ (Finset.univ : Finset N) ×ˢ (C ×ˢ C) := Finset.mem_product.mpr ⟨hi, hjl⟩
    exact Finset.le_sup'
      (fun ijl : N × M × M ↦ edgePriceRatio pBar (ijl.1, ijl.2.1) (ijl.1, ijl.2.2)) hmem
  · rcases Finset.mem_product.mp hijl with ⟨_, hjl⟩
    rcases Finset.mem_product.mp hjl with ⟨hj, hl⟩
    exact (Optimization.div_le_pairwiseMaxRatio pBar ijl.2.1 ijl.2.2 ijl.1).trans
      (Optimization.pairwiseMaxRatio_le_clusterMaxRatio pBar hj hl |>
        le_trans <| by rw [Optimization.clusterMaxRatio_eq_sup' hC])

/-- Concrete counterexample showing that raw `Optimization.pairwiseMaxRatio` and raw same-product
`edgePriceRatio` fail the additive triangle inequality on `(1), (3), (9)` (`9 > 3 + 3`). -/
theorem clustering_pairwiseMaxRatio_not_triangle :
    ∃ (pBar : Fin 3 → Fin 1 → ℝ), (∀ m i, 0 < pBar m i) ∧
      Optimization.pairwiseMaxRatio pBar 0 2 >
        Optimization.pairwiseMaxRatio pBar 0 1 + Optimization.pairwiseMaxRatio pBar 1 2 ∧
      edgePriceRatio pBar (0, 0) (0, 2) >
        edgePriceRatio pBar (0, 0) (0, 1) + edgePriceRatio pBar (0, 1) (0, 2) := by
  obtain ⟨pBar, hpBar, htri⟩ := Optimization.exists_pairwiseMaxRatio_not_triangle
  have hedge : ∀ j l : Fin 3,
      edgePriceRatio pBar (0, j) (0, l) = Optimization.pairwiseMaxRatio pBar j l := fun j l ↦ by
    rw [Optimization.pairwiseMaxRatio_def]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simp only [huniv, Finset.sup'_singleton, edgePriceRatio_def]
  exact ⟨pBar, hpBar, htri, by simpa only [hedge] using htri⟩

/-- Concrete counterexample showing that Farthest-Point-First does not achieve a multiplicative
`2`-approximation on raw `Optimization.maxClusterRatio` (`32 > 2 * 8`). -/
theorem clustering_fpf_not_two_approx_raw :
    ∃ (pBar : Fin 4 → Fin 3 → ℝ) (hpBar : ∀ m i, 0 < pBar m i) (Popt : Finset (Finset (Fin 4))),
      Metric.IsFinsetPartition (Finset.univ : Finset (Fin 4)) 2 Popt ∧
      Optimization.maxClusterRatio pBar Popt = 8 ∧
      Optimization.maxClusterRatio pBar
        (Optimization.fpfRatioPartition pBar hpBar 0 2 (by decide)) = 32 ∧
      Optimization.maxClusterRatio pBar
        (Optimization.fpfRatioPartition pBar hpBar 0 2 (by decide)) >
        2 * Optimization.maxClusterRatio pBar Popt :=
  Optimization.exists_fpfRatioPartition_gt_two_mul

/-- Logarithmic `2`-approximation guarantee for Farthest-Point-First `K`-clustering in
`Optimization.logRatioPseudoMetric`: for any `K`-partition `P` of `Finset.univ`,
`Real.log (maxClusterRatio pBar P_FPF) ≤ 2 * Real.log (maxClusterRatio pBar P)`. -/
theorem clustering_fpf_log_two_approx {N M : Type*} [Fintype N] [Nonempty N]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (pBar : M → N → ℝ) (hpBar : ∀ m i, 0 < pBar m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K)
    {P : Finset (Finset M)} (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    Real.log (Optimization.maxClusterRatio pBar
        (Optimization.fpfRatioPartition pBar hpBar j₀ K hK)) ≤
      2 * Real.log (Optimization.maxClusterRatio pBar P) :=
  Optimization.log_maxClusterRatio_fpf_le_two_mul pBar hpBar j₀ K hK hP

/-- Repaired worst-case bound-factor approximation guarantee for Farthest-Point-First
`K`-clustering:
`1 + Real.log (maxClusterRatio pBar P_FPF) ≤ 2 * (1 + Real.log (maxClusterRatio pBar P)) - 1`. -/
theorem clustering_fpf_boundFactor_approx {N M : Type*} [Fintype N] [Nonempty N]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (pBar : M → N → ℝ) (hpBar : ∀ m i, 0 < pBar m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K)
    {P : Finset (Finset M)} (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    1 + Real.log (Optimization.maxClusterRatio pBar
        (Optimization.fpfRatioPartition pBar hpBar j₀ K hK)) ≤
      2 * (1 + Real.log (Optimization.maxClusterRatio pBar P)) - 1 :=
  Optimization.maxClusterOneAddLogRatio_fpf_le pBar hpBar j₀ K hK hP

/-- End-to-end algorithmic performance guarantee combining Farthest-Point-First `K`-clustering with
per-cluster robust single-factor pricing: for any reference `K`-partition `P` of `Finset.univ`,
`optPersonalizedProfit d θ ≤ (2 * (1 + Real.log (maxClusterRatio pBar P)) - 1) * R^{f*}_FPF`. -/
theorem optPersonalizedProfit_le_fpf_bound_mul {N M : Type*} [Fintype N] [Nonempty N]
    [Fintype M] [Nonempty M] [DecidableEq M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (j₀ : M) (K : ℕ) (hK : 1 ≤ K)
    (hA1 : ∀ C ∈ Optimization.fpfRatioPartition pBar hpBar_pos j₀ K hK, ∀ q, 0 ≤ q →
      clusterFilteredDemand d pBar θ C (clusterRobustFactor pBar C) q ≤
        clusterFactorDemand d θ C (clusterRobustFactor pBar C) q)
    (hbdd : ∀ C ∈ Optimization.fpfRatioPartition pBar hpBar_pos j₀ K hK, BddAbove ((fun q : ℝ ↦
      ∑ j ∈ C, θ j * segmentProfit d j (fun i ↦ q * clusterRobustFactor pBar C i)) '' Ioi 0))
    {P : Finset (Finset M)} (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    optPersonalizedProfit d θ ≤
      (2 * (1 + Real.log (Optimization.maxClusterRatio pBar P)) - 1) *
        partitionSingleFactorProfit d θ
          (Optimization.fpfRatioPartition pBar hpBar_pos j₀ K hK) (clusterRobustFactor pBar) := by
  set Pfpf := Optimization.fpfRatioPartition pBar hpBar_pos j₀ K hK
  have hPfpf : Metric.IsFinsetPartition (Finset.univ : Finset M) K Pfpf :=
    Optimization.isFinsetPartition_fpfRatioPartition pBar hpBar_pos j₀ K hK
  have hbase := optPersonalizedProfit_le_maxClusterRatio_bound_mul hPfpf hθ hpBar_pos hmax hA1 hbdd
  have hpers_nn : 0 ≤ optPersonalizedProfit d θ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j)
      (optPersonalizedSegmentProfit_nonneg_of_isMaxOn (fun i ↦ (hpBar_pos j i).le) (hmax j))
  have hβ_pos : 0 < 1 + Real.log (Optimization.maxClusterRatio pBar Pfpf) :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right
        (Real.log_nonneg (Optimization.one_le_maxClusterRatio hpBar_pos Pfpf)))
  have hpart_nn : 0 ≤ partitionSingleFactorProfit d θ Pfpf (clusterRobustFactor pBar) :=
    (mul_nonneg_iff_of_pos_left hβ_pos).mp (hpers_nn.trans hbase)
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (clustering_fpf_boundFactor_approx pBar hpBar_pos j₀ K hK hP) hpart_nn)

end GraphAndFPF

end Papers.arxiv_2102_03038
