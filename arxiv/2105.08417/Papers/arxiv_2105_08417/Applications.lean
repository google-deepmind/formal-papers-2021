module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_08417.SequentialAlgorithm
public import Papers.arxiv_2105_08417.ShapeRegression
public import Papers.arxiv_2105_08417.SimultaneousAlgorithm

/-!
# End-to-End Finite Termination on Shape-Constrained Regression Problems

Integrates Sections 4, 5, and 6 of Jochen Schmid and Miltiadis Poursanidis, *Approximate
solutions of convex semi-infinite optimization problems in finitely many iterations*
(`arXiv:2105.08417`), applying both the sequential and simultaneous finitely terminating algorithms
directly to the shape-constrained regression formulations:

1. **General shape-constrained regression (`Papers.arxiv_2105_08417.seqAlgo_scrp_approxSol`,
   `Papers.arxiv_2105_08417.exists_seqAlgo_scrp_approxSol`,
   `Papers.arxiv_2105_08417.simultAlgo_scrp_approxSol`,
   `Papers.arxiv_2105_08417.exists_simultAlgo_scrp_approxSol`)**: finite-iteration `δ`-approximate
   solution
   guarantees and trace existence for derivative-constrained mean-squared error regression over
   compact convex subsets of `ContDiffCompactMap m U ℝ`.
2. **Parametric polynomial and non-parametric `C^{m,1}` regression
   (`Papers.arxiv_2105_08417.polyParam_algorithms_approxSol`,
   `Papers.arxiv_2105_08417.nonparam_algorithms_approxSol`)**:
   end-to-end sequential and simultaneous `δ`-approximation guarantees on the polynomial ansatz
   space (`Papers.arxiv_2105_08417.polyDegLeCLM '' W` with `Papers.arxiv_2105_08417.polyReg`)
   and the infinite-dimensional
   `C^{m,1}` ball (`Papers.arxiv_2105_08417.nonparamBall` with `Papers.arxiv_2105_08417.l2Reg`).
3. **Joint intended-domain non-vacuity witness
   (`Papers.arxiv_2105_08417.nonparam_symmUnitInterval_joint_witness`)**: explicit non-parametric
   regression
   instance on `ContDiffCompactMap.symmUnitInterval` simultaneously inhabiting strict convexity,
   parameter validity, strict feasibility, `ε = 1` margin feasibility, infinite dimensionality of
   the ansatz space, and finite terminating traces for both the sequential and simultaneous
   algorithms at precision `δ = 1 / 4`.

## Main declarations

- `Papers.arxiv_2105_08417.seqAlgo_scrp_approxSol`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_scrp_approxSol`.
- `Papers.arxiv_2105_08417.simultAlgo_scrp_approxSol`,
  `Papers.arxiv_2105_08417.exists_simultAlgo_scrp_approxSol`.
- `Papers.arxiv_2105_08417.polyParam_algorithms_approxSol`,
  `Papers.arxiv_2105_08417.nonparam_algorithms_approxSol`.
- `Papers.arxiv_2105_08417.nonparam_symmUnitInterval_joint_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2105.08417v2`, Section 6 intro,
lines 1294–1309, connecting Proposition 6.1 and Examples 6.2–6.3 to Theorems 4.4 and 5.2):
- `Papers.arxiv_2105_08417.seqAlgo_scrp_approxSol`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_scrp_approxSol`:
  Theorem 4.4 (Algorithm 4.2) applied to Eq. (6.1) via Proposition 6.1.
- `Papers.arxiv_2105_08417.simultAlgo_scrp_approxSol`,
  `Papers.arxiv_2105_08417.exists_simultAlgo_scrp_approxSol`:
  Theorem 5.2 (Algorithm 5.1) applied to Eq. (6.1) via Proposition 6.1.
- `Papers.arxiv_2105_08417.polyParam_algorithms_approxSol`: Theorems 4.4 and 5.2 on Example 6.2.
- `Papers.arxiv_2105_08417.nonparam_algorithms_approxSol`,
  `Papers.arxiv_2105_08417.nonparam_symmUnitInterval_joint_witness`: Theorems 4.4 and 5.2 on
  repaired Example 6.3.

## Formalization Notes

Uses the domain-regularity typeclass `[Fact (m = 0 ∨ UniqueDiffOn ℝ U)]` for
`ContDiffCompactMap m U ℝ`, the `(interior U).Nonempty` condition for
`Papers.arxiv_2105_08417.polyReg`, and the repaired `C^{m,1}` ball
`Papers.arxiv_2105_08417.nonparamBall` documented in `Papers.arxiv_2105_08417.ShapeRegression`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

open PaperLib
open PaperLib.Optimization
open scoped PaperLib.ContDiffCompactMap

namespace Papers.arxiv_2105_08417

/-! ### 1. General Shape-Constrained Regression with Sequential and Simultaneous Algorithms -/

section GeneralScrpEndToEnd

/-- Applying the sequential algorithm (`Papers.arxiv_2105_08417.IsSeqAlgoTrace`) to a strictly
feasible
derivative-constrained mean-squared error regression problem (`Papers.arxiv_2105_08417.scrpObj`,
`Papers.arxiv_2105_08417.scrpConstraint`) on nonempty compact convex
`V ⊆ ContDiffCompactMap m U ℝ` with continuous strictly convex regularization `σ` and locally
Lipschitz affine-in-jet constraints `ψ i`
yields a `δ`-approximate solution at the stopping index `mStar`. -/
theorem seqAlgo_scrp_approxSol
    {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet V (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀₀ δ εStar : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀₀ : Finset U} {mStar : ℕ} {vOut : ℕ → ContDiffCompactMap m U ℝ}
    {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ} {YInit : ℕ → Finset U}
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r)
    (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet V (scrpConstraint ψ) εStar Set.univ).Nonempty)
    (hmStar : ∀ m' ≥ mStar,
      ε₀₀ / r ^ m' ≤ εStar ∧
        sipModulus V (scrpObj uData tData σ) (Metric.diam V / εStar * (ε₀₀ / r ^ m')) ≤ δ / 2 ∧
        δBar m' ≤ δ / 2)
    (htrace : IsSeqAlgoTrace V (scrpObj uData tData σ) (scrpConstraint ψ) ρ r ε₀₀ δBar δUnder
      Y₀₀ (mStar : ℕ∞) vOut εOut εInit kSeq YInit) :
    IsSipApproxSol V (scrpObj uData tData σ) (scrpConstraint ψ) 0 Set.univ δ (vOut mStar) :=
  seqAlgo_approxSol
    (isSipStrictlyConvex_scrp_of_locallyLipschitz hU_ne hV_ne hV_comp hV_conv hI_ne hI_fin
      uData tData hσ_cont hσ_sconv hψ_lip hψ_aff)
    hparam hstrict hδ hε₀₀ hr hεStar_pos hεStar_ne hmStar htrace

/-- Existence of an explicit stopping index `mStar : ℕ` and a finite-horizon sequential algorithm
trace terminating at a `δ`-approximate solution of a strictly feasible shape-constrained
regression problem. -/
theorem exists_seqAlgo_scrp_approxSol
    {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet V (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (Y₀₀ : Finset U) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r) :
    ∃ (mStar : ℕ) (vOut : ℕ → ContDiffCompactMap m U ℝ) (εOut εInit : ℕ → ℝ)
      (kSeq : ℕ → ℕ) (YInit : ℕ → Finset U),
      IsSeqAlgoTrace V (scrpObj uData tData σ) (scrpConstraint ψ) ρ r ε₀₀ δBar δUnder
        Y₀₀ (mStar : ℕ∞) vOut εOut εInit kSeq YInit ∧
        IsSipApproxSol V (scrpObj uData tData σ) (scrpConstraint ψ) 0 Set.univ δ
          (vOut mStar) := by
  have hsc := isSipStrictlyConvex_scrp_of_locallyLipschitz hU_ne hV_ne hV_comp hV_conv hI_ne hI_fin
    uData tData hσ_cont hσ_sconv hψ_lip hψ_aff
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun v hv i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hv i) hstrict
  obtain ⟨mStar, hmStar⟩ := exists_seqAlgo_stopping_index hsc hparam hδ hε₀₀ hr hεStar_pos
  obtain ⟨vOut, εOut, εInit, kSeq, YInit, htrace⟩ :=
    exists_isSeqAlgoTrace Y₀₀ (mStar : ℕ∞) hsc hparam hstrict hr hε₀₀
  exact ⟨mStar, vOut, εOut, εInit, kSeq, YInit, htrace,
    seqAlgo_approxSol hsc hparam hstrict hδ hε₀₀ hr hεStar_pos hεStar_ne hmStar htrace⟩

/-- Every simultaneous algorithm trace (`Papers.arxiv_2105_08417.IsSimultAlgoTrace`) for a
strictly feasible
shape-constrained regression problem on nonempty compact convex `V ⊆ ContDiffCompactMap m U ℝ`
with continuous strictly convex regularization `σ`, locally Lipschitz affine-in-jet constraints
`ψ i`, and `⨆ k, δBar k < δ / 2` terminates after finitely many iterations at a `δ`-approximate
solution. -/
theorem simultAlgo_scrp_approxSol
    {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet V (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset U} {vCheck vHat : ℕ → ContDiffCompactMap m U ℝ}
    {uCheck uHat : ℕ → I → U} {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ}
    {YCheck YHat : ℕ → Finset U} {kEnd : ℕ∞}
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2)
    (htrace : IsSimultAlgoTrace V (scrpObj uData tData σ) (scrpConstraint ψ) ρ r ε₀ (δ / 2)
      δBar δUnder YCheck₀ YHat₀ vCheck vHat uCheck uHat iCheck iHat εSeq YCheck YHat kEnd) :
    ∃ kStar : ℕ, kEnd = (kStar : ℕ∞) ∧
      IsSipApproxSol V (scrpObj uData tData σ) (scrpConstraint ψ) 0 Set.univ δ (vHat kStar) :=
  simultAlgo_terminates_approxSol
    (isSipStrictlyConvex_scrp_of_locallyLipschitz hU_ne hV_ne hV_comp hV_conv hI_ne hI_fin
      uData tData hσ_cont hσ_sconv hψ_lip hψ_aff)
    hparam hstrict hδ hε₀ hr hδBar htrace

/-- Existence of a finite terminating simultaneous algorithm trace at a `δ`-approximate solution
of a strictly feasible shape-constrained regression problem. -/
theorem exists_simultAlgo_scrp_approxSol
    {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet V (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (YCheck₀ YHat₀ : Finset U) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2) :
    ∃ (vCheck vHat : ℕ → ContDiffCompactMap m U ℝ) (uCheck uHat : ℕ → I → U)
      (iCheck iHat : ℕ → I) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset U) (kStar : ℕ),
      IsSimultAlgoTrace V (scrpObj uData tData σ) (scrpConstraint ψ) ρ r ε₀ (δ / 2)
        δBar δUnder YCheck₀ YHat₀ vCheck vHat uCheck uHat iCheck iHat εSeq YCheck YHat
        (kStar : ℕ∞) ∧
        IsSipApproxSol V (scrpObj uData tData σ) (scrpConstraint ψ) 0 Set.univ δ
          (vHat kStar) :=
  exists_isSimultAlgoTrace YCheck₀ YHat₀
    (isSipStrictlyConvex_scrp_of_locallyLipschitz hU_ne hV_ne hV_comp hV_conv hI_ne hI_fin
      uData tData hσ_cont hσ_sconv hψ_lip hψ_aff)
    hparam hstrict hδ hε₀ hr hδBar

end GeneralScrpEndToEnd

/-! ### 2. Parametric Polynomial and Non-Parametric `C^{m,1}` Applications -/

section ConcreteRegressionApps

/-- Both the sequential and simultaneous algorithms produce finite terminating `δ`-approximate
solutions on parametric polynomial shape-constrained regression over
`Papers.arxiv_2105_08417.polyDegLeCLM '' W` with regularization
`Papers.arxiv_2105_08417.polyReg` when
`(interior U).Nonempty`. -/
theorem polyParam_algorithms_approxSol
    {N n m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*}
    {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)}
    (hU_int : (interior U).Nonempty) (hW_ne : W.Nonempty) (hW_comp : IsCompact W)
    (hW_conv : Convex ℝ W) (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ) {ς : ℝ} (hς : 0 < ς)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet (polyDegLeCLM n m U '' W)
      (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (Y₀₀ : Finset U) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2) :
    let V := polyDegLeCLM n m U '' W
    let f := scrpObj uData tData (polyReg n m U ς)
    let g := scrpConstraint ψ
    (∃ (mStar : ℕ) (vOut : ℕ → ContDiffCompactMap m U ℝ) (εOut εInit : ℕ → ℝ)
        (kSeq : ℕ → ℕ) (YInit : ℕ → Finset U),
        IsSeqAlgoTrace V f g ρ r ε₀ δBar δUnder Y₀₀ (mStar : ℕ∞)
          vOut εOut εInit kSeq YInit ∧
          IsSipApproxSol V f g 0 Set.univ δ (vOut mStar)) ∧
      (∃ (vCheck vHat : ℕ → ContDiffCompactMap m U ℝ) (uCheck uHat : ℕ → I → U)
        (iCheck iHat : ℕ → I) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset U) (kStar : ℕ),
        IsSimultAlgoTrace V f g ρ r ε₀ (δ / 2) δBar δUnder Y₀₀ Y₀₀
          vCheck vHat uCheck uHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) ∧
          IsSipApproxSol V f g 0 Set.univ δ (vHat kStar)) := by
  intro V f g
  have hsc := isSipStrictlyConvex_polyParam hU_int hW_ne hW_comp hW_conv hI_ne hI_fin
    uData tData hς hψ_cont hψ_aff
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun v hv i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hv i) hstrict
  obtain ⟨mStar, hmStar⟩ := exists_seqAlgo_stopping_index hsc hparam hδ hε₀ hr hεStar_pos
  obtain ⟨vOut, εOut, εInit, kSeq, YInit, hseq⟩ :=
    exists_isSeqAlgoTrace Y₀₀ (mStar : ℕ∞) hsc hparam hstrict hr hε₀
  refine ⟨⟨mStar, vOut, εOut, εInit, kSeq, YInit, hseq,
      seqAlgo_approxSol hsc hparam hstrict hδ hε₀ hr hεStar_pos hεStar_ne hmStar hseq⟩,
    exists_isSimultAlgoTrace Y₀₀ Y₀₀ hsc hparam hstrict hδ hε₀ hr hδBar⟩

/-- Both the sequential and simultaneous algorithms produce finite terminating `δ`-approximate
solutions on infinite-dimensional non-parametric `C^{m,1}` shape-constrained regression over
`Papers.arxiv_2105_08417.nonparamBall m U R` with `L^2` regularization
`Papers.arxiv_2105_08417.l2Reg ς`. -/
theorem nonparam_algorithms_approxSol
    {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U]
    [Fact (Convex ℝ U)] [Fact (interior U).Nonempty] {I : Type*}
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (hstrict : (sipStrictFeasibleSet (nonparamBall m U R) (scrpConstraint ψ) Set.univ).Nonempty)
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (Y₀₀ : Finset U) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2) :
    let V := nonparamBall m U R
    let f := scrpObj uData tData (l2Reg ς)
    let g := scrpConstraint ψ
    (∃ (mStar : ℕ) (vOut : ℕ → ContDiffCompactMap m U ℝ) (εOut εInit : ℕ → ℝ)
        (kSeq : ℕ → ℕ) (YInit : ℕ → Finset U),
        IsSeqAlgoTrace V f g ρ r ε₀ δBar δUnder Y₀₀ (mStar : ℕ∞)
          vOut εOut εInit kSeq YInit ∧
          IsSipApproxSol V f g 0 Set.univ δ (vOut mStar)) ∧
      (∃ (vCheck vHat : ℕ → ContDiffCompactMap m U ℝ) (uCheck uHat : ℕ → I → U)
        (iCheck iHat : ℕ → I) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset U) (kStar : ℕ),
        IsSimultAlgoTrace V f g ρ r ε₀ (δ / 2) δBar δUnder Y₀₀ Y₀₀
          vCheck vHat uCheck uHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) ∧
          IsSipApproxSol V f g 0 Set.univ δ (vHat kStar)) := by
  intro V f g
  have hsc := isSipStrictlyConvex_nonparam hI_ne hI_fin uData tData hR hς hψ_cont hψ_aff
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun v hv i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hv i) hstrict
  obtain ⟨mStar, hmStar⟩ := exists_seqAlgo_stopping_index hsc hparam hδ hε₀ hr hεStar_pos
  obtain ⟨vOut, εOut, εInit, kSeq, YInit, hseq⟩ :=
    exists_isSeqAlgoTrace Y₀₀ (mStar : ℕ∞) hsc hparam hstrict hr hε₀
  refine ⟨⟨mStar, vOut, εOut, εInit, kSeq, YInit, hseq,
      seqAlgo_approxSol hsc hparam hstrict hδ hε₀ hr hεStar_pos hεStar_ne hmStar hseq⟩,
    exists_isSimultAlgoTrace Y₀₀ Y₀₀ hsc hparam hstrict hδ hε₀ hr hδBar⟩

/-- **Joint intended-domain non-vacuity witness** on an infinite-dimensional non-parametric
shape-constrained regression problem over `ContDiffCompactMap.symmUnitInterval`: all hypotheses
of the standing convexity, parameter-validity, strict-feasibility, sequential, and simultaneous
finite-termination theorems hold simultaneously, yielding concrete finite terminating `1 / 4`-approx
solutions for both algorithms. -/
theorem nonparam_symmUnitInterval_joint_witness (m : ℕ) :
    let U := ContDiffCompactMap.symmUnitInterval
    let u₀ : U := ⟨0, ContDiffCompactMap.mem_symmUnitInterval_iff.mpr ⟨by norm_num, by norm_num⟩⟩
    let u₁ : U := ⟨WithLp.toLp 2 (fun _ ↦ 1),
      ContDiffCompactMap.mem_symmUnitInterval_iff.mpr ⟨by norm_num, by norm_num⟩⟩
    let uData : Fin 2 → U := ![u₀, u₁]
    let tData : Fin 2 → ℝ := ![0, 1]
    let V := nonparamBall m U 1
    let f := scrpObj uData tData (l2Reg 1)
    let α₀ : {α : Fin 1 → ℕ // ∑ j, α j ≤ m} := ⟨0, by simp⟩
    let g := scrpConstraint (fun (i : Fin 2)
      (p : EuclideanSpace ℝ (Fin 1) × ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ)) ↦
        if i = 0 then p.2 α₀ - 1 else -p.2 α₀ - 1)
    let ρ : WithTop ℝ≥0 := ((1 : ℝ≥0) : WithTop ℝ≥0)
    let δBar : ℕ → ℝ := fun _ ↦ 0
    let δUnder : ℕ → Fin 2 → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1)
    IsCompact V ∧
      Convex ℝ V ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ V) ∧
      IsSipStrictlyConvex V f g ∧
      IsCoreParamValid δBar δUnder ρ ∧
      (sipStrictFeasibleSet V g Set.univ).Nonempty ∧
      (0 : ContDiffCompactMap m U ℝ) ∈ sipFeasibleSet V g 1 Set.univ ∧
      (∃ (mStar : ℕ) (vOut : ℕ → ContDiffCompactMap m U ℝ) (εOut εInit : ℕ → ℝ)
          (kSeq : ℕ → ℕ) (YInit : ℕ → Finset U),
          IsSeqAlgoTrace V f g ρ 2 1 δBar δUnder ∅ (mStar : ℕ∞)
            vOut εOut εInit kSeq YInit ∧
            IsSipApproxSol V f g 0 Set.univ (1 / 4) (vOut mStar)) ∧
      (∃ (vCheck vHat : ℕ → ContDiffCompactMap m U ℝ) (uCheck uHat : ℕ → Fin 2 → U)
          (iCheck iHat : ℕ → Fin 2) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset U) (kStar : ℕ),
          IsSimultAlgoTrace V f g ρ 2 1 (1 / 8) δBar δUnder ∅ ∅
            vCheck vHat uCheck uHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) ∧
            IsSipApproxSol V f g 0 Set.univ (1 / 4) (vHat kStar)) := by
  intro U u₀ u₁ uData tData V f α₀ g ρ δBar δUnder
  obtain ⟨hcomp, hconv, hinfdim, hsc, hstrict⟩ :=
    nonparam_symmUnitInterval_witness m uData tData one_pos one_pos
  have hparam : IsCoreParamValid δBar δUnder ρ := by
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ by dsimp [δUnder]; positivity, fun _ ↦ ?_,
      Or.inl ⟨0, fun _ _ ↦ rfl⟩⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have h0_feas : (0 : ContDiffCompactMap m U ℝ) ∈ sipFeasibleSet V g 1 Set.univ := by
    refine mem_sipFeasibleSet_iff.mpr ⟨?_, fun u _ i ↦ ?_⟩
    · exact mem_nonparamBall_iff.mpr ⟨by simp, fun x y ↦ by
        simp only [ContDiffCompactMap.derivWithin_zero_eq, sub_self, norm_zero, one_mul,
          dist_nonneg]⟩
    · simp only [g, scrpConstraint_apply, α₀, ContDiffCompactMap.multiIndexDerivWithin_zero]
      split_ifs <;> norm_num
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) × ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ :=
    fun i p ↦ if i = 0 then p.2 α₀ - 1 else -p.2 α₀ - 1
  have hψ_cont : ∀ i : Fin 2, Continuous (ψ i) := by
    intro i
    by_cases hi : i = 0
    · simp only [ψ, hi, ↓reduceIte]
      exact ((continuous_apply α₀).comp continuous_snd).sub continuous_const
    · simp only [ψ, hi, ↓reduceIte]
      exact (((continuous_apply α₀).comp continuous_snd).neg).sub continuous_const
  have hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c := fun i _ ↦
    if hi : i = 0 then
      ⟨LinearMap.proj α₀, -1, fun z ↦ by simp [ψ, hi, sub_eq_add_neg]⟩
    else
      ⟨-LinearMap.proj α₀, -1, fun z ↦ by simp [ψ, hi, sub_eq_add_neg]⟩
  have hδBar : (⨆ k : ℕ, δBar k) < (1 / 4 : ℝ) / 2 := by
    have hsup : (⨆ k : ℕ, δBar k) = 0 := ciSup_const
    linarith
  obtain ⟨hseq, hsimult⟩ := nonparam_algorithms_approxSol ⟨(0 : Fin 2)⟩ inferInstance uData tData
    one_pos one_pos hψ_cont hψ_aff hstrict ∅ hparam (by norm_num : (0 : ℝ) < 1 / 4)
    one_pos one_lt_two hδBar
  exact ⟨hcomp, hconv, hinfdim, hsc, hparam, hstrict, h0_feas, hseq,
    by simpa only [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using hsimult⟩

end ConcreteRegressionApps

end Papers.arxiv_2105_08417
