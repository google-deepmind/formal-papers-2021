module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart,
   "$\mathsf{PFA}$ and $\omega_1$-free compact spaces", arXiv:2104.13698,
   https://arxiv.org/abs/2104.13698, DOI: https://doi.org/10.1007/s10474-021-01197-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.ContinuumConsequences
public import Papers.arxiv_2104_13698.Defs

import Papers.arxiv_2104_13698.CrossIntersectingStep
import Papers.arxiv_2104_13698.SeparableReduction
import Papers.arxiv_2104_13698.UltraFrechetPreservation

/-!
# The Main Result: $\mathsf{PFA}$ and $\omega_1$-Free Compact Spaces (`arXiv:2104.13698`, Section 3)

This module assembles the Section 3 deduction to prove the main dichotomy theorem (Theorem 1) and
its corollaries from Alan Dow and Klaas Pieter Hart, *"$\mathsf{PFA}$ and $\omega_1$-free compact
spaces"*, `arXiv:2104.13698v3` (*Acta Mathematica Hungarica*, 2022), together with joint
non-vacuity instantiations of both dichotomy branches on compact Hausdorff spaces:

1. **First-countability of $\omega_1$-free compacta under $\mathsf{PFA}$ (`main.tex`, lines
   209–212)**:
   - Under `Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff $\omega_1$-free space $X$ is
     first-countable (`firstCountableTopology_of_pfa_isOmegaOneFree`), proved by combining Lemma 3
     (`exists_isClosed_separable_not_firstCountable`), Lemma 5
     (`isForcedCompact_fnOmegaOneTwo_of_pfa`), Lemma 7 (`isUltraFrechet_of_pfa` and
     `isForcedUltraFrechet_fnOmegaOneTwo_of_pfa`), and Lemma 8
     (`exists_converging_omegaOne_seq_of_ultraFrechet`).
   - In particular, under `Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff $\omega_1$-free
     space is Fréchet–Urysohn (`frechetUrysohnSpace_of_pfa_isOmegaOneFree`, strengthening Dow's
     2014 theorem cited in the Introduction, `main.tex` lines 116–119).
2. **Main Dichotomy Theorem (`main.tex`, Theorem 1, lines 204–207, and Section 1, lines 143–146)**:
   - Under `Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff space $X$ either contains an
     injective converging $\omega_1$-sequence or is first-countable
     (`exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa`,
     `firstCountableTopology_or_exists_converging_omegaOne_seq_of_pfa`).
   - Combining Theorem 1 with the Section 1 mutual-exclusivity lemma
     (`dichotomy_exclusive_of_firstCountableTopology`) yields the equivalence
     `FirstCountableTopology X ↔ TopologicalSpace.IsOmegaOneFree X`
     (`firstCountableTopology_iff_isOmegaOneFree_of_pfa`) and the exclusive dichotomy `Xor` between
     containing an injective converging $\omega_1$-sequence and first-countability
     (`xor_exists_converging_omegaOne_seq_firstCountableTopology_of_pfa`).
   - Under `Forcing.ProperForcingAxiom.{u}`, Martin's Axiom and $\mathfrak{c} = \aleph_2$ hold
     simultaneously with the dichotomy (`pfa_implies_ma_continuum_aleph_two_and_juhasz_dichotomy`,
     `main.tex` lines 112–115).
3. **Genuine domain witnesses for both branches (proved under standard Lean axioms)**:
   - The closed unit interval `Set.Icc (0 : ℝ) 1` and the universe-polymorphic Cantor space
     `ℕ → ULift.{u} Bool` are infinite compact Hausdorff spaces satisfying the first-countable /
     $\omega_1$-free branch (`unitInterval_firstCountable_and_isOmegaOneFree`,
     `cantorSpace_firstCountable_and_isOmegaOneFree`).
   - The Alexandroff one-point compactification `OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType`
     is a compact Hausdorff space in every universe `u` satisfying the non-first-countable /
     converging $\omega_1$-sequence branch
     (`onePoint_omegaOne_converging_seq_and_not_firstCountable`), and is not ultra-Fréchet
     (`onePoint_omegaOne_not_isUltraFrechet`).

## Main declarations

- `Papers.arxiv_2104_13698.firstCountableTopology_of_pfa_isOmegaOneFree`
- `Papers.arxiv_2104_13698.frechetUrysohnSpace_of_pfa_isOmegaOneFree`
- `Papers.arxiv_2104_13698.exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa`
- `Papers.arxiv_2104_13698.firstCountableTopology_or_exists_converging_omegaOne_seq_of_pfa`
- `Papers.arxiv_2104_13698.firstCountableTopology_iff_isOmegaOneFree_of_pfa`
- `Papers.arxiv_2104_13698.xor_exists_converging_omegaOne_seq_firstCountableTopology_of_pfa`
- `Papers.arxiv_2104_13698.pfa_implies_ma_continuum_aleph_two_and_juhasz_dichotomy`
- `Papers.arxiv_2104_13698.unitInterval_firstCountable_and_isOmegaOneFree`
- `Papers.arxiv_2104_13698.cantorSpace_firstCountable_and_isOmegaOneFree`
- `Papers.arxiv_2104_13698.onePoint_omegaOne_converging_seq_and_not_firstCountable`
- `Papers.arxiv_2104_13698.onePoint_omegaOne_not_isUltraFrechet`

## Source correspondence

In `main.tex` (`arXiv:2104.13698v3`):

- Abstract (lines 83–86) and Section 3, Theorem 1 (lines 204–212):
  `firstCountableTopology_of_pfa_isOmegaOneFree`,
  `exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa`,
  `firstCountableTopology_or_exists_converging_omegaOne_seq_of_pfa`
- Introduction (lines 112–115):
  `pfa_implies_ma_continuum_aleph_two_and_juhasz_dichotomy`
- Introduction (lines 116–119):
  `frechetUrysohnSpace_of_pfa_isOmegaOneFree`
- Section 1, *Converging $\omega_1$-sequences* (lines 143–146) combined with Theorem 1:
  `firstCountableTopology_iff_isOmegaOneFree_of_pfa`,
  `xor_exists_converging_omegaOne_seq_firstCountableTopology_of_pfa`
- Section 3, Definition 6 negative witness:
  `onePoint_omegaOne_not_isUltraFrechet`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_13698

open Filter Forcing Ordinal Set TopologicalSpace Topology

universe u

/-! ### 1. Proof of Theorem 1 via Lemmas 3, 5, 7, and 8 -/

/-- **Section 3 Contradiction Form of Theorem 1 (`main.tex`, lines 209–212)**: under the Proper
Forcing Axiom (`Forcing.ProperForcingAxiom.{u}`), every compact Hausdorff $\omega_1$-free space $X$
is first-countable.

The proof follows Section 3 directly: assuming $X$ is not first-countable, Lemma 3 extracts a
closed separable compact $\omega_1$-free non-first-countable subspace $S \subseteq X$; Lemma 5
shows $S$ remains compact upon forcing with $\mathrm{Fn}(\omega_1, 2, \aleph_1)$; Lemma 7 shows $S$
is ultra-Fréchet both in the ground model and after forcing with $\mathrm{Fn}(\omega_1, 2,
\aleph_1)$; and Lemma 8 constructs an injective converging $\omega_1$-sequence in $S$,
contradicting $\omega_1$-freeness of $S$. -/
theorem firstCountableTopology_of_pfa_isOmegaOneFree
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hfree : TopologicalSpace.IsOmegaOneFree X) :
    FirstCountableTopology X := by
  by_contra hnfc
  obtain ⟨S, -, hScomp, hSsep, hSfree, hSnfc⟩ :=
    exists_isClosed_separable_not_firstCountable hfree hnfc
  let _ : CompactSpace S := hScomp
  let _ : SeparableSpace S := hSsep
  have hcomp_forced : Forcing.IsForcedCompact FnOmegaOneTwo.{u} S :=
    isForcedCompact_fnOmegaOneTwo_of_pfa hpfa S hSfree
  have huf : IsUltraFrechet S := isUltraFrechet_of_pfa hpfa S hSfree
  have huf_forced : IsForcedUltraFrechet FnOmegaOneTwo.{u} S :=
    isForcedUltraFrechet_fnOmegaOneTwo_of_pfa hpfa S hSfree
  obtain ⟨s, z, hs_inj, hs_lim⟩ :=
    exists_converging_omegaOne_seq_of_ultraFrechet hpfa S hSnfc hcomp_forced huf huf_forced
  exact (TopologicalSpace.isOmegaOneFree_iff.mp hSfree) ⟨s, z, hs_inj, hs_lim⟩

/-- **Introduction Corollary (`main.tex`, lines 116–119)**: under `Forcing.ProperForcingAxiom.{u}`,
every compact Hausdorff $\omega_1$-free space is Fréchet–Urysohn (in fact first-countable). -/
theorem frechetUrysohnSpace_of_pfa_isOmegaOneFree
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hfree : TopologicalSpace.IsOmegaOneFree X) :
    FrechetUrysohnSpace X := by
  have : FirstCountableTopology X := firstCountableTopology_of_pfa_isOmegaOneFree hpfa X hfree
  infer_instance

/-- **Theorem 1 (`main.tex`, lines 204–207)**: under the Proper Forcing Axiom
(`Forcing.ProperForcingAxiom.{u}`), every compact Hausdorff space either contains a non-trivial
(injective) converging $\omega_1$-sequence or is first-countable. -/
theorem exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x)) ∨
    FirstCountableTopology X := by
  by_cases hfree : TopologicalSpace.IsOmegaOneFree X
  · exact Or.inr (firstCountableTopology_of_pfa_isOmegaOneFree hpfa X hfree)
  · rw [TopologicalSpace.isOmegaOneFree_iff, not_not] at hfree
    exact Or.inl hfree

/-- **Abstract Form of Theorem 1 (`main.tex`, lines 83–86 and 204–207)**: under
`Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff space is either first-countable or
contains an injective converging $\omega_1$-sequence. -/
theorem firstCountableTopology_or_exists_converging_omegaOne_seq_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    FirstCountableTopology X ∨
    ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) :=
  (exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa hpfa X).symm

/-- **Equivalence of First-Countability and $\omega_1$-Freeness under $\mathsf{PFA}$ (`main.tex`,
lines 143–146 and 204–207)**: under `Forcing.ProperForcingAxiom.{u}`, a compact Hausdorff space $X$
is first-countable if and only if it is $\omega_1$-free. -/
theorem firstCountableTopology_iff_isOmegaOneFree_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    FirstCountableTopology X ↔ TopologicalSpace.IsOmegaOneFree X :=
  ⟨fun hfc ↦ @TopologicalSpace.IsOmegaOneFree.of_firstCountableTopology X _ hfc inferInstance,
    firstCountableTopology_of_pfa_isOmegaOneFree hpfa X⟩

/-- **Exclusive Dichotomy under $\mathsf{PFA}$ (`main.tex`, lines 143–146 and 204–207)**: under
`Forcing.ProperForcingAxiom.{u}`, every compact Hausdorff space $X$ satisfies *exact* exclusive
disjunction (`Xor`) between containing an injective converging $\omega_1$-sequence and being
first-countable. -/
theorem xor_exists_converging_omegaOne_seq_firstCountableTopology_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Xor
      (∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
        Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x))
      (FirstCountableTopology X) := by
  rcases exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa hpfa X with hseq | hfc
  · refine Or.inl ⟨hseq, fun hfc ↦ ?_⟩
    have : FirstCountableTopology X := hfc
    exact dichotomy_exclusive_of_firstCountableTopology X hseq
  · refine Or.inr ⟨hfc, ?_⟩
    have : FirstCountableTopology X := hfc
    exact dichotomy_exclusive_of_firstCountableTopology X

/-! ### 2. Non-Vacuity Witnesses Realizing Both Dichotomy Branches -/

/-- **First-Countable / $\omega_1$-Free Compact Hausdorff Witness (`Set.Icc (0 : ℝ) 1`)**: under
standard Lean axioms, the closed unit interval $[0, 1] \subseteq \mathbb{R}$ is an infinite compact
Hausdorff space that is both first-countable and $\omega_1$-free, realizing the first-countable
branch of Theorem 1. -/
theorem unitInterval_firstCountable_and_isOmegaOneFree :
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
    T2Space (Set.Icc (0 : ℝ) 1) ∧
    Infinite (Set.Icc (0 : ℝ) 1) ∧
    FirstCountableTopology (Set.Icc (0 : ℝ) 1) ∧
    TopologicalSpace.IsOmegaOneFree (Set.Icc (0 : ℝ) 1) := by
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite :=
    Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)
  exact ⟨inferInstance, inferInstance, hinf.to_subtype, inferInstance,
    TopologicalSpace.IsOmegaOneFree.of_firstCountableTopology (Set.Icc (0 : ℝ) 1)⟩

/-- **Universe-Polymorphic First-Countable / $\omega_1$-Free Compact Hausdorff Witness
(`ℕ → ULift.{u} Bool`)**: in every universe `u`, the Cantor space `ℕ → ULift.{u} Bool` is an
infinite compact Hausdorff space that is both first-countable and $\omega_1$-free. -/
theorem cantorSpace_firstCountable_and_isOmegaOneFree :
    CompactSpace (ℕ → ULift.{u} Bool) ∧
    T2Space (ℕ → ULift.{u} Bool) ∧
    Infinite (ℕ → ULift.{u} Bool) ∧
    FirstCountableTopology (ℕ → ULift.{u} Bool) ∧
    TopologicalSpace.IsOmegaOneFree (ℕ → ULift.{u} Bool) := by
  let e : Bool ≃ₜ ULift.{u} Bool := Homeomorph.ulift.{u, 0}.symm
  have : DiscreteTopology (ULift.{u} Bool) := e.symm.isEmbedding.discreteTopology
  have : CompactSpace (ULift.{u} Bool) := e.compactSpace
  have : Nontrivial (ULift.{u} Bool) :=
    ⟨⟨true⟩, ⟨false⟩, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    TopologicalSpace.IsOmegaOneFree.of_firstCountableTopology (ℕ → ULift.{u} Bool)⟩

private lemma shrink_preimage_Iio_omegaOne_main (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    (Shrink.homeomorph _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
        (Ordinal.omega 1 : Ordinal.{u}).ToType) ⁻¹' Set.Iio β =
      Set.Iio (Ordinal.ToType.toOrd β) := by
  ext x
  change Ordinal.ToType.mk x < β ↔ x < Ordinal.ToType.toOrd β
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]

private lemma shrink_preimage_Iic_omegaOne_main (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    (Shrink.homeomorph _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
        (Ordinal.omega 1 : Ordinal.{u}).ToType) ⁻¹' Set.Iic β =
      Set.Iic (Ordinal.ToType.toOrd β) := by
  ext x
  change Ordinal.ToType.mk x ≤ β ↔ x ≤ Ordinal.ToType.toOrd β
  rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]

private lemma isOpen_Iio_omegaOne_main (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsOpen (Set.Iio β) := by
  rw [← (Shrink.homeomorph _).isOpen_preimage, shrink_preimage_Iio_omegaOne_main]
  exact isOpen_Iio.preimage continuous_subtype_val

private lemma isCompact_Iic_omegaOne_main (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsCompact (Set.Iic β) := by
  let hhomeo : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
      (Ordinal.omega 1 : Ordinal.{u}).ToType := Shrink.homeomorph _
  rw [← hhomeo.surjective.image_preimage (Set.Iic β), shrink_preimage_Iic_omegaOne_main]
  refine IsCompact.image ?_ hhomeo.continuous
  have hval : (Subtype.val : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Ordinal.{u}) ''
      Set.Iic (Ordinal.ToType.toOrd β) = Set.Icc 0 (Ordinal.ToType.toOrd β).1 := by
    ext o
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc, zero_le, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, hle, heq⟩ ↦ heq ▸ hle,
      fun ho ↦ ⟨o, ho.trans_lt (Ordinal.ToType.toOrd β).2, ho, rfl⟩⟩
  exact IsInducing.subtypeVal.isCompact_iff.mpr (hval ▸ isCompact_Icc)

/-- **Converging $\omega_1$-Sequence / Non-First-Countable Compact Hausdorff Witness
(`OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType`)**: in every universe `u`, the Alexandroff
one-point compactification of $\omega_1$ (with its order topology) is a compact Hausdorff space
that is not first-countable and admits an injective converging $\omega_1$-sequence, realizing the
converging $\omega_1$-sequence branch of Theorem 1. -/
theorem onePoint_omegaOne_converging_seq_and_not_firstCountable :
    CompactSpace (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) ∧
    T2Space (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) ∧
    ¬ FirstCountableTopology (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) ∧
    ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType →
        OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType)
      (x : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let X := OnePoint Ω
  have : T2Space Ω :=
    (Shrink.homeomorph _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ Ω).symm.isEmbedding.t2Space
  have : WeaklyLocallyCompactSpace Ω :=
    ⟨fun α ↦ ⟨Set.Iic α, isCompact_Iic_omegaOne_main α, by
      have hEq : (Set.Iic α : Set Ω) = Set.Iio (Ordinal.omegaOneSucc α) := by
        ext γ
        exact Ordinal.lt_omegaOneSucc_iff.symm
      rw [hEq]
      exact (isOpen_Iio_omegaOne_main (Ordinal.omegaOneSucc α)).mem_nhds
        (Ordinal.lt_omegaOneSucc α)⟩⟩
  have hnfree : ¬ TopologicalSpace.IsOmegaOneFree X :=
    TopologicalSpace.not_isOmegaOneFree_onePoint_omegaOne.{u}
  have hseq : ∃ (s : Ω → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
    rwa [TopologicalSpace.isOmegaOneFree_iff, not_not] at hnfree
  have hnfc : ¬ FirstCountableTopology X := fun hfc ↦ by
    have : FirstCountableTopology X := hfc
    exact dichotomy_exclusive_of_firstCountableTopology X hseq
  exact ⟨inferInstance, inferInstance, hnfc, hseq⟩

/-- **Consistency of the Dichotomy with $\mathsf{MA} + \mathfrak{c} = \aleph_2$ under
$\mathsf{PFA}$ (`main.tex`, lines 112–115)**: `Forcing.ProperForcingAxiom.{u}` implies Martin's
Axiom (`Cardinal.MartinsAxiomFull.{u}`), $\mathfrak{c} = \aleph_2$, and the full compact Hausdorff
dichotomy of Theorem 1 simultaneously. -/
theorem pfa_implies_ma_continuum_aleph_two_and_juhasz_dichotomy
    (hpfa : Forcing.ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiomFull.{u} ∧
    Cardinal.continuum.{u} = Cardinal.aleph 2 ∧
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
        Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x)) ∨
      FirstCountableTopology X :=
  ⟨hpfa.martinsAxiomFull, hpfa.continuum_eq_aleph_two,
    fun X _ _ _ ↦ exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa hpfa X⟩

/-- **Negative Witness for `IsUltraFrechet` (`OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType`)**:
in every universe `u`, the Alexandroff one-point compactification of $\omega_1$ is not
ultra-Fréchet, since it fails to have countable tightness. -/
theorem onePoint_omegaOne_not_isUltraFrechet :
    ¬ IsUltraFrechet (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) :=
  fun h ↦ TopologicalSpace.not_isCountablyTight_onePoint_omegaOne (isUltraFrechet_iff.mp h).1

end Papers.arxiv_2104_13698
