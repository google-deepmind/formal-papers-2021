module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukund Madhav Mishra, Rachna Aggarwal,
   "Group of isometries of the Hilbert ball equipped with the Caratheodory metric",
   arXiv:2108.05703, https://arxiv.org/abs/2108.05703. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NormEquality
public import PaperLib.Analysis.Spectral.NormalMultiplicity.Decomposition
public import Papers.arxiv_2108_05703.CaratheodoryAut
public import Papers.arxiv_2108_05703.PontryaginGroup

import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Topology.Algebra.Module.Cardinality
import Papers.arxiv_2108_05703.ProjectiveDynamics

/-!
# Unitary Equivalence to the Inverse and Cardinalities of Isometry and Normal Classes

This module formalizes Section 4 of Mukund Madhav Mishra and Rachna Aggarwal,
*"Group of isometries of the Hilbert ball equipped with the Carathéodory metric"*,
`arXiv:2108.05703v2`:

1. **Unitary conjugacy to the inverse in the Pontryagin isometry group $G$**: exact block-entry and
   phase characterization of when $T = e^{i\theta}\begin{bmatrix} UA & U\xi \\ \langle \cdot, \xi
   \rangle & a \end{bmatrix} \in G$ is conjugate to $T^{-1}$ by a unitary lift $\mathrm{diag}(V, 1)$
   or by an arbitrary unitary element of $G$, sufficiency for ambient Hilbert-space unitary
   equivalence on $H \oplus \mathbb{C}$, the boost example $V = -I$, and a counterexample on
   $\ell^2(\mathbb{N}, \mathbb{C})$ showing that ambient unitary equivalence on $H \oplus
   \mathbb{C}$ does not force $\theta \in \pi \mathbb{Z}$.
2. **Continuum cardinalities of Hilbert-ball isometry classes**: $|H| = |B(H)| = |U(H)| = |G| =
   |G_s| = |\mathrm{Aut}(B)| = \mathfrak{c}$ on separable complex Hilbert spaces.
3. **Borel multiplicity and cardinality of normal unitary equivalence classes**: continuum
   cardinalities of planar Borel sets $\mathcal{B}(\mathbb{C})$, compact sets $\mathcal{K}$, Borel
   set sequences $\mathcal{B}_s(\mathbb{C})$, and compact-indexed Borel sequence families
   $\bigsqcup_{K \in \mathcal{K}} \mathcal{B}_s(K)$, connection of Conway's spectral multiplicity
   decomposition to the quotient $\mathcal{N}_U$ of normal operators modulo unitary equivalence,
   surjectivity of the spectrum map onto nonempty compact planar subsets when $\dim_{\mathbb{C}} H =
   \infty$, and $|\mathcal{N}| = |\mathcal{N}_U| = \mathfrak{c}$ on both $H$ and $H \oplus
   \mathbb{C}$.

Note on inner-product convention: `arXiv:2108.05703v2` takes $\langle x, y \rangle$ linear in $x$
and conjugate-linear in $y$, whereas Mathlib's `inner ℂ u v` is conjugate-linear in `u` and linear
in `v`; accordingly $\langle x, y \rangle_{\mathrm{paper}} = \text{`inner ℂ y x`}$.

## Main declarations

* `Papers.arxiv_2108_05703.exists_kreinUnitaryLift_conj_eq_inv_iff`,
  `Papers.arxiv_2108_05703.exists_unitary_krein_conj_eq_inv_iff`,
  `Papers.arxiv_2108_05703.isUnitarilyEquiv_kreinOp_inv_of_exists_unitary`,
  `Papers.arxiv_2108_05703.kreinUnitaryLift_neg_one_conj_kreinBoost`,
  `Papers.arxiv_2108_05703.isUnitarilyEquiv_kreinOp_kreinBoost_inv`,
  `Papers.arxiv_2108_05703.exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2`:
  conjugacy of $T \in G$ to $T^{-1}$, boost example, and $\ell^2(\mathbb{N}, \mathbb{C})$
  counterexample at $\theta = \pi / 2$.
* `Papers.arxiv_2108_05703.kreinSelfAdjointSet`,
  `Papers.arxiv_2108_05703.cardinal_hilbertSpace_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_continuousLinearMap_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_unitary_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_kreinIsometryGroup_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_kreinSelfAdjointSet_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_unitary_krein_selfAdjoint_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_hilbertBallAut_eq_continuum`
  (and `_of_not_finiteDimensional` forms): the subset $G_s$ and continuum cardinalities of $H$,
  $B(H)$, $U(H)$, $G$, $G_s$, and $\mathrm{Aut}(B)$.
* `Papers.arxiv_2108_05703.normalOperatorSet`, `Papers.arxiv_2108_05703.normalUnitarySetoid`,
  `Papers.arxiv_2108_05703.NormalUnitaryClass`,
  `Papers.arxiv_2108_05703.NormalUnitaryClass.spectrum`,
  `Papers.arxiv_2108_05703.cardinal_measurableSet_complex_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_compactSet_complex_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_nonemptyCompactSet_complex_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_measurableSeq_complex_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_sigma_compactSet_measurableSeq_complex_eq_continuum`,
  `Papers.arxiv_2108_05703.NormalUnitaryClass.exists_antitone_borel_directSum_spectralMul`,
  `Papers.arxiv_2108_05703.NormalUnitaryClass.exists_antitone_borel_subset_spectrum`,
  `Papers.arxiv_2108_05703.surjective_normalUnitaryClass_spectrum`,
  `Papers.arxiv_2108_05703.cardinal_normalOperatorSet_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_normalUnitaryClass_eq_continuum`,
  `Papers.arxiv_2108_05703.cardinal_normalUnitaryClass_kreinSpace_eq_continuum`:
  normal operators $\mathcal{N}$, unitary classes $\mathcal{N}_U$, planar Borel and compact set
  cardinalities, Conway decomposition on $\mathcal{N}_U$, spectrum surjectivity, and
  $|\mathcal{N}| = |\mathcal{N}_U| = \mathfrak{c}$.

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`, Section 4, lines 343–421):
* Proposition 4.1 & example (lines 346–380): `exists_kreinUnitaryLift_conj_eq_inv_iff`,
  `exists_unitary_krein_conj_eq_inv_iff`, `isUnitarilyEquiv_kreinOp_inv_of_exists_unitary`,
  `kreinUnitaryLift_neg_one_conj_kreinBoost`, `isUnitarilyEquiv_kreinOp_kreinBoost_inv`,
  `exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2`.
* Proposition 4.2 (lines 385–401): `kreinSelfAdjointSet`, `cardinal_hilbertSpace_eq_continuum`,
  `cardinal_continuousLinearMap_eq_continuum`, `cardinal_unitary_eq_continuum`,
  `cardinal_kreinIsometryGroup_eq_continuum`, `cardinal_kreinSelfAdjointSet_eq_continuum`,
  `cardinal_unitary_krein_selfAdjoint_eq_continuum`, `cardinal_hilbertBallAut_eq_continuum`, and
  their `_of_not_finiteDimensional` specializations.
* Theorem 4.3 & Proposition 4.4 (lines 403–421, Introduction line 47): `normalOperatorSet`,
  `normalUnitarySetoid`, `NormalUnitaryClass`, `NormalUnitaryClass.spectrum`,
  `cardinal_measurableSet_complex_eq_continuum`, `cardinal_compactSet_complex_eq_continuum`,
  `cardinal_nonemptyCompactSet_complex_eq_continuum`, `cardinal_measurableSeq_complex_eq_continuum`,
  `cardinal_sigma_compactSet_measurableSeq_complex_eq_continuum`,
  `NormalUnitaryClass.exists_antitone_borel_directSum_spectralMul`,
  `NormalUnitaryClass.exists_antitone_borel_subset_spectrum`,
  `exists_normalUnitaryClass_spectrum_eq`, `surjective_normalUnitaryClass_spectrum`,
  `cardinal_normalUnitaryClass_le_normalOperatorSet`, `cardinal_normalOperatorSet_eq_continuum`,
  `cardinal_normalOperatorSet_eq_continuum_of_not_finiteDimensional`,
  `cardinal_normalUnitaryClass_eq_continuum_of_not_finiteDimensional`,
  `cardinal_normalUnitaryClass_eq_continuum`, `cardinal_normalUnitaryClass_kreinSpace_eq_continuum`.

## Formalization Notes

In `arXiv:2108.05703v2`, Proposition 4.1 (lines 346–376), the proof restricts the conjugating
unitary operator on $H \oplus \mathbb{C}$ to a block-diagonal lift $\mathrm{diag}(V, 1)$ (which up
to a central scalar phase $e^{i\alpha} I$ accounts for all unitary elements inside the Pontryagin
isometry group $G$; see `exists_kreinUnitaryLift_conj_eq_inv_iff` and
`exists_unitary_krein_conj_eq_inv_iff`). For unrestricted ambient Hilbert-space unitary equivalence
on $H \oplus \mathbb{C}$ (`ContinuousLinearMap.IsUnitarilyEquiv`), those conditions remain
sufficient (`isUnitarilyEquiv_kreinOp_inv_of_exists_unitary`), but $\theta \in \pi \mathbb{Z}$ is
not necessary: on $\ell^2(\mathbb{N}, \mathbb{C})$ with $\xi = e_0 \neq 0$ and $\theta = \pi / 2
\notin \pi \mathbb{Z}$, `exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2`
constructs $T \in G$ unitarily equivalent on $H \oplus \mathbb{C}$ to $T^{-1}$.
-/

public section
noncomputable section

universe u

open Cardinal Function MeasureTheory Set TopologicalSpace
open scoped Cardinal ComplexConjugate ENNReal NNReal Topology lp

namespace Papers.arxiv_2108_05703

open InnerProductSpace ContinuousLinearMap

/-! ### Part 1: Unitary equivalence of an element of `G` to its inverse -/

section UnitaryConjInv
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma star_coe_unitary_eq_coe_inv (V : unitary (H →L[ℂ] H)) :
    star (V : H →L[ℂ] H) = ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  have h2 : (V : H →L[ℂ] H) * ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 := by
    change ((V * V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1
    rw [mul_inv_cancel, OneMemClass.coe_one]
  calc
    star (V : H →L[ℂ] H)
        = star (V : H →L[ℂ] H) * ((V : H →L[ℂ] H) *
            ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by rw [h2, mul_one]
    _ = (star (V : H →L[ℂ] H) * (V : H →L[ℂ] H)) *
          ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by rw [mul_assoc]
    _ = ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by rw [Unitary.coe_star_mul_self, one_mul]
private lemma exp_mul_I_eq_exp_neg_mul_I_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) ↔
      ∃ n : ℤ, θ = n * Real.pi := by
  constructor
  · intro h
    have hmul : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 := congrArg (· * Complex.exp ((θ : ℂ) * Complex.I)) h
      rw [← Complex.exp_add, ← Complex.exp_add] at h1
      have hzero : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      have htwo : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rwa [hzero, Complex.exp_zero, htwo] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hmul
    have hI : ((2 * θ : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have hreal := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    apply mul_right_cancel₀ (Complex.exp_ne_zero (((n * Real.pi : ℝ) : ℂ) * Complex.I))
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero : -(((n * Real.pi : ℝ) : ℂ)) * Complex.I +
        ((n * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by ring
    have htwo : ((n * Real.pi : ℝ) : ℂ) * Complex.I + ((n * Real.pi : ℝ) : ℂ) * Complex.I =
        ↑n * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [hzero, Complex.exp_zero, htwo, Complex.exp_int_mul_two_pi_mul_I]
private lemma exists_phase_mul_unitaryLift_of_kreinOp_mem_unitary {W : kreinIsometryGroup H}
    (hW : kreinOp W ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ))) :
    ∃ (α : ℝ) (V : unitary (H →L[ℂ] H)), W = kreinPhase α * kreinUnitaryLift V := by
  obtain ⟨α, V, ζ, rfl⟩ := exists_kreinCanonical_eq W
  have hstar_inv : star (kreinOp (kreinCanonical α V ζ)) = kreinOp (kreinCanonical α V ζ)⁻¹ := by
    have h2 := congrArg (· * kreinOp (kreinCanonical α V ζ)⁻¹) (Unitary.star_mul_self_of_mem hW)
    rwa [mul_assoc, kreinOp_mul_inv, mul_one, one_mul] at h2
  rw [star_kreinOp_kreinCanonical, kreinOp_kreinCanonical_inv] at hstar_inv
  have hblock := kreinBlockCLM_eq_iff.mp (smul_right_injective _ (Complex.exp_ne_zero _) hstar_inv)
  have htwo : (2 : ℂ) • ζ = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hblock.2.1
  have hζ0 : ζ = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  subst hζ0
  exact ⟨α, V, by rw [kreinCanonical_eq_mul, kreinBoost_zero, mul_one]⟩
/-- Conjugacy of `kreinCanonical θ U ξ` to its inverse by a block-diagonal unitary lift
`kreinUnitaryLift V` holds if and only if `V` conjugates `U * boostPosOp ξ` to its adjoint,
`V ξ = -U ξ`, `V⁻¹ ξ = -U ξ`, and `θ` is an integer multiple of `π`. -/
theorem exists_kreinUnitaryLift_conj_eq_inv_iff (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    (∃ V : unitary (H →L[ℂ] H),
      (kreinUnitaryLift V)⁻¹ * kreinCanonical θ U ξ * kreinUnitaryLift V =
        (kreinCanonical θ U ξ)⁻¹) ↔
      ∃ V : unitary (H →L[ℂ] H),
        star ((U : H →L[ℂ] H) * boostPosOp ξ) =
          ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
            ((U : H →L[ℂ] H) * boostPosOp ξ) * (V : H →L[ℂ] H) ∧
        (V : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
        ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
        ∃ n : ℤ, θ = n * Real.pi := by
  refine exists_congr fun V ↦ ?_
  rw [← kreinOp_inj, kreinUnitaryLift_inv, kreinOp_mul, kreinOp_mul, kreinOp_kreinUnitaryLift,
    kreinOp_kreinUnitaryLift, kreinOp_kreinCanonical, kreinOp_kreinCanonical_inv]
  set c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set c' : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hlhs :
      kreinBlockCLM ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) 0 0 1 *
          (c • kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ
            (boostScalar ξ : ℂ)) *
          kreinBlockCLM (V : H →L[ℂ] H) 0 0 1 =
        c • kreinBlockCLM
          (((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
            ((U : H →L[ℂ] H) * boostPosOp ξ) * (V : H →L[ℂ] H))
          (((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((U : H →L[ℂ] H) ξ))
          (((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)
          (boostScalar ξ : ℂ) := by
    rw [mul_smul_comm, smul_mul_assoc, kreinBlockCLM_mul, kreinBlockCLM_mul]
    simp [star_coe_unitary_eq_coe_inv]
  rw [hlhs, kreinBlockCLM_smul, kreinBlockCLM_smul, kreinBlockCLM_eq_iff]
  have ha_ne : (boostScalar ξ : ℂ) ≠ 0 := by exact_mod_cast boostScalar_ne_zero ξ
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  constructor
  · rintro ⟨h11, h12, h21, h22⟩
    have hcc' : c = c' := mul_right_cancel₀ ha_ne h22
    rw [← hcc'] at h11 h12 h21
    have hconj_ne : starRingEnd ℂ c ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc_ne
    have hUA := (smul_right_injective (H →L[ℂ] H) hc_ne h11).symm
    have hVinvU := smul_right_injective H hc_ne h12
    have hVinv := smul_right_injective H hconj_ne h21
    have hVξ : (V : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ := by
      have h1 := congrArg (V : H →L[ℂ] H) hVinvU
      have hmul : (V : H →L[ℂ] H) (((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
          ((U : H →L[ℂ] H) ξ)) = (U : H →L[ℂ] H) ξ := by
        change (((V * V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((U : H →L[ℂ] H) ξ)) = _
        rw [mul_inv_cancel, OneMemClass.coe_one, one_apply_eq_self]
      rw [hmul, map_neg] at h1
      exact neg_eq_iff_eq_neg.mp h1.symm
    exact ⟨hUA, hVξ, hVinv, (exp_mul_I_eq_exp_neg_mul_I_iff θ).mp hcc'⟩
  · rintro ⟨hUA, hVξ, hVinv, hθ⟩
    have hcc' : c = c' := (exp_mul_I_eq_exp_neg_mul_I_iff θ).mpr hθ
    have hVinvU : ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((U : H →L[ℂ] H) ξ) = -ξ := by
      have h1 := congrArg ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) hVξ
      have hmul : ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((V : H →L[ℂ] H) ξ) = ξ := by
        change (((V⁻¹ * V : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) = ξ
        rw [inv_mul_cancel, OneMemClass.coe_one, one_apply_eq_self]
      rw [hmul, map_neg] at h1
      exact (neg_eq_iff_eq_neg.mpr h1).symm
    rw [← hcc', ← hUA, hVinvU, hVinv]
    exact ⟨rfl, rfl, rfl, rfl⟩
/-- Conjugacy of `kreinCanonical θ U ξ` to its inverse by an arbitrary unitary element of
`kreinIsometryGroup H` holds if and only if there exists `V : unitary (H →L[ℂ] H)` conjugating
`U * boostPosOp ξ` to its adjoint with `V ξ = V⁻¹ ξ = -U ξ` and `θ = n * π` for some `n : ℤ`. -/
theorem exists_unitary_krein_conj_eq_inv_iff (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    (∃ W : kreinIsometryGroup H,
      kreinOp W ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ∧
      W⁻¹ * kreinCanonical θ U ξ * W = (kreinCanonical θ U ξ)⁻¹) ↔
      ∃ V : unitary (H →L[ℂ] H),
        star ((U : H →L[ℂ] H) * boostPosOp ξ) =
          ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
            ((U : H →L[ℂ] H) * boostPosOp ξ) * (V : H →L[ℂ] H) ∧
        (V : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
        ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
        ∃ n : ℤ, θ = n * Real.pi := by
  rw [← exists_kreinUnitaryLift_conj_eq_inv_iff]
  constructor
  · rintro ⟨W, hW_unit, hconj⟩
    obtain ⟨α, V, rfl⟩ := exists_phase_mul_unitaryLift_of_kreinOp_mem_unitary hW_unit
    have hcenter : kreinPhase (H := H) α ∈ Subgroup.center (kreinIsometryGroup H) :=
      mem_center_kreinIsometryGroup_iff_exists_kreinPhase.mpr ⟨α, rfl⟩
    have hcomm := (Subgroup.mem_center_iff.mp hcenter) (kreinCanonical θ U ξ)
    have hcancel :
        (kreinPhase α * kreinUnitaryLift V)⁻¹ * kreinCanonical θ U ξ *
            (kreinPhase α * kreinUnitaryLift V) =
          (kreinUnitaryLift V)⁻¹ * kreinCanonical θ U ξ * kreinUnitaryLift V := by
      calc
        (kreinPhase α * kreinUnitaryLift V)⁻¹ * kreinCanonical θ U ξ *
              (kreinPhase α * kreinUnitaryLift V)
            = (kreinUnitaryLift V)⁻¹ * ((kreinPhase α)⁻¹ *
                (kreinCanonical θ U ξ * kreinPhase α)) * kreinUnitaryLift V := by group
        _ = (kreinUnitaryLift V)⁻¹ * ((kreinPhase α)⁻¹ *
              (kreinPhase α * kreinCanonical θ U ξ)) * kreinUnitaryLift V := by rw [hcomm]
        _ = (kreinUnitaryLift V)⁻¹ * kreinCanonical θ U ξ * kreinUnitaryLift V := by group
    exact ⟨V, hcancel ▸ hconj⟩
  · exact fun ⟨V, hV⟩ ↦ ⟨kreinUnitaryLift V, kreinOp_kreinUnitaryLift_mem_unitary V, hV⟩
/-- If there exists `V : unitary (H →L[ℂ] H)` satisfying the block conjugacy conditions
`star (U * boostPosOp ξ) = V⁻¹ * (U * boostPosOp ξ) * V`, `V ξ = V⁻¹ ξ = -U ξ`, and `θ = n * π`,
then `kreinOp (kreinCanonical θ U ξ)` is unitarily equivalent on `WithLp 2 (H × ℂ)` to the
operator of `(kreinCanonical θ U ξ)⁻¹`. -/
theorem isUnitarilyEquiv_kreinOp_inv_of_exists_unitary {θ : ℝ} {U : unitary (H →L[ℂ] H)} {ξ : H}
    (h : ∃ V : unitary (H →L[ℂ] H),
      star ((U : H →L[ℂ] H) * boostPosOp ξ) =
        ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
          ((U : H →L[ℂ] H) * boostPosOp ξ) * (V : H →L[ℂ] H) ∧
      (V : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
      ((V⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ = -(U : H →L[ℂ] H) ξ ∧
      ∃ n : ℤ, θ = n * Real.pi) :
    (kreinOp (kreinCanonical θ U ξ)).IsUnitarilyEquiv (kreinOp (kreinCanonical θ U ξ)⁻¹) := by
  obtain ⟨V, hconj⟩ := (exists_kreinUnitaryLift_conj_eq_inv_iff θ U ξ).mpr h
  refine ContinuousLinearMap.IsUnitarilyEquiv.symm ?_
  rw [ContinuousLinearMap.isUnitarilyEquiv_iff_exists_mem_unitary]
  refine ⟨kreinOp (kreinUnitaryLift V), kreinOp_kreinUnitaryLift_mem_unitary V, ?_⟩
  have hstar : star (kreinOp (kreinUnitaryLift V)) = kreinOp (kreinUnitaryLift V)⁻¹ := by
    rw [kreinUnitaryLift_inv, kreinOp_kreinUnitaryLift, kreinOp_kreinUnitaryLift,
      star_kreinBlockCLM]
    simp [star_coe_unitary_eq_coe_inv]
  rw [hstar, ← kreinOp_mul, ← kreinOp_mul, hconj]
/-- Conjugating a pure hyperbolic boost `kreinBoost ξ` by `kreinUnitaryLift (-1)` yields its
inverse `(kreinBoost ξ)⁻¹`. -/
theorem kreinUnitaryLift_neg_one_conj_kreinBoost (ξ : H) :
    (kreinUnitaryLift (-1 : unitary (H →L[ℂ] H)))⁻¹ * kreinBoost ξ *
        kreinUnitaryLift (-1 : unitary (H →L[ℂ] H)) =
      (kreinBoost ξ)⁻¹ := by
  apply kreinOp_injective
  rw [kreinUnitaryLift_inv, inv_neg, inv_one, kreinOp_mul, kreinOp_mul, kreinOp_kreinUnitaryLift,
    kreinOp_kreinBoost, kreinBoost_inv, kreinOp_kreinBoost, boostPosOp_neg, boostScalar_neg]
  simp [Unitary.coe_neg, OneMemClass.coe_one]
/-- Every pure hyperbolic boost `kreinOp (kreinBoost ξ)` is unitarily equivalent on
`WithLp 2 (H × ℂ)` to `kreinOp (kreinBoost ξ)⁻¹`. -/
theorem isUnitarilyEquiv_kreinOp_kreinBoost_inv (ξ : H) :
    (kreinOp (kreinBoost ξ)).IsUnitarilyEquiv (kreinOp (kreinBoost ξ)⁻¹) := by
  rw [kreinBoost_def]
  refine isUnitarilyEquiv_kreinOp_inv_of_exists_unitary ⟨-1, ?_, ?_, ?_, 0, by simp⟩
  · simp [inv_neg, Unitary.coe_neg, OneMemClass.coe_one, star_boostPosOp]
  · simp [Unitary.coe_neg, OneMemClass.coe_one]
  · simp [inv_neg, Unitary.coe_neg, OneMemClass.coe_one]
end UnitaryConjInv

section CounterexampleL2
private def counterexampleDiagFun : ℕ → ℂ | 0 => -1 | n + 1 => if n % 2 = 0 then 1 else -1
private lemma norm_counterexampleDiagFun (n : ℕ) : ‖counterexampleDiagFun n‖ = 1 := by
  rcases n with _ | m <;> dsimp only [counterexampleDiagFun] <;> try split_ifs
  all_goals simp
private lemma star_counterexampleDiagFun (n : ℕ) :
    star (counterexampleDiagFun n) = counterexampleDiagFun n := by
  rcases n with _ | m <;> dsimp only [counterexampleDiagFun] <;> try split_ifs
  all_goals simp
private lemma counterexampleDiagFun_mul_self (n : ℕ) :
    counterexampleDiagFun n * counterexampleDiagFun n = 1 := by
  rcases n with _ | m <;> dsimp only [counterexampleDiagFun] <;> try split_ifs
  all_goals simp
private def counterexampleDiagSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨counterexampleDiagFun, memℓp_infty ⟨1, Set.forall_mem_range.2 fun n ↦
    (norm_counterexampleDiagFun n).le⟩⟩
private def counterexampleUnitaryL2 :
    unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨lp.diagonalCLM (p := 2) counterexampleDiagSeq, by
    have hstar : star counterexampleDiagSeq = counterexampleDiagSeq :=
      lp.ext (funext star_counterexampleDiagFun)
    have hsq : counterexampleDiagSeq * counterexampleDiagSeq = 1 :=
      lp.ext (funext counterexampleDiagFun_mul_self)
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, lp.adjoint_diagonalCLM, hstar]
    change lp.diagonalCLM (p := 2) counterexampleDiagSeq ∘L
        lp.diagonalCLM (p := 2) counterexampleDiagSeq = 1 ∧
      lp.diagonalCLM (p := 2) counterexampleDiagSeq ∘L
        lp.diagonalCLM (p := 2) counterexampleDiagSeq = 1
    rw [← lp.diagonalCLM_mul, hsq, lp.diagonalCLM_one]; exact ⟨rfl, rfl⟩⟩
private def swapTailNat : ℕ → ℕ | 0 => 0 | n + 1 => if n % 2 = 0 then n + 2 else n
private lemma swapTailNat_involutive (m : ℕ) : swapTailNat (swapTailNat m) = m := by
  rcases m with _ | n
  · rfl
  · by_cases hn : n % 2 = 0
    · have h1 : swapTailNat (n + 1) = (n + 1) + 1 := by simp [swapTailNat, hn]
      rw [h1]; simp [swapTailNat, show (n + 1) % 2 ≠ 0 by omega]
    · have h1 : swapTailNat (n + 1) = n := by simp [swapTailNat, hn]
      rw [h1]; rcases n with _ | k; · omega
      simp [swapTailNat, show k % 2 = 0 by omega]
private lemma swapTailNat_injective : Function.Injective swapTailNat :=
  Function.Involutive.injective swapTailNat_involutive
private lemma swapTailNat_eq_zero_iff {m : ℕ} : swapTailNat m = 0 ↔ m = 0 :=
  ⟨fun h ↦ (swapTailNat_involutive m).symm.trans (congrArg swapTailNat h), by rintro rfl; rfl⟩
private lemma counterexampleDiagFun_swapTailNat_succ (n : ℕ) :
    counterexampleDiagFun (swapTailNat (n + 1)) = -counterexampleDiagFun (n + 1) := by
  by_cases hn : n % 2 = 0
  · have h1 : swapTailNat (n + 1) = (n + 1) + 1 := by simp [swapTailNat, hn]
    rw [h1]; simp [counterexampleDiagFun, hn, show (n + 1) % 2 ≠ 0 by omega]
  · have h1 : swapTailNat (n + 1) = n := by simp [swapTailNat, hn]
    rw [h1]; rcases n with _ | k; · omega
    simp [counterexampleDiagFun, show k % 2 = 0 by omega, hn]
private def swapKreinSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ℕ → ℂ
  | 0 => z | n + 1 => x (swapTailNat (n + 1))
private lemma sum_swapKreinSeq_sq_le (x : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) (s : Finset ℕ) :
    ‖x 0‖ ^ (2 : ℝ≥0∞).toReal + ∑ m ∈ s, ‖swapKreinSeq x z m‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖x‖ ^ (2 : ℝ≥0∞).toReal + ‖z‖ ^ (2 : ℝ≥0∞).toReal := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have herase_le :
      ∑ m ∈ s, ‖swapKreinSeq x z m‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖z‖ ^ (2 : ℝ≥0∞).toReal + ∑ m ∈ s.erase 0, ‖swapKreinSeq x z m‖ ^ (2 : ℝ≥0∞).toReal := by
    by_cases h0 : 0 ∈ s
    · rw [← Finset.add_sum_erase s _ h0]; simp [swapKreinSeq]
    · rw [Finset.erase_eq_of_notMem h0]
      linarith [show (0 : ℝ) ≤ ‖z‖ ^ (2 : ℝ≥0∞).toReal by positivity]
  let emb : ℕ ↪ ℕ := ⟨swapTailNat, swapTailNat_injective⟩
  have herase_eq :
      ∑ m ∈ s.erase 0, ‖swapKreinSeq x z m‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ k ∈ (s.erase 0).map emb, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases m with _ | n
    · exact absurd rfl (Finset.ne_of_mem_erase hm)
    · rfl
  have h0_not : 0 ∉ (s.erase 0).map emb := by
    simp only [Finset.mem_map, Finset.mem_erase, emb, Function.Embedding.coeFn_mk, not_exists,
      not_and]
    rintro m ⟨hm0, -⟩ hswap; exact hm0 (swapTailNat_eq_zero_iff.mp hswap)
  have hinsert := (Finset.sum_insert (f := fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal) h0_not).symm
  have hx_bound := lp.sum_rpow_le_norm_rpow hp x (insert 0 ((s.erase 0).map emb))
  linarith
private def swapKreinLp (x : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨swapKreinSeq x z, memℓp_gen' (C := ‖x‖ ^ (2 : ℝ≥0∞).toReal + ‖z‖ ^ (2 : ℝ≥0∞).toReal)
    fun s ↦ by linarith [sum_swapKreinSeq_sq_le x z s,
      show (0 : ℝ) ≤ ‖x 0‖ ^ (2 : ℝ≥0∞).toReal by positivity]⟩
@[simp] private lemma swapKreinLp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) (m : ℕ) :
    swapKreinLp x z m = swapKreinSeq x z m := rfl
private def swapKreinAux (u : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ)) :
    WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ) :=
  WithLp.toLp 2 (swapKreinLp (WithLp.ofLp u).1 (WithLp.ofLp u).2, (WithLp.ofLp u).1 0)
private lemma swapKreinAux_involutive (u : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ)) :
    swapKreinAux (swapKreinAux u) = u := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ rfl
  ext m; rcases m with _ | n
  · rfl
  · change swapKreinSeq (WithLp.ofLp u).1 (WithLp.ofLp u).2 (swapTailNat (n + 1)) =
      (WithLp.ofLp u).1 (n + 1)
    rcases h : swapTailNat (n + 1) with _ | k
    · exact absurd (swapTailNat_eq_zero_iff.mp h) (Nat.succ_ne_zero n)
    · dsimp only [swapKreinSeq]
      have h2 := congrArg swapTailNat h
      rw [swapTailNat_involutive] at h2; rw [← h2]
private lemma norm_swapKreinAux_le (u : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ)) :
    ‖swapKreinAux u‖ ≤ ‖u‖ := by
  set x := (WithLp.ofLp u).1; set z := (WithLp.ofLp u).2
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx0_le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [lp.norm_apply_le_norm (p := 2) two_ne_zero x 0, norm_nonneg (x 0), norm_nonneg x]
  let B : ℝ := Real.sqrt (‖x‖ ^ 2 - ‖x 0‖ ^ 2 + ‖z‖ ^ 2)
  have hB_sq : B ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ 2 - ‖x 0‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [htoReal, Real.rpow_two]; exact Real.sq_sqrt (by linarith [sq_nonneg ‖z‖])
  have hlp_le : ‖swapKreinLp x z‖ ≤ B := by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (Real.sqrt_nonneg _) fun s ↦ ?_
    rw [hB_sq]
    have hsum := sum_swapKreinSeq_sq_le x z s
    simp only [htoReal, Real.rpow_two, swapKreinLp_apply] at hsum ⊢; linarith
  have hlp_sq : ‖swapKreinLp x z‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖x 0‖ ^ 2 + ‖z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hlp_le 2).trans_eq
      (Real.sq_sqrt (by linarith [sq_nonneg ‖z‖]))
  have hsq : ‖swapKreinAux u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖swapKreinLp x z‖ ^ 2 + ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2; linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg u)).2
private def swapKreinEquiv :
    WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ) ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ) where
  toFun := swapKreinAux
  invFun := swapKreinAux
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by ext m; rcases m <;> rfl) rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by ext m; rcases m <;> rfl) rfl
  left_inv := swapKreinAux_involutive
  right_inv := swapKreinAux_involutive
  norm_map' u := le_antisymm (norm_swapKreinAux_le u)
    (swapKreinAux_involutive u ▸ norm_swapKreinAux_le (swapKreinAux u))
@[simp] private lemma swapKreinEquiv_apply (u : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ)) :
    swapKreinEquiv u =
      WithLp.toLp 2 (swapKreinLp (WithLp.ofLp u).1 (WithLp.ofLp u).2, (WithLp.ofLp u).1 0) := rfl
private lemma not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro _
  have horth : Orthonormal ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) :=
    ⟨fun _ ↦ by simp, fun i j hij ↦ by
      dsimp only; rw [lp.inner_single_left]; simp [lp.single_apply, hij.symm]⟩
  have : Finite ℕ := horth.linearIndependent.finite; exact not_finite ℕ
/-- On the infinite-dimensional separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`, there exist a
unitary operator `U` and a nonzero vector `ξ` such that `T = kreinCanonical (π / 2) U ξ` has
`kreinOp T` unitarily equivalent on `WithLp 2 (H × ℂ)` to `kreinOp T⁻¹`, even though `π / 2` is
not an integer multiple of `π` and `T` is not conjugate to `T⁻¹` by any unitary element of
`kreinIsometryGroup H`. -/
theorem exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2 :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧ SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (U : unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (ξ : lp (fun _ : ℕ ↦ ℂ) 2),
      ξ ≠ 0 ∧ (∀ n : ℤ, (Real.pi / 2 : ℝ) ≠ n * Real.pi) ∧
      (kreinOp (kreinCanonical (Real.pi / 2) U ξ)).IsUnitarilyEquiv
        (kreinOp (kreinCanonical (Real.pi / 2) U ξ)⁻¹) ∧
      ¬ ∃ W : kreinIsometryGroup (lp (fun _ : ℕ ↦ ℂ) 2),
        kreinOp W ∈ unitary (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ) →L[ℂ]
          WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ)) ∧
        W⁻¹ * kreinCanonical (Real.pi / 2) U ξ * W = (kreinCanonical (Real.pi / 2) U ξ)⁻¹ := by
  let ξ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  let U := counterexampleUnitaryL2
  have hξ_norm : ‖ξ‖ = 1 := by simp [ξ]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
  have hpi_not_int : ∀ n : ℤ, (Real.pi / 2 : ℝ) ≠ n * Real.pi := fun n hn ↦ by
    have hmul : (1 : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by push_cast; linarith
    have hone : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
      simpa using mul_right_cancel₀ Real.pi_ne_zero hmul
    have := Int.cast_injective hone; omega
  refine ⟨not_finiteDimensional_l2_nat, lp.separableSpace ENNReal.ofNat_ne_top, U, ξ, hξ_ne,
    hpi_not_int, ?_, ?_⟩
  · have hexp_pos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I]; push_cast
      rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp_neg : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [neg_mul, Complex.exp_neg, hexp_pos, Complex.inv_I]
    have hUξ : (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ξ = -ξ := by
      ext m; rcases m with _ | k
      · simp [U, counterexampleUnitaryL2, counterexampleDiagSeq, counterexampleDiagFun, ξ]
      · simp [U, counterexampleUnitaryL2, ξ, lp.single_apply]
    have hstar_U : star (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      change star (lp.diagonalCLM (p := 2) counterexampleDiagSeq) = _
      rw [ContinuousLinearMap.star_eq_adjoint, lp.adjoint_diagonalCLM]
      exact congrArg (lp.diagonalCLM (p := 2)) (lp.ext (funext star_counterexampleDiagFun))
    have hstar_UA : star ((U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * boostPosOp ξ) =
        (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * boostPosOp ξ := by
      have hcomm := commute_unitary_boostPosOp (U := U) (ξ := ξ) (r := -1) (by simpa using hUξ)
      rw [star_mul, star_boostPosOp, hstar_U, hcomm.eq]
    have hU_apply (w : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
        ((U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) w) m =
          counterexampleDiagFun m * w m := by
      simp [U, counterexampleUnitaryL2, counterexampleDiagSeq]
    have hUA_zero (v : lp (fun _ : ℕ ↦ ℂ) 2) :
        ((U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (boostPosOp ξ v)) 0 =
          -(boostScalar ξ : ℂ) * v 0 := by
      have hv_decomp : v = v 0 • ξ + (v - v 0 • ξ) := by abel
      have horth : v - v 0 • ξ ∈ (Submodule.span ℂ {ξ})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hξ_norm]; dsimp only [ξ]; rw [lp.inner_single_left]; simp
      have hAv : boostPosOp ξ v = (v 0 * (boostScalar ξ : ℂ)) • ξ + (v - v 0 • ξ) := by
        conv_lhs => rw [hv_decomp]
        rw [map_add, map_smul, boostPosOp_apply_self, smul_smul,
          boostPosOp_apply_of_mem_orthogonal horth]
      rw [hU_apply, hAv]
      simp only [counterexampleDiagFun, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.coeFn_sub, Pi.sub_apply, ξ, lp.single_apply, Pi.single_eq_same]; ring
    have hUA_succ (v : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
        ((U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (boostPosOp ξ v)) (m + 1) =
          counterexampleDiagFun (m + 1) * v (m + 1) := by
      rw [hU_apply, boostPosOp_apply]
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ξ,
        lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero m), mul_zero, add_zero]
    refine (ContinuousLinearMap.isUnitarilyEquiv_iff _ _).mpr ⟨swapKreinEquiv, fun u ↦ ?_⟩
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical_inv, hexp_pos, hexp_neg, hstar_UA, hUξ,
      neg_neg, kreinBlockCLM_smul, kreinBlockCLM_smul, Complex.conj_I, map_neg, Complex.conj_I,
      neg_neg, kreinBlockCLM_apply, swapKreinEquiv_apply, swapKreinEquiv_apply, kreinBlockCLM_apply]
    set x := (WithLp.ofLp u).1; set z := (WithLp.ofLp u).2
    have hinner_x : inner ℂ (-(Complex.I • ξ)) x = Complex.I * x 0 := by
      rw [inner_neg_left, inner_smul_left, Complex.conj_I, neg_mul, neg_neg]
      dsimp only [ξ]; rw [lp.inner_single_left]; simp
    have hinner_swap : inner ℂ (Complex.I • ξ) (swapKreinLp x z) = -Complex.I * z := by
      rw [inner_smul_left, Complex.conj_I]
      dsimp only [ξ]; rw [lp.inner_single_left]; simp [swapKreinSeq]
    have hξ0 : ξ 0 = 1 := by simp [ξ]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · ext m; rcases m with _ | k
      · simp only [swapKreinLp_apply, swapKreinSeq, neg_apply, smul_apply, mul_apply_eq_comp,
          smul_neg, neg_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_neg, Pi.neg_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hy0 : swapKreinLp x z 0 = z := rfl
        rw [hinner_x, hUA_zero, hξ0, hy0]; ring
      · simp only [swapKreinLp_apply, swapKreinSeq, neg_apply, smul_apply, mul_apply_eq_comp,
          smul_neg, neg_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_neg, Pi.neg_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rcases hswap : swapTailNat (k + 1) with _ | j
        · exact absurd (swapTailNat_eq_zero_iff.mp hswap) (Nat.succ_ne_zero k)
        · rw [hUA_succ x j, hUA_succ (swapKreinLp x z) k]
          have hξ_j : ξ (j + 1) = 0 := by simp [ξ, lp.single_apply]
          have hξ_k : ξ (k + 1) = 0 := by simp [ξ, lp.single_apply]
          have hy_succ : swapKreinLp x z (k + 1) = x (j + 1) := by simp [swapKreinSeq, hswap]
          have hdiag := counterexampleDiagFun_swapTailNat_succ k
          rw [hswap] at hdiag
          rw [hξ_j, hξ_k, hy_succ, hdiag]; ring
    · simp only [smul_apply, mul_apply_eq_comp, smul_neg, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [hUA_zero x, hinner_swap, hξ0]; ring
  · rw [exists_unitary_krein_conj_eq_inv_iff]
    rintro ⟨_, -, -, -, n, hn⟩; exact hpi_not_int n hn
end CounterexampleL2

/-! ### Part 2: Continuum cardinalities of `H`, `B(H)`, `U(H)`, `G`, `G_s`, and `Aut(B)` -/

section KreinSelfAdjointSet
/-- The subset `G_s` of self-adjoint elements of `kreinIsometryGroup H`, consisting of all
`T : kreinIsometryGroup H` whose underlying bounded operator `kreinOp T` on `WithLp 2 (H × ℂ)` is
self-adjoint. -/
def kreinSelfAdjointSet (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set (kreinIsometryGroup H) :=
  {T | IsSelfAdjoint (kreinOp T)}
theorem kreinSelfAdjointSet_def (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    kreinSelfAdjointSet H = {T | IsSelfAdjoint (kreinOp T)} := by rfl
@[simp, grind =]
theorem mem_kreinSelfAdjointSet_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : kreinIsometryGroup H} :
    T ∈ kreinSelfAdjointSet H ↔ IsSelfAdjoint (kreinOp T) := by rfl
end KreinSelfAdjointSet

section CardinalHelpers
private lemma nontrivial_of_not_finiteDimensional {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hinf : ¬ FiniteDimensional ℂ H) : Nontrivial H := by
  by_contra hnot
  have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnot
  exact hinf inferInstance
private lemma cardinal_le_continuum_of_separableSpace (X : Type u) [MetricSpace X]
    [SeparableSpace X] : #X ≤ 𝔠 := by
  let B : Set (Set X) := countableBasis X
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis X
  have hB_card : #B ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr (countable_countableBasis X)
  let φ : X → Set B := fun x ↦ {U : B | x ∈ (U : Set X)}
  have hφ_inj : Injective φ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨U, hUB, hxU, hUy⟩ :=
      hB_basis.exists_subset_of_mem_open (mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
    have hyU : y ∈ U := by change (⟨U, hUB⟩ : B) ∈ φ y; rw [← hxy]; exact hxU
    exact mem_compl_singleton_iff.mp (hUy hyU) rfl
  calc
    #X ≤ #(Set B) := mk_le_of_injective hφ_inj
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left (by norm_num : (2 : Cardinal.{u}) ≠ 0) hB_card
    _ = 𝔠 := two_power_aleph0
private lemma cardinal_continuousLinearMap_le_continuum (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] : #(H →L[ℂ] H) ≤ 𝔠 := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense H
  let res : (H →L[ℂ] H) → (s → H) := fun T x ↦ T x.1
  have hres_inj : Injective res := fun T₁ T₂ h ↦ by
    ext x
    exact congrFun (Continuous.ext_on hsd T₁.continuous T₂.continuous
      fun y hy ↦ congrFun h ⟨y, hy⟩) x
  calc
    #(H →L[ℂ] H) ≤ #(s → H) := mk_le_of_injective hres_inj
    _ = #H ^ #s := (power_def H s).symm
    _ ≤ 𝔠 ^ #s := power_le_power_right (cardinal_le_continuum_of_separableSpace H)
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero (le_aleph0_iff_set_countable.mpr hsc)
    _ = 𝔠 := continuum_power_aleph0
private lemma exp_phase_injective_on_Ioo :
    Injective (fun θ : Ioo (0 : ℝ) (2 * Real.pi) ↦ Complex.exp ((θ.1 : ℂ) * Complex.I)) := by
  intro θ₁ θ₂ h; ext
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hI : ((θ₁.1 - θ₂.1 : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination hn
  have hreal := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn_lt : n < 1 := Int.cast_lt.mp <| by
    simpa using lt_of_mul_lt_mul_right
      (by linarith [θ₁.2.1, θ₁.2.2, θ₂.2.1, θ₂.2.2] : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi))
      h2pi_pos.le
  have hn_gt : -1 < n := Int.cast_lt.mp <| by
    simpa using lt_of_mul_lt_mul_right
      (by linarith [θ₁.2.1, θ₁.2.2, θ₂.2.1, θ₂.2.2] :
        (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi))
      h2pi_pos.le
  have hn0 : n = 0 := by omega
  subst hn0; simp only [Int.cast_zero, zero_mul] at hreal; linarith
end CardinalHelpers

section CardinalSeparablePreHilbert
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
  [Nontrivial H]
/-- Every nontrivial separable complex inner product space has cardinality
`Cardinal.continuum`. -/
theorem cardinal_hilbertSpace_eq_continuum : #H = Cardinal.continuum :=
  le_antisymm (cardinal_le_continuum_of_separableSpace H) (continuum_le_cardinal_of_module ℂ H)
/-- On any nontrivial separable complex inner product space `H`, the space `H →L[ℂ] H` of bounded
linear operators has cardinality `Cardinal.continuum`. -/
theorem cardinal_continuousLinearMap_eq_continuum : #(H →L[ℂ] H) = Cardinal.continuum :=
  le_antisymm (cardinal_continuousLinearMap_le_continuum H)
    (continuum_le_cardinal_of_module ℂ (H →L[ℂ] H))
end CardinalSeparablePreHilbert

section CardinalSeparableKrein
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]
/-- On any separable complex Hilbert space `H`, the Pontryagin isometry group
`kreinIsometryGroup H` has cardinality `Cardinal.continuum`. -/
theorem cardinal_kreinIsometryGroup_eq_continuum :
    #(kreinIsometryGroup H) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · let param : ULift.{u} ℝ × unitary (H →L[ℂ] H) × H → kreinIsometryGroup H :=
      fun p ↦ kreinCanonical p.1.down p.2.1 p.2.2
    have hsurj : Surjective param := fun T ↦ by
      obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
      exact ⟨(ULift.up θ, U, ξ), rfl⟩
    have hR : #(ULift.{u} ℝ) = 𝔠 := by simp [mk_uLift, mk_real]
    have hU_le : #(unitary (H →L[ℂ] H)) ≤ 𝔠 :=
      (mk_le_of_injective Subtype.val_injective).trans
        (cardinal_continuousLinearMap_le_continuum H)
    calc
      #(kreinIsometryGroup H) ≤ #(ULift.{u} ℝ × unitary (H →L[ℂ] H) × H) :=
        mk_le_of_surjective hsurj
      _ = #(ULift.{u} ℝ) * (#(unitary (H →L[ℂ] H)) * #H) := by
        rw [← Cardinal.mul_def, ← Cardinal.mul_def]
      _ ≤ 𝔠 * (𝔠 * 𝔠) := by
        rw [hR]
        exact mul_le_mul' le_rfl (mul_le_mul' hU_le (cardinal_le_continuum_of_separableSpace H))
      _ = 𝔠 := by simp
  · let f : Ioo (0 : ℝ) (2 * Real.pi) → kreinIsometryGroup H := fun θ ↦ kreinPhase θ.1
    have hf_inj : Injective f := fun θ₁ θ₂ h ↦ by
      have hop := congrArg (fun T ↦ (WithLp.ofLp (kreinOp T (WithLp.toLp 2 (0, 1)))).2) h
      simp only [f, kreinOp_kreinPhase, smul_apply, one_apply_eq_self, WithLp.ofLp_smul,
        Prod.smul_snd, smul_eq_mul, mul_one] at hop
      exact exp_phase_injective_on_Ioo hop
    simpa [mk_Ioo_real (by positivity : (0 : ℝ) < 2 * Real.pi)] using
      lift_mk_le_lift_mk_of_injective hf_inj
end CardinalSeparableKrein

section CardinalNontrivialSeparable
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] [Nontrivial H]
/-- On any nontrivial separable complex Hilbert space `H`, the unitary group `unitary (H →L[ℂ] H)`
has cardinality `Cardinal.continuum`. -/
theorem cardinal_unitary_eq_continuum : #(unitary (H →L[ℂ] H)) = Cardinal.continuum := by
  refine le_antisymm
    ((mk_le_of_injective Subtype.val_injective).trans
      (cardinal_continuousLinearMap_le_continuum H)) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hunit (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H) ∈
      unitary (H →L[ℂ] H) := by
    have h1 : -((θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by ring
    have h2 : (θ : ℂ) * Complex.I + -((θ : ℂ) * Complex.I) = 0 := by ring
    rw [Unitary.mem_iff, star_smul, star_one, RCLike.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, smul_mul_smul_comm, mul_one,
      ← Complex.exp_add, smul_mul_smul_comm, mul_one, ← Complex.exp_add, h1, h2,
      Complex.exp_zero, one_smul]
    exact ⟨rfl, rfl⟩
  let f : Ioo (0 : ℝ) (2 * Real.pi) → unitary (H →L[ℂ] H) :=
    fun θ ↦ ⟨Complex.exp ((θ.1 : ℂ) * Complex.I) • 1, hunit θ.1⟩
  have hf_inj : Injective f := fun θ₁ θ₂ h ↦ by
    have hv_eq := congrArg (fun U : unitary (H →L[ℂ] H) ↦ (U : H →L[ℂ] H) v) h
    simp only [f, smul_apply, one_apply_eq_self] at hv_eq
    exact exp_phase_injective_on_Ioo (smul_left_injective ℂ hv hv_eq)
  simpa [mk_Ioo_real (by positivity : (0 : ℝ) < 2 * Real.pi)] using
    lift_mk_le_lift_mk_of_injective hf_inj
/-- On any nontrivial separable complex Hilbert space `H`, the set `kreinSelfAdjointSet H` of
self-adjoint elements of `kreinIsometryGroup H` has cardinality `Cardinal.continuum`. -/
theorem cardinal_kreinSelfAdjointSet_eq_continuum :
    #(kreinSelfAdjointSet H) = Cardinal.continuum := by
  refine le_antisymm
    ((mk_le_of_injective Subtype.val_injective).trans
      cardinal_kreinIsometryGroup_eq_continuum.le) ?_
  let f : H → kreinSelfAdjointSet H :=
    fun ξ ↦ ⟨kreinBoost ξ, isSelfAdjoint_kreinOp_kreinBoost ξ⟩
  have hf_inj : Injective f := fun ξ₁ ξ₂ h ↦ by
    have hb : kreinBoost ξ₁ = kreinBoost ξ₂ := congrArg Subtype.val h
    rw [kreinBoost_def, kreinBoost_def, kreinCanonical_eq_iff] at hb; exact hb.2.2
  rw [← cardinal_hilbertSpace_eq_continuum (H := H)]
  exact mk_le_of_injective hf_inj
/-- Combined continuum-cardinality equalities `|U(H)| = 𝔠`, `|G| = 𝔠`, and `|G_s| = 𝔠` on any
nontrivial separable complex Hilbert space `H`. -/
theorem cardinal_unitary_krein_selfAdjoint_eq_continuum :
    #(unitary (H →L[ℂ] H)) = Cardinal.continuum ∧
      #(kreinIsometryGroup H) = Cardinal.continuum ∧
      #(kreinSelfAdjointSet H) = Cardinal.continuum :=
  ⟨cardinal_unitary_eq_continuum, cardinal_kreinIsometryGroup_eq_continuum,
    cardinal_kreinSelfAdjointSet_eq_continuum⟩
/-- On any nontrivial separable complex Hilbert space `H`, the biholomorphic automorphism group
`HilbertBallAut H` of the open unit ball has cardinality `Cardinal.continuum`. -/
theorem cardinal_hilbertBallAut_eq_continuum : #(HilbertBallAut H) = Cardinal.continuum :=
  le_antisymm
    ((mk_le_of_surjective (kreinToBallAut_surjective (H := H))).trans
      cardinal_kreinIsometryGroup_eq_continuum.le)
    (cardinal_unitary_eq_continuum (H := H) ▸
      mk_le_of_injective (hilbertBallUnitaryAut_injective (H := H)))
end CardinalNontrivialSeparable

section CardinalInfiniteDimSeparable
/-- Every infinite-dimensional separable complex inner product space has cardinality
`Cardinal.continuum`. -/
theorem cardinal_hilbertSpace_eq_continuum_of_not_finiteDimensional {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) : #H = Cardinal.continuum :=
  have := nontrivial_of_not_finiteDimensional hinf
  cardinal_hilbertSpace_eq_continuum
/-- Combined continuum-cardinality equalities `|U(H)| = 𝔠`, `|G| = 𝔠`, and `|G_s| = 𝔠` on any
infinite-dimensional separable complex Hilbert space `H`. -/
theorem cardinal_unitary_krein_selfAdjoint_eq_continuum_of_not_finiteDimensional {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    #(unitary (H →L[ℂ] H)) = Cardinal.continuum ∧
      #(kreinIsometryGroup H) = Cardinal.continuum ∧
      #(kreinSelfAdjointSet H) = Cardinal.continuum :=
  have := nontrivial_of_not_finiteDimensional hinf
  cardinal_unitary_krein_selfAdjoint_eq_continuum
/-- On any infinite-dimensional separable complex Hilbert space `H`, the biholomorphic
automorphism group `HilbertBallAut H` has cardinality `Cardinal.continuum`. -/
theorem cardinal_hilbertBallAut_eq_continuum_of_not_finiteDimensional {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) : #(HilbertBallAut H) = Cardinal.continuum :=
  have := nontrivial_of_not_finiteDimensional hinf
  cardinal_hilbertBallAut_eq_continuum
end CardinalInfiniteDimSeparable

/-! ### Part 3: Borel & compact cardinalities, Conway multiplicity, and `|𝒩_U| = 𝔠` -/

section NormalUnitaryClassDefs
/-- The set `𝒩` of all bounded normal linear operators on a complex Hilbert space `H`. -/
def normalOperatorSet (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set (H →L[ℂ] H) := {N | IsStarNormal N}
theorem normalOperatorSet_def (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : normalOperatorSet H = {N | IsStarNormal N} := by rfl
@[simp, grind =]
theorem mem_normalOperatorSet_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : H →L[ℂ] H} : N ∈ normalOperatorSet H ↔ IsStarNormal N := by rfl
/-- Every element of `normalOperatorSet H` carries a canonical `IsStarNormal` instance on its
coerced operator in `H →L[ℂ] H`. -/
instance instIsStarNormalCoeNormalOperatorSet {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : normalOperatorSet H) :
    IsStarNormal (N : H →L[ℂ] H) := N.2
/-- Equivalence relation of unitary equivalence (`ContinuousLinearMap.IsUnitarilyEquiv`) on
`normalOperatorSet H`. -/
def normalUnitarySetoid (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Setoid (normalOperatorSet H) where
  r N₁ N₂ := (N₁ : H →L[ℂ] H).IsUnitarilyEquiv (N₂ : H →L[ℂ] H)
  iseqv := ⟨fun N ↦ IsUnitarilyEquiv.refl (N : H →L[ℂ] H), fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans h₂⟩
@[simp, grind =]
theorem normalUnitarySetoid_rel_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N₁ N₂ : normalOperatorSet H} :
    (normalUnitarySetoid H).r N₁ N₂ ↔ (N₁ : H →L[ℂ] H).IsUnitarilyEquiv (N₂ : H →L[ℂ] H) := by rfl
/-- The quotient `𝒩_U` of bounded normal operators on `H` modulo unitary equivalence. -/
@[expose] def NormalUnitaryClass (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type u := Quotient (normalUnitarySetoid H)

section SpectrumAPI
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Two normal operators represent the same class in `NormalUnitaryClass H` if and only if they are
unitarily equivalent. -/
theorem NormalUnitaryClass.mk_eq_mk_iff {N₁ N₂ : normalOperatorSet H} :
    (Quotient.mk (normalUnitarySetoid H) N₁ : NormalUnitaryClass H) =
        Quotient.mk (normalUnitarySetoid H) N₂ ↔
      (N₁ : H →L[ℂ] H).IsUnitarilyEquiv (N₂ : H →L[ℂ] H) :=
  Quotient.eq.trans normalUnitarySetoid_rel_iff
/-- Well-defined complex spectrum of a unitary equivalence class of normal operators in
`NormalUnitaryClass H`. -/
def NormalUnitaryClass.spectrum (c : NormalUnitaryClass H) : Set ℂ :=
  Quotient.liftOn c (fun N : normalOperatorSet H ↦ _root_.spectrum ℂ (N : H →L[ℂ] H))
    fun _ _ h ↦ (normalUnitarySetoid_rel_iff.mp h).spectrum_eq
theorem NormalUnitaryClass.spectrum_def (c : NormalUnitaryClass H) :
    c.spectrum = Quotient.liftOn c
      (fun N : normalOperatorSet H ↦ _root_.spectrum ℂ (N : H →L[ℂ] H))
      fun _ _ h ↦ (normalUnitarySetoid_rel_iff.mp h).spectrum_eq := by rfl
@[simp, grind =]
theorem NormalUnitaryClass.spectrum_mk (N : normalOperatorSet H) :
    NormalUnitaryClass.spectrum (Quotient.mk (normalUnitarySetoid H) N) =
      _root_.spectrum ℂ (N : H →L[ℂ] H) := by rfl
/-- The spectrum of every normal unitary equivalence class `c : NormalUnitaryClass H` is compact
in `ℂ`. -/
theorem NormalUnitaryClass.isCompact_spectrum (c : NormalUnitaryClass H) :
    IsCompact c.spectrum := by
  obtain ⟨N, rfl⟩ := Quotient.exists_rep c; exact _root_.spectrum.isCompact (N : H →L[ℂ] H)
/-- On any nontrivial complex Hilbert space `H`, the spectrum of every `c : NormalUnitaryClass H`
is nonempty. -/
theorem NormalUnitaryClass.spectrum_nonempty [Nontrivial H] (c : NormalUnitaryClass H) :
    c.spectrum.Nonempty := by
  obtain ⟨N, rfl⟩ := Quotient.exists_rep c; exact _root_.spectrum.nonempty (N : H →L[ℂ] H)
end SpectrumAPI
end NormalUnitaryClassDefs

section PlanarBorelCompactCardinals
/-- The Borel σ-algebra `ℬ(ℂ) = {A : Set ℂ | MeasurableSet A}` of the complex plane has
cardinality `Cardinal.continuum`. -/
theorem cardinal_measurableSet_complex_eq_continuum :
    #{A : Set ℂ | MeasurableSet A} = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hmeas_eq : (inferInstance : MeasurableSpace ℂ) =
        MeasurableSpace.generateFrom (countableBasis ℂ) := by
      rw [BorelSpace.measurable_eq (α := ℂ), (isBasis_countableBasis ℂ).borel_eq_generateFrom]
    have hbasis_le : #(countableBasis ℂ) ≤ 𝔠 :=
      (le_aleph0_iff_set_countable.mpr (countable_countableBasis ℂ)).trans aleph0_le_continuum
    have hcard := MeasurableSpace.cardinal_measurableSet_le_continuum hbasis_le
    rwa [← hmeas_eq] at hcard
  · rw [← mk_complex]
    exact mk_le_of_injective (f := fun z : ℂ ↦ (⟨{z}, measurableSet_singleton z⟩ :
      {A : Set ℂ | MeasurableSet A})) fun _ _ h ↦
      singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
/-- The family `𝒦 = {K : Set ℂ | IsCompact K}` of compact subsets of `ℂ` has cardinality
`Cardinal.continuum`. -/
theorem cardinal_compactSet_complex_eq_continuum :
    #{K : Set ℂ | IsCompact K} = Cardinal.continuum :=
  le_antisymm
    (cardinal_measurableSet_complex_eq_continuum ▸
      mk_le_mk_of_subset fun _ hK ↦ hK.isClosed.measurableSet)
    (mk_complex ▸ mk_le_of_injective
      (f := fun z : ℂ ↦ (⟨{z}, isCompact_singleton⟩ : {K : Set ℂ | IsCompact K}))
      fun _ _ h ↦ singleton_eq_singleton_iff.mp (congrArg Subtype.val h))
/-- The family of nonempty compact subsets `{K : Set ℂ | K.Nonempty ∧ IsCompact K}` of `ℂ` has
cardinality `Cardinal.continuum`. -/
theorem cardinal_nonemptyCompactSet_complex_eq_continuum :
    #{K : Set ℂ | K.Nonempty ∧ IsCompact K} = Cardinal.continuum :=
  le_antisymm
    (cardinal_compactSet_complex_eq_continuum ▸ mk_le_mk_of_subset fun _ hK ↦ hK.2)
    (mk_complex ▸ mk_le_of_injective
      (f := fun z : ℂ ↦ (⟨{z}, singleton_nonempty z, isCompact_singleton⟩ :
        {K : Set ℂ | K.Nonempty ∧ IsCompact K}))
      fun _ _ h ↦ singleton_eq_singleton_iff.mp (congrArg Subtype.val h))
/-- The space `ℬ_s(ℂ) = (ℕ → {A : Set ℂ // MeasurableSet A})` of sequences of Borel subsets of
`ℂ` has cardinality `Cardinal.continuum`. -/
theorem cardinal_measurableSeq_complex_eq_continuum :
    #(ℕ → {A : Set ℂ // MeasurableSet A}) = Cardinal.continuum := by
  have hB : #{A : Set ℂ // MeasurableSet A} = 𝔠 := cardinal_measurableSet_complex_eq_continuum
  rw [← power_def, hB, mk_nat, continuum_power_aleph0]
/-- The compact-indexed Borel sequence family
`Σ K : {K : Set ℂ // IsCompact K}, (ℕ → {A : Set K // MeasurableSet A})` has cardinality
`Cardinal.continuum`. -/
theorem cardinal_sigma_compactSet_measurableSeq_complex_eq_continuum :
    #(Σ K : {K : Set ℂ // IsCompact K}, ℕ → {A : Set K // MeasurableSet A}) =
      Cardinal.continuum := by
  have hK_card : #{K : Set ℂ // IsCompact K} = 𝔠 := cardinal_compactSet_complex_eq_continuum
  refine le_antisymm ?_ ?_
  · let Φ : (Σ K : {K : Set ℂ // IsCompact K}, ℕ → {A : Set K // MeasurableSet A}) →
        {K : Set ℂ // IsCompact K} × (ℕ → {B : Set ℂ // MeasurableSet B}) :=
      fun p ↦ (p.1, fun n ↦ ⟨((↑) : p.1.1 → ℂ) '' (p.2 n).1,
        (MeasurableEmbedding.subtype_coe p.1.2.isClosed.measurableSet).measurableSet_image.mpr
          (p.2 n).2⟩)
    have hΦ_inj : Injective Φ := by
      rintro ⟨K₁, s₁⟩ ⟨K₂, s₂⟩ h
      have hK : K₁ = K₂ := (Prod.mk.inj h).1; subst hK
      congr 1; funext n; apply Subtype.ext
      exact Subtype.val_injective.image_injective
        (congrArg Subtype.val (congrFun (Prod.mk.inj h).2 n))
    calc
      #(Σ K : {K : Set ℂ // IsCompact K}, ℕ → {A : Set K // MeasurableSet A})
          ≤ #({K : Set ℂ // IsCompact K} × (ℕ → {B : Set ℂ // MeasurableSet B})) :=
        mk_le_of_injective hΦ_inj
      _ = #{K : Set ℂ // IsCompact K} * #(ℕ → {B : Set ℂ // MeasurableSet B}) :=
        (Cardinal.mul_def _ _).symm
      _ = 𝔠 * 𝔠 := by rw [hK_card, cardinal_measurableSeq_complex_eq_continuum]
      _ = 𝔠 := continuum_mul_self
  · rw [← hK_card]
    exact mk_le_of_injective
      (f := fun K : {K : Set ℂ // IsCompact K} ↦
        (⟨K, fun _ ↦ ⟨∅, MeasurableSet.empty⟩⟩ :
          Σ K : {K : Set ℂ // IsCompact K}, ℕ → {A : Set K // MeasurableSet A}))
      fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1
end PlanarBorelCompactCardinals

section ConwayOnNormalUnitaryClass
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Conway's spectral multiplicity decomposition on `NormalUnitaryClass H`: on a separable complex
Hilbert space `H`, every class `c : NormalUnitaryClass H` admits a normal representative `N`, a
finite scalar-valued spectral measure `μ` on `spectrum ℂ N`, and an antitone Borel sequence
`Δ : ℕ → Set (spectrum ℂ N)` with `Δ 0 = Set.univ` such that `N` is unitarily equivalent to the
`ℓ²` direct sum of `N.spectralMul (μ.restrict (Δ n))`. -/
theorem NormalUnitaryClass.exists_antitone_borel_directSum_spectralMul
    [SeparableSpace H] (c : NormalUnitaryClass H) :
    ∃ (N : normalOperatorSet H) (μ : Measure (_root_.spectrum ℂ (N : H →L[ℂ] H))),
      Quotient.mk (normalUnitarySetoid H) N = c ∧ IsFiniteMeasure μ ∧
      (N : H →L[ℂ] H).IsScalarSpectralMeasure μ ∧
      ∃ Δ : ℕ → Set (_root_.spectrum ℂ (N : H →L[ℂ] H)),
        Δ 0 = Set.univ ∧ Antitone Δ ∧ (∀ n, MeasurableSet (Δ n)) ∧
        (N : H →L[ℂ] H).IsUnitarilyEquiv
          (lp.mapCLM 2 (fun n ↦ (N : H →L[ℂ] H).spectralMul (μ.restrict (Δ n)))
            (norm_nonneg (N : H →L[ℂ] H))
            (fun _ ↦ (N : H →L[ℂ] H).norm_spectralMul_le _)) := by
  obtain ⟨N, rfl⟩ := Quotient.exists_rep c
  obtain ⟨μ, hfin, hμ⟩ := (N : H →L[ℂ] H).exists_isScalarSpectralMeasure
  exact ⟨N, μ, rfl, hfin, hμ,
    ContinuousLinearMap.exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul
      (N : H →L[ℂ] H) μ hμ⟩
/-- Planar Borel-subset form of Conway's spectral multiplicity decomposition on
`NormalUnitaryClass H`: every class `c : NormalUnitaryClass H` on a separable Hilbert space `H`
admits a representative `N`, a finite scalar-valued spectral measure `μ`, and an antitone sequence
`Δ' : ℕ → Set ℂ` of Borel subsets of `c.spectrum` with `Δ' 0 = c.spectrum` such that `N` is
unitarily equivalent to `⨁_n N.spectralMul (μ.restrict ((↑) ⁻¹' Δ' n))`. -/
theorem NormalUnitaryClass.exists_antitone_borel_subset_spectrum
    [SeparableSpace H] (c : NormalUnitaryClass H) :
    ∃ (N : normalOperatorSet H) (μ : Measure (_root_.spectrum ℂ (N : H →L[ℂ] H))),
      Quotient.mk (normalUnitarySetoid H) N = c ∧ IsFiniteMeasure μ ∧
      (N : H →L[ℂ] H).IsScalarSpectralMeasure μ ∧
      ∃ Δ' : ℕ → Set ℂ,
        Δ' 0 = c.spectrum ∧ (∀ n, Δ' n ⊆ c.spectrum) ∧ Antitone Δ' ∧ (∀ n, MeasurableSet (Δ' n)) ∧
        (N : H →L[ℂ] H).IsUnitarilyEquiv
          (lp.mapCLM 2
            (fun n ↦ (N : H →L[ℂ] H).spectralMul
              (μ.restrict (((↑) : _root_.spectrum ℂ (N : H →L[ℂ] H) → ℂ) ⁻¹' Δ' n)))
            (norm_nonneg (N : H →L[ℂ] H))
            (fun _ ↦ (N : H →L[ℂ] H).norm_spectralMul_le _)) := by
  obtain ⟨N, rfl⟩ := Quotient.exists_rep c
  obtain ⟨μ, hfin, hμ⟩ := (N : H →L[ℂ] H).exists_isScalarSpectralMeasure
  obtain ⟨Δ', hΔ'0, hΔ'_anti, hΔ'_meas, hN⟩ :=
    ContinuousLinearMap.exists_antitone_borel_subset_spectrum_isUnitarilyEquiv (N : H →L[ℂ] H) μ hμ
  have hspec : NormalUnitaryClass.spectrum (Quotient.mk (normalUnitarySetoid H) N) = Δ' 0 :=
    (NormalUnitaryClass.spectrum_mk N).trans hΔ'0.symm
  refine ⟨N, μ, rfl, hfin, hμ, Δ', hspec.symm, fun n ↦ ?_, hΔ'_anti, hΔ'_meas, hN⟩
  rw [hspec]; exact hΔ'_anti (Nat.zero_le n)
end ConwayOnNormalUnitaryClass

section SpectrumSurjectivityAndCardinals
private lemma nontrivial_of_not_finiteDimensional_clm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hinf : ¬ FiniteDimensional ℂ H) : Nontrivial H := by
  by_contra hnot
  have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnot
  exact hinf inferInstance
private lemma isStarNormal_smul_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℂ) : IsStarNormal (z • (1 : H →L[ℂ] H)) :=
  ⟨by rw [commute_iff_eq, star_smul, star_one, smul_mul_smul_comm, mul_one, smul_mul_smul_comm,
    mul_one, mul_comm]⟩
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- On an infinite-dimensional complex Hilbert space `H`, every `c : NormalUnitaryClass H` has
nonempty spectrum. -/
theorem NormalUnitaryClass.spectrum_nonempty_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℂ H) (c : NormalUnitaryClass H) : c.spectrum.Nonempty :=
  have := nontrivial_of_not_finiteDimensional_clm hinf
  c.spectrum_nonempty
/-- On any infinite-dimensional complex Hilbert space `H`, every nonempty compact subset `K ⊆ ℂ`
is the spectrum of some normal unitary equivalence class `c : NormalUnitaryClass H`. -/
theorem exists_normalUnitaryClass_spectrum_eq (hinf : ¬ FiniteDimensional ℂ H) {K : Set ℂ}
    (hne : K.Nonempty) (hK : IsCompact K) : ∃ c : NormalUnitaryClass H, c.spectrum = K := by
  obtain ⟨N, hN, hspec⟩ := exists_isStarNormal_spectrum_eq_of_isCompact hinf hne hK
  exact ⟨Quotient.mk (normalUnitarySetoid H) ⟨N, hN⟩, hspec⟩
/-- On any infinite-dimensional complex Hilbert space `H`, the bundled spectrum map from
`NormalUnitaryClass H` to `{K : Set ℂ // K.Nonempty ∧ IsCompact K}` is surjective. -/
theorem surjective_normalUnitaryClass_spectrum (hinf : ¬ FiniteDimensional ℂ H) :
    Surjective (fun c : NormalUnitaryClass H ↦
      (⟨c.spectrum, c.spectrum_nonempty_of_not_finiteDimensional hinf, c.isCompact_spectrum⟩ :
        {K : Set ℂ // K.Nonempty ∧ IsCompact K})) := fun ⟨K, hne, hK⟩ ↦ by
  obtain ⟨c, hc⟩ := exists_normalUnitaryClass_spectrum_eq hinf hne hK
  exact ⟨c, Subtype.ext hc⟩
/-- The cardinality of `NormalUnitaryClass H` is at most `#(normalOperatorSet H)`. -/
theorem cardinal_normalUnitaryClass_le_normalOperatorSet :
    #(NormalUnitaryClass H) ≤ #(normalOperatorSet H) := mk_quotient_le
end SpectrumSurjectivityAndCardinals

section NormalCardinalsSeparable
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]
private lemma cardinal_normalOperatorSet_le_continuum : #(normalOperatorSet H) ≤ 𝔠 := by
  refine (mk_le_of_injective Subtype.val_injective).trans ?_
  by_cases hH : Nontrivial H
  · exact (cardinal_continuousLinearMap_eq_continuum (H := H)).le
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have : Subsingleton (H →L[ℂ] H) := ⟨fun T S ↦ by ext x; exact Subsingleton.elim _ _⟩
    have : Unique (H →L[ℂ] H) := uniqueOfSubsingleton 0
    rw [mk_eq_one]; simpa using (nat_lt_continuum 1).le
/-- On any nontrivial separable complex Hilbert space `H`, the set `normalOperatorSet H` (`𝒩`) of
all bounded normal operators has cardinality `Cardinal.continuum`. -/
theorem cardinal_normalOperatorSet_eq_continuum [Nontrivial H] :
    #(normalOperatorSet H) = Cardinal.continuum := by
  refine le_antisymm cardinal_normalOperatorSet_le_continuum ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : ℂ → normalOperatorSet H := fun z ↦ ⟨z • 1, isStarNormal_smul_one z⟩
  have hf_inj : Injective f := fun z₁ z₂ h ↦ by
    have hv_eq := congrArg (fun N : normalOperatorSet H ↦ (N : H →L[ℂ] H) v) h
    simp only [f, smul_apply, one_apply_eq_self] at hv_eq
    exact smul_left_injective ℂ hv hv_eq
  simpa [mk_complex] using lift_mk_le_lift_mk_of_injective hf_inj
/-- On any infinite-dimensional separable complex Hilbert space `H`, the set `normalOperatorSet H`
(`𝒩`) has cardinality `Cardinal.continuum`. -/
theorem cardinal_normalOperatorSet_eq_continuum_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℂ H) : #(normalOperatorSet H) = Cardinal.continuum :=
  have := nontrivial_of_not_finiteDimensional_clm hinf
  cardinal_normalOperatorSet_eq_continuum
/-- On any infinite-dimensional separable complex Hilbert space `H`, the set `NormalUnitaryClass H`
(`𝒩_U`) of unitary equivalence classes of normal operators has cardinality `Cardinal.continuum`. -/
theorem cardinal_normalUnitaryClass_eq_continuum_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℂ H) : #(NormalUnitaryClass H) = Cardinal.continuum := by
  refine le_antisymm
    (cardinal_normalUnitaryClass_le_normalOperatorSet.trans
      cardinal_normalOperatorSet_le_continuum) ?_
  have hK : #{K : Set ℂ // K.Nonempty ∧ IsCompact K} = 𝔠 :=
    cardinal_nonemptyCompactSet_complex_eq_continuum
  simpa [hK] using lift_mk_le_lift_mk_of_surjective (surjective_normalUnitaryClass_spectrum hinf)
/-- On any nontrivial separable complex Hilbert space `H`, the set `NormalUnitaryClass H` (`𝒩_U`)
of unitary equivalence classes of normal operators has cardinality `Cardinal.continuum`. -/
theorem cardinal_normalUnitaryClass_eq_continuum [Nontrivial H] :
    #(NormalUnitaryClass H) = Cardinal.continuum := by
  refine le_antisymm
    (cardinal_normalUnitaryClass_le_normalOperatorSet.trans
      cardinal_normalOperatorSet_le_continuum) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : ℂ → NormalUnitaryClass H :=
    fun z ↦ Quotient.mk (normalUnitarySetoid H) ⟨z • 1, isStarNormal_smul_one z⟩
  have hf_inj : Injective f := fun z₁ z₂ h ↦ by
    have hrel : (z₁ • (1 : H →L[ℂ] H)).IsUnitarilyEquiv (z₂ • (1 : H →L[ℂ] H)) :=
      (NormalUnitaryClass.mk_eq_mk_iff
        (N₁ := ⟨z₁ • 1, isStarNormal_smul_one z₁⟩)
        (N₂ := ⟨z₂ • 1, isStarNormal_smul_one z₂⟩)).mp h
    obtain ⟨U, hU⟩ := (isUnitarilyEquiv_iff _ _).mp hrel
    have hUv_ne : U v ≠ 0 := fun h0 ↦ hv (U.injective (h0.trans (map_zero U).symm))
    have hv_eq := hU v
    simp only [smul_apply, one_apply_eq_self, map_smul] at hv_eq
    exact smul_left_injective ℂ hUv_ne hv_eq
  simpa [mk_complex] using lift_mk_le_lift_mk_of_injective hf_inj
/-- For any separable complex Hilbert space `H`, the set
`NormalUnitaryClass (WithLp 2 (H × ℂ))` of unitary equivalence classes of normal operators on
`H ⊕ ℂ` has cardinality `Cardinal.continuum`. -/
theorem cardinal_normalUnitaryClass_kreinSpace_eq_continuum :
    #(NormalUnitaryClass (WithLp 2 (H × ℂ))) = Cardinal.continuum := by
  have : SeparableSpace (WithLp 2 (H × ℂ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.continuous
  have : Nontrivial (WithLp 2 (H × ℂ)) :=
    ⟨WithLp.toLp 2 (0, (1 : ℂ)), WithLp.toLp 2 (0, (0 : ℂ)), fun h ↦
      one_ne_zero (congrArg (fun u ↦ (WithLp.ofLp u).2) h)⟩
  exact cardinal_normalUnitaryClass_eq_continuum
end NormalCardinalsSeparable

end Papers.arxiv_2108_05703

end
