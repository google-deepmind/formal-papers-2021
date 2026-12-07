module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuebin Zheng, Bingxin Zhou, Junbin Gao, Yu
   Guang Wang, Pietro Lio, Ming Li, Guido Montufar, "How Framelets Enhance Graph Neural
   Networks", arXiv:2102.06986 (v3), https://arxiv.org/abs/2102.06986. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_06986.Defs

import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Continuous

/-!
# Equivalence Conditions for Tightness of Undecimated Graph Framelet Systems

Formalizes Appendix B (`camera_ready.tex:557-680`), centered on **Theorem 1 (Equivalence of
Framelet Tightness)** (``), of Zheng, Zhou, Gao, Wang, Liò, Li, and Montúfar,
*How Framelets Enhance Graph Neural Networks* (`arXiv:2102.06986v3`).

## Main declarations

* `UFSTightAllScales`, `UFSTightEnergyAllScales`, `UFSScaleReconstruct`, `UFSScaleEnergy`,
  `UFSSymbolPartition`, `activeEigenSet`, `activeEigenSupport`, `UFSFilterBankPartition`:
  Conditions (i)–(v) of Theorem 1 and active eigenvalue support `σ_α^{(j)}`.
* `graphInner_lowPassFramelet`, `graphInner_highPassFramelet`, `graphFourierCoeff_lowPassProj`,
  `graphFourierCoeff_highPassProj`, `selfAdjoint_eq_iff_forall_re_inner_eq`,
  `lowPassProj_succ_eq_add_sum_Icc`, `refinement_symbol_norm_sq_eq`: intermediate proof lemmas.
* `ufs_tightness_symbol_tfae`, `ufs_tightness_l1_tfae`,
  `ufsTightAllScales_of_global_partition_of_unity`: Theorem 1 and partition-of-unity corollary.

## Source correspondence & errata

* `camera_ready.tex:559-680` (``, ``, ``,
  ``, ``, ``, ``).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2102_06986

open MeasureTheory Finset
open scoped FourierTransform InnerProductSpace BigOperators ComplexConjugate

/-! ### 1. Five Tightness Conditions of Theorem 1 -/

section GraphTightnessDefs

variable {V ι : Type*} [Fintype V] [Fintype ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
  {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J : ℕ)

/-- Condition (i) of Theorem 1 (``): `UFS_{J₁}^J` is Parseval for all `J₁ ∈ [1, J]`.
-/
def UFSTightAllScales : Prop :=
  ∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ),
    FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ (J : ℤ))

theorem ufsTightAllScales_def : UFSTightAllScales u lam αHat βHat J =
    (∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ),
      FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ (J : ℤ))) := by rfl

/-- Explicit energy-conservation formulation (``) of Condition (i) in Theorem 1. -/
def UFSTightEnergyAllScales : Prop :=
  ∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ), ∀ f : EuclideanSpace ℂ V,
    ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat J₁ p)‖ ^ 2) +
      ∑ j ∈ Finset.Icc J₁ (J : ℤ), ∑ r : Fin n, ∑ p : V,
        ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2

theorem ufsTightEnergyAllScales_def : UFSTightEnergyAllScales u lam αHat βHat J =
    (∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ), ∀ f : EuclideanSpace ℂ V,
      ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat J₁ p)‖ ^ 2) +
        ∑ j ∈ Finset.Icc J₁ (J : ℤ), ∑ r : Fin n, ∑ p : V,
          ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2) := by rfl

/-- Condition (ii) of Theorem 1 (`` and ``). -/
def UFSScaleReconstruct : Prop :=
  (∀ f : EuclideanSpace ℂ V,
    f = lowPassProj u lam αHat (J : ℤ) f + ∑ r : Fin n, highPassProj u lam βHat r (J : ℤ) f) ∧
    ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
      lowPassProj u lam αHat (j + 1) f =
        lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f

theorem ufsScaleReconstruct_def : UFSScaleReconstruct u lam αHat βHat J =
    ((∀ f : EuclideanSpace ℂ V,
      f = lowPassProj u lam αHat (J : ℤ) f + ∑ r : Fin n, highPassProj u lam βHat r (J : ℤ) f) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
        lowPassProj u lam αHat (j + 1) f =
          lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f) := by rfl

/-- Condition (iii) of Theorem 1 (`` and ``). -/
def UFSScaleEnergy : Prop :=
  (∀ f : EuclideanSpace ℂ V,
    ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (J : ℤ) p)‖ ^ 2) +
      ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r (J : ℤ) p)‖ ^ 2) ∧
    ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
      (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (j + 1) p)‖ ^ 2) =
        (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat j p)‖ ^ 2) +
          ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2

theorem ufsScaleEnergy_def : UFSScaleEnergy u lam αHat βHat J =
    ((∀ f : EuclideanSpace ℂ V,
      ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (J : ℤ) p)‖ ^ 2) +
        ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r (J : ℤ) p)‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
        (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (j + 1) p)‖ ^ 2) =
          (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat j p)‖ ^ 2) +
            ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2) := by rfl

end GraphTightnessDefs

section GraphTightnessIffs

variable {V ι : Type*} [Fintype V] [Fintype ι]
  {u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)} {lam : ι → ℝ}
  {n : ℕ} {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ} {J : ℕ}

theorem ufsTightAllScales_iff : UFSTightAllScales u lam αHat βHat J ↔
    ∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ),
      FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ (J : ℤ)) := by rfl

theorem ufsTightEnergyAllScales_iff : UFSTightEnergyAllScales u lam αHat βHat J ↔
    ∀ J₁ ∈ Finset.Icc (1 : ℤ) (J : ℤ), ∀ f : EuclideanSpace ℂ V,
      ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat J₁ p)‖ ^ 2) +
        ∑ j ∈ Finset.Icc J₁ (J : ℤ), ∑ r : Fin n, ∑ p : V,
          ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2 := by rfl

/-- `UFSTightAllScales` is equivalent to `UFSTightEnergyAllScales` (``). -/
@[simp]
theorem ufsTightAllScales_iff_energy :
    UFSTightAllScales u lam αHat βHat J ↔ UFSTightEnergyAllScales u lam αHat βHat J := by
  rw [ufsTightAllScales_iff, ufsTightEnergyAllScales_iff]
  refine forall₂_congr fun J₁ _ ↦ ?_; rw [FiniteFrame.isParseval_iff]
  exact forall_congr' fun f ↦ by rw [sum_undecimatedFrameletSystem_norm_sq, eq_comm]

theorem ufsScaleReconstruct_iff : UFSScaleReconstruct u lam αHat βHat J ↔
    (∀ f : EuclideanSpace ℂ V,
      f = lowPassProj u lam αHat (J : ℤ) f + ∑ r : Fin n, highPassProj u lam βHat r (J : ℤ) f) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
        lowPassProj u lam αHat (j + 1) f =
          lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f := by rfl

theorem ufsScaleEnergy_iff : UFSScaleEnergy u lam αHat βHat J ↔
    (∀ f : EuclideanSpace ℂ V,
      ‖f‖ ^ 2 = (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (J : ℤ) p)‖ ^ 2) +
        ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r (J : ℤ) p)‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ f : EuclideanSpace ℂ V,
        (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat (j + 1) p)‖ ^ 2) =
          (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat j p)‖ ^ 2) +
            ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2 := by rfl

end GraphTightnessIffs

section SymbolTightnessPredicates

variable {ι : Type*}

/-- Condition (iv) of Theorem 1 (``, ``).
-/
def UFSSymbolPartition (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (J : ℕ) : Prop :=
  (∀ ℓ : ι, 1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
    ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
    ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ ℓ : ι,
      ‖αHat (lam ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 =
        ‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 + ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2

theorem ufsSymbolPartition_def (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (J : ℕ) : UFSSymbolPartition lam αHat βHat J = ((∀ ℓ : ι,
      1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
        ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ ℓ : ι,
        ‖αHat (lam ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 = ‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 +
          ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2) := by rfl

theorem ufsSymbolPartition_iff {lam : ι → ℝ} {n : ℕ} {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ}
    {J : ℕ} : UFSSymbolPartition lam αHat βHat J ↔ (∀ ℓ : ι,
      1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
        ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) ((J : ℤ) - 1), ∀ ℓ : ι,
        ‖αHat (lam ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 = ‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 +
          ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 := by rfl

/-- Active eigenvalue index set `σ_α^{(j)} := {ℓ | αHat (lam ℓ / 2^j) ≠ 0}`
(`camera_ready.tex:609`). -/
def activeEigenSet (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) : Set ι :=
  {ℓ : ι | αHat (lam ℓ / (2 : ℝ) ^ j) ≠ 0}

theorem activeEigenSet_def (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) :
    activeEigenSet lam αHat j = {ℓ : ι | αHat (lam ℓ / (2 : ℝ) ^ j) ≠ 0} := by rfl

@[simp]
theorem mem_activeEigenSet_iff {lam : ι → ℝ} {αHat : ℝ → ℂ} {j : ℤ} {ℓ : ι} :
    ℓ ∈ activeEigenSet lam αHat j ↔ αHat (lam ℓ / (2 : ℝ) ^ j) ≠ 0 := by rfl

/-- Finite active eigenvalue support `σ_α^{(j)}` as a `Finset ι` when `ι` is finite. -/
noncomputable def activeEigenSupport [Fintype ι] (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) :
    Finset ι := by classical exact Finset.univ.filter fun ℓ ↦ αHat (lam ℓ / (2 : ℝ) ^ j) ≠ 0

@[simp]
theorem mem_activeEigenSupport_iff [Fintype ι] {lam : ι → ℝ} {αHat : ℝ → ℂ} {j : ℤ} {ℓ : ι} :
    ℓ ∈ activeEigenSupport lam αHat j ↔ ℓ ∈ activeEigenSet lam αHat j := by
  classical simp [activeEigenSupport]

/-- Condition (v) of Theorem 1 (``). -/
def UFSFilterBankPartition (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (J : ℕ) : Prop :=
  (∀ ℓ : ι, 1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
    ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
    ∀ j ∈ Finset.Icc (2 : ℤ) (J : ℤ), ∀ ℓ ∈ activeEigenSet lam αHat j,
      ‖aHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 + ∑ r : Fin n, ‖bHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 = 1

theorem ufsFilterBankPartition_def (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (J : ℕ) :
    UFSFilterBankPartition lam αHat βHat aHat bHat J = ((∀ ℓ : ι,
      1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
        ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (2 : ℤ) (J : ℤ), ∀ ℓ ∈ activeEigenSet lam αHat j,
        ‖aHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 +
          ∑ r : Fin n, ‖bHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 = 1) := by rfl

theorem ufsFilterBankPartition_iff {lam : ι → ℝ} {n : ℕ} {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ}
    {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ} {J : ℕ} :
    UFSFilterBankPartition lam αHat βHat aHat bHat J ↔ (∀ ℓ : ι,
      1 = ‖αHat (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2 +
        ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ (J : ℤ))‖ ^ 2) ∧
      ∀ j ∈ Finset.Icc (2 : ℤ) (J : ℤ), ∀ ℓ ∈ activeEigenSet lam αHat j,
        ‖aHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 +
          ∑ r : Fin n, ‖bHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 = 1 := by rfl

end SymbolTightnessPredicates

/-! ### 2. Spectral Coefficients, Complex Polarization, Telescoping, and Refinement Identity -/

section IntermediateLemmas

variable {V ι : Type*} [Fintype V] [Fintype ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)

private lemma highPassFramelet_eq_lowPassFramelet {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n)
    (j : ℤ) (p : V) : highPassFramelet u lam βHat r j p = lowPassFramelet u lam (βHat r) j p := by
  ext v; simp

private lemma highPassProj_eq_lowPassProj {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) :
    highPassProj u lam βHat r j f = lowPassProj u lam (βHat r) j f := by
  simp_rw [highPassProj_def, lowPassProj_def, highPassFramelet_eq_lowPassFramelet]

private lemma sum_vertex_mul_conj_basis [DecidableEq ι] (ℓ ℓ' : ι) :
    (∑ p : V, u ℓ p * conj (u ℓ' p)) = if ℓ' = ℓ then 1 else 0 := by
  have hinner : (∑ p : V, u ℓ p * conj (u ℓ' p)) = ⟪u ℓ', u ℓ⟫_ℂ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun p _ ↦ by simp [RCLike.inner_apply]
  rw [hinner, orthonormal_iff_ite.mp u.orthonormal]

/-- Spectral expansion of `⟨f, φ_{j, p}⟩` (`camera_ready.tex:649`). -/
theorem graphInner_lowPassFramelet (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) (p : V) :
    graphInner f (lowPassFramelet u lam αHat j p) =
      ∑ ℓ : ι, conj (αHat (lam ℓ / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ * u ℓ p := by
  rw [graphInner_eq_inner, lowPassFramelet_eq_sum_smul, sum_inner]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [inner_smul_left, ← graphFourierCoeff_eq_inner]
  change conj (αHat (lam ℓ / (2 : ℝ) ^ j) * conj ((u ℓ).ofLp p)) * graphFourierCoeff u f ℓ =
    conj (αHat (lam ℓ / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ * (u ℓ).ofLp p
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- Spectral expansion of `⟨f, ψ_{j, p}^r⟩` (`camera_ready.tex:650`). -/
theorem graphInner_highPassFramelet {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) (p : V) :
    graphInner f (highPassFramelet u lam βHat r j p) =
      ∑ ℓ : ι, conj (βHat r (lam ℓ / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ * u ℓ p := by
  rw [highPassFramelet_eq_lowPassFramelet, graphInner_lowPassFramelet]

/-- Graph Fourier coefficient of `lowPassProj` (``, `camera_ready.tex:656`). -/
theorem graphFourierCoeff_lowPassProj (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) (ℓ : ι) :
    graphFourierCoeff u (lowPassProj u lam αHat j f) ℓ =
      (‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 : ℂ) * graphFourierCoeff u f ℓ := by
  classical
  rw [graphFourierCoeff_eq_inner, lowPassProj_def, inner_sum]
  have hinner : ∀ p : V, ⟪u ℓ, lowPassFramelet u lam αHat j p⟫_ℂ =
      αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) := fun p ↦ by
    rw [lowPassFramelet_eq_sum_smul, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal]; simp
  simp_rw [inner_smul_right, hinner, graphInner_lowPassFramelet, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ ℓ' : ι,
      (∑ p : V, conj (αHat (lam ℓ' / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ' * u ℓ' p *
          (αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p))) =
        (conj (αHat (lam ℓ' / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ' *
          αHat (lam ℓ / (2 : ℝ) ^ j)) * ∑ p : V, u ℓ' p * conj (u ℓ p) := fun ℓ' ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hterm, sum_vertex_mul_conj_basis u, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
  calc conj (αHat (lam ℓ / (2 : ℝ) ^ j)) * graphFourierCoeff u f ℓ * αHat (lam ℓ / (2 : ℝ) ^ j)
      = (αHat (lam ℓ / (2 : ℝ) ^ j) * conj (αHat (lam ℓ / (2 : ℝ) ^ j))) *
          graphFourierCoeff u f ℓ := by ring
    _ = (‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 : ℂ) * graphFourierCoeff u f ℓ := by
          rw [Complex.mul_conj']

/-- Graph Fourier coefficient of `highPassProj` (``, `camera_ready.tex:658`).
-/
theorem graphFourierCoeff_highPassProj {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) (ℓ : ι) :
    graphFourierCoeff u (highPassProj u lam βHat r j f) ℓ =
      (‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 : ℂ) * graphFourierCoeff u f ℓ := by
  rw [highPassProj_eq_lowPassProj, graphFourierCoeff_lowPassProj]

/-- Spectral basis expansion of `lowPassProj` (`P_{Φ_j}(f)`). -/
theorem lowPassProj_eq_sum_fourier (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    lowPassProj u lam αHat j f =
      ∑ ℓ : ι, ((‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 : ℂ) * graphFourierCoeff u f ℓ) • u ℓ := by
  rw [← u.sum_repr (lowPassProj u lam αHat j f)]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [OrthonormalBasis.repr_apply_apply, ← graphFourierCoeff_eq_inner,
    graphFourierCoeff_lowPassProj]

/-- Spectral basis expansion of `highPassProj` (`P_{Ψ_j^r}(f)`). -/
theorem highPassProj_eq_sum_fourier {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) : highPassProj u lam βHat r j f =
      ∑ ℓ : ι, ((‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 : ℂ) * graphFourierCoeff u f ℓ) • u ℓ := by
  rw [highPassProj_eq_lowPassProj, lowPassProj_eq_sum_fourier]

/-- Quadratic form identity for the low-pass coefficient energy at scale `j`. -/
theorem sum_norm_graphInner_lowPassFramelet_sq (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat j p)‖ ^ 2) =
      RCLike.re ⟪lowPassProj u lam αHat j f, f⟫_ℂ := by
  rw [lowPassProj_eq_frameOp, FiniteFrame.re_inner_frameOp_self]; simp

/-- Quadratic form identity for the high-pass coefficient energy at channel `r` and scale `j`. -/
theorem sum_norm_graphInner_highPassFramelet_sq {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n)
    (j : ℤ) (f : EuclideanSpace ℂ V) :
    (∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2) =
      RCLike.re ⟪highPassProj u lam βHat r j f, f⟫_ℂ := by
  rw [highPassProj_eq_frameOp, FiniteFrame.re_inner_frameOp_self]; simp

/-- Decomposing `FiniteFrame.frameOp` of `undecimatedFrameletSystem` into `lowPassProj` and
`highPassProj`. -/
theorem frameOp_undecimatedFrameletSystem_apply {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (J₁ J : ℤ) (f : EuclideanSpace ℂ V) :
    FiniteFrame.frameOp ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ J) f =
      lowPassProj u lam αHat J₁ f +
        ∑ j ∈ Finset.Icc J₁ J, ∑ r : Fin n, highPassProj u lam βHat r j f := by
  rw [FiniteFrame.frameOp_apply, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [lowPassProj_def]; exact Finset.sum_congr rfl fun p _ ↦ by simp
  · rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (Finset.Icc J₁ J)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [highPassProj_def]; exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Complex polarization for self-adjoint operators on `EuclideanSpace ℂ V`. -/
theorem selfAdjoint_eq_iff_forall_re_inner_eq {S T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    S = T ↔ ∀ f : EuclideanSpace ℂ V, RCLike.re ⟪S f, f⟫_ℂ = RCLike.re ⟪T f, f⟫_ℂ := by
  refine ⟨fun h f ↦ by rw [h], fun h ↦ ?_⟩
  have hS_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS
  have hT_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  refine ContinuousLinearMap.coe_inj.mp ((ext_inner_map _ _).mp fun f ↦ ?_)
  rw [← hS_sym.coe_re_inner_apply_self f, ← hT_sym.coe_re_inner_apply_self f]
  exact congrArg Complex.ofReal (h f)

/-- Multi-scale reconstruction equivalence (``, `camera_ready.tex:622-627`). -/
theorem isParseval_undecimatedFrameletSystem_iff_reconstruct {n : ℕ} (αHat : ℝ → ℂ)
    (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ) :
    FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ J) ↔
      ∀ f : EuclideanSpace ℂ V, f = lowPassProj u lam αHat J₁ f +
        ∑ j ∈ Finset.Icc J₁ J, ∑ r : Fin n, highPassProj u lam βHat r j f := by
  let S := FiniteFrame.frameOp ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ J)
  have hpol := selfAdjoint_eq_iff_forall_re_inner_eq
    (FiniteFrame.isSelfAdjoint_frameOp (undecimatedFrameletSystem u lam αHat βHat J₁ J))
    (IsSelfAdjoint.one (R := EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V))
  have hquad : FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ J) ↔
      ∀ f, RCLike.re ⟪S f, f⟫_ℂ =
        RCLike.re ⟪(1 : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) f, f⟫_ℂ := by
    rw [FiniteFrame.isParseval_iff]; exact forall_congr' fun f ↦ by
      rw [FiniteFrame.re_inner_frameOp_self, one_apply_eq_self, inner_self_eq_norm_sq]
  rw [hquad, ← hpol, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun f ↦ by
    rw [one_apply_eq_self, eq_comm, ← frameOp_undecimatedFrameletSystem_apply]

private lemma sum_Icc_bot_split {E : Type*} [AddCommMonoid E] {a b : ℤ} (hab : a ≤ b)
    (g : ℤ → E) : (∑ j ∈ Finset.Icc a b, g j) = g a + ∑ j ∈ Finset.Icc (a + 1) b, g j := by
  have hins : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.sum_insert (by simp)]

private lemma sum_Icc_top_split {E : Type*} [AddCommMonoid E] {a b : ℤ} (hab : a ≤ b)
    (g : ℤ → E) : (∑ j ∈ Finset.Icc a b, g j) = (∑ j ∈ Finset.Icc a (b - 1), g j) + g b := by
  have hins : insert b (Finset.Icc a (b - 1)) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.sum_insert (by simp), add_comm]

/-- Multi-scale telescoping of the two-scale low-pass identity (``,
`camera_ready.tex:639`). -/
theorem lowPassProj_succ_eq_add_sum_Icc {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    {J₁ m : ℤ} (hJ₁m : J₁ ≤ m) (h2scale : ∀ j ∈ Finset.Icc J₁ m, ∀ f : EuclideanSpace ℂ V,
      lowPassProj u lam αHat (j + 1) f =
        lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f)
    (f : EuclideanSpace ℂ V) : lowPassProj u lam αHat (m + 1) f =
      lowPassProj u lam αHat J₁ f +
        ∑ j ∈ Finset.Icc J₁ m, ∑ r : Fin n, highPassProj u lam βHat r j f := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = J₁ + (k : ℤ) := ⟨(m - J₁).toNat, by omega⟩
  induction k with
  | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact h2scale J₁ (by simp) f
  | succ k ih =>
      have hle' : J₁ ≤ J₁ + ((k + 1 : ℕ) : ℤ) := by omega
      have ih_val := ih (by omega) fun j hj ↦ h2scale j (Finset.Icc_subset_Icc_right (by omega) hj)
      have htop := h2scale (J₁ + (k : ℤ) + 1) (by simp; omega) f
      rw [sum_Icc_top_split hle', show J₁ + ((k + 1 : ℕ) : ℤ) - 1 = J₁ + k by push_cast; ring,
        show J₁ + ((k + 1 : ℕ) : ℤ) + 1 = J₁ + k + 1 + 1 by push_cast; ring, htop, ih_val,
        show J₁ + ((k + 1 : ℕ) : ℤ) = J₁ + k + 1 by push_cast; ring, add_assoc]

/-- Refinement norm-square identity (`camera_ready.tex:676-677`). -/
theorem refinement_symbol_norm_sq_eq {ι' : Type*} (lam' : ι' → ℝ) {n : ℕ}
    {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ} {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ}
    (href : SatisfiesRefinement αHat βHat aHat bHat) (j : ℤ) (ℓ : ι') :
    ‖αHat (lam' ℓ / (2 : ℝ) ^ j)‖ ^ 2 + ∑ r : Fin n, ‖βHat r (lam' ℓ / (2 : ℝ) ^ j)‖ ^ 2 =
      (‖aHat (lam' ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 +
        ∑ r : Fin n, ‖bHat r (lam' ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2) *
        ‖αHat (lam' ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 := by
  obtain ⟨hα, hβ⟩ := satisfiesRefinement_iff.mp href
  have hscale : lam' ℓ / (2 : ℝ) ^ j = 2 * (lam' ℓ / (2 : ℝ) ^ (j + 1)) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; field_simp
  rw [hscale, hα, norm_mul, mul_pow]
  have hsum : (∑ r : Fin n, ‖βHat r (2 * (lam' ℓ / (2 : ℝ) ^ (j + 1)))‖ ^ 2) =
      (∑ r : Fin n, ‖bHat r (lam' ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2) *
        ‖αHat (lam' ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hβ, norm_mul, mul_pow]
  rw [hsum, add_mul]

end IntermediateLemmas

/-! ### 3. Main Equivalence Theorems (Theorem 1) and Partition-of-Unity Corollary -/

section MainEquivalences

variable {V ι : Type*} [Fintype V] [Fintype ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)

/-- Equivalence `(i) ↔ (ii)` in Theorem 1 (`camera_ready.tex:614-642`). -/
theorem ufsTightAllScales_iff_scaleReconstruct {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    {J : ℕ} (hJ : 1 ≤ J) :
    UFSTightAllScales u lam αHat βHat J ↔ UFSScaleReconstruct u lam αHat βHat J := by
  rw [ufsTightAllScales_iff, ufsScaleReconstruct_iff]
  simp_rw [isParseval_undecimatedFrameletSystem_iff_reconstruct]
  refine ⟨fun h ↦ ⟨fun f ↦ by simpa using h (J : ℤ) (by simp; omega) f, fun j hj f ↦ ?_⟩,
    fun ⟨hJrec, h2scale⟩ J₁ hJ₁ f ↦ ?_⟩
  · rw [Finset.mem_Icc] at hj
    have eq1 := h j (by simp; omega) f
    have eq2 := h (j + 1) (by simp; omega) f
    rw [sum_Icc_bot_split (by omega : j ≤ (J : ℤ))] at eq1
    exact add_right_cancel (b :=
      ∑ x ∈ Finset.Icc (j + 1) (J : ℤ), ∑ r : Fin n, highPassProj u lam βHat r x f)
      (by rw [← eq2, add_assoc]; exact eq1)
  · rw [Finset.mem_Icc] at hJ₁
    by_cases htop : J₁ = (J : ℤ)
    · subst htop; simpa using hJrec f
    · have htel := lowPassProj_succ_eq_add_sum_Icc u lam αHat βHat (by omega : J₁ ≤ (J : ℤ) - 1)
        (fun j hj ↦ h2scale j (Finset.Icc_subset_Icc_left hJ₁.1 hj)) f
      rw [show (J : ℤ) - 1 + 1 = (J : ℤ) by ring] at htel
      rw [sum_Icc_top_split hJ₁.2, ← add_assoc, ← htel]; exact hJrec f

private noncomputable def scaleBandOp {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (j : ℤ) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  FiniteFrame.frameOp ℂ (lowPassFramelet u lam αHat j) +
    ∑ r : Fin n, FiniteFrame.frameOp ℂ (highPassFramelet u lam βHat r j)

private lemma isSelfAdjoint_scaleBandOp {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (j : ℤ) :
    IsSelfAdjoint (scaleBandOp u lam αHat βHat j) :=
  (FiniteFrame.isSelfAdjoint_frameOp _).add
    (Finset.sum_induction _ IsSelfAdjoint (fun _ _ ha hb ↦ ha.add hb) (IsSelfAdjoint.zero _)
      fun r _ ↦ FiniteFrame.isSelfAdjoint_frameOp (highPassFramelet u lam βHat r j))

private lemma scaleBandOp_apply {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (j : ℤ)
    (f : EuclideanSpace ℂ V) : scaleBandOp u lam αHat βHat j f =
      lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f := by
  simp only [scaleBandOp, add_apply, sum_apply, ← lowPassProj_eq_frameOp, ← highPassProj_eq_frameOp]

private lemma re_inner_scaleBandOp {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (j : ℤ)
    (f : EuclideanSpace ℂ V) : RCLike.re ⟪scaleBandOp u lam αHat βHat j f, f⟫_ℂ =
      (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat j p)‖ ^ 2) +
        ∑ r : Fin n, ∑ p : V, ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2 := by
  rw [scaleBandOp_apply, inner_add_left, map_add, sum_inner, map_sum,
    ← sum_norm_graphInner_lowPassFramelet_sq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦
    (sum_norm_graphInner_highPassFramelet_sq u lam βHat r j f).symm)

/-- Equivalence `(ii) ↔ (iii)` in Theorem 1 via complex polarization (`camera_ready.tex:644`). -/
theorem ufsScaleReconstruct_iff_scaleEnergy {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (J : ℕ) : UFSScaleReconstruct u lam αHat βHat J ↔ UFSScaleEnergy u lam αHat βHat J := by
  rw [ufsScaleReconstruct_iff, ufsScaleEnergy_iff]
  refine and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · have hpol := selfAdjoint_eq_iff_forall_re_inner_eq
      (IsSelfAdjoint.one (R := EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V))
      (isSelfAdjoint_scaleBandOp u lam αHat βHat (J : ℤ))
    rw [ContinuousLinearMap.ext_iff] at hpol
    refine (forall_congr' fun f ↦ ?_).trans (hpol.trans (forall_congr' fun f ↦ ?_))
    · rw [one_apply_eq_self, scaleBandOp_apply]
    · rw [one_apply_eq_self, inner_self_eq_norm_sq, re_inner_scaleBandOp]
  · have hpol := selfAdjoint_eq_iff_forall_re_inner_eq
      (FiniteFrame.isSelfAdjoint_frameOp (lowPassFramelet u lam αHat (j + 1)))
      (isSelfAdjoint_scaleBandOp u lam αHat βHat j)
    rw [ContinuousLinearMap.ext_iff] at hpol
    refine (forall_congr' fun f ↦ ?_).trans (hpol.trans (forall_congr' fun f ↦ ?_))
    · rw [← lowPassProj_eq_frameOp, scaleBandOp_apply]
    · rw [← lowPassProj_eq_frameOp, ← sum_norm_graphInner_lowPassFramelet_sq, re_inner_scaleBandOp]

private lemma eq_iff_forall_graphFourierCoeff_eq (g₁ g₂ : EuclideanSpace ℂ V) :
    g₁ = g₂ ↔ ∀ ℓ : ι, graphFourierCoeff u g₁ ℓ = graphFourierCoeff u g₂ ℓ :=
  ⟨fun h ℓ ↦ by rw [h], fun h ↦ u.repr.injective <| by
    ext ℓ; simpa [OrthonormalBasis.repr_apply_apply] using h ℓ⟩

private lemma graphFourierCoeff_self (ℓ : ι) : graphFourierCoeff u (u ℓ) ℓ = 1 := by
  rw [graphFourierCoeff_eq_inner, inner_self_eq_norm_sq_to_K, u.orthonormal.1 ℓ]; norm_num

private lemma forall_eq_scaleBand_iff {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (j : ℤ)
    (L : EuclideanSpace ℂ V → EuclideanSpace ℂ V) (c : ι → ℝ)
    (hL : ∀ f ℓ, graphFourierCoeff u (L f) ℓ = (c ℓ : ℂ) * graphFourierCoeff u f ℓ) :
    (∀ f, L f = lowPassProj u lam αHat j f + ∑ r : Fin n, highPassProj u lam βHat r j f) ↔
      ∀ ℓ : ι, c ℓ = ‖αHat (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 +
        ∑ r : Fin n, ‖βHat r (lam ℓ / (2 : ℝ) ^ j)‖ ^ 2 := by
  refine ⟨fun h ℓ ↦ ?_, fun h f ↦ ?_⟩
  · have hℓ := congrArg (fun g ↦ graphFourierCoeff u g ℓ) (h (u ℓ))
    rw [hL, graphFourierCoeff_self, mul_one] at hℓ
    simp only [graphFourierCoeff_eq_inner, inner_add_right, inner_sum] at hℓ
    simp_rw [← graphFourierCoeff_eq_inner, graphFourierCoeff_lowPassProj,
      graphFourierCoeff_highPassProj, graphFourierCoeff_self, mul_one] at hℓ
    exact Complex.ofReal_injective (by push_cast; exact hℓ)
  · rw [eq_iff_forall_graphFourierCoeff_eq u]; intro ℓ; rw [hL]
    conv_rhs => rw [graphFourierCoeff_eq_inner, inner_add_right, inner_sum]
    simp_rw [← graphFourierCoeff_eq_inner, graphFourierCoeff_lowPassProj,
      graphFourierCoeff_highPassProj, ← Finset.sum_mul, ← add_mul]
    exact congrArg (· * graphFourierCoeff u f ℓ) (by exact_mod_cast h ℓ)

/-- Equivalence `(ii) ↔ (iv)` in Theorem 1 via Fourier coefficients (`camera_ready.tex:646-671`).
-/
theorem ufsScaleReconstruct_iff_symbolPartition {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (J : ℕ) : UFSScaleReconstruct u lam αHat βHat J ↔ UFSSymbolPartition lam αHat βHat J := by
  rw [ufsScaleReconstruct_iff, ufsSymbolPartition_iff]
  refine and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · exact forall_eq_scaleBand_iff u lam αHat βHat (J : ℤ) id (fun _ ↦ 1) (by simp)
  · exact forall_eq_scaleBand_iff u lam αHat βHat j (lowPassProj u lam αHat (j + 1))
      (fun ℓ ↦ ‖αHat (lam ℓ / (2 : ℝ) ^ (j + 1))‖ ^ 2)
      (fun f ℓ ↦ by simpa using graphFourierCoeff_lowPassProj u lam αHat (j + 1) f ℓ)

/-- Equivalence `(iv) ↔ (v)` in Theorem 1 under `SatisfiesRefinement` (`camera_ready.tex:674-680`).
-/
theorem ufsSymbolPartition_iff_filterBankPartition {ι' : Type*} (lam' : ι' → ℝ) {n : ℕ}
    {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ} {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ}
    (href : SatisfiesRefinement αHat βHat aHat bHat) (J : ℕ) :
    UFSSymbolPartition lam' αHat βHat J ↔ UFSFilterBankPartition lam' αHat βHat aHat bHat J := by
  rw [ufsSymbolPartition_iff, ufsFilterBankPartition_iff]
  refine and_congr_right' ⟨fun h2 j' hj' ℓ hℓ ↦ ?_, fun hmask j hj ℓ ↦ ?_⟩
  · rw [Finset.mem_Icc] at hj'; rw [mem_activeEigenSet_iff] at hℓ
    have hstep := h2 (j' - 1) (by simp; omega) ℓ
    rw [refinement_symbol_norm_sq_eq lam' href (j' - 1) ℓ, show j' - 1 + 1 = j' by ring] at hstep
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hℓ)) (by linarith)
  · rw [Finset.mem_Icc] at hj; rw [refinement_symbol_norm_sq_eq lam' href j ℓ]
    by_cases h0 : αHat (lam' ℓ / (2 : ℝ) ^ (j + 1)) = 0
    · simp [h0]
    · rw [hmask (j + 1) (by simp; omega) ℓ h0, one_mul]

/-- Symbol-level form of **Theorem 1 (Equivalence of Framelet Tightness)** (``). -/
theorem ufs_tightness_symbol_tfae {n : ℕ} {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ}
    {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ} {J : ℕ} (hJ : 1 ≤ J)
    (href : SatisfiesRefinement αHat βHat aHat bHat) :
    [UFSTightAllScales u lam αHat βHat J, UFSScaleReconstruct u lam αHat βHat J,
     UFSScaleEnergy u lam αHat βHat J, UFSSymbolPartition lam αHat βHat J,
     UFSFilterBankPartition lam αHat βHat aHat bHat J].TFAE := by
  tfae_have 1 ↔ 2 := ufsTightAllScales_iff_scaleReconstruct u lam αHat βHat hJ
  tfae_have 2 ↔ 3 := ufsScaleReconstruct_iff_scaleEnergy u lam αHat βHat J
  tfae_have 2 ↔ 4 := ufsScaleReconstruct_iff_symbolPartition u lam αHat βHat J
  tfae_have 4 ↔ 5 := ufsSymbolPartition_iff_filterBankPartition lam href J
  tfae_finish

/-- **Theorem 1 (Equivalence of Framelet Tightness)** (``) for `L¹(ℝ)` scaling
functions `(α, β)` and `ℓ₁(ℤ)` filter banks `(a, b)` satisfying `SatisfiesL1Refinement`. -/
theorem ufs_tightness_l1_tfae {n : ℕ} {α : ℝ → ℂ} {β : Fin n → ℝ → ℂ}
    {a : ℤ → ℂ} {b : Fin n → ℤ → ℂ} {J : ℕ} (hJ : 1 ≤ J) (hL1 : SatisfiesL1Refinement α β a b) :
    [UFSTightAllScales u lam (𝓕 α) (fun r ↦ 𝓕 (β r)) J,
     UFSScaleReconstruct u lam (𝓕 α) (fun r ↦ 𝓕 (β r)) J,
     UFSScaleEnergy u lam (𝓕 α) (fun r ↦ 𝓕 (β r)) J,
     UFSSymbolPartition lam (𝓕 α) (fun r ↦ 𝓕 (β r)) J,
     UFSFilterBankPartition lam (𝓕 α) (fun r ↦ 𝓕 (β r))
       (maskFourierSeries a) (fun r ↦ maskFourierSeries (b r)) J].TFAE :=
  ufs_tightness_symbol_tfae u lam hJ hL1.refinement

/-- Global partition-of-unity sufficiency corollary (`camera_ready.tex:558`). -/
theorem ufsTightAllScales_of_global_partition_of_unity {n : ℕ} {αHat : ℝ → ℂ}
    {βHat : Fin n → ℝ → ℂ} {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ} {J : ℕ} (hJ : 1 ≤ J)
    (href : SatisfiesRefinement αHat βHat aHat bHat)
    (hpart : ∀ x : ℝ, ‖aHat x‖ ^ 2 + ∑ r : Fin n, ‖bHat r x‖ ^ 2 = 1)
    (hα : ∀ ℓ : ι, ‖αHat (lam ℓ / (2 : ℝ) ^ ((J : ℤ) + 1))‖ = 1) :
    UFSTightAllScales u lam αHat βHat J ∧ UFSScaleReconstruct u lam αHat βHat J ∧
      UFSScaleEnergy u lam αHat βHat J ∧ UFSSymbolPartition lam αHat βHat J ∧
      UFSFilterBankPartition lam αHat βHat aHat bHat J := by
  have hv : UFSFilterBankPartition lam αHat βHat aHat bHat J := by
    rw [ufsFilterBankPartition_iff]; refine ⟨fun ℓ ↦ ?_, fun j _ _ _ ↦ hpart _⟩
    rw [refinement_symbol_norm_sq_eq lam href (J : ℤ) ℓ, hpart, hα ℓ]; norm_num
  have h4 := (ufsSymbolPartition_iff_filterBankPartition lam href J).mpr hv
  have h2 := (ufsScaleReconstruct_iff_symbolPartition u lam αHat βHat J).mpr h4
  exact ⟨(ufsTightAllScales_iff_scaleReconstruct u lam αHat βHat hJ).mpr h2, h2,
    (ufsScaleReconstruct_iff_scaleEnergy u lam αHat βHat J).mp h2, h4, hv⟩

end MainEquivalences

/-! ### 4. Concrete Non-Vacuity Witnesses (`L¹(ℝ)` Haar MRA and Multi-Scale Graph Tightness) -/

section Witnesses

private noncomputable def haarL1Scaling : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) 1
private noncomputable def haarL1Wavelet : Fin 1 → ℝ → ℂ :=
  fun _ t ↦ haarL1Scaling (2 * t) - haarL1Scaling (2 * t - 1)
private noncomputable def haarMaskLow : ℤ → ℂ :=
  fun k ↦ if k = 0 then (1 / 2 : ℂ) else if k = 1 then (1 / 2 : ℂ) else 0
private noncomputable def haarMaskHigh : Fin 1 → ℤ → ℂ :=
  fun _ k ↦ if k = 0 then (1 / 2 : ℂ) else if k = 1 then (-1 / 2 : ℂ) else 0

private lemma fourier_two_mul_shift (f : ℝ → ℂ) (k : ℤ) (ξ : ℝ) :
    𝓕 (fun t ↦ f (2 * t - (k : ℝ))) (2 * ξ) =
      (1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) * 𝓕 f ξ := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (↑(-2 * Real.pi * (u / 2) * (2 * ξ)) * Complex.I) * f (u - (k : ℝ))
  have h1 : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * (2 * ξ)) * Complex.I) * f (2 * v - k)) =
      ∫ v : ℝ, g (2 * v) :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦
      congrArg (fun x : ℝ ↦ Complex.exp (↑x * Complex.I) * f (2 * v - k)) (by ring))
  rw [h1, Measure.integral_comp_mul_left g (2 : ℝ), show |(2 : ℝ)⁻¹| = 1 / 2 by norm_num,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun w : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * ((w + (k : ℝ)) / 2) * (2 * ξ)) * Complex.I) * f w) (k : ℝ)
  have h2 : (∫ u : ℝ, g u) = ∫ u : ℝ,
      Complex.exp (↑(-2 * Real.pi * ((u - (k : ℝ) + (k : ℝ)) / 2) * (2 * ξ)) * Complex.I) *
        f (u - (k : ℝ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [g])
  rw [h2, hshift]
  have h3 : (∫ w : ℝ,
      Complex.exp (↑(-2 * Real.pi * ((w + (k : ℝ)) / 2) * (2 * ξ)) * Complex.I) * f w) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) *
        ∫ w : ℝ, Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I) * f w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
    calc Complex.exp (↑(-2 * Real.pi * ((w + (k : ℝ)) / 2) * (2 * ξ)) * Complex.I) * f w
        = (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) *
            Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I)) * f w := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) *
            (Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I) * f w) := mul_assoc _ _ _
  rw [h3]; ring

/-- Non-vacuity witness for `SatisfiesL1Refinement` and `ufs_tightness_l1_tfae`. -/
theorem ufsTightness_haar_l1Refinement_witness :
    ∃ (α : ℝ → ℂ) (β : Fin 1 → ℝ → ℂ) (a : ℤ → ℂ) (b : Fin 1 → ℤ → ℂ),
      SatisfiesL1Refinement α β a b ∧ 𝓕 α 0 = 1 := by
  refine ⟨haarL1Scaling, haarL1Wavelet, haarMaskLow, haarMaskHigh, ?_, ?_⟩
  · have hα_int : Integrable haarL1Scaling volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := by simp))
    have h0_eq : (fun t ↦ haarL1Scaling (2 * t)) = Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) 1 := by
      ext t; simp only [haarL1Scaling, Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
      have hiff : (0 ≤ 2 * t ∧ 2 * t < 1) ↔ (0 ≤ t ∧ t < 1 / 2) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      simp only [hiff]
    have h1_eq :
        (fun t ↦ haarL1Scaling (2 * t - 1)) = Set.indicator (Set.Ico (1 / 2 : ℝ) 1) 1 := by
      ext t; simp only [haarL1Scaling, Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
      have hiff : (0 ≤ 2 * t - 1 ∧ 2 * t - 1 < 1) ↔ (1 / 2 ≤ t ∧ t < 1) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      simp only [hiff]
    have h0_int : Integrable (fun t ↦ haarL1Scaling (2 * t)) volume :=
      hα_int.comp_mul_left' (by norm_num)
    have h1_int : Integrable (fun t ↦ haarL1Scaling (2 * t - 1)) volume := by
      rw [h1_eq]
      exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := by simp))
    have hS_a : ∀ k ∉ ({0, 1} : Finset ℤ), haarMaskLow k = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [haarMaskLow, hk.1, hk.2]
    have hS_b : ∀ (r : Fin 1), ∀ k ∉ ({0, 1} : Finset ℤ), haarMaskHigh r k = 0 := fun r k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [haarMaskHigh, hk.1, hk.2]
    have hf0 : ∀ ξ, 𝓕 (fun t ↦ haarL1Scaling (2 * t)) (2 * ξ) = (1 / 2 : ℂ) * 𝓕 haarL1Scaling ξ :=
      fun ξ ↦ by
        rw [show (fun t ↦ haarL1Scaling (2 * t)) =
          fun t ↦ haarL1Scaling (2 * t - ((0 : ℤ) : ℝ)) by ext; simp,
          fourier_two_mul_shift haarL1Scaling 0 ξ]; simp
    have hf1 : ∀ ξ, 𝓕 (fun t ↦ haarL1Scaling (2 * t - 1)) (2 * ξ) =
        (1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 1 * (ξ : ℂ)) * 𝓕 haarL1Scaling ξ :=
      fun ξ ↦ by simpa using fourier_two_mul_shift haarL1Scaling 1 ξ
    refine ⟨hα_int, fun _ ↦ h0_int.sub h1_int, summable_of_ne_finset_zero hS_a,
      fun r ↦ summable_of_ne_finset_zero (hS_b r),
      satisfiesRefinement_iff.mpr ⟨fun ξ ↦ ?_, fun r ξ ↦ ?_⟩⟩
    · have htwo : haarL1Scaling =
          (fun t ↦ haarL1Scaling (2 * t)) + (fun t ↦ haarL1Scaling (2 * t - 1)) := by
        rw [h0_eq, h1_eq]; ext t; rw [Pi.add_apply,
          ← congrFun (Set.indicator_union_of_disjoint Set.Ico_disjoint_Ico_same 1) t,
          Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]; rfl
      have hval := congrFun (h0_int.fourier_add h1_int) (2 * ξ)
      rw [← htwo] at hval; simp only [Pi.add_apply] at hval
      rw [hval, hf0 ξ, hf1 ξ, maskFourierSeries_eq_sum ({0, 1} : Finset ℤ) hS_a ξ,
        Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp [haarMaskLow]; ring
    · have hsub : haarL1Wavelet r =
          (fun t ↦ haarL1Scaling (2 * t)) - (fun t ↦ haarL1Scaling (2 * t - 1)) := rfl
      have hval := congrFun (h0_int.fourier_sub h1_int) (2 * ξ)
      rw [← hsub] at hval; simp only [Pi.sub_apply] at hval
      rw [hval, hf0 ξ, hf1 ξ, maskFourierSeries_eq_sum ({0, 1} : Finset ℤ) (hS_b r) ξ,
        Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp [haarMaskHigh]; ring
  · rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [haarL1Scaling, MeasureTheory.integral_indicator measurableSet_Ico]
    simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Ico, sub_zero,
      max_eq_left zero_le_one, one_smul]

/-- Non-vacuity witness for `ufsTightAllScales_of_global_partition_of_unity` at scale `J = 2`. -/
theorem ufsTightness_shannon_k2_witness :
    ∃ (u : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (lam : Fin 2 → ℝ)
      (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ) (aHat : ℝ → ℂ) (bHat : Fin 1 → ℝ → ℂ),
      lam 0 ≠ lam 1 ∧ SatisfiesRefinement αHat βHat aHat bHat ∧
        (∀ x : ℝ, ‖aHat x‖ ^ 2 + ∑ r : Fin 1, ‖bHat r x‖ ^ 2 = 1) ∧
        (∀ ℓ : Fin 2, ‖αHat (lam ℓ / (2 : ℝ) ^ ((2 : ℕ) + 1 : ℤ))‖ = 1) ∧
        (activeEigenSet lam αHat 2).Nonempty ∧ UFSTightAllScales u lam αHat βHat 2 := by
  let u := EuclideanSpace.basisFun (Fin 2) ℂ
  let lam : Fin 2 → ℝ := ![0, 2]
  let αHat : ℝ → ℂ := fun ξ ↦ if |ξ| ≤ 1 / 2 then 1 else 0
  let βHat : Fin 1 → ℝ → ℂ := fun _ ξ ↦ if 1 / 2 < |ξ| ∧ |ξ| ≤ 1 then 1 else 0
  let aHat : ℝ → ℂ := fun ξ ↦ if |ξ| ≤ 1 / 4 then 1 else 0
  let bHat : Fin 1 → ℝ → ℂ := fun _ ξ ↦ if |ξ| ≤ 1 / 4 then 0 else 1
  have habs : ∀ ξ : ℝ, |2 * ξ| = 2 * |ξ| := fun ξ ↦ by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have href : SatisfiesRefinement αHat βHat aHat bHat := by
    rw [satisfiesRefinement_iff]; refine ⟨fun ξ ↦ ?_, fun _ ξ ↦ ?_⟩
    · dsimp only [αHat, aHat]; rw [habs]
      rcases le_or_gt |ξ| (1 / 4) with h1 | h1
      · have h2 : 2 * |ξ| ≤ 1 / 2 := by linarith
        have h3 : |ξ| ≤ 1 / 2 := by linarith
        simp only [h1, h2, h3, ↓reduceIte, mul_one]
      · have nh1 : ¬(|ξ| ≤ 1 / 4) := not_le.mpr h1
        have nh2 : ¬(2 * |ξ| ≤ 1 / 2) := by linarith
        simp only [nh1, nh2, ↓reduceIte, zero_mul]
    · dsimp only [βHat, bHat, αHat]; rw [habs]
      rcases le_or_gt |ξ| (1 / 4) with h1 | h1
      · have nh2 : ¬(1 / 2 < 2 * |ξ| ∧ 2 * |ξ| ≤ 1) := fun h ↦ by linarith
        simp only [h1, nh2, ↓reduceIte, zero_mul]
      rcases le_or_gt |ξ| (1 / 2) with h2 | h2
      · have nh1 : ¬(|ξ| ≤ 1 / 4) := not_le.mpr h1
        have h3 : 1 / 2 < 2 * |ξ| := by linarith
        have h4 : 2 * |ξ| ≤ 1 := by linarith
        simp only [nh1, h2, h3, h4, and_self, ↓reduceIte, mul_one]
      · have nh2 : ¬(|ξ| ≤ 1 / 2) := not_le.mpr h2
        have nh3 : ¬(1 / 2 < 2 * |ξ| ∧ 2 * |ξ| ≤ 1) := fun h ↦ by linarith
        simp only [nh2, nh3, ↓reduceIte, mul_zero]
  have hpart : ∀ x : ℝ, ‖aHat x‖ ^ 2 + ∑ r : Fin 1, ‖bHat r x‖ ^ 2 = 1 := fun x ↦ by
    rw [Fin.sum_univ_one]; dsimp only [aHat, bHat]; split_ifs <;> norm_num
  have hα : ∀ ℓ : Fin 2, ‖αHat (lam ℓ / (2 : ℝ) ^ ((2 : ℕ) + 1 : ℤ))‖ = 1 := fun ℓ ↦ by
    fin_cases ℓ <;> dsimp only [lam, αHat] <;> norm_num
  have hall := ufsTightAllScales_of_global_partition_of_unity u lam (by decide : 1 ≤ 2)
    href hpart hα
  refine ⟨u, lam, αHat, βHat, aHat, bHat, by simp [lam], href, hpart, hα, ⟨1, ?_⟩, hall.1⟩
  rw [mem_activeEigenSet_iff]; simp only [lam, Matrix.cons_val_one, αHat]; norm_num

end Witnesses

end Papers.arxiv_2102_06986
