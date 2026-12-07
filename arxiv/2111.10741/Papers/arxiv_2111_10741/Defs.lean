module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Definitions for Besov Spaces and Dilation Operators over Local Fields

This module defines the core mathematical objects of Ashraf and Jahan (`arXiv:2111.10741`) on a
nonarchimedean local field $K$: the normalized valuation and Japanese bracket $\langle \xi \rangle$,
a fundamental additive character $\chi$ of conductor $0$, Bruhat--Schwartz test functions $S(K)$
and distributions $S'(K)$, the Fourier and inverse Fourier transforms on $S(K)$ and $S'(K)$,
pointwise $\alpha$-order $p$-type derivatives and integrals, admissible dyadic partitions of unity
$A(\Gamma)$, Littlewood--Paley projections $\Delta_j$, Besov spaces $B_{rt}^s(K)$ for
$0 < r, t \leq \infty$ and $s \in \mathbb{R}$, band-limited spaces $S^\Omega(K)$ and
$L_r^\Omega(K)$, Bessel-potential spaces $H^s_2(K)$, and the dilation operator $T_k$.

## Main declarations

* `Papers.arxiv_2111_10741.residueCard`, `Papers.arxiv_2111_10741.localAbs`,
  `Papers.arxiv_2111_10741.japaneseBracket`: residue field cardinality $q$, normalized
  absolute value $|\cdot|_K$, and Japanese bracket $\langle \xi \rangle = \max(1, |\xi|_K)$.
* `Papers.arxiv_2111_10741.FundamentalChar`: additive unitary character $\chi : K \to \mathbb{C}$
  trivial on $\mathcal{O}_K$ and nontrivial on $\mathfrak{P}^{-1}$.
* `Papers.arxiv_2111_10741.TestSpace`, `Papers.arxiv_2111_10741.fourierTest`,
  `Papers.arxiv_2111_10741.invFourierTest`: Bruhat--Schwartz test functions $S(K)$ and Fourier
  transforms on $S(K)$.
* `Papers.arxiv_2111_10741.DistributionSpace`, `Papers.arxiv_2111_10741.ofLocallyIntegrable`,
  `Papers.arxiv_2111_10741.fourierDist`, `Papers.arxiv_2111_10741.invFourierDist`,
  `Papers.arxiv_2111_10741.mulDist`, `Papers.arxiv_2111_10741.translateDist`,
  `Papers.arxiv_2111_10741.dilateDist`, `Papers.arxiv_2111_10741.HasDistSupportIn`:
  distributional calculus on $S'(K)$.
* `Papers.arxiv_2111_10741.pTypeDeriv`, `Papers.arxiv_2111_10741.HasPTypeDeriv`,
  `Papers.arxiv_2111_10741.pTypeIntegral`, `Papers.arxiv_2111_10741.HasPTypeIntegral`:
  pointwise $\alpha$-order $p$-type derivatives and integrals (`Section 2.3`).
* `Papers.arxiv_2111_10741.canonicalDyadic`, `Papers.arxiv_2111_10741.IsAdmissibleDyadic`,
  `Papers.arxiv_2111_10741.lpProjTest`, `Papers.arxiv_2111_10741.lpProjDist`,
  `Papers.arxiv_2111_10741.lpProjFn`: dyadic partitions of unity and
  Littlewood--Paley operators.
* `Papers.arxiv_2111_10741.besovENorm`, `Papers.arxiv_2111_10741.MemBesov`,
  `Papers.arxiv_2111_10741.besovNorm`: Besov spaces $B_{rt}^s(K)$ (`Section 2.4`).
* `Papers.arxiv_2111_10741.BandLimitedTest`, `Papers.arxiv_2111_10741.BandLimitedLr`,
  `Papers.arxiv_2111_10741.sobolevH2ENorm`, `Papers.arxiv_2111_10741.sobolevH2Norm`:
  band-limited function spaces and $H^s_2(K)$ (`Section 2.4`).
* `Papers.arxiv_2111_10741.dilateFn`, `Papers.arxiv_2111_10741.dilateTest`: dilation operators
  $T_k$.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 2.1` (lines 285--346): `residueCard`, `localAbs`, `FundamentalChar`.
  - `Section 2.2` (lines 348--378): `TestSpace`, `fourierTest`, `invFourierTest`,
    `DistributionSpace`, `fourierDist`, `invFourierDist`.
  - `Section 2.3` (lines 380--401): `japaneseBracket`, `pTypeDeriv`, `HasPTypeDeriv`,
    `pTypeIntegral`, `HasPTypeIntegral`.
  - `Section 2.4` (`Definition 2.8`, lines 404--541): `canonicalDyadic`,
    `IsAdmissibleDyadic`, `lpProjTest`, `lpProjDist`, `lpProjFn`, `besovENorm`, `MemBesov`,
    `besovNorm`, `BandLimitedTest`, `BandLimitedLr`, `sobolevH2ENorm`, `sobolevH2Norm`.
  - `Section 1` / `Section 3` (`Eq. (1.5)`, line 263): `dilateFn`, `dilateTest`, `dilateDist`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Local Field Valuation, Residue Cardinality, and Japanese Bracket -/

section LocalFieldBasics

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The cardinality $q = \#(\mathcal{O}_K / \mathfrak{m}_K)$ of the residue field of $K$,
viewed as a real number. -/
@[expose] noncomputable def residueCard : ℝ := (Nat.card 𝓀[K] : ℝ)

theorem residueCard_def : residueCard K = (Nat.card 𝓀[K] : ℝ) := rfl

/-- The residue field cardinality $q$ satisfies $2 \le q$. -/
theorem two_le_residueCard : 2 ≤ residueCard K := by
  rw [residueCard_def]
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

/-- Positivity of the residue field cardinality $q$. -/
theorem residueCard_pos : 0 < residueCard K :=
  lt_of_lt_of_le (by norm_num) (two_le_residueCard K)

/-- Strict inequality $1 < q$. -/
theorem one_lt_residueCard : 1 < residueCard K :=
  lt_of_lt_of_le (by norm_num) (two_le_residueCard K)

/-- The real-valued normalized nonarchimedean absolute value $|\cdot|_K$ on $K$, normalized so
that $|\mathfrak{p}|_K = q^{-1}$ for any uniformizer $\mathfrak{p}$ of $\mathcal{O}_K$. -/
@[expose] noncomputable def localAbs (x : K) : ℝ := (TauCeti.normalizedAbsoluteValue K x : ℝ)

theorem localAbs_def (x : K) : localAbs K x = (TauCeti.normalizedAbsoluteValue K x : ℝ) := rfl

@[simp]
theorem localAbs_zero : localAbs K 0 = 0 := by simp [localAbs_def]

@[simp]
theorem localAbs_one : localAbs K 1 = 1 := by simp [localAbs_def]

@[simp]
theorem localAbs_mul (x y : K) : localAbs K (x * y) = localAbs K x * localAbs K y := by
  simp [localAbs_def, map_mul]

@[simp]
theorem localAbs_neg (x : K) : localAbs K (-x) = localAbs K x := by
  have hm1 : localAbs K (-1) = 1 := by
    have hsq : localAbs K (-1) * localAbs K (-1) = 1 := by
      rw [← localAbs_mul]; simp
    have hnonneg : 0 ≤ localAbs K (-1) := NNRat.cast_nonneg _
    nlinarith
  rw [show -x = (-1 : K) * x by ring, localAbs_mul, hm1, one_mul]

theorem localAbs_nonneg (x : K) : 0 ≤ localAbs K x := NNRat.cast_nonneg _

@[simp]
theorem localAbs_eq_zero {x : K} : localAbs K x = 0 ↔ x = 0 := by
  simp [localAbs_def]

theorem localAbs_pos {x : K} : 0 < localAbs K x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h ↦ mt (localAbs_eq_zero K).mpr h.2,
    fun h ↦ ⟨localAbs_nonneg K x, mt (localAbs_eq_zero K).mp h⟩⟩

/-- Ultrametric triangle inequality $|x + y|_K \le \max(|x|_K, |y|_K)$. -/
theorem localAbs_add_le_max (x y : K) :
    localAbs K (x + y) ≤ max (localAbs K x) (localAbs K y) := by
  simp only [localAbs_def]
  exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue (K := K) x y

/-- The Japanese bracket $\langle \xi \rangle = \max(1, |\xi|_K)$ on $K$. -/
@[expose] noncomputable def japaneseBracket (x : K) : ℝ := max 1 (localAbs K x)

theorem japaneseBracket_def (x : K) : japaneseBracket K x = max 1 (localAbs K x) := rfl

@[simp]
theorem japaneseBracket_zero : japaneseBracket K 0 = 1 := by simp [japaneseBracket_def]

@[simp]
theorem japaneseBracket_neg (x : K) : japaneseBracket K (-x) = japaneseBracket K x := by
  simp [japaneseBracket_def]

theorem one_le_japaneseBracket (x : K) : 1 ≤ japaneseBracket K x := le_max_left 1 _

theorem localAbs_le_japaneseBracket (x : K) : localAbs K x ≤ japaneseBracket K x := le_max_right 1 _

theorem japaneseBracket_pos (x : K) : 0 < japaneseBracket K x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket K x)

/-- A fundamental additive character $\chi : K \to \mathbb{C}^\times$ of conductor $0$: smooth,
unitary, trivial on the ring of integers $\mathcal{O}_K = \mathfrak{P}^0$, and nontrivial on
$\mathfrak{P}^{-1}$. -/
structure FundamentalChar where
  /-- The underlying unitary additive character $\chi : K \to \mathbb{C}$. -/
  χ : AddChar K ℂ
  /-- Smoothness, unitarity, and nontriviality of $\chi$. -/
  isSmoothUnitary : TauCeti.IsSmoothUnitaryAddChar χ
  /-- $\chi$ is trivial on $\mathcal{O}_K = \mathfrak{P}^0$. -/
  trivial_on_integer : ∀ x ∈ TauCeti.valuationBall K 0, χ x = 1
  /-- $\chi$ is nontrivial on $\mathfrak{P}^{-1}$. -/
  nontrivial_on_inv_prime : ∃ x₀ ∈ TauCeti.valuationBall K (-1), χ x₀ ≠ 1

end LocalFieldBasics

/-! ### Bruhat--Schwartz Test Functions, Distributions, and Fourier Transforms -/

section ValuationBalls

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Openness of every fractional ideal ball $\mathfrak{P}^m$. -/
theorem isOpen_valuationBall (m : ℤ) : IsOpen (TauCeti.valuationBall K m) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact TauCeti.valuationBall_eq_smul_integer hϖ m ▸
    Valuation.isOpen_integer.smul₀ ((ϖ ^ m : Kˣ).ne_zero)

/-- Compactness of every fractional ideal ball $\mathfrak{P}^m$. -/
theorem isCompact_valuationBall (m : ℤ) : IsCompact (TauCeti.valuationBall K m) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

end ValuationBalls

/-- The Bruhat--Schwartz test function space $S(K) = C_c^\infty(K, \mathbb{C})$ of locally
constant compactly supported complex-valued functions on $K$. -/
abbrev TestSpace (K : Type*) [TopologicalSpace K] := TauCeti.localSchwartz K

/-- The space $S'(K)$ of distributions on $K$, realized as $\mathbb{C}$-linear functionals on
$S(K)$. -/
abbrev DistributionSpace (K : Type*) [TopologicalSpace K] := TauCeti.localSchwartz K →ₗ[ℂ] ℂ

section TestOperations

/-- Translation of a test function: $(\tau_h \phi)(x) = \phi(x - h)$. -/
@[expose] def translateTest {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (h : K) (φ : TestSpace K) : TestSpace K where
  val := fun x ↦ φ.1 (x - h)
  property := by
    have hφ := TauCeti.mem_localSchwartz_iff.mp φ.2
    exact TauCeti.mem_localSchwartz_iff.mpr
      ⟨hφ.1.comp_continuous (continuous_id.sub continuous_const),
        hφ.2.comp_homeomorph (Homeomorph.subRight h)⟩

@[simp]
theorem translateTest_apply {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (h : K) (φ : TestSpace K) (x : K) :
    (translateTest h φ).1 x = φ.1 (x - h) := rfl

/-- Dilation of a test function by $\mathfrak{p}^k$ ($k \in \mathbb{Z}$):
$(D_{\mathfrak{p}^k} \phi)(x) = \phi(\mathfrak{p}^k x)$. -/
@[expose] def dilateTest {K : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (ϖ : Kˣ) (k : ℤ) (φ : TestSpace K) : TestSpace K where
  val := fun x ↦ φ.1 (((ϖ ^ k : Kˣ) : K) * x)
  property := by
    have hφ := TauCeti.mem_localSchwartz_iff.mp φ.2
    let e : K ≃ₜ K := Homeomorph.mulLeft₀ (((ϖ ^ k : Kˣ) : K)) (ϖ ^ k).ne_zero
    exact TauCeti.mem_localSchwartz_iff.mpr
      ⟨hφ.1.comp_continuous e.continuous, hφ.2.comp_homeomorph e⟩

@[simp]
theorem dilateTest_apply {K : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (ϖ : Kˣ) (k : ℤ) (φ : TestSpace K) (x : K) :
    (dilateTest ϖ k φ).1 x = φ.1 (((ϖ ^ k : Kˣ) : K) * x) := rfl

/-- Pointwise product of a locally constant function $\psi$ with a test function $\phi \in S(K)$. -/
@[expose] def mulLocallyConstantTest {K : Type*} [TopologicalSpace K] {ψ : K → ℂ}
    (hψ : IsLocallyConstant ψ) (φ : TestSpace K) : TestSpace K where
  val := fun x ↦ ψ x * φ.1 x
  property := by
    have hφ := TauCeti.mem_localSchwartz_iff.mp φ.2
    exact TauCeti.mem_localSchwartz_iff.mpr ⟨hψ.mul hφ.1, hφ.2.mul_left⟩

@[simp]
theorem mulLocallyConstantTest_apply {K : Type*} [TopologicalSpace K] {ψ : K → ℂ}
    (hψ : IsLocallyConstant ψ) (φ : TestSpace K) (x : K) :
    (mulLocallyConstantTest hψ φ).1 x = ψ x * φ.1 x := rfl

/-- Multiplication of a distribution $u \in S'(K)$ by a locally constant function $\psi$. -/
@[expose] def mulDist {K : Type*} [TopologicalSpace K] {ψ : K → ℂ} (hψ : IsLocallyConstant ψ)
    (u : DistributionSpace K) : DistributionSpace K where
  toFun := fun φ ↦ u (mulLocallyConstantTest hψ φ)
  map_add' := fun φ₁ φ₂ ↦ by
    have heq : mulLocallyConstantTest hψ (φ₁ + φ₂) =
        mulLocallyConstantTest hψ φ₁ + mulLocallyConstantTest hψ φ₂ := by
      ext x; simp [mul_add]
    rw [heq, map_add]
  map_smul' := fun c φ ↦ by
    have heq : mulLocallyConstantTest hψ (c • φ) = c • mulLocallyConstantTest hψ φ := by
      ext x; simp [smul_eq_mul]; ring
    rw [heq, map_smul, RingHom.id_apply]

@[simp]
theorem mulDist_apply {K : Type*} [TopologicalSpace K] {ψ : K → ℂ} (hψ : IsLocallyConstant ψ)
    (u : DistributionSpace K) (φ : TestSpace K) :
    mulDist hψ u φ = u (mulLocallyConstantTest hψ φ) := rfl

/-- Translation of a distribution $u \in S'(K)$ by $h \in K$:
$\langle \tau_h u, \phi \rangle = \langle u, \tau_{-h} \phi \rangle$. -/
@[expose] def translateDist {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (h : K) (u : DistributionSpace K) : DistributionSpace K where
  toFun := fun φ ↦ u (translateTest (-h) φ)
  map_add' := fun φ₁ φ₂ ↦ by
    have heq : translateTest (-h) (φ₁ + φ₂) = translateTest (-h) φ₁ + translateTest (-h) φ₂ := by
      ext x; simp
    rw [heq, map_add]
  map_smul' := fun c φ ↦ by
    have heq : translateTest (-h) (c • φ) = c • translateTest (-h) φ := by
      ext x; simp
    rw [heq, map_smul, RingHom.id_apply]

@[simp]
theorem translateDist_apply {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (h : K) (u : DistributionSpace K) (φ : TestSpace K) :
    translateDist h u φ = u (translateTest (-h) φ) := rfl

/-- Pointwise dilation operator $(T_k f)(x) = f(\mathfrak{p}^{-k} x)$. -/
@[expose] def dilateFn {K : Type*} [DivisionRing K] (ϖ : Kˣ) (k : ℤ) (f : K → ℂ) (x : K) : ℂ :=
  f (((ϖ ^ (-k : ℤ) : Kˣ) : K) * x)

@[simp]
theorem dilateFn_apply {K : Type*} [DivisionRing K] (ϖ : Kˣ) (k : ℤ) (f : K → ℂ) (x : K) :
    dilateFn ϖ k f x = f (((ϖ ^ (-k : ℤ) : Kˣ) : K) * x) := rfl

/-- A distribution $u \in S'(K)$ is supported inside a set $\Omega \subseteq K$ if it vanishes
on all test functions whose topological support is disjoint from $\Omega$. -/
@[expose] def HasDistSupportIn {K : Type*} [TopologicalSpace K] (u : DistributionSpace K)
    (Ω : Set K) : Prop :=
  ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω → u φ = 0

theorem hasDistSupportIn_def {K : Type*} [TopologicalSpace K] (u : DistributionSpace K)
    (Ω : Set K) :
    HasDistSupportIn u Ω = ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω → u φ = 0 := rfl

end TestOperations

section FourierTransforms

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The Fourier transform $(\mathcal{F}\phi)(\xi) = \int_K \phi(x) \overline{\chi(\xi x)}\,dx$
on $K$ relative to the normalized additive Haar measure and fundamental character $\chi$. -/
@[expose] noncomputable def fourierTest (fc : FundamentalChar K) (φ : K → ℂ) (ξ : K) : ℂ :=
  ∫ x, φ x * star (fc.χ (ξ * x)) ∂(TauCeti.localAddHaar K)

theorem fourierTest_def (fc : FundamentalChar K) (φ : K → ℂ) (ξ : K) :
    fourierTest fc φ ξ = ∫ x, φ x * star (fc.χ (ξ * x)) ∂(TauCeti.localAddHaar K) := rfl

/-- The inverse Fourier transform
$(\mathcal{F}^{-1}\phi)(x) = \int_K \phi(\xi) \chi(x \xi)\,d\xi$ on $K$. -/
@[expose] noncomputable def invFourierTest (fc : FundamentalChar K) (φ : K → ℂ) (x : K) : ℂ :=
  ∫ ξ, φ ξ * fc.χ (x * ξ) ∂(TauCeti.localAddHaar K)

theorem invFourierTest_def (fc : FundamentalChar K) (φ : K → ℂ) (x : K) :
    invFourierTest fc φ x = ∫ ξ, φ ξ * fc.χ (x * ξ) ∂(TauCeti.localAddHaar K) := rfl

private noncomputable def unitBilin1 {R : Type*} [CommRing R] : LinearMap.BilinForm R (Fin 1 → R) :=
  Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) R)

private lemma unitBilin1_apply {R : Type*} [CommRing R] (x y : Fin 1 → R) :
    unitBilin1 x y = x 0 * y 0 := by
  simp [unitBilin1, Matrix.toBilin'_apply', dotProduct]

private lemma unitBilin1_nondegenerate {F : Type*} [Field F] :
    (unitBilin1 (R := F)).Nondegenerate := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff, Matrix.nondegenerate_iff_det_ne_zero]
  simp [unitBilin1]

private lemma invFourierTest_eq_localFourierTransform (fc : FundamentalChar K)
    (φ : K → ℂ) (x : K) :
    invFourierTest fc φ x =
      TauCeti.localFourierTransform unitBilin1 fc.χ
        ((TauCeti.localAddHaar K).map (Homeomorph.funUnique (Fin 1) K).symm)
        (φ ∘ (Homeomorph.funUnique (Fin 1) K))
        ((Homeomorph.funUnique (Fin 1) K).symm x) := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  rw [invFourierTest_def, TauCeti.localFourierTransform_def,
    e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [e, unitBilin1_apply, mul_comm]

private lemma fourierTest_eq_localFourierTransform (fc : FundamentalChar K)
    (φ : K → ℂ) (ξ : K) :
    fourierTest fc φ ξ =
      TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ
        ((TauCeti.localAddHaar K).map (Homeomorph.funUnique (Fin 1) K).symm)
        (φ ∘ (Homeomorph.funUnique (Fin 1) K))
        ((Homeomorph.funUnique (Fin 1) K).symm ξ) := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  rw [fourierTest_def, TauCeti.localFourierTransform_def,
    e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hstar : star (fc.χ (ξ * x)) = fc.χ (-(x * ξ)) := by
    rw [← fc.isSmoothUnitary.apply_neg]; congr 1; ring
  simp [e, unitBilin1_apply, hstar, mul_comm]

/-- The inverse Fourier transform preserves the Bruhat--Schwartz space $S(K)$. -/
theorem invFourierTest_mem (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TauCeti.localSchwartz K) :
    invFourierTest fc φ ∈ TauCeti.localSchwartz K := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  let μ1 : Measure (Fin 1 → K) := (TauCeti.localAddHaar K).map e
  have hμ1 : μ1.IsAddHaarMeasure :=
    (AddEquiv.funUnique (Fin 1) K).symm.isAddHaarMeasure_map
      (TauCeti.localAddHaar K) e.continuous e.symm.continuous
  obtain ⟨μ, _, hμ, _, _, hinv, _, _, _⟩ :=
    TauCeti.poonenTate_local_fourier_plancherel (F := K) (d := 1)
      fc.isSmoothUnitary unitBilin1_nondegenerate
  let c : ℝ≥0 := addHaarScalarFactor μ1 μ
  have hμ1_eq : μ1 = (c : ℝ≥0∞) • μ := isAddLeftInvariant_eq_smul_of_regular μ1 μ
  have hφ1 : φ ∘ e.symm ∈ TauCeti.localSchwartz (Fin 1 → K) := by
    rw [TauCeti.localSchwartz_def] at hφ ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hφ e.symm
  have hF1 : TauCeti.localFourierTransform unitBilin1 fc.χ μ1 (φ ∘ e.symm) ∈
      TauCeti.localSchwartz (Fin 1 → K) := by
    have hsmul : TauCeti.localFourierTransform unitBilin1 fc.χ μ1 (φ ∘ e.symm) =
        (c : ℂ) • TauCeti.localFourierTransform unitBilin1 fc.χ μ (φ ∘ e.symm) := by
      ext y
      rw [TauCeti.localFourierTransform_def, hμ1_eq, integral_smul_measure, Complex.real_smul]
      rfl
    rw [hsmul]
    exact (TauCeti.localSchwartz (Fin 1 → K)).smul_mem _ (hinv (φ ∘ e.symm) hφ1).1
  have hcomp : (TauCeti.localFourierTransform unitBilin1 fc.χ μ1 (φ ∘ e.symm)) ∘ e ∈
      TauCeti.localSchwartz K := by
    rw [TauCeti.localSchwartz_def] at hF1 ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hF1 e
  convert hcomp using 1
  ext x
  exact invFourierTest_eq_localFourierTransform fc φ x

/-- The Fourier transform preserves the Bruhat--Schwartz space $S(K)$. -/
theorem fourierTest_mem (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TauCeti.localSchwartz K) :
    fourierTest fc φ ∈ TauCeti.localSchwartz K := by
  let e := (Homeomorph.funUnique (Fin 1) K).symm
  let μ1 : Measure (Fin 1 → K) := (TauCeti.localAddHaar K).map e
  have hμ1 : μ1.IsAddHaarMeasure :=
    (AddEquiv.funUnique (Fin 1) K).symm.isAddHaarMeasure_map
      (TauCeti.localAddHaar K) e.continuous e.symm.continuous
  obtain ⟨_, μ', _, hμ', _, hinv, _, _, _⟩ :=
    TauCeti.poonenTate_local_fourier_plancherel (F := K) (d := 1)
      fc.isSmoothUnitary unitBilin1_nondegenerate
  let c : ℝ≥0 := addHaarScalarFactor μ1 μ'
  have hμ1_eq : μ1 = (c : ℝ≥0∞) • μ' := isAddLeftInvariant_eq_smul_of_regular μ1 μ'
  have hφ1 : φ ∘ e.symm ∈ TauCeti.localSchwartz (Fin 1 → K) := by
    rw [TauCeti.localSchwartz_def] at hφ ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hφ e.symm
  have hF1 : TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ1 (φ ∘ e.symm) ∈
      TauCeti.localSchwartz (Fin 1 → K) := by
    have hsmul : TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ1 (φ ∘ e.symm) =
        (c : ℂ) • TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ' (φ ∘ e.symm) := by
      ext y
      rw [TauCeti.localFourierTransform_def, hμ1_eq, integral_smul_measure, Complex.real_smul]
      rfl
    rw [hsmul]
    exact (TauCeti.localSchwartz (Fin 1 → K)).smul_mem _ (hinv (φ ∘ e.symm) hφ1).2.1
  have hcomp : (TauCeti.localFourierTransform (-unitBilin1.flip) fc.χ μ1 (φ ∘ e.symm)) ∘ e ∈
      TauCeti.localSchwartz K := by
    rw [TauCeti.localSchwartz_def] at hF1 ⊢
    exact TauCeti.localSchwartz_comp_homeomorph hF1 e
  convert hcomp using 1
  ext ξ
  exact fourierTest_eq_localFourierTransform fc φ ξ

/-- Bundled Fourier transform $\mathcal{F} : S(K) \to S(K)$. -/
@[expose] noncomputable def fourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    TestSpace K :=
  ⟨fourierTest fc φ.1, fourierTest_mem fc φ.2⟩

@[simp]
theorem coe_fourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    (fourierTestElem fc φ : K → ℂ) = fourierTest fc φ.1 := rfl

/-- Bundled inverse Fourier transform $\mathcal{F}^{-1} : S(K) \to S(K)$. -/
@[expose] noncomputable def invFourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    TestSpace K :=
  ⟨invFourierTest fc φ.1, invFourierTest_mem fc φ.2⟩

@[simp]
theorem coe_invFourierTestElem (fc : FundamentalChar K) (φ : TestSpace K) :
    (invFourierTestElem fc φ : K → ℂ) = invFourierTest fc φ.1 := rfl

/-- Embedding of a locally integrable function $f : K \to \mathbb{C}$ into $S'(K)$ via
$\langle \Lambda_f, \phi \rangle = \int_K f(x)\,\phi(x)\,dx$. -/
@[expose] noncomputable def ofLocallyIntegrable (f : K → ℂ)
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K)) : DistributionSpace K where
  toFun := fun φ ↦ ∫ x, f x * φ.1 x ∂(TauCeti.localAddHaar K)
  map_add' := fun φ ψ ↦ by
    have hφ := TauCeti.mem_localSchwartz_iff.mp φ.2
    have hψ := TauCeti.mem_localSchwartz_iff.mp ψ.2
    have hi1 : Integrable (fun x ↦ f x * φ.1 x) (TauCeti.localAddHaar K) := by
      simpa [smul_eq_mul, mul_comm] using
        hf.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have hi2 : Integrable (fun x ↦ f x * ψ.1 x) (TauCeti.localAddHaar K) := by
      simpa [smul_eq_mul, mul_comm] using
        hf.integrable_smul_left_of_hasCompactSupport hψ.1.continuous hψ.2
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add hi1 hi2
  map_smul' := fun c φ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul : (fun x : K ↦ f x * (c * φ.1 x)) = fun x ↦ c * (f x * φ.1 x) := by
      ext x; ring
    rw [hmul]
    exact integral_const_mul c _

theorem ofLocallyIntegrable_apply (f : K → ℂ)
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K)) (φ : TestSpace K) :
    ofLocallyIntegrable f hf φ = ∫ x, f x * φ.1 x ∂(TauCeti.localAddHaar K) := rfl

/-- Distributional Fourier transform $\langle \widehat{u}, \phi \rangle =
\langle u, \widehat{\phi} \rangle$. -/
@[expose] noncomputable def fourierDist (fc : FundamentalChar K) (u : DistributionSpace K) :
    DistributionSpace K where
  toFun := fun φ ↦ u (fourierTestElem fc φ)
  map_add' := fun φ₁ φ₂ ↦ by
    have heq : fourierTestElem fc (φ₁ + φ₂) =
        fourierTestElem fc φ₁ + fourierTestElem fc φ₂ := by
      ext ξ
      dsimp only [fourierTestElem, fourierTest, Submodule.coe_add, Pi.add_apply]
      simp_rw [add_mul]
      have h1 := TauCeti.mem_localSchwartz_iff.mp φ₁.2
      have h2 := TauCeti.mem_localSchwartz_iff.mp φ₂.2
      have hc : Continuous (fun x : K ↦ star (fc.χ (ξ * x))) :=
        continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
      exact integral_add
        ((h1.1.continuous.mul hc).integrable_of_hasCompactSupport h1.2.mul_right)
        ((h2.1.continuous.mul hc).integrable_of_hasCompactSupport h2.2.mul_right)
    rw [heq, map_add]
  map_smul' := fun c φ ↦ by
    have heq : fourierTestElem fc (c • φ) = c • fourierTestElem fc φ := by
      ext ξ
      dsimp only [fourierTestElem, fourierTest, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc]
      exact integral_const_mul c _
    rw [heq, map_smul, RingHom.id_apply]

@[simp]
theorem fourierDist_apply (fc : FundamentalChar K) (u : DistributionSpace K) (φ : TestSpace K) :
    fourierDist fc u φ = u (fourierTestElem fc φ) := rfl

/-- Distributional inverse Fourier transform $\langle \widecheck{u}, \psi \rangle =
\langle u, \widecheck{\psi} \rangle$. -/
@[expose] noncomputable def invFourierDist (fc : FundamentalChar K) (u : DistributionSpace K) :
    DistributionSpace K where
  toFun := fun ψ ↦ u (invFourierTestElem fc ψ)
  map_add' := fun ψ₁ ψ₂ ↦ by
    have heq : invFourierTestElem fc (ψ₁ + ψ₂) =
        invFourierTestElem fc ψ₁ + invFourierTestElem fc ψ₂ := by
      ext x
      dsimp only [invFourierTestElem, invFourierTest, Submodule.coe_add, Pi.add_apply]
      simp_rw [add_mul]
      have h1 := TauCeti.mem_localSchwartz_iff.mp ψ₁.2
      have h2 := TauCeti.mem_localSchwartz_iff.mp ψ₂.2
      have hc : Continuous (fun ξ : K ↦ fc.χ (x * ξ)) :=
        fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
      exact integral_add
        ((h1.1.continuous.mul hc).integrable_of_hasCompactSupport h1.2.mul_right)
        ((h2.1.continuous.mul hc).integrable_of_hasCompactSupport h2.2.mul_right)
    rw [heq, map_add]
  map_smul' := fun c ψ ↦ by
    have heq : invFourierTestElem fc (c • ψ) = c • invFourierTestElem fc ψ := by
      ext x
      dsimp only [invFourierTestElem, invFourierTest, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc]
      exact integral_const_mul c _
    rw [heq, map_smul, RingHom.id_apply]

@[simp]
theorem invFourierDist_apply (fc : FundamentalChar K) (u : DistributionSpace K) (ψ : TestSpace K) :
    invFourierDist fc u ψ = u (invFourierTestElem fc ψ) := rfl

/-- Dilation of a distribution $u \in S'(K)$ by $\mathfrak{p}^{-k}$ ($k \in \mathbb{Z}$):
$\langle T_k u, \phi \rangle = q^{-k} \langle u, D_{\mathfrak{p}^k} \phi \rangle$. -/
@[expose] noncomputable def dilateDist (ϖ : Kˣ) (k : ℤ) (u : DistributionSpace K) :
    DistributionSpace K where
  toFun := fun φ ↦ ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) * u (dilateTest ϖ k φ)
  map_add' := fun φ₁ φ₂ ↦ by
    have heq : dilateTest ϖ k (φ₁ + φ₂) = dilateTest ϖ k φ₁ + dilateTest ϖ k φ₂ := by
      ext x; simp
    rw [heq, map_add, mul_add]
  map_smul' := fun c φ ↦ by
    have heq : dilateTest ϖ k (c • φ) = c • dilateTest ϖ k φ := by
      ext x; simp
    rw [heq, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem dilateDist_apply (ϖ : Kˣ) (k : ℤ) (u : DistributionSpace K) (φ : TestSpace K) :
    dilateDist ϖ k u φ = ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) * u (dilateTest ϖ k φ) := rfl

end FourierTransforms

/-! ### Pointwise $p$-Type Derivatives and Integrals (`Section 2.3`) -/

section PTypeCalculus

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Pointwise existence of the $\alpha$-order $p$-type derivative $f^{\langle \alpha \rangle}(x)$
(`Definition 2.4`). -/
@[expose] def HasPTypeDeriv (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) : Prop :=
  (∀ ξ : K, Integrable (fun t ↦ ((japaneseBracket K ξ ^ α : ℝ) : ℂ) * f t *
    star (fc.χ (ξ * (t - x)))) (TauCeti.localAddHaar K)) ∧
  Integrable (fun ξ ↦ ∫ t, ((japaneseBracket K ξ ^ α : ℝ) : ℂ) * f t *
    star (fc.χ (ξ * (t - x))) ∂(TauCeti.localAddHaar K)) (TauCeti.localAddHaar K)

/-- The pointwise $\alpha$-order $p$-type derivative
$f^{\langle \alpha \rangle}(x) = T_{\langle \cdot \rangle^\alpha} f(x)$ (`Definition 2.4`). -/
@[expose] noncomputable def pTypeDeriv (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) : ℂ :=
  ∫ ξ, (∫ t, ((japaneseBracket K ξ ^ α : ℝ) : ℂ) * f t *
    star (fc.χ (ξ * (t - x))) ∂(TauCeti.localAddHaar K)) ∂(TauCeti.localAddHaar K)

theorem pTypeDeriv_def (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) :
    pTypeDeriv fc α f x = ∫ ξ, (∫ t, ((japaneseBracket K ξ ^ α : ℝ) : ℂ) * f t *
      star (fc.χ (ξ * (t - x))) ∂(TauCeti.localAddHaar K)) ∂(TauCeti.localAddHaar K) := rfl

/-- Pointwise existence of the $\alpha$-order $p$-type integral $f_{\langle \alpha \rangle}(x)$
(`Definition 2.5`). -/
@[expose] def HasPTypeIntegral (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) : Prop :=
  HasPTypeDeriv fc (-α) f x

/-- The pointwise $\alpha$-order $p$-type integral
$f_{\langle \alpha \rangle}(x) = T_{\langle \cdot \rangle^{-\alpha}} f(x)$ (`Definition 2.5`). -/
@[expose] noncomputable def pTypeIntegral (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) :
    ℂ :=
  pTypeDeriv fc (-α) f x

theorem pTypeIntegral_def (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x : K) :
    pTypeIntegral fc α f x = pTypeDeriv fc (-α) f x := rfl

end PTypeCalculus

/-! ### Dyadic Partitions of Unity, Littlewood--Paley Operators, and Besov Spaces -/

section DyadicAndBesov

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical non-homogeneous dyadic partition of unity on $\Gamma \cong K$:
$\phi_0 = \mathbf{1}_{\mathfrak{P}^0}$ and $\phi_j = \mathbf{1}_{\mathfrak{P}^{-j} \setminus
\mathfrak{P}^{-(j-1)}}$ for $j \ge 1$ (`Section 2.4`). -/
@[expose] noncomputable def canonicalDyadic (j : ℕ) : K → ℂ :=
  match j with
  | 0 => (TauCeti.valuationBall K 0).indicator 1
  | n + 1 => (TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))).indicator 1

theorem canonicalDyadic_zero :
    canonicalDyadic K 0 = (TauCeti.valuationBall K 0).indicator 1 := rfl

theorem canonicalDyadic_succ (n : ℕ) :
    canonicalDyadic K (n + 1) = (TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))).indicator 1 := rfl

/-- Each canonical dyadic function $\phi_j$ belongs to the test function space $S(K)$. -/
theorem canonicalDyadic_mem_testSpace (j : ℕ) :
    canonicalDyadic K j ∈ TauCeti.localSchwartz K := by
  cases j with
  | zero =>
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen
      (isCompact_valuationBall 0) (isOpen_valuationBall 0) 1
  | succ n =>
    have hsphere_eq : TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) =
        TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ)) \
          TauCeti.valuationBall K (-(n : ℤ)) := by
      rw [TauCeti.valuationSphere_eq_sdiff]; congr 1; push_cast; ring
    refine TauCeti.localSchwartz_indicator_isCompact_isOpen ?_ ?_ 1
    · rw [hsphere_eq]
      exact (isCompact_valuationBall _).diff (isOpen_valuationBall _)
    · rw [hsphere_eq]
      exact (isOpen_valuationBall _).sdiff (isCompact_valuationBall _).isClosed

/-- Bundled element of `TestSpace K` corresponding to `canonicalDyadic K j`. -/
@[expose] noncomputable def canonicalDyadicElem (j : ℕ) : TestSpace K :=
  ⟨canonicalDyadic K j, canonicalDyadic_mem_testSpace K j⟩

@[simp]
theorem coe_canonicalDyadicElem (j : ℕ) :
    (canonicalDyadicElem K j : K → ℂ) = canonicalDyadic K j := rfl

section BesovAndMultipliers

variable {K} [MeasurableSpace K] [BorelSpace K]

/-- Admissible dyadic partition of unity family $A(\Gamma)$ (`Definition 2.8`). -/
@[expose] def IsAdmissibleDyadic (fc : FundamentalChar K) (φ : ℕ → TestSpace K) : Prop :=
  (tsupport (φ 0).1 ⊆ {ξ : K | localAbs K ξ < residueCard K}) ∧
  (∀ j : ℕ, 1 ≤ j → tsupport (φ j).1 ⊆
    {ξ : K | residueCard K ^ ((j : ℤ) - 1) < localAbs K ξ ∧
      localAbs K ξ < residueCard K ^ ((j : ℤ) + 1)}) ∧
  (∀ ξ : K, HasSum (fun j : ℕ ↦ (φ j).1 ξ) 1) ∧
  (∀ s : ℝ, 0 < s → ∃ c > 0, ∀ (j : ℕ) (x : K),
    HasPTypeDeriv fc s (invFourierTest fc (φ j).1) x ∧
    ‖pTypeDeriv fc s (invFourierTest fc (φ j).1) x‖ ≤
      c * residueCard K ^ (-(j : ℝ) + (j : ℝ) * s))

/-- The Littlewood--Paley operator $\Delta_j : S(K) \to S(K)$ on test functions
(`Definition 2.9`). -/
@[expose] noncomputable def lpProjTest (fc : FundamentalChar K) (j : ℕ) (φ : TestSpace K) :
    TestSpace K :=
  invFourierTestElem fc
    (mulLocallyConstantTest
      (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1
      (fourierTestElem fc φ))

/-- The Littlewood--Paley operator $\Delta_j : S'(K) \to S'(K)$ on distributions
(`Definition 2.9`). -/
@[expose] noncomputable def lpProjDist (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K) :
    DistributionSpace K :=
  invFourierDist fc
    (mulDist
      (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1
      (fourierDist fc u))

theorem lpProjDist_apply (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K)
    (ψ : TestSpace K) :
    lpProjDist fc j u ψ =
      u (fourierTestElem fc
        (mulLocallyConstantTest
          (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1
          (invFourierTestElem fc ψ))) := rfl

/-- The smooth function representative $(\Delta_j u)(x) = \langle u, t \mapsto
\widecheck{\phi}_j(x - t) \rangle$ of the $j$-th Littlewood--Paley projection of a distribution
$u \in S'(K)$ (`Definition 2.9`). -/
@[expose] noncomputable def lpProjFn (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K)
    (x : K) : ℂ :=
  u (translateTest x (invFourierTestElem fc (canonicalDyadicElem K j)))

theorem lpProjFn_def (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K) (x : K) :
    lpProjFn fc j u x =
      u (translateTest x (invFourierTestElem fc (canonicalDyadicElem K j))) := rfl

/-- Reciprocal exponent $1/r \in [0, \infty)$ for $r \in (0, \infty]$ (with $1/\infty = 0$). -/
@[expose] noncomputable def invParam (r : ℝ≥0∞) : ℝ := r⁻¹.toReal

theorem invParam_def (r : ℝ≥0∞) : invParam r = r⁻¹.toReal := rfl

@[simp]
theorem invParam_top : invParam ⊤ = 0 := by simp [invParam_def]

/-- The critical smoothness index $\sigma_r = \max(\frac{1}{r} - 1, 0)$ for $r \in (0, \infty]$. -/
@[expose] noncomputable def sigmaCrit (r : ℝ≥0∞) : ℝ := max (invParam r - 1) 0

theorem sigmaCrit_def (r : ℝ≥0∞) : sigmaCrit r = max (invParam r - 1) 0 := rfl

theorem sigmaCrit_nonneg (r : ℝ≥0∞) : 0 ≤ sigmaCrit r := le_max_right _ 0

/-- The multiplier regularity threshold $\frac{1}{\min(r, 1)} - \frac{1}{2}$. -/
@[expose] noncomputable def multiplierThreshold (r : ℝ≥0∞) : ℝ := invParam (min r 1) - 1 / 2

theorem multiplierThreshold_def (r : ℝ≥0∞) :
    multiplierThreshold r = invParam (min r 1) - 1 / 2 := rfl

/-- Identity $\frac{1}{\min(r, 1)} - \frac{1}{2} = \sigma_r + \frac{1}{2}$ for all
$0 < r \le \infty$. -/
theorem multiplierThreshold_eq_sigmaCrit_add_half {r : ℝ≥0∞} (hr : 0 < r) :
    multiplierThreshold r = sigmaCrit r + 1 / 2 := by
  rw [multiplierThreshold_def, sigmaCrit_def, invParam_def, invParam_def]
  by_cases hr1 : r ≤ 1
  · have hmin : min r 1 = r := min_eq_left hr1
    have hge1 : 1 ≤ r⁻¹.toReal := by
      have hinv1 : (1 : ℝ≥0∞) ≤ r⁻¹ := ENNReal.one_le_inv.mpr hr1
      have htop : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hr.ne'
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hinv1
    rw [hmin, max_eq_left (by linarith)]
    ring
  · push Not at hr1
    have hmin : min r 1 = 1 := min_eq_right hr1.le
    have hle1 : r⁻¹.toReal ≤ 1 := by
      have hinv1 : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr1.le
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hinv1)
        ENNReal.one_ne_top).mpr hinv1
    rw [hmin, inv_one, ENNReal.toReal_one, max_eq_right (by linarith)]
    ring

/-- The extended Besov quasi-norm
$\|u\|_{B_{rt}^s(K)} = \| (q^{sj} \|\Delta_j u\|_{L^r(K)})_{j \in \mathbb{N}_0} \|_{\ell^t}$
for $0 < r, t \le \infty$ and $s \in \mathbb{R}$. -/
@[expose] noncomputable def besovENorm (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (u : DistributionSpace K) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm
    (fun j : ℕ ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
      MeasureTheory.eLpNorm (lpProjFn fc j u) r (TauCeti.localAddHaar K))
    t Measure.count

theorem besovENorm_def (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (u : DistributionSpace K) :
    besovENorm fc s r t u = MeasureTheory.eLpNorm
      (fun j : ℕ ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        MeasureTheory.eLpNorm (lpProjFn fc j u) r (TauCeti.localAddHaar K))
      t Measure.count := rfl

/-- Membership $u \in B_{rt}^s(K)$ (`Definition 2.11`): $u \in S'(K)$ with finite Besov
quasi-norm $\|u\|_{B_{rt}^s(K)} < \infty$. -/
@[expose] def MemBesov (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (u : DistributionSpace K) : Prop :=
  besovENorm fc s r t u < ⊤

theorem memBesov_def (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞) (u : DistributionSpace K) :
    MemBesov fc s r t u = (besovENorm fc s r t u < ⊤) := rfl

/-- The real-valued Besov quasi-norm $\|u\|_{B_{rt}^s(K)}$ for $u \in B_{rt}^s(K)$. -/
@[expose] noncomputable def besovNorm (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (u : DistributionSpace K) : ℝ :=
  (besovENorm fc s r t u).toReal

theorem besovNorm_def (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (u : DistributionSpace K) :
    besovNorm fc s r t u = (besovENorm fc s r t u).toReal := rfl

/-- Band-limited test functions $S^\Omega(K) = \{\phi \in S(K) : \mathrm{supp}\,\mathcal{F}\phi
\subseteq \Omega\}$ (`Definition 2.13`). -/
@[expose] def BandLimitedTest (fc : FundamentalChar K) (Ω : Set K) : Set (TestSpace K) :=
  {φ : TestSpace K | tsupport (fourierTest fc φ.1) ⊆ Ω}

/-- Band-limited $L^r$ distributions $L_r^\Omega(K)$ (`Definition 2.13`): distributions
$u \in S'(K)$ with $\mathrm{supp}\,\mathcal{F}u \subseteq \Omega$ represented by a locally
integrable function $f \in L^r(K)$. -/
@[expose] def BandLimitedLr (fc : FundamentalChar K) (Ω : Set K) (r : ℝ≥0∞)
    (u : DistributionSpace K) : Prop :=
  ∃ (f : K → ℂ) (hf : LocallyIntegrable f (TauCeti.localAddHaar K)),
    u = ofLocallyIntegrable f hf ∧
    MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K) < ⊤ ∧
    ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω → u (fourierTestElem fc φ) = 0

/-- The extended $H^s_2(K)$ Sobolev norm $\|\langle \cdot \rangle^s \widehat{M}\|_{L^2(K)}$ for a
measurable Fourier transform $\widehat{M} : K \to \mathbb{C}$. -/
@[expose] noncomputable def sobolevH2ENorm (s : ℝ) (mHat : K → ℂ) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (fun ξ : K ↦ ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * mHat ξ)
    2 (TauCeti.localAddHaar K)

theorem sobolevH2ENorm_def (s : ℝ) (mHat : K → ℂ) :
    sobolevH2ENorm s mHat =
      MeasureTheory.eLpNorm (fun ξ : K ↦ ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * mHat ξ)
        2 (TauCeti.localAddHaar K) := rfl

/-- The real-valued $H^s_2(K)$ Sobolev norm $\|M \mid H^s_2\|$. -/
@[expose] noncomputable def sobolevH2Norm (s : ℝ) (mHat : K → ℂ) : ℝ :=
  (sobolevH2ENorm s mHat).toReal

theorem sobolevH2Norm_def (s : ℝ) (mHat : K → ℂ) :
    sobolevH2Norm s mHat = (sobolevH2ENorm s mHat).toReal := rfl

end BesovAndMultipliers

end DyadicAndBesov

end Papers.arxiv_2111_10741
