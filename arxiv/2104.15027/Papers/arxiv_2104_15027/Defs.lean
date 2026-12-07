module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# System Model, Distributed Precoding, and Team MMSE Definitions

Core mathematical carriers, channel and signal definitions, distributed CSIT information
subfields, hardening and genie-CSIR rate functionals, team minimum mean-square error (TMMSE)
objectives, and quadratic-team stationarity predicates for `arXiv:2104.15027v2`.

## Main declarations

* `Papers.arxiv_2104_15027.matVec`, `Papers.arxiv_2104_15027.frobeniusNormSq`,
  `Papers.arxiv_2104_15027.intervalLeftProd`, `Papers.arxiv_2104_15027.leftMatrixProd`,
  `Papers.arxiv_2104_15027.prefixLeftProd`
* `Papers.arxiv_2104_15027.mimoChannelLaw`, `Papers.arxiv_2104_15027.precodedSignal`,
  `Papers.arxiv_2104_15027.infoSubfield`, `Papers.arxiv_2104_15027.IsLocalPrecoder`,
  `Papers.arxiv_2104_15027.IsTeamPrecoder`
* `Papers.arxiv_2104_15027.complexVarENNReal`, `Papers.arxiv_2104_15027.hardeningSINR`,
  `Papers.arxiv_2104_15027.hardeningRate`, `Papers.arxiv_2104_15027.coherentRateUpperBound`,
  `Papers.arxiv_2104_15027.hardeningRateRegion`, `Papers.arxiv_2104_15027.weakParetoBoundary`
* `Papers.arxiv_2104_15027.weightSimplex`, `Papers.arxiv_2104_15027.mseENNReal`,
  `Papers.arxiv_2104_15027.mseObjective`, `Papers.arxiv_2104_15027.IsTeamOptimal`,
  `Papers.arxiv_2104_15027.quadraticTeamCost`, `Papers.arxiv_2104_15027.stationarityResidual`,
  `Papers.arxiv_2104_15027.IsStationaryLinear`, `Papers.arxiv_2104_15027.IsStationaryGradient`,
  `Papers.arxiv_2104_15027.HasBlockGramL2`

## Source correspondence

* `ms.tex` (`arXiv:2104.15027v2`):
  * Notation (`ms.tex:76`): `frobeniusNormSq`, `intervalLeftProd`, `leftMatrixProd`,
    `prefixLeftProd`.
  * Section II (`ms.tex:78-116`, Eq. (2), Eq. (3), Eq. (4)): `mimoChannelLaw`, `precodedSignal`,
    `infoSubfield`, `IsLocalPrecoder`, `IsTeamPrecoder`, `hardeningSINR`, `hardeningRate`,
    `coherentRateUpperBound`, `avgTransmitPower`, `hardeningRateRegion`, `weakParetoBoundary`.
  * Section III (`ms.tex:117-199`, Eq. (5), Eq. (7), Definition 1 / Eq. (8), Eq. (9)):
    `weightSimplex`, `perUserPower`, `weightedChannel`, `mseIntegrand`, `mseENNReal`,
    `mseObjective`, `HasFiniteMSE`, `IsTeamOptimal`, `gramBlock`, `fullGramMatrix`,
    `quadraticTeamCost`, `condQuadraticFunctional`, `IsStationaryGradient`,
    `stationarityResidual`, `IsStationaryLinear`, `HasBlockGramL2`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for formalization notes and genuine-carrier
counterexamples on unqualified sign/power-equality hypotheses in Theorem 1 (`ms.tex:131`)
and unqualified block-summand integrability in Theorem 3, Lemma 5, and Lemma 1
(`ms.tex:179`, `ms.tex:550`, `ms.tex:187`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2104_15027

/-! ### Euclidean Vector, Frobenius Norm, and Left Matrix Product Conventions -/

section LinearAlgebraDefs

/-- Matrix-vector action on complex Euclidean `L²` space `EuclideanSpace ℂ m`. -/
noncomputable def matVec {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

theorem matVec_def {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    matVec A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by rfl

@[simp]
theorem matVec_apply {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n)
    (i : m) : matVec A v i = ∑ j, A i j * v j := by rfl

@[simp]
theorem ofLp_matVec {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (matVec A v).ofLp = A *ᵥ v.ofLp := by rfl

@[simp]
theorem matVec_zero_right {m n : Type*} [Fintype n] (A : Matrix m n ℂ) :
    matVec A 0 = 0 := by
  ext i
  simp

@[simp]
theorem matVec_zero_left {m n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    matVec (0 : Matrix m n ℂ) v = 0 := by
  ext i
  simp

@[simp]
theorem matVec_one {n : Type*} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℂ n) :
    matVec (1 : Matrix n n ℂ) v = v := by
  ext i
  simp [Matrix.one_apply]

@[simp]
theorem matVec_add {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (u v : EuclideanSpace ℂ n) : matVec A (u + v) = matVec A u + matVec A v := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem matVec_sub {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (u v : EuclideanSpace ℂ n) : matVec A (u - v) = matVec A u - matVec A v := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem matVec_neg {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : matVec A (-v) = -matVec A v := by
  ext i
  simp

@[simp]
theorem matVec_smul {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (c : ℂ)
    (v : EuclideanSpace ℂ n) : matVec A (c • v) = c • matVec A v := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem matVec_add_left {m n : Type*} [Fintype n] (A B : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : matVec (A + B) v = matVec A v + matVec B v := by
  ext i
  simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem matVec_sub_left {m n : Type*} [Fintype n] (A B : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : matVec (A - B) v = matVec A v - matVec B v := by
  ext i
  simp [sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem matVec_mul {l m n : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℂ)
    (B : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    matVec (A * B) v = matVec A (matVec B v) := by
  ext i
  simp only [matVec_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Adjointness of `matVec` for the complex Euclidean inner product:
`inner ℂ u (matVec A v) = inner ℂ (matVec Aᴴ u) v`. -/
theorem inner_matVec_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    inner ℂ u (matVec A v) = inner ℂ (matVec Aᴴ u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, Matrix.conjTranspose_apply,
    map_sum, map_mul, starRingEnd_apply, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjointness of `matVec` in the first slot:
`inner ℂ (matVec A u) v = inner ℂ u (matVec Aᴴ v)`. -/
theorem inner_matVec_left {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (u : EuclideanSpace ℂ n) (v : EuclideanSpace ℂ m) :
    inner ℂ (matVec A u) v = inner ℂ u (matVec Aᴴ v) := by
  rw [inner_matVec_right, Matrix.conjTranspose_conjTranspose]

/-- Standard basis vector `e_k` in `EuclideanSpace ℂ (Fin K)`. -/
noncomputable def stdBasisVec (K : ℕ) (k : Fin K) : EuclideanSpace ℂ (Fin K) :=
  EuclideanSpace.single k 1

theorem stdBasisVec_def (K : ℕ) (k : Fin K) :
    stdBasisVec K k = EuclideanSpace.single k 1 := by rfl

@[simp]
theorem stdBasisVec_apply (K : ℕ) (k j : Fin K) :
    stdBasisVec K k j = if j = k then 1 else 0 := by
  simp [stdBasisVec]

@[simp]
theorem norm_stdBasisVec (K : ℕ) (k : Fin K) : ‖stdBasisVec K k‖ = 1 := by
  simp [stdBasisVec]

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i, j} ‖A_{i, j}‖^2` of a complex matrix. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by rfl

@[simp]
theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobeniusNormSq]

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Left-ordered matrix product over the half-open index interval `[a, b)`, multiplying higher
indices on the left: `A (b - 1) * ⋯ * A a`, and `1` when `b ≤ a`. -/
def intervalLeftProd {m : Type*} [Fintype m] [DecidableEq m] (A : ℕ → Matrix m m ℂ)
    (a : ℕ) : ℕ → Matrix m m ℂ
  | 0 => 1
  | b + 1 => if b < a then 1 else A b * intervalLeftProd A a b

@[simp]
theorem intervalLeftProd_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix m m ℂ) (a : ℕ) : intervalLeftProd A a 0 = 1 := by rfl

theorem intervalLeftProd_of_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix m m ℂ) {a b : ℕ} (h : b ≤ a) : intervalLeftProd A a b = 1 := by
  cases b with
  | zero => rfl
  | succ b => simp [intervalLeftProd, Nat.lt_of_succ_le h]

@[simp]
theorem intervalLeftProd_self {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix m m ℂ) (a : ℕ) : intervalLeftProd A a a = 1 :=
  intervalLeftProd_of_le A le_rfl

theorem intervalLeftProd_succ_of_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix m m ℂ) {a b : ℕ} (h : a ≤ b) :
    intervalLeftProd A a (b + 1) = A b * intervalLeftProd A a b := by
  simp [intervalLeftProd, Nat.not_lt.mpr h]

/-- Inclusive left-ordered matrix product `∏_{i=l'}^{l} A_i := A_l A_{l-1} ⋯ A_{l'}` for
`l' ≤ l`, with value `I` for `l < l'` (`ms.tex:76`). -/
def leftMatrixProd {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) (l' l : ℕ) : Matrix m m ℂ :=
  if l < l' then 1
  else intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ else 1) l' (l + 1)

theorem leftMatrixProd_def {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) (l' l : ℕ) :
    leftMatrixProd A l' l =
      if l < l' then 1
      else intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ else 1) l' (l + 1) := by rfl

@[simp]
theorem leftMatrixProd_of_lt {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) {l' l : ℕ} (h : l < l') :
    leftMatrixProd A l' l = 1 := by
  simp [leftMatrixProd, h]

/-- Prefix left matrix product `∏_{i < l} A_i = A_{l-1} ⋯ A_0` over `0 ≤ i < l` in `Fin L`,
corresponding to the 1-indexed product `∏_{i=1}^{l-1} A_i` in `ms.tex:316`. -/
def prefixLeftProd {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) (l : ℕ) : Matrix m m ℂ :=
  intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ else 1) 0 l

theorem prefixLeftProd_def {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) (l : ℕ) :
    prefixLeftProd A l =
      intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ else 1) 0 l := by rfl

@[simp]
theorem prefixLeftProd_zero {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) : prefixLeftProd A 0 = 1 := by rfl

theorem prefixLeftProd_succ {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) {l : ℕ} (hl : l < L) :
    prefixLeftProd A (l + 1) = A ⟨l, hl⟩ * prefixLeftProd A l := by
  simp [prefixLeftProd, intervalLeftProd, hl]

end LinearAlgebraDefs

/-! ### Channel Model, Information Subfields, and Team Precoder Space -/

section PointwiseSystemDefs

variable {Ω : Type*} {L N K : ℕ}

/-- Downlink MIMO channel law `y = ∑_{l=1}^L H_l x_l + n` (`ms.tex:83`). -/
noncomputable def mimoChannelLaw (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (x : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (noise : Ω → EuclideanSpace ℂ (Fin K))
    (ω : Ω) : EuclideanSpace ℂ (Fin K) :=
  (∑ l, matVec (H l ω) (x l ω)) + noise ω

theorem mimoChannelLaw_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (x : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (noise : Ω → EuclideanSpace ℂ (Fin K))
    (ω : Ω) :
    mimoChannelLaw H x noise ω = (∑ l, matVec (H l ω) (x l ω)) + noise ω := by rfl

/-- Distributed linear precoded transmit signal `x_l = ∑_{k=1}^K t_{l, k} U_k` (`ms.tex:94`). -/
noncomputable def precodedSignal
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (U : Fin K → Ω → ℂ) (l : Fin L) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  ∑ k, U k ω • t k l ω

theorem precodedSignal_def (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (U : Fin K → Ω → ℂ) (l : Fin L) (ω : Ω) :
    precodedSignal t U l ω = ∑ k, U k ω • t k l ω := by rfl

/-- Action `H(ω) t(ω) = ∑_{l=1}^L H_l(ω) t_l(ω)` of the global channel on a distributed precoder
tuple `t`. -/
noncomputable def channelAction (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : EuclideanSpace ℂ (Fin K) :=
  ∑ l, matVec (H l ω) (t l ω)

theorem channelAction_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    channelAction H t ω = ∑ l, matVec (H l ω) (t l ω) := by rfl

@[simp]
theorem channelAction_zero (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) :
    channelAction H 0 ω = 0 := by
  simp [channelAction]

/-- Local conjugated channel row `g_{l, k} := H_lᴴ e_k` between TX `l` and RX `k` (`ms.tex:162`). -/
noncomputable def localChannelVec (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (l : Fin L) (k : Fin K) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  matVec (H l ω)ᴴ (stdBasisVec K k)

theorem localChannelVec_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (l : Fin L) (k : Fin K) (ω : Ω) :
    localChannelVec H l k ω = matVec (H l ω)ᴴ (stdBasisVec K k) := by rfl

@[simp]
theorem localChannelVec_apply (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (l : Fin L) (k : Fin K) (ω : Ω) (n : Fin N) :
    localChannelVec H l k ω n = star (H l ω k n) := by
  simp [localChannelVec]

/-- Effective scalar channel gain `g_kᴴ t = ∑_{l=1}^L g_{l, k}ᴴ t_l` at RX `k` (`ms.tex:103`). -/
noncomputable def effectiveGain (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : ℂ :=
  ∑ l, inner ℂ (localChannelVec H l k ω) (t l ω)

theorem effectiveGain_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    effectiveGain H k t ω = ∑ l, inner ℂ (localChannelVec H l k ω) (t l ω) := by rfl

@[simp]
theorem channelAction_apply_eq_effectiveGain (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) (k : Fin K) :
    channelAction H t ω k = effectiveGain H k t ω := by
  simp only [channelAction, effectiveGain, WithLp.ofLp_sum, Finset.sum_apply, ofLp_matVec,
    Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, localChannelVec_apply,
    starRingEnd_apply, star_star]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

@[simp]
theorem effectiveGain_zero (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (k : Fin K) (ω : Ω) :
    effectiveGain H k 0 ω = 0 := by
  simp [effectiveGain]

/-- Pointwise squared Euclidean norm `‖t(ω)‖^2 = ∑_{l=1}^L ‖t_l(ω)‖^2` of a distributed
precoder tuple `t`. -/
noncomputable def precoderNormSq (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : ℝ :=
  ∑ l, ‖t l ω‖ ^ 2

theorem precoderNormSq_def (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    precoderNormSq t ω = ∑ l, ‖t l ω‖ ^ 2 := by rfl

@[simp]
theorem precoderNormSq_zero (ω : Ω) :
    precoderNormSq (0 : Fin L → Ω → EuclideanSpace ℂ (Fin N)) ω = 0 := by
  simp [precoderNormSq]

theorem precoderNormSq_nonneg (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    0 ≤ precoderNormSq t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Information subfield `Σ_l ⊆ Σ` generated on `Ω` by the side-information variable `S_l`
available at TX `l` (`ms.tex:96`). -/
@[instance_reducible]
def infoSubfield {α : Type*} [MeasurableSpace α] (S_l : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap S_l inferInstance

theorem infoSubfield_def {α : Type*} [MeasurableSpace α] (S_l : Ω → α) :
    infoSubfield S_l = MeasurableSpace.comap S_l inferInstance := by rfl

end PointwiseSystemDefs

section MeasurableSystemDefs

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Finite fading power assumption `𝔼[‖H‖_F^2] < ∞` together with measurability of each local
channel matrix `H_l` (`ms.tex:88`). -/
def HasFiniteFadingPower (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) : Prop :=
  (∀ l, Measurable (H l)) ∧ ∀ l k n, MemLp (fun ω ↦ H l ω k n) 2 μ

theorem hasFiniteFadingPower_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) :
    HasFiniteFadingPower μ H =
      ((∀ l, Measurable (H l)) ∧ ∀ l k n, MemLp (fun ω ↦ H l ω k n) 2 μ) := by rfl

/-- Mutual independence of the channel entries across TX-RX pairs (`ms.tex:87`). -/
def HasIndependentTxRxSubmatrices (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) : Prop :=
  iIndepFun (fun p : Fin L × Fin K ↦ fun ω (n : Fin N) ↦ H p.1 ω p.2 n) μ

theorem hasIndependentTxRxSubmatrices_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) :
    HasIndependentTxRxSubmatrices μ H =
      iIndepFun (fun p : Fin L × Fin K ↦ fun ω (n : Fin N) ↦ H p.1 ω p.2 n) μ := by rfl

theorem infoSubfield_le {α : Type*} [MeasurableSpace α] {S_l : Ω → α} (hS : Measurable S_l) :
    infoSubfield S_l ≤ ‹MeasurableSpace Ω› :=
  hS.comap_le

/-- Membership in the local precoder space `𝒯_l` of square-integrable `Σ_l`-measurable functions
`Ω → ℂ^N` (`ms.tex:96`). -/
def IsLocalPrecoder {α : Type*} [MeasurableSpace α] (μ : Measure Ω) (S_l : Ω → α)
    (t_l : Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  StronglyMeasurable[infoSubfield S_l] t_l ∧ MemLp t_l 2 μ

theorem isLocalPrecoder_def {α : Type*} [MeasurableSpace α] (μ : Measure Ω) (S_l : Ω → α)
    (t_l : Ω → EuclideanSpace ℂ (Fin N)) :
    IsLocalPrecoder μ S_l t_l =
      (StronglyMeasurable[infoSubfield S_l] t_l ∧ MemLp t_l 2 μ) := by rfl

@[simp]
theorem isLocalPrecoder_iff {α : Type*} [MeasurableSpace α] {μ : Measure Ω} {S_l : Ω → α}
    {t_l : Ω → EuclideanSpace ℂ (Fin N)} :
    IsLocalPrecoder μ S_l t_l ↔ StronglyMeasurable[infoSubfield S_l] t_l ∧ MemLp t_l 2 μ := by
  rfl

/-- Membership in the product team precoder space `𝒯 := ∏_{l=1}^L 𝒯_l` (`ms.tex:98`). -/
def IsTeamPrecoder {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ l, IsLocalPrecoder μ (S l) (t l)

theorem isTeamPrecoder_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsTeamPrecoder μ S t = ∀ l, IsLocalPrecoder μ (S l) (t l) := by rfl

@[simp]
theorem isTeamPrecoder_iff {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω}
    {S : ∀ l, Ω → α l} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} :
    IsTeamPrecoder μ S t ↔ ∀ l, IsLocalPrecoder μ (S l) (t l) := by rfl

/-- Entrywise Bochner expectation `𝔼[M]` of a random complex matrix `M : Ω → Matrix r c ℂ`. -/
noncomputable def matrixExpectation {r c : Type*} (μ : Measure Ω)
    (M : Ω → Matrix r c ℂ) : Matrix r c ℂ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ

theorem matrixExpectation_def {r c : Type*} (μ : Measure Ω) (M : Ω → Matrix r c ℂ) :
    matrixExpectation μ M = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ := by rfl

@[simp]
theorem matrixExpectation_apply {r c : Type*} (μ : Measure Ω) (M : Ω → Matrix r c ℂ)
    (i : r) (j : c) : matrixExpectation μ M i j = ∫ ω, M ω i j ∂μ := by rfl

end MeasurableSystemDefs

section CondExpMatrixDefs

/-- Entrywise conditional expectation `𝔼[M | m]` of a random complex matrix `M : Ω → Matrix r c ℂ`
with respect to a sub-`σ`-algebra `m`. -/
noncomputable def condExpMatrix {Ω r c : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : @Measure Ω m₀) (M : Ω → Matrix r c ℂ) (ω : Ω) : Matrix r c ℂ :=
  Matrix.of fun i j ↦ MeasureTheory.condExp m μ (fun ω' ↦ M ω' i j) ω

theorem condExpMatrix_def {Ω r c : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : @Measure Ω m₀) (M : Ω → Matrix r c ℂ) (ω : Ω) :
    condExpMatrix m μ M ω =
      Matrix.of fun i j ↦ MeasureTheory.condExp m μ (fun ω' ↦ M ω' i j) ω := by rfl

@[simp]
theorem condExpMatrix_apply {Ω r c : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : @Measure Ω m₀) (M : Ω → Matrix r c ℂ) (ω : Ω) (i : r) (j : c) :
    condExpMatrix m μ M ω i j = MeasureTheory.condExp m μ (fun ω' ↦ M ω' i j) ω := by rfl

end CondExpMatrixDefs

/-! ### Performance Metrics, Achievable Rate Regions, and Weak Pareto Optimality -/

section RateDefs

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Complex scalar variance `Var[Z] = 𝔼[‖Z - 𝔼[Z]‖^2]` on `(Ω, μ)` (Bochner integral, exact
for `Z ∈ L²(μ)`). -/
noncomputable def complexVar (μ : Measure Ω) (Z : Ω → ℂ) : ℝ :=
  ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ

theorem complexVar_def (μ : Measure Ω) (Z : Ω → ℂ) :
    complexVar μ Z = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ := by rfl

theorem complexVar_nonneg (μ : Measure Ω) (Z : Ω → ℂ) : 0 ≤ complexVar μ Z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-nonnegative complex scalar variance `Var[Z] = ∫⁻ ‖Z - 𝔼[Z]‖^2 dμ ∈ [0, ∞]` on
`(Ω, μ)`. Equals `ENNReal.ofReal (complexVar μ Z)` for `Z ∈ L²(μ)` and `⊤` for measurable
`Z ∉ L²(μ)` on a finite measure space. -/
noncomputable def complexVarENNReal (μ : Measure Ω) (Z : Ω → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2) ∂μ

theorem complexVarENNReal_def (μ : Measure Ω) (Z : Ω → ℂ) :
    complexVarENNReal μ Z = ∫⁻ ω, ENNReal.ofReal (‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2) ∂μ := by rfl

/-- Downlink hardening SINR for RX `k` (`ms.tex:103`), evaluated via extended-nonnegative Lebesgue
integrals so that any active non-`L²` effective channel gain yields denominator `⊤` and SINR `0`
rather than Bochner-integral truncation. -/
noncomputable def hardeningSINR (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (p : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  let num : ℝ≥0∞ := ENNReal.ofReal (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2)
  let den : ℝ≥0∞ :=
    ENNReal.ofReal (p k) * complexVarENNReal μ (effectiveGain H k (t k)) +
      (∑ j ∈ Finset.univ.erase k,
        ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) + 1
  (num / den).toReal

theorem hardeningSINR_def (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (p : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    hardeningSINR μ H p t k =
      (ENNReal.ofReal (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
        (ENNReal.ofReal (p k) * complexVarENNReal μ (effectiveGain H k (t k)) +
          (∑ j ∈ Finset.univ.erase k,
            ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) +
          1)).toReal := by
  rfl

/-- Downlink hardening achievable ergodic rate bound `R_k^{hard}` in bits/channel-use
(`ms.tex:103`, Eq. (3)). -/
noncomputable def hardeningRate (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (p : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + hardeningSINR μ H p t k)

theorem hardeningRate_def (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (p : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    hardeningRate μ H p t k = Real.logb 2 (1 + hardeningSINR μ H p t k) := by rfl

/-- Optimistic genie-CSIR ergodic rate upper bound `R_k^{ub}` (`ms.tex:109`, Eq. (4)). -/
noncomputable def coherentRateUpperBound (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (p : Fin K → ℝ)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2 (1 + (p k * ‖effectiveGain H k (t k) ω‖ ^ 2) /
    ((∑ j ∈ Finset.univ.erase k, p j * ‖effectiveGain H k (t j) ω‖ ^ 2) + 1)) ∂μ

theorem coherentRateUpperBound_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (p : Fin K → ℝ)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    coherentRateUpperBound μ H p t k =
      ∫ ω, Real.logb 2 (1 + (p k * ‖effectiveGain H k (t k) ω‖ ^ 2) /
        ((∑ j ∈ Finset.univ.erase k, p j * ‖effectiveGain H k (t j) ω‖ ^ 2) + 1)) ∂μ := by rfl

/-- Long-term total average radiated transmit power `∑_{k=1}^K p_k 𝔼[‖t_k‖^2]` induced by
independent zero-mean message symbols `U_k ~ CN(0, p_k)` (`ms.tex:96, 113, 523`). -/
noncomputable def avgTransmitPower (μ : Measure Ω)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ) : ℝ :=
  ∑ k, p k * ∫ ω, precoderNormSq (t k) ω ∂μ

theorem avgTransmitPower_def (μ : Measure Ω)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ) :
    avgTransmitPower μ t p = ∑ k, p k * ∫ ω, precoderNormSq (t k) ω ∂μ := by rfl

/-- Downlink hardening achievable rate region `ℛ^{hard} ⊆ ℝ_+^K` under sum-power budget `Psum`
(`ms.tex:113`). -/
def hardeningRateRegion {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
    ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
      (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 ≤ p k) ∧
      avgTransmitPower μ t p ≤ Psum ∧ ∀ k, R k ≤ hardeningRate μ H p t k }

theorem hardeningRateRegion_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Psum : ℝ) :
    hardeningRateRegion μ S H Psum =
      { R | (∀ k, 0 ≤ R k) ∧
        ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
          (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 ≤ p k) ∧
          avgTransmitPower μ t p ≤ Psum ∧ ∀ k, R k ≤ hardeningRate μ H p t k } := by rfl

end RateDefs

section ParetoDefs

/-- Weak Pareto boundary `∂ℛ` of a maximization rate region `ℛ ⊆ ℝ^K`, consisting of feasible
rate tuples not strictly dominated in every coordinate (`ms.tex:113, 504`). -/
def weakParetoBoundary {ι : Type*} (ℛ : Set (ι → ℝ)) : Set (ι → ℝ) :=
  { R ∈ ℛ | ¬ ∃ R' ∈ ℛ, ∀ k, R k < R' k }

theorem weakParetoBoundary_def {ι : Type*} (ℛ : Set (ι → ℝ)) :
    weakParetoBoundary ℛ = { R ∈ ℛ | ¬ ∃ R' ∈ ℛ, ∀ k, R k < R' k } := by rfl

@[simp]
theorem mem_weakParetoBoundary_iff {ι : Type*} {ℛ : Set (ι → ℝ)} {R : ι → ℝ} :
    R ∈ weakParetoBoundary ℛ ↔ R ∈ ℛ ∧ ¬ ∃ R' ∈ ℛ, ∀ k, R k < R' k := by rfl

/-- Equivalence between `weakParetoBoundary` (maximization convention) and
`Multiobjective.IsWeaklyEfficient` applied to negated objectives `-R`. -/
theorem mem_weakParetoBoundary_iff_isWeaklyEfficient {ι : Type*} {ℛ : Set (ι → ℝ)}
    {R : ι → ℝ} :
    R ∈ weakParetoBoundary ℛ ↔ Multiobjective.IsWeaklyEfficient ℛ (fun r k ↦ -r k) R := by
  simp [weakParetoBoundary, Multiobjective.isWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff]

end ParetoDefs

/-! ### Team MMSE Criterion, Quadratic Teams, and Stationarity Conditions -/

section PointwiseTeamDefs

variable {Ω : Type*} {L N K : ℕ}

/-- Scaled weight simplex `𝒲 := {w ∈ ℝ_+^K | ∑_{k=1}^K w_k = K}` (`ms.tex:118`). -/
def weightSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  { w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = (K : ℝ) }

theorem weightSimplex_def (K : ℕ) :
    weightSimplex K = { w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = (K : ℝ) } := by rfl

@[simp]
theorem mem_weightSimplex_iff {w : Fin K → ℝ} :
    w ∈ weightSimplex K ↔ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = (K : ℝ) := by rfl

/-- Per-user normalized power parameter `P := P_{sum} / K` (`ms.tex:122`). -/
noncomputable def perUserPower (Psum : ℝ) (K : ℕ) : ℝ := Psum / (K : ℝ)

theorem perUserPower_def (Psum : ℝ) (K : ℕ) : perUserPower Psum K = Psum / (K : ℝ) := by rfl

/-- Diagonal square-root weight matrix `W^{1/2} = diag(√w_1, …, √w_K)` (`ms.tex:120, 122`). -/
noncomputable def weightSqrtMatrix (w : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (Real.sqrt (w k) : ℂ)

theorem weightSqrtMatrix_def (w : Fin K → ℝ) :
    weightSqrtMatrix w = Matrix.diagonal fun k ↦ (Real.sqrt (w k) : ℂ) := by rfl

/-- Weighted channel family `W^{1/2} H_l` reducing general weights `w` to `W = I`
(`ms.tex:124-126`, Remark 1). -/
noncomputable def weightedChannel (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin N) ℂ :=
  weightSqrtMatrix w * H l ω

theorem weightedChannel_def (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    weightedChannel w H l ω = weightSqrtMatrix w * H l ω := by rfl

/-- Pointwise nonnegative integrand `‖W^{1/2} H t_k - e_k‖^2 + ‖t_k‖^2 / P` of the team MMSE
objective (`ms.tex:120`, Eq. (5)). -/
noncomputable def mseIntegrand (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : ℝ :=
  ‖matVec (weightSqrtMatrix w) (channelAction H t ω) - stdBasisVec K k‖ ^ 2 +
    precoderNormSq t ω / P

theorem mseIntegrand_def (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    mseIntegrand w H P k t ω =
      ‖matVec (weightSqrtMatrix w) (channelAction H t ω) - stdBasisVec K k‖ ^ 2 +
        precoderNormSq t ω / P := by rfl

/-- Unit weight vector `w = (1, …, 1)` corresponding to `W = I` in Remark 1 (`ms.tex:125`). -/
def unitWeights (K : ℕ) : Fin K → ℝ := fun _ ↦ 1

@[simp]
theorem unitWeights_apply (K : ℕ) (k : Fin K) : unitWeights K k = 1 := by rfl

/-- `(l, j)`-th `N × N` block `Q_{l, j}` of `Q := Hᴴ H + P⁻¹ I`, given by
`H_lᴴ H_l + P⁻¹ I` for `j = l` and `H_lᴴ H_j` for `j ≠ l` (`ms.tex:162`). -/
noncomputable def gramBlock
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (l j : Fin L) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  if l = j then (H l ω)ᴴ * H l ω + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  else (H l ω)ᴴ * H j ω

theorem gramBlock_def
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (l j : Fin L) (ω : Ω) :
    gramBlock H P l j ω =
      if l = j then (H l ω)ᴴ * H l ω + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
      else (H l ω)ᴴ * H j ω := by rfl

@[simp]
theorem gramBlock_diag (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    gramBlock H P l l ω =
      (H l ω)ᴴ * H l ω + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp [gramBlock]

theorem gramBlock_offDiag (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    {l j : Fin L} (hlj : l ≠ j) (ω : Ω) :
    gramBlock H P l j ω = (H l ω)ᴴ * H j ω := by
  simp [gramBlock, hlj]

/-- Full `LN × LN` regularized channel Gram matrix `Q := Hᴴ H + P⁻¹ I` (`ms.tex:150`). -/
noncomputable def fullGramMatrix (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ :=
  Matrix.of fun p q ↦ gramBlock H P p.1 q.1 ω p.2 q.2

theorem fullGramMatrix_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    fullGramMatrix H P ω = Matrix.of fun p q ↦ gramBlock H P p.1 q.1 ω p.2 q.2 := by rfl

@[simp]
theorem fullGramMatrix_apply (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω)
    (p q : Fin L × Fin N) :
    fullGramMatrix H P ω p q = gramBlock H P p.1 q.1 ω p.2 q.2 := by rfl

/-- Pointwise quadratic team cost `c_k(H, t_{1, k}, …, t_{L, k}) := t_kᴴ Q t_k - 2 Re(g_kᴴ t_k) + 1`
(`ms.tex:148`, Eq. (7)). -/
noncomputable def quadraticTeamCost (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (ω : Ω) (t : Fin L → EuclideanSpace ℂ (Fin N)) : ℝ :=
  (∑ l, ∑ j, (inner ℂ (t l) (matVec (gramBlock H P l j ω) (t j))).re) -
    2 * (∑ l, inner ℂ (localChannelVec H l k ω) (t l)).re + 1

theorem quadraticTeamCost_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ)
    (k : Fin K) (ω : Ω) (t : Fin L → EuclideanSpace ℂ (Fin N)) :
    quadraticTeamCost H P k ω t =
      (∑ l, ∑ j, (inner ℂ (t l) (matVec (gramBlock H P l j ω) (t j))).re) -
        2 * (∑ l, inner ℂ (localChannelVec H l k ω) (t l)).re + 1 := by rfl

/-- Update `(t_{-l}, v)` replacing TX `l`'s component in a precoder profile (`ms.tex:156`). -/
def updatePrecoder (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (l : Fin L)
    (v : Ω → EuclideanSpace ℂ (Fin N)) : Fin L → Ω → EuclideanSpace ℂ (Fin N) :=
  Function.update t l v

@[simp]
theorem updatePrecoder_self (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (l : Fin L)
    (v : Ω → EuclideanSpace ℂ (Fin N)) : updatePrecoder t l v l = v := by
  simp [updatePrecoder]

@[simp]
theorem updatePrecoder_ne (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) {l j : Fin L}
    (v : Ω → EuclideanSpace ℂ (Fin N)) (h : j ≠ l) : updatePrecoder t l v j = t j := by
  simp [updatePrecoder, h]

end PointwiseTeamDefs

section MeasurableTeamDefs

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Extended-nonnegative team MMSE objective `𝔼[‖W^{1/2} H t_k - e_k‖^2 + ‖t_k‖^2 / P] ∈ ℝ≥0∞`,
avoiding totalized Bochner-integral defaults when a precoder in `𝒯` has infinite channel energy
(`ms.tex:120`, Eq. (5)). -/
noncomputable def mseENNReal (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (mseIntegrand w H P k t ω) ∂μ

theorem mseENNReal_def (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    mseENNReal μ w H P k t = ∫⁻ ω, ENNReal.ofReal (mseIntegrand w H P k t ω) ∂μ := by rfl

/-- Finiteness predicate `MSE_k(t_k) < ∞` (`ms.tex:152`). -/
def HasFiniteMSE (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  mseENNReal μ w H P k t < ⊤

theorem hasFiniteMSE_def (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    HasFiniteMSE μ w H P k t = (mseENNReal μ w H P k t < ⊤) := by rfl

/-- Real-valued team MMSE objective `MSE_k(t_k)` (`ms.tex:120`, Eq. (5)). -/
noncomputable def mseObjective (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : ℝ :=
  (mseENNReal μ w H P k t).toReal

theorem mseObjective_def (μ : Measure Ω) (w : Fin K → ℝ)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    mseObjective μ w H P k t = (mseENNReal μ w H P k t).toReal := by rfl

/-- Global optimality predicate for the functional team MMSE minimization problem
`minimize_{t_k ∈ 𝒯} MSE_k(t_k)` (`ms.tex:120`, Eq. (5)). -/
def IsTeamOptimal {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (w : Fin K → ℝ) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ w H P k t_star ∧
    ∀ t, IsTeamPrecoder μ S t → mseENNReal μ w H P k t_star ≤ mseENNReal μ w H P k t

theorem isTeamOptimal_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (w : Fin K → ℝ) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsTeamOptimal μ S w H P k t_star =
      (IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ w H P k t_star ∧
        ∀ t, IsTeamPrecoder μ S t → mseENNReal μ w H P k t_star ≤ mseENNReal μ w H P k t) := by
  rfl

/-- Finite second Frobenius moment hypothesis `𝔼[‖Q‖_F^2] < ∞` together with channel
measurability (`ms.tex:181`). -/
def HasFiniteGramSecondMoment (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) : Prop :=
  (∀ l, Measurable (H l)) ∧
    ∫⁻ ω, ENNReal.ofReal (frobeniusNormSq (fullGramMatrix H P ω)) ∂μ < ⊤

theorem hasFiniteGramSecondMoment_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) :
    HasFiniteGramSecondMoment μ H P =
      ((∀ l, Measurable (H l)) ∧
        ∫⁻ ω, ENNReal.ofReal (frobeniusNormSq (fullGramMatrix H P ω)) ∂μ < ⊤) := by rfl

/-- Conditional expected local quadratic variation functional
`v ↦ vᴴ 𝔼[Q_{l, l} | S_l] v + 2 Re(vᴴ (∑_{j ≠ l} 𝔼[Q_{l, j} t^\star_j | S_l] - 𝔼[g_{l, k} | S_l]))`
whose Fréchet derivative with respect to `v` yields the conditional gradient in Definition 1
(`ms.tex:154, 585`). -/
noncomputable def condQuadraticFunctional {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (l : Fin L) (ω : Ω) (v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (inner ℂ v (matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) v)).re +
    2 * (inner ℂ v ((∑ j ∈ Finset.univ.erase l,
      MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω' ↦ matVec (gramBlock H P l j ω') (t_star j ω')) ω) -
      MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω)).re

theorem condQuadraticFunctional_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (l : Fin L) (ω : Ω) (v : EuclideanSpace ℂ (Fin N)) :
    condQuadraticFunctional μ S H P k t_star l ω v =
      (inner ℂ v (matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) v)).re +
        2 * (inner ℂ v ((∑ j ∈ Finset.univ.erase l,
          MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (gramBlock H P l j ω') (t_star j ω')) ω) -
          MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω)).re := by rfl

/-- Gradient-based stationary solution predicate for Problem (5)
(`ms.tex:151-157`, Definition 1, Eq. (8)). -/
def IsStationaryGradient {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ (unitWeights K) H P k t_star ∧
    ∀ l, ∀ᵐ ω ∂μ,
      DifferentiableAt ℝ (condQuadraticFunctional μ S H P k t_star l ω) (t_star l ω) ∧
        fderiv ℝ (condQuadraticFunctional μ S H P k t_star l ω) (t_star l ω) = 0

theorem isStationaryGradient_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsStationaryGradient μ S H P k t_star =
      (IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ (unitWeights K) H P k t_star ∧
        ∀ l, ∀ᵐ ω ∂μ,
          DifferentiableAt ℝ (condQuadraticFunctional μ S H P k t_star l ω) (t_star l ω) ∧
            fderiv ℝ (condQuadraticFunctional μ S H P k t_star l ω) (t_star l ω) = 0) := by rfl

/-- Evaluated stationarity residual vector
`z_{l, k}(S_l)` equal to
`𝔼[Q_{l, l} | S_l] t_{l, k} + ∑_{j ≠ l} 𝔼[Q_{l, j} t_{j, k} | S_l] - 𝔼[g_{l, k} | S_l]`
(`ms.tex:160, 188`, Eq. (9)). -/
noncomputable def stationarityResidual {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (l : Fin L) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω) +
    (∑ j ∈ Finset.univ.erase l,
      MeasureTheory.condExp (infoSubfield (S l)) μ
        (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω) -
    MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω

theorem stationarityResidual_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (l : Fin L) (ω : Ω) :
    stationarityResidual μ S H P k t l ω =
      matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω) +
        (∑ j ∈ Finset.univ.erase l,
          MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω) -
        MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) ω := by rfl

/-- Linear feasibility stationarity predicate solving Problem (9)
with finite MSE (`ms.tex:152, 160`). -/
def IsStationaryLinear {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] (μ : Measure Ω)
    (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (k : Fin K)
    (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ (unitWeights K) H P k t_star ∧
    ∀ l, stationarityResidual μ S H P k t_star l =ᵐ[μ] 0

theorem isStationaryLinear_def {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    IsStationaryLinear μ S H P k t_star =
      (IsTeamPrecoder μ S t_star ∧ HasFiniteMSE μ (unitWeights K) H P k t_star ∧
        ∀ l, stationarityResidual μ S H P k t_star l =ᵐ[μ] 0) := by rfl

/-- Block-summand square-integrability `∀ l, H_lᴴ (H t) ∈ L²(μ)` ensuring term-by-term
expectation splitting in `𝔼[∑_l t'_lᴴ (∑_j Q_{l, j} t_j - g_l)]` (`ms.tex:559, 602`; see
`README.md` `## Formalization Notes`). -/
def HasBlockGramL2 (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ l, MemLp (fun ω ↦ matVec (H l ω)ᴴ (channelAction H t ω)) 2 μ

theorem hasBlockGramL2_def (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    HasBlockGramL2 μ H t =
      ∀ l, MemLp (fun ω ↦ matVec (H l ω)ᴴ (channelAction H t ω)) 2 μ := by rfl

end MeasurableTeamDefs

end Papers.arxiv_2104_15027
