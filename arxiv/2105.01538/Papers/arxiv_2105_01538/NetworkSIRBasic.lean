module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Giacomo Como, Fabio
   Fagnani, "On SIR epidemic models with feedback-controlled interactions and network effects",
   arXiv:2105.01538 (v1), https://arxiv.org/abs/2105.01538. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2105_01538.SmoothSIRBasic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Network SIR Epidemic Model: Simplex, Well-Posedness, Asymptotics, and Continuous Dependence

Foundational dynamics of Section IV ("Network effects") of Alutto, Como, and Fagnani
(`arXiv:2105.01538v2`), studying the deterministic compartmental SIR epidemic model on a finite
weighted directed graph with node set `ι` and nonnegative weight matrix `A : Matrix ι ι ℝ`,
infection rate `β`, and recovery rate `γ`:
$$\dot{x}_i = -\beta x_i (A y)_i, \qquad \dot{y}_i = \beta x_i (A y)_i - \gamma y_i, \qquad
\dot{z}_i = \gamma y_i.$$

1. **Product probability simplex, vector field, and forward solution predicate**:
   `networkSIRSimplex`, `networkSIRField`, `contDiff_networkSIRField`, and `IsNetworkSIRSolFrom`.
2. **Global well-posedness, simplex invariance, sign preservation, and equilibrium convergence**:
   coordinatewise conservation (`sum_eq_const_of_isNetworkSIRSolFrom`), integrating-factor sign
   invariance for susceptible fractions (`fst_eq_zero_of_init_eq_zero_network`,
   `fst_pos_of_init_pos_network`, `fst_nonneg_of_init_nonneg_network`), simultaneous barrier
   nonnegativity for infected fractions (`snd_fst_nonneg_of_init_nonneg_network`), forward simplex
   invariance (`mem_networkSIRSimplex_of_isNetworkSIRSolFrom`), global `C¹` forward existence and
   uniqueness (`existsUnique_networkSIRSol`), coordinate monotonicity
   (`antitoneOn_fst_network`, `monotoneOn_snd_snd_network`), and equilibrium convergence to
   `(x*, 0, z*)` with `x* + z* = 1` (`exists_tendsto_atTop_networkSIR`,
   `tendsto_snd_fst_zero_network`).
3. **Quantitative continuous dependence via Grönwall's inequality**: explicit Lipschitz bound on
   `networkSIRSimplex` (`lipschitzOnWith_networkSIRField`), uniform vector-field perturbation bound
   (`dist_networkSIRField_le`), and local uniform trajectory closeness in `(A, β, γ, p₀)` on
   compact time intervals `[0, T]` (`exists_nhds_networkSIRSol_close`).

## Main declarations

- `Papers.arxiv_2105_01538.networkSIRSimplex`,
  `Papers.arxiv_2105_01538.convex_networkSIRSimplex`,
  `Papers.arxiv_2105_01538.isClosed_networkSIRSimplex`,
  `Papers.arxiv_2105_01538.isCompact_networkSIRSimplex`.
- `Papers.arxiv_2105_01538.networkSIRField`,
  `Papers.arxiv_2105_01538.contDiff_networkSIRField`,
  `Papers.arxiv_2105_01538.IsNetworkSIRSolFrom`,
  `Papers.arxiv_2105_01538.IsNetworkSIRSolFrom.continuousOn`,
  `Papers.arxiv_2105_01538.IsNetworkSIRSolFrom.hasDerivAt_of_gt`,
  `Papers.arxiv_2105_01538.IsNetworkSIRSolFrom.mono_from`.
- `Papers.arxiv_2105_01538.sum_eq_const_of_isNetworkSIRSolFrom`,
  `Papers.arxiv_2105_01538.fst_eq_zero_of_init_eq_zero_network`,
  `Papers.arxiv_2105_01538.fst_pos_of_init_pos_network`,
  `Papers.arxiv_2105_01538.fst_nonneg_of_init_nonneg_network`,
  `Papers.arxiv_2105_01538.snd_fst_nonneg_of_init_nonneg_network`,
  `Papers.arxiv_2105_01538.mem_networkSIRSimplex_of_isNetworkSIRSolFrom`,
  `Papers.arxiv_2105_01538.existsUnique_networkSIRSol`,
  `Papers.arxiv_2105_01538.antitoneOn_fst_network`,
  `Papers.arxiv_2105_01538.monotoneOn_snd_snd_network`,
  `Papers.arxiv_2105_01538.exists_tendsto_atTop_networkSIR`,
  `Papers.arxiv_2105_01538.tendsto_snd_fst_zero_network`.
- `Papers.arxiv_2105_01538.lipschitzOnWith_networkSIRField`,
  `Papers.arxiv_2105_01538.dist_networkSIRField_le`,
  `Papers.arxiv_2105_01538.exists_nhds_networkSIRSol_close`.

## Source correspondence

- Source file: `SIR-nonlinear-CDC21-Giacomo.tex`, Section IV
  (`\label{sec:4}`, lines 454–478):
  - Network SIR model: `networkSIRSimplex`,
    `networkSIRField`, `IsNetworkSIRSolFrom`, `existsUnique_networkSIRSol`.
  - Equilibrium convergence to `(x*, 0, z*)` with `x* + z* = 1` (line 471):
    `exists_tendsto_atTop_networkSIR`, `tendsto_snd_fst_zero_network`.
  - Continuous dependence supporting the perturbation argument on line 526:
    `lipschitzOnWith_networkSIRField`, `dist_networkSIRField_le`,
    `exists_nhds_networkSIRSol_close`.

## Formalization notes

- In `arXiv:2105.01538v2`, display equation `\label{eq:network-SIR}` omits the infection-rate
  factor `\beta` introduced on line 459, and `\label{eqSIR-compact}` prints
  `\dot x = \beta \mathrm{diag}(x) A y - \gamma y` in place of `-\beta \mathrm{diag}(x) A y`.
  The consistent network SIR system with rates `\beta` and `\gamma` (matching lines 459, 472, 475,
  and the two-node analysis) is formalized here.

## Formalization Notes

None for the foundational well-posedness and continuous-dependence results in this module; see
`NetworkSIRBimodal.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2105_01538

/-! ### 1. Product Simplex, Vector Field, and Forward Solution Predicate -/

/-- The **network SIR product probability simplex** over a node index type `ι`, consisting of
triples `(x, y, z)` such that `(x i, y i, z i) ∈ sirSimplex` for every node `i : ι`. -/
def networkSIRSimplex (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ i, (p.1 i, p.2.1 i, p.2.2 i) ∈ sirSimplex}

/-- Defining equality for `networkSIRSimplex`. -/
theorem networkSIRSimplex_def (ι : Type*) :
    networkSIRSimplex ι = {p | ∀ i, (p.1 i, p.2.1 i, p.2.2 i) ∈ sirSimplex} := by
  rfl

@[simp, grind =]
theorem mem_networkSIRSimplex_iff {ι : Type*} {p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} :
    p ∈ networkSIRSimplex ι ↔ ∀ i, (p.1 i, p.2.1 i, p.2.2 i) ∈ sirSimplex :=
  Iff.rfl

/-- The network SIR simplex `networkSIRSimplex ι` is convex over `ℝ`. -/
theorem convex_networkSIRSimplex (ι : Type*) : Convex ℝ (networkSIRSimplex ι) := by
  intro p hp q hq a b ha hb hab i
  have hcomb := convex_sirSimplex (mem_networkSIRSimplex_iff.mp hp i)
    (mem_networkSIRSimplex_iff.mp hq i) ha hb hab
  simpa only [mem_sirSimplex_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply] using hcomb

/-- The network SIR simplex `networkSIRSimplex ι` is closed in `(ι → ℝ) × (ι → ℝ) × (ι → ℝ)`. -/
theorem isClosed_networkSIRSimplex (ι : Type*) : IsClosed (networkSIRSimplex ι) := by
  have heq : networkSIRSimplex ι =
      ⋂ i : ι, (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2.1 i, p.2.2 i)) ⁻¹'
        sirSimplex := by
    ext p; simp [mem_networkSIRSimplex_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_sirSimplex.preimage
    (((continuous_apply i).comp continuous_fst).prodMk
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))

/-- The network SIR simplex `networkSIRSimplex ι` is compact in `(ι → ℝ) × (ι → ℝ) × (ι → ℝ)`. -/
theorem isCompact_networkSIRSimplex (ι : Type*) : IsCompact (networkSIRSimplex ι) := by
  have hbox_pi : IsCompact (Set.univ.pi fun _ : ι ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine (hbox_pi.prod (hbox_pi.prod hbox_pi)).of_isClosed_subset (isClosed_networkSIRSimplex ι)
    fun p hp ↦ ?_
  have hc := mem_networkSIRSimplex_iff.mp hp
  exact ⟨fun i _ ↦ ⟨(hc i).1, fst_le_one_of_mem_sirSimplex (hc i)⟩,
    fun i _ ↦ ⟨(hc i).2.1, snd_fst_le_one_of_mem_sirSimplex (hc i)⟩,
    fun i _ ↦ ⟨(hc i).2.2.1, snd_snd_le_one_of_mem_sirSimplex (hc i)⟩⟩

private lemma hasDerivAt_fst_coord {ι : Type*} [Finite ι] {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {t : ℝ} (hg : HasDerivAt g v t) (i : ι) :
    HasDerivAt (fun s ↦ (g s).1 i) (v.1 i) t := by
  have := Fintype.ofFinite ι
  exact hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt
    |>.comp_hasDerivAt t hg) i

private lemma hasDerivAt_snd_fst_coord {ι : Type*} [Finite ι] {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {t : ℝ} (hg : HasDerivAt g v t) (i : ι) :
    HasDerivAt (fun s ↦ (g s).2.1 i) (v.2.1 i) t := by
  have := Fintype.ofFinite ι
  exact hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t hg)) i

private lemma hasDerivAt_snd_snd_coord {ι : Type*} [Finite ι] {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {t : ℝ} (hg : HasDerivAt g v t) (i : ι) :
    HasDerivAt (fun s ↦ (g s).2.2 i) (v.2.2 i) t := by
  have := Fintype.ofFinite ι
  exact hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t hg)) i

private lemma hasDerivWithinAt_fst_coord {ι : Type*} [Finite ι]
    {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) (i : ι) :
    HasDerivWithinAt (fun r ↦ (g r).1 i) (v.1 i) s t := by
  have := Fintype.ofFinite ι
  exact hasDerivWithinAt_pi.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt
    |>.comp_hasDerivWithinAt t hg) i

private lemma hasDerivWithinAt_snd_fst_coord {ι : Type*} [Finite ι]
    {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) (i : ι) :
    HasDerivWithinAt (fun r ↦ (g r).2.1 i) (v.2.1 i) s t := by
  have := Fintype.ofFinite ι
  exact hasDerivWithinAt_pi.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt
    |>.comp_hasDerivWithinAt t ((ContinuousLinearMap.snd ℝ (ι → ℝ)
      ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hg)) i

private lemma hasDerivWithinAt_snd_snd_coord {ι : Type*} [Finite ι]
    {g : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {v : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g v s t) (i : ι) :
    HasDerivWithinAt (fun r ↦ (g r).2.2 i) (v.2.2 i) s t := by
  have := Fintype.ofFinite ι
  exact hasDerivWithinAt_pi.mp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt
    |>.comp_hasDerivWithinAt t ((ContinuousLinearMap.snd ℝ (ι → ℝ)
      ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hg)) i

section FiniteNodes

variable {ι : Type*} [Fintype ι]

/-- Vector field of the **network SIR epidemic model** on a finite node set `ι` with weight matrix
`A : Matrix ι ι ℝ`, infection rate `β`, and recovery rate `γ`:
`(x, y, z) ↦ (fun i ↦ -β * x i * (A *ᵥ y) i, fun i ↦ β * x i * (A *ᵥ y) i - γ * y i,
  fun i ↦ γ * y i)`. -/
def networkSIRField (A : Matrix ι ι ℝ) (β γ : ℝ)
    (p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ -β * p.1 i * A.mulVec p.2.1 i,
   fun i ↦ β * p.1 i * A.mulVec p.2.1 i - γ * p.2.1 i,
   fun i ↦ γ * p.2.1 i)

/-- Defining equality for `networkSIRField`. -/
theorem networkSIRField_def (A : Matrix ι ι ℝ) (β γ : ℝ) (p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    networkSIRField A β γ p =
      (fun i ↦ -β * p.1 i * A.mulVec p.2.1 i,
       fun i ↦ β * p.1 i * A.mulVec p.2.1 i - γ * p.2.1 i,
       fun i ↦ γ * p.2.1 i) := by
  rfl

@[simp, grind =]
theorem networkSIRField_fst (A : Matrix ι ι ℝ) (β γ : ℝ)
    (p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (networkSIRField A β γ p).1 i = -β * p.1 i * A.mulVec p.2.1 i := by
  rfl

@[simp, grind =]
theorem networkSIRField_snd_fst (A : Matrix ι ι ℝ) (β γ : ℝ)
    (p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (networkSIRField A β γ p).2.1 i = β * p.1 i * A.mulVec p.2.1 i - γ * p.2.1 i := by
  rfl

@[simp, grind =]
theorem networkSIRField_snd_snd (A : Matrix ι ι ℝ) (β γ : ℝ)
    (p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (networkSIRField A β γ p).2.2 i = γ * p.2.1 i := by
  rfl

/-- The network SIR vector field `networkSIRField A β γ` is `ContDiff ℝ n` for every regularity
order `n`. -/
theorem contDiff_networkSIRField (A : Matrix ι ι ℝ) (β γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (networkSIRField A β γ) := by
  have hx : ∀ i : ι, ContDiff ℝ n (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ p.1 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_fst
  have hy : ∀ i : ι, ContDiff ℝ n (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ p.2.1 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)
  have hAy : ∀ i : ι, ContDiff ℝ n
      (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ A.mulVec p.2.1 i) := fun i ↦ by
    change ContDiff ℝ n fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ ∑ j : ι, A i j * p.2.1 j
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hy j)
  have h1 : ContDiff ℝ n (fun p ↦ (networkSIRField A β γ p).1) :=
    contDiff_pi.mpr fun i ↦ (contDiff_const.mul (hx i)).mul (hAy i)
  have h2 : ContDiff ℝ n (fun p ↦ (networkSIRField A β γ p).2.1) :=
    contDiff_pi.mpr fun i ↦
      ((contDiff_const.mul (hx i)).mul (hAy i)).sub (contDiff_const.mul (hy i))
  have h3 : ContDiff ℝ n (fun p ↦ (networkSIRField A β γ p).2.2) :=
    contDiff_pi.mpr fun i ↦ contDiff_const.mul (hy i)
  exact h1.prodMk (h2.prodMk h3)

/-- Forward solution predicate on `[t₀, ∞)` for the network SIR ODE
`q'(t) = networkSIRField A β γ (q t)`. -/
def IsNetworkSIRSolFrom (A : Matrix ι ι ℝ) (β γ t₀ : ℝ)
    (q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : Prop :=
  ∀ t ∈ Ici t₀, HasDerivWithinAt q (networkSIRField A β γ (q t)) (Ici t₀) t

/-- Defining equality for `IsNetworkSIRSolFrom`. -/
theorem isNetworkSIRSolFrom_def (A : Matrix ι ι ℝ) (β γ t₀ : ℝ)
    (q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    IsNetworkSIRSolFrom A β γ t₀ q =
      ∀ t ∈ Ici t₀, HasDerivWithinAt q (networkSIRField A β γ (q t)) (Ici t₀) t := by
  rfl

@[simp, grind =]
theorem isNetworkSIRSolFrom_iff {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} :
    IsNetworkSIRSolFrom A β γ t₀ q ↔
      ∀ t ∈ Ici t₀, HasDerivWithinAt q (networkSIRField A β γ (q t)) (Ici t₀) t :=
  Iff.rfl

/-- Every forward solution of the network SIR ODE on `[t₀, ∞)` is continuous on `[t₀, ∞)`. -/
theorem IsNetworkSIRSolFrom.continuousOn {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ContinuousOn q (Ici t₀) :=
  fun t ht ↦ (hq t ht).continuousWithinAt

/-- Every forward solution of the network SIR ODE on `[t₀, ∞)` has a two-sided derivative strictly
after `t₀`. -/
theorem IsNetworkSIRSolFrom.hasDerivAt_of_gt {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt q (networkSIRField A β γ (q t)) t :=
  (hq t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Restriction of a forward network SIR solution from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsNetworkSIRSolFrom.mono_from {A : Matrix ι ι ℝ} {β γ t₀ t₁ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q) (ht : t₀ ≤ t₁) :
    IsNetworkSIRSolFrom A β γ t₁ q :=
  fun t ht' ↦ (hq t (ht.trans ht')).mono (Ici_subset_Ici.mpr ht)

/-- Node-level right derivative of `t ↦ (q t).1 i` along a forward network SIR solution. -/
theorem IsNetworkSIRSolFrom.hasDerivWithinAt_fst {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t ∈ Ici t₀) (i : ι) :
    HasDerivWithinAt (fun s ↦ (q s).1 i) (-β * (q t).1 i * A.mulVec (q t).2.1 i) (Ici t₀) t :=
  hasDerivWithinAt_fst_coord (hq t ht) i

/-- Node-level right derivative of `t ↦ (q t).2.1 i` along a forward network SIR solution. -/
theorem IsNetworkSIRSolFrom.hasDerivWithinAt_snd_fst {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t ∈ Ici t₀) (i : ι) :
    HasDerivWithinAt (fun s ↦ (q s).2.1 i)
      (β * (q t).1 i * A.mulVec (q t).2.1 i - γ * (q t).2.1 i) (Ici t₀) t :=
  hasDerivWithinAt_snd_fst_coord (hq t ht) i

/-- Node-level right derivative of `t ↦ (q t).2.2 i` along a forward network SIR solution. -/
theorem IsNetworkSIRSolFrom.hasDerivWithinAt_snd_snd {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t ∈ Ici t₀) (i : ι) :
    HasDerivWithinAt (fun s ↦ (q s).2.2 i) (γ * (q t).2.1 i) (Ici t₀) t :=
  hasDerivWithinAt_snd_snd_coord (hq t ht) i

/-- Node-level two-sided derivative of `t ↦ (q t).1 i` strictly after `t₀`. -/
theorem IsNetworkSIRSolFrom.hasDerivAt_fst_of_gt {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t₀ < t) (i : ι) :
    HasDerivAt (fun s ↦ (q s).1 i) (-β * (q t).1 i * A.mulVec (q t).2.1 i) t :=
  hasDerivAt_fst_coord (hq.hasDerivAt_of_gt ht) i

/-- Node-level two-sided derivative of `t ↦ (q t).2.1 i` strictly after `t₀`. -/
theorem IsNetworkSIRSolFrom.hasDerivAt_snd_fst_of_gt {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t₀ < t) (i : ι) :
    HasDerivAt (fun s ↦ (q s).2.1 i)
      (β * (q t).1 i * A.mulVec (q t).2.1 i - γ * (q t).2.1 i) t :=
  hasDerivAt_snd_fst_coord (hq.hasDerivAt_of_gt ht) i

/-- Node-level two-sided derivative of `t ↦ (q t).2.2 i` strictly after `t₀`. -/
theorem IsNetworkSIRSolFrom.hasDerivAt_snd_snd_of_gt {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q)
    {t : ℝ} (ht : t₀ < t) (i : ι) :
    HasDerivAt (fun s ↦ (q s).2.2 i) (γ * (q t).2.1 i) t :=
  hasDerivAt_snd_snd_coord (hq.hasDerivAt_of_gt ht) i

/-! ### 2. Well-Posedness, Simplex Invariance, Monotonicity, and Asymptotics -/

private lemma eq_const_on_Icc_of_hasDerivAt_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hd : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s := fun s hs ↦
    (hg_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun _ ↦ 0)
    hg_cont hd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun _ ↦ 0)
    hg_cont hd (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

private lemma mul_exp_integral_eq_init_Icc {a b : ℝ} {u rate : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hrate_cont : ContinuousOn rate (Icc a b))
    (hu_deriv : ∀ s ∈ Ioo a b, HasDerivAt u (-(rate s * u s)) s) :
    ∀ t ∈ Icc a b, u t * Real.exp (∫ s in a..t, rate s) = u a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp
  · have hab : a ≤ b := ht.1.trans ht.2
    let Φ : ℝ → ℝ := fun r ↦ ∫ s in a..r, rate s
    have hΦ_cont : ContinuousOn Φ (Icc a b) := by
      have hI : IntegrableOn rate (uIcc a b) := by
        rw [uIcc_of_le hab]; exact hrate_cont.integrableOn_Icc
      simpa only [uIcc_of_le hab] using continuousOn_primitive_interval hI
    have hprod_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ u r * Real.exp (Φ r)) 0 s := fun s hs ↦ by
      have hΦ_d : HasDerivAt Φ (rate s) s :=
        integral_hasDerivAt_right
          ((hrate_cont.mono
            (uIcc_subset_Icc ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hs))).intervalIntegrable)
          ⟨Icc a b, Icc_mem_nhds hs.1 hs.2, hrate_cont.integrableOn_Icc.aestronglyMeasurable⟩
          (hrate_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      exact ((hu_deriv s hs).mul hΦ_d.exp).congr_deriv (by ring)
    simpa [Φ] using eq_const_on_Icc_of_hasDerivAt_zero
      (hu_cont.mul (Real.continuous_exp.comp_continuousOn hΦ_cont)) hprod_deriv t ht

private lemma fst_mul_exp_eq_init_Icc_network {A : Matrix ι ι ℝ} {β γ a b : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (networkSIRField A β γ (q s)) s) (i : ι) :
    ∀ t ∈ Icc a b,
      (q t).1 i * Real.exp (∫ s in a..t, β * A.mulVec (q s).2.1 i) = (q a).1 i := by
  have hx_cont : ContinuousOn (fun s ↦ (q s).1 i) (Icc a b) :=
    ((continuous_apply i).comp continuous_fst).comp_continuousOn hq_cont
  have hrate_cont : ContinuousOn (fun s ↦ β * A.mulVec (q s).2.1 i) (Icc a b) := by
    have hcont : Continuous (fun y : ι → ℝ ↦ β * ∑ j : ι, A i j * y j) :=
      (contDiff_const.mul (ContDiff.sum fun j _ ↦
        contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j)) : ContDiff ℝ 0 _).continuous
    exact hcont.comp_continuousOn ((continuous_fst.comp continuous_snd).comp_continuousOn hq_cont)
  refine mul_exp_integral_eq_init_Icc hx_cont hrate_cont fun s hs ↦ ?_
  exact (hasDerivAt_fst_coord (hq_deriv s hs) i).congr_deriv (by simp; ring)

/-- **Coordinatewise total-mass conservation** along any forward solution of the network SIR ODE:
`(q t).1 i + (q t).2.1 i + (q t).2.2 i = (q t₀).1 i + (q t₀).2.1 i + (q t₀).2.2 i` for all
`t ≥ t₀` and every node `i : ι`. -/
theorem sum_eq_const_of_isNetworkSIRSolFrom {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq : IsNetworkSIRSolFrom A β γ t₀ q) (i : ι) :
    ∀ t ∈ Ici t₀,
      (q t).1 i + (q t).2.1 i + (q t).2.2 i = (q t₀).1 i + (q t₀).2.1 i + (q t₀).2.2 i := by
  intro t ht
  have hq_c := hq.continuousOn.mono (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀)
  have hcont : ContinuousOn (fun s ↦ (q s).1 i + (q s).2.1 i + (q s).2.2 i) (Icc t₀ t) :=
    ((((continuous_apply i).comp continuous_fst).comp_continuousOn hq_c).add
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).comp_continuousOn hq_c)).add
      (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn hq_c)
  refine eq_const_on_Icc_of_hasDerivAt_zero hcont (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
  exact (((hq.hasDerivAt_fst_of_gt hs.1 i).add (hq.hasDerivAt_snd_fst_of_gt hs.1 i)).add
    (hq.hasDerivAt_snd_snd_of_gt hs.1 i)).congr_deriv (by ring)

/-- If the initial susceptible fraction at node `i` is zero, then `(q t).1 i = 0` for all
`t ≥ t₀`. -/
theorem fst_eq_zero_of_init_eq_zero_network {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (i : ι) (hx0 : (q t₀).1 i = 0)
    (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∀ t ∈ Ici t₀, (q t).1 i = 0 := fun t ht ↦
  (mul_eq_zero.mp (hx0 ▸ fst_mul_exp_eq_init_Icc_network (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) i t ⟨ht, le_rfl⟩)).resolve_right (Real.exp_ne_zero _)

/-- If the initial susceptible fraction at node `i` is strictly positive, then `0 < (q t).1 i` for
all `t ≥ t₀`. -/
theorem fst_pos_of_init_pos_network {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (i : ι) (hx0 : 0 < (q t₀).1 i)
    (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∀ t ∈ Ici t₀, 0 < (q t).1 i := fun t ht ↦
  pos_of_mul_pos_left ((fst_mul_exp_eq_init_Icc_network (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) i t ⟨ht, le_rfl⟩).symm ▸ hx0) (Real.exp_pos _).le

/-- If the initial susceptible fraction at node `i` is nonnegative, then `0 ≤ (q t).1 i` for all
`t ≥ t₀`. -/
theorem fst_nonneg_of_init_nonneg_network {A : Matrix ι ι ℝ} {β γ t₀ : ℝ}
    {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (i : ι) (hx0 : 0 ≤ (q t₀).1 i)
    (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∀ t ∈ Ici t₀, 0 ≤ (q t).1 i := fun t ht ↦
  nonneg_of_mul_nonneg_left
    ((fst_mul_exp_eq_init_Icc_network (hq.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) i t ⟨ht, le_rfl⟩).symm ▸ hx0) (Real.exp_pos _)

private lemma snd_fst_nonneg_on_Icc_of_hasDerivAt {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ a b : ℝ} (hβ : 0 ≤ β) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (networkSIRField A β γ (q s)) s)
    (hx_init : ∀ i, 0 ≤ (q a).1 i) (hy_init : ∀ i, 0 ≤ (q a).2.1 i) :
    ∀ t ∈ Icc a b, ∀ i, 0 ≤ (q t).2.1 i := by
  have hx_nn : ∀ s ∈ Icc a b, ∀ i, 0 ≤ (q s).1 i := fun s hs i ↦
    nonneg_of_mul_nonneg_left
      (fst_mul_exp_eq_init_Icc_network hq_cont hq_deriv i s hs ▸ hx_init i) (Real.exp_pos _)
  obtain ⟨Mx₀, hMx₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn hq_cont)
  let Mx : ℝ := max Mx₀ 0
  have hx_le : ∀ s ∈ Icc a b, ∀ i, (q s).1 i ≤ Mx := fun s hs i ↦
    (le_abs_self _).trans ((norm_le_pi_norm (q s).1 i).trans ((hMx₀ s hs).trans (le_max_left _ _)))
  let SA : ℝ := ∑ i : ι, ∑ j : ι, A i j
  have hrow_le : ∀ i : ι, ∑ j : ι, A i j ≤ SA := fun i ↦
    Finset.single_le_sum (f := fun k ↦ ∑ j : ι, A k j)
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hA k j) (Finset.mem_univ i)
  let C : ℝ := β * Mx * SA + 1
  let u : ι → ℝ → ℝ := fun i s ↦ Real.exp (γ * (s - a)) * (q s).2.1 i
  have hu_cont : ∀ i, ContinuousOn (u i) (Icc a b) := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn.mul
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).comp_continuousOn hq_cont)
  have hu_deriv : ∀ i, ∀ s ∈ Ioo a b,
      HasDerivAt (u i) (β * (q s).1 i * ∑ j : ι, A i j * u j s) s := fun i s hs ↦ by
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (γ * (r - a)))
        (γ * Real.exp (γ * (s - a))) s := by
      simpa only [mul_one, mul_comm] using (((hasDerivAt_id' s).sub_const a).const_mul γ).exp
    refine (hexp_d.mul (hasDerivAt_snd_fst_coord (hq_deriv s hs) i)).congr_deriv ?_
    simp only [networkSIRField_snd_fst, Matrix.mulVec, dotProduct, u]
    have hsum : Real.exp (γ * (s - a)) * (β * (q s).1 i * ∑ j : ι, A i j * (q s).2.1 j) =
        β * (q s).1 i * ∑ j : ι, A i j * (Real.exp (γ * (s - a)) * (q s).2.1 j) := by
      rw [← mul_assoc, mul_comm (Real.exp (γ * (s - a))), mul_assoc, Finset.mul_sum]
      exact congrArg (β * (q s).1 i * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    linarith [hsum]
  have hpos_pert : ∀ η > 0, ∀ t ∈ Icc a b, ∀ i, 0 < u i t + η * Real.exp (C * (t - a)) := by
    intro η hη
    let w : ι → ℝ → ℝ := fun i s ↦ u i s + η * Real.exp (C * (s - a))
    have hw_cont : ∀ i, ContinuousOn (w i) (Icc a b) := fun i ↦
      (hu_cont i).add (continuousOn_const.mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, i₀, hi₀⟩ := hnot
    let E : Set ℝ := ⋃ i : ι, {s ∈ Icc a b | w i s ≤ 0}
    have hE_closed : IsClosed E := isClosed_iUnion_of_finite fun i ↦
      (hw_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hE_bdd : BddBelow E := ⟨a, fun _ hs ↦ by
      obtain ⟨_, hs', -⟩ := mem_iUnion.mp hs; exact hs'.1⟩
    let tStar : ℝ := sInf E
    obtain ⟨iStar, htStar_Icc, hwiStar_le⟩ :=
      mem_iUnion.mp (hE_closed.csInf_mem ⟨s₀, mem_iUnion.mpr ⟨i₀, hs₀, hi₀⟩⟩ hE_bdd)
    have hbefore : ∀ s ∈ Ico a tStar, ∀ j : ι, 0 < w j s := fun s hs j ↦ by
      by_contra hle
      exact (not_le_of_gt hs.2)
        (csInf_le hE_bdd (mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans htStar_Icc.2⟩, not_lt.mp hle⟩))
    have hw_mono : MonotoneOn (w iStar) (Icc a tStar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a tStar)
        ((hw_cont iStar).mono (Icc_subset_Icc_right htStar_Icc.2))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hu_deriv iStar s ⟨hs.1, hs.2.trans_le htStar_Icc.2⟩).add
            (by simpa only [mul_one, mul_assoc, mul_left_comm] using
              ((((hasDerivAt_id' s).sub_const a).const_mul C).exp.const_mul η))).hasDerivWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, (hs.2.trans_le htStar_Icc.2).le⟩
      have hsum_lb : -(∑ j : ι, A iStar j) * (η * Real.exp (C * (s - a))) ≤
          ∑ j : ι, A iStar j * u j s := by
        have h1 : -(∑ j : ι, A iStar j) * (η * Real.exp (C * (s - a))) =
            ∑ j : ι, A iStar j * -(η * Real.exp (C * (s - a))) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hA iStar j)
        have hwj := hbefore s ⟨hs.1.le, hs.2⟩ j; dsimp [w] at hwj; linarith
      have hbx_nn : 0 ≤ β * (q s).1 iStar := mul_nonneg hβ (hx_nn s hs_Icc iStar)
      have hterm1 := mul_le_mul_of_nonneg_left hsum_lb hbx_nn
      have hrate_le : β * (q s).1 iStar * ∑ j : ι, A iStar j ≤ C := by
        have hprod : β * (q s).1 iStar * ∑ j : ι, A iStar j ≤ β * Mx * SA :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hx_le s hs_Icc iStar) hβ) (hrow_le iStar)
            (Finset.sum_nonneg fun j _ ↦ hA iStar j) (mul_nonneg hβ (le_max_right _ _))
        dsimp [C]; linarith
      have hC_ge := mul_le_mul_of_nonneg_right hrate_le
        (mul_pos hη (Real.exp_pos (C * (s - a)))).le
      have halg : -(β * (q s).1 iStar * ∑ j : ι, A iStar j) * (η * Real.exp (C * (s - a))) =
          β * (q s).1 iStar * (-(∑ j : ι, A iStar j) * (η * Real.exp (C * (s - a)))) := by ring
      have halg2 : η * (Real.exp (C * (s - a)) * C) = C * (η * Real.exp (C * (s - a))) := by ring
      linarith
    have hwa_pos : 0 < w iStar a := by
      have : w iStar a = (q a).2.1 iStar + η := by simp [w, u]
      linarith [hy_init iStar]
    have hle := hw_mono ⟨le_rfl, htStar_Icc.1⟩ ⟨htStar_Icc.1, le_rfl⟩ htStar_Icc.1
    linarith
  intro t ht i
  have hu_nn : 0 ≤ u i t := by
    by_contra hlt
    push Not at hlt
    let η : ℝ := -u i t / (2 * Real.exp (C * (t - a)))
    have hpos := hpos_pert η (div_pos (neg_pos.mpr hlt) (by positivity)) t ht i
    have hmul : η * Real.exp (C * (t - a)) = -u i t / 2 := by
      dsimp [η]; field_simp [(Real.exp_pos _).ne']
    linarith
  exact nonneg_of_mul_nonneg_right hu_nn (Real.exp_pos _)

/-- **Simultaneous nonnegativity of infected fractions** along any forward solution of the network
SIR ODE with nonnegative weight matrix `A`, `0 ≤ β`, and nonnegative initial susceptible and
infected fractions `(q t₀).1` and `(q t₀).2.1`. -/
theorem snd_fst_nonneg_of_init_nonneg_network {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hx_init : ∀ i, 0 ≤ (q t₀).1 i) (hy_init : ∀ i, 0 ≤ (q t₀).2.1 i)
    (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∀ t ∈ Ici t₀, ∀ i, 0 ≤ (q t).2.1 i := fun t ht i ↦
  snd_fst_nonneg_on_Icc_of_hasDerivAt hA hβ (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) hx_init hy_init t ⟨ht, le_rfl⟩ i

private lemma mem_networkSIRSimplex_on_Icc_of_hasDerivAt {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ a b : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ s ∈ Ioo a b, HasDerivAt q (networkSIRField A β γ (q s)) s)
    (hqa : q a ∈ networkSIRSimplex ι) :
    ∀ t ∈ Icc a b, q t ∈ networkSIRSimplex ι := by
  have hqa_coord := mem_networkSIRSimplex_iff.mp hqa
  have hy_nn := snd_fst_nonneg_on_Icc_of_hasDerivAt hA hβ hq_cont hq_deriv
    (fun i ↦ (hqa_coord i).1) (fun i ↦ (hqa_coord i).2.1)
  intro t ht
  rw [mem_networkSIRSimplex_iff]
  intro i
  rw [mem_sirSimplex_iff]
  have hx_nn : 0 ≤ (q t).1 i :=
    nonneg_of_mul_nonneg_left
      (fst_mul_exp_eq_init_Icc_network hq_cont hq_deriv i t ht ▸ (hqa_coord i).1) (Real.exp_pos _)
  have hz_mono : MonotoneOn (fun s ↦ (q s).2.2 i) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn hq_cont)
      (fun s hs ↦ (hasDerivAt_snd_snd_coord (hq_deriv s (by rwa [interior_Icc] at hs)) i)
        |>.hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        simp only [networkSIRField_snd_snd]
        exact mul_nonneg hγ (hy_nn s (Ioo_subset_Icc_self hs) i))
  have hsum : (q t).1 i + (q t).2.1 i + (q t).2.2 i = 1 := by
    have hcont_sum : ContinuousOn (fun s ↦ (q s).1 i + (q s).2.1 i + (q s).2.2 i) (Icc a b) :=
      ((((continuous_apply i).comp continuous_fst).comp_continuousOn hq_cont).add
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
          hq_cont)).add
        (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn hq_cont)
    refine (eq_const_on_Icc_of_hasDerivAt_zero hcont_sum (fun s hs ↦ ?_) t ht).trans
      (hqa_coord i).2.2.2
    exact (((hasDerivAt_fst_coord (hq_deriv s hs) i).add
      (hasDerivAt_snd_fst_coord (hq_deriv s hs) i)).add
      (hasDerivAt_snd_snd_coord (hq_deriv s hs) i)).congr_deriv (by simp; ring)
  exact ⟨hx_nn, hy_nn t ht i,
    (hqa_coord i).2.2.1.trans (hz_mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1), hsum⟩

/-- **Forward invariance of `networkSIRSimplex`**: for nonnegative `A`, `0 ≤ β`, and `0 ≤ γ`, every
forward solution of the network SIR ODE starting in `networkSIRSimplex ι` remains in
`networkSIRSimplex ι` for all `t ≥ t₀`. -/
theorem mem_networkSIRSimplex_of_isNetworkSIRSolFrom {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq0 : q t₀ ∈ networkSIRSimplex ι) (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∀ t ∈ Ici t₀, q t ∈ networkSIRSimplex ι := fun t ht ↦
  mem_networkSIRSimplex_on_Icc_of_hasDerivAt hA hβ hγ (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hq.hasDerivAt_of_gt hs.1) hq0 t ⟨ht, le_rfl⟩

/-- **Global forward existence and uniqueness from `0`** for the network SIR ODE on
`networkSIRSimplex ι` with nonnegative weight matrix `A` and rates `0 ≤ β`, `0 ≤ γ`. -/
theorem existsUnique_networkSIRSol {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {p₀ : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hp₀ : p₀ ∈ networkSIRSimplex ι) :
    ∃ q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ),
      q 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), q t ∈ networkSIRSimplex ι) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt q (networkSIRField A β γ (q t)) t) ∧
      IsNetworkSIRSolFrom A β γ 0 q ∧
      ∀ q' : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ), q' 0 = p₀ → IsNetworkSIRSolFrom A β γ 0 q' →
        EqOn q' q (Ici 0) := by
  obtain ⟨q, hq0, hq_all, huniq⟩ :=
    existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_networkSIRField A β γ 1).contDiffOn (mem_univ p₀)
      (isCompact_networkSIRSimplex ι) (subset_univ _)
      (fun T δ _ hδ0 hδ t ht ↦
        mem_networkSIRSimplex_on_Icc_of_hasDerivAt hA hβ hγ
          (fun s hs ↦ (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.continuousWithinAt.mono
            Icc_subset_Ici_self)
          (fun s hs ↦ (hδ s ⟨hs.1.le, hs.2.trans ht.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1))
          (hδ0 ▸ hp₀) t ⟨ht.1, le_rfl⟩)
  exact ⟨q, hq0, fun t ht ↦ (hq_all t ht).2.1, fun t ht ↦ (hq_all t ht).2.2,
    fun t ht ↦ ((hq_all t ht).2.2).hasDerivWithinAt,
    fun q' hq'0 hq' ↦ huniq q' hq'0 fun t ht ↦ ⟨mem_univ _, hq' t ht⟩⟩

/-- Along any forward network SIR trajectory in `networkSIRSimplex ι` with nonnegative `A`, `β`,
and `γ`, each node's susceptible fraction `t ↦ (q t).1 i` is nonincreasing (`AntitoneOn`) on
`[t₀, ∞)`. -/
theorem antitoneOn_fst_network {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq0 : q t₀ ∈ networkSIRSimplex ι) (hq : IsNetworkSIRSolFrom A β γ t₀ q) (i : ι) :
    AntitoneOn (fun t ↦ (q t).1 i) (Ici t₀) := by
  have hmem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA hβ hγ hq0 hq
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (((continuous_apply i).comp continuous_fst).comp_continuousOn hq.continuousOn)
    (fun t ht ↦ (hq.hasDerivAt_fst_of_gt (by rwa [interior_Ici] at ht) i).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hpt := mem_networkSIRSimplex_iff.mp (hmem t ht.le)
  have hAy : 0 ≤ A.mulVec (q t).2.1 i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hpt j).2.1
  have hprod : 0 ≤ β * (q t).1 i * A.mulVec (q t).2.1 i :=
    mul_nonneg (mul_nonneg hβ (hpt i).1) hAy
  linarith

/-- Along any forward network SIR trajectory in `networkSIRSimplex ι` with nonnegative `A`, `β`,
and `γ`, each node's recovered fraction `t ↦ (q t).2.2 i` is nondecreasing (`MonotoneOn`) on
`[t₀, ∞)`. -/
theorem monotoneOn_snd_snd_network {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq0 : q t₀ ∈ networkSIRSimplex ι) (hq : IsNetworkSIRSolFrom A β γ t₀ q) (i : ι) :
    MonotoneOn (fun t ↦ (q t).2.2 i) (Ici t₀) := by
  have hmem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA hβ hγ hq0 hq
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
    (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn
      hq.continuousOn)
    (fun t ht ↦ (hq.hasDerivAt_snd_snd_of_gt (by rwa [interior_Ici] at ht) i).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact mul_nonneg hγ (mem_networkSIRSimplex_iff.mp (hmem t ht.le) i).2.1)

/-- **Equilibrium convergence of the network SIR model**: for nonnegative `A`, `0 ≤ β`, `0 < γ`,
and initial state `q t₀ ∈ networkSIRSimplex ι`, there exist `xInf, zInf : ι → ℝ` with
`0 ≤ xInf i`, `0 ≤ zInf i`, `xInf i + zInf i = 1` for all `i : ι`, such that
`q t → (xInf, 0, zInf)` as `t → ∞`. -/
theorem exists_tendsto_atTop_networkSIR {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq0 : q t₀ ∈ networkSIRSimplex ι) (hq : IsNetworkSIRSolFrom A β γ t₀ q) :
    ∃ xInf zInf : ι → ℝ,
      (∀ i, 0 ≤ xInf i) ∧ (∀ i, 0 ≤ zInf i) ∧ (∀ i, xInf i + zInf i = 1) ∧
      Tendsto q atTop (𝓝 (xInf, 0, zInf)) := by
  have hmem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA hβ hγ.le hq0 hq
  have hlift : ∀ {g : ℝ → ℝ} {L : ℝ}, Tendsto (fun u : Ici t₀ ↦ g u) atTop (𝓝 L) →
      Tendsto g atTop (𝓝 L) := fun hg ↦ by
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε; obtain ⟨u₀, hu₀⟩ := hg ε hε
    exact ⟨u₀, fun t ht ↦ hu₀ ⟨t, u₀.2.trans ht⟩ ht⟩
  let xInf : ι → ℝ := fun i ↦ ⨅ u : Ici t₀, (q u).1 i
  let zInf : ι → ℝ := fun i ↦ ⨆ u : Ici t₀, (q u).2.2 i
  have hx_lim : ∀ i, Tendsto (fun t ↦ (q t).1 i) atTop (𝓝 (xInf i)) := fun i ↦
    hlift (tendsto_atTop_ciInf
      (fun u v huv ↦ antitoneOn_fst_network hA hβ hγ.le hq0 hq i u.2 v.2 huv)
      ⟨0, forall_mem_range.mpr fun u ↦ (mem_networkSIRSimplex_iff.mp (hmem u u.2) i).1⟩)
  have hz_lim : ∀ i, Tendsto (fun t ↦ (q t).2.2 i) atTop (𝓝 (zInf i)) := fun i ↦
    hlift (tendsto_atTop_ciSup
      (fun u v huv ↦ monotoneOn_snd_snd_network hA hβ hγ.le hq0 hq i u.2 v.2 huv)
      ⟨1, forall_mem_range.mpr fun u ↦
        snd_snd_le_one_of_mem_sirSimplex (mem_networkSIRSimplex_iff.mp (hmem u u.2) i)⟩)
  have hy_lim : ∀ i, Tendsto (fun t ↦ (q t).2.1 i) atTop (𝓝 (1 - xInf i - zInf i)) := fun i ↦
    ((tendsto_const_nhds.sub (hx_lim i)).sub (hz_lim i)).congr'
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ by
        linarith [(mem_networkSIRSimplex_iff.mp (hmem t ht) i).2.2.2])
  have hyInf_zero : ∀ i, 1 - xInf i - zInf i = 0 := by
    intro i
    set yInf : ℝ := 1 - xInf i - zInf i
    have hyInf_nn : 0 ≤ yInf := ge_of_tendsto (hy_lim i)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (mem_networkSIRSimplex_iff.mp (hmem t ht) i).2.1)
    by_contra hne
    have hyInf_pos : 0 < yInf := lt_of_le_of_ne hyInf_nn (Ne.symm hne)
    obtain ⟨T₀, hT₀⟩ :=
      ((hy_lim i).eventually (Ioi_mem_nhds (half_lt_self hyInf_pos))).exists_forall_of_atTop
    let T : ℝ := max t₀ T₀ + 1
    have hT_gt : t₀ < T := by dsimp [T]; linarith [le_max_left t₀ T₀]
    have hT_ge_T₀ : T₀ ≤ T := by dsimp [T]; linarith [le_max_right t₀ T₀]
    let step : ℝ := 4 / (γ * yInf)
    have hT_le : T ≤ T + step := le_add_of_nonneg_right (by positivity)
    have hsub_T : Icc T (T + step) ⊆ Ici t₀ := fun _ hs ↦ hT_gt.le.trans hs.1
    have hg_mono : MonotoneOn (fun s ↦ (q s).2.2 i - γ * (yInf / 2) * (s - T))
        (Icc T (T + step)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T (T + step))
        (((((continuous_apply i).comp (continuous_snd.comp continuous_snd)).comp_continuousOn
          hq.continuousOn).mono hsub_T).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hq.hasDerivAt_snd_snd_of_gt (hT_gt.trans hs.1) i).sub
            (((hasDerivAt_id' s).sub_const T).const_mul (γ * (yInf / 2)))).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          simp only [mul_one, sub_nonneg]
          exact mul_le_mul_of_nonneg_left (hT₀ s (hT_ge_T₀.trans hs.1.le)).le hγ.le)
    have hle := hg_mono ⟨le_rfl, hT_le⟩ ⟨hT_le, le_rfl⟩ hT_le
    have hprod_two : γ * (yInf / 2) * (T + step - T) = 2 := by
      dsimp [step]; field_simp [hγ.ne', hyInf_pos.ne']; ring
    have hz_T : 0 ≤ (q T).2.2 i := (mem_networkSIRSimplex_iff.mp (hmem T hT_gt.le) i).2.2.1
    have hz_end : (q (T + step)).2.2 i ≤ 1 := snd_snd_le_one_of_mem_sirSimplex
      (mem_networkSIRSimplex_iff.mp (hmem (T + step) (hT_gt.le.trans hT_le)) i)
    dsimp only at hle
    linarith
  refine ⟨xInf, zInf,
    fun i ↦ ge_of_tendsto (hx_lim i) (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      (mem_networkSIRSimplex_iff.mp (hmem t ht) i).1),
    fun i ↦ ge_of_tendsto (hz_lim i) (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      (mem_networkSIRSimplex_iff.mp (hmem t ht) i).2.2.1),
    fun i ↦ by linarith [hyInf_zero i],
    (tendsto_pi_nhds.mpr hx_lim).prodMk_nhds
      ((tendsto_pi_nhds.mpr fun i ↦ by simpa [hyInf_zero i] using hy_lim i).prodMk_nhds
        (tendsto_pi_nhds.mpr hz_lim))⟩

/-- **Asymptotic extinction of infected fractions** at every node `i : ι` along any forward network
SIR solution in `networkSIRSimplex ι` with nonnegative `A`, `0 ≤ β`, and `0 < γ`. -/
theorem tendsto_snd_fst_zero_network {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ t₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq0 : q t₀ ∈ networkSIRSimplex ι) (hq : IsNetworkSIRSolFrom A β γ t₀ q) (i : ι) :
    Tendsto (fun t ↦ (q t).2.1 i) atTop (𝓝 0) := by
  obtain ⟨xInf, zInf, -, -, -, hlim⟩ := exists_tendsto_atTop_networkSIR hA hβ hγ hq0 hq
  exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto
    (xInf, 0, zInf)).comp hlim

/-! ### 3. Quantitative Continuous Dependence via Grönwall's Inequality -/

private lemma dist_triple_le_iff {p q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    dist p q ≤ c ↔
      (∀ i, |p.1 i - q.1 i| ≤ c) ∧ (∀ i, |p.2.1 i - q.2.1 i| ≤ c) ∧
      (∀ i, |p.2.2 i - q.2.2 i| ≤ c) := by
  simp only [Prod.dist_eq, max_le_iff, dist_pi_le_iff hc, Real.dist_eq]

private lemma abs_mulVec_le_sum_abs (A : Matrix ι ι ℝ) {p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ networkSIRSimplex ι) (i : ι) :
    |A.mulVec p.2.1 i| ≤ ∑ k : ι, ∑ j : ι, |A k j| := by
  have hpc := mem_networkSIRSimplex_iff.mp hp
  calc |A.mulVec p.2.1 i|
    _ = |∑ j : ι, A i j * p.2.1 j| := rfl
    _ ≤ ∑ j : ι, |A i j * p.2.1 j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, |A i j| := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hpc j).2.1]
        exact mul_le_of_le_one_right (abs_nonneg _) (snd_fst_le_one_of_mem_sirSimplex (hpc j))
    _ ≤ ∑ k : ι, ∑ j : ι, |A k j| :=
        Finset.single_le_sum (f := fun k ↦ ∑ j : ι, |A k j|)
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Explicit **Lipschitz bound** for `networkSIRField A₀ β₀ γ₀` on `networkSIRSimplex ι`. -/
theorem lipschitzOnWith_networkSIRField (A₀ : Matrix ι ι ℝ) (β₀ γ₀ : ℝ) :
    LipschitzOnWith
      ⟨2 * |β₀| * (∑ i : ι, ∑ j : ι, |A₀ i j|) + |γ₀|, by positivity⟩
      (networkSIRField A₀ β₀ γ₀) (networkSIRSimplex ι) := by
  let MA : ℝ := ∑ i : ι, ∑ j : ι, |A₀ i j|
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine LipschitzOnWith.of_dist_le_mul fun p hp p' hp' ↦ ?_
  have hp'c := mem_networkSIRSimplex_iff.mp hp'
  have hd_nn : 0 ≤ dist p p' := dist_nonneg
  have hcoords := (dist_triple_le_iff hd_nn).mp (le_rfl : dist p p' ≤ dist p p')
  change dist (networkSIRField A₀ β₀ γ₀ p) (networkSIRField A₀ β₀ γ₀ p') ≤
    (2 * |β₀| * MA + |γ₀|) * dist p p'
  rw [dist_triple_le_iff (by positivity)]
  have hterm : ∀ i : ι,
      |β₀ * p.1 i * A₀.mulVec p.2.1 i - β₀ * p'.1 i * A₀.mulVec p'.2.1 i| ≤
        2 * |β₀| * MA * dist p p' := fun i ↦ by
    have hAy_diff : |A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i| ≤ MA * dist p p' := by
      have hsub : A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i =
          ∑ j : ι, A₀ i j * (p.2.1 j - p'.2.1 j) := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      calc |∑ j : ι, A₀ i j * (p.2.1 j - p'.2.1 j)|
        _ ≤ ∑ j : ι, |A₀ i j * (p.2.1 j - p'.2.1 j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |A₀ i j| * dist p p' := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoords.2.1 j) (abs_nonneg _)
        _ = (∑ j : ι, |A₀ i j|) * dist p p' := (Finset.sum_mul _ _ _).symm
        _ ≤ MA * dist p p' := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun k ↦ ∑ j : ι, |A₀ k j|)
              (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) hd_nn
    have hsplit : β₀ * p.1 i * A₀.mulVec p.2.1 i - β₀ * p'.1 i * A₀.mulVec p'.2.1 i =
        β₀ * ((p.1 i - p'.1 i) * A₀.mulVec p.2.1 i +
          p'.1 i * (A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i)) := by ring
    rw [hsplit, abs_mul]
    have h1 : |(p.1 i - p'.1 i) * A₀.mulVec p.2.1 i| ≤ dist p p' * MA := by
      rw [abs_mul]
      exact mul_le_mul (hcoords.1 i) (abs_mulVec_le_sum_abs A₀ hp i) (abs_nonneg _) hd_nn
    have h2 : |p'.1 i * (A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i)| ≤ MA * dist p p' := by
      rw [abs_mul, abs_of_nonneg (hp'c i).1]
      exact (mul_le_mul_of_nonneg_left hAy_diff (hp'c i).1).trans
        (mul_le_of_le_one_left (mul_nonneg hMA_nn hd_nn) (fst_le_one_of_mem_sirSimplex (hp'c i)))
    have hinner : |(p.1 i - p'.1 i) * A₀.mulVec p.2.1 i +
        p'.1 i * (A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i)| ≤ 2 * MA * dist p p' := by
      linarith [abs_add_le ((p.1 i - p'.1 i) * A₀.mulVec p.2.1 i)
        (p'.1 i * (A₀.mulVec p.2.1 i - A₀.mulVec p'.2.1 i))]
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq (by ring)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [networkSIRField_fst]
    have hneg : -β₀ * p.1 i * A₀.mulVec p.2.1 i - -β₀ * p'.1 i * A₀.mulVec p'.2.1 i =
        -(β₀ * p.1 i * A₀.mulVec p.2.1 i - β₀ * p'.1 i * A₀.mulVec p'.2.1 i) := by ring
    rw [hneg, abs_neg]; exact (hterm i).trans (by nlinarith [abs_nonneg γ₀])
  · simp only [networkSIRField_snd_fst]
    have hre : (β₀ * p.1 i * A₀.mulVec p.2.1 i - γ₀ * p.2.1 i) -
        (β₀ * p'.1 i * A₀.mulVec p'.2.1 i - γ₀ * p'.2.1 i) =
        (β₀ * p.1 i * A₀.mulVec p.2.1 i - β₀ * p'.1 i * A₀.mulVec p'.2.1 i) +
        (-(γ₀ * (p.2.1 i - p'.2.1 i))) := by ring
    rw [hre]
    have h2 : |-(γ₀ * (p.2.1 i - p'.2.1 i))| ≤ |γ₀| * dist p p' := by
      rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left (hcoords.2.1 i) (abs_nonneg _)
    linarith [abs_add_le (β₀ * p.1 i * A₀.mulVec p.2.1 i - β₀ * p'.1 i * A₀.mulVec p'.2.1 i)
      (-(γ₀ * (p.2.1 i - p'.2.1 i))), hterm i]
  · simp only [networkSIRField_snd_snd, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hcoords.2.1 i) (abs_nonneg _)).trans
      (by nlinarith [abs_nonneg β₀, mul_nonneg hMA_nn hd_nn])

/-- **Uniform vector-field perturbation bound** on `networkSIRSimplex ι` in terms of entrywise
weight perturbations `dA`, infection-rate perturbation `dβ`, and recovery-rate perturbation `dγ`. -/
theorem dist_networkSIRField_le {A A₀ : Matrix ι ι ℝ} {β β₀ γ γ₀ dA dβ dγ : ℝ}
    (hdA : 0 ≤ dA) (hdβ : 0 ≤ dβ) (hdγ : 0 ≤ dγ)
    (hA : ∀ i j, |A i j - A₀ i j| ≤ dA) (hβ : |β - β₀| ≤ dβ) (hγ : |γ - γ₀| ≤ dγ)
    {p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hp : p ∈ networkSIRSimplex ι) :
    dist (networkSIRField A β γ p) (networkSIRField A₀ β₀ γ₀ p) ≤
      dβ * (∑ i : ι, ∑ j : ι, |A₀ i j|) + (|β₀| + dβ) * (Fintype.card ι : ℝ) * dA + dγ := by
  let MA : ℝ := ∑ i : ι, ∑ j : ι, |A₀ i j|
  let N : ℝ := (Fintype.card ι : ℝ)
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hpc := mem_networkSIRSimplex_iff.mp hp
  rw [dist_triple_le_iff (by positivity)]
  have hβ_le : |β| ≤ |β₀| + dβ := by
    have htri := abs_add_le (β - β₀) β₀
    rw [sub_add_cancel] at htri; linarith
  have hterm : ∀ i : ι,
      |β * p.1 i * A.mulVec p.2.1 i - β₀ * p.1 i * A₀.mulVec p.2.1 i| ≤
        dβ * MA + (|β₀| + dβ) * N * dA := fun i ↦ by
    have hAy_diff : |A.mulVec p.2.1 i - A₀.mulVec p.2.1 i| ≤ N * dA := by
      have hsub : A.mulVec p.2.1 i - A₀.mulVec p.2.1 i =
          ∑ j : ι, (A i j - A₀ i j) * p.2.1 j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hsub]
      calc |∑ j : ι, (A i j - A₀ i j) * p.2.1 j|
        _ ≤ ∑ j : ι, |(A i j - A₀ i j) * p.2.1 j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, dA := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hpc j).2.1]
            exact (mul_le_of_le_one_right (abs_nonneg _)
              (snd_fst_le_one_of_mem_sirSimplex (hpc j))).trans (hA i j)
        _ = N * dA := by simp [N]
    have hsplit : β * p.1 i * A.mulVec p.2.1 i - β₀ * p.1 i * A₀.mulVec p.2.1 i =
        p.1 i * ((β - β₀) * A₀.mulVec p.2.1 i + β * (A.mulVec p.2.1 i - A₀.mulVec p.2.1 i)) := by
      ring
    rw [hsplit, abs_mul, abs_of_nonneg (hpc i).1]
    have h1 : |(β - β₀) * A₀.mulVec p.2.1 i| ≤ dβ * MA := by
      rw [abs_mul]; exact mul_le_mul hβ (abs_mulVec_le_sum_abs A₀ hp i) (abs_nonneg _) hdβ
    have h2 : |β * (A.mulVec p.2.1 i - A₀.mulVec p.2.1 i)| ≤ (|β₀| + dβ) * (N * dA) := by
      rw [abs_mul]; exact mul_le_mul hβ_le hAy_diff (abs_nonneg _) (by positivity)
    have hinner : |(β - β₀) * A₀.mulVec p.2.1 i + β * (A.mulVec p.2.1 i - A₀.mulVec p.2.1 i)| ≤
        dβ * MA + (|β₀| + dβ) * N * dA := by
      linarith [abs_add_le ((β - β₀) * A₀.mulVec p.2.1 i)
        (β * (A.mulVec p.2.1 i - A₀.mulVec p.2.1 i))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fst_le_one_of_mem_sirSimplex (hpc i))).trans hinner
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [networkSIRField_fst]
    have hneg : -β * p.1 i * A.mulVec p.2.1 i - -β₀ * p.1 i * A₀.mulVec p.2.1 i =
        -(β * p.1 i * A.mulVec p.2.1 i - β₀ * p.1 i * A₀.mulVec p.2.1 i) := by ring
    rw [hneg, abs_neg]; exact (hterm i).trans (le_add_of_nonneg_right hdγ)
  · simp only [networkSIRField_snd_fst]
    have hre : (β * p.1 i * A.mulVec p.2.1 i - γ * p.2.1 i) -
        (β₀ * p.1 i * A₀.mulVec p.2.1 i - γ₀ * p.2.1 i) =
        (β * p.1 i * A.mulVec p.2.1 i - β₀ * p.1 i * A₀.mulVec p.2.1 i) +
        (-((γ - γ₀) * p.2.1 i)) := by ring
    rw [hre]
    have h2 : |-((γ - γ₀) * p.2.1 i)| ≤ dγ := by
      rw [abs_neg, abs_mul, abs_of_nonneg (hpc i).2.1]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (snd_fst_le_one_of_mem_sirSimplex (hpc i))).trans hγ
    linarith [abs_add_le (β * p.1 i * A.mulVec p.2.1 i - β₀ * p.1 i * A₀.mulVec p.2.1 i)
      (-((γ - γ₀) * p.2.1 i)), hterm i]
  · simp only [networkSIRField_snd_snd, ← sub_mul, abs_mul, abs_of_nonneg (hpc i).2.1]
    have h2 : |γ - γ₀| * p.2.1 i ≤ dγ :=
      (mul_le_of_le_one_right (abs_nonneg _) (snd_fst_le_one_of_mem_sirSimplex (hpc i))).trans hγ
    linarith [show 0 ≤ dβ * MA + (|β₀| + dβ) * N * dA by positivity]

/-- **Local uniform continuous dependence** of network SIR trajectories on `(A, β, γ, p₀)` over
any compact time interval `[0, T]` around nonnegative `A₀`, `0 < β₀`, `0 < γ₀`, and
`p₀ ∈ networkSIRSimplex ι`, deduced from Grönwall's inequality. -/
theorem exists_nhds_networkSIRSol_close {A₀ : Matrix ι ι ℝ} (hA₀ : ∀ i j, 0 ≤ A₀ i j)
    {β₀ γ₀ : ℝ} (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    {p₀ : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hp₀ : p₀ ∈ networkSIRSimplex ι)
    (T : ℝ) {η : ℝ} (hη : 0 < η)
    {q₀ : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} (hq₀0 : q₀ 0 = p₀)
    (hq₀ : IsNetworkSIRSolFrom A₀ β₀ γ₀ 0 q₀) :
    ∃ δA > 0, ∃ δβ > 0, ∃ δγ > 0, ∃ δp > 0,
      ∀ {A : Matrix ι ι ℝ} {β γ : ℝ} {p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
        {q : ℝ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)},
        (∀ i j, 0 ≤ A i j) → (∀ i j, |A i j - A₀ i j| < δA) →
        |β - β₀| < δβ → |γ - γ₀| < δγ →
        p ∈ networkSIRSimplex ι → dist p p₀ < δp →
        q 0 = p → IsNetworkSIRSolFrom A β γ 0 q →
        ∀ t ∈ Icc 0 T, dist (q t) (q₀ t) < η := by
  let MA : ℝ := ∑ i : ι, ∑ j : ι, |A₀ i j|
  let N : ℝ := (Fintype.card ι : ℝ)
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let K : ℝ≥0 := ⟨2 * |β₀| * MA + |γ₀|, by positivity⟩ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hlip : LipschitzOnWith K (networkSIRField A₀ β₀ γ₀) (networkSIRSimplex ι) :=
    (lipschitzOnWith_networkSIRField A₀ β₀ γ₀).weaken (le_add_right le_rfl)
  let E : ℝ := Real.exp ((K : ℝ) * T)
  have hE_pos : 0 < E := Real.exp_pos _
  let δp : ℝ := η / (3 * E)
  let ε₀ : ℝ := η * (K : ℝ) / (3 * E)
  have hδp_pos : 0 < δp := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  let δβ : ℝ := min (β₀ / 2) (ε₀ / (3 * (MA + 1)))
  let δγ : ℝ := min (γ₀ / 2) (ε₀ / 3)
  have hδβ_pos : 0 < δβ := lt_min (by positivity) (by positivity)
  have hδγ_pos : 0 < δγ := lt_min (by positivity) (by positivity)
  let δA : ℝ := ε₀ / (3 * ((|β₀| + δβ) * N + 1))
  have hδA_pos : 0 < δA := by positivity
  refine ⟨δA, hδA_pos, δβ, hδβ_pos, δγ, hδγ_pos, δp, hδp_pos, ?_⟩
  intro A β γ p q hA hA_close hβ_close hγ_close hp hp_close hq0 hq t ht
  have hβ_nn : 0 ≤ β := by
    linarith [(abs_lt.mp (hβ_close.trans_le (min_le_left _ _))).1]
  have hγ_nn : 0 ≤ γ := by
    linarith [(abs_lt.mp (hγ_close.trans_le (min_le_left _ _))).1]
  have hq_mem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA hβ_nn hγ_nn (hq0 ▸ hp) hq
  have hq₀_mem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA₀ hβ₀.le hγ₀.le (hq₀0 ▸ hp₀) hq₀
  have hε_le : δβ * MA + (|β₀| + δβ) * N * δA + δγ ≤ ε₀ := by
    have h1 : δβ * MA ≤ ε₀ / 3 := by
      calc δβ * MA ≤ (ε₀ / (3 * (MA + 1))) * MA :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hMA_nn
        _ ≤ (ε₀ / (3 * (MA + 1))) * (MA + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε₀ / 3 := by field_simp [(by positivity : 0 < MA + 1).ne']
    have h2 : (|β₀| + δβ) * N * δA ≤ ε₀ / 3 := by
      have hpos : 0 < (|β₀| + δβ) * N + 1 := by positivity
      calc (|β₀| + δβ) * N * δA
        _ ≤ ((|β₀| + δβ) * N + 1) * (ε₀ / (3 * ((|β₀| + δβ) * N + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) hδA_pos.le
        _ = ε₀ / 3 := by field_simp [hpos.ne']
    linarith [min_le_right (γ₀ / 2) (ε₀ / 3)]
  have hgron := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ ↦ networkSIRField A₀ β₀ γ₀) (s := fun _ ↦ networkSIRSimplex ι) (K := K)
    (f := q) (f' := fun s ↦ networkSIRField A β γ (q s))
    (g := q₀) (g' := fun s ↦ networkSIRField A₀ β₀ γ₀ (q₀ s))
    (a := 0) (b := T) (εf := ε₀) (εg := 0) (δ := δp)
    (fun _ _ ↦ hlip)
    (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hq s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ (dist_networkSIRField_le hδA_pos.le hδβ_pos.le hδγ_pos.le
      (fun i j ↦ (hA_close i j).le) hβ_close.le hγ_close.le (hq_mem s hs.1)).trans hε_le)
    (fun s hs ↦ hq_mem s hs.1)
    (hq₀.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hq₀ s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ ↦ by rw [dist_self])
    (fun s hs ↦ hq₀_mem s hs.1)
    (by rw [hq0, hq₀0]; exact hp_close.le)
    t ht
  rw [add_zero, sub_zero] at hgron
  have hmono := gronwallBound_mono hδp_pos.le hε₀_pos.le hK_pos.le ht.2
  have hbound : gronwallBound δp K ε₀ T < η := by
    rw [gronwallBound_of_K_ne_0 hK_pos.ne']
    have hterm1 : δp * E = η / 3 := by dsimp [δp]; field_simp [hE_pos.ne']
    have hterm2 : ε₀ / (K : ℝ) * (E - 1) ≤ η / 3 := by
      have heq : ε₀ / (K : ℝ) * E = η / 3 := by
        dsimp [ε₀]; field_simp [hK_pos.ne', hE_pos.ne']
      linarith [mul_le_mul_of_nonneg_left (show E - 1 ≤ E by linarith)
        (show 0 ≤ ε₀ / (K : ℝ) by positivity)]
    change δp * E + ε₀ / (K : ℝ) * (E - 1) < η
    linarith
  exact (hgron.trans hmono).trans_lt hbound

end FiniteNodes

end Papers.arxiv_2105_01538
