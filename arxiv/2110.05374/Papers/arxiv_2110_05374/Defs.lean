module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Independence.DependencyGraph

import Mathlib.Probability.Independence.Basic

/-!
# Hamming Lipschitz Observables, McDiarmid's Inequality, and Dependency Graph Bridges

Foundational definitions and preliminary results for *When Janson meets McDiarmid: Bounded
difference inequalities under graph-dependence* (`arXiv:2110.05374v2`, Rui-Ray Zhang), proved
under standard Lean axioms:

- Hamming `c`-Lipschitz observables (`IsHammingLipschitz`) on product spaces `∀ i, α i` and their
  equivalence with coordinatewise bounded differences (`ProbabilityTheory.HasBoundedDifferences`).
- McDiarmid's bounded differences inequality (`mcdiarmid_inequality`) and sub-Gaussian MGF bound
  for independent random variables on an arbitrary probability space.
- Properties of strong dependency graphs (`ProbabilityTheory.IsStrongDependencyGraph`): complete
  graph universality, induced subgraph restriction, equivalence reindexing, and closed/external
  neighborhood disjointness characterizations.

## Main declarations

- `Papers.arxiv_2110_05374.IsHammingLipschitz`, `isHammingLipschitz_def`,
  `isHammingLipschitz_iff_sum_ite`, `isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences`,
  `isHammingLipschitz_iff_hasBoundedDifferences`.
- `Papers.arxiv_2110_05374.integrable_comp_of_isHammingLipschitz`,
  `Papers.arxiv_2110_05374.hasSubgaussianMGF_of_iIndepFun`,
  `Papers.arxiv_2110_05374.mcdiarmid_inequality`.
- `Papers.arxiv_2110_05374.isStrongDependencyGraph_top`,
  `Papers.arxiv_2110_05374.isStrongDependencyGraph_induce`,
  `Papers.arxiv_2110_05374.isStrongDependencyGraph_reindex`,
  `Papers.arxiv_2110_05374.disjoint_setClosedNeighborSet_iff`,
  `Papers.arxiv_2110_05374.disjoint_finsetClosedNeighborFinset_iff`.

## Source correspondence

Corresponds to `main1.tex` (`arXiv:2110.05374v2`):
- Section 1 (`\label{lip}`, lines 207--218): `IsHammingLipschitz`, `isHammingLipschitz_iff_sum_ite`.
- Section 1 (`\label{McDiarmid's inequality}`, lines 223--234):
  `mcdiarmid_inequality`.
- Section 1 (`\label{dep graph}`, lines 251--273): reuses
  `ProbabilityTheory.IsStrongDependencyGraph`; `isStrongDependencyGraph_top` proves the `K_n`
  universality claim on lines 269--270.
- Section 3 (lines 848--854): reuses `SimpleGraph.neighborFinset`,
  `SimpleGraph.closedNeighborFinset`, `SimpleGraph.finsetClosedNeighborFinset`, and
  `SimpleGraph.externalNeighborFinset`, with bridges `disjoint_setClosedNeighborSet_iff` and
  `disjoint_finsetClosedNeighborFinset_iff`.

## Formalization Notes

None (line 849 of `main1.tex` contains a harmless dummy-variable typo `{v ∈ V(G) : {u, v} ∈ E(G)}`
for `{u ∈ V(G) : {u, v} ∈ E(G)}`).
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Hamming `c`-Lipschitz Observables -/

section HammingLipschitz

variable {V : Type*} {α : V → Type*}

/-- A real-valued function `f : (∀ i, α i) → ℝ` is **Hamming `c`-Lipschitz** if `∀ i, 0 ≤ c i`
and `|f x - f x'| ≤ ∑ i ∈ S, c i` whenever `x` and `x'` agree outside a finite set `S : Finset V`.
On finite index types `V`, this is equivalent to `|f x - f x'| ≤ ∑ i, c i * 1_{x i ≠ x' i}`. -/
def IsHammingLipschitz (f : (∀ i, α i) → ℝ) (c : V → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧
    ∀ x x' : ∀ i, α i, ∀ S : Finset V, (∀ i ∉ S, x i = x' i) → |f x - f x'| ≤ ∑ i ∈ S, c i

theorem isHammingLipschitz_def (f : (∀ i, α i) → ℝ) (c : V → ℝ) :
    IsHammingLipschitz f c ↔
      (∀ i, 0 ≤ c i) ∧
        ∀ x x' : ∀ i, α i, ∀ S : Finset V, (∀ i ∉ S, x i = x' i) → |f x - f x'| ≤ ∑ i ∈ S, c i :=
  Iff.rfl

/-- Coordinatewise nonnegativity `0 ≤ c i` of Hamming Lipschitz coefficients. -/
theorem IsHammingLipschitz.nonneg {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) (i : V) : 0 ≤ c i :=
  hf.1 i

/-- Subset-oscillation bound `|f x - f x'| ≤ ∑ i ∈ S, c i` when `x` and `x'` agree outside `S`. -/
theorem IsHammingLipschitz.abs_sub_le {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) {x x' : ∀ i, α i} {S : Finset V}
    (hxx' : ∀ i ∉ S, x i = x' i) : |f x - f x'| ≤ ∑ i ∈ S, c i :=
  hf.2 x x' S hxx'

/-- Global oscillation bound `|f x - f x'| ≤ ∑ i, c i` on a finite coordinate set `V`. -/
theorem IsHammingLipschitz.abs_sub_le_sum [Fintype V] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) (x x' : ∀ i, α i) : |f x - f x'| ≤ ∑ i, c i :=
  hf.2 x x' Finset.univ fun _ h ↦ absurd (Finset.mem_univ _) h

/-- Pointwise bound `|f x| ≤ (∑ i, c i) + |f x₀|` relative to any base point `x₀`. -/
theorem IsHammingLipschitz.abs_le_sum_add_abs [Fintype V] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) (x₀ x : ∀ i, α i) : |f x| ≤ (∑ i, c i) + |f x₀| := by
  have h := hf.abs_sub_le_sum x x₀
  linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)]

/-- Hamming-indicator characterization `|f x - f x'| ≤ ∑ i, if x i = x' i then 0 else c i`. -/
theorem isHammingLipschitz_iff_sum_ite [Fintype V] [∀ i, DecidableEq (α i)]
    {f : (∀ i, α i) → ℝ} {c : V → ℝ} :
    IsHammingLipschitz f c ↔
      (∀ i, 0 ≤ c i) ∧ ∀ x x' : ∀ i, α i, |f x - f x'| ≤ ∑ i, if x i = x' i then 0 else c i := by
  classical
  refine ⟨fun h ↦ ⟨h.nonneg, fun x x' ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ?_⟩
  · refine (h.abs_sub_le (S := Finset.univ.filter fun i ↦ x i ≠ x' i) fun i hi ↦ by
        simpa using hi).trans_eq ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases heq : x i = x' i <;> simp [heq]
  · rw [isHammingLipschitz_def]
    refine ⟨hc, fun x x' S hxx' ↦ (h x x').trans ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [hxx' i hiS]]
    exact Finset.sum_le_sum fun i _ ↦ by by_cases heq : x i = x' i <;> simp [heq, hc i]

/-- Every Hamming `c`-Lipschitz function satisfies `ProbabilityTheory.HasBoundedDifferences f c`. -/
theorem IsHammingLipschitz.hasBoundedDifferences {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) : HasBoundedDifferences f c :=
  hasBoundedDifferences_iff.mpr fun i x x' hxx' ↦ by
    simpa using hf.abs_sub_le (S := {i}) fun j hj ↦ hxx' j (Finset.notMem_singleton.mp hj)

/-- `IsHammingLipschitz f c` is equivalent to `(∀ i, 0 ≤ c i) ∧ HasBoundedDifferences f c`. -/
@[simp, grind =]
theorem isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences {f : (∀ i, α i) → ℝ} {c : V → ℝ} :
    IsHammingLipschitz f c ↔ (∀ i, 0 ≤ c i) ∧ HasBoundedDifferences f c := by
  classical
  refine ⟨fun hf ↦ ⟨hf.nonneg, hf.hasBoundedDifferences⟩, fun ⟨hc, hbd⟩ ↦ ?_⟩
  rw [isHammingLipschitz_def]
  refine ⟨hc, fun x x' S h ↦ ?_⟩
  let g : (∀ i : S, α i.1) → ℝ := fun y ↦ f fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j
  have hg_bd : HasBoundedDifferences g (fun i : S ↦ c i.1) :=
    hasBoundedDifferences_iff.mpr fun i y y' hyy' ↦
      (hasBoundedDifferences_iff.mp hbd) i.1 _ _ fun j hji ↦ by
        split_ifs with hj
        · exact hyy' ⟨j, hj⟩ fun e ↦ hji (congrArg Subtype.val e)
        · rfl
  rw [show f x = g (fun i : S ↦ x i.1) from by dsimp [g]; congr 1; funext j; split_ifs <;> rfl,
      show f x' = g (fun i : S ↦ x' i.1) from by
        dsimp [g]; congr 1; funext j; by_cases hj : j ∈ S <;> simp [hj, h]]
  exact (hg_bd.abs_sub_le_sum (fun i : S ↦ x i.1) (fun i : S ↦ x' i.1)).trans_eq
    (Finset.sum_attach S c)

/-- On a nonempty product space, `IsHammingLipschitz f c` coincides with `HasBoundedDifferences`. -/
theorem isHammingLipschitz_iff_hasBoundedDifferences [Nonempty (∀ i, α i)]
    {f : (∀ i, α i) → ℝ} {c : V → ℝ} :
    IsHammingLipschitz f c ↔ HasBoundedDifferences f c :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨h.nonneg, h⟩⟩

/-- Monotonicity of `IsHammingLipschitz` in the Lipschitz weight vector `c`. -/
theorem IsHammingLipschitz.mono {f : (∀ i, α i) → ℝ} {c d : V → ℝ}
    (hf : IsHammingLipschitz f c) (hcd : ∀ i, c i ≤ d i) : IsHammingLipschitz f d :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ (hf.nonneg i).trans (hcd i), hf.hasBoundedDifferences.mono hcd⟩

/-- Constant functions are Hamming `0`-Lipschitz. -/
theorem isHammingLipschitz_const (a : ℝ) : IsHammingLipschitz (fun _ : ∀ i, α i ↦ a) 0 :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun _ ↦ le_rfl, hasBoundedDifferences_const a⟩

/-- Negating a Hamming `c`-Lipschitz function preserves `IsHammingLipschitz`. -/
theorem IsHammingLipschitz.neg {f : (∀ i, α i) → ℝ} {c : V → ℝ} (hf : IsHammingLipschitz f c) :
    IsHammingLipschitz (fun x ↦ -f x) c :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨hf.nonneg, hf.hasBoundedDifferences.neg⟩

/-- Adding two Hamming Lipschitz functions adds their coordinate Lipschitz constants. -/
theorem IsHammingLipschitz.add {f g : (∀ i, α i) → ℝ} {c d : V → ℝ}
    (hf : IsHammingLipschitz f c) (hg : IsHammingLipschitz g d) :
    IsHammingLipschitz (fun x ↦ f x + g x) (fun i ↦ c i + d i) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ add_nonneg (hf.nonneg i) (hg.nonneg i),
      hf.hasBoundedDifferences.add hg.hasBoundedDifferences⟩

/-- Subtracting two Hamming Lipschitz functions adds their coordinate Lipschitz constants. -/
theorem IsHammingLipschitz.sub {f g : (∀ i, α i) → ℝ} {c d : V → ℝ}
    (hf : IsHammingLipschitz f c) (hg : IsHammingLipschitz g d) :
    IsHammingLipschitz (fun x ↦ f x - g x) (fun i ↦ c i + d i) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ add_nonneg (hf.nonneg i) (hg.nonneg i),
      hf.hasBoundedDifferences.sub hg.hasBoundedDifferences⟩

/-- Scaling a Hamming `c`-Lipschitz function by `a : ℝ` scales its weights by `|a|`. -/
theorem IsHammingLipschitz.const_mul {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) (a : ℝ) :
    IsHammingLipschitz (fun x ↦ a * f x) (fun i ↦ |a| * c i) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ mul_nonneg (abs_nonneg a) (hf.nonneg i), hf.hasBoundedDifferences.const_mul a⟩

/-- Nonnegative scalar multiplication `a * f x` scales Hamming Lipschitz weights by `a`. -/
theorem IsHammingLipschitz.smul_of_nonneg {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) {a : ℝ} (ha : 0 ≤ a) :
    IsHammingLipschitz (fun x ↦ a * f x) (fun i ↦ a * c i) := by
  simpa only [abs_of_nonneg ha] using hf.const_mul a

/-- Reindexing coordinates along `e : κ ≃ V` pulls back Hamming Lipschitz weights to `c ∘ e`. -/
theorem IsHammingLipschitz.comp_piCongrLeft {κ : Type*} (e : κ ≃ V)
    {f : (∀ i, α i) → ℝ} {c : V → ℝ} (hf : IsHammingLipschitz f c) :
    IsHammingLipschitz (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y)) (fun k ↦ c (e k)) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun k ↦ hf.nonneg (e k), hf.hasBoundedDifferences.comp_piCongrLeft e⟩

/-- Freezing coordinates outside `S : Finset V` at `x₀` yields a Hamming Lipschitz map on `S`. -/
theorem IsHammingLipschitz.restrict_finset [DecidableEq V] {f : (∀ i, α i) → ℝ} {c : V → ℝ}
    (hf : IsHammingLipschitz f c) (S : Finset V) (x₀ : ∀ i, α i) :
    IsHammingLipschitz
      (fun y : ∀ i : S, α i.1 ↦ f fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else x₀ i)
      (fun i : S ↦ c i.1) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ hf.nonneg i.1,
      hasBoundedDifferences_iff.mpr fun i y y' hyy' ↦
        (hasBoundedDifferences_iff.mp hf.hasBoundedDifferences) i.1 _ _ fun j hji ↦ by
          split_ifs with hj
          · exact hyy' ⟨j, hj⟩ fun e ↦ hji (congrArg Subtype.val e)
          · rfl⟩

/-- Composing a Hamming Lipschitz function on `S` with restriction assigns `0` outside `S`. -/
theorem IsHammingLipschitz.comp_finset_restrict [DecidableEq V] {S : Finset V}
    {g : (∀ i : S, α i.1) → ℝ} {c : V → ℝ} (hg : IsHammingLipschitz g (fun i : S ↦ c i.1)) :
    IsHammingLipschitz (fun x : ∀ i, α i ↦ g fun i : S ↦ x i.1)
      (fun i ↦ if i ∈ S then c i else 0) :=
  isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr
    ⟨fun i ↦ by split_ifs with hi <;> [exact hg.nonneg ⟨i, hi⟩; exact le_rfl],
     hasBoundedDifferences_iff.mpr fun i x x' hxx' ↦ by
      split_ifs with hi
      · exact (hasBoundedDifferences_iff.mp hg.hasBoundedDifferences) ⟨i, hi⟩ _ _
          fun j hji ↦ hxx' j.1 fun heq ↦ hji (Subtype.ext heq)
      · have heq : (fun j : S ↦ x j.1) = (fun j : S ↦ x' j.1) :=
          funext fun j ↦ hxx' j.1 fun heq ↦ hi (heq ▸ j.2)
        simp [heq]⟩

end HammingLipschitz

/-! ### 2. Boundedness, Integrability, and McDiarmid's Inequality -/

section McDiarmid

section MeasurableCoords

variable {V Ω₀ : Type*} [MeasurableSpace Ω₀] {α : V → Type*} [∀ i, MeasurableSpace (α i)]

/-- On any finite measure space, `ω ↦ f (fun i ↦ X i ω)` is integrable whenever `f` is measurable
and Hamming `c`-Lipschitz and each `X i` is measurable. -/
theorem integrable_comp_of_isHammingLipschitz [Finite V] {μ : Measure Ω₀} [IsFiniteMeasure μ]
    {X : ∀ i, Ω₀ → α i} (hX : ∀ i, Measurable (X i)) {f : (∀ i, α i) → ℝ}
    (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) :
    Integrable (fun ω ↦ f (fun i ↦ X i ω)) μ := by
  let _ := Fintype.ofFinite V
  by_cases hne : Nonempty Ω₀
  · obtain ⟨ω₀⟩ := hne
    have hmeas : Measurable (fun ω ↦ f (fun i ↦ X i ω)) :=
      hf_meas.comp (Measurable.of_eval fun i ↦ hX i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((∑ i, c i) + |f (fun i ↦ X i ω₀)|)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [Real.norm_eq_abs] using hf_lip.abs_le_sum_add_abs (fun i ↦ X i ω₀) (fun i ↦ X i ω)
  · have _ : IsEmpty Ω₀ := not_nonempty_iff.mp hne
    rw [show μ = 0 from Subsingleton.elim _ _]
    exact integrable_zero_measure

variable [Fintype V]

/-- Sub-Gaussian MGF bound for a measurable Hamming `c`-Lipschitz function of independent
random variables `X : ∀ i, Ω₀ → α i` on a probability space. -/
theorem hasSubgaussianMGF_of_iIndepFun {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ∀ i, Ω₀ → α i} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)
      (∑ i, (c i).toNNReal ^ 2 / 4) μ := by
  let vecX : Ω₀ → ∀ i, α i := fun ω i ↦ X i ω
  have hvec_meas : Measurable vecX := Measurable.of_eval hX_meas
  have _ : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i ↦ ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ]; simp⟩
  have hmap_eq : μ.map vecX = Measure.pi (fun i ↦ μ.map (X i)) :=
    hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have hsubG_pi := hf_lip.hasBoundedDifferences.hasSubgaussianMGF_sub_integral
    (fun i ↦ μ.map (X i)) hf_meas
  rw [← hmap_eq, integral_map hvec_meas.aemeasurable hf_meas.aestronglyMeasurable] at hsubG_pi
  exact hsubG_pi.of_map hvec_meas.aemeasurable

/-- **McDiarmid's bounded differences inequality**: for any measurable Hamming `c`-Lipschitz
function `f : (∀ i, α i) → ℝ` of independent random variables `X : ∀ i, Ω₀ → α i` on a probability
space `(Ω₀, μ)` and any `t > 0`,
`μ.real {ω | t ≤ f (X ω) - ∫ ω', f (X ω') ∂μ} ≤ Real.exp (- 2 * t ^ 2 / ∑ i, c i ^ 2)`. -/
theorem mcdiarmid_inequality {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ∀ i, Ω₀ → α i} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ i, c i ^ 2) := by
  let vecX : Ω₀ → ∀ i, α i := fun ω i ↦ X i ω
  have hvec_meas : Measurable vecX := Measurable.of_eval hX_meas
  have _ : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i ↦ ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ]; simp⟩
  have hmap_eq : μ.map vecX = Measure.pi (fun i ↦ μ.map (X i)) :=
    hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have htail := hf_lip.hasBoundedDifferences.measureReal_sub_integral_ge_le
    (fun i ↦ μ.map (X i)) hf_meas ht.le
  have hmeas_set : MeasurableSet {x : ∀ i, α i | t ≤ f x - ∫ y, f y ∂μ.map vecX} :=
    measurableSet_le measurable_const (hf_meas.sub measurable_const)
  rw [← hmap_eq] at htail
  rw [map_measureReal_apply hvec_meas hmeas_set,
    integral_map hvec_meas.aemeasurable hf_meas.aestronglyMeasurable] at htail
  simpa only [neg_mul, Set.preimage_ofPred_eq] using htail

end MeasurableCoords

/-- Exact degenerate case of McDiarmid's inequality when `∑ i, c i ^ 2 = 0`: for every `t > 0`,
the upper-tail probability is identically `0`. -/
theorem mcdiarmid_measureReal_eq_zero_of_sum_sq_eq_zero {V Ω₀ : Type*} [Fintype V]
    [MeasurableSpace Ω₀] {α : V → Type*} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ∀ i, Ω₀ → α i} {f : (∀ i, α i) → ℝ} {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    (hsum : ∑ i, c i ^ 2 = 0) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} = 0 := by
  have hc0 : ∀ i, c i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)).trans_eq
      hsum) (sq_nonneg (c i))
  have hne : Nonempty Ω₀ := by
    by_contra h
    have _ : IsEmpty Ω₀ := not_nonempty_iff.mp h
    exact IsProbabilityMeasure.ne_zero μ (Subsingleton.elim _ _)
  obtain ⟨ω₀⟩ := hne
  have hconst : ∀ ω, f (fun i ↦ X i ω) = f (fun i ↦ X i ω₀) := fun ω ↦
    sub_eq_zero.mp <| abs_nonpos_iff.mp <|
      (hf_lip.abs_sub_le_sum _ _).trans_eq (Finset.sum_eq_zero fun i _ ↦ hc0 i)
  have hint : ∫ ω', f (fun i ↦ X i ω') ∂μ = f (fun i ↦ X i ω₀) := by simp [hconst]
  have hempty : {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} = ∅ := by
    ext ω; simp [hconst ω, hint, not_le.mpr ht]
  simp [hempty]

end McDiarmid

/-! ### 3. Dependency Graph Properties and Neighborhood Bridges -/

section DependencyGraphBridges

/-- The complete graph `⊤ : SimpleGraph V` is a strong dependency graph for any measurable random
vector `X : ∀ v, Ω₀ → α v` under a zero-or-probability measure. -/
theorem isStrongDependencyGraph_top {V Ω₀ : Type*} [MeasurableSpace Ω₀] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀}
    [IsZeroOrProbabilityMeasure μ] (hX : ∀ v, Measurable (X v)) :
    IsStrongDependencyGraph (⊤ : SimpleGraph V) X μ := by
  refine isStrongDependencyGraph_iff.mpr ⟨hX, fun A B hAB hadj ↦ ?_⟩
  by_cases hA : A = ∅
  · subst hA
    rw [show (fun ω (a : (∅ : Finset V)) ↦ X a.1 ω) = fun _ a ↦ False.elim (by cases a.2)
        from funext₂ fun _ a ↦ False.elim (Finset.notMem_empty _ a.2)]
    exact indepFun_const_left _ _
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hB : B = ∅ := by
      by_contra hBne
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
      exact hadj a ha b hb fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
    subst hB
    rw [show (fun ω (b : (∅ : Finset V)) ↦ X b.1 ω) = fun _ b ↦ False.elim (by cases b.2)
        from funext₂ fun _ b ↦ False.elim (Finset.notMem_empty _ b.2)]
    exact indepFun_const_right _ _

/-- Restricting a `G`-dependent random vector `X` to a vertex subset `F : Set V` yields a
`(G.induce F)`-dependent random vector. -/
theorem isStrongDependencyGraph_induce {V Ω₀ : Type*} [MeasurableSpace Ω₀] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀}
    (hdep : IsStrongDependencyGraph G X μ) (F : Set V) :
    IsStrongDependencyGraph (G.induce F) (fun u : F ↦ X u.1) μ :=
  hdep.comap Subtype.val_injective

/-- Reindexing a `G`-dependent random vector along an equivalence `e : W ≃ V` yields a
`(G.comap e)`-dependent random vector. -/
theorem isStrongDependencyGraph_reindex {V W Ω₀ : Type*} [MeasurableSpace Ω₀] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀}
    (hdep : IsStrongDependencyGraph G X μ) (e : W ≃ V) :
    IsStrongDependencyGraph (G.comap e) (fun w ↦ X (e w)) μ :=
  hdep.comap e.injective

/-- Disjointness from `G.setClosedNeighborSet S` is equivalent to disjointness of `S` and `T`
together with non-adjacency of every `u ∈ S` and `v ∈ T`. -/
theorem disjoint_setClosedNeighborSet_iff {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    Disjoint (G.setClosedNeighborSet S) T ↔ Disjoint S T ∧ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v := by
  simp only [Set.disjoint_left, mem_setClosedNeighborSet]
  exact ⟨fun h ↦ ⟨fun u hu huT ↦ h (Or.inl hu) huT, fun u hu v hv hadj ↦
      h (Or.inr ⟨u, hu, hadj⟩) hv⟩,
    fun ⟨hST, hadj⟩ v hv hvT ↦ hv.elim (fun hvS ↦ hST hvS hvT)
      fun ⟨u, huS, huv⟩ ↦ hadj u huS v hvT huv⟩

/-- The external neighbor finset `G.externalNeighborFinset S` equals the set difference
`G.finsetClosedNeighborFinset S \ S`. -/
theorem externalNeighborFinset_eq_finsetClosedNeighborFinset_sdiff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.externalNeighborFinset S = G.finsetClosedNeighborFinset S \ S := by
  ext v; simp [mem_externalNeighborFinset_iff, mem_finsetClosedNeighborFinset]; tauto

/-- Disjointness from `G.finsetClosedNeighborFinset S` is equivalent to `Disjoint S T` and
non-adjacency between `S` and `T`. -/
theorem disjoint_finsetClosedNeighborFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S T : Finset V) :
    Disjoint (G.finsetClosedNeighborFinset S) T ↔
      Disjoint S T ∧ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v := by
  rw [← Finset.disjoint_coe, coe_finsetClosedNeighborFinset,
    ← Finset.disjoint_coe, disjoint_setClosedNeighborSet_iff]
  rfl

end DependencyGraphBridges

end Papers.arxiv_2110_05374
