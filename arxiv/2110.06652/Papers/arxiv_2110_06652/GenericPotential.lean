module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2110_06652.QuiverCurrents

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Quiver Potentials, Cyclic Derivatives, Trace Vanishing, and Generic Potentials

This module formalizes quiver potentials on finite-dimensional complex representations, cyclic
derivatives of simple oriented cycles, Euler homogeneity along a cut, generic trace vanishing on
critical loci of quiver potentials, and the space of generic potentials from Section 3.2 and
Appendix A.5 of Pierre Descombes and Boris Pioline, *On the existence of scaling multi-centered
black holes* (`arXiv:2110.06652v3`).

## Main declarations

* `Papers.arxiv_2110_06652.simpleCycleTrace`, `Papers.arxiv_2110_06652.complPath`,
  `Papers.arxiv_2110_06652.cycleDeriv`: closed-cycle trace functional and cyclic derivative of a
  simple oriented cycle on `TauCeti.dimensionRepSpace ℂ V d`, together with rotation invariance
  (`simpleCycleTrace_eq_cycleTrace`), gauge invariance (`simpleCycleTrace_smul`), trace-derivative
  identities (`trace_comp_cycleDeriv`, `trace_cycleDeriv_comp`), and directional derivatives
  (`hasDerivAt_simpleCycleTrace`).
* `Papers.arxiv_2110_06652.potentialTraceVal`, `Papers.arxiv_2110_06652.potentialDeriv`,
  `Papers.arxiv_2110_06652.IsPotentialSolution`: quiver potential trace, F-term cyclic
  derivatives, critical-point characterization via directional and Fréchet derivatives, and Euler
  homogeneity along a cycle cut (`potentialTraceVal_eq_sum_trace_comp_potentialDeriv`).
* `Papers.arxiv_2110_06652.exists_dense_open_trace_vanishing`,
  `Papers.arxiv_2110_06652.exists_dense_open_abelian_cycle_vanishing`: generic vanishing of all
  individual simple-cycle traces $\mathrm{Tr}(w)$ (`w ∈ C`) on critical loci when each cycle in `C`
  meets a subset of arrows `I` in a single arrow (Lemma A.8).
* `Papers.arxiv_2110_06652.cutSupportedCycles`,
  `Papers.arxiv_2110_06652.genericPotentialSet`,
  `Papers.arxiv_2110_06652.isOpen_genericPotentialSet`,
  `Papers.arxiv_2110_06652.dense_genericPotentialSet`,
  `Papers.arxiv_2110_06652.exists_vanishing_arrow_of_mem_genericPotentialSet`: open dense set of
  generic potentials and vanishing-arrow consequences for Abelian critical points
  (Definition A.9, Proposition A.10).

## Source correspondence

* Section 3.2, Appendix A.5 (Lemma A.8, Definition A.9).

## Formalization notes

* Relative to Definition A.9 (`refscaling.tex` line 2039), `genericPotentialSetFor V d` intersects
  the trace-vanishing dense open loci over all arrow subsets `I : Finset (Total V)` and all
  sub-collections `C ⊆ cutSupportedCycles I` (rather than only weak cuts `I` and
  `C = cutSupportedCycles I`), supporting arbitrary strong-cut restrictions as well as weak cuts
  while remaining proved open and dense (`isOpen_genericPotentialSetFor`,
  `dense_genericPotentialSetFor`, `isOpen_genericPotentialSet`, `dense_genericPotentialSet`).
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology
open scoped BigOperators Topology ContDiff

universe u v

/-! ### 1. Simple-Cycle Traces and Cyclic Derivatives on `TauCeti.dimensionRepSpace` -/

section CycleTracesAndDerivs

variable {V : Type u} [Quiver.{v} V]

private theorem evalPath_congr {d : V → ℕ} {x y : V} (p : Path x y)
    {φ₁ φ₂ : TauCeti.dimensionRepSpace ℂ V d}
    (h : ∀ e ∈ p.toTotalList, φ₁ e.left e.right e.hom = φ₂ e.left e.right e.hom) :
    φ₁.evalPath p = φ₂.evalPath p := by
  induction p with
  | nil => rw [TauCeti.RepSpace.evalPath_nil, TauCeti.RepSpace.evalPath_nil]
  | @cons u z q a ih =>
    rw [TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_cons,
      ih fun e he ↦ h e (by rw [Path.toTotalList_cons]; exact List.mem_append_left _ he),
      h ⟨u, z, a⟩ (by rw [Path.toTotalList_cons]; simp)]

/-- The trace $\mathrm{Tr}(w)|_\phi \in \mathbb{C}$ of a simple oriented cycle `w : SimpleCycle V`
evaluated on a $d$-dimensional representation `φ : TauCeti.dimensionRepSpace ℂ V d`. -/
noncomputable def simpleCycleTrace {d : V → ℕ} (w : SimpleCycle V)
    (φ : TauCeti.dimensionRepSpace ℂ V d) : ℂ :=
  φ.cycleTrace w.isSimpleCycle.choose_spec.choose

/-- Evaluating `simpleCycleTrace w φ` agrees with `φ.cycleTrace c` for every vertex-simple closed
path `c` whose arrow set is `w.arrows`. -/
theorem simpleCycleTrace_eq_cycleTrace {d : V → ℕ} (w : SimpleCycle V)
    (φ : TauCeti.dimensionRepSpace ℂ V d) {x : V} (c : Path x x) (hc : c.IsCycle)
    (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ c.toTotalList) :
    simpleCycleTrace w φ = φ.cycleTrace c := by
  have hspec := w.isSimpleCycle.choose_spec.choose_spec
  obtain ⟨p₁, p₂, hc₀, hc₁⟩ := w.exists_cyclic_rotation hspec.1 hspec.2 hc hmem
  change φ.cycleTrace w.isSimpleCycle.choose_spec.choose = φ.cycleTrace c
  rw [hc₀, hc₁, TauCeti.RepSpace.cycleTrace_comp_comm]

/-- Evaluating `simpleCycleTrace` on `SimpleCycle.ofPath c hc` reduces to `φ.cycleTrace c`. -/
@[simp]
theorem simpleCycleTrace_ofPath {d : V → ℕ} {x : V} (c : Path x x) (hc : c.IsCycle)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    simpleCycleTrace (SimpleCycle.ofPath c hc) φ = φ.cycleTrace c :=
  simpleCycleTrace_eq_cycleTrace (SimpleCycle.ofPath c hc) φ c hc
    (SimpleCycle.mem_arrows_ofPath c hc)

/-- Gauge invariance of `simpleCycleTrace` under `TauCeti.GaugeGroup`. -/
@[simp]
theorem simpleCycleTrace_smul {d : V → ℕ} (w : SimpleCycle V)
    (g : TauCeti.GaugeGroup ℂ (fun i ↦ Fin (d i) → ℂ))
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    simpleCycleTrace w (g • φ) = simpleCycleTrace w φ :=
  TauCeti.RepSpace.cycleTrace_smul w.isSimpleCycle.choose_spec.choose g φ

/-- `simpleCycleTrace w φ` depends only on the arrow maps of `φ` along `w.arrows`. -/
theorem simpleCycleTrace_congr {d : V → ℕ} (w : SimpleCycle V)
    {φ₁ φ₂ : TauCeti.dimensionRepSpace ℂ V d}
    (h : ∀ e ∈ w.arrows, φ₁ e.left e.right e.hom = φ₂ e.left e.right e.hom) :
    simpleCycleTrace w φ₁ = simpleCycleTrace w φ₂ := by
  rcases w.isSimpleCycle with ⟨x, c, hc, hmem⟩
  rw [simpleCycleTrace_eq_cycleTrace w φ₁ c hc hmem, simpleCycleTrace_eq_cycleTrace w φ₂ c hc hmem,
    TauCeti.RepSpace.cycleTrace_def, TauCeti.RepSpace.cycleTrace_def,
    evalPath_congr c fun e he ↦ h e ((hmem e).mpr he)]

/-- For a simple cycle `w` and an arrow `a ∈ w.arrows`, the unique complementary path
`q : Path a.right a.left` such that `a.hom.toPath.comp q` is a vertex-simple cycle with arrow set
`w.arrows`. -/
noncomputable def complPath (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows) :
    Path a.right a.left :=
  (w.existsUnique_complPath ha).choose

/-- Defining cycle property of `complPath w ha`. -/
theorem complPath_spec (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows) :
    (a.hom.toPath.comp (complPath w ha)).IsCycle ∧
      ∀ e : Total V, e ∈ w.arrows ↔ e ∈ (a.hom.toPath.comp (complPath w ha)).toTotalList :=
  (w.existsUnique_complPath ha).choose_spec.1

/-- Uniqueness characterization of `complPath w ha`. -/
theorem eq_complPath_of_isCycle (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows)
    {q : Path a.right a.left} (hc : (a.hom.toPath.comp q).IsCycle)
    (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ (a.hom.toPath.comp q).toTotalList) :
    q = complPath w ha :=
  (w.existsUnique_complPath ha).choose_spec.2 q ⟨hc, hmem⟩

/-- The arrow list of `complPath w ha` has no duplicate bundled arrows. -/
theorem nodup_toTotalList_complPath (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows) :
    (complPath w ha).toTotalList.Nodup := by
  have hnd := nodup_toTotalList_of_isCycle (complPath_spec w ha).1
  rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.nodup_cons] at hnd
  exact hnd.2

/-- An arrow `e` is traversed by `complPath w ha` iff `e ∈ w.arrows` and `e ≠ a`. -/
theorem mem_toTotalList_complPath_iff (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows)
    (e : Total V) :
    e ∈ (complPath w ha).toTotalList ↔ e ∈ w.arrows ∧ e ≠ a := by
  have hspec := complPath_spec w ha
  have hnd := nodup_toTotalList_of_isCycle hspec.1
  have hmem := hspec.2 e
  rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.nodup_cons] at hnd
  rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.mem_cons] at hmem
  exact ⟨fun he ↦ ⟨hmem.mpr (Or.inr he), fun hea ↦ hnd.1 (hea ▸ he)⟩,
    fun ⟨hew, hne⟩ ↦ (hmem.mp hew).resolve_left hne⟩

/-- Cyclic derivative $\partial_a w|_\phi : \mathbb{C}^{d_{t(a)}} \to \mathbb{C}^{d_{s(a)}}$ of a
simple oriented cycle `w : SimpleCycle V` with respect to an arrow `a : Total V` at a
representation `φ : TauCeti.dimensionRepSpace ℂ V d`. -/
noncomputable def cycleDeriv {d : V → ℕ} (w : SimpleCycle V) (a : Total V)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    (Fin (d a.right) → ℂ) →ₗ[ℂ] (Fin (d a.left) → ℂ) := by
  classical
  exact if ha : a ∈ w.arrows then φ.evalPath (complPath w ha) else 0

/-- For `a ∈ w.arrows`, `cycleDeriv w a φ` evaluates `φ` along `complPath w ha`. -/
theorem cycleDeriv_of_mem {d : V → ℕ} (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    cycleDeriv w a φ = φ.evalPath (complPath w ha) := by
  classical
  exact dite_eq_left (ha : a ∈ w.arrows)

/-- For `a ∉ w.arrows`, the cyclic derivative `cycleDeriv w a φ` vanishes. -/
@[simp]
theorem cycleDeriv_of_not_mem {d : V → ℕ} (w : SimpleCycle V) {a : Total V} (ha : a ∉ w.arrows)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    cycleDeriv w a φ = 0 := by
  classical
  exact dite_eq_right (ha : a ∉ w.arrows)

/-- `cycleDeriv w a φ` depends only on the arrow maps of `φ` on `w.arrows` other than `a`. -/
theorem cycleDeriv_congr {d : V → ℕ} (w : SimpleCycle V) (a : Total V)
    {φ₁ φ₂ : TauCeti.dimensionRepSpace ℂ V d}
    (h : ∀ e ∈ w.arrows, e ≠ a → φ₁ e.left e.right e.hom = φ₂ e.left e.right e.hom) :
    cycleDeriv w a φ₁ = cycleDeriv w a φ₂ := by
  by_cases ha : a ∈ w.arrows
  · rw [cycleDeriv_of_mem w ha φ₁, cycleDeriv_of_mem w ha φ₂]
    exact evalPath_congr (complPath w ha) fun e he ↦
      have ⟨hew, hne⟩ := (mem_toTotalList_complPath_iff w ha e).mp he
      h e hew hne
  · rw [cycleDeriv_of_not_mem w ha, cycleDeriv_of_not_mem w ha]

/-- For `a ∈ w.arrows`, $\mathrm{Tr}(\partial_a w|_\phi \circ \phi_a) = \mathrm{Tr}(w)|_\phi$. -/
theorem trace_cycleDeriv_comp {d : V → ℕ} (w : SimpleCycle V) {a : Total V}
    (ha : a ∈ w.arrows) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    LinearMap.trace ℂ (Fin (d a.left) → ℂ)
      ((cycleDeriv w a φ).comp (φ a.left a.right a.hom)) = simpleCycleTrace w φ := by
  have hspec := complPath_spec w ha
  rw [cycleDeriv_of_mem w ha φ, simpleCycleTrace_eq_cycleTrace w φ _ hspec.1 hspec.2,
    TauCeti.RepSpace.cycleTrace_def, TauCeti.RepSpace.evalPath_comp,
    TauCeti.RepSpace.evalPath_toPath]

/-- For `a ∈ w.arrows`, $\mathrm{Tr}(\phi_a \circ \partial_a w|_\phi) = \mathrm{Tr}(w)|_\phi$. -/
theorem trace_comp_cycleDeriv {d : V → ℕ} (w : SimpleCycle V) {a : Total V}
    (ha : a ∈ w.arrows) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    LinearMap.trace ℂ (Fin (d a.right) → ℂ)
      ((φ a.left a.right a.hom).comp (cycleDeriv w a φ)) = simpleCycleTrace w φ := by
  rw [LinearMap.trace_comp_comm', trace_cycleDeriv_comp w ha φ]

private def pathDeriv {d : V → ℕ} (φ δφ : TauCeti.dimensionRepSpace ℂ V d) :
    ∀ {x y : V}, Path x y → ((Fin (d x) → ℂ) →ₗ[ℂ] (Fin (d y) → ℂ))
  | _, _, .nil => 0
  | _, _, .cons p e => (δφ _ _ e).comp (φ.evalPath p) + (φ _ _ e).comp (pathDeriv φ δφ p)

private theorem vec_basis_sum {n : ℕ} (u : Fin n → ℂ) :
    u = ∑ k : Fin n, u k • Pi.single k (1 : ℂ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private theorem hasDerivAt_evalPath_entry {d : V → ℕ} (φ δφ : TauCeti.dimensionRepSpace ℂ V d)
    {x y : V} (p : Path x y) (u : Fin (d x) → ℂ) (j : Fin (d y)) :
    HasDerivAt (fun t : ℂ ↦ (φ + t • δφ).evalPath p u j) (pathDeriv φ δφ p u j) 0 := by
  induction p with
  | nil => simpa [TauCeti.RepSpace.evalPath_nil, pathDeriv] using hasDerivAt_const (0 : ℂ) (u j)
  | @cons x' z q e ih =>
    have hfun : (fun t : ℂ ↦ (φ + t • δφ).evalPath (q.cons e) u j) =
        fun t : ℂ ↦ ∑ k : Fin (d x'),
          ((φ + t • δφ).evalPath q u k * φ x' z e (Pi.single k 1) j +
            (t * (φ + t • δφ).evalPath q u k) * δφ x' z e (Pi.single k 1) j) := by
      ext t
      rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply, TauCeti.RepSpace.add_apply,
        TauCeti.RepSpace.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [vec_basis_sum ((φ + t • δφ).evalPath q u)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    have hsum : HasDerivAt
        (fun t : ℂ ↦ ∑ k : Fin (d x'),
          ((φ + t • δφ).evalPath q u k * φ x' z e (Pi.single k 1) j +
            (t * (φ + t • δφ).evalPath q u k) * δφ x' z e (Pi.single k 1) j))
        (∑ k : Fin (d x'),
          (pathDeriv φ δφ q u k * φ x' z e (Pi.single k 1) j +
            (1 * (φ + (0 : ℂ) • δφ).evalPath q u k + 0 * pathDeriv φ δφ q u k) *
              δφ x' z e (Pi.single k 1) j)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦
        ((ih k).mul_const _).add (((hasDerivAt_id (0 : ℂ)).mul (ih k)).mul_const _)
    convert hsum using 1
    simp only [zero_smul, add_zero, one_mul, zero_mul, pathDeriv, LinearMap.add_apply,
      LinearMap.comp_apply, Pi.add_apply]
    have hφ : φ x' z e (pathDeriv φ δφ q u) j =
        ∑ k : Fin (d x'), pathDeriv φ δφ q u k * φ x' z e (Pi.single k 1) j := by
      conv_lhs => rw [vec_basis_sum (pathDeriv φ δφ q u)]
      simp [map_sum, map_smul, Finset.sum_apply]
    have hδ : δφ x' z e (φ.evalPath q u) j =
        ∑ k : Fin (d x'), φ.evalPath q u k * δφ x' z e (Pi.single k 1) j := by
      conv_lhs => rw [vec_basis_sum (φ.evalPath q u)]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [hφ, hδ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

private theorem trace_linearMap_eq_sum {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (Fin n → ℂ) f = ∑ j : Fin n, f (Pi.single j 1) j := by
  have h := Matrix.trace_toLin'_eq (LinearMap.toMatrix' f)
  rwa [Matrix.toLin'_toMatrix'] at h

private theorem cons_comp_eq_comp_toPath {u x z y : V} (r : Path u x) (e : x ⟶ z)
    (q : Path z y) : (r.cons e).comp q = r.comp (e.toPath.comp q) := by
  induction q with
  | nil => rfl
  | cons q' a ih => rw [Path.comp_cons, ih, Path.comp_cons, Path.comp_cons]

private theorem trace_evalPath_comp_pathDeriv {d : V → ℕ} (w : SimpleCycle V)
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) {v₀ : V} {c : Path v₀ v₀}
    (hc : c.IsCycle) (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ c.toTotalList) :
    ∀ {y : V} (p : Path v₀ y) (q : Path y v₀), p.comp q = c →
      LinearMap.trace ℂ (Fin (d v₀) → ℂ) ((φ.evalPath q).comp (pathDeriv φ δφ p)) =
        (p.toTotalList.map fun a : Total V ↦
          LinearMap.trace ℂ (Fin (d a.left) → ℂ)
            ((cycleDeriv w a φ).comp (δφ a.left a.right a.hom))).sum := by
  intro y p
  induction p with
  | nil => intro q _; simp [pathDeriv, Path.toTotalList_nil]
  | @cons x z r e ih =>
    intro q hpq
    rw [pathDeriv, LinearMap.comp_add, map_add, Path.toTotalList_cons, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    have hpq' : r.comp (e.toPath.comp q) = c := (cons_comp_eq_comp_toPath r e q).symm.trans hpq
    have hrec := ih (e.toPath.comp q) hpq'
    rw [TauCeti.RepSpace.evalPath_comp, TauCeti.RepSpace.evalPath_toPath,
      LinearMap.comp_assoc] at hrec
    let a : Total V := ⟨x, z, e⟩
    have ha : a ∈ w.arrows := by
      rw [hmem, ← hpq, Path.toTotalList_comp, Path.toTotalList_cons]; simp [a]
    have hperm : List.Perm (a.hom.toPath.comp (q.comp r)).toTotalList c.toTotalList := by
      rw [← hpq']
      simp only [a, Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
        ← List.append_assoc]
      exact List.perm_append_comm (l₁ := ⟨x, z, e⟩ :: q.toTotalList) (l₂ := r.toTotalList)
    have hrot_cycle : (a.hom.toPath.comp (q.comp r)).IsCycle := ⟨by simp [a], by
      rw [← map_left_toTotalList]
      exact (hperm.map Total.left).nodup_iff.mpr (by rw [map_left_toTotalList]; exact hc.2)⟩
    have hcompl : q.comp r = complPath w ha :=
      eq_complPath_of_isCycle w ha hrot_cycle fun b ↦ (hmem b).trans hperm.symm.mem_iff
    have hterm : LinearMap.trace ℂ (Fin (d v₀) → ℂ)
        ((φ.evalPath q).comp ((δφ x z e).comp (φ.evalPath r))) =
        LinearMap.trace ℂ (Fin (d a.left) → ℂ)
          ((cycleDeriv w a φ).comp (δφ a.left a.right a.hom)) := by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
        ← TauCeti.RepSpace.evalPath_comp]
      change LinearMap.trace ℂ (Fin (d a.left) → ℂ)
        ((φ.evalPath (q.comp r)).comp (δφ a.left a.right a.hom)) = _
      rw [hcompl, ← cycleDeriv_of_mem w ha φ]
    rw [hterm, hrec, add_comm]

/-- Directional derivative of `simpleCycleTrace w` at `φ` along `δφ`:
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Tr}(w)|_{\phi + t\,\delta\phi}
= \sum_{a \in Q_1} \mathrm{Tr}(\partial_a w|_\phi \circ \delta\phi_a)$. -/
theorem hasDerivAt_simpleCycleTrace [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (w : SimpleCycle V) (φ δφ : TauCeti.dimensionRepSpace ℂ V d) :
    HasDerivAt (fun t : ℂ ↦ simpleCycleTrace w (φ + t • δφ))
      (∑ a : Total V, LinearMap.trace ℂ (Fin (d a.left) → ℂ)
        ((cycleDeriv w a φ).comp (δφ a.left a.right a.hom))) 0 := by
  classical
  rcases w.isSimpleCycle with ⟨v₀, c, hc, hmem⟩
  have hfun : (fun t : ℂ ↦ simpleCycleTrace w (φ + t • δφ)) =
      fun t : ℂ ↦ ∑ j : Fin (d v₀), (φ + t • δφ).evalPath c (Pi.single j 1) j :=
    funext fun t ↦ by
      rw [simpleCycleTrace_eq_cycleTrace w (φ + t • δφ) c hc hmem,
        TauCeti.RepSpace.cycleTrace_def, trace_linearMap_eq_sum]
  rw [hfun]
  convert HasDerivAt.fun_sum (fun j _ ↦ hasDerivAt_evalPath_entry φ δφ c (Pi.single j 1) j) using 1
  rw [← trace_linearMap_eq_sum]
  have htr := trace_evalPath_comp_pathDeriv w φ δφ hc hmem c Path.nil (by simp)
  rw [TauCeti.RepSpace.evalPath_nil, LinearMap.id_comp] at htr
  have hfin : w.arrows = c.toTotalList.toFinset := by ext e; rw [hmem, List.mem_toFinset]
  rw [htr, ← List.sum_toFinset _ (nodup_toTotalList_of_isCycle hc), ← hfin]
  exact (Finset.sum_subset (Finset.subset_univ w.arrows) fun a _ ha ↦ by
    rw [cycleDeriv_of_not_mem w ha, LinearMap.zero_comp, map_zero]).symm

end CycleTracesAndDerivs

/-! ### 2. Quiver Potentials, Euler Homogeneity, and Abelian Specialization -/

section Potentials

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Potential trace value $\mathrm{Tr}(W)|_\phi = \sum_{w \in Q_2} \nu_w \mathrm{Tr}(w)|_\phi$
for a potential `ν : SimpleCycle V → ℂ` on `φ : TauCeti.dimensionRepSpace ℂ V d`. -/
noncomputable def potentialTraceVal {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) : ℂ :=
  ∑ w : SimpleCycle V, ν w * simpleCycleTrace w φ

/-- Gauge invariance of `potentialTraceVal` under `TauCeti.GaugeGroup`. -/
@[simp]
theorem potentialTraceVal_smul {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (g : TauCeti.GaugeGroup ℂ (fun i ↦ Fin (d i) → ℂ))
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    potentialTraceVal ν (g • φ) = potentialTraceVal ν φ := by
  simp only [potentialTraceVal, simpleCycleTrace_smul]

/-- Cyclic derivative $\partial_a W|_\phi = \sum_{w \in Q_2} \nu_w \partial_a w|_\phi$ of a
potential `ν : SimpleCycle V → ℂ` with respect to an arrow `a : Total V`. -/
@[expose] noncomputable def potentialDeriv {d : V → ℕ} (ν : SimpleCycle V → ℂ) (a : Total V)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    (Fin (d a.right) → ℂ) →ₗ[ℂ] (Fin (d a.left) → ℂ) :=
  ∑ w : SimpleCycle V, ν w • cycleDeriv w a φ

/-- Predicate stating that `φ : TauCeti.dimensionRepSpace ℂ V d` satisfies the F-term equations
$\partial_a W|_\phi = 0$ for every arrow `a : Total V`. -/
@[expose] def IsPotentialSolution {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) : Prop :=
  ∀ a : Total V, potentialDeriv ν a φ = 0

/-- Definitional unfolding of `IsPotentialSolution`. -/
theorem isPotentialSolution_def {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    IsPotentialSolution ν φ = (∀ a : Total V, potentialDeriv ν a φ = 0) := rfl

/-- Characterization of `IsPotentialSolution ν φ` by vanishing of all cyclic derivatives. -/
theorem isPotentialSolution_iff {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    IsPotentialSolution ν φ ↔ ∀ a : Total V, potentialDeriv ν a φ = 0 := Iff.rfl

/-- Linear directional-derivative functional
$\delta\phi \mapsto \sum_{a \in Q_1} \mathrm{Tr}(\partial_a W|_\phi \circ \delta\phi_a)$ of
`potentialTraceVal ν` at `φ`. -/
noncomputable def potentialDirectionalDeriv {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    TauCeti.dimensionRepSpace ℂ V d →ₗ[ℂ] ℂ where
  toFun δφ := ∑ a : Total V,
    LinearMap.trace ℂ (Fin (d a.left) → ℂ)
      ((potentialDeriv ν a φ).comp (δφ a.left a.right a.hom))
  map_add' δ₁ δ₂ := by
    simp only [TauCeti.RepSpace.add_apply, LinearMap.comp_add, map_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [TauCeti.RepSpace.smul_apply, LinearMap.comp_smul, map_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]

/-- Pointwise evaluation of `potentialDirectionalDeriv ν φ` at a variation `δφ`. -/
theorem potentialDirectionalDeriv_apply {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) :
    potentialDirectionalDeriv ν φ δφ =
      ∑ a : Total V, LinearMap.trace ℂ (Fin (d a.left) → ℂ)
        ((potentialDeriv ν a φ).comp (δφ a.left a.right a.hom)) := by rfl

/-- Directional derivative of `potentialTraceVal ν` at `φ` along `δφ`. -/
theorem hasDerivAt_potentialTraceVal {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) :
    HasDerivAt (fun t : ℂ ↦ potentialTraceVal ν (φ + t • δφ))
      (potentialDirectionalDeriv ν φ δφ) 0 := by
  have hcomp_sum (a : Total V) : (potentialDeriv ν a φ).comp (δφ a.left a.right a.hom) =
      ∑ w : SimpleCycle V, ν w • ((cycleDeriv w a φ).comp (δφ a.left a.right a.hom)) := by
    ext u k; simp [potentialDeriv, Finset.sum_apply]
  have heq : potentialDirectionalDeriv ν φ δφ =
      ∑ w : SimpleCycle V, ν w * (∑ a : Total V, LinearMap.trace ℂ (Fin (d a.left) → ℂ)
        ((cycleDeriv w a φ).comp (δφ a.left a.right a.hom))) := by
    rw [potentialDirectionalDeriv_apply]
    simp_rw [hcomp_sum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [heq]
  exact HasDerivAt.fun_sum fun w _ ↦ (hasDerivAt_simpleCycleTrace w φ δφ).const_mul (ν w)

private theorem eq_zero_of_forall_trace_comp_eq_zero {m n : ℕ}
    {A : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : ∀ B : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      LinearMap.trace ℂ (Fin n → ℂ) (A.comp B) = 0) : A = 0 := by
  apply LinearMap.toMatrix'.injective
  rw [map_zero]; ext r s
  let E : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun p q ↦ if p = s ∧ q = r then 1 else 0
  have htr := h (Matrix.toLin' E)
  rw [← Matrix.toLin'_toMatrix' A, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at htr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.of_apply, mul_ite,
    mul_one, mul_zero] at htr
  have hinner (i : Fin n) :
      (∑ k : Fin m, if k = s ∧ i = r then LinearMap.toMatrix' A i k else 0) =
        if i = r then LinearMap.toMatrix' A r s else 0 := by
    by_cases hir : i = r
    · subst hir
      exact Finset.sum_eq_single s (fun k _ hks ↦ by simp [hks])
        (fun hs ↦ (hs (Finset.mem_univ s)).elim) |>.trans (by simp)
    · simp [hir]
  simp_rw [hinner] at htr
  rw [Finset.sum_ite_eq' Finset.univ r] at htr
  simpa using htr

/-- A representation `φ` satisfies `IsPotentialSolution ν φ` if and only if all directional
derivatives `potentialDirectionalDeriv ν φ δφ` vanish. -/
theorem isPotentialSolution_iff_forall_potentialDirectionalDeriv_eq_zero {d : V → ℕ}
    (ν : SimpleCycle V → ℂ) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    IsPotentialSolution ν φ ↔
      ∀ δφ : TauCeti.dimensionRepSpace ℂ V d, potentialDirectionalDeriv ν φ δφ = 0 := by
  classical
  refine ⟨fun hsol δφ ↦ ?_, fun hdir ⟨i₀, j₀, e₀⟩ ↦ eq_zero_of_forall_trace_comp_eq_zero fun B ↦ ?_⟩
  · rw [potentialDirectionalDeriv_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hsol a, LinearMap.zero_comp, map_zero]
  · let δφ : TauCeti.dimensionRepSpace ℂ V d := fun i j e ↦
      if hi : i = i₀ then if hj : j = j₀ then
        if (hi ▸ hj ▸ e) = e₀ then hi ▸ hj ▸ B else 0 else 0 else 0
    let a₀ : Total V := ⟨i₀, j₀, e₀⟩
    have hval := hdir δφ
    rw [potentialDirectionalDeriv_apply, Finset.sum_eq_single a₀] at hval
    · have hδa : δφ i₀ j₀ e₀ = B := by simp [δφ]
      simpa [a₀, hδa] using hval
    · rintro ⟨i₁, j₁, e₁⟩ _ hba
      have hδb : δφ i₁ j₁ e₁ = 0 := by
        dsimp only [δφ]; split_ifs with hi hj he
        · subst hi hj he; exact (hba rfl).elim
        all_goals rfl
      simp [hδb]
    · intro ha; exact (ha (Finset.mem_univ a₀)).elim

/-- **Euler homogeneity along a cut of `C`**: if `ν` is supported on `C : Finset (SimpleCycle V)`
and every cycle `w ∈ C` meets `I : Finset (Total V)` in a single arrow, then
$\mathrm{Tr}(W)|_\phi = \sum_{a \in I} \mathrm{Tr}(\phi_a \circ \partial_a W|_\phi)$. -/
theorem potentialTraceVal_eq_sum_trace_comp_potentialDeriv
    [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] {d : V → ℕ}
    {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) {ν : SimpleCycle V → ℂ}
    (hsupp : ∀ w : SimpleCycle V, w ∉ C → ν w = 0)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    potentialTraceVal ν φ =
      ∑ a ∈ I, LinearMap.trace ℂ (Fin (d a.right) → ℂ)
        ((φ a.left a.right a.hom).comp (potentialDeriv ν a φ)) := by
  have hpot : potentialTraceVal ν φ = ∑ w ∈ C, ν w * simpleCycleTrace w φ :=
    (Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ by rw [hsupp w hw, zero_mul]).symm
  have hexpand : ∀ a ∈ I, LinearMap.trace ℂ (Fin (d a.right) → ℂ)
      ((φ a.left a.right a.hom).comp (potentialDeriv ν a φ)) =
      ∑ w ∈ C, ν w * LinearMap.trace ℂ (Fin (d a.right) → ℂ)
        ((φ a.left a.right a.hom).comp (cycleDeriv w a φ)) := fun a _ ↦ by
    have hcomp : (φ a.left a.right a.hom).comp (potentialDeriv ν a φ) =
        ∑ w : SimpleCycle V, ν w • ((φ a.left a.right a.hom).comp (cycleDeriv w a φ)) := by
      ext u k; simp [potentialDeriv, Finset.sum_apply, map_sum, map_smul]
    rw [hcomp, map_sum]; simp only [map_smul, smul_eq_mul]
    exact (Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ by
      rw [hsupp w hw, zero_mul]).symm
  rw [hpot, Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp (hI w hw)
  have ha₀_mem : a₀ ∈ w.arrows ∧ a₀ ∈ I := Finset.mem_inter.mp (ha₀ ▸ Finset.mem_singleton_self a₀)
  rw [Finset.sum_eq_single a₀]
  · rw [trace_comp_cycleDeriv w ha₀_mem.1 φ]
  · intro a haI hne
    have haw : a ∉ w.arrows := fun haw ↦
      hne (Finset.mem_singleton.mp (ha₀ ▸ Finset.mem_inter.mpr ⟨haw, haI⟩))
    rw [cycleDeriv_of_not_mem w haw, LinearMap.comp_zero, map_zero, mul_zero]
  · intro ha₀I; exact (ha₀I ha₀_mem.2).elim

/-- Under the cut condition `∀ w ∈ C, (w.arrows ∩ I).card = 1`, any critical point `φ` of a
potential `ν` supported on `C` has $\mathrm{Tr}(W)|_\phi = 0$. -/
theorem potentialTraceVal_eq_zero_of_isPotentialSolution
    [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] {d : V → ℕ}
    {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) {ν : SimpleCycle V → ℂ}
    (hsupp : ∀ w : SimpleCycle V, w ∉ C → ν w = 0)
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hsol : IsPotentialSolution ν φ) :
    potentialTraceVal ν φ = 0 := by
  rw [potentialTraceVal_eq_sum_trace_comp_potentialDeriv hI hsupp φ]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [hsol a, LinearMap.comp_zero, map_zero]

end Potentials

section AbelianSpecialization

variable {V : Type u} [Quiver.{v} V]

private theorem fin1_vec_eq_smul_one (x : Fin 1 → ℂ) : x = x 0 • (1 : Fin 1 → ℂ) := by
  ext i; fin_cases i; simp

private theorem fin1_linearMap_apply (f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) (x : Fin 1 → ℂ) :
    f x 0 = x 0 * f 1 0 := by
  conv_lhs => rw [fin1_vec_eq_smul_one x]
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- A 1-dimensional complex linear map `(Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)` vanishes iff its value
`f 1 0` on the unit vector vanishes. -/
theorem abelianArrow_eq_zero_iff (f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :
    f = 0 ↔ f 1 0 = 0 := by
  refine ⟨by rintro rfl; rfl, fun hf ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
  fin_cases i
  simpa [hf] using fin1_linearMap_apply f x

private theorem evalPath_abelian_apply {x y : V} (p : Path x y)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    φ.evalPath p 1 0 =
      (p.toTotalList.map fun e : Total V ↦ φ e.left e.right e.hom 1 0).prod := by
  induction p with
  | nil => simp [TauCeti.RepSpace.evalPath_nil, Path.toTotalList_nil]
  | @cons u z q a ih =>
    rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply,
      fin1_linearMap_apply (φ u z a) (φ.evalPath q 1), ih, Path.toTotalList_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- On an Abelian representation `φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)`, the trace of a
simple cycle `w` equals the product of its scalar arrow values $\prod_{e \in w} \phi_e$. -/
theorem simpleCycleTrace_abelian_eq_prod (w : SimpleCycle V)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    simpleCycleTrace w φ = ∏ e ∈ w.arrows, φ e.left e.right e.hom 1 0 := by
  classical
  rcases w.isSimpleCycle with ⟨x, c, hc, hmem⟩
  have h1 : (Pi.single (0 : Fin 1) (1 : ℂ)) = (1 : Fin 1 → ℂ) := by ext i; fin_cases i; simp
  have hfin : w.arrows = c.toTotalList.toFinset := by ext e; rw [hmem, List.mem_toFinset]
  rw [simpleCycleTrace_eq_cycleTrace w φ c hc hmem, TauCeti.RepSpace.cycleTrace_def,
    trace_linearMap_eq_sum, Fin.sum_univ_one, h1, evalPath_abelian_apply, hfin,
    List.prod_toFinset _ (nodup_toTotalList_of_isCycle hc)]

/-- On an Abelian representation `φ`, `simpleCycleTrace w φ = 0` iff at least one arrow of `w`
vanishes in `φ`. -/
theorem simpleCycleTrace_abelian_eq_zero_iff (w : SimpleCycle V)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    simpleCycleTrace w φ = 0 ↔ ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 := by
  rw [simpleCycleTrace_abelian_eq_prod w φ, Finset.prod_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (abelianArrow_eq_zero_iff _).symm

/-- On an Abelian representation `φ` and an arrow `a ∈ w.arrows`, the scalar value of the cyclic
derivative `cycleDeriv w a φ` equals the product of $\phi_e$ over `w.arrows.erase a`. -/
theorem cycleDeriv_abelian_of_mem_apply [DecidableEq V] [∀ x y : V, DecidableEq (x ⟶ y)]
    (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    cycleDeriv w a φ 1 0 = ∏ e ∈ w.arrows.erase a, φ e.left e.right e.hom 1 0 := by
  have hfin : w.arrows.erase a = (complPath w ha).toTotalList.toFinset := by
    ext e; rw [Finset.mem_erase, List.mem_toFinset, mem_toTotalList_complPath_iff, and_comm]
  rw [cycleDeriv_of_mem w ha φ, evalPath_abelian_apply, hfin,
    List.prod_toFinset _ (nodup_toTotalList_complPath w ha)]

end AbelianSpecialization

/-! ### 3. Coordinate Model and Polynomial Smoothness -/

section CoordinatePolynomials

variable {V : Type u} [Quiver.{v} V]

/-- Bundled matrix-entry index `(a, r, s)` for `TauCeti.dimensionRepSpace ℂ V d`, with
`a : Total V`, row index `r : Fin (d a.right)`, and column index `s : Fin (d a.left)`. -/
abbrev ArrowEntry (V : Type u) [Quiver.{v} V] (d : V → ℕ) : Type (max u v) :=
  Σ a : Total V, Fin (d a.right) × Fin (d a.left)

/-- Canonical `ℂ`-linear coordinate equivalence between `ArrowEntry V d → ℂ` and
`TauCeti.dimensionRepSpace ℂ V d`. -/
def repCoordEquiv {d : V → ℕ} :
    (ArrowEntry V d → ℂ) ≃ₗ[ℂ] TauCeti.dimensionRepSpace ℂ V d where
  toFun x i j e := Matrix.toLin' (Matrix.of fun r s ↦ x ⟨⟨i, j, e⟩, r, s⟩)
  invFun φ idx := LinearMap.toMatrix' (φ idx.1.left idx.1.right idx.1.hom) idx.2.1 idx.2.2
  map_add' x y := TauCeti.RepSpace.ext fun i j e ↦ by
    have hmat : (Matrix.of fun r s ↦ (x + y) ⟨⟨i, j, e⟩, r, s⟩) =
        (Matrix.of fun r s ↦ x ⟨⟨i, j, e⟩, r, s⟩) +
          (Matrix.of fun r s ↦ y ⟨⟨i, j, e⟩, r, s⟩) := by ext r s; rfl
    change Matrix.toLin' (Matrix.of fun r s ↦ (x + y) ⟨⟨i, j, e⟩, r, s⟩) = _
    rw [hmat, Matrix.toLin'.map_add]; rfl
  map_smul' c x := TauCeti.RepSpace.ext fun i j e ↦ by
    have hmat : (Matrix.of fun r s ↦ (c • x) ⟨⟨i, j, e⟩, r, s⟩) =
        c • (Matrix.of fun r s ↦ x ⟨⟨i, j, e⟩, r, s⟩) := by ext r s; rfl
    change Matrix.toLin' (Matrix.of fun r s ↦ (c • x) ⟨⟨i, j, e⟩, r, s⟩) = _
    rw [hmat, Matrix.toLin'.map_smul]; rfl
  left_inv x := funext fun ⟨⟨_, _, _⟩, _, _⟩ ↦ by simp
  right_inv φ := TauCeti.RepSpace.ext fun i j e ↦ Matrix.toLin'_toMatrix' (φ i j e)

private def evalPathMatrix {R : Type*} [CommSemiring R] {d : V → ℕ}
    (M : ∀ i j : V, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R) :
    ∀ {x y : V}, Path x y → Matrix (Fin (d y)) (Fin (d x)) R
  | _, _, .nil => 1
  | _, _, .cons p e => M _ _ e * evalPathMatrix M p

private theorem toLin'_evalPathMatrix {d : V → ℕ}
    (M : ∀ i j : V, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) ℂ) {x y : V} (p : Path x y) :
    Matrix.toLin' (evalPathMatrix M p) =
      TauCeti.RepSpace.evalPath
        (fun i j e ↦ Matrix.toLin' (M i j e) : TauCeti.dimensionRepSpace ℂ V d) p := by
  let φM : TauCeti.dimensionRepSpace ℂ V d := fun i j e ↦ Matrix.toLin' (M i j e)
  change Matrix.toLin' (evalPathMatrix M p) = φM.evalPath p
  induction p with
  | nil => rw [evalPathMatrix, Matrix.toLin'_one, TauCeti.RepSpace.evalPath_nil]
  | @cons u z q a ih => rw [evalPathMatrix, Matrix.toLin'_mul, ih, TauCeti.RepSpace.evalPath_cons]

private theorem map_evalPathMatrix {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {d : V → ℕ} (M : ∀ i j : V, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {x y : V} (p : Path x y) :
    (evalPathMatrix M p).map f = evalPathMatrix (fun i j e ↦ (M i j e).map f) p := by
  induction p with
  | nil => simp only [evalPathMatrix]; exact Matrix.map_one f (map_zero f) (map_one f)
  | @cons u z q a ih => simp only [evalPathMatrix, Matrix.map_mul, ih]

private noncomputable def universalMatrix (d : V → ℕ) (i j : V) (e : i ⟶ j) :
    Matrix (Fin (d j)) (Fin (d i)) (MvPolynomial (ArrowEntry V d) ℂ) :=
  Matrix.of fun r s ↦ MvPolynomial.X ⟨⟨i, j, e⟩, r, s⟩

private noncomputable def simpleCycleTracePoly {d : V → ℕ} (w : SimpleCycle V) :
    MvPolynomial (ArrowEntry V d) ℂ :=
  (evalPathMatrix (universalMatrix d) w.isSimpleCycle.choose_spec.choose).trace

private theorem eval_simpleCycleTracePoly {d : V → ℕ} (w : SimpleCycle V)
    (x : ArrowEntry V d → ℂ) :
    MvPolynomial.eval x (simpleCycleTracePoly w) = simpleCycleTrace w (repCoordEquiv x) := by
  let c := w.isSimpleCycle.choose_spec.choose
  change MvPolynomial.eval x (evalPathMatrix (universalMatrix d) c).trace =
    (repCoordEquiv x).cycleTrace c
  have hmat : ((evalPathMatrix (universalMatrix d) c).map (MvPolynomial.eval x)) =
      evalPathMatrix (fun i j e ↦ Matrix.of fun r s ↦ x ⟨⟨i, j, e⟩, r, s⟩) c := by
    rw [map_evalPathMatrix]; congr! 3 with i j e; ext r s; simp [universalMatrix]
  have hlin : (repCoordEquiv x).evalPath c =
      Matrix.toLin' (evalPathMatrix (fun i j e ↦ Matrix.of fun r s ↦ x ⟨⟨i, j, e⟩, r, s⟩) c) :=
    (toLin'_evalPathMatrix _ c).symm
  rw [TauCeti.RepSpace.cycleTrace_def, hlin, Matrix.trace_toLin'_eq, ← hmat]
  simp [Matrix.trace, map_sum]

private noncomputable def cycleDerivEntryPoly {d : V → ℕ} (w : SimpleCycle V) (a : Total V)
    (s : Fin (d a.left)) (r : Fin (d a.right)) : MvPolynomial (ArrowEntry V d) ℂ := by
  classical
  exact if ha : a ∈ w.arrows then evalPathMatrix (universalMatrix d) (complPath w ha) s r else 0

private theorem eval_cycleDerivEntryPoly {d : V → ℕ} (w : SimpleCycle V) (a : Total V)
    (s : Fin (d a.left)) (r : Fin (d a.right)) (x : ArrowEntry V d → ℂ) :
    MvPolynomial.eval x (cycleDerivEntryPoly w a s r) =
      LinearMap.toMatrix' (cycleDeriv w a (repCoordEquiv x)) s r := by
  by_cases ha : a ∈ w.arrows
  · have hpoly : cycleDerivEntryPoly w a s r =
        evalPathMatrix (universalMatrix d) (complPath w ha) s r := by
      classical exact dite_eq_left ha
    have hmat : ((evalPathMatrix (universalMatrix d) (complPath w ha)).map (MvPolynomial.eval x)) =
        evalPathMatrix (fun i j e ↦ Matrix.of fun p q ↦ x ⟨⟨i, j, e⟩, p, q⟩) (complPath w ha) := by
      rw [map_evalPathMatrix]; congr! 3 with i j e; ext p q; simp [universalMatrix]
    have hlin : (repCoordEquiv x).evalPath (complPath w ha) =
        Matrix.toLin' (evalPathMatrix (fun i j e ↦ Matrix.of fun p q ↦ x ⟨⟨i, j, e⟩, p, q⟩)
          (complPath w ha)) :=
      (toLin'_evalPathMatrix _ (complPath w ha)).symm
    rw [hpoly, cycleDeriv_of_mem w ha, hlin, LinearMap.toMatrix'_toLin', ← hmat, Matrix.map_apply]
  · have hpoly : cycleDerivEntryPoly w a s r = 0 := by classical exact dite_eq_right ha
    rw [hpoly, map_zero, cycleDeriv_of_not_mem w ha, map_zero, Matrix.zero_apply]

private theorem contDiff_mvPolynomial_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    ContDiff ℂ ∞ (fun x : σ → ℂ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (contDiff_apply ℂ (fun _ : σ ↦ ℂ) i)

private theorem contDiff_simpleCycleTrace_coord [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {d : V → ℕ} (w : SimpleCycle V) :
    ContDiff ℂ ∞ (fun x : ArrowEntry V d → ℂ ↦ simpleCycleTrace w (repCoordEquiv x)) := by
  have heq : (fun x : ArrowEntry V d → ℂ ↦ simpleCycleTrace w (repCoordEquiv x)) =
      fun x ↦ MvPolynomial.eval x (simpleCycleTracePoly w) :=
    funext fun x ↦ (eval_simpleCycleTracePoly w x).symm
  rw [heq]
  exact contDiff_mvPolynomial_eval (simpleCycleTracePoly w)

/-- In matrix-entry coordinates `ArrowEntry V d → ℂ`, the Fréchet derivative of
`x ↦ potentialTraceVal ν (repCoordEquiv x)` over `ℂ` coincides with
`potentialDirectionalDeriv ν (repCoordEquiv x) ∘ repCoordEquiv`. -/
theorem hasFDerivAt_potentialTraceVal_coord [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (ν : SimpleCycle V → ℂ) (x : ArrowEntry V d → ℂ) :
    ∃ L : (ArrowEntry V d → ℂ) →L[ℂ] ℂ,
      HasFDerivAt (fun y ↦ potentialTraceVal ν (repCoordEquiv y)) L x ∧
        ∀ v : ArrowEntry V d → ℂ,
          L v = potentialDirectionalDeriv ν (repCoordEquiv x) (repCoordEquiv v) := by
  let P : MvPolynomial (ArrowEntry V d) ℂ :=
    ∑ w : SimpleCycle V, MvPolynomial.C (ν w) * simpleCycleTracePoly w
  have hfun : (fun y : ArrowEntry V d → ℂ ↦ potentialTraceVal ν (repCoordEquiv y)) =
      fun y ↦ MvPolynomial.eval y P := by
    ext y; simp [P, potentialTraceVal, map_sum, eval_simpleCycleTracePoly]
  have hcd : ContDiff ℂ ∞ (fun y : ArrowEntry V d → ℂ ↦ potentialTraceVal ν (repCoordEquiv y)) :=
    hfun ▸ contDiff_mvPolynomial_eval P
  have hfd : HasFDerivAt (fun y ↦ potentialTraceVal ν (repCoordEquiv y))
      (fderiv ℂ (fun y ↦ potentialTraceVal ν (repCoordEquiv y)) x) x :=
    ((hcd.differentiable (by simp)).differentiableAt).hasFDerivAt
  refine ⟨fderiv ℂ (fun y ↦ potentialTraceVal ν (repCoordEquiv y)) x, hfd, fun v ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℂ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hfd₀ : HasFDerivAt (fun y ↦ potentialTraceVal ν (repCoordEquiv y))
      (fderiv ℂ (fun y ↦ potentialTraceVal ν (repCoordEquiv y)) x) (x + (0 : ℂ) • v) := by
    simpa using hfd
  have hd₁ : HasDerivAt (fun t : ℂ ↦ potentialTraceVal ν (repCoordEquiv (x + t • v)))
      (fderiv ℂ (fun y ↦ potentialTraceVal ν (repCoordEquiv y)) x v) 0 := by
    simpa [Function.comp_def] using hfd₀.comp_hasDerivAt 0 hline
  have hd₂ : HasDerivAt (fun t : ℂ ↦ potentialTraceVal ν (repCoordEquiv (x + t • v)))
      (potentialDirectionalDeriv ν (repCoordEquiv x) (repCoordEquiv v)) 0 := by
    have heq : (fun t : ℂ ↦ potentialTraceVal ν (repCoordEquiv (x + t • v))) =
        fun t ↦ potentialTraceVal ν (repCoordEquiv x + t • repCoordEquiv v) :=
      funext fun t ↦ by rw [map_add, map_smul]
    rw [heq]; exact hasDerivAt_potentialTraceVal ν (repCoordEquiv x) (repCoordEquiv v)
  exact hd₁.unique hd₂

end CoordinatePolynomials

/-! ### 4. Generic Vanishing of Simple-Cycle Traces (Lemma A.8) -/

section GenericTraceVanishing

private theorem isOpen_and_dense_iInter_of_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    IsOpen (⋂ i, U i) ∧ Dense (⋂ i, U i) := by
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, IsOpen (⋂ i ∈ s, U i) ∧ Dense (⋂ i ∈ s, U i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [dense_univ]
  | cons a s _ ih =>
    simp only [Finset.mem_cons, Set.iInter_iInter_eq_or_left]
    exact ⟨(ho a).inter ih.1, (hd a).inter_of_isOpen_left ih.2 (ho a)⟩

private theorem infinite_complex_ball (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (Metric.ball z₀ ε).Infinite := by
  let seq : ℕ → ℂ := fun n ↦ z₀ + ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective seq := by
    intro m n hmn
    have h₂ : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have h₃ : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hε.ne'] at h₂
      linarith
    exact Nat.cast_injective (add_right_cancel h₃)
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, show seq n - z₀ = ((ε / ((n : ℝ) + 2) : ℝ) : ℂ) from
    add_sub_cancel_left z₀ _, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hε (by positivity)), div_lt_iff₀ (by positivity)]
  nlinarith

private theorem isOpen_and_dense_mvPolynomial_ne_zero {σ : Type*} [Finite σ]
    {G : MvPolynomial σ ℂ} (hG : G ≠ 0) :
    IsOpen {ν : σ → ℂ | MvPolynomial.eval ν G ≠ 0} ∧
      Dense {ν : σ → ℂ | MvPolynomial.eval ν G ≠ 0} := by
  cases nonempty_fintype σ
  refine ⟨(isOpen_compl_singleton (x := (0 : ℂ))).preimage
    (contDiff_mvPolynomial_eval G).continuous, Metric.dense_iff.mpr fun ν₀ ε hε ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero_ball : ∀ ν ∈ Metric.ball ν₀ ε, MvPolynomial.eval ν G = 0 := fun ν hν ↦ by
    by_contra hne
    have hmem : ν ∈ Metric.ball ν₀ ε ∩ {ν | MvPolynomial.eval ν G ≠ 0} := ⟨hν, hne⟩
    rw [hemp] at hmem
    exact hmem
  have hinf : ∀ i : σ, (Metric.ball (ν₀ i) ε).Infinite := fun i ↦ infinite_complex_ball (ν₀ i) hε
  exact hG <| MvPolynomial.funext_set (fun i ↦ Metric.ball (ν₀ i) ε) hinf fun ν hν ↦ by
    rw [map_zero]
    exact hzero_ball ν <| Metric.mem_ball.mpr <|
      (dist_pi_lt_iff hε).mpr fun i ↦ Metric.mem_ball.mp (hν i trivial)

private theorem isOpen_and_dense_preimage_proj {α : Type*} [Finite α] (C : Finset α)
    {U : Set (C → ℂ)} (hUo : IsOpen U) (hUd : Dense U) :
    IsOpen ((fun (ν : α → ℂ) (w : C) ↦ ν w.1) ⁻¹' U) ∧
      Dense ((fun (ν : α → ℂ) (w : C) ↦ ν w.1) ⁻¹' U) := by
  classical
  cases nonempty_fintype α
  let proj : (α → ℂ) → (C → ℂ) := fun ν w ↦ ν w.1
  refine ⟨hUo.preimage (continuous_pi fun w ↦ continuous_apply w.1),
    Metric.dense_iff.mpr fun ν₀ ε hε ↦ ?_⟩
  obtain ⟨μ, hμ_ball, hμU⟩ := Metric.dense_iff.mp hUd (proj ν₀) ε hε
  let ν₁ : α → ℂ := fun w ↦ if hw : w ∈ C then μ ⟨w, hw⟩ else ν₀ w
  refine ⟨ν₁, Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun w ↦ ?_), ?_⟩
  · by_cases hw : w ∈ C
    · simp only [ν₁, hw, ↓reduceDIte]
      exact (dist_le_pi_dist μ (proj ν₀) ⟨w, hw⟩).trans_lt (Metric.mem_ball.mp hμ_ball)
    · simp [ν₁, hw, hε]
  · have hproj : proj ν₁ = μ := by ext w; simp [proj, ν₁, w.2]
    change proj ν₁ ∈ U
    rwa [hproj]

private theorem sum_fintype_eq_add_subtype_ne {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (f : α → ℂ) :
    (∑ a : α, f a) = f a₀ + ∑ u : {a : α // a ≠ a₀}, f u.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  congr 1
  symm
  exact Finset.sum_bij (fun (u : {a : α // a ≠ a₀}) _ ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

section ExtendPotential

variable {V : Type u} [Quiver.{v} V] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]

private def extendPotential (C : Finset (SimpleCycle V)) (ν : C → ℂ) : SimpleCycle V → ℂ :=
  fun w ↦ if hw : w ∈ C then ν ⟨w, hw⟩ else 0

private theorem sum_extendPotential_mul [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (C : Finset (SimpleCycle V)) (ν : C → ℂ) (f : SimpleCycle V → ℂ) :
    (∑ w : SimpleCycle V, extendPotential C ν w * f w) = ∑ w : C, ν w * f w.1 := by
  have hsub : (∑ w : SimpleCycle V, extendPotential C ν w * f w) =
      ∑ w ∈ C, extendPotential C ν w * f w :=
    (Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ by
      simp [extendPotential, hw]).symm
  rw [hsub, ← Finset.sum_attach C]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [extendPotential, w.2]

end ExtendPotential

section SardFin

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

private noncomputable def sardRemSum {n : ℕ} (cOf : Fin n → SimpleCycle V) (d : V → ℕ)
    (i₀ : Fin n) (p : (ArrowEntry V d → ℂ) × ({i : Fin n // i ≠ i₀} → ℂ)) : ℂ :=
  ∑ u : {i : Fin n // i ≠ i₀}, p.2 u * simpleCycleTrace (cOf u.1) (repCoordEquiv p.1)

private noncomputable def sardParamMap {n : ℕ} (cOf : Fin n → SimpleCycle V) (d : V → ℕ)
    (i₀ : Fin n) (p : (ArrowEntry V d → ℂ) × ({i : Fin n // i ≠ i₀} → ℂ)) (i : Fin n) : ℂ :=
  if hi : i = i₀ then
    -sardRemSum cOf d i₀ p / simpleCycleTrace (cOf i₀) (repCoordEquiv p.1)
  else
    p.2 ⟨i, hi⟩

private theorem contDiffAt_sardParamMap_complex {n : ℕ} (cOf : Fin n → SimpleCycle V)
    (d : V → ℕ) (i₀ : Fin n)
    {p : (ArrowEntry V d → ℂ) × ({i : Fin n // i ≠ i₀} → ℂ)}
    (hp : simpleCycleTrace (cOf i₀) (repCoordEquiv p.1) ≠ 0) :
    ContDiffAt ℂ ∞ (sardParamMap cOf d i₀) p := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  by_cases hi : i = i₀
  · have hg : ContDiff ℂ ∞
        (fun q : (ArrowEntry V d → ℂ) × ({j : Fin n // j ≠ i₀} → ℂ) ↦
          ∑ u : {j : Fin n // j ≠ i₀},
            q.2 u * simpleCycleTrace (cOf u.1) (repCoordEquiv q.1)) :=
      ContDiff.sum fun u _ ↦
        ((contDiff_apply ℂ (fun _ : {j : Fin n // j ≠ i₀} ↦ ℂ) u).comp contDiff_snd).mul
          ((contDiff_simpleCycleTrace_coord (cOf u.1)).comp contDiff_fst)
    have hf₀ : ContDiff ℂ ∞
        (fun q : (ArrowEntry V d → ℂ) × ({j : Fin n // j ≠ i₀} → ℂ) ↦
          simpleCycleTrace (cOf i₀) (repCoordEquiv q.1)) :=
      (contDiff_simpleCycleTrace_coord (cOf i₀)).comp contDiff_fst
    have heq : (fun q ↦ sardParamMap cOf d i₀ q i) =
        fun q ↦ -(∑ u : {j : Fin n // j ≠ i₀},
          q.2 u * simpleCycleTrace (cOf u.1) (repCoordEquiv q.1)) /
            simpleCycleTrace (cOf i₀) (repCoordEquiv q.1) :=
      funext fun q ↦ by dsimp only [sardParamMap, sardRemSum]; exact dite_eq_left hi
    rw [heq]
    exact hg.contDiffAt.neg.div hf₀.contDiffAt hp
  · have heq : (fun q ↦ sardParamMap cOf d i₀ q i) = fun q ↦ q.2 ⟨i, hi⟩ :=
      funext fun q ↦ by dsimp only [sardParamMap]; exact dite_eq_right hi
    rw [heq]
    exact ((contDiff_apply ℂ (fun _ : {j : Fin n // j ≠ i₀} ↦ ℂ) ⟨i, hi⟩).comp
      contDiff_snd).contDiffAt

private theorem contDiffAt_sardParamMap {n : ℕ} (cOf : Fin n → SimpleCycle V) (d : V → ℕ)
    (i₀ : Fin n) {p : (ArrowEntry V d → ℂ) × ({i : Fin n // i ≠ i₀} → ℂ)}
    (hp : simpleCycleTrace (cOf i₀) (repCoordEquiv p.1) ≠ 0) :
    ContDiffAt ℝ ∞ (sardParamMap cOf d i₀) p :=
  (contDiffAt_sardParamMap_complex cOf d i₀ hp).restrict_scalars ℝ

end SardFin

section FixedQuiver

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
variable [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]

private def badCoeffSet (C : Finset (SimpleCycle V)) (d : V → ℕ) (w₀ : C) : Set (C → ℂ) :=
  {ν : C → ℂ | ∃ φ : TauCeti.dimensionRepSpace ℂ V d,
    IsPotentialSolution (extendPotential C ν) φ ∧ simpleCycleTrace w₀.1 φ ≠ 0}

private theorem sum_fin_eq_potentialTraceVal {C : Finset (SimpleCycle V)} {n : ℕ}
    (e : Fin n ≃ C) (μ₀ : Fin n → ℂ) {d : V → ℕ} (ψ : TauCeti.dimensionRepSpace ℂ V d) :
    (∑ i : Fin n, μ₀ i * simpleCycleTrace (e i).1 ψ) =
      potentialTraceVal (extendPotential C (fun w ↦ μ₀ (e.symm w))) ψ := by
  have hsub : potentialTraceVal (extendPotential C (fun w ↦ μ₀ (e.symm w))) ψ =
      ∑ w ∈ C, extendPotential C (fun u ↦ μ₀ (e.symm u)) w * simpleCycleTrace w ψ :=
    (Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ by simp [extendPotential, hw]).symm
  rw [hsub]
  refine Finset.sum_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2)
    (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h))
    (fun w hw ↦ ⟨e.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
  simp [extendPotential, (e i).2]

private theorem sardRemSum_eq_neg {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) {n : ℕ} (e : Fin n ≃ C) {d : V → ℕ}
    (i₀ : Fin n) {μ₀ : Fin n → ℂ} {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hsol : IsPotentialSolution (extendPotential C (fun w ↦ μ₀ (e.symm w))) φ) :
    sardRemSum (fun i ↦ (e i).1) d i₀ (repCoordEquiv.symm φ, fun u ↦ μ₀ u.1) =
      -(μ₀ i₀ * simpleCycleTrace (e i₀).1 φ) := by
  have hpot₀ : potentialTraceVal (extendPotential C (fun w ↦ μ₀ (e.symm w))) φ = 0 :=
    potentialTraceVal_eq_zero_of_isPotentialSolution hI
      (fun w hw ↦ by simp [extendPotential, hw]) hsol
  have hp := sum_fin_eq_potentialTraceVal e μ₀ φ
  rw [hpot₀, sum_fintype_eq_add_subtype_ne i₀] at hp
  apply eq_neg_of_add_eq_zero_right
  dsimp only [sardRemSum]
  rw [repCoordEquiv.apply_symm_apply φ]
  exact hp

private theorem fderiv_sardParamMap_fst_eq_zero {C : Finset (SimpleCycle V)}
    {I : Finset (Total V)} (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) {n : ℕ} (e : Fin n ≃ C)
    {d : V → ℕ} {i₀ : Fin n} {μ₀ : Fin n → ℂ} {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hsol : IsPotentialSolution (extendPotential C (fun w ↦ μ₀ (e.symm w))) φ)
    (hne : simpleCycleTrace (e i₀).1 φ ≠ 0) (δx : ArrowEntry V d → ℂ) :
    fderiv ℝ (sardParamMap (fun i ↦ (e i).1) d i₀)
      (repCoordEquiv.symm φ, fun u ↦ μ₀ u.1) (δx, 0) = 0 := by
  let cOf : Fin n → SimpleCycle V := fun i ↦ (e i).1
  let x := repCoordEquiv.symm φ
  let μ : {i : Fin n // i ≠ i₀} → ℂ := fun u ↦ μ₀ u.1
  have hxφ : repCoordEquiv x = φ := repCoordEquiv.apply_symm_apply φ
  have hfx : simpleCycleTrace (cOf i₀) (repCoordEquiv x) ≠ 0 := by rwa [hxφ]
  have hgx : sardRemSum cOf d i₀ (x, μ) =
      -(μ₀ i₀ * simpleCycleTrace (cOf i₀) (repCoordEquiv x)) := by
    rw [hxφ]; exact sardRemSum_eq_neg hI e i₀ hsol
  obtain ⟨L, hfdC, hL_eq⟩ : ∃ L, HasFDerivAt (sardParamMap cOf d i₀) L (x, μ) ∧
      fderiv ℝ (sardParamMap cOf d i₀) (x, μ) = L.restrictScalars ℝ := by
    have hcd := contDiffAt_sardParamMap_complex cOf d i₀ (p := (x, μ)) hfx
    have h := (hcd.differentiableAt (by simp)).hasFDerivAt
    exact ⟨_, h, (h.restrictScalars ℝ).fderiv⟩
  rw [hL_eq]; change L (δx, 0) = 0
  have hcurve : HasDerivAt (fun t : ℂ ↦ (x + t • δx, μ)) (δx, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ x + t • δx) δx 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δx).const_add x
    exact h1.prodMk (hasDerivAt_const (0 : ℂ) μ)
  have hfdC₀ : HasFDerivAt (sardParamMap cOf d i₀) L (x + (0 : ℂ) • δx, μ) := by
    rwa [zero_smul, add_zero]
  have hd₁' : HasDerivAt (sardParamMap cOf d i₀ ∘ fun t : ℂ ↦ (x + t • δx, μ)) (L (δx, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hfdC₀ hcurve
  have hd₁ : HasDerivAt (fun t : ℂ ↦ sardParamMap cOf d i₀ (x + t • δx, μ)) (L (δx, 0)) 0 := hd₁'
  refine hd₁.unique (hasDerivAt_pi.mpr fun i ↦ ?_)
  by_cases hi : i = i₀
  · have hbranch : (fun t : ℂ ↦ sardParamMap cOf d i₀ (x + t • δx, μ) i) =
        fun t : ℂ ↦ -sardRemSum cOf d i₀ (x + t • δx, μ) /
          simpleCycleTrace (cOf i₀) (repCoordEquiv (x + t • δx)) :=
      funext fun t ↦ by dsimp only [sardParamMap]; exact dite_eq_left hi
    rw [hbranch]
    let δφ := repCoordEquiv δx
    have hcoord (t : ℂ) : repCoordEquiv (x + t • δx) = φ + t • δφ := by
      rw [map_add, map_smul, hxφ]
    set df₀ : ℂ := ∑ a : Total V, LinearMap.trace ℂ (Fin (d a.left) → ℂ)
      ((cycleDeriv (cOf i₀) a φ).comp (δφ a.left a.right a.hom))
    have hdf₀ : HasDerivAt
        (fun t : ℂ ↦ simpleCycleTrace (cOf i₀) (repCoordEquiv (x + t • δx))) df₀ 0 := by
      simp_rw [hcoord]; exact hasDerivAt_simpleCycleTrace (cOf i₀) φ δφ
    let ν : C → ℂ := fun w ↦ μ₀ (e.symm w)
    have hdP : HasDerivAt
        (fun t : ℂ ↦ potentialTraceVal (extendPotential C ν) (φ + t • δφ)) 0 0 := by
      have hd := hasDerivAt_potentialTraceVal (extendPotential C ν) φ δφ
      rwa [(isPotentialSolution_iff_forall_potentialDirectionalDeriv_eq_zero
        (extendPotential C ν) φ).mp hsol δφ] at hd
    have hdg : HasDerivAt (fun t : ℂ ↦ sardRemSum cOf d i₀ (x + t • δx, μ))
        (-(μ₀ i₀ * df₀)) 0 := by
      have heq : (fun t : ℂ ↦ sardRemSum cOf d i₀ (x + t • δx, μ)) =
          fun t : ℂ ↦ potentialTraceVal (extendPotential C ν) (φ + t • δφ) -
            μ₀ i₀ * simpleCycleTrace (cOf i₀) (repCoordEquiv (x + t • δx)) := funext fun t ↦ by
        have hp := sum_fin_eq_potentialTraceVal e μ₀ (φ + t • δφ)
        rw [sum_fintype_eq_add_subtype_ne i₀] at hp
        dsimp only [sardRemSum, μ, cOf]
        rw [hcoord t, ← hp]; ring
      rw [heq]
      convert hdP.sub (hdf₀.const_mul (μ₀ i₀)) using 1
      rw [zero_sub]
    have hfx₀ : simpleCycleTrace (cOf i₀) (repCoordEquiv (x + (0 : ℂ) • δx)) ≠ 0 := by
      rwa [zero_smul, add_zero]
    convert (hdg.neg).div hdf₀ hfx₀ using 1
    change (0 : ℂ) = _; symm; rw [div_eq_zero_iff]; left
    dsimp only [Pi.neg_apply]; rw [zero_smul, add_zero, hgx]; ring
  · have hbranch : (fun t : ℂ ↦ sardParamMap cOf d i₀ (x + t • δx, μ) i) = fun _ ↦ μ ⟨i, hi⟩ :=
      funext fun _ ↦ by dsimp only [sardParamMap]; exact dite_eq_right hi
    rw [hbranch]; exact hasDerivAt_const (0 : ℂ) (μ ⟨i, hi⟩)

private theorem interior_badCoeffSet_eq_empty {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) (d : V → ℕ) (w₀ : C) :
    interior (badCoeffSet C d w₀) = ∅ := by
  let e : Fin C.card ≃ C := C.equivFin.symm
  let i₀ : Fin C.card := e.symm w₀
  let cOf : Fin C.card → SimpleCycle V := fun i ↦ (e i).1
  let push : (Fin C.card → ℂ) → (C → ℂ) := fun μ₀ w ↦ μ₀ (e.symm w)
  let Udom : Set ((ArrowEntry V d → ℂ) × ({i : Fin C.card // i ≠ i₀} → ℂ)) :=
    {p | simpleCycleTrace (cOf i₀) (repCoordEquiv p.1) ≠ 0}
  have hsub : push ⁻¹' badCoeffSet C d w₀ ⊆ sardParamMap cOf d i₀ ''
      (Udom ∩ {p | ¬ Function.Surjective (fderiv ℝ (sardParamMap cOf d i₀) p)}) := by
    rintro μ₀ ⟨φ, hsol, hne⟩
    have hei₀ : e i₀ = w₀ := e.apply_symm_apply w₀
    have hne' : simpleCycleTrace (cOf i₀) φ ≠ 0 := by dsimp only [cOf]; rwa [hei₀]
    let x := repCoordEquiv.symm φ
    let μ : {i : Fin C.card // i ≠ i₀} → ℂ := fun u ↦ μ₀ u.1
    have hxφ : repCoordEquiv x = φ := repCoordEquiv.apply_symm_apply φ
    have hfx : simpleCycleTrace (cOf i₀) (repCoordEquiv x) ≠ 0 := by rwa [hxφ]
    have hgx : sardRemSum cOf d i₀ (x, μ) =
        -(μ₀ i₀ * simpleCycleTrace (cOf i₀) (repCoordEquiv x)) := by
      rw [hxφ]; exact sardRemSum_eq_neg hI e i₀ hsol
    have hΨ_eq : sardParamMap cOf d i₀ (x, μ) = μ₀ := funext fun i ↦ by
      by_cases hi : i = i₀
      · dsimp only [sardParamMap]
        rw [dite_eq_left hi, hgx, neg_neg, hi]
        exact mul_div_cancel_right₀ (μ₀ i₀) hfx
      · dsimp only [sardParamMap]; exact dite_eq_right hi
    refine ⟨(x, μ), ⟨hfx, fun hsurj ↦ ?_⟩, hΨ_eq⟩
    let LM : ({i : Fin C.card // i ≠ i₀} → ℂ) →ₗ[ℝ] (Fin C.card → ℂ) :=
      (fderiv ℝ (sardParamMap cOf d i₀) (x, μ)).toLinearMap.comp
        (LinearMap.inr ℝ (ArrowEntry V d → ℂ) ({i : Fin C.card // i ≠ i₀} → ℂ))
    have hLM_surj : Function.Surjective LM := fun y ↦ by
      obtain ⟨⟨δx, δμ⟩, hδ⟩ := hsurj y
      refine ⟨δμ, ?_⟩
      have hsplit : ((δx, δμ) : (ArrowEntry V d → ℂ) × ({i : Fin C.card // i ≠ i₀} → ℂ)) =
          (δx, 0) + (0, δμ) := Prod.ext (add_zero δx).symm (zero_add δμ).symm
      rw [hsplit, map_add, fderiv_sardParamMap_fst_eq_zero hI e hsol hne' δx, zero_add] at hδ
      exact hδ
    have hle : Module.finrank ℝ (Fin C.card → ℂ) ≤
        Module.finrank ℝ ({i : Fin C.card // i ≠ i₀} → ℂ) := by
      have hr := LinearMap.finrank_range_le LM
      rwa [LinearMap.range_eq_top.mpr hLM_surj, finrank_top] at hr
    have hcard_lt : Fintype.card {i : Fin C.card // i ≠ i₀} < Fintype.card (Fin C.card) :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hs ↦ by
        obtain ⟨u, hu⟩ := hs i₀; exact u.2 hu
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hle
    omega
  have hsard : interior (sardParamMap cOf d i₀ ''
      (Udom ∩ {p | ¬ Function.Surjective (fderiv ℝ (sardParamMap cOf d i₀) p)})) = ∅ :=
    TauCeti.interior_image_criticalPoints_eq_empty
      (fun _ hp ↦ contDiffAt_sardParamMap cOf d i₀ hp) (by simp)
  have hint_pre : interior (push ⁻¹' badCoeffSet C d w₀) = ∅ :=
    Set.subset_empty_iff.mp ((interior_mono hsub).trans (le_of_eq hsard))
  refine Set.eq_empty_iff_forall_notMem.mpr fun ν₀ hν₀ ↦ ?_
  have hopen : IsOpen (push ⁻¹' interior (badCoeffSet C d w₀)) :=
    isOpen_interior.preimage (continuous_pi fun w ↦ continuous_apply (e.symm w))
  have hmem_pre : (fun i ↦ ν₀ (e i)) ∈ push ⁻¹' interior (badCoeffSet C d w₀) := by
    change (fun w ↦ ν₀ (e (e.symm w))) ∈ interior (badCoeffSet C d w₀)
    simpa only [Equiv.apply_symm_apply] using hν₀
  have hmem_int : (fun i ↦ ν₀ (e i)) ∈ interior (push ⁻¹' badCoeffSet C d w₀) :=
    hopen.subset_interior_iff.mpr (Set.preimage_mono interior_subset) hmem_pre
  rw [hint_pre] at hmem_int
  exact hmem_int

private theorem exists_nonzero_poly_vanishing_on_badCoeffSet
    {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) (d : V → ℕ) (w₀ : C) :
    ∃ G : MvPolynomial C ℂ, G ≠ 0 ∧
      ∀ ν ∈ badCoeffSet C d w₀, MvPolynomial.eval ν G = 0 := by
  let σ := ArrowEntry V d ⊕ Unit
  let R := MvPolynomial C ℂ
  let S := MvPolynomial (σ ⊕ C) ℂ
  let ι : R →+* S := (MvPolynomial.rename Sum.inr).toRingHom
  have hι_fp : ι.FinitePresentation := by
    let e := (MvPolynomial.sumAlgEquiv ℂ σ C).symm.toRingEquiv
    have he_fp : (e : MvPolynomial σ R →+* S).FinitePresentation :=
      RingHom.FinitePresentation.of_bijective e.bijective
    have halg_fp : (algebraMap R (MvPolynomial σ R)).FinitePresentation :=
      RingHom.finitePresentation_algebraMap.mpr inferInstance
    have hcomp_eq : (e : MvPolynomial σ R →+* S).comp (algebraMap R (MvPolynomial σ R)) = ι :=
      RingHom.ext fun p ↦ by
        have h := AlgHom.congr_fun
          (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℂ) (S₁ := σ) (S₂ := C)) p
        simpa [e, ι, MvPolynomial.algebraMap_eq] using
          congrArg (MvPolynomial.sumAlgEquiv ℂ σ C).symm h.symm
    rw [← hcomp_eq]
    exact RingHom.FinitePresentation.comp he_fp halg_fp
  let eqPoly : Option (ArrowEntry V d) → S
    | none =>
        MvPolynomial.X (Sum.inl (Sum.inr ())) *
          MvPolynomial.rename (Sum.inl ∘ Sum.inl) (simpleCycleTracePoly w₀.1) - 1
    | some idx =>
        ∑ w : C, MvPolynomial.X (Sum.inr w) *
          MvPolynomial.rename (Sum.inl ∘ Sum.inl)
            (cycleDerivEntryPoly w.1 idx.1 idx.2.2 idx.2.1)
  let T : Set S := Set.range eqPoly
  have hT_constr : IsConstructible (PrimeSpectrum.zeroLocus T) := by
    rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_range eqPoly)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus T).isOpen_compl
  have hK_constr : IsConstructible (PrimeSpectrum.comap ι '' PrimeSpectrum.zeroLocus T) :=
    PrimeSpectrum.isConstructible_comap_image hι_fp hT_constr
  have hbridge (ν : C → ℂ) :
      ν ∈ badCoeffSet C d w₀ ↔
        MvPolynomial.pointToPoint (k := ℂ) ν ∈
          PrimeSpectrum.comap ι '' PrimeSpectrum.zeroLocus T := by
    constructor
    · rintro ⟨φ, hsol, hne⟩
      let x : ArrowEntry V d → ℂ := repCoordEquiv.symm φ
      have hxφ : repCoordEquiv x = φ := repCoordEquiv.apply_symm_apply φ
      let z : ℂ := (simpleCycleTrace w₀.1 φ)⁻¹
      let pt : (σ ⊕ C) → ℂ := Sum.elim (Sum.elim x (fun _ ↦ z)) ν
      have hpt_inl : pt ∘ (Sum.inl ∘ Sum.inl) = x := by ext idx; rfl
      have hpt_inr : pt ∘ Sum.inr = ν := by ext w; rfl
      refine ⟨MvPolynomial.pointToPoint (k := ℂ) pt, ?_, ?_⟩
      · rintro _ ⟨o, rfl⟩
        change eqPoly o ∈ MvPolynomial.vanishingIdeal ℂ {pt}
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        cases o with
        | none =>
          simp only [eqPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
            MvPolynomial.aeval_rename, hpt_inl]
          change z * MvPolynomial.eval x (simpleCycleTracePoly w₀.1) - 1 = 0
          rw [eval_simpleCycleTracePoly, hxφ]
          exact sub_eq_zero.mpr (inv_mul_cancel₀ hne)
        | some idx =>
          simp only [eqPoly, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
            hpt_inl]
          change (∑ w : C, ν w * MvPolynomial.eval x
            (cycleDerivEntryPoly w.1 idx.1 idx.2.2 idx.2.1)) = 0
          simp_rw [eval_cycleDerivEntryPoly, hxφ]
          have hlin := congrArg (fun f ↦ LinearMap.toMatrix' f idx.2.2 idx.2.1) (hsol idx.1)
          rw [map_zero, Matrix.zero_apply] at hlin
          rw [← hlin, potentialDeriv, map_sum]
          simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
          exact (sum_extendPotential_mul C ν fun w ↦
            LinearMap.toMatrix' (cycleDeriv w idx.1 φ) idx.2.2 idx.2.1).symm
      · ext p
        change ι p ∈ MvPolynomial.vanishingIdeal ℂ {pt} ↔ p ∈ MvPolynomial.vanishingIdeal ℂ {ν}
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff,
          MvPolynomial.mem_vanishingIdeal_singleton_iff]
        change MvPolynomial.aeval pt (MvPolynomial.rename Sum.inr p) = 0 ↔ _
        rw [MvPolynomial.aeval_rename, hpt_inr]
    · rintro ⟨P, hPT, hPcomap⟩
      obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      have hMcomap_ne_top : Ideal.comap ι M ≠ ⊤ := by
        have hM1 : (1 : S) ∉ M := (Ideal.ne_top_iff_one M).mp hM_max.ne_top
        rwa [Ideal.ne_top_iff_one, Ideal.mem_comap, map_one]
      have hν_le_M : MvPolynomial.vanishingIdeal ℂ {ν} ≤ Ideal.comap ι M := by
        change (MvPolynomial.pointToPoint (k := ℂ) ν).asIdeal ≤ Ideal.comap ι M
        rw [← hPcomap]; exact Ideal.comap_mono hPM
      have hν_max : (MvPolynomial.vanishingIdeal ℂ {ν}).IsMaximal := inferInstance
      have hMcomap_eq : Ideal.comap ι M = MvPolynomial.vanishingIdeal ℂ {ν} :=
        (hν_max.eq_of_le hMcomap_ne_top hν_le_M).symm
      obtain ⟨pt, hM_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM_max
      have hpt_inr (w : C) : pt (Sum.inr w) = ν w := by
        let q : R := MvPolynomial.X w - MvPolynomial.C (ν w)
        have hιq : ι q ∈ M := by
          change q ∈ Ideal.comap ι M
          rw [hMcomap_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp [q]
        rw [hM_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hιq
        change MvPolynomial.aeval pt (MvPolynomial.rename Sum.inr q) = 0 at hιq
        rw [MvPolynomial.aeval_rename] at hιq
        simpa [q, sub_eq_zero] using hιq
      let x : ArrowEntry V d → ℂ := fun idx ↦ pt (Sum.inl (Sum.inl idx))
      let φ : TauCeti.dimensionRepSpace ℂ V d := repCoordEquiv x
      have hpt_inl : pt ∘ (Sum.inl ∘ Sum.inl) = x := by ext idx; rfl
      have heval_zero (o : Option (ArrowEntry V d)) : MvPolynomial.aeval pt (eqPoly o) = 0 := by
        have hmem : eqPoly o ∈ M := hPM (hPT ⟨o, rfl⟩)
        rwa [hM_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
      refine ⟨φ, fun a ↦ ?_, ?_⟩
      · apply LinearMap.toMatrix'.injective
        rw [map_zero]; ext s r
        have ho := heval_zero (some ⟨a, r, s⟩)
        simp only [eqPoly, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
          hpt_inl, hpt_inr] at ho
        change (∑ w : C, ν w * MvPolynomial.eval x (cycleDerivEntryPoly w.1 a s r)) = 0 at ho
        simp_rw [eval_cycleDerivEntryPoly] at ho
        rw [potentialDeriv, map_sum]
        simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        exact (sum_extendPotential_mul C ν fun w ↦
          LinearMap.toMatrix' (cycleDeriv w a φ) s r).trans ho
      · have ho := heval_zero none
        simp only [eqPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
          MvPolynomial.aeval_rename, hpt_inl] at ho
        change pt (Sum.inl (Sum.inr ())) * MvPolynomial.eval x (simpleCycleTracePoly w₀.1) - 1 = 0
          at ho
        rw [eval_simpleCycleTracePoly] at ho
        intro htr0
        change simpleCycleTrace w₀.1 φ = 0 at htr0
        rw [htr0, mul_zero, zero_sub] at ho
        exact neg_ne_zero.mpr one_ne_zero ho
  obtain ⟨Sdata, hSdata⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hK_constr
  have hmem_data (ν : C → ℂ) : ν ∈ badCoeffSet C d w₀ ↔
      ∃ D ∈ Sdata, (∀ k : Fin D.n, MvPolynomial.eval ν (D.g k) = 0) ∧
        MvPolynomial.eval ν D.f ≠ 0 := by
    have hmem_S : MvPolynomial.pointToPoint (k := ℂ) ν ∈
        PrimeSpectrum.comap ι '' PrimeSpectrum.zeroLocus T ↔
        MvPolynomial.pointToPoint (k := ℂ) ν ∈ Sdata.toSet := by rw [hSdata]
    rw [hbridge ν, hmem_S, PrimeSpectrum.ConstructibleSetData.toSet]
    simp only [Set.mem_iUnion, exists_prop]
    refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
    rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change (Set.range D.g ⊆ MvPolynomial.vanishingIdeal ℂ {ν} ∧
      D.f ∉ MvPolynomial.vanishingIdeal ℂ {ν}) ↔ _
    rw [Set.range_subset_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact and_congr (forall_congr' fun k ↦
      MvPolynomial.mem_vanishingIdeal_singleton_iff ν (D.g k)) Iff.rfl
  have hint_empty := interior_badCoeffSet_eq_empty hI d w₀
  have hpiece : ∀ D ∈ Sdata, D.f = 0 ∨ ∃ k : Fin D.n, D.g k ≠ 0 := fun D hD ↦ by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hf_ne, hg_zero⟩
    obtain ⟨hW_open, hW_dense⟩ := isOpen_and_dense_mvPolynomial_ne_zero hf_ne
    obtain ⟨ν₁, hν₁⟩ := hW_dense.nonempty
    have hW_sub : {ν : C → ℂ | MvPolynomial.eval ν D.f ≠ 0} ⊆ badCoeffSet C d w₀ := fun ν hν ↦
      (hmem_data ν).mpr ⟨D, hD, fun k ↦ by rw [hg_zero k, map_zero], hν⟩
    have hmem_int : ν₁ ∈ interior (badCoeffSet C d w₀) :=
      hW_open.subset_interior_iff.mpr hW_sub hν₁
    rw [hint_empty] at hmem_int; exact hmem_int
  let pickPoly : PrimeSpectrum.BasicConstructibleSetData R → R := fun D ↦
    if h : ∃ k : Fin D.n, D.g k ≠ 0 then D.g h.choose else 1
  have hpick_ne : ∀ D ∈ Sdata, pickPoly D ≠ 0 := fun D _ ↦ by
    by_cases h : ∃ k : Fin D.n, D.g k ≠ 0
    · simpa [pickPoly, h] using h.choose_spec
    · simp [pickPoly, h]
  refine ⟨∏ D ∈ Sdata, pickPoly D, Finset.prod_ne_zero_iff.mpr hpick_ne, fun ν hν ↦ ?_⟩
  rw [map_prod]
  obtain ⟨D, hD, hg_ev, hf_ev⟩ := (hmem_data ν).mp hν
  have hex : ∃ k : Fin D.n, D.g k ≠ 0 :=
    (hpiece D hD).resolve_left fun hf0 ↦ hf_ev (by rw [hf0, map_zero])
  exact Finset.prod_eq_zero hD (by simpa [pickPoly, hex] using hg_ev hex.choose)

/-- **Generic trace vanishing on critical loci**: if every simple cycle in `C` meets `I` in a
single arrow, then for any dimension vector `d : V → ℕ` there exists a dense open subset
`U : Set (C → ℂ)` such that for every `ν ∈ U` and every $d$-dimensional critical point `φ` of
$W = \sum_{w \in C} \nu_w w$, the trace $\mathrm{Tr}(w)|_\phi$ vanishes for all `w ∈ C`. -/
theorem exists_dense_open_trace_vanishing
    {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) (d : V → ℕ) :
    ∃ U : Set (C → ℂ), IsOpen U ∧ Dense U ∧
      ∀ ν ∈ U, ∀ φ : TauCeti.dimensionRepSpace ℂ V d,
        IsPotentialSolution (fun w ↦ if hw : w ∈ C then ν ⟨w, hw⟩ else 0) φ →
          ∀ w ∈ C, simpleCycleTrace w φ = 0 := by
  have hG (w₀ : C) := exists_nonzero_poly_vanishing_on_badCoeffSet hI d w₀
  let Uw : C → Set (C → ℂ) := fun w₀ ↦ {ν : C → ℂ | MvPolynomial.eval ν (hG w₀).choose ≠ 0}
  have hUw (w₀ : C) := isOpen_and_dense_mvPolynomial_ne_zero (hG w₀).choose_spec.1
  obtain ⟨hU_open, hU_dense⟩ :=
    isOpen_and_dense_iInter_of_finite (fun w₀ ↦ (hUw w₀).1) (fun w₀ ↦ (hUw w₀).2)
  refine ⟨⋂ w₀ : C, Uw w₀, hU_open, hU_dense, fun ν hν φ hsol w hw ↦ ?_⟩
  by_contra htr_ne
  exact (Set.mem_iInter.mp hν ⟨w, hw⟩) ((hG ⟨w, hw⟩).choose_spec.2 ν ⟨φ, hsol, htr_ne⟩)

/-- Abelian specialization (`d = fun _ ↦ 1`) of `exists_dense_open_trace_vanishing`. -/
theorem exists_dense_open_abelian_cycle_vanishing
    {C : Finset (SimpleCycle V)} {I : Finset (Total V)}
    (hI : ∀ w ∈ C, (w.arrows ∩ I).card = 1) :
    ∃ U : Set (C → ℂ), IsOpen U ∧ Dense U ∧
      ∀ ν ∈ U, ∀ φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1),
        IsPotentialSolution (fun w ↦ if hw : w ∈ C then ν ⟨w, hw⟩ else 0) φ →
          ∀ w ∈ C, simpleCycleTrace w φ = 0 ∧ ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 :=
  have ⟨U, hUo, hUd, hU⟩ := exists_dense_open_trace_vanishing hI (fun _ ↦ 1)
  ⟨U, hUo, hUd, fun ν hν φ hsol w hw ↦
    have htr := hU ν hν φ hsol w hw
    ⟨htr, (simpleCycleTrace_abelian_eq_zero_iff w φ).mp htr⟩⟩

end FixedQuiver

end GenericTraceVanishing

/-! ### 5. Generic Potentials (Definition A.9) -/

section GenericPotentials

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- For a subset of arrows `I : Finset (Total V)`, the finite set $Q_2^I$ of simple oriented cycles
that contain a unique arrow of `I`. -/
noncomputable def cutSupportedCycles (I : Finset (Total V)) : Finset (SimpleCycle V) := by
  classical exact Finset.univ.filter fun w ↦ ∃! a : Total V, a ∈ w.arrows ∧ a ∈ I

/-- Membership in `cutSupportedCycles I` in terms of `∃!`. -/
theorem mem_cutSupportedCycles_iff_existsUnique (I : Finset (Total V)) (w : SimpleCycle V) :
    w ∈ cutSupportedCycles I ↔ ∃! a : Total V, a ∈ w.arrows ∧ a ∈ I := by
  classical change w ∈ Finset.univ.filter (fun u ↦ ∃! a : Total V, a ∈ u.arrows ∧ a ∈ I) ↔ _; simp

/-- Membership in `cutSupportedCycles I` in terms of intersection cardinality. -/
@[simp]
theorem mem_cutSupportedCycles_iff [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (I : Finset (Total V)) (w : SimpleCycle V) :
    w ∈ cutSupportedCycles I ↔ (w.arrows ∩ I).card = 1 := by
  rw [mem_cutSupportedCycles_iff_existsUnique, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha, huniq⟩ ↦ ⟨a, Finset.ext fun b ↦ ?_⟩, fun ⟨a, ha⟩ ↦
    ⟨a, Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a),
      fun b hb ↦ Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr hb)⟩⟩
  rw [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hb ↦ huniq b hb, fun hba ↦ hba ▸ ha⟩

/-- Dense open trace-vanishing locus on any cycle subset `C ⊆ cutSupportedCycles I` for
dimension vector `d : V → ℕ`. -/
theorem exists_dense_open_subpotential_for (d : V → ℕ) (I : Finset (Total V))
    (C : {C : Finset (SimpleCycle V) // C ⊆ cutSupportedCycles I}) :
    ∃ U : Set (C.1 → ℂ), IsOpen U ∧ Dense U ∧
      ∀ ν ∈ U, ∀ (μ : SimpleCycle V → ℂ),
        (∀ w : C.1, μ w.1 = ν w) → (∀ w : SimpleCycle V, w ∉ C.1 → μ w = 0) →
        ∀ φ : TauCeti.dimensionRepSpace ℂ V d,
          IsPotentialSolution μ φ → ∀ w ∈ C.1, simpleCycleTrace w φ = 0 := by
  classical
  obtain ⟨U, hUo, hUd, hU⟩ := exists_dense_open_trace_vanishing
    (fun w hw ↦ (mem_cutSupportedCycles_iff I w).mp (C.2 hw)) d
  refine ⟨U, hUo, hUd, fun ν hν μ hμ_in hμ_out φ hsol w hw ↦ ?_⟩
  rw [show μ = fun u ↦ if hu : u ∈ C.1 then ν ⟨u, hu⟩ else 0 from funext fun u ↦ by
    by_cases hu : u ∈ C.1
    · simp [hu, hμ_in ⟨u, hu⟩]
    · simp [hu, hμ_out u hu]] at hsol
  exact hU ν hν φ hsol w hw

/-- Dense open trace-vanishing locus on `C ⊆ cutSupportedCycles I` for Abelian representations. -/
theorem exists_dense_open_abelian_subpotential
    (I : Finset (Total V)) (C : {C : Finset (SimpleCycle V) // C ⊆ cutSupportedCycles I}) :
    ∃ U : Set (C.1 → ℂ), IsOpen U ∧ Dense U ∧
      ∀ ν ∈ U, ∀ (μ : SimpleCycle V → ℂ),
        (∀ w : C.1, μ w.1 = ν w) → (∀ w : SimpleCycle V, w ∉ C.1 → μ w = 0) →
        ∀ φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1),
          IsPotentialSolution μ φ → ∀ w ∈ C.1, simpleCycleTrace w φ = 0 :=
  exists_dense_open_subpotential_for (fun _ ↦ 1) I C

variable (V) in
/-- The dense open set of **generic potentials** on a finite quiver `V` at dimension vector `d`. -/
noncomputable def genericPotentialSetFor (d : V → ℕ) : Set (SimpleCycle V → ℂ) :=
  ⋂ (I : Finset (Total V)) (C : {C : Finset (SimpleCycle V) // C ⊆ cutSupportedCycles I}),
    (fun (ν : SimpleCycle V → ℂ) (w : C.1) ↦ ν w.1) ⁻¹'
      (exists_dense_open_subpotential_for d I C).choose

private theorem isOpen_and_dense_genericPotentialSetFor (d : V → ℕ) :
    IsOpen (genericPotentialSetFor V d) ∧ Dense (genericPotentialSetFor V d) := by
  classical
  have hIC (I : Finset (Total V)) (C : {C : Finset (SimpleCycle V) // C ⊆ cutSupportedCycles I}) :=
    isOpen_and_dense_preimage_proj C.1
      (exists_dense_open_subpotential_for d I C).choose_spec.1
      (exists_dense_open_subpotential_for d I C).choose_spec.2.1
  have hI (I : Finset (Total V)) :=
    isOpen_and_dense_iInter_of_finite (fun C ↦ (hIC I C).1) (fun C ↦ (hIC I C).2)
  exact isOpen_and_dense_iInter_of_finite (fun I ↦ (hI I).1) (fun I ↦ (hI I).2)

/-- `genericPotentialSetFor V d` is open in `SimpleCycle V → ℂ`. -/
theorem isOpen_genericPotentialSetFor (d : V → ℕ) : IsOpen (genericPotentialSetFor V d) :=
  (isOpen_and_dense_genericPotentialSetFor d).1
/-- `genericPotentialSetFor V d` is dense in `SimpleCycle V → ℂ`. -/
theorem dense_genericPotentialSetFor (d : V → ℕ) : Dense (genericPotentialSetFor V d) :=
  (isOpen_and_dense_genericPotentialSetFor d).2
/-- General sub-potential trace-vanishing property of `genericPotentialSetFor V d`. -/
theorem simpleCycleTrace_eq_zero_of_mem_genericPotentialSetFor {d : V → ℕ}
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSetFor V d)
    (I : Finset (Total V)) {C : Finset (SimpleCycle V)} (hC : C ⊆ cutSupportedCycles I)
    {μ : SimpleCycle V → ℂ} (hμ_in : ∀ w ∈ C, μ w = ν w)
    (hμ_out : ∀ w : SimpleCycle V, w ∉ C → μ w = 0)
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hsol : IsPotentialSolution μ φ)
    {w : SimpleCycle V} (hw : w ∈ C) : simpleCycleTrace w φ = 0 :=
  (exists_dense_open_subpotential_for d I ⟨C, hC⟩).choose_spec.2.2 (fun u ↦ ν u.1)
    (Set.mem_iInter.mp (Set.mem_iInter.mp hν I) ⟨C, hC⟩) μ (fun u ↦ hμ_in u.1 u.2) hμ_out φ
    hsol w hw
variable (V) in
/-- The dense open set of **Abelian generic potentials** on a finite quiver `V`. -/
@[expose] noncomputable def genericPotentialSet : Set (SimpleCycle V → ℂ) :=
  genericPotentialSetFor V (fun _ ↦ 1)
/-- `genericPotentialSet V` is open in `SimpleCycle V → ℂ`. -/
theorem isOpen_genericPotentialSet : IsOpen (genericPotentialSet V) :=
  isOpen_genericPotentialSetFor (fun _ ↦ 1)
/-- `genericPotentialSet V` is dense in `SimpleCycle V → ℂ`. -/
theorem dense_genericPotentialSet : Dense (genericPotentialSet V) :=
  dense_genericPotentialSetFor (fun _ ↦ 1)
/-- `genericPotentialSet V` is nonempty on every finite quiver `V`. -/
theorem genericPotentialSet_nonempty : (genericPotentialSet V).Nonempty :=
  dense_genericPotentialSet.nonempty
/-- General sub-potential cycle-vanishing property of `genericPotentialSet V`. -/
theorem simpleCycleTrace_eq_zero_of_mem_genericPotentialSet
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSet V)
    (I : Finset (Total V)) {C : Finset (SimpleCycle V)} (hC : C ⊆ cutSupportedCycles I)
    {μ : SimpleCycle V → ℂ} (hμ_in : ∀ w ∈ C, μ w = ν w)
    (hμ_out : ∀ w : SimpleCycle V, w ∉ C → μ w = 0)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)} (hsol : IsPotentialSolution μ φ)
    {w : SimpleCycle V} (hw : w ∈ C) :
    simpleCycleTrace w φ = 0 ∧ ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 :=
  have htr := simpleCycleTrace_eq_zero_of_mem_genericPotentialSetFor hν I hC hμ_in hμ_out hsol hw
  ⟨htr, (simpleCycleTrace_abelian_eq_zero_iff w φ).mp htr⟩
/-- Sub-potential arrow-vanishing property on `genericPotentialSet V`. -/
theorem exists_vanishing_arrow_of_mem_genericPotentialSet
    [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSet V)
    (I : Finset (Total V)) {C : Finset (SimpleCycle V)} (hC : C ⊆ cutSupportedCycles I)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (hsol : IsPotentialSolution (fun w ↦ if w ∈ C then ν w else 0) φ)
    {w : SimpleCycle V} (hw : w ∈ C) :
    simpleCycleTrace w φ = 0 ∧ ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 :=
  simpleCycleTrace_eq_zero_of_mem_genericPotentialSet hν I hC
    (fun _ hu ↦ by simp [hu]) (fun _ hu ↦ by simp [hu]) hsol hw
/-- Cut arrow-vanishing property on `genericPotentialSet V`. -/
theorem exists_vanishing_arrow_of_mem_genericPotentialSet_of_cut
    [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSet V)
    {I : Finset (Total V)} (hcut : ∀ w : SimpleCycle V, (w.arrows ∩ I).card = 1)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)} (hsol : IsPotentialSolution ν φ)
    (w : SimpleCycle V) :
    simpleCycleTrace w φ = 0 ∧ ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 :=
  simpleCycleTrace_eq_zero_of_mem_genericPotentialSet hν I
    (fun u _ ↦ (mem_cutSupportedCycles_iff I u).mpr (hcut u))
    (fun _ _ ↦ rfl) (fun u hu ↦ (hu (Finset.mem_univ u)).elim) hsol (Finset.mem_univ w)
end GenericPotentials
/-! ### 6. Non-Vacuity and Strictness Witness on `TauCeti.Quiver.OneLoop` -/
section OneLoopWitness
/-- Unique hom-type instance on `TauCeti.Quiver.OneLoop` for the non-vacuity witness. -/
local instance instUniqueHomOneLoop (a b : TauCeti.Quiver.OneLoop) : Unique (a ⟶ b) where
  default := by cases a; cases b; exact TauCeti.Quiver.OneLoop.loop
  uniq _ := Subsingleton.elim _ _
/-- On `TauCeti.Quiver.OneLoop`, `0 ∉ genericPotentialSet TauCeti.Quiver.OneLoop`. -/
theorem zero_not_mem_genericPotentialSet_oneLoop :
    (0 : SimpleCycle TauCeti.Quiver.OneLoop → ℂ) ∉
      genericPotentialSet TauCeti.Quiver.OneLoop := by
  intro h0
  let c := TauCeti.Quiver.OneLoop.loop.toPath
  have hcut : ∀ w : SimpleCycle TauCeti.Quiver.OneLoop,
      (w.arrows ∩ (Finset.univ : Finset (Total TauCeti.Quiver.OneLoop))).card = 1 := fun w ↦ by
    rw [Finset.inter_univ]
    have h1 := Finset.Nonempty.card_pos w.arrows_nonempty
    have h2 : w.arrows.card ≤ Fintype.card (Total TauCeti.Quiver.OneLoop) := Finset.card_le_univ _
    have h3 : Fintype.card (Total TauCeti.Quiver.OneLoop) = 1 := Fintype.card_eq_one_iff.mpr
      ⟨⟨TauCeti.Quiver.OneLoop.vertex, TauCeti.Quiver.OneLoop.vertex,
        TauCeti.Quiver.OneLoop.loop⟩, fun ⟨⟨⟩, ⟨⟩, e⟩ ↦
        congrArg (Total.mk TauCeti.Quiver.OneLoop.vertex TauCeti.Quiver.OneLoop.vertex)
          (Subsingleton.elim e TauCeti.Quiver.OneLoop.loop)⟩
    omega
  obtain ⟨_, a, _, ha0⟩ := exists_vanishing_arrow_of_mem_genericPotentialSet_of_cut h0 hcut
    (fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ zero_smul ℂ _)
    (φ := (fun _ _ _ ↦ LinearMap.id :
      TauCeti.dimensionRepSpace ℂ TauCeti.Quiver.OneLoop (fun _ ↦ 1)))
    (SimpleCycle.ofPath c
      ⟨by simp [c], by rw [← map_left_toTotalList, Path.toTotalList_toPath]; simp⟩)
  exact one_ne_zero ((rfl : (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) 1 0 = 1).symm.trans
    (by rw [ha0]; rfl))
end OneLoopWitness
end Papers.arxiv_2110_06652
