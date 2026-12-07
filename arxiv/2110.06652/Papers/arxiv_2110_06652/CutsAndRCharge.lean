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

public import Papers.arxiv_2110_06652.QuiverCurrents

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cuts, Weak Cuts, Strong Cuts, and R-Charges on Quivers

Formalization of Section 2.3 (Figure 3, Figure 4, Figure 5,
Figure 6) and Appendix A.3 (Lemma A.5, Lemma A.6) of Pierre
Descombes and Boris Pioline, *On the existence of scaling multi-centered black holes*
(`arXiv:2110.06652v3`).

## Main declarations

* `cycleCharge`, `IsRCharge`, `cutCharge`, `IsCut`, `IsWeakCut`, `IsStrongCut`, `IsMaximalWeakCut`:
  charges, R-charges, cut charges $R_I$, and cut classes (Section 2.3).
* `cycleCharge_eq_cutCharge_of_ge`, `exists_isCut_tfae`: Lemma A.5 (Appendix A.3).
* `PentagramVertex`, `HexagramVertex`: pentagram (Figure 4) and hexagram
  (Figure 5) obstructions with explicit maximal weak cuts.
* `IsHamiltonianCycle`, `IsHamiltonianOrdering`, `backwardArrows`,
  `isCut_iff_exists_hamiltonianOrdering`, `isStrongCut_backwardArrows`,
  `not_exists_isRCharge_of_two_hamiltonianCycles`: Lemma A.6 (Appendix A.3) and remarks.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

/-! ### 1. Charges, R-Charges, Cuts, Weak Cuts, and Strong Cuts -/

section ChargesAndCuts

variable {V : Type u} [Quiver.{v} V]

/-- The charge $R \circ \partial_2(w) = \sum_{a \in w} R(a)$ of a simple oriented cycle $w \in Q_2$
under an arrow charge assignment $R : Q_1 \to \mathbb{R}$. -/
def cycleCharge (R : Total V → ℝ) (w : SimpleCycle V) : ℝ := ∑ a ∈ w.arrows, R a
/-- Definitional unfolding of `cycleCharge`. -/
theorem cycleCharge_def (R : Total V → ℝ) (w : SimpleCycle V) :
    cycleCharge R w = ∑ a ∈ w.arrows, R a := by rfl
/-- Pairing `R` with `cycleCurrent V w` over a finite quiver equals `cycleCharge R w`. -/
theorem cycleCharge_eq_sum_mul_cycleCurrent [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (R : Total V → ℝ) (w : SimpleCycle V) :
    cycleCharge R w = ∑ a : Total V, R a * cycleCurrent V w a := by
  classical
  rw [cycleCharge_def, ← Finset.sum_subset (Finset.subset_univ w.arrows)]
  · exact Finset.sum_congr rfl fun a ha ↦ by simp [cycleCurrent_apply, ha]
  · intro a _ ha; simp [cycleCurrent_apply, ha]
/-- Pairing `R` with `boundaryMap₂ V μ` expands as `∑ w, μ w * cycleCharge R w`. -/
theorem sum_mul_boundaryMap₂ [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (R : Total V → ℝ) (μ : SimpleCycle V → ℝ) :
    (∑ a : Total V, R a * boundaryMap₂ V μ a) = ∑ w : SimpleCycle V, μ w * cycleCharge R w := by
  classical
  simp_rw [boundaryMap₂_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [cycleCharge_eq_sum_mul_cycleCurrent, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [cycleCurrent_apply]; split_ifs <;> ring
/-- An arrow charge $R : Q_1 \to \mathbb{R}$ is an *R-charge* if every simple oriented cycle
$w \in Q_2$ has charge $R \circ \partial_2(w) = 2$. -/
@[expose] def IsRCharge (R : Total V → ℝ) : Prop := ∀ w : SimpleCycle V, cycleCharge R w = 2
/-- Definitional unfolding of `IsRCharge`. -/
theorem isRCharge_def (R : Total V → ℝ) :
    IsRCharge R = ∀ w : SimpleCycle V, cycleCharge R w = 2 := rfl
/-- `R` is an R-charge iff `cycleCharge R w = 2` for every simple oriented cycle `w`. -/
@[grind =]
theorem isRCharge_iff (R : Total V → ℝ) :
    IsRCharge R ↔ ∀ w : SimpleCycle V, cycleCharge R w = 2 := Iff.rfl
/-- The charge $R_I : Q_1 \to \mathbb{R}$ attached to a finite arrow subset $I \subseteq Q_1$,
assigning $2$ to arrows in $I$ and $0$ outside $I$. -/
noncomputable def cutCharge (I : Finset (Total V)) : Total V → ℝ :=
  let _ := Classical.decEq V
  let _ := fun a b : V ↦ Classical.decEq (a ⟶ b)
  fun a ↦ if a ∈ I then 2 else 0
/-- Pointwise evaluation of `cutCharge`. -/
@[grind =]
theorem cutCharge_apply [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (I : Finset (Total V)) (a : Total V) : cutCharge I a = if a ∈ I then 2 else 0 := by
  dsimp only [cutCharge]; by_cases h : a ∈ I <;> simp [h]
/-- On any simple oriented cycle $w \in Q_2$, $R_I \circ \partial_2(w) = 2 |w \cap I|$. -/
theorem cycleCharge_cutCharge [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (I : Finset (Total V)) (w : SimpleCycle V) :
    cycleCharge (cutCharge I) w = 2 * ((w.arrows ∩ I).card : ℝ) := by
  rw [cycleCharge_def]; simp_rw [cutCharge_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    show w.arrows.filter (fun a ↦ a ∈ I) = w.arrows ∩ I from Finset.ext fun a ↦ by simp]
/-- A finite arrow subset $I \subseteq Q_1$ is a *cut* if every simple cycle meets $I$ once. -/
@[expose] def IsCut (I : Finset (Total V)) : Prop :=
  ∀ w : SimpleCycle V, ∃! a : Total V, a ∈ w.arrows ∧ a ∈ I
/-- `I` is a cut iff `(w.arrows ∩ I).card = 1` for every simple cycle `w`. -/
@[grind =]
theorem isCut_iff [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] (I : Finset (Total V)) :
    IsCut I ↔ ∀ w : SimpleCycle V, (w.arrows ∩ I).card = 1 := by
  refine forall_congr' fun w ↦ ?_; rw [Finset.card_eq_one]
  exact ⟨fun ⟨a, ha, hu⟩ ↦ ⟨a, Finset.ext fun b ↦ by simpa using ⟨hu b, fun h ↦ h ▸ ha⟩⟩,
    fun ⟨a, h⟩ ↦ ⟨a, Finset.mem_inter.mp (h ▸ Finset.mem_singleton_self a),
      fun b hb ↦ Finset.mem_singleton.mp (h ▸ Finset.mem_inter.mpr hb)⟩⟩
/-- A finite arrow subset $I \subseteq Q_1$ is a *weak cut* if every simple cycle meets $I$ at most
once. -/
@[expose] def IsWeakCut (I : Finset (Total V)) : Prop :=
  ∀ w : SimpleCycle V, ∀ a ∈ w.arrows, a ∈ I → ∀ b ∈ w.arrows, b ∈ I → a = b
/-- `I` is a weak cut iff `(w.arrows ∩ I).card ≤ 1` for every simple cycle `w`. -/
@[grind =]
theorem isWeakCut_iff [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] (I : Finset (Total V)) :
    IsWeakCut I ↔ ∀ w : SimpleCycle V, (w.arrows ∩ I).card ≤ 1 := by
  refine forall_congr' fun w ↦ ?_; rw [Finset.card_le_one]
  exact ⟨fun h a ha b hb ↦ h a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
      b (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2,
    fun h a haw haI b hbw hbI ↦
      h a (Finset.mem_inter.mpr ⟨haw, haI⟩) b (Finset.mem_inter.mpr ⟨hbw, hbI⟩)⟩
/-- A finite arrow subset $I \subseteq Q_1$ is a *strong cut* if every simple cycle meets $I$. -/
@[expose] def IsStrongCut (I : Finset (Total V)) : Prop :=
  ∀ w : SimpleCycle V, ∃ a : Total V, a ∈ w.arrows ∧ a ∈ I
/-- `I` is a strong cut iff `1 ≤ (w.arrows ∩ I).card` for every simple cycle `w`. -/
@[grind =]
theorem isStrongCut_iff [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] (I : Finset (Total V)) :
    IsStrongCut I ↔ ∀ w : SimpleCycle V, 1 ≤ (w.arrows ∩ I).card := by
  refine forall_congr' fun w ↦ ?_
  rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_inter.mpr ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_inter.mp ha⟩⟩
/-- A finite arrow subset $I \subseteq Q_1$ is a *maximal weak cut* if it is an inclusion-maximal
weak cut. -/
def IsMaximalWeakCut (I : Finset (Total V)) : Prop :=
  IsWeakCut I ∧ ∀ J : Finset (Total V), IsWeakCut J → I ⊆ J → J = I
/-- `I` is a maximal weak cut iff it is a weak cut with no strictly larger weak cut. -/
@[grind =]
theorem isMaximalWeakCut_iff (I : Finset (Total V)) :
    IsMaximalWeakCut I ↔ IsWeakCut I ∧ ∀ J : Finset (Total V), IsWeakCut J → I ⊆ J → J = I := by
  rfl
/-- A subset $I$ is a cut iff its associated charge $R_I$ is an R-charge. -/
theorem isCut_iff_isRCharge_cutCharge (I : Finset (Total V)) :
    IsCut I ↔ IsRCharge (cutCharge I) := by
  classical
  rw [isCut_iff, isRCharge_iff]
  refine forall_congr' fun w ↦ ?_; rw [cycleCharge_cutCharge]
  exact ⟨fun h ↦ by simp [h],
    fun h ↦ by exact_mod_cast (by linarith : ((w.arrows ∩ I).card : ℝ) = 1)⟩
/-- A subset $I$ is a weak cut iff $R_I \circ \partial_2(w) \le 2$ for every simple cycle $w$. -/
theorem isWeakCut_iff_cycleCharge_le_two (I : Finset (Total V)) :
    IsWeakCut I ↔ ∀ w : SimpleCycle V, cycleCharge (cutCharge I) w ≤ 2 := by
  classical
  rw [isWeakCut_iff]; refine forall_congr' fun w ↦ ?_; rw [cycleCharge_cutCharge]
  exact ⟨fun h ↦ by have : ((w.arrows ∩ I).card : ℝ) ≤ 1 := (by exact_mod_cast h); linarith,
    fun h ↦ by exact_mod_cast (by linarith : ((w.arrows ∩ I).card : ℝ) ≤ 1)⟩
/-- A subset $I$ is a strong cut iff $2 \le R_I \circ \partial_2(w)$ for every simple cycle $w$. -/
theorem isStrongCut_iff_two_le_cycleCharge (I : Finset (Total V)) :
    IsStrongCut I ↔ ∀ w : SimpleCycle V, 2 ≤ cycleCharge (cutCharge I) w := by
  classical
  rw [isStrongCut_iff]; refine forall_congr' fun w ↦ ?_; rw [cycleCharge_cutCharge]
  exact ⟨fun h ↦ by have : (1 : ℝ) ≤ ((w.arrows ∩ I).card : ℝ) := (by exact_mod_cast h); linarith,
    fun h ↦ by exact_mod_cast (by linarith : (1 : ℝ) ≤ ((w.arrows ∩ I).card : ℝ))⟩
/-- The empty set of arrows is always a weak cut. -/
theorem isWeakCut_empty : IsWeakCut (∅ : Finset (Total V)) :=
  fun _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim
/-- Every cut is a weak cut. -/
theorem IsCut.isWeakCut {I : Finset (Total V)} (h : IsCut I) : IsWeakCut I :=
  fun w a haw haI b hbw hbI ↦ let ⟨_, _, hc⟩ := h w; (hc a ⟨haw, haI⟩).trans (hc b ⟨hbw, hbI⟩).symm
/-- Every cut is a strong cut. -/
theorem IsCut.isStrongCut {I : Finset (Total V)} (h : IsCut I) : IsStrongCut I :=
  fun w ↦ let ⟨a, ha, _⟩ := h w; ⟨a, ha⟩
/-- A subset is a cut iff it is simultaneously a weak cut and a strong cut. -/
theorem isCut_iff_isWeakCut_and_isStrongCut (I : Finset (Total V)) :
    IsCut I ↔ IsWeakCut I ∧ IsStrongCut I :=
  ⟨fun h ↦ ⟨h.isWeakCut, h.isStrongCut⟩, fun ⟨hw, hs⟩ w ↦
    let ⟨a, haw, haI⟩ := hs w; ⟨a, ⟨haw, haI⟩, fun b ⟨hbw, hbI⟩ ↦ hw w b hbw hbI a haw haI⟩⟩
/-- Any subset of a weak cut is again a weak cut. -/
theorem IsWeakCut.subset {I J : Finset (Total V)} (hJ : IsWeakCut J) (hIJ : I ⊆ J) :
    IsWeakCut I :=
  fun w a haw haI b hbw hbI ↦ hJ w a haw (hIJ haI) b hbw (hIJ hbI)

/-- Every finite quiver admits at least one maximal weak cut. -/
theorem exists_isMaximalWeakCut [Finite V] [∀ a b : V, Finite (a ⟶ b)] :
    ∃ I : Finset (Total V), IsMaximalWeakCut I := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let S : Finset (Finset (Total V)) := Finset.univ.filter IsWeakCut
  obtain ⟨I, hIS, hmax⟩ := S.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isWeakCut_empty⟩⟩
  exact ⟨I, (Finset.mem_filter.mp hIS).2, fun J hJ hIJ ↦ (Finset.eq_of_subset_of_card_le hIJ
    (hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩))).symm⟩

/-- On a maximal weak cut $I$, every arrow $a \notin I$ lies in a simple cycle $w$ meeting $I$
in a unique arrow. -/
theorem exists_simpleCycle_mem_of_isMaximalWeakCut {I : Finset (Total V)}
    (hmax : IsMaximalWeakCut I) {a : Total V} (ha : a ∉ I) :
    ∃ w : SimpleCycle V, a ∈ w.arrows ∧ ∃! b : Total V, b ∈ w.arrows ∧ b ∈ I := by
  classical
  have hnot : ¬ IsWeakCut (insert a I) := fun hweak ↦
    ha (hmax.2 (insert a I) hweak (Finset.subset_insert a I) ▸ Finset.mem_insert_self a I)
  rw [isWeakCut_iff] at hnot; push Not at hnot; obtain ⟨w, hw⟩ := hnot
  have hwI : (w.arrows ∩ I).card ≤ 1 := (isWeakCut_iff I).mp hmax.1 w
  have ha_mem : a ∈ w.arrows := by
    by_contra hanot
    have hinter : w.arrows ∩ insert a I = w.arrows ∩ I := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hxw, hx⟩ ↦ ⟨hxw, hx.resolve_left fun h ↦ hanot (h ▸ hxw)⟩,
        fun ⟨hxw, hxI⟩ ↦ ⟨hxw, Or.inr hxI⟩⟩
    rw [hinter] at hw; omega
  have hinter : w.arrows ∩ insert a I = insert a (w.arrows ∩ I) := Finset.ext fun x ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert]; aesop
  rw [hinter, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_inter.mp h).2)] at hw
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : (w.arrows ∩ I).card = 1)
  exact ⟨w, ha_mem, b, Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b),
    fun c hc ↦ Finset.mem_singleton.mp (hb ▸ Finset.mem_inter.mpr hc)⟩

end ChargesAndCuts

/-! ### 2. Path Currents and Lemma A.5 (Appendix A.3) -/

section PathCurrents

variable {V : Type u} [Quiver.{v} V]

/-- The arrow-multiplicity current associated to any directed path `p : Path x y`, sending each
bundled arrow `e : Total V` to the number of times `p` traverses `e`. -/
noncomputable def pathCurrent {x y : V} (p : Path x y) : Total V → ℝ :=
  let _ := Classical.decEq V
  let _ := fun a b : V ↦ Classical.decEq (a ⟶ b)
  fun e ↦ (p.toTotalList.count e : ℝ)

/-- Pointwise evaluation of `pathCurrent`. -/
theorem pathCurrent_apply [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {x y : V} (p : Path x y) (e : Total V) :
    pathCurrent p e = (p.toTotalList.count e : ℝ) := by
  dsimp only [pathCurrent]; congr 1
  simp only [List.count_eq_countP]; exact List.countP_congr fun _ _ ↦ by simp

/-- `pathCurrent` of `Path.nil` vanishes identically. -/
@[simp]
theorem pathCurrent_nil (x : V) : pathCurrent (Path.nil : Path x x) = 0 := by
  classical
  ext e; simp [pathCurrent_apply]

/-- `pathCurrent` of a single-arrow path `e.toPath` is `Pi.single ⟨x, y, e⟩ 1`. -/
@[simp]
theorem pathCurrent_toPath [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {x y : V} (e : x ⟶ y) :
    pathCurrent e.toPath = Pi.single (⟨x, y, e⟩ : Total V) (1 : ℝ) := by
  ext a; rw [pathCurrent_apply, Path.toTotalList_toPath, Pi.single_apply, List.count_singleton]
  by_cases h : a = ⟨x, y, e⟩
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `pathCurrent` is additive under path concatenation. -/
@[simp]
theorem pathCurrent_comp {x y z : V} (p : Path x y) (q : Path y z) :
    pathCurrent (p.comp q) = pathCurrent p + pathCurrent q := by
  classical
  ext a; simp [pathCurrent_apply, Path.toTotalList_comp, List.count_append]

/-- Every entry of `pathCurrent p` is non-negative. -/
theorem pathCurrent_nonneg {x y : V} (p : Path x y) (a : Total V) : 0 ≤ pathCurrent p a := by
  classical
  rw [pathCurrent_apply]; exact Nat.cast_nonneg _

/-- On a vertex-simple cycle `c : Path x x` representing `w : SimpleCycle V`,
`pathCurrent c = cycleCurrent V w`. -/
theorem pathCurrent_eq_cycleCurrent {x : V} {c : Path x x} (hc : c.IsCycle)
    {w : SimpleCycle V} (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ c.toTotalList) :
    pathCurrent c = cycleCurrent V w := by
  classical
  have hnodup : c.toTotalList.Nodup := nodup_toTotalList_of_isCycle hc
  ext e; rw [pathCurrent_apply, cycleCurrent_apply]
  by_cases h : e ∈ c.toTotalList
  · simp [h, (hmem e).mpr h, List.Nodup.count hnodup]
  · simp [show e ∉ w.arrows from fun hm ↦ h ((hmem e).mp hm), List.count_eq_zero.mpr h]

/-- The boundary $\partial_1$ of `pathCurrent p` is $\delta_y - \delta_x$. -/
theorem boundaryMap₁_pathCurrent [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    [DecidableEq V] {x y : V} (p : Path x y) :
    boundaryMap₁ V (pathCurrent p) = Pi.single y (1 : ℝ) - Pi.single x 1 := by
  classical
  induction p with
  | nil => simp
  | @cons y' z q e ih =>
    change boundaryMap₁ V (pathCurrent (q.comp e.toPath)) = _
    rw [pathCurrent_comp, map_add, ih, pathCurrent_toPath, boundaryMap₁_single]; abel

/-- Every closed walk `p : Path x x` induces a conserved current `pathCurrent p`. -/
theorem isConservedCurrent_pathCurrent [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {x : V} (p : Path x x) :
    IsConservedCurrent (pathCurrent p) := by
  classical
  rw [isConservedCurrent_iff, boundaryMap₁_pathCurrent, sub_self]

private theorem exists_reversed_path_for_prefix {I : Finset (Total V)}
    (hmax : IsMaximalWeakCut I) {x y : V} (p : Path x y) (hpI : ∀ a ∈ p.toTotalList, a ∉ I) :
    ∃ (r : Path y x) (ws : List (SimpleCycle V)),
      (∀ w ∈ ws, cycleCharge (cutCharge I) w = 2) ∧
      pathCurrent p + pathCurrent r = (ws.map (cycleCurrent V)).sum := by
  classical
  induction p with
  | nil => exact ⟨Path.nil, [], fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
  | @cons y' z q e ih =>
    obtain ⟨r₀, ws₀, hchg₀, hcur₀⟩ := ih fun a ha ↦
      hpI a (by rw [Path.toTotalList_cons]; exact List.mem_append_left _ ha)
    obtain ⟨w_e, he_mem, b_e, hb_e, hb_uniq⟩ := exists_simpleCycle_mem_of_isMaximalWeakCut hmax
      (hpI ⟨y', z, e⟩ (by rw [Path.toTotalList_cons]; simp))
    obtain ⟨v_e, ⟨hcyc_e, hmem_e⟩, _⟩ := w_e.existsUnique_complPath he_mem
    have hcur_e : pathCurrent (e.toPath.comp v_e) = cycleCurrent V w_e :=
      pathCurrent_eq_cycleCurrent hcyc_e hmem_e
    have hchg_e : cycleCharge (cutCharge I) w_e = 2 := by
      rw [cycleCharge_cutCharge, Finset.card_eq_one.mpr ⟨b_e, Finset.ext fun c ↦ by
        simpa using ⟨fun hc ↦ hb_uniq c hc, fun h ↦ h ▸ hb_e⟩⟩]; simp
    refine ⟨v_e.comp r₀, w_e :: ws₀, fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hchg_e) (hchg₀ w), ?_⟩
    change pathCurrent (q.comp e.toPath) + _ = _
    rw [pathCurrent_comp, pathCurrent_comp, List.map_cons, List.sum_cons, ← hcur₀,
      ← hcur_e, pathCurrent_comp]; abel

end PathCurrents

section LemmaA5

variable {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]

/-- **Stronger domination step of Lemma A.5 (Appendix A.3)**: if $I$ is a maximal weak cut
and an arrow charge $R : Q_1 \to \mathbb{R}$ dominates $R_I$ on all simple cycles
($R \circ \partial_2(w) \ge R_I \circ \partial_2(w)$) and agrees with $R_I$ whenever
$R_I \circ \partial_2(w) = 2$, then $R \circ \partial_2 = R_I \circ \partial_2$ on all simple
cycles. -/
theorem cycleCharge_eq_cutCharge_of_ge {I : Finset (Total V)} (hmax : IsMaximalWeakCut I)
    {R : Total V → ℝ}
    (hge : ∀ w : SimpleCycle V, cycleCharge (cutCharge I) w ≤ cycleCharge R w)
    (heq2 : ∀ w : SimpleCycle V, cycleCharge (cutCharge I) w = 2 → cycleCharge R w = 2) :
    ∀ w : SimpleCycle V, cycleCharge R w = cycleCharge (cutCharge I) w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  intro w
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((isWeakCut_iff I).mp hmax.1 w) with h0 | h1
  · have hcut0 : cycleCharge (cutCharge I) w = 0 := by rw [cycleCharge_cutCharge, h0]; simp
    have hR0 : 0 ≤ cycleCharge R w := by linarith [hge w]
    rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
    have hcI : ∀ a ∈ c.toTotalList, a ∉ I := fun a ha haI ↦ by
      have := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(hmem a).mpr ha, haI⟩⟩; omega
    obtain ⟨wbar, ws, hchg_ws, hcur_eq⟩ := exists_reversed_path_for_prefix hmax c hcI
    obtain ⟨μ, hμ_nonneg, hμ_eq⟩ := exists_nonneg_cycle_decomposition
      (isConservedCurrent_pathCurrent wbar) (pathCurrent_nonneg wbar)
    have hpair_ge : (∑ a : Total V, cutCharge I a * pathCurrent wbar a) ≤
        ∑ a : Total V, R a * pathCurrent wbar a := by
      rw [← hμ_eq, sum_mul_boundaryMap₂, sum_mul_boundaryMap₂]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hge u) (hμ_nonneg u)
    have hsum_list : ∀ (f : Total V → ℝ) (l : List (SimpleCycle V)),
        (∑ a : Total V, f a * (l.map (cycleCurrent V)).sum a) =
          (l.map (cycleCharge f)).sum := fun f l ↦ by
      induction l with
      | nil => simp
      | cons u tl ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [← cycleCharge_eq_sum_mul_cycleCurrent, ih]
    have hpair_add : ∀ f : Total V → ℝ,
        cycleCharge f w + (∑ a : Total V, f a * pathCurrent wbar a) =
          (ws.map (cycleCharge f)).sum := fun f ↦ by
      rw [cycleCharge_eq_sum_mul_cycleCurrent, ← pathCurrent_eq_cycleCurrent hc hmem,
        ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun a _ ↦ (mul_add (f a) _ _).symm]
      exact (Finset.sum_congr rfl fun a _ ↦ by rfl).trans (by
        change (∑ a : Total V, f a * (pathCurrent c + pathCurrent wbar) a) = _
        rw [hcur_eq, hsum_list])
    have hR_sum := hpair_add R; have hI_sum := hpair_add (cutCharge I)
    have hws_eq : (ws.map (cycleCharge R)).sum = (ws.map (cycleCharge (cutCharge I))).sum := by
      congr 1; exact List.map_congr_left fun u hu ↦ by rw [heq2 u (hchg_ws u hu), hchg_ws u hu]
    rw [hcut0] at hI_sum ⊢; linarith
  · have hcut2 : cycleCharge (cutCharge I) w = 2 := by rw [cycleCharge_cutCharge, h1]; simp
    rw [hcut2, heq2 w hcut2]

/-- **Lemma A.5 (Appendix A.3, `(ii) ⇒ (iii)`)**: If a finite quiver admits an R-charge,
then every maximal weak cut is a cut. -/
theorem isCut_of_isMaximalWeakCut_of_exists_isRCharge
    (hR : ∃ R : Total V → ℝ, IsRCharge R) {I : Finset (Total V)} (hmax : IsMaximalWeakCut I) :
    IsCut I := by
  obtain ⟨R, hR⟩ := hR; rw [isCut_iff_isRCharge_cutCharge, isRCharge_iff]; intro w
  have heq := cycleCharge_eq_cutCharge_of_ge hmax
    (fun u ↦ by rw [hR u]; exact (isWeakCut_iff_cycleCharge_le_two I).mp hmax.1 u)
    (fun u _ ↦ hR u) w
  linarith [hR w]

/-- **Lemma A.5 (Appendix A.3)**: For any finite quiver $Q$, the following are equivalent:
1. $Q$ admits a cut.
2. $Q$ admits an R-charge.
3. Every maximal weak cut of $Q$ is a cut. -/
theorem exists_isCut_tfae :
    [ ∃ I : Finset (Total V), IsCut I,
      ∃ R : Total V → ℝ, IsRCharge R,
      ∀ I : Finset (Total V), IsMaximalWeakCut I → IsCut I ].TFAE := by
  tfae_have 1 → 2 := fun ⟨I, hI⟩ ↦ ⟨cutCharge I, (isCut_iff_isRCharge_cutCharge I).mp hI⟩
  tfae_have 2 → 3 := fun hR _ hmax ↦ isCut_of_isMaximalWeakCut_of_exists_isRCharge hR hmax
  tfae_have 3 → 1 := fun h ↦ let ⟨I, hmax⟩ := exists_isMaximalWeakCut (V := V); ⟨I, h I hmax⟩
  tfae_finish

/-- Equivalence of admitting a cut and admitting an R-charge (Lemma A.5). -/
theorem exists_isCut_iff_exists_isRCharge :
    (∃ I : Finset (Total V), IsCut I) ↔ (∃ R : Total V → ℝ, IsRCharge R) :=
  exists_isCut_tfae.out 1 2

/-- Equivalence of admitting a cut and every maximal weak cut being a cut (Lemma A.5). -/
theorem exists_isCut_iff_forall_isMaximalWeakCut_isCut :
    (∃ I : Finset (Total V), IsCut I) ↔
      (∀ I : Finset (Total V), IsMaximalWeakCut I → IsCut I) :=
  exists_isCut_tfae.out 1 3

end LemmaA5

/-! ### 3. The Pentagram (Figure 4) and Hexagram (Figure 5) Quivers -/

section PentagramAndHexagram

private theorem simpleCycle_right_injOn {V : Type u} [Quiver.{v} V] (w : SimpleCycle V) :
    Set.InjOn Total.right (w.arrows : Set (Total V)) := by
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  have hmap_r : ∀ {x y : V} (q : Path x y), q.toTotalList.map Total.right = q.vertices.tail := by
    intro x y q; induction q with
    | nil => simp [Path.toTotalList_nil, Path.vertices_nil]
    | @cons y' z q' e ih =>
      rw [Path.toTotalList_cons, List.map_append, List.map_singleton, ih, Path.vertices_cons,
        List.concat_eq_append, List.tail_append_of_ne_nil q'.vertices_ne_nil]
  have hnodup_r : (c.toTotalList.map Total.right).Nodup := by
    rw [hmap_r]
    have hperm : List.Perm c.vertices.tail c.vertices.dropLast := by
      cases hc_v : c.vertices with
      | nil => exact (c.vertices_ne_nil hc_v).elim
      | cons hd tl =>
        have hhd : hd = v := Option.some.inj (by simpa [hc_v] using c.vertices_head?)
        have hlast : (hd :: tl).getLast (List.cons_ne_nil _ _) = v := by
          have := c.vertices_getLast; simp only [hc_v] at this; exact this
        cases tl with
        | nil =>
          have hvl := Path.vertices_length c; rw [hc_v] at hvl
          simp only [List.length_singleton] at hvl; have := hc.1; omega
        | cons a tl' =>
          have hdrop := List.dropLast_append_getLast (List.cons_ne_nil a tl')
          have htl_last : (a :: tl').getLast (List.cons_ne_nil _ _) = v := by simpa using hlast
          simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil a tl')]
          conv_lhs => rw [← hdrop, htl_last, ← hhd]
          exact List.perm_append_singleton hd (a :: tl').dropLast
    exact hperm.nodup_iff.mpr hc.2
  intro e₁ he₁ e₂ he₂ hr
  have hnd : ∀ {l : List (Total V)}, (l.map Total.right).Nodup →
      ∀ {x y : Total V}, x ∈ l → y ∈ l → x.right = y.right → x = y := by
    intro l hn x y hx hy hf; induction l with
    | nil => cases hx
    | cons a tl ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact (hn.1 (hf ▸ List.mem_map_of_mem hy')).elim
      · exact (hn.1 (hf.symm ▸ List.mem_map_of_mem hx')).elim
      · exact ih hn.2 hx' hy'
  exact hnd hnodup_r ((hmem e₁).mp he₁) ((hmem e₂).mp he₂) hr

private theorem isWeakCut_pair_same_right {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {a₁ a₂ : Total V} (hr : a₁.right = a₂.right) :
    IsWeakCut ({a₁, a₂} : Finset (Total V)) := by
  intro w x hxw hxI y hyw hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI hyI
  rcases hxI with rfl | rfl <;> rcases hyI with rfl | rfl
  · rfl
  · exact simpleCycle_right_injOn w hxw hyw hr
  · exact simpleCycle_right_injOn w hxw hyw hr.symm
  · rfl

/-! #### 3.1. The Pentagram Quiver -/

/-- Vertex type of the pentagram quiver (Figure 4), indexed by `Fin 5` in cyclic order
along the outer pentagon. -/
structure PentagramVertex where
  /-- Cyclic vertex index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

/-- Finiteness of `PentagramVertex`. -/
scoped instance instFintypePentagramVertex : Fintype PentagramVertex :=
  Fintype.ofEquiv (Fin 5) ⟨PentagramVertex.mk, PentagramVertex.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Arrows of the pentagram quiver (Figure 4): five outer pentagon arrows `i ⟶ i + 1`
and five inner star arrows `i ⟶ i + 2` in `Fin 5`. -/
scoped instance instQuiverPentagramVertex : Quiver.{0} PentagramVertex where
  Hom u v := PLift (v.val = u.val + 1 ∨ v.val = u.val + 2)

/-- Decidable equality on arrows of `PentagramVertex`. -/
scoped instance instDecidableEqPentagramHom (u v : PentagramVertex) : DecidableEq (u ⟶ v) :=
  fun a b ↦ isTrue (by cases a; cases b; rfl)

/-- Finiteness of each hom-type of `PentagramVertex`. -/
scoped instance instFintypePentagramHom (u v : PentagramVertex) : Fintype (u ⟶ v) :=
  if h : v.val = u.val + 1 ∨ v.val = u.val + 2 then ⟨{PLift.up h}, fun ⟨_⟩ ↦ by simp⟩
  else ⟨∅, fun x ↦ (h x.down).elim⟩

/-- The outer pentagon arrow `i ⟶ i + 1` of the pentagram quiver. -/
def pentagramOuterHom (i : Fin 5) : PentagramVertex.mk i ⟶ PentagramVertex.mk (i + 1) :=
  PLift.up (Or.inl rfl)

/-- The inner pentagram arrow `i ⟶ i + 2` of the pentagram quiver. -/
def pentagramInnerHom (i : Fin 5) : PentagramVertex.mk i ⟶ PentagramVertex.mk (i + 2) :=
  PLift.up (Or.inr rfl)

/-- The bundled outer pentagon arrow `i ⟶ i + 1` in `Total PentagramVertex`. -/
def pentagramOuterArrow (i : Fin 5) : Total PentagramVertex := ⟨⟨i⟩, ⟨i + 1⟩, pentagramOuterHom i⟩

/-- The bundled inner star arrow `i ⟶ i + 2` in `Total PentagramVertex`. -/
def pentagramInnerArrow (i : Fin 5) : Total PentagramVertex := ⟨⟨i⟩, ⟨i + 2⟩, pentagramInnerHom i⟩

private theorem pentagram_arrow_eq {u v : Fin 5} (h : v = u + 1 ∨ v = u + 2) :
    (⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ : Total PentagramVertex) = pentagramOuterArrow u ∨
      (⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ : Total PentagramVertex) = pentagramInnerArrow u := by
  rcases h with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]

private theorem pentagram_total_ext {a b : Total PentagramVertex}
    (hl : a.left = b.left) (hr : a.right = b.right) : a = b := by
  rcases a with ⟨u₁, v₁, ⟨h₁⟩⟩; rcases b with ⟨u₂, v₂, ⟨h₂⟩⟩; cases hl; cases hr; rfl

private theorem isSimpleCycle_five {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {a b c d e : V} (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d)
    (f₄ : d ⟶ e) (f₅ : e ⟶ a) (hnd : [a, b, c, d, e].Nodup) :
    IsSimpleCycleArrowSet V {⟨a, b, f₁⟩, ⟨b, c, f₂⟩, ⟨c, d, f₃⟩, ⟨d, e, f₄⟩, ⟨e, a, f₅⟩} := by
  let p : Path a a := (((f₁.toPath.cons f₂).cons f₃).cons f₄).cons f₅
  refine ⟨a, p, ⟨by simp [p], by
    rw [← map_left_toTotalList]
    simpa [p, Path.toTotalList_cons, Path.toTotalList_toPath] using hnd⟩, fun x ↦ ?_⟩
  simp only [p, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
    List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem isSimpleCycle_three {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {a b c : V} (e₁ : a ⟶ b) (e₂ : b ⟶ c) (e₃ : c ⟶ a)
    (hnd : [a, b, c].Nodup) :
    IsSimpleCycleArrowSet V {⟨a, b, e₁⟩, ⟨b, c, e₂⟩, ⟨c, a, e₃⟩} := by
  let p : Path a a := (e₁.toPath.cons e₂).cons e₃
  refine ⟨a, p, ⟨by simp [p], by
    rw [← map_left_toTotalList]
    simpa [p, Path.toTotalList_cons, Path.toTotalList_toPath] using hnd⟩, fun x ↦ ?_⟩
  simp only [p, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
    List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The 4-cycle $C_i : i \to i+1 \to i+3 \to i+4 \to i$ of the pentagram quiver
(Section 2.3, Figure 4). -/
def pentagramFourCycle (i : Fin 5) : SimpleCycle PentagramVertex where
  arrows := {pentagramOuterArrow i, pentagramInnerArrow (i + 1),
    pentagramOuterArrow (i + 3), pentagramOuterArrow (i + 4)}
  isSimpleCycle := by
    have h1 : i + 3 = i + 1 + 2 := by fin_cases i <;> decide
    have h2 : i + 4 = i + 3 + 1 := by fin_cases i <;> decide
    have h3 : i = i + 4 + 1 := by fin_cases i <;> decide
    let p : Path (PentagramVertex.mk i) (PentagramVertex.mk i) :=
      (((pentagramOuterHom i).toPath.cons (PLift.up (Or.inr h1))).cons
        (PLift.up (Or.inl h2))).cons (PLift.up (Or.inl h3))
    refine ⟨⟨i⟩, p, ⟨by simp [p], by
      rw [← map_left_toTotalList]
      have : p.toTotalList.map Total.left = [⟨i⟩, ⟨i + 1⟩, ⟨i + 3⟩, ⟨i + 4⟩] := by
        simp [p, Path.toTotalList_cons, Path.toTotalList_toPath]
      rw [this]; fin_cases i <;> decide⟩, fun e ↦ ?_⟩
    have he1 : (⟨⟨i + 1⟩, ⟨i + 3⟩, PLift.up (Or.inr h1)⟩ : Total PentagramVertex) =
        pentagramInnerArrow (i + 1) := pentagram_total_ext rfl (congrArg PentagramVertex.mk h1)
    have he2 : (⟨⟨i + 3⟩, ⟨i + 4⟩, PLift.up (Or.inl h2)⟩ : Total PentagramVertex) =
        pentagramOuterArrow (i + 3) := pentagram_total_ext rfl (congrArg PentagramVertex.mk h2)
    have he3 : (⟨⟨i + 4⟩, ⟨i⟩, PLift.up (Or.inl h3)⟩ : Total PentagramVertex) =
        pentagramOuterArrow (i + 4) := pentagram_total_ext rfl (congrArg PentagramVertex.mk h3)
    simp only [p, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
      List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, he1, he2, he3]
    change _ ↔ (((e = pentagramOuterArrow i ∨ e = pentagramInnerArrow (i + 1)) ∨
      e = pentagramOuterArrow (i + 3)) ∨ e = pentagramOuterArrow (i + 4)); tauto

/-- The outer 5-cycle $0 \to 1 \to 2 \to 3 \to 4 \to 0$ of the pentagram quiver. -/
def pentagramOuterCycle : SimpleCycle PentagramVertex where
  arrows := {pentagramOuterArrow 0, pentagramOuterArrow 1, pentagramOuterArrow 2,
    pentagramOuterArrow 3, pentagramOuterArrow 4}
  isSimpleCycle := by
    exact isSimpleCycle_five (pentagramOuterHom 0) (pentagramOuterHom 1) (pentagramOuterHom 2)
      (pentagramOuterHom 3) (pentagramOuterHom 4) (by decide)

/-- The inner 5-cycle $0 \to 2 \to 4 \to 1 \to 3 \to 0$ of the pentagram quiver. -/
def pentagramInnerCycle : SimpleCycle PentagramVertex where
  arrows := {pentagramInnerArrow 0, pentagramInnerArrow 2, pentagramInnerArrow 4,
    pentagramInnerArrow 1, pentagramInnerArrow 3}
  isSimpleCycle := by
    exact isSimpleCycle_five (pentagramInnerHom 0) (pentagramInnerHom 2) (pentagramInnerHom 4)
      (pentagramInnerHom 1) (pentagramInnerHom 3) (by decide)

/-- **Cycle relation of Figure 4**: the sum of the five circularly permuted
4-cycles equals three times the outer 5-cycle plus the inner 5-cycle. -/
theorem pentagram_cycle_relation (R : Total PentagramVertex → ℝ) :
    (∑ i : Fin 5, cycleCharge R (pentagramFourCycle i)) =
      3 * cycleCharge R pentagramOuterCycle + cycleCharge R pentagramInnerCycle := by
  rw [Fin.sum_univ_five]
  simp only [cycleCharge_def, pentagramFourCycle, pentagramOuterCycle, pentagramInnerCycle]
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton, Fin.reduceAdd, Fin.isValue]; ring

/-- The pentagram quiver admits no R-charge (Section 2.3, Figure 4). -/
theorem not_exists_isRCharge_pentagram : ¬ ∃ R : Total PentagramVertex → ℝ, IsRCharge R := by
  rintro ⟨R, hR⟩; have hrel := pentagram_cycle_relation R; rw [isRCharge_iff] at hR
  simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrel
  norm_num at hrel

/-- The pentagram quiver admits no cut (Section 2.3, Figure 4). -/
theorem not_exists_isCut_pentagram : ¬ ∃ I : Finset (Total PentagramVertex), IsCut I := by
  rw [exists_isCut_iff_exists_isRCharge]; exact not_exists_isRCharge_pentagram

/-- An explicit 2-arrow maximal weak cut `{4 ⟶ 0, 3 ⟶ 0}` on the pentagram quiver, matching the
left red dashed diagram in Figure 4. -/
def pentagramMaximalWeakCut : Finset (Total PentagramVertex) :=
  {pentagramOuterArrow 4, pentagramInnerArrow 3}

/-- `pentagramMaximalWeakCut` is a maximal weak cut of the pentagram quiver (Figure 4). -/
theorem isMaximalWeakCut_pentagramMaximalWeakCut : IsMaximalWeakCut pentagramMaximalWeakCut := by
  refine ⟨isWeakCut_pair_same_right (by decide), fun J hJ hsub ↦ ?_⟩
  refine Finset.Subset.antisymm (fun a haJ ↦ ?_) hsub; by_contra haI
  rcases a with ⟨⟨u⟩, ⟨v⟩, ⟨h⟩⟩; rcases pentagram_arrow_eq h with heq | heq
  · have hm : pentagramOuterArrow u ∈ pentagramOuterCycle.arrows := by
      dsimp [pentagramOuterCycle]; fin_cases u <;> simp
    have hsame := hJ pentagramOuterCycle _ hm (heq ▸ haJ) _
      (by simp [pentagramOuterCycle]) (hsub (Finset.mem_insert_self _ _))
    exact haI (heq.symm ▸ hsame.symm ▸ Finset.mem_insert_self _ _)
  · have hm : pentagramInnerArrow u ∈ pentagramInnerCycle.arrows := by
      dsimp [pentagramInnerCycle]; fin_cases u <;> simp
    have hsame := hJ pentagramInnerCycle _ hm (heq ▸ haJ) _
      (by simp [pentagramInnerCycle])
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact haI (heq.symm ▸ hsame.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-! #### 3.2. The Hexagram Quiver -/

/-- Vertex type of the hexagram quiver (Figure 5), indexed by `Fin 6` in cyclic order
along the outer hexagon. -/
structure HexagramVertex where
  /-- Cyclic vertex index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

/-- Finiteness of `HexagramVertex`. -/
scoped instance instFintypeHexagramVertex : Fintype HexagramVertex :=
  Fintype.ofEquiv (Fin 6) ⟨HexagramVertex.mk, HexagramVertex.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Arrows of the hexagram quiver (Figure 5): six outer hexagon arrows `i ⟶ i + 1` and
three inner reversed-triangle arrows `2 ⟶ 0`, `0 ⟶ 4`, `4 ⟶ 2`. -/
scoped instance instQuiverHexagramVertex : Quiver.{0} HexagramVertex where
  Hom u v :=
    PLift (v.val = u.val + 1 ∨ (u.val = 2 ∧ v.val = 0) ∨
      (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 2))

/-- Decidable equality on arrows of `HexagramVertex`. -/
scoped instance instDecidableEqHexagramHom (u v : HexagramVertex) : DecidableEq (u ⟶ v) :=
  fun a b ↦ isTrue (by cases a; cases b; rfl)

/-- Finiteness of each hom-type of `HexagramVertex`. -/
scoped instance instFintypeHexagramHom (u v : HexagramVertex) : Fintype (u ⟶ v) :=
  if h : v.val = u.val + 1 ∨ (u.val = 2 ∧ v.val = 0) ∨
      (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 2) then ⟨{PLift.up h}, fun ⟨_⟩ ↦ by simp⟩
  else ⟨∅, fun x ↦ (h x.down).elim⟩

/-- Outer hexagon arrow `i ⟶ i + 1` of the hexagram quiver. -/
def hexagramOuterHom (i : Fin 6) : HexagramVertex.mk i ⟶ HexagramVertex.mk (i + 1) :=
  PLift.up (Or.inl rfl)

/-- Inner chord `2 ⟶ 0` of the hexagram quiver. -/
def hexagramChord20Hom : HexagramVertex.mk 2 ⟶ HexagramVertex.mk 0 :=
  PLift.up (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Inner chord `0 ⟶ 4` of the hexagram quiver. -/
def hexagramChord04Hom : HexagramVertex.mk 0 ⟶ HexagramVertex.mk 4 :=
  PLift.up (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Inner chord `4 ⟶ 2` of the hexagram quiver. -/
def hexagramChord42Hom : HexagramVertex.mk 4 ⟶ HexagramVertex.mk 2 :=
  PLift.up (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Bundled outer hexagon arrow `i ⟶ i + 1` in `Total HexagramVertex`. -/
def hexagramOuterArrow (i : Fin 6) : Total HexagramVertex := ⟨⟨i⟩, ⟨i + 1⟩, hexagramOuterHom i⟩

/-- Bundled inner chord `2 ⟶ 0` in `Total HexagramVertex`. -/
def hexagramChord20Arrow : Total HexagramVertex := ⟨⟨2⟩, ⟨0⟩, hexagramChord20Hom⟩

/-- Bundled inner chord `0 ⟶ 4` in `Total HexagramVertex`. -/
def hexagramChord04Arrow : Total HexagramVertex := ⟨⟨0⟩, ⟨4⟩, hexagramChord04Hom⟩

/-- Bundled inner chord `4 ⟶ 2` in `Total HexagramVertex`. -/
def hexagramChord42Arrow : Total HexagramVertex := ⟨⟨4⟩, ⟨2⟩, hexagramChord42Hom⟩

private theorem hexagram_arrow_eq {u v : Fin 6}
    (h : v = u + 1 ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 2)) :
    (⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ : Total HexagramVertex) = hexagramOuterArrow u ∨
      ⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ = hexagramChord20Arrow ∨
      ⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ = hexagramChord04Arrow ∨
      ⟨⟨u⟩, ⟨v⟩, PLift.up h⟩ = hexagramChord42Arrow := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl))]

/-- The 3-cycle $0 \to 1 \to 2 \to 0$ of the hexagram quiver (Figure 5). -/
def hexagramTri0 : SimpleCycle HexagramVertex where
  arrows := {hexagramOuterArrow 0, hexagramOuterArrow 1, hexagramChord20Arrow}
  isSimpleCycle := by
    exact isSimpleCycle_three (hexagramOuterHom 0) (hexagramOuterHom 1) hexagramChord20Hom
      (by decide)

/-- The 3-cycle $2 \to 3 \to 4 \to 2$ of the hexagram quiver (Figure 5). -/
def hexagramTri1 : SimpleCycle HexagramVertex where
  arrows := {hexagramOuterArrow 2, hexagramOuterArrow 3, hexagramChord42Arrow}
  isSimpleCycle := by
    exact isSimpleCycle_three (hexagramOuterHom 2) (hexagramOuterHom 3) hexagramChord42Hom
      (by decide)

/-- The 3-cycle $4 \to 5 \to 0 \to 4$ of the hexagram quiver (Figure 5). -/
def hexagramTri2 : SimpleCycle HexagramVertex where
  arrows := {hexagramOuterArrow 4, hexagramOuterArrow 5, hexagramChord04Arrow}
  isSimpleCycle := by
    exact isSimpleCycle_three (hexagramOuterHom 4) (hexagramOuterHom 5) hexagramChord04Hom
      (by decide)

/-- The outer 6-cycle $0 \to 1 \to 2 \to 3 \to 4 \to 5 \to 0$ of the hexagram quiver. -/
def hexagramOuterCycle : SimpleCycle HexagramVertex where
  arrows := {hexagramOuterArrow 0, hexagramOuterArrow 1, hexagramOuterArrow 2,
    hexagramOuterArrow 3, hexagramOuterArrow 4, hexagramOuterArrow 5}
  isSimpleCycle := by
    let p : Path (HexagramVertex.mk 0) (HexagramVertex.mk 0) :=
      (((((hexagramOuterHom 0).toPath.cons (hexagramOuterHom 1)).cons (hexagramOuterHom 2)).cons
        (hexagramOuterHom 3)).cons (hexagramOuterHom 4)).cons (hexagramOuterHom 5)
    refine ⟨⟨0⟩, p, ⟨by simp [p], by
      rw [← map_left_toTotalList]
      have : p.toTotalList.map Total.left = [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] := by
        simp [p, Path.toTotalList_cons, Path.toTotalList_toPath]
      rw [this]; decide⟩, fun e ↦ ?_⟩
    simp only [p, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
      List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    change _ ↔ (((((e = hexagramOuterArrow 0 ∨ e = hexagramOuterArrow 1) ∨
      e = hexagramOuterArrow 2) ∨ e = hexagramOuterArrow 3) ∨ e = hexagramOuterArrow 4) ∨
      e = hexagramOuterArrow 5); tauto

/-- The inner 3-cycle $0 \to 4 \to 2 \to 0$ of the hexagram quiver. -/
def hexagramInnerCycle : SimpleCycle HexagramVertex where
  arrows := {hexagramChord04Arrow, hexagramChord42Arrow, hexagramChord20Arrow}
  isSimpleCycle := by
    exact isSimpleCycle_three hexagramChord04Hom hexagramChord42Hom hexagramChord20Hom (by decide)

/-- **Cycle relation of Figure 5**: the sum of the three peripheral 3-cycles
equals the outer 6-cycle plus the inner 3-cycle. -/
theorem hexagram_cycle_relation (R : Total HexagramVertex → ℝ) :
    cycleCharge R hexagramTri0 + cycleCharge R hexagramTri1 + cycleCharge R hexagramTri2 =
      cycleCharge R hexagramOuterCycle + cycleCharge R hexagramInnerCycle := by
  simp only [cycleCharge_def, hexagramTri0, hexagramTri1, hexagramTri2, hexagramOuterCycle,
    hexagramInnerCycle]
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]; ring

/-- The hexagram quiver admits no R-charge (Section 2.3, Figure 5). -/
theorem not_exists_isRCharge_hexagram : ¬ ∃ R : Total HexagramVertex → ℝ, IsRCharge R := by
  rintro ⟨R, hR⟩; have hrel := hexagram_cycle_relation R
  rw [isRCharge_iff] at hR; simp only [hR] at hrel; norm_num at hrel

/-- The hexagram quiver admits no cut (Section 2.3, Figure 5). -/
theorem not_exists_isCut_hexagram : ¬ ∃ I : Finset (Total HexagramVertex), IsCut I := by
  rw [exists_isCut_iff_exists_isRCharge]; exact not_exists_isRCharge_hexagram

/-- An explicit 2-arrow maximal weak cut `{5 ⟶ 0, 2 ⟶ 0}` on the hexagram quiver, matching the
rightmost red dashed diagram in Figure 5. -/
def hexagramMaximalWeakCut : Finset (Total HexagramVertex) :=
  {hexagramOuterArrow 5, hexagramChord20Arrow}

/-- `hexagramMaximalWeakCut` is a maximal weak cut of the hexagram quiver (Figure 5). -/
theorem isMaximalWeakCut_hexagramMaximalWeakCut : IsMaximalWeakCut hexagramMaximalWeakCut := by
  refine ⟨isWeakCut_pair_same_right (by decide), fun J hJ hsub ↦ ?_⟩
  refine Finset.Subset.antisymm (fun a haJ ↦ ?_) hsub; by_contra haI
  rcases a with ⟨⟨u⟩, ⟨v⟩, ⟨h⟩⟩; rcases hexagram_arrow_eq h with heq | heq | heq | heq
  · have hsame := hJ hexagramOuterCycle _ (by dsimp [hexagramOuterCycle]; fin_cases u <;> simp)
      (heq ▸ haJ) _ (by simp [hexagramOuterCycle]) (hsub (Finset.mem_insert_self _ _))
    exact haI (heq.symm ▸ hsame.symm ▸ Finset.mem_insert_self _ _)
  · exact haI (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact (by decide : hexagramChord04Arrow ≠ hexagramChord20Arrow)
      (hJ hexagramInnerCycle _ (by simp [hexagramInnerCycle]) (heq ▸ haJ)
        _ (by simp [hexagramInnerCycle])
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  · exact (by decide : hexagramChord42Arrow ≠ hexagramChord20Arrow)
      (hJ hexagramInnerCycle _ (by simp [hexagramInnerCycle]) (heq ▸ haJ)
        _ (by simp [hexagramInnerCycle])
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

end PentagramAndHexagram

/-! ### 4. Hamiltonian Cycles and Lemma A.6 (Appendix A.3) -/

section HamiltonianCuts

variable {V : Type u} [Quiver.{v} V]

/-- A simple oriented cycle $w_0 \in Q_2$ is *Hamiltonian* if every vertex of `V` is the source
vertex of an arrow in `w₀.arrows`. -/
@[expose] def IsHamiltonianCycle (w₀ : SimpleCycle V) : Prop :=
  ∀ v : V, ∃ a ∈ w₀.arrows, a.left = v

/-- Definitional unfolding of `IsHamiltonianCycle`. -/
theorem isHamiltonianCycle_def (w₀ : SimpleCycle V) :
    IsHamiltonianCycle w₀ = ∀ v : V, ∃ a ∈ w₀.arrows, a.left = v := rfl

/-- `w₀` is Hamiltonian iff every vertex occurs as `a.left` for some `a ∈ w₀.arrows`. -/
@[grind =]
theorem isHamiltonianCycle_iff (w₀ : SimpleCycle V) :
    IsHamiltonianCycle w₀ ↔ ∀ v : V, ∃ a ∈ w₀.arrows, a.left = v := Iff.rfl

/-- A simple cycle `w₀` on a finite quiver is Hamiltonian iff `w₀.arrows.card = Fintype.card V`. -/
theorem isHamiltonianCycle_iff_card_eq [Fintype V] (w₀ : SimpleCycle V) :
    IsHamiltonianCycle w₀ ↔ w₀.arrows.card = Fintype.card V := by
  classical
  have himg_card := Finset.card_image_of_injOn w₀.left_injOn
  refine ⟨fun hH ↦ ?_, fun hcard v ↦ Finset.mem_image.mp
    ((Finset.eq_univ_of_card _ (by rw [himg_card, hcard])) ▸ Finset.mem_univ v)⟩
  rw [← himg_card, show w₀.arrows.image Total.left = Finset.univ from Finset.ext fun v ↦ by
    simpa using hH v, Finset.card_univ]

/-- A vertex bijection `idx : V ≃ Fin (Fintype.card V)` is a *cyclic parameterization* of `w₀` if
`w₀` visits the vertices in the cyclic order `0 → 1 → ⋯ → (n - 1) → 0` under `idx`. -/
@[expose] def IsHamiltonianOrdering [Fintype V] (w₀ : SimpleCycle V)
    (idx : V ≃ Fin (Fintype.card V)) : Prop :=
  IsHamiltonianCycle w₀ ∧
    ∀ a ∈ w₀.arrows, (idx a.right).val = ((idx a.left).val + 1) % Fintype.card V

/-- Definitional unfolding of `IsHamiltonianOrdering`. -/
theorem isHamiltonianOrdering_def [Fintype V] (w₀ : SimpleCycle V)
    (idx : V ≃ Fin (Fintype.card V)) :
    IsHamiltonianOrdering w₀ idx =
      (IsHamiltonianCycle w₀ ∧
        ∀ a ∈ w₀.arrows, (idx a.right).val = ((idx a.left).val + 1) % Fintype.card V) := rfl

/-- `idx` is a cyclic parameterization of `w₀` iff `w₀` is Hamiltonian and advances `idx` by
`+ 1 (mod n)` along every arrow of `w₀`. -/
@[grind =]
theorem isHamiltonianOrdering_iff [Fintype V] (w₀ : SimpleCycle V)
    (idx : V ≃ Fin (Fintype.card V)) :
    IsHamiltonianOrdering w₀ idx ↔
      IsHamiltonianCycle w₀ ∧
        ∀ a ∈ w₀.arrows, (idx a.right).val = ((idx a.left).val + 1) % Fintype.card V :=
  Iff.rfl

/-- The set of backward arrows `{a ∈ Q_1 | idx(t(a)) < idx(s(a))}` under `idx : V ≃ Fin n`. -/
noncomputable def backwardArrows [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {n : ℕ} (idx : V ≃ Fin n) : Finset (Total V) :=
  let _ := Classical.decEq V
  let _ := fun a b : V ↦ Classical.decEq (a ⟶ b)
  Finset.univ.filter fun a : Total V ↦ idx a.right < idx a.left

/-- Membership characterization of `backwardArrows`. -/
@[simp, grind =]
theorem mem_backwardArrows [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {n : ℕ} (idx : V ≃ Fin n) (a : Total V) :
    a ∈ backwardArrows idx ↔ idx a.right < idx a.left := by
  classical
  simp [backwardArrows]

/-- On a loopless quiver, `backwardArrows idx` is always a strong cut (Appendix A.3 remark,
line 1871): no cycle can strictly increase `idx` at every step. -/
theorem isStrongCut_backwardArrows [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) {n : ℕ} (idx : V ≃ Fin n) :
    IsStrongCut (backwardArrows idx) := by
  classical
  rw [isStrongCut_iff]; intro w; by_contra h0
  have hempty : w.arrows ∩ backwardArrows idx = ∅ := Finset.card_eq_zero.mp (by omega)
  have hlt : ∀ a ∈ w.arrows, idx a.left < idx a.right := fun a ha ↦ lt_of_le_of_ne
    (not_lt.mp ((mem_backwardArrows idx a).not.mp
      fun hb ↦ Finset.notMem_empty a (hempty ▸ Finset.mem_inter.mpr ⟨ha, hb⟩)))
    (fun h ↦ (hloop a.left).false ((idx.injective h) ▸ a.hom))
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  have hstep : ∀ {x y : V} (p : Path x y), 0 < p.length →
      (∀ a ∈ p.toTotalList, idx a.left < idx a.right) → idx x < idx y := by
    intro x y p hpos hall; induction p with
    | nil => simp at hpos
    | @cons y' z q e ih =>
      have he : idx y' < idx z := hall ⟨y', z, e⟩ (by simp)
      cases q with
      | nil => exact he
      | cons _ _ => exact lt_trans (ih (by simp) fun a ha ↦ hall a (by
          rw [Path.toTotalList_cons]; exact List.mem_append_left _ ha)) he
  exact lt_irrefl _ (hstep c hc.1 fun a ha ↦ hlt a ((hmem a).mpr ha))

private def pathCast {a b a' b' : V} (ha : a = a') (hb : b = b') (p : Path a b) : Path a' b' :=
  hb ▸ ha ▸ p

private theorem pathCast_toTotalList {a b a' b' : V} (ha : a = a') (hb : b = b') (p : Path a b) :
    (pathCast ha hb p).toTotalList = p.toTotalList := by subst ha; subst hb; rfl

private theorem sum_single_eq_cycleCurrent [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (w : SimpleCycle V) :
    (∑ a ∈ w.arrows, (Pi.single a (1 : ℝ) : Total V → ℝ)) = cycleCurrent V w := by
  ext e; rw [Finset.sum_apply, cycleCurrent_apply]
  by_cases he : e ∈ w.arrows
  · rw [Finset.sum_eq_single e (fun b _ hne ↦ by simp [Pi.single_eq_of_ne hne.symm])
      (fun h ↦ (h he).elim)]; simp [he]
  · simp only [he, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb ↦ by simp [Pi.single_eq_of_ne (fun h : e = b ↦ he (h ▸ hb))]

private theorem path_getElem_arrows {x y : V} (p : Path x y) :
    ∀ k (hk : k < p.length),
      (p.toTotalList[k]'(by rw [Path.length_toTotalList]; exact hk)).left =
        p.vertices[k]'(by rw [Path.vertices_length]; omega) ∧
      (p.toTotalList[k]'(by rw [Path.length_toTotalList]; exact hk)).right =
        p.vertices[k + 1]'(by rw [Path.vertices_length]; omega) := by
  induction p with
  | nil => intro k hk; simp at hk
  | @cons y' z q e ih =>
    intro k hk; rw [Path.length_cons] at hk
    by_cases hlt : k < q.length
    · have h1 := ih k hlt
      refine ⟨?_, ?_⟩ <;>
      · simp only [Path.toTotalList_cons, Path.vertices_cons, List.concat_eq_append]
        rw [List.getElem_append_left (by rw [Path.length_toTotalList]; exact hlt),
          List.getElem_append_left (by rw [Path.vertices_length]; omega)]
        first | exact h1.1 | exact h1.2
    · obtain rfl : k = q.length := by omega
      refine ⟨?_, ?_⟩
      · simp only [Path.toTotalList_cons, Path.vertices_cons, List.concat_eq_append]
        rw [List.getElem_append_right (by rw [Path.length_toTotalList]),
          List.getElem_append_left (by rw [Path.vertices_length]; omega)]
        simp only [show q.length - q.toTotalList.length = 0 by rw [Path.length_toTotalList]; omega,
          List.getElem_singleton]
        have hlast := q.vertices_getLast; rw [List.getLast_eq_getElem] at hlast
        simpa [show q.vertices.length - 1 = q.length by rw [Path.vertices_length]; omega] using
          hlast.symm
      · simp only [Path.toTotalList_cons, Path.vertices_cons, List.concat_eq_append]
        rw [List.getElem_append_right (by rw [Path.length_toTotalList]),
          List.getElem_append_right (by rw [Path.vertices_length])]
        simp [Path.length_toTotalList, Path.vertices_length]

/-- Given a Hamiltonian cycle `w₀` and an origin arrow `a₀ ∈ w₀.arrows`, there exists a cyclic
parameterization `idx : V ≃ Fin (Fintype.card V)` of `w₀` placing `a₀` at `(n - 1) → 0`. -/
theorem exists_isHamiltonianOrdering_of_mem [Fintype V] {w₀ : SimpleCycle V}
    (hH : IsHamiltonianCycle w₀) {a₀ : Total V} (ha₀ : a₀ ∈ w₀.arrows) :
    ∃ idx : V ≃ Fin (Fintype.card V),
      IsHamiltonianOrdering w₀ idx ∧
      idx a₀.right = ⟨0, Fintype.card_pos_iff.mpr ⟨a₀.right⟩⟩ ∧
      idx a₀.left = ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨a₀.left⟩)
        Nat.zero_lt_one⟩ := by
  classical
  have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a₀.right⟩
  obtain ⟨q, ⟨hcyc, hmem⟩, _⟩ := w₀.existsUnique_complPath ha₀
  let c : Path a₀.right a₀.right := q.cons a₀.hom
  have hperm : List.Perm c.toTotalList (a₀.hom.toPath.comp q).toTotalList := by
    simp only [c, Path.toTotalList_cons, Path.toTotalList_comp, Path.toTotalList_toPath]
    exact List.perm_append_comm
  have hc_cyc : c.IsCycle := ⟨by simp [c], by
    rw [← map_left_toTotalList]
    exact (hperm.map Total.left).nodup_iff.mpr (by rw [map_left_toTotalList]; exact hcyc.2)⟩
  have hc_mem : ∀ e : Total V, e ∈ w₀.arrows ↔ e ∈ c.toTotalList :=
    fun e ↦ (hmem e).trans hperm.symm.mem_iff
  have hc_len : c.length = Fintype.card V := by
    have hfin : w₀.arrows = c.toTotalList.toFinset := Finset.ext fun e ↦ by
      rw [hc_mem e, List.mem_toFinset]
    rw [← (isHamiltonianCycle_iff_card_eq w₀).mp hH, hfin,
      List.toFinset_card_of_nodup (nodup_toTotalList_of_isCycle hc_cyc), Path.length_toTotalList]
  have hv_len : c.vertices.dropLast.length = Fintype.card V := by
    rw [List.length_dropLast, Path.vertices_length, hc_len]; omega
  let f : Fin (Fintype.card V) → V := fun i ↦
    c.vertices.dropLast[i.val]'(by rw [hv_len]; exact i.isLt)
  let idx : V ≃ Fin (Fintype.card V) := (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hc_cyc.2).mp hij), by simp⟩)).symm
  have hidx_f : ∀ i : Fin (Fintype.card V), idx (f i) = i := idx.apply_symm_apply
  have hf_eq : ∀ (k : ℕ) (hk : k < Fintype.card V),
      f ⟨k, hk⟩ = c.vertices[k]'(by rw [Path.vertices_length, hc_len]; omega) :=
    fun k hk ↦ List.getElem_dropLast (by rw [hv_len]; exact hk)
  have hidx_right : idx a₀.right = ⟨0, hposV⟩ := by
    rw [← show f ⟨0, hposV⟩ = a₀.right by rw [hf_eq 0 hposV]; exact c.getElem_vertices_zero, hidx_f]
  have hidx_left : idx a₀.left = ⟨Fintype.card V - 1, Nat.sub_lt hposV Nat.zero_lt_one⟩ := by
    have hlast_arrow := path_getElem_arrows c (Fintype.card V - 1) (by rw [hc_len]; omega)
    have hqlen : q.length = Fintype.card V - 1 := by
      have hcl : c.length = q.length + 1 := Path.length_cons (p := q) (e := a₀.hom); omega
    have hlast_eq : c.toTotalList[Fintype.card V - 1]'(by
        rw [Path.length_toTotalList, hc_len]; omega) = a₀ := by
      simp only [c, Path.toTotalList_cons]
      rw [List.getElem_append_right (by rw [Path.length_toTotalList, hqlen])]
      simp [Path.length_toTotalList, hqlen]
    rw [← show f ⟨Fintype.card V - 1, Nat.sub_lt hposV Nat.zero_lt_one⟩ = a₀.left by
      rw [hf_eq, ← hlast_arrow.1, hlast_eq], hidx_f]
  refine ⟨idx, ⟨hH, fun a ha ↦ ?_⟩, hidx_right, hidx_left⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hc_mem a).mp ha)
  have hk' : k < Fintype.card V := by rw [Path.length_toTotalList, hc_len] at hk; exact hk
  have harr := path_getElem_arrows c k (by rw [hc_len]; exact hk')
  rw [show (idx a.left).val = k by
    rw [show a.left = f ⟨k, hk'⟩ by rw [hf_eq k hk', ← harr.1, hget], hidx_f]]
  by_cases hlt : k + 1 < Fintype.card V
  · rw [show a.right = f ⟨k + 1, hlt⟩ by rw [hf_eq (k + 1) hlt, ← harr.2, hget], hidx_f,
      Nat.mod_eq_of_lt hlt]
  · have hright_eq : a.right = a₀.right := by
      rw [← hget, harr.2]
      have hlast := c.vertices_getLast; rw [List.getLast_eq_getElem] at hlast
      have hcl : k + 1 = c.vertices.length - 1 := by rw [Path.vertices_length, hc_len]; omega
      convert hlast using 2
    rw [hright_eq, hidx_right, show k + 1 = Fintype.card V by omega, Nat.mod_self]

section OrderingHelpers

variable [Fintype V] {w₀ : SimpleCycle V} {idx : V ≃ Fin (Fintype.card V)}

private theorem hamiltonian_arrow_at (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : ∃! a : Total V, a ∈ w₀.arrows ∧ idx a.left = k := by
  obtain ⟨a, ha, hleft⟩ := hord.1 (idx.symm k)
  exact ⟨a, ⟨ha, by rw [hleft, idx.apply_symm_apply]⟩, fun b ⟨hb, hbl⟩ ↦
    w₀.left_injOn hb ha (idx.injective (by rw [hbl, hleft, idx.apply_symm_apply]))⟩

private noncomputable def hamiltonianStep (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : Total V := Classical.choose (hamiltonian_arrow_at hord k)

private theorem hamiltonianStep_mem (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : hamiltonianStep hord k ∈ w₀.arrows :=
  (Classical.choose_spec (hamiltonian_arrow_at hord k)).1.1

private theorem hamiltonianStep_idx_left (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : idx (hamiltonianStep hord k).left = k :=
  (Classical.choose_spec (hamiltonian_arrow_at hord k)).1.2

private theorem hamiltonianStep_left (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : (hamiltonianStep hord k).left = idx.symm k :=
  idx.injective <| (hamiltonianStep_idx_left hord k).trans (idx.apply_symm_apply k).symm

private theorem hamiltonianStep_right (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) : (hamiltonianStep hord k).right =
      idx.symm ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ (Fin.pos k)⟩ := by
  apply idx.injective; rw [idx.apply_symm_apply]; ext
  have hstep := hord.2 (hamiltonianStep hord k) (hamiltonianStep_mem hord k)
  rwa [hamiltonianStep_idx_left hord k] at hstep

private theorem hamiltonianStep_eq_of_mem (hord : IsHamiltonianOrdering w₀ idx)
    {a : Total V} (ha : a ∈ w₀.arrows) : hamiltonianStep hord (idx a.left) = a :=
  ((Classical.choose_spec (hamiltonian_arrow_at hord (idx a.left))).2 a ⟨ha, rfl⟩).symm

private theorem hamiltonianStep_injective (hord : IsHamiltonianOrdering w₀ idx) :
    Function.Injective (hamiltonianStep hord) := fun i j hij ↦ by
  have h := congrArg (fun a : Total V ↦ idx a.left) hij
  rwa [hamiltonianStep_idx_left hord i, hamiltonianStep_idx_left hord j] at h

private noncomputable def hamiltonianArc (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) :
    (d : ℕ) → Path (idx.symm k)
      (idx.symm ⟨(k.val + d) % Fintype.card V, Nat.mod_lt _ (Fin.pos k)⟩)
  | 0 => pathCast rfl (congrArg idx.symm (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))) Path.nil
  | d + 1 =>
    let cur : Fin (Fintype.card V) := ⟨(k.val + d) % Fintype.card V, Nat.mod_lt _ (Fin.pos k)⟩
    let hdst : (hamiltonianStep hord cur).right = idx.symm ⟨(k.val + (d + 1)) % Fintype.card V,
        Nat.mod_lt _ (Fin.pos k)⟩ := by
      rw [hamiltonianStep_right hord cur]; congr 1; ext
      simp only [cur, ← Nat.add_assoc]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    (hamiltonianArc hord k d).cons
      (hdst ▸ (hamiltonianStep_left hord cur) ▸ (hamiltonianStep hord cur).hom)

private theorem hamiltonianArc_toTotalList (hord : IsHamiltonianOrdering w₀ idx)
    (k : Fin (Fintype.card V)) (d : ℕ) : (hamiltonianArc hord k d).toTotalList =
      (List.range d).map (fun m ↦
        hamiltonianStep hord ⟨(k.val + m) % Fintype.card V, Nat.mod_lt _ (Fin.pos k)⟩) := by
  induction d with
  | zero =>
    change (pathCast rfl _ (Path.nil : Path (idx.symm k) (idx.symm k))).toTotalList = []
    rw [pathCast_toTotalList, Path.toTotalList_nil]
  | succ d ih =>
    change ((hamiltonianArc hord k d).cons _).toTotalList = _
    rw [Path.toTotalList_cons, ih, List.range_succ, List.map_append, List.map_singleton]; congr 1
    have hmk : ∀ {a b a' b' : V} (e : a ⟶ b) (ha : a = a') (hb : b = b'),
        (⟨a', b', hb ▸ ha ▸ e⟩ : Total V) = ⟨a, b, e⟩ := by rintro a b _ _ e rfl rfl; rfl
    exact congrArg (fun x ↦ [x]) (hmk _ _ _)

private noncomputable def arcAlongCycle (hord : IsHamiltonianOrdering w₀ idx) (j i : V) :
    Path j i :=
  let n := Fintype.card V
  let d := ((idx i).val + n - (idx j).val) % n
  have hdst : idx.symm ⟨((idx j).val + d) % n, Nat.mod_lt _ (Fin.pos (idx j))⟩ = i := by
    have hj := (idx j).isLt; have hi := (idx i).isLt
    have hmod : ((idx j).val + d) % n = (idx i).val := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show (idx j).val + ((idx i).val + n - (idx j).val) = (idx i).val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [show (⟨((idx j).val + d) % n, Nat.mod_lt _ (Fin.pos (idx j))⟩ : Fin n) = idx i from
      Fin.ext hmod, idx.symm_apply_apply]
  pathCast (idx.symm_apply_apply j) hdst (hamiltonianArc hord (idx j) d)

private theorem arcAlongCycle_toTotalList (hord : IsHamiltonianOrdering w₀ idx) (j i : V) :
    (arcAlongCycle hord j i).toTotalList =
      (List.range (((idx i).val + Fintype.card V - (idx j).val) % Fintype.card V)).map
        (fun m ↦ hamiltonianStep hord
          ⟨((idx j).val + m) % Fintype.card V, Nat.mod_lt _ (Fin.pos (idx j))⟩) := by
  dsimp only [arcAlongCycle]; rw [pathCast_toTotalList, hamiltonianArc_toTotalList]

private theorem add_mod_eq_ite {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem isCycle_arrow_comp_arcAlongCycle (hord : IsHamiltonianOrdering w₀ idx)
    (b : Total V) (hne : b.left ≠ b.right) :
    (b.hom.toPath.comp (arcAlongCycle hord b.right b.left)).IsCycle := by
  refine ⟨by simp, ?_⟩
  rw [← map_left_toTotalList, Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
    List.map_cons, List.nodup_cons, arcAlongCycle_toTotalList, List.map_map]
  have hmap : ((List.range (((idx b.left).val + Fintype.card V - (idx b.right).val) %
        Fintype.card V)).map (Total.left ∘ fun m ↦ hamiltonianStep hord
        ⟨((idx b.right).val + m) % Fintype.card V, Nat.mod_lt _ (Fin.pos (idx b.right))⟩)) =
      (List.range (((idx b.left).val + Fintype.card V - (idx b.right).val) % Fintype.card V)).map
        (fun m ↦ idx.symm ⟨((idx b.right).val + m) % Fintype.card V,
          Nat.mod_lt _ (Fin.pos (idx b.right))⟩) :=
    List.map_congr_left fun _ _ ↦ hamiltonianStep_left hord _
  rw [hmap]
  have hli := (idx b.left).isLt; have hlj := (idx b.right).isLt
  have hne_val : (idx b.left).val ≠ (idx b.right).val := fun h ↦ hne (idx.injective (Fin.ext h))
  have hd_lt : ((idx b.left).val + Fintype.card V - (idx b.right).val) % Fintype.card V <
      Fintype.card V := Nat.mod_lt _ (Fin.pos (idx b.left))
  constructor
  · intro hmem; rw [List.mem_map] at hmem; obtain ⟨m, hm, heq⟩ := hmem; rw [List.mem_range] at hm
    have hidx_eq : ((idx b.right).val + m) % Fintype.card V = (idx b.left).val := by
      have h := congrArg (fun x : V ↦ (idx x).val) heq; simpa [idx.apply_symm_apply] using h
    rw [add_mod_eq_ite hlj (lt_trans hm hd_lt)] at hidx_eq
    by_cases hlt : (idx b.right).val < (idx b.left).val
    · rw [show ((idx b.left).val + Fintype.card V - (idx b.right).val) % Fintype.card V =
        (idx b.left).val - (idx b.right).val by
          rw [show (idx b.left).val + Fintype.card V - (idx b.right).val =
            ((idx b.left).val - (idx b.right).val) + Fintype.card V by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hm
      split_ifs at hidx_eq <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm; split_ifs at hidx_eq <;> omega
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro m₁ hm₁ m₂ hm₂ heq; rw [List.mem_range] at hm₁ hm₂
    have hmod : ((idx b.right).val + m₁) % Fintype.card V =
        ((idx b.right).val + m₂) % Fintype.card V := congrArg Fin.val (idx.symm.injective heq)
    rw [add_mod_eq_ite hlj (lt_trans hm₁ hd_lt), add_mod_eq_ite hlj (lt_trans hm₂ hd_lt)] at hmod
    split_ifs at hmod <;> omega

private theorem wrapArrow_mem_arcAlongCycle_iff (hord : IsHamiltonianOrdering w₀ idx) (j i : V) :
    hamiltonianStep hord ⟨Fintype.card V - 1, Nat.sub_lt (Fin.pos (idx j)) Nat.zero_lt_one⟩ ∈
      (arcAlongCycle hord j i).toTotalList ↔ idx i < idx j := by
  rw [arcAlongCycle_toTotalList, List.mem_map]
  have hli := (idx i).isLt; have hlj := (idx j).isLt
  constructor
  · rintro ⟨m, hm, heq⟩; rw [List.mem_range] at hm
    have hval : ((idx j).val + m) % Fintype.card V = Fintype.card V - 1 :=
      congrArg Fin.val (hamiltonianStep_injective hord heq)
    by_contra hnot; rw [not_lt] at hnot; have hle : (idx j).val ≤ (idx i).val := hnot
    rw [show ((idx i).val + Fintype.card V - (idx j).val) % Fintype.card V =
      (idx i).val - (idx j).val by
        rw [show (idx i).val + Fintype.card V - (idx j).val =
          ((idx i).val - (idx j).val) + Fintype.card V by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hm
    rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro hlt; have hlt' : (idx i).val < (idx j).val := hlt
    refine ⟨Fintype.card V - 1 - (idx j).val, by
      rw [List.mem_range, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
    congr 1; ext
    change ((idx j).val + (Fintype.card V - 1 - (idx j).val)) % Fintype.card V = Fintype.card V - 1
    rw [show (idx j).val + (Fintype.card V - 1 - (idx j).val) = Fintype.card V - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

private theorem hamiltonianStep_mem_backwardArrows_iff [∀ a b : V, Fintype (a ⟶ b)]
    (hord : IsHamiltonianOrdering w₀ idx) (hloop : ∀ i : V, IsEmpty (i ⟶ i))
    (k : Fin (Fintype.card V)) :
    hamiltonianStep hord k ∈ backwardArrows idx ↔ k.val = Fintype.card V - 1 := by
  rw [mem_backwardArrows]
  have hne : (hamiltonianStep hord k).left ≠ (hamiltonianStep hord k).right :=
    fun heq ↦ (hloop _).false (heq ▸ (hamiltonianStep hord k).hom)
  have h2le : 2 ≤ Fintype.card V := by
    by_contra hlt
    exact hne (@Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp (by omega)) _ _)
  have hl : (idx (hamiltonianStep hord k).left).val = k.val :=
    congrArg Fin.val (hamiltonianStep_idx_left hord k)
  have hr : (idx (hamiltonianStep hord k).right).val = (k.val + 1) % Fintype.card V := by
    rw [hamiltonianStep_right, idx.apply_symm_apply]
  change (idx (hamiltonianStep hord k).right).val < (idx (hamiltonianStep hord k).left).val ↔ _
  rw [hl, hr]
  by_cases hlast : k.val = Fintype.card V - 1
  · rw [show (k.val + 1) % Fintype.card V = 0 by
      rw [show k.val + 1 = Fintype.card V by omega, Nat.mod_self]]
    exact ⟨fun _ ↦ hlast, fun _ ↦ by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨fun h ↦ by omega, fun h ↦ (hlast h).elim⟩

private theorem sum_arcAlongCycle_eq_nsmul_cycleCurrent [∀ a b : V, Finite (a ⟶ b)]
    (hord : IsHamiltonianOrdering w₀ idx) (w : SimpleCycle V) :
    ∃ m : ℕ, (∑ a ∈ w.arrows, pathCurrent (arcAlongCycle hord a.right a.left)) =
        (m : ℝ) • cycleCurrent V w₀ := by
  classical
  have : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let lam_arc : Total V → ℝ := ∑ a ∈ w.arrows, pathCurrent (arcAlongCycle hord a.right a.left)
  have hcons : IsConservedCurrent lam_arc := by
    rw [isConservedCurrent_iff, map_sum,
      Finset.sum_congr rfl fun a _ ↦ boundaryMap₁_pathCurrent (arcAlongCycle hord a.right a.left)]
    have hneg : (∑ a ∈ w.arrows, ((Pi.single a.left (1 : ℝ) : V → ℝ) - Pi.single a.right 1)) =
        - boundaryMap₁ V (cycleCurrent V w) := by
      rw [← sum_single_eq_cycleCurrent w, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [boundaryMap₁_single, neg_sub]
    rw [hneg, boundaryMap₁_cycleCurrent, neg_zero]
  have hsupp : ∀ e : Total V, e ∉ w₀.arrows → lam_arc e = 0 := fun e he ↦ by
    simp only [lam_arc, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [pathCurrent_apply]
    have hnot : e ∉ (arcAlongCycle hord a.right a.left).toTotalList := by
      rw [arcAlongCycle_toTotalList, List.mem_map]
      rintro ⟨_, _, rfl⟩; exact he (hamiltonianStep_mem hord _)
    simp [List.count_eq_zero.mpr hnot]
  have hposV : 0 < Fintype.card V :=
    let ⟨a, _⟩ := w₀.arrows_nonempty; Fintype.card_pos_iff.mpr ⟨a.left⟩
  have hstep_eq : ∀ k : Fin (Fintype.card V),
      lam_arc (hamiltonianStep hord ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ hposV⟩) =
        lam_arc (hamiltonianStep hord k) := by
    intro k
    let k' : Fin (Fintype.card V) := ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ hposV⟩
    have hbd0 : boundaryMap₁ V lam_arc (idx.symm k') = 0 := by
      rw [(isConservedCurrent_iff lam_arc).mp hcons]; rfl
    rw [boundaryMap₁_apply] at hbd0
    have hin : (∑ a : Total V, if a.right = idx.symm k' then lam_arc a else 0) =
        lam_arc (hamiltonianStep hord k) := by
      refine (Finset.sum_eq_single (hamiltonianStep hord k) (fun a _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
        (by rw [hamiltonianStep_right hord k]; simp [k'])
      split_ifs with hr
      · by_cases ha : a ∈ w₀.arrows
        · exfalso
          have hmod : ((idx a.left).val + 1) % Fintype.card V = (k.val + 1) % Fintype.card V :=
            (hord.2 a ha).symm.trans (by rw [hr, idx.apply_symm_apply])
          have ha_lt := (idx a.left).isLt; have hk_lt := k.isLt
          have hl_eq : idx a.left = k := Fin.ext <| by
            by_cases c1 : (idx a.left).val + 1 < Fintype.card V <;>
              by_cases c2 : k.val + 1 < Fintype.card V
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
            · rw [Nat.mod_eq_of_lt c1, show k.val + 1 = Fintype.card V by omega,
                Nat.mod_self] at hmod; omega
            · rw [show (idx a.left).val + 1 = Fintype.card V by omega, Nat.mod_self,
                Nat.mod_eq_of_lt c2] at hmod; omega
            · omega
          exact hne ((hamiltonianStep_eq_of_mem hord ha).symm.trans
            (congrArg (hamiltonianStep hord) hl_eq))
        · exact hsupp a ha
      · rfl
    have hout : (∑ a : Total V, if a.left = idx.symm k' then lam_arc a else 0) =
        lam_arc (hamiltonianStep hord k') := by
      refine (Finset.sum_eq_single (hamiltonianStep hord k') (fun a _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by rw [hamiltonianStep_left hord k']; simp)
      split_ifs with hl
      · by_cases ha : a ∈ w₀.arrows
        · exact (hne ((hamiltonianStep_eq_of_mem hord ha).symm.trans
            (congrArg (hamiltonianStep hord) (by rw [hl, idx.apply_symm_apply])))).elim
        · exact hsupp a ha
      · rfl
    rw [hin, hout] at hbd0; linarith
  let e0 : Total V := hamiltonianStep hord ⟨0, hposV⟩
  let m : ℕ := ∑ a ∈ w.arrows, (arcAlongCycle hord a.right a.left).toTotalList.count e0
  have hconst : ∀ (t : ℕ) (ht : t < Fintype.card V),
      lam_arc (hamiltonianStep hord ⟨t, ht⟩) = (m : ℝ) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [lam_arc, m, Finset.sum_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ pathCurrent_apply _ e0
    | succ t ih =>
      intro ht; have h1 := hstep_eq ⟨t, by omega⟩
      rw [show (⟨(t + 1) % Fintype.card V, Nat.mod_lt _ hposV⟩ : Fin (Fintype.card V)) =
        ⟨t + 1, ht⟩ from Fin.ext (Nat.mod_eq_of_lt ht)] at h1
      rw [h1, ih (by omega)]
  refine ⟨m, ?_⟩; ext e; rw [Pi.smul_apply, smul_eq_mul, cycleCurrent_apply]
  by_cases he : e ∈ w₀.arrows
  · simp only [he, ↓reduceIte, mul_one]; rw [← hamiltonianStep_eq_of_mem hord he]
    exact hconst (idx e.left).val (idx e.left).isLt
  · simp only [he, ↓reduceIte, mul_zero]; exact hsupp e he

/-- **Lemma A.6 (Appendix A.3, forward direction)**: on a finite loopless quiver with a
Hamiltonian cycle `w₀`, every cut `I` has the form `backwardArrows idx` for a cyclic
parameterization `idx` of `w₀`. -/
theorem exists_hamiltonianOrdering_of_isCut [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) {w₀ : SimpleCycle V} (hH : IsHamiltonianCycle w₀)
    {I : Finset (Total V)} (hI : IsCut I) :
    ∃ idx : V ≃ Fin (Fintype.card V), IsHamiltonianOrdering w₀ idx ∧ I = backwardArrows idx := by
  classical
  obtain ⟨a₀, ⟨ha₀_w₀, ha₀_I⟩, ha₀_uniq⟩ := hI w₀
  obtain ⟨idx, hord, _, hidx_l⟩ := exists_isHamiltonianOrdering_of_mem hH ha₀_w₀
  have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a₀.left⟩
  have ha₀_eq_step :
      hamiltonianStep hord ⟨Fintype.card V - 1, Nat.sub_lt hposV Nat.zero_lt_one⟩ = a₀ := by
    rw [← hidx_l]; exact hamiltonianStep_eq_of_mem hord ha₀_w₀
  refine ⟨idx, hord, ?_⟩; ext b; rw [mem_backwardArrows]
  have hne : b.left ≠ b.right := fun heq ↦ (hloop b.left).false (heq ▸ b.hom)
  let c : Path b.left b.left := b.hom.toPath.comp (arcAlongCycle hord b.right b.left)
  have hc : c.IsCycle := isCycle_arrow_comp_arcAlongCycle hord b hne
  let wb : SimpleCycle V := SimpleCycle.ofPath c hc
  have hwb_mem : ∀ e : Total V, e ∈ wb.arrows ↔
      e = b ∨ e ∈ (arcAlongCycle hord b.right b.left).toTotalList :=
    fun e ↦ by simp [wb, c, Path.toTotalList_comp, Path.toTotalList_toPath]
  have harc_inter : ∀ e ∈ (arcAlongCycle hord b.right b.left).toTotalList, e ∈ I → e = a₀ := by
    intro e he heI; rw [arcAlongCycle_toTotalList, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he; exact ha₀_uniq _ ⟨hamiltonianStep_mem hord _, heI⟩
  have ha₀_in_arc : a₀ ∈ (arcAlongCycle hord b.right b.left).toTotalList ↔
      idx b.left < idx b.right := by
    rw [← ha₀_eq_step]; exact wrapArrow_mem_arcAlongCycle_iff hord b.right b.left
  have hb_notin_arc : b ∉ (arcAlongCycle hord b.right b.left).toTotalList := by
    have hnd := nodup_toTotalList_of_isCycle hc
    simp only [c, Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
      List.nodup_cons] at hnd; exact hnd.1
  constructor
  · intro hbI; by_contra hnot; rw [not_lt] at hnot
    have ha₀_arc : a₀ ∈ (arcAlongCycle hord b.right b.left).toTotalList :=
      ha₀_in_arc.mpr (lt_of_le_of_ne hnot (fun h ↦ hne (idx.injective h)))
    exact hb_notin_arc ((hI.isWeakCut wb b ((hwb_mem b).mpr (Or.inl rfl)) hbI
      a₀ ((hwb_mem a₀).mpr (Or.inr ha₀_arc)) ha₀_I) ▸ ha₀_arc)
  · intro hlt
    have ha₀_not_arc : a₀ ∉ (arcAlongCycle hord b.right b.left).toTotalList := by
      rw [ha₀_in_arc, not_lt]; exact le_of_lt hlt
    obtain ⟨e, he_wb, he_I⟩ := hI.isStrongCut wb
    rcases (hwb_mem e).mp he_wb with rfl | he_arc
    · exact he_I
    · exact (ha₀_not_arc (harc_inter e he_arc he_I ▸ he_arc)).elim

/-- **Lemma A.6 (Appendix A.3, converse direction)**: on a finite loopless quiver admitting an
R-charge, for every cyclic parameterization `idx` of a Hamiltonian cycle `w₀`, the set
`backwardArrows idx` is a cut. -/
theorem isCut_backwardArrows_of_exists_isRCharge [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) (hR : ∃ R : Total V → ℝ, IsRCharge R)
    {w₀ : SimpleCycle V} {idx : V ≃ Fin (Fintype.card V)} (hord : IsHamiltonianOrdering w₀ idx) :
    IsCut (backwardArrows idx) := by
  classical
  obtain ⟨R, hR⟩ := hR; rw [isCut_iff_isRCharge_cutCharge, isRCharge_iff]; intro w
  have hposV : 0 < Fintype.card V :=
    let ⟨a, _⟩ := w₀.arrows_nonempty; Fintype.card_pos_iff.mpr ⟨a.left⟩
  let a_wrap : Total V :=
    hamiltonianStep hord ⟨Fintype.card V - 1, Nat.sub_lt hposV Nat.zero_lt_one⟩
  have ha_wrap_back : a_wrap ∈ backwardArrows idx :=
    (hamiltonianStep_mem_backwardArrows_iff hord hloop _).mpr rfl
  have hw₀_cut : cycleCharge (cutCharge (backwardArrows idx)) w₀ = 2 := by
    have hinter : w₀.arrows ∩ backwardArrows idx = {a_wrap} := Finset.ext fun e ↦ by
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨he, heb⟩ ↦ by
        rw [← hamiltonianStep_eq_of_mem hord he] at heb ⊢
        exact congrArg (hamiltonianStep hord)
          (Fin.ext ((hamiltonianStep_mem_backwardArrows_iff hord hloop (idx e.left)).mp heb)),
        fun h ↦ h ▸ ⟨hamiltonianStep_mem hord _, ha_wrap_back⟩⟩
    rw [cycleCharge_cutCharge, hinter]; simp
  have hwa : ∀ a ∈ w.arrows, ∃ w_a : SimpleCycle V,
      cycleCurrent V w_a = Pi.single a (1 : ℝ) + pathCurrent (arcAlongCycle hord a.right a.left) ∧
      cycleCharge (cutCharge (backwardArrows idx)) w_a = 2 := by
    intro a _
    have hne : a.left ≠ a.right := fun heq ↦ (hloop a.left).false (heq ▸ a.hom)
    let c_a : Path a.left a.left := a.hom.toPath.comp (arcAlongCycle hord a.right a.left)
    have hc_a : c_a.IsCycle := isCycle_arrow_comp_arcAlongCycle hord a hne
    let w_a : SimpleCycle V := SimpleCycle.ofPath c_a hc_a
    have hcur : cycleCurrent V w_a =
        Pi.single a (1 : ℝ) + pathCurrent (arcAlongCycle hord a.right a.left) := by
      rw [← pathCurrent_eq_cycleCurrent hc_a (SimpleCycle.mem_arrows_ofPath c_a hc_a)]
      simp only [c_a, pathCurrent_comp, pathCurrent_toPath]
    have harc_only : ∀ e ∈ (arcAlongCycle hord a.right a.left).toTotalList,
        e ∈ backwardArrows idx ↔ e = a_wrap := fun e he ↦ by
      rw [arcAlongCycle_toTotalList, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
      rw [hamiltonianStep_mem_backwardArrows_iff hord hloop]
      exact ⟨fun hval ↦ congrArg (hamiltonianStep hord) (Fin.ext hval),
        fun heq ↦ congrArg Fin.val (hamiltonianStep_injective hord heq)⟩
    refine ⟨w_a, hcur, ?_⟩; rw [cycleCharge_cutCharge]
    by_cases hgt : idx a.right < idx a.left
    · have hinter : w_a.arrows ∩ backwardArrows idx = {a} := Finset.ext fun e ↦ by
        simp only [Finset.mem_inter, w_a, SimpleCycle.mem_arrows_ofPath, c_a,
          Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.mem_cons,
          Finset.mem_singleton]
        refine ⟨fun ⟨hmem, heb⟩ ↦ hmem.elim id fun he_arc ↦ ?_,
          fun heq ↦ by rw [heq]; exact ⟨Or.inl rfl, (mem_backwardArrows idx a).mpr hgt⟩⟩
        rw [(harc_only e he_arc).mp heb] at he_arc
        exact (lt_asymm hgt ((wrapArrow_mem_arcAlongCycle_iff hord a.right a.left).mp he_arc)).elim
      rw [hinter]; simp
    · have hwrap_in : a_wrap ∈ (arcAlongCycle hord a.right a.left).toTotalList :=
        (wrapArrow_mem_arcAlongCycle_iff hord a.right a.left).mpr
          (lt_of_le_of_ne (not_lt.mp hgt) (fun h ↦ hne (idx.injective h)))
      have hinter : w_a.arrows ∩ backwardArrows idx = {a_wrap} := Finset.ext fun e ↦ by
        simp only [Finset.mem_inter, w_a, SimpleCycle.mem_arrows_ofPath, c_a,
          Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.mem_cons,
          Finset.mem_singleton]
        refine ⟨fun ⟨hmem, heb⟩ ↦ hmem.elim (fun heq ↦ ?_)
          (fun he_arc ↦ (harc_only e he_arc).mp heb),
          fun heq ↦ by rw [heq]; exact ⟨Or.inr hwrap_in, ha_wrap_back⟩⟩
        rw [heq] at heb; exact (hgt ((mem_backwardArrows idx a).mp heb)).elim
      rw [hinter]; simp
  obtain ⟨m, hm⟩ := sum_arcAlongCycle_eq_nsmul_cycleCurrent hord w
  choose w_of hw_cur hw_chg using hwa
  have hcur_id : (∑ a ∈ w.arrows.attach, cycleCurrent V (w_of a.1 a.2)) =
      cycleCurrent V w + (m : ℝ) • cycleCurrent V w₀ := by
    rw [show (∑ a ∈ w.arrows.attach, cycleCurrent V (w_of a.1 a.2)) =
        (∑ a ∈ w.arrows, Pi.single a (1 : ℝ)) +
          ∑ a ∈ w.arrows, pathCurrent (arcAlongCycle hord a.right a.left) by
      rw [← Finset.sum_add_distrib, ← Finset.sum_attach (s := w.arrows)]
      exact Finset.sum_congr rfl fun a _ ↦ hw_cur a.1 a.2, sum_single_eq_cycleCurrent w, hm]
  have hpair_fn : ∀ f : Total V → ℝ, (∑ a ∈ w.arrows.attach, cycleCharge f (w_of a.1 a.2)) =
        cycleCharge f w + (m : ℝ) * cycleCharge f w₀ := fun f ↦ by
    have hL : (∑ a ∈ w.arrows.attach, cycleCharge f (w_of a.1 a.2)) =
        ∑ e : Total V, f e * (∑ a ∈ w.arrows.attach, cycleCurrent V (w_of a.1 a.2)) e := by
      simp_rw [cycleCharge_eq_sum_mul_cycleCurrent]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_apply, Finset.mul_sum]
    have hR' : cycleCharge f w + (m : ℝ) * cycleCharge f w₀ =
        ∑ e : Total V, f e * (cycleCurrent V w + (m : ℝ) • cycleCurrent V w₀) e := by
      rw [cycleCharge_eq_sum_mul_cycleCurrent, cycleCharge_eq_sum_mul_cycleCurrent,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hL, hR', hcur_id]
  have hpairR := hpair_fn R; have hpairI := hpair_fn (cutCharge (backwardArrows idx))
  rw [isRCharge_iff] at hR
  rw [show (∑ a ∈ w.arrows.attach, cycleCharge R (w_of a.1 a.2)) = 2 * (w.arrows.card : ℝ) by
    simp [hR, mul_comm], hR w, hR w₀] at hpairR
  rw [show (∑ a ∈ w.arrows.attach, cycleCharge (cutCharge (backwardArrows idx)) (w_of a.1 a.2)) =
    2 * (w.arrows.card : ℝ) by rw [Finset.sum_congr rfl fun a _ ↦ hw_chg a.1 a.2]; simp [mul_comm],
    hw₀_cut] at hpairI; linarith

/-- **Lemma A.6 (Appendix A.3)**: On a finite loopless quiver admitting an R-charge and a
Hamiltonian cycle $w_0$, $I \subseteq Q_1$ is a cut iff $I = \mathrm{backwardArrows}(\mathrm{idx})$
for some cyclic parameterization `idx : V ≃ Fin (Fintype.card V)` of $w_0$. -/
theorem isCut_iff_exists_hamiltonianOrdering [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) (hR : ∃ R : Total V → ℝ, IsRCharge R)
    {w₀ : SimpleCycle V} (hH : IsHamiltonianCycle w₀) (I : Finset (Total V)) :
    IsCut I ↔ ∃ idx : V ≃ Fin (Fintype.card V),
      IsHamiltonianOrdering w₀ idx ∧ I = backwardArrows idx :=
  ⟨exists_hamiltonianOrdering_of_isCut hloop hH,
    fun ⟨_, hord, hI⟩ ↦ hI ▸ isCut_backwardArrows_of_exists_isRCharge hloop hR hord⟩

/-- **Two-Hamiltonian-cycles obstruction (remark after Lemma A.6, line 1871)**: if a finite
loopless quiver admits two Hamiltonian cycles $w_0, w_1$ visiting the vertices in cyclically
inequivalent orders, then it admits no R-charge and no cut. -/
theorem not_exists_isRCharge_of_two_hamiltonianCycles [∀ a b : V, Finite (a ⟶ b)]
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) {w₀ w₁ : SimpleCycle V}
    (hH₀ : IsHamiltonianCycle w₀) (hH₁ : IsHamiltonianCycle w₁)
    (hne_order : ∀ idx : V ≃ Fin (Fintype.card V),
      IsHamiltonianOrdering w₀ idx → ¬ IsHamiltonianOrdering w₁ idx) :
    ¬ ∃ R : Total V → ℝ, IsRCharge R := by
  classical
  have : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  intro hR; obtain ⟨a₀, ha₀⟩ := w₀.arrows_nonempty
  obtain ⟨idx, hord₀, _, _⟩ := exists_isHamiltonianOrdering_of_mem hH₀ ha₀
  obtain ⟨a₁, ⟨ha₁_w₁, _⟩, ha₁_uniq⟩ := isCut_backwardArrows_of_exists_isRCharge hloop hR hord₀ w₁
  obtain ⟨idx₁, hord₁, _, h1_l⟩ := exists_isHamiltonianOrdering_of_mem hH₁ ha₁_w₁
  let σ : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := idx₁.symm.trans idx
  have hσ_succ : ∀ k : Fin (Fintype.card V), (hk : k.val + 1 < Fintype.card V) →
      (σ k).val < (σ ⟨k.val + 1, hk⟩).val := fun k hk ↦ by
    let a : Total V := hamiltonianStep hord₁ k
    have ha_ne : a ≠ a₁ := fun heq ↦ by
      have hl : idx₁ a.left = k := hamiltonianStep_idx_left hord₁ k
      rw [heq, h1_l] at hl; have hval := congrArg Fin.val hl; dsimp at hval; omega
    have hlt : idx a.left < idx a.right :=
      lt_of_le_of_ne (not_lt.mp ((mem_backwardArrows idx a).not.mp
      fun hb ↦ ha_ne (ha₁_uniq a ⟨hamiltonianStep_mem hord₁ k, hb⟩)))
      (fun h ↦ (hloop a.left).false ((idx.injective h) ▸ a.hom))
    simpa [a, σ, hamiltonianStep_left hord₁ k, hamiltonianStep_right hord₁ k,
      Nat.mod_eq_of_lt hk] using hlt
  have hσ_id : ∀ k : Fin (Fintype.card V), σ k = k := fun k ↦ by
    have hmono : ∀ j : Fin (Fintype.card V), j.val ≤ (σ j).val := fun ⟨t, ht⟩ ↦ by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hσ_succ ⟨t, by omega⟩ ht))
    have hsum := Equiv.sum_comp σ Fin.val
    ext; by_contra hne
    have := Finset.sum_lt_sum (fun j _ ↦ hmono j)
      ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hmono k) (Ne.symm hne)⟩
    omega
  have hidx_eq : idx₁ = idx := by
    ext v; symm; simpa [σ] using congrArg Fin.val (hσ_id (idx₁ v))
  exact hne_order idx hord₀ (hidx_eq ▸ hord₁)
end OrderingHelpers
end HamiltonianCuts
end Papers.arxiv_2110_06652
