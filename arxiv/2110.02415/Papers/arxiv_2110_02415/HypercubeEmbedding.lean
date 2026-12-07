module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Marinov, "Exponentially sized
   pointsets with angles less than 61 degrees", arXiv:2110.02415 (v2),
   https://arxiv.org/abs/2110.02415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AcutePointSet
public import Papers.arxiv_2110_02415.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Hypercube Characteristic-Vector Embedding, Angle Bounds, and Counterexamples

This module formalizes the characteristic-vector hypercube embedding from Section 3 of Miroslav
Marinov, *Exponentially sized pointsets with angles less than 61 degrees* (`arXiv:2110.02415v2`),
together with sharp trigonometric angle bounds, the connection to Danzer–Grünbaum acute-pointset
cardinality bounds, and compiling counterexamples to two statement discrepancies in the source
preprint, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_02415.charVec`, `Papers.arxiv_2110_02415.charVec_injective`,
  `Papers.arxiv_2110_02415.hypercubePointSet`, `Papers.arxiv_2110_02415.card_hypercubePointSet`:
  injective $\{0, 1\}^d$ characteristic-vector map on `Finset (Fin d)` and the induced pointset in
  `EuclideanSpace ℝ (Fin d)` of a $k$-uniform hypergraph.
- `Papers.arxiv_2110_02415.dist_charVec_sq_eq_card_symmDiff`,
  `Papers.arxiv_2110_02415.dist_charVec_sq`,
  `Papers.arxiv_2110_02415.dist_charVec_le_sqrt_two_mul`,
  `Papers.arxiv_2110_02415.sqrt_two_mul_sub_lt_dist_charVec`: exact Euclidean distance identities
  and upper and lower distance bounds for $k$-element subsets with intersection $< c k$.
- `Papers.arxiv_2110_02415.inner_charVec_sub_nonneg`,
  `Papers.arxiv_2110_02415.angle_charVec_le_pi_div_two`,
  `Papers.arxiv_2110_02415.cos_angle_charVec_gt`,
  `Papers.arxiv_2110_02415.cos_pi_div_three_add_le_hypercube_ratio`: non-obtuseness of
  $\{0, 1\}^d$, the sharp Law-of-Cosines lower bound
  $\cos \angle > (1 - 2 c) / (2 (1 - c))$, and the explicit trigonometric inequality
  $\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c))$ for all $c \in (0, 47 / 100]$.
- `Papers.arxiv_2110_02415.isMaxAngleLt_hypercubePointSet`,
  `Papers.arxiv_2110_02415.exists_isMaxAngleLt_of_uniformHypergraph`,
  `Papers.arxiv_2110_02415.card_edges_le_strictMaxAngleCard_of_uniformHypergraph`: hypergraph-to-
  hypercube embedding under $\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c)) \lor \pi / 6 < c$ (and
  unconditional corollaries on $(0, 47 / 100] \cup (\pi / 6, 1)$).
- `Papers.arxiv_2110_02415.not_isMaxAngleLt_hypercubePointSet_half`: explicit $3$-edge
  $45$-uniform hypergraph on `Fin 91` at $c = 1 / 2$ whose characteristic-vector image violates
  `IsMaxAngleLt (Real.pi / 3 + 1 / 2)`.
- `Papers.arxiv_2110_02415.IsMaxAngleLt.isAcutePointSet`,
  `Papers.arxiv_2110_02415.strictMaxAngleCard_le_two_pow`,
  `Papers.arxiv_2110_02415.not_eventually_strictMaxAngleCard_gt_unbounded_delta`: acute-pointset
  cardinality bound $f_\alpha(d) \le 2^d$ for $\alpha \le \pi / 2$ and refutation of the literal
  unbounded-$\delta$ inequality at $c = 1 / 2$, $\delta = 10$ along even dimensions.

## Source correspondence

- Section 3, `\label{proposition:from-hypergraph-to-hypercube}` (`main.tex:315–335`): hypercube
  characteristic-vector embedding, distance bounds, Law-of-Cosines estimate, and angle bound.
- Section 1, `\label{theorem:exp-bounds}` (`main.tex:195–202`) and Danzer–Grünbaum discussion
  (`main.tex:188`): acute-angle regime $\alpha \le \pi / 2$ and upper bound $2^d$.

## Formalization Notes

- In `\label{proposition:from-hypergraph-to-hypercube}` (`main.tex:315–335`), bounding numerator
  and denominator separately in `main.tex:332` yields $\cos \angle > 1 / 2 - c$, after which
  `main.tex:334` invokes $\cos(\pi / 3 + c) - 1 / 2 + c > 0$ (which gives the opposite inequality
  $\cos(\pi / 3 + c) > 1 / 2 - c$ for all $c > 0$). Using the sharp Law-of-Cosines lower bound
  $\cos \angle > (1 - 2 c) / (2 (1 - c))$ together with non-obtuseness of $\{0, 1\}^d$ establishes
  the characteristic-vector embedding whenever
  $\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c)) \lor \pi / 6 < c$ (in particular on
  $(0, 47 / 100] \cup (\pi / 6, 1)$), while `not_isMaxAngleLt_hypercubePointSet_half` exhibits a
  $3$-edge $45$-uniform hypergraph on `Fin 91` at $c = 1 / 2$ whose characteristic vectors form an
  angle exceeding $\pi / 3 + 1 / 2$.
- In `\label{theorem:exp-bounds}` (`main.tex:195–202`), $\delta > 0$ is not bounded above: at
  $c = 1 / 2 \in (0, 1)$ and $\delta = 10 > 0$, $(1 + (0.0094 - 10) / 2)^{2 m} > 2^{2 m} \ge
  f_{\pi / 3 + 1 / 2}(2 m)$ for all $m \ge 1$
  (`not_eventually_strictMaxAngleCard_gt_unbounded_delta`).
-/

public section

namespace Papers.arxiv_2110_02415

open Filter Metric Set
open scoped EuclideanGeometry Finset RealInnerProductSpace

/-! ### Characteristic-Vector Embedding into $\{0, 1\}^d$ -/

/-- The characteristic vector in $\mathbb{R}^d$ of a subset $F \subseteq \{0, \dots, d - 1\}$,
having $m$-th coordinate $1$ if $m \in F$ and $0$ otherwise. -/
def charVec {d : ℕ} (F : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m : Fin d ↦ if m ∈ F then (1 : ℝ) else 0)

/-- Definitional unfolding of `charVec`. -/
theorem charVec_def {d : ℕ} (F : Finset (Fin d)) :
    charVec F = WithLp.toLp 2 (fun m : Fin d ↦ if m ∈ F then (1 : ℝ) else 0) := by
  rfl

/-- Coordinate evaluation of `charVec`. -/
@[simp, grind =]
theorem charVec_apply {d : ℕ} (F : Finset (Fin d)) (m : Fin d) :
    (charVec F).ofLp m = if m ∈ F then (1 : ℝ) else 0 := by
  rfl

/-- The characteristic-vector map $F \mapsto \mathbf{1}_F \in \{0, 1\}^d$ is injective. -/
theorem charVec_injective {d : ℕ} : Function.Injective (@charVec d) := by
  intro F₁ F₂ h
  ext m
  have hm := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp m) h
  by_cases h₁ : m ∈ F₁ <;> by_cases h₂ : m ∈ F₂ <;> simp [h₁, h₂] at hm ⊢

/-- Equality of characteristic vectors is equivalent to equality of the underlying subsets. -/
@[simp]
theorem charVec_inj {d : ℕ} {F₁ F₂ : Finset (Fin d)} :
    charVec F₁ = charVec F₂ ↔ F₁ = F₂ :=
  charVec_injective.eq_iff

/-- The finite pointset in $\{0, 1\}^d \subseteq \mathbb{R}^d$ obtained by mapping each edge of a
$k$-uniform hypergraph $G$ on `Fin d` to its characteristic vector. -/
def hypercubePointSet {d k : ℕ}
    (G : TauCeti.UniformHypergraph k (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  G.edges.map ⟨charVec, charVec_injective⟩

/-- Definitional unfolding of `hypercubePointSet`. -/
theorem hypercubePointSet_def {d k : ℕ} (G : TauCeti.UniformHypergraph k (Fin d)) :
    hypercubePointSet G = G.edges.map ⟨charVec, charVec_injective⟩ := by
  rfl

/-- Membership characterization for `hypercubePointSet`. -/
@[simp, grind =]
theorem mem_hypercubePointSet {d k : ℕ} {G : TauCeti.UniformHypergraph k (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercubePointSet G ↔ ∃ F ∈ G.edges, charVec F = x := by
  simp [hypercubePointSet_def]

/-- Coercion of `hypercubePointSet G` to `Set (EuclideanSpace ℝ (Fin d))`. -/
@[simp]
theorem coe_hypercubePointSet {d k : ℕ} (G : TauCeti.UniformHypergraph k (Fin d)) :
    (hypercubePointSet G : Set (EuclideanSpace ℝ (Fin d))) =
      charVec '' (G.edges : Set (Finset (Fin d))) := by
  simp [hypercubePointSet_def]

/-- Because `charVec` is injective, `hypercubePointSet G` has the same cardinality as `G.edges`. -/
@[simp]
theorem card_hypercubePointSet {d k : ℕ} (G : TauCeti.UniformHypergraph k (Fin d)) :
    #(hypercubePointSet G) = #G.edges := by
  rw [hypercubePointSet_def, Finset.card_map]

/-- Exact `Finset.image` representation of `hypercubePointSet` under classical decidability. -/
theorem hypercubePointSet_eq_image {d k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (G : TauCeti.UniformHypergraph k (Fin d)) :
    hypercubePointSet G = G.edges.image charVec := by
  rw [hypercubePointSet_def, Finset.map_eq_image]
  rfl

/-! ### Exact Squared-Distance Identities and Distance Bounds -/

private lemma card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α]
    (F₁ F₂ : Finset α) :
    #(symmDiff F₁ F₂) + 2 * #(F₁ ∩ F₂) = #F₁ + #F₂ := by
  have hsymm : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h₁ := Finset.card_sdiff_add_card_inter F₁ F₂
  have h₂ := Finset.card_sdiff_add_card_inter F₂ F₁
  rw [Finset.inter_comm] at h₂
  omega

/-- The squared Euclidean distance between two characteristic vectors equals the cardinality of
their symmetric difference. -/
theorem dist_charVec_sq_eq_card_symmDiff {d : ℕ} (F₁ F₂ : Finset (Fin d)) :
    dist (charVec F₁) (charVec F₂) ^ 2 = (#(symmDiff F₁ F₂) : ℝ) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  have hcongr : ∀ m : Fin d,
      inner ℝ ((charVec F₁ - charVec F₂).ofLp m) ((charVec F₁ - charVec F₂).ofLp m) =
        if m ∈ symmDiff F₁ F₂ then (1 : ℝ) else 0 := fun m ↦ by
    by_cases h₁ : m ∈ F₁ <;> by_cases h₂ : m ∈ F₂ <;>
      simp [Finset.mem_symmDiff, h₁, h₂]
  rw [Finset.sum_congr rfl fun m _ ↦ hcongr m]
  simp

/-- The Euclidean distance between two characteristic vectors is the square root of the cardinality
of their symmetric difference. -/
theorem dist_charVec_eq_sqrt_card_symmDiff {d : ℕ} (F₁ F₂ : Finset (Fin d)) :
    dist (charVec F₁) (charVec F₂) = √(#(symmDiff F₁ F₂) : ℝ) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_charVec_sq_eq_card_symmDiff]

/-- Exact expansion of the squared Euclidean distance between characteristic vectors in terms of
subset cardinalities and intersection size:
$\|\mathbf{1}_{F_1} - \mathbf{1}_{F_2}\|^2 = |F_1| + |F_2| - 2 |F_1 \cap F_2|$. -/
theorem dist_charVec_sq {d : ℕ} (F₁ F₂ : Finset (Fin d)) :
    dist (charVec F₁) (charVec F₂) ^ 2 = (#F₁ : ℝ) + (#F₂ : ℝ) - 2 * (#(F₁ ∩ F₂) : ℝ) := by
  rw [dist_charVec_sq_eq_card_symmDiff]
  have h : ((#(symmDiff F₁ F₂) + 2 * #(F₁ ∩ F₂) : ℕ) : ℝ) = ((#F₁ + #F₂ : ℕ) : ℝ) :=
    congr_arg Nat.cast (card_symmDiff_add_two_mul_card_inter F₁ F₂)
  push_cast at h
  linarith

/-- For any two $k$-element subsets $F_1, F_2$ of `Fin d`, the Euclidean distance between their
characteristic vectors is at most $\sqrt{2 k}$. -/
theorem dist_charVec_le_sqrt_two_mul {d k : ℕ} {F₁ F₂ : Finset (Fin d)}
    (h₁ : #F₁ = k) (h₂ : #F₂ = k) :
    dist (charVec F₁) (charVec F₂) ≤ √(2 * (k : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_charVec_sq, h₁, h₂]
  have hinter : (0 : ℝ) ≤ (#(F₁ ∩ F₂) : ℝ) := Nat.cast_nonneg _
  linarith

/-- For any two distinct $k$-element subsets $F_1, F_2$ of `Fin d` with $|F_1 \cap F_2| < c k$, the
Euclidean distance between their characteristic vectors strictly exceeds $\sqrt{2 k - 2 c k}$. -/
theorem sqrt_two_mul_sub_lt_dist_charVec {d k : ℕ} {c : ℝ} {F₁ F₂ : Finset (Fin d)}
    (h₁ : #F₁ = k) (h₂ : #F₂ = k) (hne : F₁ ≠ F₂) (hinter : (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    √(2 * (k : ℝ) - 2 * c * (k : ℝ)) < dist (charVec F₁) (charVec F₂) := by
  by_cases hpos : 0 < 2 * (k : ℝ) - 2 * c * (k : ℝ)
  · have hsq : √(2 * (k : ℝ) - 2 * c * (k : ℝ)) ^ 2 < dist (charVec F₁) (charVec F₂) ^ 2 := by
      rw [Real.sq_sqrt hpos.le, dist_charVec_sq, h₁, h₂]
      linarith
    nlinarith [dist_nonneg (x := charVec F₁) (y := charVec F₂),
      Real.sqrt_nonneg (2 * (k : ℝ) - 2 * c * (k : ℝ))]
  · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hpos)]
    exact dist_pos.mpr (charVec_injective.ne hne)

/-! ### Non-Obtuseness of $\{0, 1\}^d$, Law-of-Cosines Bound, and Trigonometric Inequality -/

/-- Any three characteristic vectors in $\{0, 1\}^d$ have nonnegative difference inner product
$\langle \mathbf{1}_{F_1} - \mathbf{1}_{F_2}, \mathbf{1}_{F_3} - \mathbf{1}_{F_2} \rangle \ge 0$. -/
theorem inner_charVec_sub_nonneg {d : ℕ} (F₁ F₂ F₃ : Finset (Fin d)) :
    0 ≤ ⟪charVec F₁ - charVec F₂, charVec F₃ - charVec F₂⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  by_cases h₁ : m ∈ F₁ <;> by_cases h₂ : m ∈ F₂ <;> by_cases h₃ : m ∈ F₃ <;>
    simp [h₁, h₂, h₃]

/-- Every angle determined by vertices of the hypercube $\{0, 1\}^d$ is at most $\pi / 2$. -/
theorem angle_charVec_le_pi_div_two {d : ℕ} (F₁ F₂ F₃ : Finset (Fin d)) :
    ∠ (charVec F₁) (charVec F₂) (charVec F₃) ≤ Real.pi / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle]
  exact Real.arccos_le_pi_div_two.mpr
    (div_nonneg (inner_charVec_sub_nonneg F₁ F₂ F₃) (by positivity))

/-- Every hypercube pointset arising from a uniform hypergraph has all angles at most $\pi / 2$. -/
theorem isMaxAngleLe_pi_div_two_hypercubePointSet {d k : ℕ}
    (G : TauCeti.UniformHypergraph k (Fin d)) :
    IsMaxAngleLe (Real.pi / 2) (hypercubePointSet G : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isMaxAngleLe_iff]
  intro x hx y hy z hz _ _ _
  rw [Finset.mem_coe, mem_hypercubePointSet] at hx hy hz
  rcases hx with ⟨F₁, -, rfl⟩
  rcases hy with ⟨F₂, -, rfl⟩
  rcases hz with ⟨F₃, -, rfl⟩
  exact angle_charVec_le_pi_div_two F₁ F₂ F₃

/-- Sharp Law-of-Cosines lower bound for $k$-element subsets of `Fin d`: if $k \ge 1$, $c < 1$, and
both $|F_1 \cap F_2| < c k$ and $|F_3 \cap F_2| < c k$, then
$\cos \angle(\mathbf{1}_{F_1}, \mathbf{1}_{F_2}, \mathbf{1}_{F_3}) > (1 - 2 c) / (2 (1 - c))$. -/
theorem cos_angle_charVec_gt {d k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c < 1)
    {F₁ F₂ F₃ : Finset (Fin d)} (h₁ : #F₁ = k) (h₂ : #F₂ = k) (h₃ : #F₃ = k)
    (h₁₂ : (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) (h₃₂ : (#(F₃ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    (1 - 2 * c) / (2 * (1 - c)) < Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  have hne₁₂ : F₁ ≠ F₂ := by
    rintro rfl
    rw [Finset.inter_self, h₁] at h₁₂
    nlinarith
  have hne₃₂ : F₃ ≠ F₂ := by
    rintro rfl
    rw [Finset.inter_self, h₃] at h₃₂
    nlinarith
  let a : ℝ := dist (charVec F₁) (charVec F₂)
  let b : ℝ := dist (charVec F₃) (charVec F₂)
  let w : ℝ := dist (charVec F₁) (charVec F₃)
  have hr_pos : 0 < 2 * (k : ℝ) * (1 - c) := by positivity
  have ha_gt : √(2 * (k : ℝ) * (1 - c)) < a := by
    have h := sqrt_two_mul_sub_lt_dist_charVec h₁ h₂ hne₁₂ h₁₂
    rwa [show 2 * (k : ℝ) - 2 * c * (k : ℝ) = 2 * (k : ℝ) * (1 - c) by ring] at h
  have hb_gt : √(2 * (k : ℝ) * (1 - c)) < b := by
    have h := sqrt_two_mul_sub_lt_dist_charVec h₃ h₂ hne₃₂ h₃₂
    rwa [show 2 * (k : ℝ) - 2 * c * (k : ℝ) = 2 * (k : ℝ) * (1 - c) by ring] at h
  have hsqrt_pos : 0 < √(2 * (k : ℝ) * (1 - c)) := Real.sqrt_pos.mpr hr_pos
  have ha_pos : 0 < a := hsqrt_pos.trans ha_gt
  have hb_pos : 0 < b := hsqrt_pos.trans hb_gt
  have hab_gt : 2 * (k : ℝ) * (1 - c) < a * b := by
    calc 2 * (k : ℝ) * (1 - c)
        = √(2 * (k : ℝ) * (1 - c)) * √(2 * (k : ℝ) * (1 - c)) :=
          (Real.mul_self_sqrt hr_pos.le).symm
      _ < a * b := mul_lt_mul'' ha_gt hb_gt hsqrt_pos.le hsqrt_pos.le
  have hw_le : w ^ 2 ≤ 2 * (k : ℝ) := by
    have hw := dist_charVec_le_sqrt_two_mul h₁ h₃
    have hw_nonneg : 0 ≤ w := dist_nonneg
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)]
  have hlaw : w ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) := by
    have h :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (charVec F₁) (charVec F₂) (charVec F₃)
    simpa only [← sq, a, b, w, dist_comm (charVec F₂) (charVec F₃)] using h
  have hcos_ge : 1 - (k : ℝ) / (a * b) ≤ Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) := by
    have hab2_pos : 0 < 2 * (a * b) := by positivity
    have hnum : 2 * (a * b) * (Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) -
        (1 - (k : ℝ) / (a * b))) = (a - b) ^ 2 + (2 * (k : ℝ) - w ^ 2) := by
      have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
      field_simp [hab_ne]
      linarith
    have hprod_nonneg : 0 ≤ 2 * (a * b) * (Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) -
        (1 - (k : ℝ) / (a * b))) := by
      rw [hnum]
      nlinarith [sq_nonneg (a - b)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod_nonneg hab2_pos)
  have hdiv_lt : (k : ℝ) / (a * b) < 1 / (2 * (1 - c)) := by
    calc (k : ℝ) / (a * b) < (k : ℝ) / (2 * (k : ℝ) * (1 - c)) :=
          div_lt_div_of_pos_left hk_pos hr_pos hab_gt
      _ = 1 / (2 * (1 - c)) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp [hk_ne]
  have hratio_eq : (1 - 2 * c) / (2 * (1 - c)) = 1 - 1 / (2 * (1 - c)) := by
    have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
    field_simp [h1c_ne]
    ring
  linarith

private lemma cos_le_quartic {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    Real.cos c ≤ 1 - c ^ 2 / 2 + c ^ 4 / 24 := by
  have hc2_pos : 0 < c / 2 := by linarith
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith
  have hsin : c / 2 - (c / 2) ^ 3 / 6 < Real.sin (c / 2) := Real.sin_gt_sub_cube hc2_pos
  have hsub_pos : 0 < c / 2 - (c / 2) ^ 3 / 6 := by nlinarith
  have hsq_lt : (c / 2 - (c / 2) ^ 3 / 6) ^ 2 < Real.sin (c / 2) ^ 2 := by nlinarith
  have hsq_ge : c ^ 2 / 4 - c ^ 4 / 48 ≤ (c / 2 - (c / 2) ^ 3 / 6) ^ 2 := by
    have h6 : 0 ≤ c ^ 6 := by positivity
    linarith [show (c / 2 - (c / 2) ^ 3 / 6) ^ 2 = c ^ 2 / 4 - c ^ 4 / 48 + c ^ 6 / 2304 by ring]
  have hcos2 : Real.cos c = 1 - 2 * Real.sin (c / 2) ^ 2 := by
    have harg : c = 2 * (c / 2) := by ring
    nth_rw 1 [harg]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  linarith

/-- Explicit trigonometric bound: for every $c \in (0, 47 / 100]$,
$\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c))$. -/
theorem cos_pi_div_three_add_le_hypercube_ratio {c : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) (47 / 100)) :
    Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) := by
  rcases hc with ⟨hc₀, hc₁⟩
  have hsqrt3 : (173205 / 100000 : ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsin : c - c ^ 3 / 6 < Real.sin c := Real.sin_gt_sub_cube hc₀
  let r : ℝ := 47 / 100
  have hc2 : c ^ 2 ≤ r ^ 2 := by dsimp [r] at *; nlinarith
  have hsin_pos : 0 < c - c ^ 3 / 6 := by dsimp [r] at *; nlinarith
  have hcos : Real.cos c ≤ 1 - c ^ 2 / 2 + c ^ 4 / 24 :=
    cos_le_quartic hc₀ (by linarith)
  have hexp : Real.cos (Real.pi / 3 + c) = (1 / 2) * Real.cos c - (√3 / 2) * Real.sin c := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hpoly_upper : Real.cos (Real.pi / 3 + c) ≤
      (1 / 2) * (1 - c ^ 2 / 2 + c ^ 4 / 24) - (173205 / 200000) * (c - c ^ 3 / 6) := by
    have hmul : (173205 / 200000 : ℝ) * (c - c ^ 3 / 6) ≤ (√3 / 2) * Real.sin c := by
      nlinarith
    linarith
  have hdenom_pos : 0 < 2 * (1 - c) := by linarith
  refine hpoly_upper.trans ((le_div_iff₀ hdenom_pos).mpr ?_)
  have hr_sub : 0 ≤ r - c := by dsimp [r]; linarith
  have hident : 1 - 2 * c - 2 * (1 - c) *
      ((1 / 2) * (1 - c ^ 2 / 2 + c ^ 4 / 24) - (173205 / 200000) * (c - c ^ 3 / 6)) =
      c * ((773584693 / 120000000000 : ℝ) + (r - c) *
        ((123205 / 100000 : ℝ) + (94641 / 120000) * (c + r) -
          (29641 / 120000) * (c ^ 2 + c * r + r ^ 2) -
          (1 / 24) * (c ^ 3 + c ^ 2 * r + c * r ^ 2 + r ^ 3))) := by
    dsimp [r]
    ring
  have hcr : c * r ≤ r ^ 2 := by dsimp [r] at *; nlinarith
  have hc3 : c ^ 3 ≤ r ^ 3 := by dsimp [r] at *; nlinarith
  have hc2r : c ^ 2 * r ≤ r ^ 3 := by dsimp [r] at *; nlinarith
  have hcr2 : c * r ^ 2 ≤ r ^ 3 := by dsimp [r] at *; nlinarith
  have hfac_pos : 0 ≤ (123205 / 100000 : ℝ) + (94641 / 120000) * (c + r) -
      (29641 / 120000) * (c ^ 2 + c * r + r ^ 2) -
      (1 / 24) * (c ^ 3 + c ^ 2 * r + c * r ^ 2 + r ^ 3) := by
    dsimp [r] at *
    linarith
  have hnonneg : 0 ≤ 1 - 2 * c - 2 * (1 - c) *
      ((1 / 2) * (1 - c ^ 2 / 2 + c ^ 4 / 24) - (173205 / 200000) * (c - c ^ 3 / 6)) := by
    rw [hident]
    positivity
  linarith

/-! ### Hypergraph-to-Hypercube Bounded-Angle Pointset Construction -/

/-- For $k \ge 1$, $c \in (0, 1)$ satisfying
$\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c)) \lor \pi / 6 < c$, and any $k$-uniform hypergraph
$G$ on `Fin d` whose distinct edges intersect in fewer than $c k$ vertices, the characteristic-
vector image `hypercubePointSet G` has all angles strictly less than $\pi / 3 + c$. -/
theorem isMaxAngleLt_hypercubePointSet {d k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc_bound : Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    IsMaxAngleLt (Real.pi / 3 + c) (hypercubePointSet G : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isMaxAngleLt_iff]
  intro x hx y hy z hz hxy hyz _
  rw [Finset.mem_coe, mem_hypercubePointSet] at hx hy hz
  rcases hx with ⟨F₁, hF₁, rfl⟩
  rcases hy with ⟨F₂, hF₂, rfl⟩
  rcases hz with ⟨F₃, hF₃, rfl⟩
  rcases hc_bound with hcos_le | hpi6
  · have hF₁₂ : F₁ ≠ F₂ := ne_of_apply_ne charVec hxy
    have hF₃₂ : F₃ ≠ F₂ := ne_of_apply_ne charVec hyz.symm
    have hcos_lt : Real.cos (Real.pi / 3 + c) <
        Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) :=
      hcos_le.trans_lt (cos_angle_charVec_gt hk hc.2
        (G.edge_card F₁ hF₁) (G.edge_card F₂ hF₂) (G.edge_card F₃ hF₃)
        (hG hF₁ hF₂ hF₁₂) (hG hF₃ hF₂ hF₃₂))
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hmem_target : Real.pi / 3 + c ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hmem_ang : ∠ (charVec F₁) (charVec F₂) (charVec F₃) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    by_contra hge
    push Not at hge
    have hle_cos : Real.cos (∠ (charVec F₁) (charVec F₂) (charVec F₃)) ≤
        Real.cos (Real.pi / 3 + c) :=
      Real.strictAntiOn_cos.antitoneOn hmem_target hmem_ang hge
    linarith
  · calc ∠ (charVec F₁) (charVec F₂) (charVec F₃)
        ≤ Real.pi / 2 := angle_charVec_le_pi_div_two F₁ F₂ F₃
      _ < Real.pi / 3 + c := by linarith

/-- Existence of a pointset in $\mathbb{R}^d$ of cardinality `#G.edges` with all angles strictly
less than $\pi / 3 + c$ from any $k$-uniform hypergraph $G$ on `Fin d` with pairwise intersections
strictly below $c k$, whenever $\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c)) \lor \pi / 6 < c$. -/
theorem exists_isMaxAngleLt_of_uniformHypergraph {d k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc_bound : Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      #S = #G.edges ∧ IsMaxAngleLt (Real.pi / 3 + c) (S : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨hypercubePointSet G, card_hypercubePointSet G,
    isMaxAngleLt_hypercubePointSet hk hc hc_bound G hG⟩

/-- Lower bound on $f_{\pi / 3 + c}(d)$ from a $k$-uniform hypergraph $G$ on `Fin d` with pairwise
edge intersections $< c k$, under
$\cos(\pi / 3 + c) \le (1 - 2 c) / (2 (1 - c)) \lor \pi / 6 < c$. -/
theorem card_edges_le_strictMaxAngleCard_of_uniformHypergraph {d k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc_bound : Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    #G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c) d := by
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [Real.pi_gt_three, hc.2]
  rw [← card_hypercubePointSet G]
  exact card_le_strictMaxAngleCard hpi (isMaxAngleLt_hypercubePointSet hk hc hc_bound G hG)

private lemma mem_Ioo_and_bound_of_mem_union {c : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) (47 / 100) ∪ Set.Ioo (Real.pi / 6) 1) :
    c ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c) := by
  rcases hc with hc_left | hc_right
  · exact ⟨⟨hc_left.1, by linarith [hc_left.2]⟩,
      Or.inl (cos_pi_div_three_add_le_hypercube_ratio hc_left)⟩
  · exact ⟨⟨by linarith [Real.pi_pos, hc_right.1], hc_right.2⟩, Or.inr hc_right.1⟩

/-- Unconditional hypercube-embedding angle bound on $(0, 47 / 100] \cup (\pi / 6, 1)$. -/
theorem isMaxAngleLt_hypercubePointSet_of_mem_union {d k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) (47 / 100) ∪ Set.Ioo (Real.pi / 6) 1)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    IsMaxAngleLt (Real.pi / 3 + c) (hypercubePointSet G : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hc_ioo, hc_bound⟩ := mem_Ioo_and_bound_of_mem_union hc
  exact isMaxAngleLt_hypercubePointSet hk hc_ioo hc_bound G hG

/-- Unconditional existence of a bounded-angle pointset of size `#G.edges` for all
$c \in (0, 47 / 100] \cup (\pi / 6, 1)$. -/
theorem exists_isMaxAngleLt_of_uniformHypergraph_of_mem_union {d k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) (47 / 100) ∪ Set.Ioo (Real.pi / 6) 1)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      #S = #G.edges ∧ IsMaxAngleLt (Real.pi / 3 + c) (S : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hc_ioo, hc_bound⟩ := mem_Ioo_and_bound_of_mem_union hc
  exact exists_isMaxAngleLt_of_uniformHypergraph hk hc_ioo hc_bound G hG

/-- Unconditional lower bound `#G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c) d` for all
$c \in (0, 47 / 100] \cup (\pi / 6, 1)$. -/
theorem card_edges_le_strictMaxAngleCard_of_uniformHypergraph_of_mem_union {d k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) (47 / 100) ∪ Set.Ioo (Real.pi / 6) 1)
    (G : TauCeti.UniformHypergraph k (Fin d))
    (hG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) :
    #G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c) d := by
  obtain ⟨hc_ioo, hc_bound⟩ := mem_Ioo_and_bound_of_mem_union hc
  exact card_edges_le_strictMaxAngleCard_of_uniformHypergraph hk hc_ioo hc_bound G hG

/-! ### Counterexample to the Characteristic-Vector Embedding at $c = 1 / 2$ -/

private def halfEdge₁ : Finset (Fin 91) :=
  (Finset.Ico 0 22 ∪ Finset.Ico 45 68).attachFin fun m hm ↦ by
    simp only [Finset.mem_union, Finset.mem_Ico] at hm; omega

private def halfEdge₂ : Finset (Fin 91) :=
  (Finset.Ico 0 45).attachFin fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega

private def halfEdge₃ : Finset (Fin 91) :=
  (Finset.Ico 22 44 ∪ Finset.Ico 68 91).attachFin fun m hm ↦ by
    simp only [Finset.mem_union, Finset.mem_Ico] at hm; omega

private lemma card_halfEdge₁ : #halfEdge₁ = 45 := by
  rw [halfEdge₁, Finset.card_attachFin, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; intro m hm₁ hm₂; simp only [Finset.mem_Ico] at hm₁ hm₂; omega

private lemma card_halfEdge₂ : #halfEdge₂ = 45 := by simp [halfEdge₂]

private lemma card_halfEdge₃ : #halfEdge₃ = 45 := by
  rw [halfEdge₃, Finset.card_attachFin, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; intro m hm₁ hm₂; simp only [Finset.mem_Ico] at hm₁ hm₂; omega

private lemma card_inter_halfEdge₁_halfEdge₂ : #(halfEdge₁ ∩ halfEdge₂) = 22 := by
  suffices halfEdge₁ ∩ halfEdge₂ =
      (Finset.Ico 0 22).attachFin (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega) by
    simp [this]
  ext i
  simp only [halfEdge₁, halfEdge₂, Finset.mem_inter, Finset.mem_attachFin, Finset.mem_union,
    Finset.mem_Ico]
  omega

private lemma card_inter_halfEdge₃_halfEdge₂ : #(halfEdge₃ ∩ halfEdge₂) = 22 := by
  suffices halfEdge₃ ∩ halfEdge₂ =
      (Finset.Ico 22 44).attachFin (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega) by
    simp [this]
  ext i
  simp only [halfEdge₃, halfEdge₂, Finset.mem_inter, Finset.mem_attachFin, Finset.mem_union,
    Finset.mem_Ico]
  omega

private lemma card_inter_halfEdge₁_halfEdge₃ : #(halfEdge₁ ∩ halfEdge₃) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [halfEdge₁, halfEdge₃, Finset.mem_inter, Finset.mem_attachFin, Finset.mem_union,
    Finset.mem_Ico] at hi
  omega

private lemma one_div_forty_six_lt_cos_pi_div_three_add_half :
    (1 / 46 : ℝ) < Real.cos (Real.pi / 3 + 1 / 2) := by
  rw [show Real.pi / 3 + 1 / 2 = Real.pi / 2 - (Real.pi / 6 - 1 / 2) by ring,
    Real.cos_pi_div_two_sub]
  let θ : ℝ := Real.pi / 6 - 1 / 2
  have hθ_lo : (235 / 10000 : ℝ) < θ := by dsimp [θ]; linarith [Real.pi_gt_d4]
  have hθ_hi : θ < 24 / 1000 := by dsimp [θ]; linarith [Real.pi_lt_d4]
  have hsin : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube (by linarith)
  have hθ2 : θ ^ 2 < (24 / 1000 : ℝ) ^ 2 := by nlinarith
  have hθ3 : θ ^ 3 < (24 / 1000 : ℝ) ^ 3 := by nlinarith
  linarith

/-- At $c = 1 / 2 \in (0, 1)$, $k = 45 \ge 1$, and $d = 91$, there exists a $3$-edge $45$-uniform
hypergraph $G$ on `Fin 91` whose distinct edges all satisfy $|F_i \cap F_j| \le 22 < (1 / 2) \cdot
45$, yet whose characteristic-vector image `hypercubePointSet G` determines an angle with cosine
$1 / 46 < \cos(\pi / 3 + 1 / 2)$ and hence fails `IsMaxAngleLt (Real.pi / 3 + 1 / 2)`. -/
theorem not_isMaxAngleLt_hypercubePointSet_half :
    ∃ G : TauCeti.UniformHypergraph 45 (Fin 91),
      #G.edges = 3 ∧
      (∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
        (#(F₁ ∩ F₂) : ℝ) < (1 / 2 : ℝ) * (45 : ℝ)) ∧
      ¬ IsMaxAngleLt (Real.pi / 3 + 1 / 2)
        (hypercubePointSet G : Set (EuclideanSpace ℝ (Fin 91))) := by
  have hne₁₂ : halfEdge₁ ≠ halfEdge₂ := fun h ↦ by
    have hc := card_inter_halfEdge₁_halfEdge₂; simp [h, card_halfEdge₂] at hc
  have hne₃₂ : halfEdge₃ ≠ halfEdge₂ := fun h ↦ by
    have hc := card_inter_halfEdge₃_halfEdge₂; simp [h, card_halfEdge₂] at hc
  have hne₁₃ : halfEdge₁ ≠ halfEdge₃ := fun h ↦ by
    have hc := card_inter_halfEdge₁_halfEdge₃; simp [h, card_halfEdge₃] at hc
  let G : TauCeti.UniformHypergraph 45 (Fin 91) :=
    { edges := {halfEdge₁, halfEdge₂, halfEdge₃}
      edge_card := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        exacts [card_halfEdge₁, card_halfEdge₂, card_halfEdge₃] }
  have hcardG : #G.edges = 3 := by
    dsimp [G]
    rw [Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Finset.card_pair hne₃₂.symm]
  have hinterG : ∀ ⦃F₁⦄, F₁ ∈ G.edges → ∀ ⦃F₂⦄, F₂ ∈ G.edges → F₁ ≠ F₂ →
      (#(F₁ ∩ F₂) : ℝ) < (1 / 2 : ℝ) * (45 : ℝ) := by
    intro F₁ hF₁ F₂ hF₂ hne
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hF₁ hF₂
    rcases hF₁ with rfl | rfl | rfl <;> rcases hF₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [card_inter_halfEdge₁_halfEdge₂]; norm_num
    · rw [card_inter_halfEdge₁_halfEdge₃]; norm_num
    · rw [Finset.inter_comm, card_inter_halfEdge₁_halfEdge₂]; norm_num
    · exact absurd rfl hne
    · rw [Finset.inter_comm, card_inter_halfEdge₃_halfEdge₂]; norm_num
    · rw [Finset.inter_comm, card_inter_halfEdge₁_halfEdge₃]; norm_num
    · rw [card_inter_halfEdge₃_halfEdge₂]; norm_num
    · exact absurd rfl hne
  refine ⟨G, hcardG, hinterG, fun hlt ↦ ?_⟩
  rw [isMaxAngleLt_iff] at hlt
  have hang_lt : ∠ (charVec halfEdge₁) (charVec halfEdge₂) (charVec halfEdge₃) <
      Real.pi / 3 + 1 / 2 :=
    hlt (by simp [G]) (by simp [G]) (by simp [G])
      (charVec_injective.ne hne₁₂) (charVec_injective.ne hne₃₂.symm) (charVec_injective.ne hne₁₃)
  have hd₁₂_sq : dist (charVec halfEdge₁) (charVec halfEdge₂) ^ 2 = 46 := by
    rw [dist_charVec_sq, card_halfEdge₁, card_halfEdge₂, card_inter_halfEdge₁_halfEdge₂]; norm_num
  have hd₃₂_sq : dist (charVec halfEdge₃) (charVec halfEdge₂) ^ 2 = 46 := by
    rw [dist_charVec_sq, card_halfEdge₃, card_halfEdge₂, card_inter_halfEdge₃_halfEdge₂]; norm_num
  have hd₁₃_sq : dist (charVec halfEdge₁) (charVec halfEdge₃) ^ 2 = 90 := by
    rw [dist_charVec_sq, card_halfEdge₁, card_halfEdge₃, card_inter_halfEdge₁_halfEdge₃]; norm_num
  have hd₁₂ : dist (charVec halfEdge₁) (charVec halfEdge₂) = √46 := by
    rw [← hd₁₂_sq, Real.sqrt_sq dist_nonneg]
  have hd₃₂ : dist (charVec halfEdge₃) (charVec halfEdge₂) = √46 := by
    rw [← hd₃₂_sq, Real.sqrt_sq dist_nonneg]
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (charVec halfEdge₁) (charVec halfEdge₂) (charVec halfEdge₃)
  simp only [← sq] at hlaw
  rw [hd₁₃_sq, hd₁₂_sq, hd₃₂_sq, hd₁₂, hd₃₂,
    show 2 * √46 * √46 = (92 : ℝ) by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num] at hlaw
  have hcos_gt : Real.cos (Real.pi / 3 + 1 / 2) <
      Real.cos (∠ (charVec halfEdge₁) (charVec halfEdge₂) (charVec halfEdge₃)) :=
    Real.strictAntiOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hang_lt
  linarith [one_div_forty_six_lt_cos_pi_div_three_add_half]

/-! ### Danzer–Grünbaum Acute-Pointset Bound and Unbounded-$\delta$ Counterexample -/

/-- Any subset $S \subseteq \mathbb{R}^d$ with all angles strictly less than $\alpha \le \pi / 2$
is an acute pointset (`EuclideanSpace.IsAcutePointSet`). -/
theorem IsMaxAngleLt.isAcutePointSet {α : ℝ} (hα : α ≤ Real.pi / 2) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLt α S) :
    EuclideanSpace.IsAcutePointSet S := by
  rw [isMaxAngleLt_iff] at hS
  rw [EuclideanSpace.isAcutePointSet_iff_hasAcuteAngleAt]
  intro u hu v hv w hw huv huw hvw
  rw [← EuclideanSpace.angle_lt_pi_div_two_iff_hasAcuteAngleAt]
  exact (hS hv hu hw huv.symm huw hvw).trans_le hα

/-- Any subset $S \subseteq \mathbb{R}^d$ with all angles at most $\alpha < \pi / 2$ is an acute
pointset (`EuclideanSpace.IsAcutePointSet`). -/
theorem IsMaxAngleLe.isAcutePointSet {α : ℝ} (hα : α < Real.pi / 2) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLe α S) :
    EuclideanSpace.IsAcutePointSet S :=
  (hS.isMaxAngleLt_of_lt hα).isAcutePointSet le_rfl

/-- By the Danzer–Grünbaum acute-pointset theorem, $f_\alpha(d) \le 2^d$ for every
$\alpha \le \pi / 2$ and every dimension $d$. -/
theorem strictMaxAngleCard_le_two_pow {α : ℝ} (hα : α ≤ Real.pi / 2) (d : ℕ) :
    strictMaxAngleCard α d ≤ 2 ^ d := by
  have hpi : α < Real.pi := by linarith [Real.pi_pos]
  exact (strictMaxAngleCard_le_iff hpi).mpr fun _ hS ↦ (hS.isAcutePointSet hα).card_le_two_pow

/-- By the Danzer–Grünbaum acute-pointset theorem, $g_\alpha(d) \le 2^d$ for every
$\alpha < \pi / 2$ and every dimension $d$. -/
theorem maxAngleCard_le_two_pow {α : ℝ} (hα : α < Real.pi / 2) (d : ℕ) :
    maxAngleCard α d ≤ 2 ^ d := by
  have hpi : α < Real.pi := by linarith [Real.pi_pos]
  exact (maxAngleCard_le_iff hpi).mpr fun _ hS ↦ (hS.isAcutePointSet hα).card_le_two_pow

/-- At $c = 1 / 2 \in (0, 1)$ and $\delta = 10 > 0$, every even dimension $d = 2 m$ ($m \ge 1$)
satisfies $f_{\pi / 3 + 1 / 2}(2 m) \le 2^{2 m} < (1 + (0.0094 - 10) \cdot (1 / 2))^{2 m}$, so the
eventual lower bound $(1 + (0.0094 - 10) \cdot (1 / 2))^d < f_{\pi / 3 + 1 / 2}(d)$ fails. -/
theorem not_eventually_strictMaxAngleCard_gt_half_ten :
    ¬ ∀ᶠ d : ℕ in Filter.atTop,
      (1 + (0.0094 - 10) * (1 / 2 : ℝ)) ^ d <
        (strictMaxAngleCard (Real.pi / 3 + 1 / 2) d : ℝ) := by
  intro hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := N + 1
  have hm_ge : N ≤ 2 * m := by omega
  have hspec := hN (2 * m) hm_ge
  have hα_le : Real.pi / 3 + 1 / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcard_le : (strictMaxAngleCard (Real.pi / 3 + 1 / 2) (2 * m) : ℝ) ≤
      (2 : ℝ) ^ (2 * m) := by
    exact_mod_cast strictMaxAngleCard_le_two_pow hα_le (2 * m)
  have hpow_gt : (2 : ℝ) ^ (2 * m) < (1 + (0.0094 - 10) * (1 / 2 : ℝ)) ^ (2 * m) := by
    rw [pow_mul, pow_mul]
    refine pow_lt_pow_left₀ ?_ (by norm_num) (by omega)
    norm_num
  linarith

/-- Without an upper bound on $\delta > 0$, the literal statement that for all $c \in (0, 1)$ and
all $\delta > 0$ one eventually has $(1 + (0.0094 - \delta) c)^d < f_{\pi / 3 + c}(d)$ is false,
as witnessed at $c = 1 / 2$ and $\delta = 10$. -/
theorem not_eventually_strictMaxAngleCard_gt_unbounded_delta :
    ¬ ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ δ > 0, ∀ᶠ d : ℕ in Filter.atTop,
      (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  intro h
  exact not_eventually_strictMaxAngleCard_gt_half_ten
    (h (1 / 2) (by norm_num) 10 (by norm_num))

end Papers.arxiv_2110_02415
