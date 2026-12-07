module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Yahya H. Ezzeldin,
   Christina Fragouli, "On optimal relay placement in directional networks", arXiv:2102.01174
   (v1), https://arxiv.org/abs/2102.01174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Linear Programs, and Cut-Set Duality for 1-2-1 Relay Networks

Formalizes Section II (System Model and Background) of Dogan, Ezzeldin, and Fragouli,
*On optimal relay placement in directional networks* (`arXiv:2102.01174v2`).

## Main definitions
- `point2D`, `srcPt`, `dstPt`, `twoRelayPos`, `projPos`, `symmPos`, `projectX`:
  2D Euclidean placements of the source, destination, and two relays in `EuclideanSpace ℝ (Fin 2)`.
- `exactLinkCap`, `linkCap`, `topoLinkCap`, `symmEll1`, `symmEll2`, `symmEll3`, `symmEll4`,
  `cStar`: path-loss point-to-point link capacities and target optimal capacity.
- `IsFeasibleP1`, `objP1`, `approxCapP1`: general `N`-relay flow LP P1 (Eq. (1)).
- `IsFeasibleP2`, `approxCapP2`: general `N`-relay cut-set LP P2 (Eq. (2)).
- `IsFeasibleSchedule3`, `cutD`, `cutE`, `cutF`, `cutG`, `minCut3`, `IsFeasibleP3`, `approxCapP3`:
  `2`-relay cut-set LP P3 (Eq. (3)).
- `IsFeasibleP4`, `rhsP4d`, `rhsP4f`, `rhsP4g`, `approxCapP4`:
  reduced symmetric LP P4 (Eq. (11)).

## Main results
- `isFeasibleP2_two_iff_isFeasibleP3`: exact specialization of P2 to `N = 2` gives P3.
- `approxCapP1_two_eq_approxCapP3`: constructive 4-node max-flow/min-cut equivalence between
  LP P1 (`N = 2`) and LP P3.
- `exists_optimal_P3`, `exists_optimal_P1_two`: compactness attainment of optimal solutions.
- `approxCapP3_mono`: monotonicity of approximate capacity in link capacities.
- `exactLinkCap_le_linkCap_add_one`: Remark 1 link-capacity log approximation bound.
-/

public section

namespace Papers.arxiv_2102_01174

open scoped BigOperators

/-! ### 1. 2D Euclidean Network Topologies -/

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma point2D_zero (x y : ℝ) : point2D x y 0 = x := by rfl

@[simp]
lemma point2D_one (x y : ℝ) : point2D x y 1 = y := by rfl

/-- Euclidean distance between two points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_point2D (x₁ y₁ x₂ y₂ : ℝ) :
    dist (point2D x₁ y₁) (point2D x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point2D, Real.dist_eq, sq_abs]

/-- Distance between two points on the horizontal axis `y = 0`. -/
theorem dist_point2D_zero (x₁ x₂ : ℝ) :
    dist (point2D x₁ 0) (point2D x₂ 0) = |x₁ - x₂| := by
  rw [dist_point2D]
  simp [Real.sqrt_sq_eq_abs]

/-- Orthogonal projection of a planar point onto the source-destination axis (`y = 0`). -/
noncomputable def projectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point2D (p 0) 0

@[simp]
lemma projectX_zero (p : EuclideanSpace ℝ (Fin 2)) : projectX p 0 = p 0 := by rfl

@[simp]
lemma projectX_one (p : EuclideanSpace ℝ (Fin 2)) : projectX p 1 = 0 := by rfl

/-- Projecting onto the horizontal axis never increases Euclidean distance. -/
theorem dist_projectX_le (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (projectX p) (projectX q) ≤ dist p q := by
  rw [projectX, projectX, dist_point2D_zero, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hsq : (p 0 - q 0) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    nlinarith [sq_nonneg (p 1 - q 1)]
  calc |p 0 - q 0|
      = Real.sqrt ((p 0 - q 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2) := by
        simp [Real.dist_eq, sq_abs]

/-- Source location `(0, 0)`. -/
noncomputable def srcPt : EuclideanSpace ℝ (Fin 2) := point2D 0 0

/-- Destination location `(d, 0)`. -/
noncomputable def dstPt (d : ℝ) : EuclideanSpace ℝ (Fin 2) := point2D d 0

/-- Node placement map for a 2-relay network with source `(0, 0)`, destination `(d, 0)`,
and relays at `p₁`, `p₂`. -/
noncomputable def twoRelayPos (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => srcPt
  | 1 => p₁
  | 2 => p₂
  | 3 => dstPt d

@[simp] lemma twoRelayPos_0 (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    twoRelayPos d p₁ p₂ 0 = point2D 0 0 := by rfl

@[simp] lemma twoRelayPos_1 (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    twoRelayPos d p₁ p₂ 1 = p₁ := by rfl

@[simp] lemma twoRelayPos_2 (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    twoRelayPos d p₁ p₂ 2 = p₂ := by rfl

@[simp] lemma twoRelayPos_3 (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    twoRelayPos d p₁ p₂ 3 = point2D d 0 := by rfl

/-- Projected 2-relay topology with relays at `(β₁ * d, 0)` and `((1 - β₂) * d, 0)`. -/
noncomputable def projPos (d β₁ β₂ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  twoRelayPos d (point2D (β₁ * d) 0) (point2D ((1 - β₂) * d) 0)

lemma projPos_def (d β₁ β₂ : ℝ) :
    projPos d β₁ β₂ = twoRelayPos d (point2D (β₁ * d) 0) (point2D ((1 - β₂) * d) 0) := by rfl

/-- Symmetric projected 2-relay topology with relays at `(β * d, 0)` and `((1 - β) * d, 0)`. -/
noncomputable def symmPos (d β : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  projPos d β β

lemma symmPos_def (d β : ℝ) : symmPos d β = projPos d β β := by rfl

/-! ### 2. Path-Loss Link Capacities -/

/-- Exact Gaussian path-loss link capacity `log₂(1 + γ / r ^ a)` (Eq. (4)). -/
noncomputable def exactLinkCap (γ a r : ℝ) : ℝ :=
  Real.logb 2 (1 + γ / r ^ a)

lemma exactLinkCap_def (γ a r : ℝ) :
    exactLinkCap γ a r = Real.logb 2 (1 + γ / r ^ a) := by rfl

/-- High-SNR approximate link capacity `log₂(γ / r ^ a)` (Eq. (4) and Remark 1). -/
noncomputable def linkCap (γ a r : ℝ) : ℝ :=
  Real.logb 2 (γ / r ^ a)

lemma linkCap_def (γ a r : ℝ) :
    linkCap γ a r = Real.logb 2 (γ / r ^ a) := by rfl

/-- Link capacity matrix `ℓ_{j,i} = linkCap γ a (dist (pos j) (pos i))` of a 2-relay topology. -/
noncomputable def topoLinkCap (γ a : ℝ) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (j i : Fin 4) : ℝ :=
  linkCap γ a (dist (pos j) (pos i))

lemma topoLinkCap_def (γ a : ℝ) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)) (j i : Fin 4) :
    topoLinkCap γ a pos j i = linkCap γ a (dist (pos j) (pos i)) := by rfl

/-- Exact link capacity matrix `log₂(1 + γ / d_{j,i}^a)` of a 2-relay topology. -/
noncomputable def exactTopoLinkCap (γ a : ℝ) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (j i : Fin 4) : ℝ :=
  exactLinkCap γ a (dist (pos j) (pos i))

lemma exactTopoLinkCap_def (γ a : ℝ) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)) (j i : Fin 4) :
    exactTopoLinkCap γ a pos j i = exactLinkCap γ a (dist (pos j) (pos i)) := by rfl

/-- Symmetric link capacity `ℓ₁ = log₂(γ / (β * d) ^ a)` (Eq. (7)). -/
noncomputable def symmEll1 (γ a d β : ℝ) : ℝ := linkCap γ a (β * d)

/-- Symmetric link capacity `ℓ₂ = log₂(γ / ((1 - β) * d) ^ a)` (Eq. (7)). -/
noncomputable def symmEll2 (γ a d β : ℝ) : ℝ := linkCap γ a ((1 - β) * d)

/-- Symmetric link capacity `ℓ₃ = log₂(γ / ((1 - 2 * β) * d) ^ a)` (Eq. (7)). -/
noncomputable def symmEll3 (γ a d β : ℝ) : ℝ := linkCap γ a ((1 - 2 * β) * d)

/-- Direct source-destination link capacity `ℓ₄ = log₂(γ / d ^ a)` (Eq. (7)). -/
noncomputable def symmEll4 (γ a d : ℝ) : ℝ := linkCap γ a d

/-- Target optimal approximate capacity `C⋆ = 2 * log₂(γ / d ^ a)` (Corollary 1). -/
noncomputable def cStar (γ a d : ℝ) : ℝ := 2 * linkCap γ a d

lemma symmEll1_def (γ a d β : ℝ) : symmEll1 γ a d β = linkCap γ a (β * d) := by rfl
lemma symmEll2_def (γ a d β : ℝ) : symmEll2 γ a d β = linkCap γ a ((1 - β) * d) := by rfl
lemma symmEll3_def (γ a d β : ℝ) : symmEll3 γ a d β = linkCap γ a ((1 - 2 * β) * d) := by rfl
lemma symmEll4_def (γ a d : ℝ) : symmEll4 γ a d = linkCap γ a d := by rfl
lemma cStar_def (γ a d : ℝ) : cStar γ a d = 2 * linkCap γ a d := by rfl

/-- `linkCap` is antitone in positive distance when `γ > 0` and `a > 0`. -/
theorem linkCap_antitone {γ a r₁ r₂ : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    linkCap γ a r₂ ≤ linkCap γ a r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  rw [linkCap_def, linkCap_def, Real.logb, Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left hγ.le (by positivity) (Real.rpow_le_rpow hr₁.le h12 ha.le)

/-- `linkCap` is strictly antitone in positive distance when `γ > 0` and `a > 0`. -/
theorem linkCap_strictAnti {γ a r₁ r₂ : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    linkCap γ a r₂ < linkCap γ a r₁ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  rw [linkCap_def, linkCap_def, Real.logb, Real.logb]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  apply Real.log_lt_log (by positivity)
  exact div_lt_div_of_pos_left hγ (by positivity) (Real.rpow_lt_rpow hr₁.le h12 ha)

/-- Positivity of `linkCap γ a r` when `γ / r ^ a > 1`. -/
theorem linkCap_pos {γ a r : ℝ} (h : 1 < γ / r ^ a) : 0 < linkCap γ a r := by
  rw [linkCap_def, Real.logb]
  exact div_pos (Real.log_pos h) (Real.log_pos (by norm_num))

/-- Remark 1 (Eq. at line 293): for `γ / r ^ a > 1`, `log₂(1 + γ / r ^ a) ≤ log₂(γ / r ^ a) + 1`. -/
theorem exactLinkCap_le_linkCap_add_one {γ a r : ℝ} (h : 1 < γ / r ^ a) :
    exactLinkCap γ a r ≤ linkCap γ a r + 1 := by
  set x := γ / r ^ a
  have hx : 1 < x := h
  have hpos : 0 < x := by linarith
  rw [exactLinkCap_def, linkCap_def, Real.logb, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (1 + x) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) hpos.ne'] at h1
  rw [div_le_iff₀ hlog2]
  have : (Real.log x / Real.log 2 + 1) * Real.log 2 = Real.log x + Real.log 2 := by
    field_simp
  linarith

/-- Stronger bound used under `γ / r ^ a ≥ 3`: the approximation error is `< 1/2` bit. -/
theorem exactLinkCap_le_linkCap_add_half {γ a r : ℝ} (h : 3 ≤ γ / r ^ a) :
    exactLinkCap γ a r ≤ linkCap γ a r + 1 / 2 := by
  set x := γ / r ^ a
  have hpos : 0 < x := by linarith
  rw [exactLinkCap_def, linkCap_def, Real.logb, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : (1 + x) ^ 2 ≤ 2 * x ^ 2 := by nlinarith
  have hlog : Real.log ((1 + x) ^ 2) ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_iff₀ hlog2]
  have : (Real.log x / Real.log 2 + 1 / 2) * Real.log 2 = Real.log x + Real.log 2 / 2 := by
    field_simp
  linarith

/-- Exact link capacity is always at least the approximate link capacity when `γ / r ^ a > 0`. -/
theorem linkCap_le_exactLinkCap {γ a r : ℝ} (h : 0 < γ / r ^ a) :
    linkCap γ a r ≤ exactLinkCap γ a r := by
  rw [linkCap_def, exactLinkCap_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log h (by linarith)) (Real.log_nonneg (by norm_num))

/-- Pairwise distances in `projPos d β₁ β₂` for `d > 0`, `β₁ > 0`, `β₂ > 0`, `β₁ + β₂ < 1`. -/
theorem dist_projPos_10 {d β₁ β₂ : ℝ} (hd : 0 < d) (hβ₁ : 0 < β₁) :
    dist (projPos d β₁ β₂ 1) (projPos d β₁ β₂ 0) = β₁ * d := by
  simp only [projPos, twoRelayPos_1, twoRelayPos_0, dist_point2D_zero, sub_zero]
  exact abs_of_pos (mul_pos hβ₁ hd)

theorem dist_projPos_20 {d β₁ β₂ : ℝ} (hd : 0 < d) (hβ₂ : β₂ < 1) :
    dist (projPos d β₁ β₂ 2) (projPos d β₁ β₂ 0) = (1 - β₂) * d := by
  simp only [projPos, twoRelayPos_2, twoRelayPos_0, dist_point2D_zero, sub_zero]
  exact abs_of_pos (mul_pos (by linarith) hd)

theorem dist_projPos_30 {d β₁ β₂ : ℝ} (hd : 0 < d) :
    dist (projPos d β₁ β₂ 3) (projPos d β₁ β₂ 0) = d := by
  simp only [projPos, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero, sub_zero]
  exact abs_of_pos hd

theorem dist_projPos_21 {d β₁ β₂ : ℝ} (hd : 0 < d) (hsum : β₁ + β₂ < 1) :
    dist (projPos d β₁ β₂ 2) (projPos d β₁ β₂ 1) = (1 - β₁ - β₂) * d := by
  simp only [projPos, twoRelayPos_2, twoRelayPos_1, dist_point2D_zero]
  have h : (1 - β₂) * d - β₁ * d = (1 - β₁ - β₂) * d := by ring
  rw [h]
  exact abs_of_pos (mul_pos (by linarith) hd)

theorem dist_projPos_12 {d β₁ β₂ : ℝ} (hd : 0 < d) (hsum : β₁ + β₂ < 1) :
    dist (projPos d β₁ β₂ 1) (projPos d β₁ β₂ 2) = (1 - β₁ - β₂) * d := by
  rw [dist_comm, dist_projPos_21 hd hsum]

theorem dist_projPos_31 {d β₁ β₂ : ℝ} (hd : 0 < d) (hβ₁ : β₁ < 1) :
    dist (projPos d β₁ β₂ 3) (projPos d β₁ β₂ 1) = (1 - β₁) * d := by
  simp only [projPos, twoRelayPos_3, twoRelayPos_1, dist_point2D_zero]
  have h : d - β₁ * d = (1 - β₁) * d := by ring
  rw [h]
  exact abs_of_pos (mul_pos (by linarith) hd)

theorem dist_projPos_32 {d β₁ β₂ : ℝ} (hd : 0 < d) (hβ₂ : 0 < β₂) :
    dist (projPos d β₁ β₂ 3) (projPos d β₁ β₂ 2) = β₂ * d := by
  simp only [projPos, twoRelayPos_3, twoRelayPos_2, dist_point2D_zero]
  have h : d - (1 - β₂) * d = β₂ * d := by ring
  rw [h]
  exact abs_of_pos (mul_pos hβ₂ hd)

/-- Link capacities of the symmetric topology `symmPos d β` match Eq. (7). -/
theorem topoLinkCap_symmPos_10 {γ a d β : ℝ} (hd : 0 < d) (hβ : 0 < β) :
    topoLinkCap γ a (symmPos d β) 1 0 = symmEll1 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_10 hd hβ, symmEll1_def]

theorem topoLinkCap_symmPos_32 {γ a d β : ℝ} (hd : 0 < d) (hβ : 0 < β) :
    topoLinkCap γ a (symmPos d β) 3 2 = symmEll1 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_32 hd hβ, symmEll1_def]

theorem topoLinkCap_symmPos_20 {γ a d β : ℝ} (hd : 0 < d) (hβ : β < 1 / 2) :
    topoLinkCap γ a (symmPos d β) 2 0 = symmEll2 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_20 hd (by linarith), symmEll2_def]

theorem topoLinkCap_symmPos_31 {γ a d β : ℝ} (hd : 0 < d) (hβ : β < 1 / 2) :
    topoLinkCap γ a (symmPos d β) 3 1 = symmEll2 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_31 hd (by linarith), symmEll2_def]

theorem topoLinkCap_symmPos_21 {γ a d β : ℝ} (hd : 0 < d) (hβ : β < 1 / 2) :
    topoLinkCap γ a (symmPos d β) 2 1 = symmEll3 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_21 hd (by linarith), symmEll3_def]
  ring_nf

theorem topoLinkCap_symmPos_12 {γ a d β : ℝ} (hd : 0 < d) (hβ : β < 1 / 2) :
    topoLinkCap γ a (symmPos d β) 1 2 = symmEll3 γ a d β := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_12 hd (by linarith), symmEll3_def]
  ring_nf

theorem topoLinkCap_symmPos_30 {γ a d β : ℝ} (hd : 0 < d) :
    topoLinkCap γ a (symmPos d β) 3 0 = symmEll4 γ a d := by
  rw [topoLinkCap_def, symmPos_def, dist_projPos_30 hd, symmEll4_def]

/-! ### 3. Linear Programs P1, P2, P3, and P4 -/

/-- Feasibility of schedule `lam` and flow `F` in the general `N`-relay LP P1 (Eq. (1)).
Entry `(j, i)` denotes the directed link from node `i` to node `j`. -/
def IsFeasibleP1 (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ)
    (lam F : Fin (N + 2) → Fin (N + 2) → ℝ) : Prop :=
  (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
    0 ≤ F j i ∧ F j i ≤ lam j i * ℓ j i) ∧
  (∀ i : Fin (N + 2), 1 ≤ i.val → i.val ≤ N →
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), F j i) =
    (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) => k.val ≤ N ∧ k ≠ i), F i k)) ∧
  (∀ i : Fin (N + 2), i.val ≤ N →
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), lam j i) ≤ 1) ∧
  (∀ j : Fin (N + 2), 1 ≤ j.val →
    (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) => i.val ≤ N ∧ i ≠ j), lam j i) ≤ 1) ∧
  (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
    0 ≤ lam j i)

lemma isFeasibleP1_iff (N : ℕ) (ℓ lam F : Fin (N + 2) → Fin (N + 2) → ℝ) :
    IsFeasibleP1 N ℓ lam F ↔
      (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
        0 ≤ F j i ∧ F j i ≤ lam j i * ℓ j i) ∧
      (∀ i : Fin (N + 2), 1 ≤ i.val → i.val ≤ N →
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), F j i) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) => k.val ≤ N ∧ k ≠ i), F i k)) ∧
      (∀ i : Fin (N + 2), i.val ≤ N →
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), lam j i) ≤ 1) ∧
      (∀ j : Fin (N + 2), 1 ≤ j.val →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) => i.val ≤ N ∧ i ≠ j), lam j i) ≤ 1) ∧
      (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
        0 ≤ lam j i) := Iff.rfl

/-- Objective function of LP P1: total flow arriving at destination node `N + 1`. -/
def objP1 (N : ℕ) (F : Fin (N + 2) → Fin (N + 2) → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => j.val ≤ N), F (Fin.last (N + 1)) j

lemma objP1_def (N : ℕ) (F : Fin (N + 2) → Fin (N + 2) → ℝ) :
    objP1 N F = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => j.val ≤ N),
      F (Fin.last (N + 1)) j := by rfl

/-- Approximate capacity defined by LP P1 (Eq. (1)). -/
noncomputable def approxCapP1 (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ lam F, IsFeasibleP1 N ℓ lam F ∧ objP1 N F = v}

lemma approxCapP1_def (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ) :
    approxCapP1 N ℓ = sSup {v : ℝ | ∃ lam F, IsFeasibleP1 N ℓ lam F ∧ objP1 N F = v} := by rfl

/-- Feasibility of `(lam, α)` in the general `N`-relay cut-set LP P2 (Eq. (2)). -/
def IsFeasibleP2 (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ)
    (lam : Fin (N + 2) → Fin (N + 2) → ℝ) (α : ℝ) : Prop :=
  (∀ i : Fin (N + 2), i.val ≤ N →
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), lam j i) ≤ 1) ∧
  (∀ j : Fin (N + 2), 1 ≤ j.val →
    (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) => i.val ≤ N ∧ i ≠ j), lam j i) ≤ 1) ∧
  (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
    0 ≤ lam j i) ∧
  (∀ Ω : Finset (Fin (N + 2)), (0 : Fin (N + 2)) ∈ Ω → Fin.last (N + 1) ∉ Ω →
    α ≤ ∑ i ∈ Ω, ∑ j ∈ Ωᶜ, lam j i * ℓ j i)

lemma isFeasibleP2_iff (N : ℕ) (ℓ lam : Fin (N + 2) → Fin (N + 2) → ℝ) (α : ℝ) :
    IsFeasibleP2 N ℓ lam α ↔
      (∀ i : Fin (N + 2), i.val ≤ N →
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 2) => 1 ≤ j.val ∧ j ≠ i), lam j i) ≤ 1) ∧
      (∀ j : Fin (N + 2), 1 ≤ j.val →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) => i.val ≤ N ∧ i ≠ j), lam j i) ≤ 1) ∧
      (∀ i : Fin (N + 2), i.val ≤ N → ∀ j : Fin (N + 2), 1 ≤ j.val → i ≠ j →
        0 ≤ lam j i) ∧
      (∀ Ω : Finset (Fin (N + 2)), (0 : Fin (N + 2)) ∈ Ω → Fin.last (N + 1) ∉ Ω →
        α ≤ ∑ i ∈ Ω, ∑ j ∈ Ωᶜ, lam j i * ℓ j i) := Iff.rfl

/-- Approximate capacity defined by cut-set LP P2 (Eq. (2)). -/
noncomputable def approxCapP2 (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ) : ℝ :=
  sSup {α : ℝ | ∃ lam, IsFeasibleP2 N ℓ lam α}

lemma approxCapP2_def (N : ℕ) (ℓ : Fin (N + 2) → Fin (N + 2) → ℝ) :
    approxCapP2 N ℓ = sSup {α : ℝ | ∃ lam, IsFeasibleP2 N ℓ lam α} := by rfl

/-- Schedule feasibility constraints `(P3a)-(P3c)` for the 2-relay network. -/
def IsFeasibleSchedule3 (lam : Fin 4 → Fin 4 → ℝ) : Prop :=
  lam 1 0 + lam 2 0 + lam 3 0 ≤ 1 ∧
  lam 2 1 + lam 3 1 ≤ 1 ∧
  lam 1 2 + lam 3 2 ≤ 1 ∧
  lam 1 0 + lam 1 2 ≤ 1 ∧
  lam 2 0 + lam 2 1 ≤ 1 ∧
  lam 3 0 + lam 3 1 + lam 3 2 ≤ 1 ∧
  0 ≤ lam 1 0 ∧ 0 ≤ lam 2 0 ∧ 0 ≤ lam 3 0 ∧
  0 ≤ lam 2 1 ∧ 0 ≤ lam 3 1 ∧ 0 ≤ lam 1 2 ∧ 0 ≤ lam 3 2

lemma isFeasibleSchedule3_iff (lam : Fin 4 → Fin 4 → ℝ) :
    IsFeasibleSchedule3 lam ↔
      lam 1 0 + lam 2 0 + lam 3 0 ≤ 1 ∧
      lam 2 1 + lam 3 1 ≤ 1 ∧
      lam 1 2 + lam 3 2 ≤ 1 ∧
      lam 1 0 + lam 1 2 ≤ 1 ∧
      lam 2 0 + lam 2 1 ≤ 1 ∧
      lam 3 0 + lam 3 1 + lam 3 2 ≤ 1 ∧
      0 ≤ lam 1 0 ∧ 0 ≤ lam 2 0 ∧ 0 ≤ lam 3 0 ∧
      0 ≤ lam 2 1 ∧ 0 ≤ lam 3 1 ∧ 0 ≤ lam 1 2 ∧ 0 ≤ lam 3 2 := Iff.rfl

/-- Cut `(P3d)` (`Ω = {0, 1, 2}`): `λ_{3,1}ℓ_{3,1} + λ_{3,2}ℓ_{3,2} + λ_{3,0}ℓ_{3,0}`. -/
def cutD (ℓ lam : Fin 4 → Fin 4 → ℝ) : ℝ :=
  lam 3 1 * ℓ 3 1 + lam 3 2 * ℓ 3 2 + lam 3 0 * ℓ 3 0

/-- Cut `(P3e)` (`Ω = {0}`): `λ_{1,0}ℓ_{1,0} + λ_{2,0}ℓ_{2,0} + λ_{3,0}ℓ_{3,0}`. -/
def cutE (ℓ lam : Fin 4 → Fin 4 → ℝ) : ℝ :=
  lam 1 0 * ℓ 1 0 + lam 2 0 * ℓ 2 0 + lam 3 0 * ℓ 3 0

/-- Cut `(P3f)` (`Ω = {0, 1}`):
`λ_{2,1}ℓ_{2,1} + λ_{3,1}ℓ_{3,1} + λ_{2,0}ℓ_{2,0} + λ_{3,0}ℓ_{3,0}`. -/
def cutF (ℓ lam : Fin 4 → Fin 4 → ℝ) : ℝ :=
  lam 2 1 * ℓ 2 1 + lam 3 1 * ℓ 3 1 + lam 2 0 * ℓ 2 0 + lam 3 0 * ℓ 3 0

/-- Cut `(P3g)` (`Ω = {0, 2}`):
`λ_{1,0}ℓ_{1,0} + λ_{3,2}ℓ_{3,2} + λ_{1,2}ℓ_{1,2} + λ_{3,0}ℓ_{3,0}`. -/
def cutG (ℓ lam : Fin 4 → Fin 4 → ℝ) : ℝ :=
  lam 1 0 * ℓ 1 0 + lam 3 2 * ℓ 3 2 + lam 1 2 * ℓ 1 2 + lam 3 0 * ℓ 3 0

lemma cutD_def (ℓ lam : Fin 4 → Fin 4 → ℝ) :
    cutD ℓ lam = lam 3 1 * ℓ 3 1 + lam 3 2 * ℓ 3 2 + lam 3 0 * ℓ 3 0 := by rfl

lemma cutE_def (ℓ lam : Fin 4 → Fin 4 → ℝ) :
    cutE ℓ lam = lam 1 0 * ℓ 1 0 + lam 2 0 * ℓ 2 0 + lam 3 0 * ℓ 3 0 := by rfl

lemma cutF_def (ℓ lam : Fin 4 → Fin 4 → ℝ) :
    cutF ℓ lam = lam 2 1 * ℓ 2 1 + lam 3 1 * ℓ 3 1 + lam 2 0 * ℓ 2 0 + lam 3 0 * ℓ 3 0 := by rfl

lemma cutG_def (ℓ lam : Fin 4 → Fin 4 → ℝ) :
    cutG ℓ lam = lam 1 0 * ℓ 1 0 + lam 3 2 * ℓ 3 2 + lam 1 2 * ℓ 1 2 + lam 3 0 * ℓ 3 0 := by rfl

/-- Minimum of the four cut values in LP P3 for a fixed schedule `lam`. -/
def minCut3 (ℓ lam : Fin 4 → Fin 4 → ℝ) : ℝ :=
  min (min (cutD ℓ lam) (cutE ℓ lam)) (min (cutF ℓ lam) (cutG ℓ lam))

lemma minCut3_def (ℓ lam : Fin 4 → Fin 4 → ℝ) :
    minCut3 ℓ lam = min (min (cutD ℓ lam) (cutE ℓ lam)) (min (cutF ℓ lam) (cutG ℓ lam)) := by rfl

/-- Feasibility of `(lam, α)` in LP P3 (Eq. (3)). -/
def IsFeasibleP3 (ℓ lam : Fin 4 → Fin 4 → ℝ) (α : ℝ) : Prop :=
  IsFeasibleSchedule3 lam ∧
  α ≤ cutD ℓ lam ∧ α ≤ cutE ℓ lam ∧ α ≤ cutF ℓ lam ∧ α ≤ cutG ℓ lam

lemma isFeasibleP3_iff (ℓ lam : Fin 4 → Fin 4 → ℝ) (α : ℝ) :
    IsFeasibleP3 ℓ lam α ↔
      IsFeasibleSchedule3 lam ∧
      α ≤ cutD ℓ lam ∧ α ≤ cutE ℓ lam ∧ α ≤ cutF ℓ lam ∧ α ≤ cutG ℓ lam := Iff.rfl

lemma isFeasibleP3_iff_minCut3 (ℓ lam : Fin 4 → Fin 4 → ℝ) (α : ℝ) :
    IsFeasibleP3 ℓ lam α ↔ IsFeasibleSchedule3 lam ∧ α ≤ minCut3 ℓ lam := by
  rw [isFeasibleP3_iff, minCut3_def]
  simp only [le_min_iff, and_assoc]

/-- Approximate capacity defined by LP P3 (Eq. (3)). -/
noncomputable def approxCapP3 (ℓ : Fin 4 → Fin 4 → ℝ) : ℝ :=
  sSup {α : ℝ | ∃ lam, IsFeasibleP3 ℓ lam α}

lemma approxCapP3_def (ℓ : Fin 4 → Fin 4 → ℝ) :
    approxCapP3 ℓ = sSup {α : ℝ | ∃ lam, IsFeasibleP3 ℓ lam α} := by rfl

/-- RHS of `(P4d)` and `(P4e)` in the reduced symmetric LP P4 (Eq. (11)). -/
def rhsP4d (ℓ₁ ℓ₂ lam₂ : ℝ) : ℝ := lam₂ * ℓ₂ + (1 - lam₂) * ℓ₁

/-- RHS of `(P4f)` in the reduced symmetric LP P4 (Eq. (11)). -/
def rhsP4f (ℓ₂ ℓ₃ lam₂ : ℝ) : ℝ := (1 - lam₂) * ℓ₃ + 2 * lam₂ * ℓ₂

/-- RHS of `(P4g)` in the reduced symmetric LP P4 (Eq. (11)). -/
def rhsP4g (ℓ₁ lam₂ : ℝ) : ℝ := 2 * (1 - lam₂) * ℓ₁

lemma rhsP4d_def (ℓ₁ ℓ₂ lam₂ : ℝ) : rhsP4d ℓ₁ ℓ₂ lam₂ = lam₂ * ℓ₂ + (1 - lam₂) * ℓ₁ := by rfl
lemma rhsP4f_def (ℓ₂ ℓ₃ lam₂ : ℝ) : rhsP4f ℓ₂ ℓ₃ lam₂ = (1 - lam₂) * ℓ₃ + 2 * lam₂ * ℓ₂ := by rfl
lemma rhsP4g_def (ℓ₁ lam₂ : ℝ) : rhsP4g ℓ₁ lam₂ = 2 * (1 - lam₂) * ℓ₁ := by rfl

/-- Feasibility of `(lam₁, lam₂, lam₃, α)` in LP P4 (Eq. (11)). -/
def IsFeasibleP4 (ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α : ℝ) : Prop :=
  lam₁ + lam₂ = 1 ∧ lam₂ + lam₃ = 1 ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ 0 ≤ lam₃ ∧
  α ≤ rhsP4d ℓ₁ ℓ₂ lam₂ ∧ α ≤ rhsP4f ℓ₂ ℓ₃ lam₂ ∧ α ≤ rhsP4g ℓ₁ lam₂

lemma isFeasibleP4_iff (ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α : ℝ) :
    IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α ↔
      lam₁ + lam₂ = 1 ∧ lam₂ + lam₃ = 1 ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ 0 ≤ lam₃ ∧
      α ≤ rhsP4d ℓ₁ ℓ₂ lam₂ ∧ α ≤ rhsP4f ℓ₂ ℓ₃ lam₂ ∧ α ≤ rhsP4g ℓ₁ lam₂ := Iff.rfl

/-- Approximate capacity defined by LP P4 (Eq. (11)). -/
noncomputable def approxCapP4 (ℓ₁ ℓ₂ ℓ₃ : ℝ) : ℝ :=
  sSup {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α}

lemma approxCapP4_def (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    approxCapP4 ℓ₁ ℓ₂ ℓ₃ =
      sSup {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α} := by rfl

/-! ### 4. Explicit `N = 2` Unfolding of P1 and Equivalence P1 ↔ P2 ↔ P3 -/

/-- Explicit characterization of `objP1 2 F`. -/
theorem objP1_two (F : Fin 4 → Fin 4 → ℝ) :
    objP1 2 F = F 3 0 + F 3 1 + F 3 2 := by
  rw [objP1_def]
  have hset : Finset.univ.filter (fun j : Fin 4 => j.val ≤ 2) = {0, 1, 2} := by decide
  rw [hset]
  simp only [Fin.last]
  norm_num
  ring

private lemma filter_out_0 :
    Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 0) = {1, 2, 3} := by decide

private lemma filter_out_1 :
    Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 1) = {2, 3} := by decide

private lemma filter_out_2 :
    Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 2) = {1, 3} := by decide

private lemma filter_in_1 :
    Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 1) = {0, 2} := by decide

private lemma filter_in_2 :
    Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 2) = {0, 1} := by decide

private lemma filter_in_3 :
    Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 3) = {0, 1, 2} := by decide

private lemma schedule_constraints_two_iff (lam : Fin 4 → Fin 4 → ℝ) :
    ((∀ i : Fin 4, i.val ≤ 2 →
        (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ i), lam j i) ≤ 1) ∧
     (∀ j : Fin 4, 1 ≤ j.val →
        (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ j), lam j i) ≤ 1) ∧
     (∀ i : Fin 4, i.val ≤ 2 → ∀ j : Fin 4, 1 ≤ j.val → i ≠ j → 0 ≤ lam j i)) ↔
    IsFeasibleSchedule3 lam := by
  rw [isFeasibleSchedule3_iff]
  constructor
  · rintro ⟨hTx, hRx, hnn⟩
    have hTx0 := hTx 0 (by decide)
    have hTx1 := hTx 1 (by decide)
    have hTx2 := hTx 2 (by decide)
    have hRx1 := hRx 1 (by decide)
    have hRx2 := hRx 2 (by decide)
    have hRx3 := hRx 3 (by decide)
    rw [filter_out_0] at hTx0
    rw [filter_out_1] at hTx1
    rw [filter_out_2] at hTx2
    rw [filter_in_1] at hRx1
    rw [filter_in_2] at hRx2
    rw [filter_in_3] at hRx3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hTx0 hTx1 hTx2 hRx1 hRx2 hRx3
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      hnn 0 (by decide) 1 (by decide) (by decide),
      hnn 0 (by decide) 2 (by decide) (by decide),
      hnn 0 (by decide) 3 (by decide) (by decide),
      hnn 1 (by decide) 2 (by decide) (by decide),
      hnn 1 (by decide) 3 (by decide) (by decide),
      hnn 2 (by decide) 1 (by decide) (by decide),
      hnn 2 (by decide) 3 (by decide) (by decide)⟩
  · rintro ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3, h10, h20, h30, h21, h31, h12, h32⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      fin_cases i <;> dsimp only at hi ⊢
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 0), lam j 0) ≤ 1
        rw [filter_out_0]; simp [Finset.sum_insert]; linarith
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 1), lam j 1) ≤ 1
        rw [filter_out_1]; simp [Finset.sum_insert]; linarith
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 2), lam j 2) ≤ 1
        rw [filter_out_2]; simp [Finset.sum_insert]; linarith
      · exact absurd hi (by decide)
    · intro j hj
      fin_cases j <;> dsimp only at hj ⊢
      · exact absurd hj (by decide)
      · change (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 1), lam 1 i) ≤ 1
        rw [filter_in_1]; simp [Finset.sum_insert]; linarith
      · change (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 2), lam 2 i) ≤ 1
        rw [filter_in_2]; simp [Finset.sum_insert]; linarith
      · change (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val ≤ 2 ∧ i ≠ 3), lam 3 i) ≤ 1
        rw [filter_in_3]; simp [Finset.sum_insert]; linarith
    · intro i hi j hj hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact absurd rfl hij
        | assumption

/-- Explicit 7-edge characterization of `IsFeasibleP1 2 ℓ lam F`. -/
theorem isFeasibleP1_two_iff (ℓ lam F : Fin 4 → Fin 4 → ℝ) :
    IsFeasibleP1 2 ℓ lam F ↔
      IsFeasibleSchedule3 lam ∧
      (0 ≤ F 1 0 ∧ F 1 0 ≤ lam 1 0 * ℓ 1 0) ∧
      (0 ≤ F 2 0 ∧ F 2 0 ≤ lam 2 0 * ℓ 2 0) ∧
      (0 ≤ F 3 0 ∧ F 3 0 ≤ lam 3 0 * ℓ 3 0) ∧
      (0 ≤ F 2 1 ∧ F 2 1 ≤ lam 2 1 * ℓ 2 1) ∧
      (0 ≤ F 3 1 ∧ F 3 1 ≤ lam 3 1 * ℓ 3 1) ∧
      (0 ≤ F 1 2 ∧ F 1 2 ≤ lam 1 2 * ℓ 1 2) ∧
      (0 ≤ F 3 2 ∧ F 3 2 ≤ lam 3 2 * ℓ 3 2) ∧
      F 2 1 + F 3 1 = F 1 0 + F 1 2 ∧
      F 1 2 + F 3 2 = F 2 0 + F 2 1 := by
  rw [isFeasibleP1_iff, ← schedule_constraints_two_iff]
  constructor
  · rintro ⟨hcap, hcons, hTx, hRx, hnn⟩
    have hc1 := hcons 1 (by decide) (by decide)
    have hc2 := hcons 2 (by decide) (by decide)
    rw [filter_out_1, filter_in_1] at hc1
    rw [filter_out_2, filter_in_2] at hc2
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at hc1 hc2
    exact ⟨⟨hTx, hRx, hnn⟩,
      hcap 0 (by decide) 1 (by decide) (by decide),
      hcap 0 (by decide) 2 (by decide) (by decide),
      hcap 0 (by decide) 3 (by decide) (by decide),
      hcap 1 (by decide) 2 (by decide) (by decide),
      hcap 1 (by decide) 3 (by decide) (by decide),
      hcap 2 (by decide) 1 (by decide) (by decide),
      hcap 2 (by decide) 3 (by decide) (by decide),
      hc1, hc2⟩
  · rintro ⟨⟨hTx, hRx, hnn⟩, h10, h20, h30, h21, h31, h12, h32, hc1, hc2⟩
    refine ⟨?_, ?_, hTx, hRx, hnn⟩
    · intro i hi j hj hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact absurd rfl hij
        | assumption
    · intro i hi1 hi2
      fin_cases i <;> dsimp only at hi1 hi2 ⊢
      · exact absurd hi1 (by decide)
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 1), F j 1) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin 4 => k.val ≤ 2 ∧ k ≠ 1), F 1 k)
        rw [filter_out_1, filter_in_1]
        simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, not_false_eq_true]
        exact hc1
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 1 ≤ j.val ∧ j ≠ 2), F j 2) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin 4 => k.val ≤ 2 ∧ k ≠ 2), F 2 k)
        rw [filter_out_2, filter_in_2]
        simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, not_false_eq_true]
        exact hc2
      · exact absurd hi2 (by decide)

/-- Exact equivalence between LP P2 specialized to `N = 2` and LP P3 (Eqs. (2)–(3)). -/
theorem isFeasibleP2_two_iff_isFeasibleP3 (ℓ lam : Fin 4 → Fin 4 → ℝ) (α : ℝ) :
    IsFeasibleP2 2 ℓ lam α ↔ IsFeasibleP3 ℓ lam α := by
  rw [isFeasibleP2_iff, isFeasibleP3_iff, ← schedule_constraints_two_iff]
  have hcut_iff :
      (∀ Ω : Finset (Fin 4), (0 : Fin 4) ∈ Ω → Fin.last 3 ∉ Ω →
        α ≤ ∑ i ∈ Ω, ∑ j ∈ Ωᶜ, lam j i * ℓ j i) ↔
      (α ≤ cutD ℓ lam ∧ α ≤ cutE ℓ lam ∧ α ≤ cutF ℓ lam ∧ α ≤ cutG ℓ lam) := by
    have hD : (∑ i ∈ ({0, 1, 2} : Finset (Fin 4)),
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 4))ᶜ, lam j i * ℓ j i) = cutD ℓ lam := by
      have hc : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
      rw [hc, cutD_def]
      simp [Finset.sum_insert]
      ring
    have hE : (∑ i ∈ ({0} : Finset (Fin 4)),
        ∑ j ∈ ({0} : Finset (Fin 4))ᶜ, lam j i * ℓ j i) = cutE ℓ lam := by
      have hc : ({0} : Finset (Fin 4))ᶜ = {1, 2, 3} := by decide
      rw [hc, cutE_def]
      simp [Finset.sum_insert]
      ring
    have hF : (∑ i ∈ ({0, 1} : Finset (Fin 4)),
        ∑ j ∈ ({0, 1} : Finset (Fin 4))ᶜ, lam j i * ℓ j i) = cutF ℓ lam := by
      have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
      rw [hc, cutF_def]
      simp [Finset.sum_insert]
      ring
    have hG : (∑ i ∈ ({0, 2} : Finset (Fin 4)),
        ∑ j ∈ ({0, 2} : Finset (Fin 4))ᶜ, lam j i * ℓ j i) = cutG ℓ lam := by
      have hc : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
      rw [hc, cutG_def]
      simp [Finset.sum_insert]
      ring
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hD]; exact h {0, 1, 2} (by decide) (by decide)
      · rw [← hE]; exact h {0} (by decide) (by decide)
      · rw [← hF]; exact h {0, 1} (by decide) (by decide)
      · rw [← hG]; exact h {0, 2} (by decide) (by decide)
    · rintro ⟨haD, haE, haF, haG⟩ Ω h0 h3
      have hcases : Ω = {0, 1, 2} ∨ Ω = {0} ∨ Ω = {0, 1} ∨ Ω = {0, 2} := by
        revert Ω h0 h3; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · rwa [hD]
      · rwa [hE]
      · rwa [hF]
      · rwa [hG]
  tauto

/-- For `N = 2`, the optimal values of LP P2 and LP P3 coincide. -/
theorem approxCapP2_two_eq_approxCapP3 (ℓ : Fin 4 → Fin 4 → ℝ) :
    approxCapP2 2 ℓ = approxCapP3 ℓ := by
  rw [approxCapP2_def, approxCapP3_def]
  congr 1
  ext α
  simp only [Set.mem_ofPred_eq, isFeasibleP2_two_iff_isFeasibleP3]

/-- Constructive 4-node Max-Flow = Min-Cut: for any nonnegative edge capacities `c`,
there exists a feasible flow with value equal to the minimum of the four cuts. -/
private lemma exists_flow_eq_minCut_four (c10 c20 c30 c21 c31 c12 c32 : ℝ)
    (h10 : 0 ≤ c10) (h20 : 0 ≤ c20) (h30 : 0 ≤ c30)
    (h21 : 0 ≤ c21) (h31 : 0 ≤ c31) (h12 : 0 ≤ c12) (h32 : 0 ≤ c32) :
    ∃ F : Fin 4 → Fin 4 → ℝ,
      (0 ≤ F 1 0 ∧ F 1 0 ≤ c10) ∧ (0 ≤ F 2 0 ∧ F 2 0 ≤ c20) ∧
      (0 ≤ F 3 0 ∧ F 3 0 ≤ c30) ∧ (0 ≤ F 2 1 ∧ F 2 1 ≤ c21) ∧
      (0 ≤ F 3 1 ∧ F 3 1 ≤ c31) ∧ (0 ≤ F 1 2 ∧ F 1 2 ≤ c12) ∧
      (0 ≤ F 3 2 ∧ F 3 2 ≤ c32) ∧
      F 2 1 + F 3 1 = F 1 0 + F 1 2 ∧
      F 1 2 + F 3 2 = F 2 0 + F 2 1 ∧
      F 3 0 + F 3 1 + F 3 2 =
        min (min (c31 + c32 + c30) (c10 + c20 + c30))
            (min (c21 + c31 + c20 + c30) (c10 + c32 + c12 + c30)) := by
  set a1 := min c10 c31
  set a2 := min c20 c32
  set b12 := max 0 (min (c10 - c31) (min c21 (c32 - c20)))
  set b21 := max 0 (min (c20 - c32) (min c12 (c31 - c10)))
  let F : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => a1 + b12
    | 2, 0 => a2 + b21
    | 3, 0 => c30
    | 2, 1 => b12
    | 3, 1 => a1 + b21
    | 1, 2 => b21
    | 3, 2 => a2 + b12
    | _, _ => 0
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [F]
    have ha1 : 0 ≤ a1 := le_min h10 h31
    have hb12 : 0 ≤ b12 := le_max_left _ _
    constructor
    · linarith
    · rcases le_total c10 c31 with h | h
      · have hb0 : b12 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
        have ha1' : a1 = c10 := min_eq_left h
        linarith
      · have ha1' : a1 = c31 := min_eq_right h
        have hb : b12 ≤ c10 - c31 := max_le (by linarith) (min_le_left _ _)
        linarith
  · simp only [F]
    have ha2 : 0 ≤ a2 := le_min h20 h32
    have hb21 : 0 ≤ b21 := le_max_left _ _
    constructor
    · linarith
    · rcases le_total c20 c32 with h | h
      · have hb0 : b21 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
        have ha2' : a2 = c20 := min_eq_left h
        linarith
      · have ha2' : a2 = c32 := min_eq_right h
        have hb : b21 ≤ c20 - c32 := max_le (by linarith) (min_le_left _ _)
        linarith
  · simp only [F]; exact ⟨h30, le_rfl⟩
  · simp only [F]
    exact ⟨le_max_left _ _, max_le h21 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  · simp only [F]
    have ha1 : 0 ≤ a1 := le_min h10 h31
    have hb21 : 0 ≤ b21 := le_max_left _ _
    constructor
    · linarith
    · rcases le_total c10 c31 with h | h
      · have ha1' : a1 = c10 := min_eq_left h
        have hb : b21 ≤ c31 - c10 :=
          max_le (by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · have hb0 : b21 = 0 :=
          max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
        have ha1' : a1 = c31 := min_eq_right h
        linarith
  · simp only [F]
    exact ⟨le_max_left _ _, max_le h12 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  · simp only [F]
    have ha2 : 0 ≤ a2 := le_min h20 h32
    have hb12 : 0 ≤ b12 := le_max_left _ _
    constructor
    · linarith
    · rcases le_total c20 c32 with h | h
      · have ha2' : a2 = c20 := min_eq_left h
        have hb : b12 ≤ c32 - c20 :=
          max_le (by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · have hb0 : b12 = 0 :=
          max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
        have ha2' : a2 = c32 := min_eq_right h
        linarith
  · simp only [F]; ring
  · simp only [F]; ring
  · simp only [F]
    rcases le_total c10 c31 with h1 | h1 <;> rcases le_total c20 c32 with h2 | h2
    · have ha1 : a1 = c10 := min_eq_left h1
      have ha2 : a2 = c20 := min_eq_left h2
      have hb12 : b12 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      have hb21 : b21 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      rw [ha1, ha2, hb12, hb21]
      apply le_antisymm
      · simp only [le_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
    · have ha1 : a1 = c10 := min_eq_left h1
      have ha2 : a2 = c32 := min_eq_right h2
      have hb12 : b12 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      have hb21 : b21 = min (c20 - c32) (min c12 (c31 - c10)) :=
        max_eq_right (le_min (by linarith) (le_min h12 (by linarith)))
      rw [ha1, ha2, hb12, hb21]
      apply le_antisymm
      · simp only [le_min_iff]
        have hm1 : min (c20 - c32) (min c12 (c31 - c10)) ≤ c20 - c32 := min_le_left _ _
        have hm2 : min (c20 - c32) (min c12 (c31 - c10)) ≤ c12 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : min (c20 - c32) (min c12 (c31 - c10)) ≤ c31 - c10 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases le_total (c20 - c32) (min c12 (c31 - c10)) with hm | hm
        · rw [min_eq_left hm]
          exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
        · rw [min_eq_right hm]
          rcases le_total c12 (c31 - c10) with hm' | hm'
          · rw [min_eq_left hm']
            exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
          · rw [min_eq_right hm']
            exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
    · have ha1 : a1 = c31 := min_eq_right h1
      have ha2 : a2 = c20 := min_eq_left h2
      have hb21 : b21 = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      have hb12 : b12 = min (c10 - c31) (min c21 (c32 - c20)) :=
        max_eq_right (le_min (by linarith) (le_min h21 (by linarith)))
      rw [ha1, ha2, hb12, hb21]
      apply le_antisymm
      · simp only [le_min_iff]
        have hm1 : min (c10 - c31) (min c21 (c32 - c20)) ≤ c10 - c31 := min_le_left _ _
        have hm2 : min (c10 - c31) (min c21 (c32 - c20)) ≤ c21 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : min (c10 - c31) (min c21 (c32 - c20)) ≤ c32 - c20 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases le_total (c10 - c31) (min c21 (c32 - c20)) with hm | hm
        · rw [min_eq_left hm]
          exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
        · rw [min_eq_right hm]
          rcases le_total c21 (c32 - c20) with hm' | hm'
          · rw [min_eq_left hm']
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
          · rw [min_eq_right hm']
            exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
    · have ha1 : a1 = c31 := min_eq_right h1
      have ha2 : a2 = c32 := min_eq_right h2
      have hb12 : b12 = 0 :=
        max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
      have hb21 : b21 = 0 :=
        max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
      rw [ha1, ha2, hb12, hb21]
      apply le_antisymm
      · simp only [le_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))

/-- Weak duality: any feasible P1 flow for `N = 2` has value at most `minCut3 ℓ lam`. -/
theorem objP1_two_le_minCut3 {ℓ lam F : Fin 4 → Fin 4 → ℝ} (hF : IsFeasibleP1 2 ℓ lam F) :
    objP1 2 F ≤ minCut3 ℓ lam := by
  rw [isFeasibleP1_two_iff] at hF
  rcases hF with ⟨_, h10, h20, h30, h21, h31, h12, h32, hc1, hc2⟩
  rw [objP1_two, minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
  simp only [le_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For any feasible schedule `lam` of LP P3 with `lam j i * ℓ j i ≥ 0` on all 7 links,
there exists a feasible P1 flow achieving `minCut3 ℓ lam`. -/
theorem exists_flow_P1_of_schedule3 {ℓ lam : Fin 4 → Fin 4 → ℝ}
    (hlam : IsFeasibleSchedule3 lam)
    (h10 : 0 ≤ lam 1 0 * ℓ 1 0) (h20 : 0 ≤ lam 2 0 * ℓ 2 0) (h30 : 0 ≤ lam 3 0 * ℓ 3 0)
    (h21 : 0 ≤ lam 2 1 * ℓ 2 1) (h31 : 0 ≤ lam 3 1 * ℓ 3 1)
    (h12 : 0 ≤ lam 1 2 * ℓ 1 2) (h32 : 0 ≤ lam 3 2 * ℓ 3 2) :
    ∃ F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = minCut3 ℓ lam := by
  obtain ⟨F, hF10, hF20, hF30, hF21, hF31, hF12, hF32, hc1, hc2, hval⟩ :=
    exists_flow_eq_minCut_four (lam 1 0 * ℓ 1 0) (lam 2 0 * ℓ 2 0) (lam 3 0 * ℓ 3 0)
      (lam 2 1 * ℓ 2 1) (lam 3 1 * ℓ 3 1) (lam 1 2 * ℓ 1 2) (lam 3 2 * ℓ 3 2)
      h10 h20 h30 h21 h31 h12 h32
  refine ⟨F, ?_, ?_⟩
  · rw [isFeasibleP1_two_iff]
    exact ⟨hlam, hF10, hF20, hF30, hF21, hF31, hF12, hF32, hc1, hc2⟩
  · rw [objP1_two, minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
    exact hval

/-- Zeroing out activation times on links with negative capacity preserves schedule feasibility
and does not decrease `minCut3 ℓ lam`. -/
private lemma zero_neg_links_schedule {ℓ lam : Fin 4 → Fin 4 → ℝ}
    (hlam : IsFeasibleSchedule3 lam) :
    ∃ lam', IsFeasibleSchedule3 lam' ∧ minCut3 ℓ lam ≤ minCut3 ℓ lam' ∧
      0 ≤ lam' 1 0 * ℓ 1 0 ∧ 0 ≤ lam' 2 0 * ℓ 2 0 ∧ 0 ≤ lam' 3 0 * ℓ 3 0 ∧
      0 ≤ lam' 2 1 * ℓ 2 1 ∧ 0 ≤ lam' 3 1 * ℓ 3 1 ∧
      0 ≤ lam' 1 2 * ℓ 1 2 ∧ 0 ≤ lam' 3 2 * ℓ 3 2 := by
  let lam' : Fin 4 → Fin 4 → ℝ := fun j i => if 0 ≤ ℓ j i then lam j i else 0
  have hle : ∀ j i, 0 ≤ lam j i → lam' j i ≤ lam j i := fun j i h => by
    simp only [lam']; split_ifs <;> linarith
  have hnn : ∀ j i, 0 ≤ lam j i → 0 ≤ lam' j i := fun j i h => by
    simp only [lam']; split_ifs <;> linarith
  have hprod_le : ∀ j i, 0 ≤ lam j i → lam j i * ℓ j i ≤ lam' j i * ℓ j i := fun j i h => by
    simp only [lam']
    split_ifs with hℓ
    · exact le_rfl
    · have : ℓ j i < 0 := lt_of_not_ge hℓ
      nlinarith
  have hprod_nn : ∀ j i, 0 ≤ lam j i → 0 ≤ lam' j i * ℓ j i := fun j i h => by
    simp only [lam']
    split_ifs with hℓ
    · exact mul_nonneg h hℓ
    · simp
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3, h10, h20, h30, h21, h31, h12, h32⟩
  refine ⟨lam', ?_, ?_, hprod_nn 1 0 h10, hprod_nn 2 0 h20, hprod_nn 3 0 h30,
    hprod_nn 2 1 h21, hprod_nn 3 1 h31, hprod_nn 1 2 h12, hprod_nn 3 2 h32⟩
  · rw [isFeasibleSchedule3_iff]
    exact ⟨by linarith [hle 1 0 h10, hle 2 0 h20, hle 3 0 h30],
      by linarith [hle 2 1 h21, hle 3 1 h31],
      by linarith [hle 1 2 h12, hle 3 2 h32],
      by linarith [hle 1 0 h10, hle 1 2 h12],
      by linarith [hle 2 0 h20, hle 2 1 h21],
      by linarith [hle 3 0 h30, hle 3 1 h31, hle 3 2 h32],
      hnn 1 0 h10, hnn 2 0 h20, hnn 3 0 h30,
      hnn 2 1 h21, hnn 3 1 h31, hnn 1 2 h12, hnn 3 2 h32⟩
  · rw [minCut3_def, minCut3_def]
    have hD : cutD ℓ lam ≤ cutD ℓ lam' := by
      rw [cutD_def, cutD_def]
      linarith [hprod_le 3 1 h31, hprod_le 3 2 h32, hprod_le 3 0 h30]
    have hE : cutE ℓ lam ≤ cutE ℓ lam' := by
      rw [cutE_def, cutE_def]
      linarith [hprod_le 1 0 h10, hprod_le 2 0 h20, hprod_le 3 0 h30]
    have hF : cutF ℓ lam ≤ cutF ℓ lam' := by
      rw [cutF_def, cutF_def]
      linarith [hprod_le 2 1 h21, hprod_le 3 1 h31, hprod_le 2 0 h20, hprod_le 3 0 h30]
    have hG : cutG ℓ lam ≤ cutG ℓ lam' := by
      rw [cutG_def, cutG_def]
      linarith [hprod_le 1 0 h10, hprod_le 3 2 h32, hprod_le 1 2 h12, hprod_le 3 0 h30]
    exact min_le_min (min_le_min hD hE) (min_le_min hF hG)

/-- The feasible set of LP P3 is nonempty and bounded above. -/
theorem bddAbove_feasibleP3 (ℓ : Fin 4 → Fin 4 → ℝ) :
    BddAbove {α : ℝ | ∃ lam, IsFeasibleP3 ℓ lam α} := by
  refine ⟨max 0 (ℓ 3 1) + max 0 (ℓ 3 2) + max 0 (ℓ 3 0), ?_⟩
  rintro α ⟨lam, hlam, hD, -, -, -⟩
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨-, -, -, -, -, hRx3, -, -, h30, -, h31, -, h32⟩
  rw [cutD_def] at hD
  have h1 : lam 3 1 * ℓ 3 1 ≤ max 0 (ℓ 3 1) := by
    calc lam 3 1 * ℓ 3 1 ≤ lam 3 1 * max 0 (ℓ 3 1) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) h31
      _ ≤ 1 * max 0 (ℓ 3 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
      _ = max 0 (ℓ 3 1) := one_mul _
  have h2 : lam 3 2 * ℓ 3 2 ≤ max 0 (ℓ 3 2) := by
    calc lam 3 2 * ℓ 3 2 ≤ lam 3 2 * max 0 (ℓ 3 2) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) h32
      _ ≤ 1 * max 0 (ℓ 3 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
      _ = max 0 (ℓ 3 2) := one_mul _
  have h3 : lam 3 0 * ℓ 3 0 ≤ max 0 (ℓ 3 0) := by
    calc lam 3 0 * ℓ 3 0 ≤ lam 3 0 * max 0 (ℓ 3 0) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) h30
      _ ≤ 1 * max 0 (ℓ 3 0) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
      _ = max 0 (ℓ 3 0) := one_mul _
  linarith

/-- The zero schedule is feasible for LP P3 with `α = 0`. -/
theorem zero_isFeasibleP3 (ℓ : Fin 4 → Fin 4 → ℝ) :
    IsFeasibleP3 ℓ (fun _ _ => 0) 0 := by
  rw [isFeasibleP3_iff, isFeasibleSchedule3_iff, cutD_def, cutE_def, cutF_def, cutG_def]
  norm_num

/-- The zero schedule and zero flow are feasible for LP P1 (`N = 2`) with objective `0`. -/
theorem zero_isFeasibleP1_two (ℓ : Fin 4 → Fin 4 → ℝ) :
    IsFeasibleP1 2 ℓ (fun _ _ => 0) (fun _ _ => 0) := by
  rw [isFeasibleP1_two_iff, isFeasibleSchedule3_iff]
  norm_num

/-- Every feasible P3 value is at most `approxCapP3 ℓ`. -/
theorem le_approxCapP3 {ℓ lam : Fin 4 → Fin 4 → ℝ} {α : ℝ} (h : IsFeasibleP3 ℓ lam α) :
    α ≤ approxCapP3 ℓ :=
  le_csSup (bddAbove_feasibleP3 ℓ) ⟨lam, h⟩

/-- Every feasible schedule has `minCut3 ℓ lam ≤ approxCapP3 ℓ`. -/
theorem minCut3_le_approxCapP3 {ℓ lam : Fin 4 → Fin 4 → ℝ} (h : IsFeasibleSchedule3 lam) :
    minCut3 ℓ lam ≤ approxCapP3 ℓ :=
  le_approxCapP3 ((isFeasibleP3_iff_minCut3 ℓ lam (minCut3 ℓ lam)).2 ⟨h, le_rfl⟩)

/-- Upper-bounding `approxCapP3 ℓ` by bounding `minCut3 ℓ lam` over all feasible schedules. -/
theorem approxCapP3_le_of_forall {ℓ : Fin 4 → Fin 4 → ℝ} {M : ℝ}
    (h : ∀ lam, IsFeasibleSchedule3 lam → minCut3 ℓ lam ≤ M) :
    approxCapP3 ℓ ≤ M := by
  rw [approxCapP3_def]
  have hne : {α : ℝ | ∃ lam, IsFeasibleP3 ℓ lam α}.Nonempty :=
    ⟨0, fun _ _ => 0, zero_isFeasibleP3 ℓ⟩
  apply csSup_le hne
  rintro α ⟨lam, hlam⟩
  rw [isFeasibleP3_iff_minCut3] at hlam
  exact le_trans hlam.2 (h lam hlam.1)

/-- Compactness attainment: there exists an optimal schedule `lam` achieving `approxCapP3 ℓ`. -/
theorem exists_optimal_P3 (ℓ : Fin 4 → Fin 4 → ℝ) :
    ∃ lam, IsFeasibleSchedule3 lam ∧ minCut3 ℓ lam = approxCapP3 ℓ := by
  let enc : (Fin 7 → ℝ) → (Fin 4 → Fin 4 → ℝ) := fun v j i =>
    match j, i with
    | 1, 0 => v 0
    | 2, 0 => v 1
    | 3, 0 => v 2
    | 2, 1 => v 3
    | 3, 1 => v 4
    | 1, 2 => v 5
    | 3, 2 => v 6
    | _, _ => 0
  let S : Set (Fin 7 → ℝ) := {v | IsFeasibleSchedule3 (enc v)}
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin 7 => Set.Icc (0 : ℝ) 1) := by
    intro v hv i _
    change IsFeasibleSchedule3 (enc v) at hv
    rw [isFeasibleSchedule3_iff] at hv
    simp only [enc] at hv
    rcases hv with ⟨hTx0, hTx1, hTx2, -, -, -, h0, h1, h2, h3, h4, h5, h6⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Set.mem_Icc]
    · exact ⟨h0, by linarith⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨h2, by linarith⟩
    · exact ⟨h3, by linarith⟩
    · exact ⟨h4, by linarith⟩
    · exact ⟨h5, by linarith⟩
    · exact ⟨h6, by linarith⟩
  have hS_closed : IsClosed S := by
    have hEq : S =
        {v : Fin 7 → ℝ | v 0 + v 1 + v 2 ≤ 1} ∩
        {v | v 3 + v 4 ≤ 1} ∩ {v | v 5 + v 6 ≤ 1} ∩
        {v | v 0 + v 5 ≤ 1} ∩ {v | v 1 + v 3 ≤ 1} ∩
        {v | v 2 + v 4 + v 6 ≤ 1} ∩
        {v | 0 ≤ v 0} ∩ {v | 0 ≤ v 1} ∩ {v | 0 ≤ v 2} ∩
        {v | 0 ≤ v 3} ∩ {v | 0 ≤ v 4} ∩ {v | 0 ≤ v 5} ∩ {v | 0 ≤ v 6} := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, isFeasibleSchedule3_iff, enc]
      tauto
    rw [hEq]
    repeat apply IsClosed.inter
    all_goals
      first
      | exact isClosed_le (by fun_prop) continuous_const
      | exact isClosed_le continuous_const (by fun_prop)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    change IsFeasibleSchedule3 (enc 0)
    rw [isFeasibleSchedule3_iff]
    simp [enc]
  have hcont : Continuous (fun v : Fin 7 → ℝ => minCut3 ℓ (enc v)) := by
    simp only [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def, enc]
    fun_prop
  obtain ⟨v₀, hv₀S, hv₀max⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  refine ⟨enc v₀, hv₀S, le_antisymm (minCut3_le_approxCapP3 hv₀S) ?_⟩
  apply approxCapP3_le_of_forall
  intro lam hlam
  let v : Fin 7 → ℝ := ![lam 1 0, lam 2 0, lam 3 0, lam 2 1, lam 3 1, lam 1 2, lam 3 2]
  have hvS : v ∈ S := by
    change IsFeasibleSchedule3 (enc v)
    rw [isFeasibleSchedule3_iff] at hlam ⊢
    simpa [enc, v] using hlam
  have heq : minCut3 ℓ lam = minCut3 ℓ (enc v) := by
    simp [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def, enc, v]
  rw [heq]
  exact hv₀max hvS

/-- Exact equivalence of LP P1 (`N = 2`) and LP P3 (constructive 4-node Max-Flow = Min-Cut). -/
theorem approxCapP1_two_eq_approxCapP3 (ℓ : Fin 4 → Fin 4 → ℝ) :
    approxCapP1 2 ℓ = approxCapP3 ℓ := by
  have hne1 : {v : ℝ | ∃ lam F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = v}.Nonempty :=
    ⟨0, fun _ _ => 0, fun _ _ => 0, zero_isFeasibleP1_two ℓ, by simp [objP1_two]⟩
  have hbdd1 : BddAbove {v : ℝ | ∃ lam F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = v} := by
    refine ⟨approxCapP3 ℓ, ?_⟩
    rintro v ⟨lam, F, hF, rfl⟩
    have hlam : IsFeasibleSchedule3 lam := (isFeasibleP1_two_iff ℓ lam F).1 hF |>.1
    exact le_trans (objP1_two_le_minCut3 hF) (minCut3_le_approxCapP3 hlam)
  apply le_antisymm
  · rw [approxCapP1_def]
    apply csSup_le hne1
    rintro v ⟨lam, F, hF, rfl⟩
    have hlam : IsFeasibleSchedule3 lam := (isFeasibleP1_two_iff ℓ lam F).1 hF |>.1
    exact le_trans (objP1_two_le_minCut3 hF) (minCut3_le_approxCapP3 hlam)
  · obtain ⟨lam, hlam, hopt⟩ := exists_optimal_P3 ℓ
    obtain ⟨lam', hlam', hle, h10, h20, h30, h21, h31, h12, h32⟩ :=
      zero_neg_links_schedule hlam
    obtain ⟨F, hF, hobj⟩ :=
      exists_flow_P1_of_schedule3 hlam' h10 h20 h30 h21 h31 h12 h32
    rw [← hopt]
    calc minCut3 ℓ lam
        ≤ minCut3 ℓ lam' := hle
      _ = objP1 2 F := hobj.symm
      _ ≤ approxCapP1 2 ℓ := le_csSup hbdd1 ⟨lam', F, hF, rfl⟩

/-- Compactness attainment for LP P1 (`N = 2`): there exists an optimal pair `(lam, F)`. -/
theorem exists_optimal_P1_two (ℓ : Fin 4 → Fin 4 → ℝ) :
    ∃ lam F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = approxCapP1 2 ℓ := by
  obtain ⟨lam, hlam, hopt⟩ := exists_optimal_P3 ℓ
  obtain ⟨lam', hlam', hle, h10, h20, h30, h21, h31, h12, h32⟩ :=
    zero_neg_links_schedule hlam
  obtain ⟨F, hF, hobj⟩ :=
    exists_flow_P1_of_schedule3 hlam' h10 h20 h30 h21 h31 h12 h32
  refine ⟨lam', F, hF, ?_⟩
  rw [hobj, approxCapP1_two_eq_approxCapP3]
  exact le_antisymm (minCut3_le_approxCapP3 hlam') (hopt ▸ hle)

/-- Every feasible P1 flow for `N = 2` has value at most `approxCapP1 2 ℓ`. -/
theorem objP1_two_le_approxCapP1 {ℓ lam F : Fin 4 → Fin 4 → ℝ}
    (hF : IsFeasibleP1 2 ℓ lam F) :
    objP1 2 F ≤ approxCapP1 2 ℓ := by
  rw [approxCapP1_two_eq_approxCapP3]
  have hlam : IsFeasibleSchedule3 lam := (isFeasibleP1_two_iff ℓ lam F).1 hF |>.1
  exact le_trans (objP1_two_le_minCut3 hF) (minCut3_le_approxCapP3 hlam)

/-- Monotonicity of `approxCapP3` in the 7 directed link capacities. -/
theorem approxCapP3_mono {ℓ ℓ' : Fin 4 → Fin 4 → ℝ}
    (h10 : ℓ 1 0 ≤ ℓ' 1 0) (h20 : ℓ 2 0 ≤ ℓ' 2 0) (h30 : ℓ 3 0 ≤ ℓ' 3 0)
    (h21 : ℓ 2 1 ≤ ℓ' 2 1) (h31 : ℓ 3 1 ≤ ℓ' 3 1)
    (h12 : ℓ 1 2 ≤ ℓ' 1 2) (h32 : ℓ 3 2 ≤ ℓ' 3 2) :
    approxCapP3 ℓ ≤ approxCapP3 ℓ' := by
  apply approxCapP3_le_of_forall
  intro lam hlam
  have hnn := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hnn with ⟨-, -, -, -, -, -, ha10, ha20, ha30, ha21, ha31, ha12, ha32⟩
  have hle : minCut3 ℓ lam ≤ minCut3 ℓ' lam := by
    rw [minCut3_def, minCut3_def, cutD_def, cutD_def, cutE_def, cutE_def,
      cutF_def, cutF_def, cutG_def, cutG_def]
    gcongr
  exact le_trans hle (minCut3_le_approxCapP3 hlam)

/-- Remark 1 capacity gap for `N = 2`: under `γ / d_{j,i}^a ≥ 3` (which holds whenever
`γ / d^a > 3^a`, `a > 1`, and `d_{j,i} ≤ d`), replacing the exact capacity `log₂(1 + γ/d_{j,i}^a)`
by `log₂(γ/d_{j,i}^a)` reduces the approximate capacity by at most `1` bit. -/
theorem approxCapP3_exact_le_approx_add_one {γ a : ℝ}
    {pos : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h3 : ∀ i j : Fin 4, i ≠ j → 3 ≤ γ / dist (pos j) (pos i) ^ a) :
    approxCapP3 (exactTopoLinkCap γ a pos) ≤ approxCapP3 (topoLinkCap γ a pos) + 1 := by
  apply approxCapP3_le_of_forall
  intro lam hlam
  have hs := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hs with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
    ha10, ha20, ha30, ha21, ha31, ha12, ha32⟩
  have hbound : ∀ j i : Fin 4, j ≠ i →
      exactTopoLinkCap γ a pos j i ≤ topoLinkCap γ a pos j i + 1 / 2 := fun j i hne => by
    rw [exactTopoLinkCap_def, topoLinkCap_def]
    exact exactLinkCap_le_linkCap_add_half (h3 i j hne.symm)
  have hD : cutD (exactTopoLinkCap γ a pos) lam ≤ cutD (topoLinkCap γ a pos) lam + 1 := by
    rw [cutD_def, cutD_def]
    have h1 := mul_le_mul_of_nonneg_left (hbound 3 1 (by decide)) ha31
    have h2 := mul_le_mul_of_nonneg_left (hbound 3 2 (by decide)) ha32
    have h3' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hE : cutE (exactTopoLinkCap γ a pos) lam ≤ cutE (topoLinkCap γ a pos) lam + 1 := by
    rw [cutE_def, cutE_def]
    have h1 := mul_le_mul_of_nonneg_left (hbound 1 0 (by decide)) ha10
    have h2 := mul_le_mul_of_nonneg_left (hbound 2 0 (by decide)) ha20
    have h3' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hF : cutF (exactTopoLinkCap γ a pos) lam ≤ cutF (topoLinkCap γ a pos) lam + 1 := by
    rw [cutF_def, cutF_def]
    have h1 := mul_le_mul_of_nonneg_left (hbound 2 1 (by decide)) ha21
    have h2 := mul_le_mul_of_nonneg_left (hbound 3 1 (by decide)) ha31
    have h3' := mul_le_mul_of_nonneg_left (hbound 2 0 (by decide)) ha20
    have h4 := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hG : cutG (exactTopoLinkCap γ a pos) lam ≤ cutG (topoLinkCap γ a pos) lam + 1 := by
    rw [cutG_def, cutG_def]
    have h1 := mul_le_mul_of_nonneg_left (hbound 1 0 (by decide)) ha10
    have h2 := mul_le_mul_of_nonneg_left (hbound 3 2 (by decide)) ha32
    have h3' := mul_le_mul_of_nonneg_left (hbound 1 2 (by decide)) ha12
    have h4 := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hmin : minCut3 (exactTopoLinkCap γ a pos) lam ≤
      minCut3 (topoLinkCap γ a pos) lam + 1 := by
    rw [minCut3_def, minCut3_def]
    have h1 : min (cutD (exactTopoLinkCap γ a pos) lam) (cutE (exactTopoLinkCap γ a pos) lam) ≤
        min (cutD (topoLinkCap γ a pos) lam) (cutE (topoLinkCap γ a pos) lam) + 1 := by
      rcases le_total (cutD (topoLinkCap γ a pos) lam) (cutE (topoLinkCap γ a pos) lam) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (cutD (exactTopoLinkCap γ a pos) lam)
          (cutE (exactTopoLinkCap γ a pos) lam)]
      · rw [min_eq_right h]
        linarith [min_le_right (cutD (exactTopoLinkCap γ a pos) lam)
          (cutE (exactTopoLinkCap γ a pos) lam)]
    have h2 : min (cutF (exactTopoLinkCap γ a pos) lam) (cutG (exactTopoLinkCap γ a pos) lam) ≤
        min (cutF (topoLinkCap γ a pos) lam) (cutG (topoLinkCap γ a pos) lam) + 1 := by
      rcases le_total (cutF (topoLinkCap γ a pos) lam) (cutG (topoLinkCap γ a pos) lam) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (cutF (exactTopoLinkCap γ a pos) lam)
          (cutG (exactTopoLinkCap γ a pos) lam)]
      · rw [min_eq_right h]
        linarith [min_le_right (cutF (exactTopoLinkCap γ a pos) lam)
          (cutG (exactTopoLinkCap γ a pos) lam)]
    rcases le_total
        (min (cutD (topoLinkCap γ a pos) lam) (cutE (topoLinkCap γ a pos) lam))
        (min (cutF (topoLinkCap γ a pos) lam) (cutG (topoLinkCap γ a pos) lam)) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left
        (min (cutD (exactTopoLinkCap γ a pos) lam) (cutE (exactTopoLinkCap γ a pos) lam))
        (min (cutF (exactTopoLinkCap γ a pos) lam) (cutG (exactTopoLinkCap γ a pos) lam))]
    · rw [min_eq_right h]
      linarith [min_le_right
        (min (cutD (exactTopoLinkCap γ a pos) lam) (cutE (exactTopoLinkCap γ a pos) lam))
        (min (cutF (exactTopoLinkCap γ a pos) lam) (cutG (exactTopoLinkCap γ a pos) lam))]
  linarith [minCut3_le_approxCapP3 (ℓ := topoLinkCap γ a pos) hlam]

end Papers.arxiv_2102_01174
