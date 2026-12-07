module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Değirmen, "Some Fixed-Circle Results
   in C-Algebra Valued Metric Spaces", arXiv:2104.03070 (v1), https://arxiv.org/abs/2104.03070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CStarMetricExt
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries on $C^*$-Algebras and $C^*$-Algebra Valued Contractions

This module formalizes Section 1 preliminaries (lines 115–458) of Nilay Değirmen,
*Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces* (`arXiv:2104.03070v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Definition 1 and Properties (i)–(vii)**: basic norm, involution, invertibility, cone
  convexity, $x^* x$ factorization of positive elements (`CFC.sqrt`), conjugation monotonicity,
  and order-norm monotonicity in a unital $C^*$-algebra $\mathbb{A}$.
- **Definition 2 and Positive Commutant**: the $C^*$-algebra valued metric space carrier
  `CStarMetric.CStarValuedMetricSpace` and the central positive cone
  $\mathbb{A}_+' = \{a \in \mathbb{A}_+ \mid \forall b \in \mathbb{A},\, ab = ba\}$.
- **Theorem 1** (`banach_contraction_unique_fixedPoint`): Ma–Jiang (2014) Banach contraction
  principle $d(Tx, Ty) \preceq A^* d(x, y) A$ with $\|A\| < 1$.
- **Theorem 2** (`chatterjea_contraction_unique_fixedPoint`): Ma–Jiang (2014) Chatterjea
  contraction principle $d(Tx, Ty) \preceq A(d(Tx, y) + d(Ty, x))$ with $A \in \mathbb{A}_+'$
  and $\|A\| < 1/2$.
- **Theorem 3** (`caristi_fixedPoint_of_monotone_tendsto`): Dur-e-Shehwar et al. (2016)
  Caristi fixed point theorem $d(x, Tx) \preceq \phi(x) - \phi(Tx)$ under norm convergence of
  bounded antitone sequences in $\mathbb{A}_+$ and sequential order-lower-semicontinuity of
  $\phi : X \to \mathbb{A}_+$.
- **Theorem 4** (`ciric_quasiContraction_unique_fixedPoint`): Kadelburg–Radenović (2016)
  Ćirić quasi-contraction principle
  $d(Tx, Ty) \preceq A^* u(x, y) A$ with $\|A\| < 1$ and
  $u(x, y) \in \{d(x, y), d(x, Tx), d(y, Ty), d(x, Ty), d(y, Tx)\}$.

## Source correspondence

- `main.tex`, lines 115–136 (Definition 1): `CStarAlgebra`.
- `main.tex`, lines 157–182 (Properties (i)–(vii)):
  `star_norm_eq`, `star_mul_star_inv`, `star_inv_mul_star`, `ringInverse_star`,
  `selfAdjoint_add_le_add`, `cone_linear_comb_nonneg`, `nonneg_iff_eq_star_mul_self`,
  `conjugate_le_conjugate`, `norm_le_norm_of_nonneg_le`.
- `main.tex`, lines 188–205 (Definition 2) and lines 410–412:
  `CStarMetric.CStarValuedMetricSpace`, `centralPositive`, `mem_centralPositive_iff`.
- `main.tex`, lines 399–408 (Theorem 1):
  `banach_contraction_unique_fixedPoint`.
- `main.tex`, lines 414–424 (Theorem 2):
  `chatterjea_contraction_unique_fixedPoint`.
- `main.tex`, lines 432–440 (Theorem 3):
  `caristi_fixedPoint_of_monotone_tendsto`.
- `main.tex`, lines 447–458 (Theorem 4):
  `ciric_quasiContraction_unique_fixedPoint`.
-/

public section

namespace Papers.arxiv_2104_03070

section CStarProperties

section Algebraic

variable {A : Type*} [CStarAlgebra A]

/-- Property (i) of a $C^*$-algebra: $\|x^*\| = \|x\|$ for every $x \in \mathbb{A}$. -/
theorem star_norm_eq (x : A) : ‖star x‖ = ‖x‖ :=
  norm_star x

/-- Property (ii), right-inverse form: for any unit $u \in \mathbb{A}^\times$,
$u^* (u^{-1})^* = 1$. -/
theorem star_mul_star_inv (u : Aˣ) : star (u : A) * star (↑u⁻¹ : A) = 1 := by
  rw [← star_mul, Units.inv_mul, star_one]

/-- Property (ii), left-inverse form: for any unit $u \in \mathbb{A}^\times$,
$(u^{-1})^* u^* = 1$. -/
theorem star_inv_mul_star (u : Aˣ) : star (↑u⁻¹ : A) * star (u : A) = 1 := by
  rw [← star_mul, Units.mul_inv, star_one]

/-- Property (ii), `Ring.inverse` form: if $x \in \mathbb{A}$ is invertible, then
$(x^*)^{-1} = (x^{-1})^*$. -/
theorem ringInverse_star {x : A} (hx : IsUnit x) :
    Ring.inverse (star x) = star (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  have hinv : (star u)⁻¹ = star u⁻¹ :=
    inv_eq_of_mul_eq_one_right (by ext; simp)
  rw [← Units.coe_star, Ring.inverse_unit, Ring.inverse_unit, hinv, Units.coe_star]

end Algebraic

section Order

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Property (iii): adding an element preserves the positive-cone partial order on
$\mathbb{A}$: if $x \preceq y$, then $x + z \preceq y + z$. -/
theorem selfAdjoint_add_le_add {x y z : A} (hxy : x ≤ y) : x + z ≤ y + z :=
  add_le_add_left hxy z

/-- Property (iv): the positive cone $\mathbb{A}_+$ is closed under nonnegative real linear
combinations: if $x, y \in \mathbb{A}_+$ and $\alpha, \beta \ge 0$, then
$\alpha x + \beta y \in \mathbb{A}_+$. -/
theorem cone_linear_comb_nonneg {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ α • x + β • y :=
  add_nonneg (smul_nonneg hα hx) (smul_nonneg hβ hy)

/-- Property (v): an element $x \in \mathbb{A}$ is positive ($0 \preceq x$) if and only if
$x = y^* y$ for some $y \in \mathbb{A}$ (taking $y = x^{1/2}$ in the forward direction). -/
theorem nonneg_iff_eq_star_mul_self (x : A) : 0 ≤ x ↔ ∃ y : A, x = star y * y := by
  constructor
  · intro hx
    refine ⟨CFC.sqrt x, ?_⟩
    rw [(CFC.sqrt_nonneg x).star_eq]
    exact CStarAlgebra.nonneg_iff_eq_sqrt_mul_sqrt.mp hx
  · rintro ⟨y, rfl⟩
    exact star_mul_self_nonneg y

/-- Property (vi): two-sided star-conjugation preserves the partial order on $\mathbb{A}$:
if $x \preceq y$, then $z^* x z \preceq z^* y z$ for every $z \in \mathbb{A}$. -/
theorem conjugate_le_conjugate {x y : A} (hxy : x ≤ y) (z : A) :
    star z * x * z ≤ star z * y * z :=
  star_left_conjugate_le_conjugate hxy z

/-- Property (vii): the operator norm is monotone on the positive cone: if $0 \preceq x \preceq y$,
then $\|x\| \le \|y\|$. -/
theorem norm_le_norm_of_nonneg_le {x y : A} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg hxy hx

end Order

section CentralPositive

/-- The positive commutant $\mathbb{A}_+' = \{a \in \mathbb{A}_+ \mid \forall b \in \mathbb{A},\,
ab = ba\}$ of a unital $C^*$-algebra $\mathbb{A}$. -/
@[expose]
def centralPositive (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set A :=
  {a : A | 0 ≤ a ∧ ∀ b : A, a * b = b * a}

/-- Unfolding definition for `centralPositive`. -/
theorem centralPositive_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    centralPositive A = {a : A | 0 ≤ a ∧ ∀ b : A, a * b = b * a} := rfl

/-- Membership characterization for the positive commutant $\mathbb{A}_+'$. -/
@[simp, grind =]
theorem mem_centralPositive_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] {a : A} :
    a ∈ centralPositive A ↔ 0 ≤ a ∧ ∀ b : A, a * b = b * a := Iff.rfl

end CentralPositive

end CStarProperties

section FixedPointTheorems

variable {X : Type*} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 1** (Ma–Jiang, 2014): Let $(X, \mathbb{A}, d)$ be a complete $C^*$-algebra valued
metric space and $T : X \to X$ a contraction satisfying $d(Tx, Ty) \preceq A_0^* d(x, y) A_0$
for all $x, y \in X$, where $A_0 \in \mathbb{A}$ satisfies $\|A_0\| < 1$. Then $T$ has a unique
fixed point in $X$. -/
theorem banach_contraction_unique_fixedPoint
    (d : CStarMetric.CStarValuedMetricSpace X A)
    [Nonempty X]
    (hcomp : @CompleteSpace X d.inducedMetricSpace.toUniformSpace)
    (T : X → X) (A₀ : A) (hA₀ : ‖A₀‖ < 1)
    (hcontr : ∀ x y : X, d.dist (T x) (T y) ≤ star A₀ * d.dist x y * A₀) :
    ∃! x : X, T x = x := by
  let _ : MetricSpace X := d.inducedMetricSpace
  have _ : CompleteSpace X := hcomp
  let K : NNReal := ⟨‖A₀‖ ^ 2, sq_nonneg ‖A₀‖⟩
  have hK : K < 1 := by
    change ‖A₀‖ ^ 2 < 1
    nlinarith [norm_nonneg A₀]
  have hT : ContractingWith K T := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change ‖d.dist (T x) (T y)‖ ≤ ‖A₀‖ ^ 2 * ‖d.dist x y‖
    have hnorm : ‖d.dist (T x) (T y)‖ ≤ ‖star A₀ * d.dist x y * A₀‖ :=
      norm_le_norm_of_nonneg_le (d.dist_nonneg (T x) (T y)) (hcontr x y)
    calc
      ‖d.dist (T x) (T y)‖ ≤ ‖star A₀ * d.dist x y * A₀‖ := hnorm
      _ ≤ ‖star A₀ * d.dist x y‖ * ‖A₀‖ := norm_mul_le _ _
      _ ≤ (‖star A₀‖ * ‖d.dist x y‖) * ‖A₀‖ := by
        gcongr
        exact norm_mul_le _ _
      _ = ‖A₀‖ ^ 2 * ‖d.dist x y‖ := by
        rw [norm_star]
        ring
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx_fix, _, _⟩ := hT.exists_fixedPoint x₀ (edist_ne_top x₀ (T x₀))
  exact ⟨x, hx_fix, fun y hy ↦ (hT.fixedPoint_unique hy).trans (hT.fixedPoint_unique hx_fix).symm⟩

/-- **Theorem 2** (Ma–Jiang, 2014, generalized to arbitrary $a \in \mathbb{A}$ with
$\|a\| < 1/2$): Let $(X, \mathbb{A}, d)$ be a complete $C^*$-algebra valued metric space and
$T : X \to X$ a Chatterjea contraction satisfying $d(Tx, Ty) \preceq a (d(Tx, y) + d(Ty, x))$
for all $x, y \in X$, where $a \in \mathbb{A}$ satisfies $\|a\| < 1/2$. Then $T$ has a unique
fixed point in $X$. -/
theorem chatterjea_contraction_unique_fixedPoint
    (d : CStarMetric.CStarValuedMetricSpace X A)
    [Nonempty X]
    (hcomp : @CompleteSpace X d.inducedMetricSpace.toUniformSpace)
    (T : X → X) (a : A) (ha_norm : ‖a‖ < 1 / 2)
    (hcontr : ∀ x y : X, d.dist (T x) (T y) ≤ a * (d.dist (T x) y + d.dist (T y) x)) :
    ∃! x : X, T x = x := by
  let _ : MetricSpace X := d.inducedMetricSpace
  have _ : CompleteSpace X := hcomp
  set k : ℝ := ‖a‖
  have hk_nonneg : 0 ≤ k := norm_nonneg a
  have hdist_le : ∀ x y : X, dist (T x) (T y) ≤ k * (dist (T x) y + dist (T y) x) := by
    intro x y
    have hnorm : ‖d.dist (T x) (T y)‖ ≤ ‖a * (d.dist (T x) y + d.dist (T y) x)‖ :=
      norm_le_norm_of_nonneg_le (d.dist_nonneg (T x) (T y)) (hcontr x y)
    calc
      dist (T x) (T y) = ‖d.dist (T x) (T y)‖ := rfl
      _ ≤ ‖a * (d.dist (T x) y + d.dist (T y) x)‖ := hnorm
      _ ≤ ‖a‖ * ‖d.dist (T x) y + d.dist (T y) x‖ := norm_mul_le _ _
      _ ≤ k * (dist (T x) y + dist (T y) x) := by
        gcongr
        exact norm_add_le _ _
  have huniq : ∀ x y : X, T x = x → T y = y → x = y := by
    intro x y hx hy
    have hle : dist x y ≤ 2 * k * dist x y := by
      have h1 := hdist_le x y
      rw [hx, hy, dist_comm y x] at h1
      linarith
    have hzero : dist x y ≤ 0 := by nlinarith [dist_nonneg (x := x) (y := y)]
    exact dist_le_zero.mp hzero
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let seq : ℕ → X := fun n ↦ T^[n] x₀
  set q : ℝ := k / (1 - k)
  have hq_nonneg : 0 ≤ q := div_nonneg hk_nonneg (by linarith)
  have hq_lt_one : q < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hstep : ∀ n : ℕ, dist (seq (n + 1)) (seq (n + 2)) ≤ q * dist (seq n) (seq (n + 1)) := by
    intro n
    have hseq1 : seq (n + 1) = T (seq n) := Function.iterate_succ_apply' T n x₀
    have hseq2 : seq (n + 2) = T (seq (n + 1)) := Function.iterate_succ_apply' T (n + 1) x₀
    have h1 : dist (seq (n + 1)) (seq (n + 2)) ≤
        k * (dist (seq (n + 1)) (seq (n + 1)) + dist (seq (n + 2)) (seq n)) := by
      simpa only [hseq1, hseq2] using hdist_le (seq n) (seq (n + 1))
    rw [dist_self, zero_add, dist_comm (seq (n + 2)) (seq n)] at h1
    have htri : dist (seq n) (seq (n + 2)) ≤
        dist (seq n) (seq (n + 1)) + dist (seq (n + 1)) (seq (n + 2)) :=
      dist_triangle _ _ _
    have hmul : dist (seq (n + 1)) (seq (n + 2)) * (1 - k) ≤
        k * dist (seq n) (seq (n + 1)) := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    exact hmul
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric q (dist (seq 0) (seq 1)) hq_lt_one fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          dist (seq (n + 1)) (seq (n + 2)) ≤ q * dist (seq n) (seq (n + 1)) := hstep n
          _ ≤ q * (dist (seq 0) (seq 1) * q ^ n) :=
            mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = dist (seq 0) (seq 1) * q ^ (n + 1) := by ring
  obtain ⟨xstar, hxstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxstar_fix : T xstar = xstar := by
    have hxstar1 : Filter.Tendsto (fun n ↦ seq (n + 1)) Filter.atTop (nhds xstar) :=
      hxstar.comp (Filter.tendsto_add_atTop_nat 1)
    have htend1 : Filter.Tendsto (fun n ↦ dist (seq (n + 1)) (T xstar))
        Filter.atTop (nhds (dist xstar (T xstar))) :=
      hxstar1.dist tendsto_const_nhds
    have htend2 : Filter.Tendsto (fun n ↦ k * (dist (seq (n + 1)) xstar + dist (T xstar) (seq n)))
        Filter.atTop (nhds (k * (dist xstar xstar + dist (T xstar) xstar))) :=
      Filter.Tendsto.const_mul k
        ((hxstar1.dist tendsto_const_nhds).add (tendsto_const_nhds.dist hxstar))
    have hle : dist xstar (T xstar) ≤ k * (dist xstar xstar + dist (T xstar) xstar) :=
      le_of_tendsto_of_tendsto htend1 htend2 (Filter.Eventually.of_forall fun n ↦ by
        have hseq1 : seq (n + 1) = T (seq n) := Function.iterate_succ_apply' T n x₀
        simpa only [hseq1] using hdist_le (seq n) xstar)
    rw [dist_self, zero_add, dist_comm (T xstar) xstar] at hle
    have hzero : dist xstar (T xstar) ≤ 0 := by nlinarith [dist_nonneg (x := xstar) (y := T xstar)]
    exact (dist_le_zero.mp hzero).symm
  exact ⟨xstar, hxstar_fix, fun y hy ↦ huniq y xstar hy hxstar_fix⟩

/-- **Theorem 3** (Dur-e-Shehwar et al., 2016): Let $(X, \mathbb{A}, d)$ be a complete
$C^*$-algebra valued metric space, suppose every antitone sequence in $\mathbb{A}_+$ converges
in norm, and let $\phi : X \to \mathbb{A}_+$ be sequentially order-lower-semicontinuous with
respect to the induced metric topology (whenever $u_n \to x$ in $X$ and $\phi(u_n) \to l$ in norm,
$\phi(x) \preceq l$). If $T : X \to X$ satisfies Caristi's condition
$d(x, Tx) \preceq \phi(x) - \phi(Tx)$ for all $x \in X$, then $T$ has at least one fixed point
in $X$. -/
theorem caristi_fixedPoint_of_monotone_tendsto
    (d : CStarMetric.CStarValuedMetricSpace X A)
    [Nonempty X]
    (hcomp : @CompleteSpace X d.inducedMetricSpace.toUniformSpace)
    (hmon : ∀ u : ℕ → A, Antitone u → (∀ n, 0 ≤ u n) →
      ∃ l : A, Filter.Tendsto u Filter.atTop (nhds l))
    (φ : X → A) (hφ_nonneg : ∀ x : X, 0 ≤ φ x)
    (hφ_lsc : ∀ (u : ℕ → X) (x : X) (l : A),
      @Filter.Tendsto ℕ X u Filter.atTop
        (@nhds X d.inducedMetricSpace.toUniformSpace.toTopologicalSpace x) →
      Filter.Tendsto (fun n ↦ φ (u n)) Filter.atTop (nhds l) → φ x ≤ l)
    (T : X → X) (hcaristi : ∀ x : X, d.dist x (T x) ≤ φ x - φ (T x)) :
    ∃ x : X, T x = x := by
  classical
  let _ : MetricSpace X := d.inducedMetricSpace
  have _ : CompleteSpace X := hcomp
  let leq : X → X → Prop := fun x y ↦ d.dist x y ≤ φ x - φ y
  have hleq_refl : ∀ x : X, leq x x := fun x ↦ by
    dsimp [leq]
    simp
  have hleq_trans : ∀ {x y z : X}, leq x y → leq y z → leq x z := by
    intro x y z hxy hyz
    dsimp [leq] at hxy hyz ⊢
    calc
      d.dist x z ≤ d.dist x y + d.dist y z := d.dist_triangle x z y
      _ ≤ (φ x - φ y) + (φ y - φ z) := add_le_add hxy hyz
      _ = φ x - φ z := sub_add_sub_cancel _ _ _
  have hleq_antisymm : ∀ {x y : X}, leq x y → leq y x → x = y := by
    intro x y hxy hyx
    dsimp [leq] at hxy hyx
    have hsum : d.dist x y + d.dist y x ≤ 0 := by
      calc
        d.dist x y + d.dist y x ≤ (φ x - φ y) + (φ y - φ x) := add_le_add hxy hyx
        _ = 0 := sub_add_sub_cancel _ _ _ |>.trans (sub_self _)
    have hle0 : d.dist x y ≤ 0 :=
      (le_add_of_nonneg_right (d.dist_nonneg y x)).trans hsum
    exact d.eq_of_dist_eq_zero (le_antisymm hle0 (d.dist_nonneg x y))
  have hφ_anti : ∀ {x y : X}, leq x y → φ y ≤ φ x := by
    intro x y hxy
    have h0 : 0 ≤ φ x - φ y := (d.dist_nonneg x y).trans hxy
    exact sub_nonneg.mp h0
  have hdist_le_norm : ∀ {x y : X}, leq x y → dist x y ≤ ‖φ x - φ y‖ := by
    intro x y hxy
    exact norm_le_norm_of_nonneg_le (d.dist_nonneg x y) hxy
  have hchain_ub : ∀ C : Set X, IsChain leq C → ∃ ub : X, ∀ x ∈ C, leq x ub := by
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀C⟩
    · obtain ⟨u₀⟩ := ‹Nonempty X›
      exact ⟨u₀, by simp⟩
    · have happrox : ∀ n : ℕ, ∃ z ∈ C, ∀ y ∈ C, leq z y → ‖φ z - φ y‖ < 1 / ((n : ℝ) + 1) := by
        intro n
        by_contra! hall
        have hall' : ∀ p : C, ∃ y : C, leq p.1 y.1 ∧ 1 / ((n : ℝ) + 1) ≤ ‖φ p.1 - φ y.1‖ := by
          rintro ⟨x, hxC⟩
          obtain ⟨y, hyC, hxy, hge⟩ := hall x hxC
          exact ⟨⟨y, hyC⟩, hxy, hge⟩
        choose f hfle hf_ge using hall'
        let zSub : ℕ → C := Nat.rec ⟨x₀, hx₀C⟩ (fun _ prev ↦ f prev)
        have hz_step : ∀ k : ℕ, leq (zSub k).1 (zSub (k + 1)).1 := fun k ↦ hfle (zSub k)
        have hu_anti : Antitone (fun k ↦ φ (zSub k).1) := by
          refine antitone_nat_of_succ_le fun k ↦ hφ_anti (hz_step k)
        obtain ⟨l, hl⟩ := hmon (fun k ↦ φ (zSub k).1) hu_anti (fun k ↦ hφ_nonneg (zSub k).1)
        have hcauchy_u : CauchySeq (fun k ↦ φ (zSub k).1) := hl.cauchySeq
        rw [Metric.cauchySeq_iff] at hcauchy_u
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨N, hN⟩ := hcauchy_u (1 / ((n : ℝ) + 1)) hpos
        have hdistN : dist (φ (zSub N).1) (φ (zSub (N + 1)).1) < 1 / ((n : ℝ) + 1) :=
          hN N le_rfl (N + 1) (Nat.le_succ N)
        have hgeN : 1 / ((n : ℝ) + 1) ≤ ‖φ (zSub N).1 - φ (zSub (N + 1)).1‖ :=
          hf_ge (zSub N)
        rw [dist_eq_norm] at hdistN
        linarith
      choose z hzC hz_bound using happrox
      let w : ℕ → X := Nat.rec (z 0) (fun n prev ↦
        if leq prev (z (n + 1)) then z (n + 1) else prev)
      have hw_succ : ∀ n : ℕ, w (n + 1) = if leq (w n) (z (n + 1)) then z (n + 1) else w n :=
        fun _ ↦ rfl
      have hwC : ∀ n : ℕ, w n ∈ C := by
        intro n
        induction n with
        | zero => exact hzC 0
        | succ n ih =>
          rw [hw_succ]
          split_ifs
          · exact hzC (n + 1)
          · exact ih
      have hw_step : ∀ n : ℕ, leq (w n) (w (n + 1)) := by
        intro n
        rw [hw_succ]
        split_ifs with h
        · exact h
        · exact hleq_refl (w n)
      have hw_mono : ∀ {m n : ℕ}, m ≤ n → leq (w m) (w n) := by
        intro m n hmn
        induction hmn with
        | refl => exact hleq_refl (w m)
        | step _ ih => exact hleq_trans ih (hw_step _)
      have hzw : ∀ n : ℕ, leq (z n) (w n) := by
        intro n
        induction n with
        | zero => exact hleq_refl (z 0)
        | succ n _ =>
          rw [hw_succ]
          split_ifs with h
          · exact hleq_refl (z (n + 1))
          · rcases eq_or_ne (w n) (z (n + 1)) with heq | hne
            · rw [heq]
              exact hleq_refl (z (n + 1))
            · rcases hC (hwC n) (hzC (n + 1)) hne with h1 | h2
              · exact absurd h1 h
              · exact h2
      have hw_bound : ∀ n : ℕ, ∀ y ∈ C, leq (w n) y → ‖φ (w n) - φ y‖ < 1 / ((n : ℝ) + 1) := by
        intro n y hyC hwy
        have hzy : leq (z n) y := hleq_trans (hzw n) hwy
        have h0 : 0 ≤ φ (w n) - φ y := sub_nonneg.mpr (hφ_anti hwy)
        have hle : φ (w n) - φ y ≤ φ (z n) - φ y :=
          sub_le_sub_right (hφ_anti (hzw n)) (φ y)
        exact (norm_le_norm_of_nonneg_le h0 hle).trans_lt (hz_bound n y hyC hzy)
      have hw_cauchy : CauchySeq w := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        wlog hmn : m ≤ n generalizing m n
        · rw [dist_comm]
          exact this n hn m hm (le_of_not_ge hmn)
        have hwm_wn : leq (w m) (w n) := hw_mono hmn
        have hN_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        calc
          dist (w m) (w n) ≤ ‖φ (w m) - φ (w n)‖ := hdist_le_norm hwm_wn
          _ < 1 / ((m : ℝ) + 1) := hw_bound m (w n) (hwC n) hwm_wn
          _ ≤ 1 / ((N : ℝ) + 1) := hN_le
          _ < ε := hN
      obtain ⟨xstar, hxstar⟩ := cauchySeq_tendsto_of_complete hw_cauchy
      refine ⟨xstar, fun x hxC ↦ ?_⟩
      by_cases hex : ∃ n : ℕ, leq x (w n)
      · obtain ⟨n, hxn⟩ := hex
        have hw_anti : Antitone (fun m ↦ φ (w m)) :=
          antitone_nat_of_succ_le fun m ↦ hφ_anti (hw_step m)
        obtain ⟨l, hl⟩ := hmon (fun m ↦ φ (w m)) hw_anti (fun m ↦ hφ_nonneg (w m))
        have htend_d : Filter.Tendsto (fun m ↦ d.dist x (w m))
            Filter.atTop (nhds (d.dist x xstar)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hlim0 : Filter.Tendsto (fun m ↦ dist (w m) xstar) Filter.atTop (nhds 0) := by
            simpa [dist_self] using hxstar.dist (tendsto_const_nhds (x := xstar))
          exact squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ d.norm_dist_sub_dist_le x (w m) xstar) hlim0
        have htend_φ : Filter.Tendsto (fun m ↦ φ x - φ (w m))
            Filter.atTop (nhds (φ x - l)) :=
          tendsto_const_nhds.sub hl
        have hle_l : d.dist x xstar ≤ φ x - l :=
          le_of_tendsto_of_tendsto htend_d htend_φ
            (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ hleq_trans hxn (hw_mono hnm)⟩)
        exact hle_l.trans (sub_le_sub_left (hφ_lsc w xstar l hxstar hl) (φ x))
      · push Not at hex
        have hx_lim : Filter.Tendsto w Filter.atTop (nhds x) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun n hn ↦ ?_⟩
          have hwn_x : leq (w n) x := by
            rcases eq_or_ne (w n) x with heq | hne
            · rw [heq]
              exact hleq_refl x
            · rcases hC (hwC n) hxC hne with h1 | h2
              · exact h1
              · exact absurd h2 (hex n)
          have hN_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            gcongr
          calc
            dist (w n) x ≤ ‖φ (w n) - φ x‖ := hdist_le_norm hwn_x
            _ < 1 / ((n : ℝ) + 1) := hw_bound n x hxC hwn_x
            _ ≤ 1 / ((N : ℝ) + 1) := hN_le
            _ < ε := hN
        have hx_eq : x = xstar := tendsto_nhds_unique hx_lim hxstar
        simpa [hx_eq] using hleq_refl xstar
  obtain ⟨xstar, hxstar_max⟩ :=
    exists_maximal_of_chains_bounded hchain_ub (fun h1 h2 ↦ hleq_trans h1 h2)
  refine ⟨xstar, ?_⟩
  have hstep : leq xstar (T xstar) := hcaristi xstar
  exact hleq_antisymm (hxstar_max (T xstar) hstep) hstep

/-- **Theorem 4** (Kadelburg–Radenović, 2016): Let $(X, \mathbb{A}, d)$ be a complete
$C^*$-algebra valued metric space and $T : X \to X$ a Ćirić quasi-contraction: there exists
$A_0 \in \mathbb{A}$ with $\|A_0\| < 1$ such that for all $x, y \in X$,
$d(Tx, Ty) \preceq A_0^* u(x, y) A_0$ for some
$u(x, y) \in \{d(x, y), d(x, Tx), d(y, Ty), d(x, Ty), d(y, Tx)\}$.
Then $T$ has a unique fixed point in $X$. -/
theorem ciric_quasiContraction_unique_fixedPoint
    (d : CStarMetric.CStarValuedMetricSpace X A)
    [Nonempty X]
    (hcomp : @CompleteSpace X d.inducedMetricSpace.toUniformSpace)
    (T : X → X) (A₀ : A) (hA₀ : ‖A₀‖ < 1)
    (hcontr : ∀ x y : X, ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
        d.dist x (T y), d.dist y (T x)} : Set A),
      d.dist (T x) (T y) ≤ star A₀ * u * A₀) :
    ∃! x : X, T x = x := by
  let _ : MetricSpace X := d.inducedMetricSpace
  have _ : CompleteSpace X := hcomp
  set q : ℝ := ‖A₀‖ ^ 2
  have hq_nonneg : 0 ≤ q := sq_nonneg ‖A₀‖
  have hq_lt_one : q < 1 := by
    dsimp [q]
    nlinarith [norm_nonneg A₀]
  let M : X → X → ℝ := fun x y ↦
    max (dist x y) (max (dist x (T x)) (max (dist y (T y))
      (max (dist x (T y)) (dist y (T x)))))
  have hdist_le : ∀ x y : X, dist (T x) (T y) ≤ q * M x y := by
    intro x y
    obtain ⟨u, hu_mem, hu_le⟩ := hcontr x y
    have hnorm : ‖d.dist (T x) (T y)‖ ≤ ‖star A₀ * u * A₀‖ :=
      norm_le_norm_of_nonneg_le (d.dist_nonneg (T x) (T y)) hu_le
    have hmul : ‖star A₀ * u * A₀‖ ≤ q * ‖u‖ := by
      calc
        ‖star A₀ * u * A₀‖ ≤ ‖star A₀ * u‖ * ‖A₀‖ := norm_mul_le _ _
        _ ≤ (‖star A₀‖ * ‖u‖) * ‖A₀‖ := by
          gcongr
          exact norm_mul_le _ _
        _ = q * ‖u‖ := by
          dsimp [q]
          rw [norm_star]
          ring
    have hu_bound : ‖u‖ ≤ M x y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem
      rcases hu_mem with rfl | rfl | rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)
    exact hnorm.trans (hmul.trans (mul_le_mul_of_nonneg_left hu_bound hq_nonneg))
  have huniq : ∀ x y : X, T x = x → T y = y → x = y := by
    intro x y hx hy
    have hM_eq : M x y = dist x y := by
      dsimp [M]
      rw [hx, hy, dist_self, dist_self, dist_comm y x]
      simp [dist_nonneg]
    have hle : dist x y ≤ q * dist x y := by
      calc
        dist x y = dist (T x) (T y) := by rw [hx, hy]
        _ ≤ q * M x y := hdist_le x y
        _ = q * dist x y := by rw [hM_eq]
    have hzero : dist x y ≤ 0 := by nlinarith [dist_nonneg (x := x) (y := y)]
    exact dist_le_zero.mp hzero
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let seq : ℕ → X := fun n ↦ T^[n] x₀
  let idxSet : ℕ → Finset (ℕ × ℕ) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hidx_ne : ∀ N : ℕ, (idxSet N).Nonempty := fun N ↦ ⟨(0, 0), by simp [idxSet]⟩
  let δ : ℕ → ℝ := fun N ↦ (idxSet N).sup' (hidx_ne N) (fun p ↦ dist (seq p.1) (seq p.2))
  have hle_δ : ∀ {i j N : ℕ}, i ≤ N → j ≤ N → dist (seq i) (seq j) ≤ δ N := by
    intro i j N hi hj
    change dist (seq (i, j).1) (seq (i, j).2) ≤
      (idxSet N).sup' (hidx_ne N) (fun p ↦ dist (seq p.1) (seq p.2))
    refine Finset.le_sup' (f := fun p : ℕ × ℕ ↦ dist (seq p.1) (seq p.2)) ?_
    simp [idxSet, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj]
  have hδ_nonneg : ∀ N : ℕ, 0 ≤ δ N := fun N ↦ by
    simpa using hle_δ (Nat.zero_le N) (Nat.zero_le N)
  have hδ_step : ∀ {i j N : ℕ}, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N →
      dist (seq i) (seq j) ≤ q * δ N := by
    intro i j N hi1 hiN hj1 hjN
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi1)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
    have hseq_i : seq (i' + 1) = T (seq i') := Function.iterate_succ_apply' T i' x₀
    have hseq_j : seq (j' + 1) = T (seq j') := Function.iterate_succ_apply' T j' x₀
    have hi'N : i' ≤ N := Nat.le_of_succ_le hiN
    have hj'N : j' ≤ N := Nat.le_of_succ_le hjN
    have hM_le : M (seq i') (seq j') ≤ δ N := by
      dsimp [M]
      refine max_le (hle_δ hi'N hj'N) (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
      · rw [← hseq_i]; exact hle_δ hi'N hiN
      · rw [← hseq_j]; exact hle_δ hj'N hjN
      · rw [← hseq_j]; exact hle_δ hi'N hjN
      · rw [← hseq_i]; exact hle_δ hj'N hiN
    calc
      dist (seq (i' + 1)) (seq (j' + 1)) = dist (T (seq i')) (T (seq j')) := by
        rw [hseq_i, hseq_j]
      _ ≤ q * M (seq i') (seq j') := hdist_le (seq i') (seq j')
      _ ≤ q * δ N := mul_le_mul_of_nonneg_left hM_le hq_nonneg
  set B : ℝ := dist (seq 0) (seq 1) / (1 - q)
  have hB_nonneg : 0 ≤ B := div_nonneg dist_nonneg (by linarith)
  have hδ_bound : ∀ N : ℕ, δ N ≤ B := by
    intro N
    obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup' (hidx_ne N)
      (fun p : ℕ × ℕ ↦ dist (seq p.1) (seq p.2))
    have hp_eq' : δ N = dist (seq p.1) (seq p.2) := hp_eq
    simp only [idxSet, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp_mem
    have hδ_le_q : δ N ≤ dist (seq 0) (seq 1) + q * δ N := by
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
        · calc
            δ N = dist (seq 0) (seq 0) := by rw [hp_eq', h1, h2]
            _ = 0 := dist_self _
            _ ≤ dist (seq 0) (seq 1) + q * δ N :=
              add_nonneg dist_nonneg (mul_nonneg hq_nonneg (hδ_nonneg N))
        · have h2_le : 1 ≤ p.2 := Nat.succ_le_of_lt h2
          calc
            δ N = dist (seq 0) (seq p.2) := by rw [hp_eq', h1]
            _ ≤ dist (seq 0) (seq 1) + dist (seq 1) (seq p.2) := dist_triangle _ _ _
            _ ≤ dist (seq 0) (seq 1) + q * δ N := by
              gcongr
              exact hδ_step le_rfl (h2_le.trans hp_mem.2) h2_le hp_mem.2
      · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
        · have h1_le : 1 ≤ p.1 := Nat.succ_le_of_lt h1
          calc
            δ N = dist (seq p.1) (seq 0) := by rw [hp_eq', h2]
            _ = dist (seq 0) (seq p.1) := dist_comm _ _
            _ ≤ dist (seq 0) (seq 1) + dist (seq 1) (seq p.1) := dist_triangle _ _ _
            _ ≤ dist (seq 0) (seq 1) + q * δ N := by
              gcongr
              exact hδ_step le_rfl (h1_le.trans hp_mem.1) h1_le hp_mem.1
        · calc
            δ N = dist (seq p.1) (seq p.2) := hp_eq'
            _ ≤ q * δ N := hδ_step (Nat.succ_le_of_lt h1) hp_mem.1
              (Nat.succ_le_of_lt h2) hp_mem.2
            _ ≤ dist (seq 0) (seq 1) + q * δ N := le_add_of_nonneg_left dist_nonneg
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hglobal_bound : ∀ n m : ℕ, dist (seq n) (seq m) ≤ B := fun n m ↦
    (hle_δ (Nat.le_max_left n m) (Nat.le_max_right n m)).trans (hδ_bound (max n m))
  have hgeom : ∀ k : ℕ, ∀ n m : ℕ, k ≤ n → k ≤ m → dist (seq n) (seq m) ≤ q ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro n m _ _
      simpa using hglobal_bound n m
    | succ k ih =>
      intro n m hn hm
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hn))
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hm))
      have hn' : k ≤ n' := Nat.le_of_succ_le_succ hn
      have hm' : k ≤ m' := Nat.le_of_succ_le_succ hm
      have hseq_n : seq (n' + 1) = T (seq n') := Function.iterate_succ_apply' T n' x₀
      have hseq_m : seq (m' + 1) = T (seq m') := Function.iterate_succ_apply' T m' x₀
      have hM_le : M (seq n') (seq m') ≤ q ^ k * B := by
        dsimp [M]
        refine max_le (ih n' m' hn' hm') (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
        · rw [← hseq_n]; exact ih n' (n' + 1) hn' (Nat.le_succ_of_le hn')
        · rw [← hseq_m]; exact ih m' (m' + 1) hm' (Nat.le_succ_of_le hm')
        · rw [← hseq_m]; exact ih n' (m' + 1) hn' (Nat.le_succ_of_le hm')
        · rw [← hseq_n]; exact ih m' (n' + 1) hm' (Nat.le_succ_of_le hn')
      calc
        dist (seq (n' + 1)) (seq (m' + 1)) = dist (T (seq n')) (T (seq m')) := by
          rw [hseq_n, hseq_m]
        _ ≤ q * M (seq n') (seq m') := hdist_le (seq n') (seq m')
        _ ≤ q * (q ^ k * B) := mul_le_mul_of_nonneg_left hM_le hq_nonneg
        _ = q ^ (k + 1) * B := by ring
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le hB_nonneg with hB0 | hBpos
    · refine ⟨0, fun n _ m _ ↦ ?_⟩
      have h0 : dist (seq n) (seq m) ≤ 0 := by
        simpa [← hB0] using hglobal_bound n m
      exact h0.trans_lt hε
    · have htend0 : Filter.Tendsto (fun k : ℕ ↦ q ^ k * B) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const B
      rw [Metric.tendsto_atTop] at htend0
      obtain ⟨K, hK⟩ := htend0 ε hε
      refine ⟨K, fun n hn m hm ↦ ?_⟩
      have hK_lt : q ^ K * B < ε := by
        have h1 := hK K le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (pow_nonneg hq_nonneg K) hB_nonneg)] at h1
        exact h1
      exact (hgeom K n m hn hm).trans_lt hK_lt
  obtain ⟨xstar, hxstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxstar_fix : T xstar = xstar := by
    have hxstar1 : Filter.Tendsto (fun n ↦ seq (n + 1)) Filter.atTop (nhds xstar) :=
      hxstar.comp (Filter.tendsto_add_atTop_nat 1)
    have htend1 : Filter.Tendsto (fun n ↦ dist (seq (n + 1)) (T xstar))
        Filter.atTop (nhds (dist xstar (T xstar))) :=
      hxstar1.dist tendsto_const_nhds
    have htendM : Filter.Tendsto (fun n ↦ q * M (seq n) xstar) Filter.atTop
        (nhds (q * max (dist xstar xstar) (max (dist xstar xstar)
          (max (dist xstar (T xstar)) (max (dist xstar (T xstar)) (dist xstar xstar)))))) := by
      refine Filter.Tendsto.const_mul q ?_
      dsimp [M]
      refine Filter.Tendsto.max (hxstar.dist tendsto_const_nhds)
        (Filter.Tendsto.max ?_ (Filter.Tendsto.max tendsto_const_nhds
          (Filter.Tendsto.max (hxstar.dist tendsto_const_nhds) ?_)))
      · have hseq_succ : (fun n ↦ dist (seq n) (T (seq n))) =
            (fun n ↦ dist (seq n) (seq (n + 1))) := by
          ext n
          simp only [seq, Function.iterate_succ_apply']
        rw [hseq_succ]
        exact hxstar.dist hxstar1
      · have hseq_succ' : (fun n ↦ dist xstar (T (seq n))) =
            (fun n ↦ dist xstar (seq (n + 1))) := by
          ext n
          simp only [seq, Function.iterate_succ_apply']
        rw [hseq_succ']
        exact tendsto_const_nhds.dist hxstar1
    have hle : dist xstar (T xstar) ≤ q * dist xstar (T xstar) := by
      have hlim := le_of_tendsto_of_tendsto htend1 htendM (Filter.Eventually.of_forall fun n ↦ by
        have hseq1 : seq (n + 1) = T (seq n) := Function.iterate_succ_apply' T n x₀
        simpa only [hseq1] using hdist_le (seq n) xstar)
      simpa [dist_self, dist_nonneg] using hlim
    have hzero : dist xstar (T xstar) ≤ 0 := by
      nlinarith [dist_nonneg (x := xstar) (y := T xstar)]
    exact (dist_le_zero.mp hzero).symm
  exact ⟨xstar, hxstar_fix, fun y hy ↦ huniq y xstar hy hxstar_fix⟩

end FixedPointTheorems

end Papers.arxiv_2104_03070
