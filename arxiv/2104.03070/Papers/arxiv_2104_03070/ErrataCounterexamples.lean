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
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Papers.arxiv_2104_03070.FixedCircleUniqueness
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Errata Counterexamples for *Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces*

This module constructs self-contained, verified counterexamples on canonical $C^*$-algebra valued
metric space carriers for each mathematical discrepancy identified in Nilay Değirmen,
*Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces* (`arXiv:2104.03070v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 3 — general $C^*$-algebra Caristi statement without norm convergence of bounded
   antitone sequences in $\mathbb{A}_+$**:
   on $X = \mathbb{N}$ valued in the unital commutative $C^*$-algebra
   $\mathcal{A} = C(\mathrm{OnePoint}\,\mathbb{N}, \mathbb{C})$ (the unitization of
   $c_0(\mathbb{N})$), the interval-indicator metric
   $d(m, n) = \mathbf{1}_{[\min(m, n), \max(m, n))}$ is complete,
   $\varphi(n) = \mathbf{1}_{[n, \infty]} \in \mathcal{A}_+$ is continuous, and $T(n) = n + 1$
   satisfies $d(n, Tn) \preceq \varphi(n) - \varphi(Tn)$ for every $n \in \mathbb{N}$, yet $T$ has
   no fixed point.
2. **Theorem 4 — omitted completeness hypothesis**: on $X = (0, 1)$ over
   $\mathcal{A} = \mathbb{C}$ with $d(x, y) = |x - y|$, the map $T(x) = x / 2$ satisfies
   $d(Tx, Ty) \preceq A_0^* d(x, y) A_0$ with $A_0 = 3/4$ ($\|A_0\| < 1$), yet $T$ has no fixed
   point.
3. **Examples 7 and 12 — $[-1, 1]^2$ domain boundary**: in Example 3 on $X = [-1, 1]^2$,
   $(-3/2, \pm 1) \notin [-1, 1]^2$, so the circle of center $(-1/2, 0)$ and radius $(1, 1)$ has
   cardinality $2$ rather than $4$, and the formula in Example 12 takes values outside
   $[-1, 1]^2$.
4. **Example 9 — non-completeness of $(\mathbb{R}, M_2(\mathbb{C}), d)$**: for
   $d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|)$ with $\alpha \ge 0$, the sequence
   $u_n = -n$ is Cauchy in $D(x, y) = \|d(x, y)\|$ without converging in $\mathbb{R}$.
5. **Theorems 9–11 — empty circle and proper sub-circle counterexamples**: re-exports the finite
   counterexamples from `FixedCircleUniqueness` and provides a concrete matrix-valued
   proper-subcircle counterexample in $M_2(\mathbb{C})$ with $\alpha = 3$.
-/

public section

namespace Papers.arxiv_2104_03070

open CStarMetric Filter Topology

section Theorem3Caristi

/-- A continuous function on `OnePoint ℕ` whose values at `∞` and every `↑k` are nonnegative real
numbers belongs to the positive cone of `C(OnePoint ℕ, ℂ)` in the spectral partial order. -/
private lemma onePoint_continuousMap_nonneg_of_ofReal
    {f : C(OnePoint ℕ, ℂ)} {rInf : ℝ} {r : ℕ → ℝ}
    (hrInf : 0 ≤ rInf) (hr : ∀ k : ℕ, 0 ≤ r k)
    (hfInf : f OnePoint.infty = (rInf : ℂ))
    (hfk : ∀ k : ℕ, f (k : OnePoint ℕ) = (r k : ℂ)) :
    let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
    (0 : C(OnePoint ℕ, ℂ)) ≤ f := by
  let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrderedRing _
  have hsqrt_lim :
      Tendsto (fun k : ℕ ↦ ((Real.sqrt (r k) : ℝ) : ℂ)) cofinite
        (𝓝 ((Real.sqrt rInf : ℝ) : ℂ)) := by
    have hlim : Tendsto (fun k : ℕ ↦ (r k : ℂ)) cofinite (𝓝 (rInf : ℂ)) := by
      have hcont : Continuous (fun x : OnePoint ℕ ↦ f x) := f.continuous
      have hinf := (OnePoint.continuous_iff_from_discrete f).mp hcont
      simpa only [hfInf, hfk] using hinf
    have hreal : Tendsto r cofinite (𝓝 rInf) :=
      (Complex.continuous_re.tendsto (rInf : ℂ)).comp hlim
    exact (Complex.continuous_ofReal.tendsto (Real.sqrt rInf)).comp
      ((Real.continuous_sqrt.tendsto rInf).comp hreal)
  let s : C(OnePoint ℕ, ℂ) :=
    OnePoint.continuousMapMkDiscrete
      (fun k : ℕ ↦ ((Real.sqrt (r k) : ℝ) : ℂ)) ((Real.sqrt rInf : ℝ) : ℂ) hsqrt_lim
  have hsq : f = star s * s := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, hfInf, s,
        OnePoint.continuousMapMkDiscrete, OnePoint.continuousMapMk, ContinuousMap.coe_mk,
        OnePoint.elim_infty, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (Real.mul_self_sqrt hrInf).symm
    | coe k =>
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, hfk, s,
        OnePoint.continuousMapMkDiscrete, OnePoint.continuousMapMk, ContinuousMap.coe_mk,
        OnePoint.elim_some, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (Real.mul_self_sqrt (hr k)).symm
  rw [hsq]
  exact star_mul_self_nonneg s

/-- The interval-indicator distance $d(m, n) = \mathbf{1}_{[\min(m, n), \max(m, n))}$ on
$\mathbb{N}$ taking values in the unital commutative $C^*$-algebra
$C(\mathrm{OnePoint}\,\mathbb{N}, \mathbb{C})$. -/
@[expose] noncomputable def natOnePointDist (m n : ℕ) : C(OnePoint ℕ, ℂ) :=
  OnePoint.continuousMapMkDiscrete
    (fun k : ℕ ↦ if min m n ≤ k ∧ k < max m n then (1 : ℂ) else 0) 0 <| by
    rw [tendsto_nhds]
    intro U hU h0U
    rw [Filter.mem_cofinite]
    refine (Set.finite_lt_nat (max m n)).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_preimage] at hk
    by_contra hge
    have hnot : ¬(k < max m n) := hge
    rw [not_lt] at hnot
    have hval : (if min m n ≤ k ∧ k < max m n then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hnot h.2)
    rw [hval] at hk
    exact hk h0U

/-- Evaluation of `natOnePointDist` at `OnePoint.infty`. -/
@[simp]
theorem natOnePointDist_infty (m n : ℕ) :
    natOnePointDist m n OnePoint.infty = 0 := rfl

/-- Evaluation of `natOnePointDist` at `↑k`. -/
@[simp]
theorem natOnePointDist_coe (m n k : ℕ) :
    natOnePointDist m n (k : OnePoint ℕ) =
      if min m n ≤ k ∧ k < max m n then (1 : ℂ) else 0 := rfl

/-- The $C^*$-algebra valued metric space
$(\mathbb{N}, C(\mathrm{OnePoint}\,\mathbb{N}, \mathbb{C}), d)$ with interval-indicator distance
$d(m, n) = \mathbf{1}_{[\min(m, n), \max(m, n))}$. -/
noncomputable def natOnePointMetric :
    let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrderedRing _
    CStarValuedMetricSpace ℕ C(OnePoint ℕ, ℂ) := by
  let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrderedRing _
  refine
    { dist := natOnePointDist
      dist_nonneg := fun m n ↦ ?_
      dist_self := fun m ↦ ?_
      eq_of_dist_eq_zero := fun {m n} h ↦ ?_
      dist_symm := fun m n ↦ ?_
      dist_triangle := fun m n p ↦ ?_ }
  · refine onePoint_continuousMap_nonneg_of_ofReal (rInf := 0)
      (r := fun k ↦ if min m n ≤ k ∧ k < max m n then 1 else 0) le_rfl
      (fun k ↦ by split_ifs <;> norm_num) (natOnePointDist_infty m n) (fun k ↦ ?_)
    rw [natOnePointDist_coe]
    split_ifs <;> simp
  · ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe k => simp
  · by_contra hne
    have hlt : min m n < max m n := min_lt_max.mpr hne
    have h1 := congrArg (fun f : C(OnePoint ℕ, ℂ) ↦ f ((min m n : ℕ) : OnePoint ℕ)) h
    simp [hlt] at h1
  · ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe k => simp [min_comm, max_comm]
  · rw [← sub_nonneg]
    let r : ℕ → ℝ := fun k ↦
      (if min m p ≤ k ∧ k < max m p then 1 else 0) +
        (if min p n ≤ k ∧ k < max p n then 1 else 0) -
        (if min m n ≤ k ∧ k < max m n then 1 else 0)
    refine onePoint_continuousMap_nonneg_of_ofReal (rInf := 0) (r := r) le_rfl
      (fun k ↦ ?_) (by simp) (fun k ↦ ?_)
    · dsimp [r]
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> first | omega | norm_num
    · dsimp [r]
      split_ifs <;> norm_num

/-- Pointwise formula for `natOnePointMetric.dist`. -/
theorem natOnePointMetric_dist (m n : ℕ) :
    (let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
     let _ : StarOrderedRing C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrderedRing _
     natOnePointMetric.dist m n) = natOnePointDist m n := by
  rfl

/-- For distinct $m, n \in \mathbb{N}$, the operator norm $\|d(m, n)\|$ equals $1$. -/
theorem norm_natOnePointDist_of_ne {m n : ℕ} (hne : m ≠ n) :
    ‖natOnePointDist m n‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    induction x using OnePoint.rec with
    | infty => simp
    | coe k =>
      rw [natOnePointDist_coe]
      split_ifs <;> norm_num
  · have hlt : min m n < max m n := min_lt_max.mpr hne
    have hval : ‖natOnePointDist m n ((min m n : ℕ) : OnePoint ℕ)‖ = 1 := by
      simp [hlt]
    exact hval ▸ ContinuousMap.norm_coe_le_norm (natOnePointDist m n) _

private lemma complete_and_continuous_of_dist_ge_one
    {α β : Type*} [MetricSpace α] [TopologicalSpace β]
    (h1 : ∀ x y : α, x ≠ y → (1 : ℝ) ≤ dist x y) :
    CompleteSpace α ∧ ∀ f : α → β, Continuous f := by
  refine ⟨Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
    refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    have hun : u n = u N := by
      by_contra hne
      linarith [h1 (u n) (u N) hne, hN n hn N le_rfl]
    simpa [hun] using hε
  · rw [continuous_def]
    intro s _
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    have hyx : y = x := by
      by_contra hne
      rw [Metric.mem_ball] at hy
      linarith [h1 y x hne, hy]
    rwa [hyx]

/-- The continuous potential $\varphi(n) = \mathbf{1}_{[n, \infty]} \in
C(\mathrm{OnePoint}\,\mathbb{N}, \mathbb{C})_+$ on $\mathbb{N}$. -/
@[expose] noncomputable def natOnePointPhi (n : ℕ) : C(OnePoint ℕ, ℂ) :=
  OnePoint.continuousMapMkDiscrete
    (fun k : ℕ ↦ if n ≤ k then (1 : ℂ) else 0) 1 <| by
    rw [tendsto_nhds]
    intro U hU h1U
    rw [Filter.mem_cofinite]
    refine (Set.finite_lt_nat n).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_preimage] at hk
    by_contra hge
    have hnot : ¬(k < n) := hge
    rw [not_lt] at hnot
    have hval : (if n ≤ k then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hnot)
    rw [hval] at hk
    exact hk h1U

/-- Evaluation of `natOnePointPhi` at `OnePoint.infty`. -/
@[simp]
theorem natOnePointPhi_infty (n : ℕ) :
    natOnePointPhi n OnePoint.infty = 1 := rfl

/-- Evaluation of `natOnePointPhi` at `↑k`. -/
@[simp]
theorem natOnePointPhi_coe (n k : ℕ) :
    natOnePointPhi n (k : OnePoint ℕ) = if n ≤ k then (1 : ℂ) else 0 := rfl

/-- **Counterexample to the general $C^*$-algebra Caristi statement**: without norm convergence
of bounded antitone sequences in $\mathbb{A}_+$, a Caristi map on a complete $C^*$-algebra valued
metric space need not have a fixed point. Specifically, on
$(\mathbb{N}, C(\mathrm{OnePoint}\,\mathbb{N}, \mathbb{C}), d)$, $d$ is complete,
$\varphi(n) = \mathbf{1}_{[n, \infty]} \ge 0$ is continuous, and $T(n) = n + 1$ satisfies
$d(n, Tn) = \varphi(n) - \varphi(Tn)$ for all $n \in \mathbb{N}$, yet $Tn \ne n$ for every
$n \in \mathbb{N}$. -/
theorem caristi_general_cstar_counterexample :
    ∃ (_ : PartialOrder C(OnePoint ℕ, ℂ)) (_ : StarOrderedRing C(OnePoint ℕ, ℂ))
      (d : CStarValuedMetricSpace ℕ C(OnePoint ℕ, ℂ)),
      let T : ℕ → ℕ := Nat.succ
      @CompleteSpace ℕ d.inducedMetricSpace.toUniformSpace ∧
      (∀ n : ℕ, 0 ≤ natOnePointPhi n) ∧
      @Continuous ℕ C(OnePoint ℕ, ℂ)
        d.inducedMetricSpace.toUniformSpace.toTopologicalSpace _ natOnePointPhi ∧
      (∀ n : ℕ, d.dist n (T n) ≤ natOnePointPhi n - natOnePointPhi (T n)) ∧
      (∀ n : ℕ, T n ≠ n) := by
  let _ : PartialOrder C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(OnePoint ℕ, ℂ) := CStarAlgebra.spectralOrderedRing _
  refine ⟨inferInstance, inferInstance, natOnePointMetric, ?_⟩
  dsimp only
  have hdisc := @complete_and_continuous_of_dist_ge_one ℕ C(OnePoint ℕ, ℂ)
    natOnePointMetric.inducedMetricSpace _ fun m n hne ↦ by
      change (1 : ℝ) ≤ ‖natOnePointMetric.dist m n‖
      rw [natOnePointMetric_dist, norm_natOnePointDist_of_ne hne]
  refine ⟨hdisc.1, ?_, hdisc.2 natOnePointPhi, ?_, fun n ↦ Nat.succ_ne_self n⟩
  · intro n
    refine onePoint_continuousMap_nonneg_of_ofReal (rInf := 1)
      (r := fun k ↦ if n ≤ k then 1 else 0) zero_le_one
      (fun k ↦ by split_ifs <;> norm_num) (natOnePointPhi_infty n) (fun k ↦ ?_)
    rw [natOnePointPhi_coe]
    split_ifs <;> simp
  · intro n
    have heq : natOnePointMetric.dist n (n + 1) = natOnePointPhi n - natOnePointPhi (n + 1) := by
      rw [natOnePointMetric_dist]
      ext x
      induction x using OnePoint.rec with
      | infty => simp
      | coe k =>
        simp only [natOnePointDist_coe, ContinuousMap.sub_apply,
          natOnePointPhi_coe, Nat.min_eq_left (Nat.le_succ n), Nat.max_eq_right (Nat.le_succ n)]
        split_ifs <;> first | omega | norm_num
    rw [heq]

end Theorem3Caristi

section Theorem4Ciric

/-- Every nonnegative real number embeds as a positive element of $\mathbb{C}$ in the spectral
order. -/
private lemma complex_ofReal_nonneg_spectral (r : ℝ) (hr : 0 ≤ r) :
    let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
    (0 : ℂ) ≤ (r : ℂ) := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  have hsq : (r : ℂ) = star ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (Real.mul_self_sqrt hr).symm
  rw [hsq]
  exact star_mul_self_nonneg _

/-- The $\mathbb{C}$-valued distance function $d(x, y) = |x - y|$ on $(0, 1)$. -/
@[expose] noncomputable def openUnitIntervalDist (x y : Set.Ioo (0 : ℝ) 1) : ℂ :=
  ((|x.1 - y.1| : ℝ) : ℂ)

/-- The $\mathbb{C}$-valued metric $d(x, y) = |x - y|$ on the open interval $(0, 1)$. -/
noncomputable def openUnitIntervalMetric :
    let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
    let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
    CStarValuedMetricSpace (Set.Ioo (0 : ℝ) 1) ℂ := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  refine
    { dist := openUnitIntervalDist
      dist_nonneg := fun x y ↦ complex_ofReal_nonneg_spectral _ (abs_nonneg _)
      dist_self := fun x ↦ by simp [openUnitIntervalDist]
      eq_of_dist_eq_zero := fun {x y} h ↦ ?_
      dist_symm := fun x y ↦ by simp [openUnitIntervalDist, abs_sub_comm]
      dist_triangle := fun x y z ↦ ?_ }
  · have hre := congrArg Complex.re h
    simp only [openUnitIntervalDist, Complex.ofReal_re, Complex.zero_re, abs_eq_zero,
      sub_eq_zero] at hre
    exact Subtype.ext hre
  · rw [← sub_nonneg]
    have hsub :
        openUnitIntervalDist x z + openUnitIntervalDist z y - openUnitIntervalDist x y =
          ((|x.1 - z.1| + |z.1 - y.1| - |x.1 - y.1| : ℝ) : ℂ) := by
      simp only [openUnitIntervalDist]
      push_cast
      ring
    rw [hsub]
    exact complex_ofReal_nonneg_spectral _ (sub_nonneg.mpr (abs_sub_le x.1 z.1 y.1))

/-- **Counterexample to Ćirić quasi-contractions without completeness**: without completeness of
$(X, \mathbb{A}, d)$, a Ćirić quasi-contraction (and even a Banach contraction) need not have a
fixed point. On $X = (0, 1)$ over $\mathbb{C}$ with $d(x, y) = |x - y|$, the self-map
$T(x) = x / 2$ satisfies $d(Tx, Ty) \preceq A_0^* d(x, y) A_0$ for $A_0 = 3/4$ ($\|A_0\| < 1$),
yet $Tx \ne x$ for all $x \in (0, 1)$. -/
theorem ciric_without_completeness_counterexample :
    ∃ (_ : PartialOrder ℂ) (_ : StarOrderedRing ℂ)
      (d : CStarValuedMetricSpace (Set.Ioo (0 : ℝ) 1) ℂ),
      let T : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 :=
        fun x ↦ ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
      let A₀ : ℂ := ((3 / 4 : ℝ) : ℂ)
      Nonempty (Set.Ioo (0 : ℝ) 1) ∧
      ‖A₀‖ < 1 ∧
      (∀ x y : Set.Ioo (0 : ℝ) 1, d.dist (T x) (T y) ≤ star A₀ * d.dist x y * A₀) ∧
      (∀ x y : Set.Ioo (0 : ℝ) 1,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set ℂ),
          d.dist (T x) (T y) ≤ star A₀ * u * A₀) ∧
      (∀ x : Set.Ioo (0 : ℝ) 1, T x ≠ x) := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  refine ⟨inferInstance, inferInstance, openUnitIntervalMetric, ?_⟩
  dsimp only
  have hbanach : ∀ x y : Set.Ioo (0 : ℝ) 1,
      openUnitIntervalMetric.dist
        ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
        ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩ ≤
      star ((3 / 4 : ℝ) : ℂ) * openUnitIntervalMetric.dist x y * ((3 / 4 : ℝ) : ℂ) := by
    intro x y
    rw [← sub_nonneg]
    have hdiff :
        star ((3 / 4 : ℝ) : ℂ) * openUnitIntervalMetric.dist x y * ((3 / 4 : ℝ) : ℂ) -
          openUnitIntervalMetric.dist
            ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
            ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩ =
          (((9 / 16 : ℝ) * |x.1 - y.1| - |x.1 / 2 - y.1 / 2| : ℝ) : ℂ) := by
      simp only [openUnitIntervalMetric, openUnitIntervalDist, Complex.star_def,
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hdiff]
    have habs : |x.1 / 2 - y.1 / 2| = (1 / 2 : ℝ) * |x.1 - y.1| := by
      have hlin : x.1 / 2 - y.1 / 2 = (1 / 2 : ℝ) * (x.1 - y.1) := by ring
      rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [habs]
    exact complex_ofReal_nonneg_spectral _ (by nlinarith [abs_nonneg (x.1 - y.1)])
  refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩⟩, ?_, hbanach,
    fun x y ↦ ⟨openUnitIntervalMetric.dist x y, by simp, hbanach x y⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · intro x hfix
    have hval := congrArg Subtype.val hfix
    dsimp at hval
    linarith [x.2.1]

end Theorem4Ciric

section Examples7And12SquareDomain

/-- A continuous function on `Bool` with nonnegative real values at `false` and `true` is
positive in the spectral partial order of `C(Bool, ℂ)`. -/
private lemma bool_continuousMap_nonneg_of_ofReal
    {f : C(Bool, ℂ)} {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hf₀ : f false = (r₀ : ℂ)) (hf₁ : f true = (r₁ : ℂ)) :
    let _ : PartialOrder C(Bool, ℂ) := CStarAlgebra.spectralOrder _
    (0 : C(Bool, ℂ)) ≤ f := by
  let _ : PartialOrder C(Bool, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(Bool, ℂ) := CStarAlgebra.spectralOrderedRing _
  let s : C(Bool, ℂ) :=
    ⟨fun b ↦ if b then ((Real.sqrt r₁ : ℝ) : ℂ) else ((Real.sqrt r₀ : ℝ) : ℂ),
      continuous_of_discreteTopology⟩
  have hsq : f = star s * s := by
    ext b
    cases b
    · simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, hf₀, s, ContinuousMap.coe_mk,
        Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (Real.mul_self_sqrt hr₀).symm
    · simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, hf₁, s, ContinuousMap.coe_mk,
        ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (Real.mul_self_sqrt hr₁).symm
  rw [hsq]
  exact star_mul_self_nonneg s

/-- The product box distance $d((x_1, x_2), (y_1, y_2)) = (|x_1 - y_1|, |x_2 - y_2|)$ on
$[-1, 1]^2$ valued in $C(\mathrm{Bool}, \mathbb{C})$. -/
@[expose] noncomputable def squareBoolDist
    (x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) : C(Bool, ℂ) :=
  ⟨fun b ↦ if b then ((|x.2.1 - y.2.1| : ℝ) : ℂ) else ((|x.1.1 - y.1.1| : ℝ) : ℂ),
    continuous_of_discreteTopology⟩

/-- The product box metric $d((x_1, x_2), (y_1, y_2)) = (|x_1 - y_1|, |x_2 - y_2|)$
on $X = [-1, 1]^2$, realized in the unital commutative $C^*$-algebra $C(\mathrm{Bool}, \mathbb{C})
\cong \mathbb{C}^2$. -/
noncomputable def squareBoolMetric :
    let _ : PartialOrder C(Bool, ℂ) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing C(Bool, ℂ) := CStarAlgebra.spectralOrderedRing _
    CStarValuedMetricSpace (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) C(Bool, ℂ) := by
  let _ : PartialOrder C(Bool, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(Bool, ℂ) := CStarAlgebra.spectralOrderedRing _
  refine
    { dist := squareBoolDist
      dist_nonneg := fun x y ↦
        bool_continuousMap_nonneg_of_ofReal (abs_nonneg _) (abs_nonneg _) rfl rfl
      dist_self := fun x ↦ by
        ext b
        cases b <;> simp [squareBoolDist]
      eq_of_dist_eq_zero := fun {x y} h ↦ ?_
      dist_symm := fun x y ↦ by
        ext b
        cases b <;> simp [squareBoolDist, abs_sub_comm]
      dist_triangle := fun x y z ↦ ?_ }
  · have h0 := congrArg (fun f : C(Bool, ℂ) ↦ (f false).re) h
    have h1 := congrArg (fun f : C(Bool, ℂ) ↦ (f true).re) h
    simp only [squareBoolDist, ContinuousMap.coe_mk, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_re, ContinuousMap.zero_apply, Complex.zero_re, abs_eq_zero,
      sub_eq_zero] at h0 h1
    exact Prod.ext (Subtype.ext h0) (Subtype.ext h1)
  · rw [← sub_nonneg]
    refine bool_continuousMap_nonneg_of_ofReal
      (sub_nonneg.mpr (abs_sub_le x.1.1 z.1.1 y.1.1))
      (sub_nonneg.mpr (abs_sub_le x.2.1 z.2.1 y.2.1)) ?_ ?_
    · simp only [squareBoolDist, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.coe_mk, Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    · simp only [squareBoolDist, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.coe_mk, ↓reduceIte]
      push_cast
      ring

/-- **Counterexample to the $[-1, 1]^2$ circle cardinality and piecewise map domain**: on
$X = [-1, 1]^2$, the point $(-3/2, 0)$ lies outside $[-1, 1]^2$, so the circle of center
$(-1/2, 0)$ and radius $(1, 1)$ has only the two points $(1/2, -1)$ and $(1/2, 1)$ (not four),
and none of the target points $(-3/2, \pm 2)$, $(1/2, \pm 2)$, $(1, 5)$ belong to $[-1, 1]^2$. -/
theorem square_domain_circle_and_map_counterexample :
    ∃ (_ : PartialOrder C(Bool, ℂ)) (_ : StarOrderedRing C(Bool, ℂ))
      (d : CStarValuedMetricSpace (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) C(Bool, ℂ)),
      let x₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨-1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩⟩
      let p₁ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩⟩
      let p₂ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩⟩
      (-3 / 2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 ∧
      p₁ ≠ p₂ ∧
      d.circle x₀ 1 = {p₁, p₂} ∧
      ((-3 / 2 : ℝ), (-2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((-3 / 2 : ℝ), (2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 / 2 : ℝ), (-2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 / 2 : ℝ), (2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 : ℝ), (5 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  let _ : PartialOrder C(Bool, ℂ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(Bool, ℂ) := CStarAlgebra.spectralOrderedRing _
  refine ⟨inferInstance, inferInstance, squareBoolMetric, ?_⟩
  dsimp only
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h
    have h2 := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ p.2.1) h
    norm_num at h2
  · ext x
    simp only [CStarValuedMetricSpace.mem_circle_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrArg (fun f : C(Bool, ℂ) ↦ (f false).re) h
      have h1 := congrArg (fun f : C(Bool, ℂ) ↦ (f true).re) h
      simp only [squareBoolMetric, squareBoolDist, ContinuousMap.coe_mk, Bool.false_eq_true,
        ↓reduceIte, Complex.ofReal_re, ContinuousMap.one_apply, Complex.one_re] at h0 h1
      have hx₁ : x.1.1 = 1 / 2 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h0 with hpos | hneg
        · linarith
        · linarith [x.1.2.1]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with hypos | hyneg
      · right
        exact Prod.ext (Subtype.ext hx₁) (Subtype.ext (by linarith))
      · left
        exact Prod.ext (Subtype.ext hx₁) (Subtype.ext (by linarith))
    · rintro (rfl | rfl)
      · ext b
        cases b <;> simp [squareBoolMetric, squareBoolDist]; norm_num
      · ext b
        cases b <;> simp [squareBoolMetric, squareBoolDist]; norm_num

/-- Alias for `square_domain_circle_and_map_counterexample`. -/
theorem square_domain_circle_not_four_points :
    ∃ (_ : PartialOrder C(Bool, ℂ)) (_ : StarOrderedRing C(Bool, ℂ))
      (d : CStarValuedMetricSpace (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) C(Bool, ℂ)),
      let x₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨-1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩⟩
      let p₁ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩⟩
      let p₂ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩⟩
      (-3 / 2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 ∧
      p₁ ≠ p₂ ∧
      d.circle x₀ 1 = {p₁, p₂} ∧
      ((-3 / 2 : ℝ), (-2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((-3 / 2 : ℝ), (2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 / 2 : ℝ), (-2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 / 2 : ℝ), (2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ((1 : ℝ), (5 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  square_domain_circle_and_map_counterexample

end Examples7And12SquareDomain

section Example9ExponentialMetric

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- A $2 \times 2$ diagonal complex matrix with nonnegative real entries `a, b` is positive in
the Loewner order on `Matrix (Fin 2) (Fin 2) ℂ`. -/
private lemma diagonal_fin2_nonneg_of_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((Real.sqrt a : ℝ) : ℂ), ((Real.sqrt b : ℝ) : ℂ)]
  have hsq : Matrix.diagonal ![(a : ℂ), (b : ℂ)] = star S * S := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, add_zero,
        Matrix.star_apply, Complex.star_def, Complex.conj_ofReal, S]
      exact_mod_cast (Real.mul_self_sqrt ha).symm
    · simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        mul_zero, zero_add, Matrix.star_apply, Complex.star_def, Complex.conj_ofReal, S]
      exact_mod_cast (Real.mul_self_sqrt hb).symm
  rw [hsq]
  exact star_mul_self_nonneg S

/-- The exponential diagonal matrix distance
$d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|) \in M_2(\mathbb{C})$. -/
@[expose] noncomputable def expDiagComplexDist (α x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![((|Real.exp x - Real.exp y| : ℝ) : ℂ), ((α * |Real.exp x - Real.exp y| : ℝ) : ℂ)]

/-- The exponential diagonal metric $d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|)$ on
$\mathbb{R}$ valued in $M_2(\mathbb{C})$. -/
noncomputable def expDiagComplexMetric (α : ℝ) (hα : 0 ≤ α) :
    CStarValuedMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  dist := expDiagComplexDist α
  dist_nonneg x y :=
    diagonal_fin2_nonneg_of_ofReal (abs_nonneg _) (mul_nonneg hα (abs_nonneg _))
  dist_self x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [expDiagComplexDist]
  eq_of_dist_eq_zero {x y} h := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp only [expDiagComplexDist, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re, abs_eq_zero, sub_eq_zero] at h00
    exact Real.exp_injective h00
  dist_symm x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [expDiagComplexDist, abs_sub_comm]
  dist_triangle x y z := by
    rw [← sub_nonneg]
    have hdiff :
        expDiagComplexDist α x z + expDiagComplexDist α z y - expDiagComplexDist α x y =
        Matrix.diagonal
          ![((|Real.exp x - Real.exp z| + |Real.exp z - Real.exp y| -
                |Real.exp x - Real.exp y| : ℝ) : ℂ),
            ((α * (|Real.exp x - Real.exp z| + |Real.exp z - Real.exp y| -
                |Real.exp x - Real.exp y|) : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [expDiagComplexDist]
      · simp [expDiagComplexDist]
      · simp [expDiagComplexDist]
      · simp only [expDiagComplexDist, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq]
        norm_num
        ring
    rw [hdiff]
    have htri := sub_nonneg.mpr (abs_sub_le (Real.exp x) (Real.exp z) (Real.exp y))
    exact diagonal_fin2_nonneg_of_ofReal htri (mul_nonneg hα htri)

private lemma not_completeSpace_of_cauchySeq_not_tendsto
    {α : Type*} [PseudoMetricSpace α] (u : ℕ → α)
    (hc : CauchySeq u) (hno : ∀ L : α, ¬ Tendsto u atTop (𝓝 L)) :
    ¬ CompleteSpace α := by
  intro hcomp
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact hno L hL

/-- **Counterexample to completeness of the exponential diagonal metric**: for every
$\alpha \ge 0$, the space $(\mathbb{R}, M_2(\mathbb{C}), d)$ with
$d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|)$ is not complete: $u_n = -n$ is Cauchy
in $D(x, y) = \|d(x, y)\|$, yet no $L \in \mathbb{R}$ can satisfy $u_n \to L$ because
$e^{-n} \to 0 < e^L$. -/
theorem exp_metric_not_complete (α : ℝ) (hα : 0 ≤ α) :
    ¬ @CompleteSpace ℝ (expDiagComplexMetric α hα).inducedMetricSpace.toUniformSpace := by
  let msp : MetricSpace ℝ := (expDiagComplexMetric α hα).inducedMetricSpace
  let u : ℕ → ℝ := fun n ↦ -(n : ℝ)
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (u n)) atTop (𝓝 0) := by
    have hneg : Tendsto u atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg
  have hcauchy : @CauchySeq ℝ ℕ msp.toUniformSpace _ u := by
    rw [@Metric.cauchySeq_iff ℝ _ msp.toPseudoMetricSpace]
    intro ε hε
    set C : ℝ := max 1 α
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 α)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hexp_tendsto (ε / (2 * C))
      (div_pos hε (mul_pos (by norm_num) hC_pos))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : |Real.exp (u m)| < ε / (2 * C) := by
      simpa [Real.dist_eq] using hN m hm
    have hn' : |Real.exp (u n)| < ε / (2 * C) := by
      simpa [Real.dist_eq] using hN n hn
    have habs_lt : |Real.exp (u m) - Real.exp (u n)| < ε / C := by
      have htri : |Real.exp (u m) - Real.exp (u n)| ≤ |Real.exp (u m)| + |Real.exp (u n)| := by
        simpa [sub_eq_add_neg] using abs_add_le (Real.exp (u m)) (-Real.exp (u n))
      have hsum : |Real.exp (u m)| + |Real.exp (u n)| < ε / C := by
        have h2 : ε / (2 * C) + ε / (2 * C) = ε / C := by ring
        linarith
      exact lt_of_le_of_lt htri hsum
    have hnorm_le :
        @Dist.dist ℝ msp.toDist (u m) (u n) ≤ C * |Real.exp (u m) - Real.exp (u n)| := by
      change ‖(expDiagComplexMetric α hα).dist (u m) (u n)‖ ≤ _
      simp only [expDiagComplexMetric, expDiagComplexDist, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hC_pos) (abs_nonneg _))]
      intro i
      fin_cases i
      · simp only [Complex.ofReal_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
          Fin.isValue, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs, abs_abs]
        exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left 1 α)
      · simp only [Complex.ofReal_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
          Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_of_nonneg hα]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 α) (abs_nonneg _)
    have hmul_lt : C * |Real.exp (u m) - Real.exp (u n)| < ε := by
      have h1 := mul_lt_mul_of_pos_left habs_lt hC_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hC_pos)] at h1
    exact lt_of_le_of_lt hnorm_le hmul_lt
  refine @not_completeSpace_of_cauchySeq_not_tendsto ℝ msp.toPseudoMetricSpace u hcauchy
    (fun L hL ↦ ?_)
  have hexp_L : Tendsto (fun n : ℕ ↦ Real.exp (u n)) atTop (𝓝 (Real.exp L)) := by
    rw [@Metric.tendsto_atTop ℝ _ msp.toPseudoMetricSpace] at hL
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : @Dist.dist ℝ msp.toDist (u n) L < ε := hN n hn
    change ‖(expDiagComplexMetric α hα).dist (u n) L‖ < ε at hdist
    simp only [expDiagComplexMetric, expDiagComplexDist, Matrix.l2_opNorm_diagonal] at hdist
    have h0 := norm_le_pi_norm
      ![((|Real.exp (u n) - Real.exp L| : ℝ) : ℂ), ((α * |Real.exp (u n) - Real.exp L| : ℝ) : ℂ)]
      0
    simp only [Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs, abs_abs] at h0
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h0 hdist
  have heq_zero : Real.exp L = 0 := tendsto_nhds_unique hexp_L hexp_tendsto
  exact ne_of_gt (Real.exp_pos L) heq_zero

end Example9ExponentialMetric

section Theorems9To11Uniqueness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Empty-circle counterexample to fixed-circle uniqueness**: nonemptiness of
$C_{x_0, r}^{C^*}$ cannot be omitted from the uniqueness theorems; re-exported from
`FixedCircleUniqueness.counterexample_nonempty_required_for_uniqueness`. -/
theorem uniqueness_empty_circle_counterexample :
    ∃ (_ : PartialOrder ℂ) (_ : StarOrderedRing ℂ),
      let d := discreteMetric (Fin 2) (1 : ℂ) zero_le_one one_ne_zero
      let T : Fin 2 → Fin 2 := id
      (∀ x ∈ d.circle 0 2, d.dist x (T x) ≤ d.dist x 0 - d.dist (T x) 0) ∧
      (∀ x ∈ d.circle 0 2, (2 : ℂ) ≤ d.dist (T x) 0) ∧
      (∃ c : ℂ, ‖c‖ < 1 ∧
        ∀ x ∈ d.circle 0 2, ∀ y ∉ d.circle 0 2,
          d.dist (T x) (T y) ≤ star c * d.dist x y * c) ∧
      IsFixedCircle d T 0 0 ∧
      ¬ (d.circle 0 0 ⊆ d.circle 0 2) :=
  counterexample_nonempty_required_for_uniqueness

/-- **Proper-subcircle counterexample to fixed-circle set-equality uniqueness**: maximality cannot
be omitted from the set-equality uniqueness conclusion; re-exported from
`FixedCircleUniqueness.counterexample_maximality_required_for_eq_uniqueness`. -/
theorem uniqueness_proper_subcircle_counterexample :
    ∃ (_ : PartialOrder ℂ) (_ : StarOrderedRing ℂ) (d : CStarValuedMetricSpace (Fin 3) ℂ),
      let T : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 1 else x
      (d.circle 0 1).Nonempty ∧
      (∀ x ∈ d.circle 0 1, d.dist x (T x) ≤ d.dist x 0 - d.dist (T x) 0) ∧
      (∀ x ∈ d.circle 0 1, (1 : ℂ) ≤ d.dist (T x) 0) ∧
      (∃ c : ℂ, ‖c‖ < 1 ∧
        ∀ x ∈ d.circle 0 1, ∀ y ∉ d.circle 0 1,
          d.dist (T x) (T y) ≤ star c * d.dist x y * c) ∧
      IsFixedCircle d T 1 0 ∧
      d.circle 1 0 ≠ d.circle 0 1 :=
  counterexample_maximality_required_for_eq_uniqueness

/-- Scalar distance on $\mathrm{Fin}\, 3$ with $d_0(0, 1) = d_0(0, 2) = 1$ and
$d_0(1, 2) = 1/4$. -/
@[expose] noncomputable def threePointBaseDist (x y : Fin 3) : ℝ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 1 / 4

/-- Matrix-valued distance on $\mathrm{Fin}\, 3$ given by
$d(x, y) = \mathrm{diag}(d_0(x, y), 3 d_0(x, y)) \in M_2(\mathbb{C})$. -/
@[expose] noncomputable def threePointMatrixDist (x y : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((threePointBaseDist x y : ℝ) : ℂ), ((3 * threePointBaseDist x y : ℝ) : ℂ)]

/-- Three-point $C^*$-valued metric valued in $M_2(\mathbb{C})$ with
$d(x, y) = \mathrm{diag}(d_0(x, y), 3 d_0(x, y))$. -/
noncomputable def threePointMatrixMetric :
    CStarValuedMetricSpace (Fin 3) (Matrix (Fin 2) (Fin 2) ℂ) where
  dist := threePointMatrixDist
  dist_nonneg x y := by
    have hnonneg : 0 ≤ threePointBaseDist x y := by
      fin_cases x <;> fin_cases y <;> norm_num [threePointBaseDist]
    exact diagonal_fin2_nonneg_of_ofReal hnonneg (by linarith)
  dist_self x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [threePointMatrixDist, threePointBaseDist]
  eq_of_dist_eq_zero {x y} h := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    fin_cases x <;> fin_cases y <;> simp [threePointMatrixDist, threePointBaseDist] at h00 ⊢
  dist_symm x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [threePointMatrixDist, threePointBaseDist]
  dist_triangle x y z := by
    rw [← sub_nonneg]
    have htri : 0 ≤ threePointBaseDist x z + threePointBaseDist z y - threePointBaseDist x y := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threePointBaseDist]
    have hdiff :
        threePointMatrixDist x z + threePointMatrixDist z y - threePointMatrixDist x y =
        Matrix.diagonal
          ![((threePointBaseDist x z + threePointBaseDist z y -
                threePointBaseDist x y : ℝ) : ℂ),
            ((3 * (threePointBaseDist x z + threePointBaseDist z y -
                threePointBaseDist x y) : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [threePointMatrixDist]
      · simp [threePointMatrixDist]
      · simp [threePointMatrixDist]
      · simp only [threePointMatrixDist, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq]
        norm_num
        ring
    rw [hdiff]
    exact diagonal_fin2_nonneg_of_ofReal htri (by linarith)

/-- **Matrix-valued proper-subcircle counterexample in $M_2(\mathbb{C})$ with $\alpha = 3$**:
on $(\mathrm{Fin}\, 3, M_2(\mathbb{C}), d)$ with
$d(0, 1) = d(0, 2) = \mathrm{diag}(1, 3)$ and $d(1, 2) = \mathrm{diag}(1/4, 3/4)$, the map
$T(0) = 1, T(1) = 1, T(2) = 2$ satisfies Caristi's circle inequalities and the Banach
outside-contraction inequality with $c = \mathrm{diag}(1/2, 1/2)$ ($\|c\| = 1/2 < 1$) on the
nonempty circle $C_{0, \mathrm{diag}(1, 3)}^{C^*} = \{1, 2\}$, yet $C_{1, 0}^{C^*} = \{1\}$ is a
proper fixed sub-circle ($C_{1, 0}^{C^*} \ne C_{0, \mathrm{diag}(1, 3)}^{C^*}$). -/
theorem matrix_alpha3_proper_subcircle_counterexample :
    let d := threePointMatrixMetric
    let r₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (3 : ℂ)]
    let T : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 1 else x
    (d.circle 0 r₁).Nonempty ∧
    (∀ x ∈ d.circle 0 r₁, d.dist x (T x) ≤ d.dist x 0 - d.dist (T x) 0) ∧
    (∀ x ∈ d.circle 0 r₁, r₁ ≤ d.dist (T x) 0) ∧
    (∃ c : Matrix (Fin 2) (Fin 2) ℂ, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle 0 r₁, ∀ y ∉ d.circle 0 r₁,
        d.dist (T x) (T y) ≤ star c * d.dist x y * c) ∧
    IsFixedCircle d T 1 0 ∧
    d.circle 1 0 ≠ d.circle 0 r₁ := by
  dsimp only
  set d := threePointMatrixMetric
  set r₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (3 : ℂ)]
  have h1 : (1 : Fin 3) ∈ d.circle 0 r₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, r₁, threePointMatrixMetric, threePointMatrixDist, threePointBaseDist]
  have h2 : (2 : Fin 3) ∈ d.circle 0 r₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, r₁, threePointMatrixMetric, threePointMatrixDist, threePointBaseDist]
  refine ⟨⟨1, h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    fin_cases x
    · exfalso
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hx
      simp [d, r₁, threePointMatrixMetric] at h00
    · simp
    · simp
  · intro x hx
    fin_cases x
    · exfalso
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hx
      simp [d, r₁, threePointMatrixMetric] at h00
    · exact le_of_eq h1.symm
    · exact le_of_eq h2.symm
  · refine ⟨Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)], ?_, fun x hx y hy ↦ ?_⟩
    · simp only [Matrix.l2_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
      intro i
      fin_cases i <;> norm_num
    · fin_cases x <;> fin_cases y
      · exfalso
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hx
        simp [d, r₁, threePointMatrixMetric] at h00
      · exfalso
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hx
        simp [d, r₁, threePointMatrixMetric] at h00
      · exfalso
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hx
        simp [d, r₁, threePointMatrixMetric] at h00
      · have hzero :
            d.dist (if (⟨1, by omega⟩ : Fin 3) = 0 then 1 else ⟨1, by omega⟩)
              (if (⟨0, by omega⟩ : Fin 3) = 0 then 1 else ⟨0, by omega⟩) = 0 := by
          simp
        rw [hzero]
        have hconj := star_left_conjugate_le_conjugate (d.dist_nonneg ⟨1, by omega⟩ ⟨0, by omega⟩)
          (Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)])
        simpa using hconj
      · exact False.elim (hy h1)
      · exact False.elim (hy h2)
      · rw [← sub_nonneg]
        have hdiff :
            star (Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)]) *
                d.dist ⟨2, by omega⟩ ⟨0, by omega⟩ *
                Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] -
              d.dist (if (⟨2, by omega⟩ : Fin 3) = 0 then 1 else ⟨2, by omega⟩)
                (if (⟨0, by omega⟩ : Fin 3) = 0 then 1 else ⟨0, by omega⟩) =
            Matrix.diagonal ![(0 : ℂ), (0 : ℂ)] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [d, threePointMatrixMetric, threePointMatrixDist, threePointBaseDist,
              Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
        rw [hdiff]
        exact diagonal_fin2_nonneg_of_ofReal le_rfl le_rfl
      · exact False.elim (hy h1)
      · exact False.elim (hy h2)
  · intro x hx
    simp only [CStarValuedMetricSpace.mem_circle_iff, CStarValuedMetricSpace.dist_eq_zero] at hx
    subst hx
    simp
  · intro heq
    have hmem : (2 : Fin 3) ∈ d.circle 1 0 := heq ▸ h2
    simp only [CStarValuedMetricSpace.mem_circle_iff, CStarValuedMetricSpace.dist_eq_zero] at hmem
    exact absurd hmem (by decide)

end Theorems9To11Uniqueness

end Papers.arxiv_2104_03070
