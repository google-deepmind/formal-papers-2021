module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs
public import Papers.arxiv_2107_05816.ApplicationsETLS
public import PaperLib.Optimization.Conic.HomogQCQPConjectures

import Papers.arxiv_2107_05816.StrictLocalMinimizers

/-!
# Applications to `(TRS)` and Conjecture Bridges

Formalization of the `(TRS)` results in Section 4.3 and the Section 5 conjecture
bridges of `HCDT_20200429.tex` (`arXiv:2107.05816v2`):
1. Trust-region subproblem `(TRS)` (`\cite{Wang20}`, Theorem 4.6).
2. Ellipsoid-regularized total least squares `(ETLS)` is exported from `ApplicationsETLS`.
3. Section 5 open-conjecture bridges and Conjecture 5.8 counterexample.

## Main declarations

- `(TRS)`: `isStrictLocalNonGlobalMinOn_of_isLocalNonGlobalMinOn_trs`,
  `isLocalNonGlobalMinOn_trs_iff`, `exists_trs_localNonGlobalMin_witness_fin_two`
- Section 5: `conjecture55_atMostFour_strictLocalNonGlobalMin`,
  `conjecture58_nonStrict_localNonGlobalMin_sufficient`,
  `conjecture58_literal_false_fin_three`

## Source correspondence & errata

Section 4.3 and Section 5 Conjectures 5.5 and 5.8 (`arXiv:2107.05816v2`).
Errata: Conjecture 5.8 (`HCDT_20200429.tex:1312-1318`) omits `A₀ + α A₁ + β A₂ ⋡ 0`; without it,
global minimizers with PSD Lagrangian Hessian satisfy all literal hypotheses (even under LICQ),
disproved in `conjecture58_literal_false_fin_three` and repaired in
`conjecture58_nonStrict_localNonGlobalMin_sufficient`.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

section SharedHelpers

private lemma symm_dot_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dot_mulVec_polar {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ M *ᵥ v.ofLp = (quadForm M (v + u) - quadForm M v - quadForm M u) / 2 := by
  rw [quadForm_add hM v u]; ring

private lemma dot_self_eq_norm_sq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma posDef_of_quadForm_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hpos : ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → 0 < quadForm M x) : M.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun w hw ↦ by
    rw [star_trivial]; exact hpos (WithLp.toLp 2 w) fun h0 ↦
      hw (funext fun k ↦ congr_arg (fun z ↦ z k) h0)

private lemma norm_sq_split {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ‖w‖ ^ 2 = ‖WithLp.toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + (w (Sum.inr ())) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma pullback_min_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {f₁ : E₁ → ℝ} {S₁ : Set E₁} {f₂ : E₂ → ℝ} {S₂ : Set E₂} {lift : E₁ → E₂} {proj : E₂ → E₁}
    {U : Set E₂} {x : E₁} (hpl : ∀ u, proj (lift u) = u) (hlc : Continuous lift)
    (hpc : ContinuousAt proj (lift x)) (hlm : ∀ u, lift u ∈ S₂ ↔ u ∈ S₁) (hUo : IsOpen U)
    (hxU : lift x ∈ U) (hpm : ∀ w ∈ S₂ ∩ U, proj w ∈ S₁ ∧ lift (proj w) = w)
    (hobj : ∀ u, f₂ (lift u) = f₁ u) :
    (IsLocalMinOn f₁ S₁ x ↔ IsLocalMinOn f₂ S₂ (lift x)) ∧
      (IsStrictLocalMinOn f₁ S₁ x ↔ IsStrictLocalMinOn f₂ S₂ (lift x)) := by
  have htproj : Tendsto proj (𝓝[S₂ ∩ U] (lift x)) (𝓝[S₁] x) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [hpl x] using hpc.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw ↦ (hpm w hw).1)⟩
  have htlift : Tendsto lift (𝓝[S₁] x) (𝓝[S₂] (lift x)) := tendsto_nhdsWithin_iff.2
    ⟨(hlc.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun u hu ↦ (hlm u).mpr hu)⟩
  have hnhds : 𝓝[S₂ ∩ U] (lift x) = 𝓝[S₂] (lift x) := by
    rw [Set.inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hUo.mem_nhds hxU))]
  refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, ?_⟩
  · change ∀ᶠ w in 𝓝[S₂] (lift x), f₂ (lift x) ≤ f₂ w; rw [← hnhds]
    filter_upwards [htproj.eventually hm, self_mem_nhdsWithin] with w hw hwm
    change f₁ x ≤ f₁ (proj w) at hw; rwa [← hobj x, ← hobj (proj w), (hpm w hwm).2] at hw
  · filter_upwards [htlift.eventually hm] with u hu
    change f₂ (lift x) ≤ f₂ (lift u) at hu; rwa [hobj x, hobj u] at hu
  · simp only [isStrictLocalMinOn_iff]; refine ⟨fun ⟨hxm, hs⟩ ↦ ⟨(hlm x).mpr hxm, ?_⟩,
      fun ⟨hxm, hs⟩ ↦ ⟨(hlm x).mp hxm, ?_⟩⟩
    · rw [← eventually_nhdsWithin_iff]; change ∀ᶠ w in 𝓝[S₂] (lift x), _; rw [← hnhds]
      filter_upwards [htproj.eventually (eventually_nhdsWithin_iff.2 hs),
        self_mem_nhdsWithin] with w hw hwm hwne
      have hweq := (hpm w hwm).2; have hlt := hw fun h0 ↦ hwne (by rw [← hweq, h0])
      rwa [← hobj x, ← hobj (proj w), hweq] at hlt
    · rw [← eventually_nhdsWithin_iff]
      filter_upwards [htlift.eventually (eventually_nhdsWithin_iff.2 hs)] with u hu hune
      have hlt := hu fun h0 ↦ hune (by rw [← hpl u, h0, hpl x]); rwa [hobj x, hobj u] at hlt

end SharedHelpers

/-! ### 1. Trust-Region Subproblem `(TRS)` (Wang–Xia Theorem 4.6) -/

section TRSApplication

private def trsLift {n : Type*} (y : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim y.ofLp (fun _ ↦ 1))

private def trsProj {n : Type*} (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)

private lemma trsLift_eq_of_inr_eq_one {n : Type*}
    {w : EuclideanSpace ℝ (n ⊕ Unit)} (hw : w (Sum.inr ()) = 1) : trsLift (trsProj w) = w := by
  ext (i | _) <;> [rfl; exact hw.symm]

private lemma quadForm_trsHomogA₀_trsLift {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (b : n → ℝ) (y : EuclideanSpace ℝ n) :
    quadForm (trsHomogA₀ Q b) (trsLift y) = trsObj Q b y := by
  rw [quadForm_trsHomogA₀, trsObj_apply]
  change y.ofLp ⬝ᵥ Q *ᵥ y.ofLp + 2 * 1 * (b ⬝ᵥ y.ofLp) = _; ring

private lemma trsLift_mem_qq2FeasibleSet_iff {n : Type*} [Fintype n] [DecidableEq n]
    (y : EuclideanSpace ℝ n) :
    trsLift y ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) ↔
      y ∈ trsFeasibleSet := by
  rw [mem_qq2FeasibleSet_trsHomog_iff, mem_trsFeasibleSet_iff_dotProduct]
  change (1 : ℝ) ^ 2 = 1 ∧ y.ofLp ⬝ᵥ y.ofLp ≤ 1 ↔ _; norm_num

private lemma hasPencilPosDef_trsHomog {n : Type*} [Finite n] [DecidableEq n] :
    HasPencilPosDef (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) := by
  have := Fintype.ofFinite n
  refine ⟨1, 1, posDef_of_quadForm_pos
    ((trsHomogA₁_isSymm.smul 1).add (trsHomogA₂_isSymm.smul 1)) fun x hx ↦ ?_⟩
  rw [quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix, quadForm_trsHomogA₁,
    quadForm_trsHomogA₂, one_mul, one_mul, show (x.ofLp ∘ Sum.inl) ⬝ᵥ (x.ofLp ∘ Sum.inl) =
      ‖(WithLp.toLp 2 (x.ofLp ∘ Sum.inl) : EuclideanSpace ℝ n)‖ ^ 2 from by
      simpa using dot_self_eq_norm_sq (WithLp.toLp 2 (x.ofLp ∘ Sum.inl)),
    add_comm, ← norm_sq_split x]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma hasSlaterQQ2_trsHomog {n : Type*} [Fintype n] [DecidableEq n] :
    HasSlaterQQ2 (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) :=
  ⟨trsLift 0, by rw [quadForm_trsHomogA₁]; norm_num [trsLift],
    by rw [quadForm_trsHomogA₂]; simp [trsLift]⟩

private lemma trsHomog_min_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (b : n → ℝ) (y : EuclideanSpace ℝ n) :
    (IsLocalMinOn (trsObj Q b) trsFeasibleSet y ↔
      IsLocalMinOn (quadForm (trsHomogA₀ Q b))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) (trsLift y)) ∧
    (IsStrictLocalMinOn (trsObj Q b) trsFeasibleSet y ↔
      IsStrictLocalMinOn (quadForm (trsHomogA₀ Q b))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) (trsLift y)) :=
  pullback_min_iff (U := {w : EuclideanSpace ℝ (n ⊕ Unit) | 0 < w (Sum.inr ())})
    (fun _ ↦ by ext _; rfl)
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : n ⊕ Unit ↦ ℝ)).comp
      (continuous_pi fun | Sum.inl i => PiLp.continuous_apply 2 _ i
                          | Sum.inr _ => continuous_const))
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : n ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Sum.inl i))).continuousAt
    trsLift_mem_qq2FeasibleSet_iff
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Sum.inr ()))) (by norm_num [trsLift])
    (fun w ⟨hw1, hw2⟩ ↦ let hf := (mem_qq2FeasibleSet_trsHomog_iff w).mp hw1
      ⟨(mem_trsFeasibleSet_iff_dotProduct _).mpr hf.2, trsLift_eq_of_inr_eq_one
        ((sq_eq_one_iff.mp hf.1).resolve_right fun h ↦ by linarith [show (0 : ℝ) < _ from hw2])⟩)
    (quadForm_trsHomogA₀_trsLift Q b)

private lemma trsHomog_not_isMinOn_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (b : n → ℝ) (y : EuclideanSpace ℝ n) :
    ¬ IsMinOn (trsObj Q b) trsFeasibleSet y ↔
      ¬ IsMinOn (quadForm (trsHomogA₀ Q b))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) (trsLift y) := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, not_forall, not_le, exists_prop]
  refine ⟨fun ⟨u, hu, hlt⟩ ↦ ⟨trsLift u, (trsLift_mem_qq2FeasibleSet_iff u).mpr hu,
    by rwa [quadForm_trsHomogA₀_trsLift, quadForm_trsHomogA₀_trsLift]⟩, fun ⟨w, hw, hlt⟩ ↦ ?_⟩
  rw [mem_qq2FeasibleSet_trsHomog_iff] at hw; rcases sq_eq_one_iff.mp hw.1 with hz1 | hzm1
  · exact ⟨trsProj w, (mem_trsFeasibleSet_iff_dotProduct _).mpr hw.2, by
      rwa [← quadForm_trsHomogA₀_trsLift, ← quadForm_trsHomogA₀_trsLift,
        trsLift_eq_of_inr_eq_one hz1]⟩
  · exact ⟨trsProj (-w),
      by rw [mem_trsFeasibleSet_iff_dotProduct]; simpa [trsProj, dotProduct] using hw.2, by
      rwa [← quadForm_trsHomogA₀_trsLift, ← quadForm_trsHomogA₀_trsLift,
        trsLift_eq_of_inr_eq_one (by simp [hzm1]), quadForm_neg]⟩

private lemma dot_trsHomogA₁_trsLift {n : Type*} [Fintype n]
    (v : EuclideanSpace ℝ (n ⊕ Unit)) (y : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ trsHomogA₁ *ᵥ (trsLift y).ofLp = v (Sum.inr ()) := by
  rw [dot_mulVec_polar trsHomogA₁_isSymm, quadForm_trsHomogA₁, quadForm_trsHomogA₁,
    quadForm_trsHomogA₁]; change ((1 + v (Sum.inr ())) ^ 2 - 1 ^ 2 - v (Sum.inr ()) ^ 2) / 2 = _
  ring

private lemma dot_trsHomogA₂_trsLift {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ (n ⊕ Unit)) (y : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ trsHomogA₂ *ᵥ (trsLift y).ofLp = (v.ofLp ∘ Sum.inl) ⬝ᵥ y.ofLp := by
  rw [dot_mulVec_polar trsHomogA₂_isSymm, quadForm_trsHomogA₂, quadForm_trsHomogA₂,
    quadForm_trsHomogA₂]
  change ((y.ofLp + v.ofLp ∘ Sum.inl) ⬝ᵥ (y.ofLp + v.ofLp ∘ Sum.inl) -
    y.ofLp ⬝ᵥ y.ofLp - (v.ofLp ∘ Sum.inl) ⬝ᵥ (v.ofLp ∘ Sum.inl)) / 2 = _
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm y.ofLp]; ring

private lemma trs_card_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 1) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ)
    (y : EuclideanSpace ℝ n) :
    (IsLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y →
      IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y ∧
        ∃ μ : ℝ, 0 < μ ∧ (Q + μ • 1) *ᵥ y.ofLp + b = 0 ∧ y.ofLp ⬝ᵥ y.ofLp = 1 ∧
          (∀ v : EuclideanSpace ℝ n, v ≠ 0 → v.ofLp ⬝ᵥ y.ofLp = 0 →
            0 < v.ofLp ⬝ᵥ (Q + μ • 1) *ᵥ v.ofLp) ∧ ¬ (Q + μ • 1).PosSemidef) ∧
    ((∃ μ : ℝ, 0 < μ ∧ (Q + μ • 1) *ᵥ y.ofLp + b = 0 ∧ y.ofLp ⬝ᵥ y.ofLp = 1 ∧
      (∀ v : EuclideanSpace ℝ n, v ≠ 0 → v.ofLp ⬝ᵥ y.ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (Q + μ • 1) *ᵥ v.ofLp) ∧ ¬ (Q + μ • 1).PosSemidef) →
      IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y) := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
  have huniq : ∀ j : n, j = i₀ := fun j ↦ Fintype.card_le_one_iff.mp hcard.le j i₀
  let q₀ : ℝ := Q i₀ i₀; let b₀ : ℝ := b i₀; let y₀ : ℝ := y i₀
  let e : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have he_eq : ∀ u : EuclideanSpace ℝ n, u = e (u i₀) := fun u ↦ by
    ext j; simp [e, huniq j]
  have hsum : ∀ f : n → ℝ, ∑ j : n, f j = f i₀ := fun f ↦
    Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hdot : ∀ u v : EuclideanSpace ℝ n, u.ofLp ⬝ᵥ v.ofLp = u i₀ * v i₀ := fun u v ↦ by
    simp [dotProduct, hsum]
  have he_feas : ∀ t : ℝ, e t ∈ trsFeasibleSet ↔ t ^ 2 ≤ 1 := fun t ↦ by
    rw [mem_trsFeasibleSet_iff_dotProduct, hdot]; simp [e, sq]
  have hobj : ∀ u : EuclideanSpace ℝ n, trsObj Q b u = q₀ * (u i₀) ^ 2 + 2 * b₀ * (u i₀) :=
    fun u ↦ by
      rw [trsObj_apply]; simp [dotProduct, mulVec, hsum, q₀, b₀]; ring
  have hgrad_iff : ∀ μ : ℝ, ((Q + μ • 1) *ᵥ y.ofLp + b = 0) ↔ (q₀ + μ) * y₀ + b₀ = 0 := fun μ ↦ by
    constructor
    · intro h; have hi := congr_fun h i₀
      simpa [mulVec, dotProduct, hsum, q₀, b₀, y₀] using hi
    · intro h; ext j; rw [huniq j]
      simpa [mulVec, dotProduct, hsum, q₀, b₀, y₀] using h
  have hpsd_iff : ∀ μ : ℝ, (Q + μ • 1).PosSemidef ↔ 0 ≤ q₀ + μ := fun μ ↦ by
    refine ⟨fun hp ↦ ?_, fun hnn ↦ PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hQ.add (Matrix.isSymm_one.smul μ))) fun w ↦ ?_⟩
    · have h0 := hp.dotProduct_mulVec_nonneg (e 1).ofLp
      simpa [dotProduct, mulVec, hsum, q₀, e] using h0
    · rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, dotProduct, hsum, mulVec, dotProduct, hsum, dotProduct, hsum]
      rw [show w i₀ * (Q i₀ i₀ * w i₀) + μ * (w i₀ * w i₀) = (q₀ + μ) * w i₀ ^ 2 by
        dsimp [q₀]; ring]
      exact mul_nonneg hnn (sq_nonneg (w i₀))
  have hstrict_of : ∀ {μ : ℝ}, 0 < μ → (q₀ + μ) * y₀ + b₀ = 0 → y₀ ^ 2 = 1 → q₀ + μ < 0 →
      IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y := by
    intro μ hμ hg hy1 hqμ
    have hdiff : ∀ t : ℝ, (q₀ * t ^ 2 + 2 * b₀ * t) - (q₀ * y₀ ^ 2 + 2 * b₀ * y₀) =
        (1 - y₀ * t) * (2 * μ + q₀ * (1 - y₀ * t)) := fun t ↦ by
      have hb : b₀ = -(q₀ + μ) * y₀ := by linarith
      rw [hb]; linear_combination (q₀ + 2 * μ - q₀ * t ^ 2) * hy1
    have hfeas_y : y ∈ trsFeasibleSet := by rw [he_eq y, he_feas]; exact hy1.le
    refine ⟨⟨hfeas_y, Metric.eventually_nhds_iff.mpr
        ⟨min 1 (μ / (|q₀| + 1)), lt_min one_pos (div_pos hμ (by positivity)),
        fun u hu hu_feas hu_ne ↦ ?_⟩⟩, e (-y₀), (he_feas _).mpr (by simpa using hy1.le), ?_⟩
    · rw [dist_eq_norm] at hu
      have hdist_i : |u i₀ - y₀| < min 1 (μ / (|q₀| + 1)) :=
        lt_of_le_of_lt (PiLp.norm_apply_le (p := 2) (u - y) i₀) hu
      have hu1 : (u i₀) ^ 2 ≤ 1 := by rwa [he_eq u, he_feas] at hu_feas
      have hne_i : u i₀ ≠ y₀ := fun h0 ↦ hu_ne (by rw [he_eq u, he_eq y, h0])
      set s : ℝ := 1 - y₀ * u i₀
      have hs_pos : 0 < s := by
        nlinarith [sq_nonneg (u i₀ - y₀), sq_pos_of_ne_zero (sub_ne_zero.mpr hne_i)]
      have hs_eq : s = y₀ * (y₀ - u i₀) := by nlinarith [hy1]
      have hs_lt : s < μ / (|q₀| + 1) := by
        have h1 : |y₀| = 1 := sq_eq_one_iff.mp hy1 |>.elim (fun h ↦ by simp [h])
          (fun h ↦ by simp [h])
        calc s = |s| := (abs_of_pos hs_pos).symm
          _ = |y₀| * |u i₀ - y₀| := by rw [hs_eq, abs_mul, abs_sub_comm]
          _ < μ / (|q₀| + 1) := by rw [h1, one_mul]; exact hdist_i.trans_le (min_le_right _ _)
      have hqs : 0 < 2 * μ + q₀ * s := by
        have h1 : |q₀ * s| ≤ |q₀| * s := by rw [abs_mul, abs_of_pos hs_pos]
        have h2 : |q₀| * s < μ := by
          have : |q₀| * s ≤ (|q₀| + 1) * s := by nlinarith [hs_pos]
          linarith [(lt_div_iff₀ (by positivity : 0 < |q₀| + 1)).mp hs_lt]
        linarith [neg_abs_le (q₀ * s)]
      rw [hobj u, hobj y]; change _ < _; linarith [hdiff (u i₀), mul_pos hs_pos hqs]
    · rw [hobj (e (-y₀)), hobj y]; simp only [e]
      have hs2 : 1 - y₀ * (-y₀) = 2 := by nlinarith [hy1]
      have hdiff2 := hdiff (-y₀); rw [hs2] at hdiff2; linarith
  have hdist_e : ∀ t : ℝ, dist (e t) y = |t - y₀| := fun t ↦
    (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, hsum, sq_abs]
      simp [e, y₀, Real.norm_eq_abs, sq_abs])
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hy_feas : y₀ ^ 2 ≤ 1 := by have h := hy.mem; rwa [he_eq y, he_feas] at h
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hy.isLocalMinOn)
    have hlocal : ∀ t : ℝ, t ^ 2 ≤ 1 → |t - y₀| < r →
        q₀ * y₀ ^ 2 + 2 * b₀ * y₀ ≤ q₀ * t ^ 2 + 2 * b₀ * t := fun t ht1 htr ↦ by
      have h1 := hr (by rw [hdist_e]; exact htr) ((he_feas t).mpr ht1)
      rwa [hobj y, hobj (e t)] at h1
    have hy1 : y₀ ^ 2 = 1 := by
      by_contra hne1
      have hlt1 : y₀ ^ 2 < 1 := lt_of_le_of_ne hy_feas hne1
      have hgap_pos : 0 < 1 - |y₀| := by
        have hsq : |y₀| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hlt1
        nlinarith [abs_nonneg y₀]
      have hgrad0 : q₀ * y₀ + b₀ = 0 := by
        by_contra hgnz
        set δ := min (r / 2) (min ((1 - |y₀|) / 2) (|q₀ * y₀ + b₀| / (|q₀| + 1)))
        have hδ_pos : 0 < δ :=
          lt_min (half_pos hr_pos) (lt_min (half_pos hgap_pos) (div_pos (abs_pos.mpr hgnz)
            (by positivity)))
        let s : ℝ := if 0 < q₀ * y₀ + b₀ then -δ else δ
        have hs_abs : |s| = δ := by dsimp [s]; split_ifs <;> simp [abs_of_pos hδ_pos]
        have htr : |(y₀ + s) - y₀| < r := by
          rw [add_sub_cancel_left, hs_abs]; exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have ht1 : (y₀ + s) ^ 2 ≤ 1 := by
          have hδ_le : δ ≤ (1 - |y₀|) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          have habs : |y₀ + s| ≤ 1 := (abs_add_le y₀ s).trans (by rw [hs_abs]; linarith)
          nlinarith [sq_abs (y₀ + s), abs_nonneg (y₀ + s)]
        have hle := hlocal (y₀ + s) ht1 htr
        have hsb : s * (q₀ * y₀ + b₀) = -(|q₀ * y₀ + b₀| * δ) := by
          dsimp [s]; split_ifs with hp
          · rw [abs_of_pos hp]; ring
          · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hgnz)]; ring
        have hqs : δ * q₀ ≤ |q₀ * y₀ + b₀| := by
          have h1 : δ ≤ |q₀ * y₀ + b₀| / (|q₀| + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h2 : δ * |q₀| ≤ |q₀ * y₀ + b₀| := by
            have := (le_div_iff₀ (by positivity : 0 < |q₀| + 1)).mp h1
            nlinarith [le_abs_self q₀, abs_nonneg (q₀ * y₀ + b₀)]
          nlinarith [le_abs_self q₀, hδ_pos.le]
        have hs2 : s ^ 2 = δ ^ 2 := by rw [← sq_abs, hs_abs]
        have hexp : (q₀ * (y₀ + s) ^ 2 + 2 * b₀ * (y₀ + s)) - (q₀ * y₀ ^ 2 + 2 * b₀ * y₀) =
            2 * (s * (q₀ * y₀ + b₀)) + s ^ 2 * q₀ := by ring
        rw [hsb, hs2] at hexp
        nlinarith [abs_pos.mpr hgnz, hδ_pos]
      have hq0_nn : 0 ≤ q₀ := by
        by_contra hqneg; push Not at hqneg
        set δ := min (r / 2) ((1 - |y₀|) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hgap_pos)
        have htr : |(y₀ + δ) - y₀| < r := by
          rw [add_sub_cancel_left, abs_of_pos hδ_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have ht1 : (y₀ + δ) ^ 2 ≤ 1 := by
          have hδ_le : δ ≤ (1 - |y₀|) / 2 := min_le_right _ _
          have habs : |y₀ + δ| ≤ 1 := (abs_add_le y₀ δ).trans (by rw [abs_of_pos hδ_pos]; linarith)
          nlinarith [sq_abs (y₀ + δ), abs_nonneg (y₀ + δ)]
        have hle := hlocal (y₀ + δ) ht1 htr
        have hexp : (q₀ * (y₀ + δ) ^ 2 + 2 * b₀ * (y₀ + δ)) - (q₀ * y₀ ^ 2 + 2 * b₀ * y₀) =
            2 * δ * (q₀ * y₀ + b₀) + δ ^ 2 * q₀ := by ring
        rw [hgrad0, mul_zero, zero_add] at hexp
        nlinarith [sq_pos_of_pos hδ_pos]
      obtain ⟨_, _, u, _, hlt_u⟩ := hy
      rw [hobj y, hobj u] at hlt_u
      have hexp : (q₀ * (u i₀) ^ 2 + 2 * b₀ * (u i₀)) - (q₀ * y₀ ^ 2 + 2 * b₀ * y₀) =
          q₀ * (u i₀ - y₀) ^ 2 + 2 * (u i₀ - y₀) * (q₀ * y₀ + b₀) := by ring
      rw [hgrad0, mul_zero, add_zero] at hexp
      change q₀ * (u i₀) ^ 2 + 2 * b₀ * (u i₀) < q₀ * y₀ ^ 2 + 2 * b₀ * y₀ at hlt_u
      linarith [mul_nonneg hq0_nn (sq_nonneg (u i₀ - y₀))]
    let μ : ℝ := -(q₀ + b₀ * y₀)
    have hg : (q₀ + μ) * y₀ + b₀ = 0 := by
      dsimp [μ]; linear_combination -b₀ * hy1
    have hdiff : ∀ t : ℝ, (q₀ * t ^ 2 + 2 * b₀ * t) - (q₀ * y₀ ^ 2 + 2 * b₀ * y₀) =
        (1 - y₀ * t) * (2 * μ + q₀ * (1 - y₀ * t)) := fun t ↦ by
      have hb : b₀ = -(q₀ + μ) * y₀ := by linarith
      rw [hb]; linear_combination (q₀ + 2 * μ - q₀ * t ^ 2) * hy1
    have hray : ∀ s : ℝ, 0 < s → s < min 1 r → 0 ≤ 2 * μ + q₀ * s := fun s hs0 hsr ↦ by
      let t : ℝ := (1 - s) * y₀
      have h1s : 1 - y₀ * t = s := by dsimp [t]; linear_combination -(1 - s) * hy1
      have ht1 : t ^ 2 ≤ 1 := by
        have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs0, hsr.trans_le (min_le_left _ _)]
        dsimp [t]; rw [mul_pow, hy1, mul_one]; exact h1
      have htr : |t - y₀| < r := by
        have hty : t - y₀ = -s * y₀ := by dsimp [t]; ring
        have h1 : |y₀| = 1 := sq_eq_one_iff.mp hy1 |>.elim (fun h ↦ by simp [h])
          (fun h ↦ by simp [h])
        rw [hty, abs_mul, abs_neg, abs_of_pos hs0, h1, mul_one]
        exact hsr.trans_le (min_le_right _ _)
      have hle := hlocal t ht1 htr
      have hd := hdiff t; rw [h1s] at hd
      by_contra! hneg; have hmul := mul_neg_of_pos_of_neg hs0 hneg; linarith
    have hμ_nn : 0 ≤ μ := by
      by_contra hneg; push Not at hneg
      set s := min (1 / 2) (min (r / 2) ((-μ) / (|q₀| + 1)))
      have hs0 : 0 < s :=
        lt_min (by norm_num) (lt_min (half_pos hr_pos) (div_pos (neg_pos.mpr hneg) (by positivity)))
      have hsr : s < min 1 r := lt_min ((min_le_left _ _).trans_lt (by norm_num))
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)))
      have hge := hray s hs0 hsr
      have h1 : s * |q₀| < -μ := by
        have hle1 : s ≤ (-μ) / (|q₀| + 1) := (min_le_right _ _).trans (min_le_right _ _)
        have hle2 := (le_div_iff₀ (by positivity : 0 < |q₀| + 1)).mp hle1
        nlinarith [hs0]
      nlinarith [le_abs_self q₀, mul_le_mul_of_nonneg_left (le_abs_self q₀) hs0.le]
    have hqμ : q₀ + μ < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨_, _, u, hu, hlt_u⟩ := hy
      have hu1 : (u i₀) ^ 2 ≤ 1 := by rwa [he_eq u, he_feas] at hu
      set s : ℝ := 1 - y₀ * u i₀
      have hs0 : 0 ≤ s := by nlinarith [sq_nonneg (y₀ - u i₀)]
      have hs2 : s ≤ 2 := by nlinarith [sq_nonneg (y₀ + u i₀)]
      have hlin : 0 ≤ 2 * μ + q₀ * s := by
        have h1 : 2 * μ + q₀ * s = μ * (2 - s) + (q₀ + μ) * s := by ring
        rw [h1]; exact add_nonneg (mul_nonneg hμ_nn (by linarith)) (mul_nonneg hge hs0)
      rw [hobj y, hobj u] at hlt_u
      change q₀ * (u i₀) ^ 2 + 2 * b₀ * (u i₀) < q₀ * y₀ ^ 2 + 2 * b₀ * y₀ at hlt_u
      linarith [hdiff (u i₀), mul_nonneg hs0 hlin]
    have hμ_pos : 0 < μ := by
      refine lt_of_le_of_ne hμ_nn (fun h0 ↦ ?_)
      have hq_neg : q₀ < 0 := by linarith
      set s := (min 1 r) / 2
      have hs0 : 0 < s := half_pos (lt_min one_pos hr_pos)
      have hsr : s < min 1 r := half_lt_self (lt_min one_pos hr_pos)
      have hge := hray s hs0 hsr
      rw [← h0, mul_zero, zero_add] at hge
      nlinarith [mul_neg_of_pos_of_neg hs0 hq_neg]
    have hssoc : ∀ v : EuclideanSpace ℝ n, v ≠ 0 → v.ofLp ⬝ᵥ y.ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (Q + μ • 1) *ᵥ v.ofLp := fun v hvne hvy ↦ by
      rw [hdot] at hvy
      have hy0_ne : y₀ ≠ 0 := fun h0 ↦ by rw [h0] at hy1; norm_num at hy1
      have hv0 : v i₀ = 0 := (mul_eq_zero.mp hvy).resolve_right hy0_ne
      exfalso; apply hvne; rw [he_eq v, hv0]; ext j; simp [e]
    exact ⟨hstrict_of hμ_pos hg hy1 hqμ, μ, hμ_pos, (hgrad_iff μ).mpr hg,
      by rw [hdot, ← sq]; exact hy1, hssoc, fun hp ↦ hqμ.not_ge ((hpsd_iff μ).mp hp)⟩
  · rintro ⟨μ, hμ, hgrad, hy1_dot, _, hnot_psd⟩
    have hy1 : y₀ ^ 2 = 1 := by rw [hdot, ← sq] at hy1_dot; exact hy1_dot
    have hg : (q₀ + μ) * y₀ + b₀ = 0 := (hgrad_iff μ).mp hgrad
    have hqμ : q₀ + μ < 0 := lt_of_not_ge fun hge ↦ hnot_psd ((hpsd_iff μ).mpr hge)
    exact hstrict_of hμ hg hy1 hqμ

/-- **Automatic strictness of local non-global minimizers of `(TRS)`** (`\cite{Wang20}`,
Theorem 4.6): every local non-global minimizer `y` of `trsObj Q b` on `trsFeasibleSet` is a
strict local non-global minimizer. -/
theorem isStrictLocalNonGlobalMinOn_of_isLocalNonGlobalMinOn_trs {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ)
    {y : EuclideanSpace ℝ n} (hy : IsLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y) :
    IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y := by
  classical
  by_cases hn : 2 ≤ Fintype.card n
  · have hn' : 3 ≤ Fintype.card (n ⊕ Unit) := by simp; omega
    have hx : IsLocalNonGlobalMinOn (quadForm (trsHomogA₀ Q b))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) (trsLift y) := by
      rw [isLocalNonGlobalMinOn_iff_not_isMinOn, trsLift_mem_qq2FeasibleSet_iff,
        ← (trsHomog_min_iff Q b y).1, ← trsHomog_not_isMinOn_iff,
        ← isLocalNonGlobalMinOn_iff_not_isMinOn]; exact hy
    rw [isStrictLocalNonGlobalMinOn_iff_not_isMinOn]
    refine ⟨?_, (isLocalNonGlobalMinOn_iff_not_isMinOn _ _ _).mp hy |>.2.2⟩
    by_contra hnot_strict
    obtain ⟨_, _, _, _, vBar, hvne, hv1, _, _, hdiff⟩ :=
      (not_isStrictLocalMinOn_qq2_iff hn' (trsHomogA₀_isSymm hQ b) trsHomogA₁_isSymm
        trsHomogA₂_isSymm hasPencilPosDef_trsHomog hasSlaterQQ2_trsHomog hx).mp
        fun hs ↦ hnot_strict ((trsHomog_min_iff Q b y).2.mpr hs)
    have hvinr : vBar (Sum.inr ()) = 0 := by rwa [dot_trsHomogA₁_trsLift] at hv1
    have hv_norm : (vBar.ofLp ∘ Sum.inl) ⬝ᵥ (vBar.ofLp ∘ Sum.inl) = 0 := by
      rw [quadForm_sub_matrix, quadForm_trsHomogA₂, quadForm_trsHomogA₁, hvinr] at hdiff; linarith
    apply hvne; ext (i | _)
    · exact congr_fun (dotProduct_self_eq_zero.mp hv_norm) i
    · exact hvinr
  · by_cases h0 : Fintype.card n = 0
    · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      exfalso
      obtain ⟨_, _, u, _, hlt⟩ := hy
      have hu : u = y := Subsingleton.elim u y
      rw [hu] at hlt
      exact lt_irrefl _ hlt
    · exact ((trs_card_eq_one_iff (by omega) hQ b y).1 hy).1

private lemma dot_trsHomog_grad {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (y : EuclideanSpace ℝ n) (α β : ℝ)
    (v : EuclideanSpace ℝ (n ⊕ Unit)) :
    v.ofLp ⬝ᵥ (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsLift y).ofLp =
      (v.ofLp ∘ Sum.inl) ⬝ᵥ ((Q + β • 1) *ᵥ y.ofLp + b) + v (Sum.inr ()) * (b ⬝ᵥ y.ofLp + α) := by
  have hdot₀ : v.ofLp ⬝ᵥ trsHomogA₀ Q b *ᵥ (trsLift y).ofLp =
      (v.ofLp ∘ Sum.inl) ⬝ᵥ (Q *ᵥ y.ofLp + b) + v (Sum.inr ()) * (b ⬝ᵥ y.ofLp) := by
    rw [dot_mulVec_polar (trsHomogA₀_isSymm hQ b), quadForm_trsHomogA₀, quadForm_trsHomogA₀,
      quadForm_trsHomogA₀]
    change ((y.ofLp + v.ofLp ∘ Sum.inl) ⬝ᵥ Q *ᵥ (y.ofLp + v.ofLp ∘ Sum.inl) +
        2 * (1 + v (Sum.inr ())) * (b ⬝ᵥ (y.ofLp + v.ofLp ∘ Sum.inl)) -
        (y.ofLp ⬝ᵥ Q *ᵥ y.ofLp + 2 * 1 * (b ⬝ᵥ y.ofLp)) - ((v.ofLp ∘ Sum.inl) ⬝ᵥ Q *ᵥ
        (v.ofLp ∘ Sum.inl) + 2 * v (Sum.inr ()) * (b ⬝ᵥ (v.ofLp ∘ Sum.inl)))) / 2 = _
    simp only [mulVec_add, add_dotProduct, dotProduct_add, symm_dot_mulVec hQ y.ofLp,
      dotProduct_comm b]; ring
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hdot₀, dot_trsHomogA₁_trsLift, dot_trsHomogA₂_trsLift]; ring

private lemma quadForm_trsHomog_embed {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (b : n → ℝ) (α β : ℝ) (u : EuclideanSpace ℝ n) :
    quadForm (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂)
        (WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0))) = quadForm (Q + β • 1) u := by
  let v : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0))
  change quadForm (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) v = quadForm (Q + β • 1) u
  rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix,
    quadForm_trsHomogA₀, quadForm_trsHomogA₁, quadForm_trsHomogA₂, quadForm_add_matrix,
    quadForm_smul_matrix, quadForm_one, quadForm_apply, show v.ofLp ∘ Sum.inl = u.ofLp from rfl,
    show v.ofLp (Sum.inr ()) = 0 from rfl, ← dot_self_eq_norm_sq u]; ring

private lemma trsHomog_kkt_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (y : EuclideanSpace ℝ n) :
    (trsLift y ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) ∧
      ∃ α β : ℝ, 0 < β ∧
        (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsLift y).ofLp = 0 ∧
        quadForm trsHomogA₂ (trsLift y) = 1 ∧
        ¬ (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂).PosSemidef ∧
        (∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 →
          v.ofLp ⬝ᵥ trsHomogA₁ *ᵥ (trsLift y).ofLp = 0 →
          v.ofLp ⬝ᵥ trsHomogA₂ *ᵥ (trsLift y).ofLp = 0 →
          0 < v.ofLp ⬝ᵥ (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ v.ofLp)) ↔
    ∃ μ : ℝ, 0 < μ ∧ (Q + μ • 1) *ᵥ y.ofLp + b = 0 ∧ y.ofLp ⬝ᵥ y.ofLp = 1 ∧
      (∀ v : EuclideanSpace ℝ n, v ≠ 0 → v.ofLp ⬝ᵥ y.ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (Q + μ • 1) *ᵥ v.ofLp) ∧ ¬ (Q + μ • 1).PosSemidef := by
  have hgrad_iff (α β : ℝ) :
      (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsLift y).ofLp = 0 ↔
        (Q + β • 1) *ᵥ y.ofLp + b = 0 ∧ b ⬝ᵥ y.ofLp + α = 0 := by
    refine ⟨fun h ↦ ⟨dotProduct_self_eq_zero.mp ?_, ?_⟩,
      fun ⟨h1, h2⟩ ↦ dotProduct_self_eq_zero.mp ?_⟩
    · have h0 := dot_trsHomog_grad hQ b y α β
        (WithLp.toLp 2 (Sum.elim ((Q + β • 1) *ᵥ y.ofLp + b) (fun _ ↦ 0)))
      rw [h, dotProduct_zero] at h0; simpa using h0.symm
    · have h0 := dot_trsHomog_grad hQ b y α β (WithLp.toLp 2 (Sum.elim 0 (fun _ ↦ 1)))
      rw [h, dotProduct_zero] at h0; simpa using h0.symm
    · have h0 := dot_trsHomog_grad hQ b y α β
        (WithLp.toLp 2 ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsLift y).ofLp))
      rwa [h1, h2, dotProduct_zero, mul_zero, add_zero] at h0
  have hpsd_iff {α β : ℝ}
      (hgrad : (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsLift y).ofLp = 0) :
      (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂).PosSemidef ↔ (Q + β • 1).PosSemidef := by
    let G := trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂
    have hGs : G.IsSymm :=
      ((trsHomogA₀_isSymm hQ b).add (trsHomogA₁_isSymm.smul α)).add (trsHomogA₂_isSymm.smul β)
    refine ⟨fun hp ↦ PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
        (hQ.add (Matrix.isSymm_one.smul β))) fun u ↦ by
        rw [star_trivial, ← quadForm_apply, ← quadForm_trsHomog_embed Q b α β (WithLp.toLp 2 u)]
        exact quadForm_nonneg_of_posSemidef hp _,
      fun hp ↦ PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hGs) fun w ↦ ?_⟩
    let we : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 w
    let t := we (Sum.inr ()); let u := trsProj we - t • y; change 0 ≤ quadForm G we
    rw [show we = WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0)) + t • trsLift y from by
        ext (i | _) <;> simp [u, trsProj, trsLift, t],
      quadForm_add hGs _ (t • trsLift y), quadForm_smul,
      show quadForm G (trsLift y) = 0 from by rw [quadForm_apply, hgrad, dotProduct_zero],
      show (t • trsLift y).ofLp ⬝ᵥ G *ᵥ (WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0))).ofLp = 0 from
        by rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, symm_dot_mulVec hGs, hgrad,
          dotProduct_zero, mul_zero], quadForm_trsHomog_embed]
    linarith [quadForm_nonneg_of_posSemidef hp u]
  have hssoc_iff (α β : ℝ) :
      (∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 → v.ofLp ⬝ᵥ trsHomogA₁ *ᵥ (trsLift y).ofLp = 0 →
        v.ofLp ⬝ᵥ trsHomogA₂ *ᵥ (trsLift y).ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ v.ofLp) ↔
      (∀ u : EuclideanSpace ℝ n, u ≠ 0 → u.ofLp ⬝ᵥ y.ofLp = 0 →
        0 < u.ofLp ⬝ᵥ (Q + β • 1) *ᵥ u.ofLp) := by
    refine ⟨fun h u hune huy ↦ ?_, fun h v hvne hv1 hv2 ↦ ?_⟩
    · let v : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0))
      have hpos := h v (fun h0 ↦ hune (by ext i; exact congr_arg (fun z ↦ z (Sum.inl i)) h0))
        (dot_trsHomogA₁_trsLift v y) (by rw [dot_trsHomogA₂_trsLift]; exact huy)
      rwa [← quadForm_apply, quadForm_trsHomog_embed, quadForm_apply] at hpos
    · rw [dot_trsHomogA₁_trsLift] at hv1; rw [dot_trsHomogA₂_trsLift] at hv2
      rw [← quadForm_apply, show v = WithLp.toLp 2 (Sum.elim (trsProj v).ofLp (fun _ ↦ 0)) from
        by ext (i | _) <;> [rfl; exact hv1], quadForm_trsHomog_embed, quadForm_apply]
      exact h (trsProj v) (fun h0 ↦ hvne (by
        ext (i | _) <;> [exact congr_arg (fun z : EuclideanSpace ℝ n ↦ z i) h0; exact hv1])) hv2
  have hq2_eq : quadForm (trsHomogA₂ (n := n)) (trsLift y) = y.ofLp ⬝ᵥ y.ofLp :=
    quadForm_trsHomogA₂ _
  refine ⟨fun ⟨_, α, β, hβ, hgrad, hq2, hnot_psd, hssoc⟩ ↦ ⟨β, hβ, (hgrad_iff α β).mp hgrad |>.1,
      hq2_eq ▸ hq2, (hssoc_iff α β).mp hssoc, by rwa [← hpsd_iff hgrad]⟩,
    fun ⟨μ, hμ, hgrad1, hy1, hssoc, hnot_psd⟩ ↦ ?_⟩
  let α := -(b ⬝ᵥ y.ofLp); have hgrad := (hgrad_iff α μ).mpr ⟨hgrad1, by dsimp [α]; ring⟩
  refine ⟨by rw [trsLift_mem_qq2FeasibleSet_iff, mem_trsFeasibleSet_iff_dotProduct]; exact hy1.le,
    α, μ, hμ, hgrad, hq2_eq.trans hy1, by rwa [hpsd_iff hgrad], (hssoc_iff α μ).mpr hssoc⟩

/-- **Wang–Xia necessary and sufficient optimality condition for `(TRS)`** (`\cite{Wang20}`,
Theorem 4.6): `y` is a local non-global minimizer of `trsObj Q b` on `trsFeasibleSet` iff there
is a unique `μ > 0` satisfying stationarity, `y ⬝ᵥ y = 1`, strict second-order positivity on
`{v | v ⬝ᵥ y = 0}`, and indefiniteness of `Q + μ • 1`. -/
theorem isLocalNonGlobalMinOn_trs_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (y : EuclideanSpace ℝ n) :
    IsLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y ↔
      ∃! μ : ℝ, 0 < μ ∧ (Q + μ • 1) *ᵥ y.ofLp + b = 0 ∧ y.ofLp ⬝ᵥ y.ofLp = 1 ∧
        (∀ v : EuclideanSpace ℝ n, v ≠ 0 → v.ofLp ⬝ᵥ y.ofLp = 0 →
          0 < v.ofLp ⬝ᵥ (Q + μ • 1) *ᵥ v.ofLp) ∧ ¬ (Q + μ • 1).PosSemidef := by
  have huniq : ∀ (μ μ' : ℝ), ((Q + μ • 1) *ᵥ y.ofLp + b = 0) →
      ((Q + μ' • 1) *ᵥ y.ofLp + b = 0) → y.ofLp ⬝ᵥ y.ofLp = 1 → μ' = μ := by
    intro μ μ' hg hg' hy1
    have hdiff : (μ' - μ) • y.ofLp = 0 := by
      ext i; have hi := congr_fun (show ((Q + μ' • 1) *ᵥ y.ofLp + b) - ((Q + μ • 1) *ᵥ y.ofLp + b) =
        0 from by rw [hg', hg, sub_self]) i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right fun h0 ↦ by simp [h0] at hy1)
  by_cases hn : 2 ≤ Fintype.card n
  · have hn' : 3 ≤ Fintype.card (n ⊕ Unit) := by simp; omega
    have hiff : IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet y ↔
        IsStrictLocalNonGlobalMinOn (quadForm (trsHomogA₀ Q b))
          (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) (trsLift y) := by
      rw [isStrictLocalNonGlobalMinOn_iff_not_isMinOn, isStrictLocalNonGlobalMinOn_iff_not_isMinOn,
        (trsHomog_min_iff Q b y).2, trsHomog_not_isMinOn_iff]
    have hqq2 := isStrictLocalNonGlobalMinOn_qq2_iff hn' (trsHomogA₀_isSymm hQ b) trsHomogA₁_isSymm
      trsHomogA₂_isSymm hasPencilPosDef_trsHomog hasSlaterQQ2_trsHomog (x := trsLift y)
    refine ⟨fun hy ↦ ?_, fun ⟨μ, hspec, _⟩ ↦
      (hiff.mpr (hqq2.mpr ((trsHomog_kkt_iff hQ b y).mpr ⟨μ, hspec⟩))).isLocalNonGlobalMinOn⟩
    obtain ⟨μ, hμ, hgrad1, hy1, hssoc, hnot_psd⟩ := (trsHomog_kkt_iff hQ b y).mp
      (hqq2.mp (hiff.mp (isStrictLocalNonGlobalMinOn_of_isLocalNonGlobalMinOn_trs hQ b hy)))
    exact ⟨μ, ⟨hμ, hgrad1, hy1, hssoc, hnot_psd⟩,
      fun μ' ⟨_, hgrad', _⟩ ↦ huniq μ μ' hgrad1 hgrad' hy1⟩
  · by_cases h0 : Fintype.card n = 0
    · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      refine ⟨fun hy ↦ ?_, fun ⟨μ, ⟨_, _, hy1, _⟩, _⟩ ↦ ?_⟩
      · exfalso; obtain ⟨_, _, u, _, hlt⟩ := hy
        have hu : u = y := Subsingleton.elim u y; rw [hu] at hlt; exact lt_irrefl _ hlt
      · exfalso; simp at hy1
    · have hcard := trs_card_eq_one_iff (by omega : Fintype.card n = 1) hQ b y
      refine ⟨fun hy ↦ ?_, fun ⟨μ, hspec, _⟩ ↦ (hcard.2 ⟨μ, hspec⟩).isLocalNonGlobalMinOn⟩
      obtain ⟨_, μ, hμ, hgrad1, hy1, hssoc, hnot_psd⟩ := hcard.1 hy
      exact ⟨μ, ⟨hμ, hgrad1, hy1, hssoc, hnot_psd⟩,
        fun μ' ⟨_, hgrad', _⟩ ↦ huniq μ μ' hgrad1 hgrad' hy1⟩

/-- Concrete `Fin 2` non-vacuity witness for Wang–Xia Theorem 4.6 (`Q = diagonal ![-2, 1]`,
`b = ![1, 0]`, `yStar = !₂[1, 0]`, `μ = 1`). -/
theorem exists_trs_localNonGlobalMin_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 1]
    let b : Fin 2 → ℝ := ![1, 0]
    let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Q.IsSymm ∧ IsLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet yStar ∧
      IsStrictLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet yStar := by
  dsimp only; let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 1]
  let b : Fin 2 → ℝ := ![1, 0]; let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hQ : Q.IsSymm := isSymm_diagonal _
  have hgrad : (Q + (1 : ℝ) • 1) *ᵥ yStar.ofLp + b = 0 := by
    ext i; fin_cases i <;>
      simp [Q, b, yStar, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hssoc : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → v.ofLp ⬝ᵥ yStar.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (Q + (1 : ℝ) • 1) *ᵥ v.ofLp := fun v hvne hvy ↦ by
    have hv0 : v 0 = 0 := by simpa [yStar, dotProduct, Fin.sum_univ_two] using hvy
    rw [show v.ofLp ⬝ᵥ (Q + (1 : ℝ) • 1) *ᵥ v.ofLp = 2 * (v 1) ^ 2 by
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, hv0]; ring]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero fun h1 ↦ hvne
      (by ext i; fin_cases i <;> assumption))
  have hnot_psd : ¬ (Q + (1 : ℝ) • 1).PosSemidef := fun h ↦ by
    simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using h.dotProduct_mulVec_nonneg ![1, 0]
  have hloc : IsLocalNonGlobalMinOn (trsObj Q b) trsFeasibleSet yStar :=
    (isLocalNonGlobalMinOn_trs_iff hQ b yStar).mpr ⟨1, ⟨zero_lt_one, hgrad,
      by simp [yStar, dotProduct, Fin.sum_univ_two], hssoc, hnot_psd⟩, fun μ' ⟨_, hg, _⟩ ↦ by
        have h0 := congr_fun hg 0
        simp [Q, b, yStar, mulVec, dotProduct, Fin.sum_univ_two] at h0; linarith⟩
  exact ⟨hQ, hloc, isStrictLocalNonGlobalMinOn_of_isLocalNonGlobalMinOn_trs hQ b hloc⟩

end TRSApplication

/-! ### 2. Open Conjecture Bridges (Section 5: Conjectures 5.5 and 5.8) -/

section Section5Conjectures

universe u

/-- **Conjecture 5.5** (`arXiv:2107.05816v2`, Section 5): under
`Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP`, for `3 ≤ Fintype.card n` under Polyak's
assumptions `HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂`, `(QQ2)` has finitely many strict
local non-global minimizers and at most `4`. -/
theorem conjecture55_atMostFour_strictLocalNonGlobalMin
    (hconj : Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP.{u})
    {n : Type u} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂) :
    let S : Set (EuclideanSpace ℝ n) :=
      {x | IsStrictLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x}
    S.Finite ∧ S.ncard ≤ 4 := by
  have hres := hconj hn hA₀ hA₁ hA₂ hPD hSlater
  rwa [show ({x | IsStrictLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x} :
      Set (EuclideanSpace ℝ n)) = {x | Optimization.IsStrictLocalMinOn
        (fun y : EuclideanSpace ℝ n ↦ y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp)
        {y | y.ofLp ⬝ᵥ A₁ *ᵥ y.ofLp = 1 ∧ y.ofLp ⬝ᵥ A₂ *ᵥ y.ofLp ≤ 1} x ∧
        ¬ IsMinOn (fun y : EuclideanSpace ℝ n ↦ y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp)
          {y | y.ofLp ⬝ᵥ A₁ *ᵥ y.ofLp = 1 ∧ y.ofLp ⬝ᵥ A₂ *ᵥ y.ofLp ≤ 1} x} from by
    ext x; change IsStrictLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x ↔ _
    rw [isStrictLocalNonGlobalMinOn_iff_not_isMinOn]; rfl]

/-- **Conjecture 5.8** (`arXiv:2107.05816v2`, Section 5): under
`Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`, KKT + indefiniteness + tangent PSD + a
nonzero tangent null vector of `A₀ + α A₁ + β A₂` and `A₂ - A₁` suffices for `xStar` to be a
non-strict local non-global minimizer of `(QQ2)`. -/
theorem conjecture58_nonStrict_localNonGlobalMin_sufficient
    (hconj : Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture.{u})
    {n : Type u} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {xStar : EuclideanSpace ℝ n} (hx : xStar ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ xStar = 1)
    {α β : ℝ} (hβ : 0 < β) (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0)
    (hnot_psd : ¬ (A₀ + α • A₁ + β • A₂).PosSemidef)
    (htan : ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
      v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 → 0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp)
    (hnull : ∃ vBar : EuclideanSpace ℝ n, vBar ≠ 0 ∧ vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧ quadForm (A₂ - A₁) vBar = 0) :
    IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ∧
      ¬ Optimization.IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar := by
  obtain ⟨hloc, hnot_min, hnot_strict⟩ :=
    hconj hn hA₀ hA₁ hA₂ hPD hSlater hx.1 hq2 hβ hgrad hnot_psd htan hnull
  exact ⟨(isLocalNonGlobalMinOn_iff_not_isMinOn _ _ _).mpr ⟨hx, hloc, hnot_min⟩, hnot_strict⟩

/-- **Counterexample to literal Conjecture 5.8 without `¬ (A₀ + α • A₁ + β • A₂).PosSemidef`**
(`HCDT_20200429.tex:1312-1318`): on `EuclideanSpace ℝ (Fin 3)`, `A₁ = 1`,
`A₂ = !![1, 0, 1; 0, 1, 0; 1, 0, 0]`, `A₀ = -A₂`, `xStar = !₂[1, 0, 0]`, `(α, β) = (0, 1)`, and
`vBar = !₂[0, 1, 0]` satisfy Polyak's `(C1)`–`(C2)`, `xStar ∈ qq2FeasibleSet A₁ A₂`,
`quadForm A₂ xStar = 1`, `(qq2Program A₀ A₁ A₂).HasLICQ xStar`, `0 < β`, KKT stationarity,
tangent second-order nonnegativity, and all four degenerate null equations on `vBar ≠ 0`, yet
`xStar` is a global minimizer (`IsMinOn`) and not a local non-global minimizer. -/
theorem conjecture58_literal_false_fin_three :
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := -A₂
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let vBar : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let α : ℝ := 0
    let β : ℝ := 1
    A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      HasPencilPosDef A₁ A₂ ∧ HasSlaterQQ2 A₁ A₂ ∧
      xStar ∈ qq2FeasibleSet A₁ A₂ ∧ quadForm A₂ xStar = 1 ∧
      (qq2Program A₀ A₁ A₂).HasLICQ xStar ∧
      0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
        v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 → 0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) ∧
      vBar ≠ 0 ∧ vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧ vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧ quadForm (A₂ - A₁) vBar = 0 ∧
      IsMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ∧
      ¬ IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar := by
  dsimp only
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := -A₂
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let vBar : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hA₁ : A₁.IsSymm := isSymm_one
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hA₀ : A₀.IsSymm := hA₂.neg
  have hPD : HasPencilPosDef A₁ A₂ := ⟨1, 0, by
    rw [one_smul, zero_smul, add_zero]
    exact posDef_of_quadForm_pos isSymm_one fun u hu ↦ by
      rw [quadForm_one]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)⟩
  have hSlater : HasSlaterQQ2 A₁ A₂ := ⟨!₂[0, 0, 1], by
    simp [A₁, quadForm_apply, dotProduct, Fin.sum_univ_three], by
    simp [A₂, quadForm_apply, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hx₁ : quadForm A₁ xStar = 1 := by
    simp [A₁, xStar, quadForm_apply, dotProduct, Fin.sum_univ_three]
  have hx₂ : quadForm A₂ xStar = 1 := by
    simp [A₂, xStar, quadForm_apply, mulVec, dotProduct, Fin.sum_univ_three]
  have hlicq : (qq2Program A₀ A₁ A₂).HasLICQ xStar := by
    rw [qq2Program_hasLICQ_iff_of_eq A₀ hA₁ hA₂ hx₂, Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * 1 + c 1 * 1 = 0 := by
      simpa [A₁, A₂, xStar, one_mulVec, mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hc 0
    have h2 : c 0 * 0 + c 1 * 1 = 0 := by
      simpa [A₁, A₂, xStar, one_mulVec, mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hc 2
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    fin_cases i <;> [exact hc0; exact hc1]
  have hcomb : A₀ + (0 : ℝ) • A₁ + (1 : ℝ) • A₂ = 0 := by
    rw [zero_smul, add_zero, one_smul]; exact neg_add_cancel A₂
  have hvBar_ne : vBar ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h0; simp [vBar] at this
  have hmin : IsMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar := fun y hy ↦ by
    change xStar.ofLp ⬝ᵥ (-A₂) *ᵥ xStar.ofLp ≤ y.ofLp ⬝ᵥ (-A₂) *ᵥ y.ofLp
    rw [neg_mulVec, dotProduct_neg, neg_mulVec, dotProduct_neg, neg_le_neg_iff]
    calc y.ofLp ⬝ᵥ A₂ *ᵥ y.ofLp = quadForm A₂ y := rfl
      _ ≤ 1 := hy.2
      _ = quadForm A₂ xStar := hx₂.symm
  refine ⟨hA₀, hA₁, hA₂, hPD, hSlater, ⟨hx₁, hx₂.le⟩, hx₂, hlicq, zero_lt_one,
    by rw [hcomb, zero_mulVec], fun v _ _ ↦ by rw [hcomb, zero_mulVec, dotProduct_zero],
    hvBar_ne, by simp [dotProduct, Fin.sum_univ_three],
    by simp [mulVec, dotProduct, Fin.sum_univ_three],
    by rw [hcomb, zero_mulVec, dotProduct_zero],
    by simp [quadForm_apply, mulVec, dotProduct, Fin.sum_univ_three],
    hmin, fun hng ↦ by obtain ⟨_, _, y, hy, hlt⟩ := hng; exact not_le_of_gt hlt (hmin hy)⟩

end Section5Conjectures

end Papers.arxiv_2107_05816
