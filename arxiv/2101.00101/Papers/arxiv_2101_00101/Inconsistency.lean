module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_00101.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Inconsistency Certificates, Simplex Geometry, and Pivot Selection

This module formalizes the inconsistency criteria, simplex convex-hull and volume formulas, and
pivot selection lemma of Leonid A. Levin's Dual Matrix Algorithm (DMA):

1. **Hahn–Banach / Gordan inconsistency equivalence (`inconsistent_iff_exists_nonneg_dual`)**:
   the strict linear system $A x > \mathbf{0}$ is inconsistent if and only if there exists a
   nonnegative nonzero row multiplier $b \ge \mathbf{0}$ with $b \ne \mathbf{0}$ and
   $b A = \mathbf{0}$.
2. **Approximate residual certificate (`exists_unit_witness_norm_le`,
   `inconsistent_of_small_residual`, `inconsistent_iff_exists_small_residual`)**: for an
   $m \times n$ integer matrix $A$ with entries and dimension $< 2^l$, $L = n l$, and linearly
   independent leading $n$ rows, any feasible system $A x > \mathbf{0}$ admits a solution $x^*$
   with $A x^* \ge \mathbf{1}$ and $\|x^*\|_2 \le 4^L$. Consequently, $A x > \mathbf{0}$ is
   inconsistent iff there exists $b \ge \mathbf{0}$ with $\|b A\|_2 < (b \cdot \overline{1}) / 4^L$,
   and growing $b \cdot \overline{1} > 4^L$ certifies inconsistency
   (`inconsistent_of_primalMultiplier_gt`).
3. **Simplex convex hull and volume (`dmaSimplex_eq_convexHull`, `dmaSimplex_volume_eq`,
   `neg_log_volume_real_dmaSimplex`)**: when $C = B A$ is invertible and $d > \mathbf{0}$,
   $\triangleleft^B = \mathrm{conv}\{\mathbf{0}, v_1, \dots, v_n\}$ has Lebesgue volume
   $(n! |\det(D C)|)^{-1}$, so $-\log \mathrm{vol}(\triangleleft^B) = \log(n! |\det(D C)|)$.
4. **Pivot selection (`exists_pivot_or_inconsistent_of_center_not_feasible`,
   `exists_pivot_of_center_not_feasible`)**: whenever the barycenter $\mathbf{v} / (n + 1)$ fails
   $A x > \mathbf{0}$, either there exists a pivot $(i, j)$ with $a_i \cdot \mathbf{v} \le 0$ and
   $a_i \cdot v_j = \max_k a_i \cdot v_k > 0$, or an explicit dual certificate $b \ge \mathbf{0}$,
   $b \ne \mathbf{0}$, $b A = \mathbf{0}$ witnesses inconsistency.

## Main declarations

- `Papers.«arxiv-2101.00101».inconsistent_iff_exists_nonneg_dual`: Gordan / Farkas equivalence for
  $A x > \mathbf{0}$.
- `Papers.«arxiv-2101.00101».exists_unit_witness_norm_le`: $4^L$ Euclidean norm bound on a
  basic feasible witness of $A x \ge \mathbf{1}$.
- `Papers.«arxiv-2101.00101».inconsistent_of_small_residual`,
  `Papers.«arxiv-2101.00101».inconsistent_iff_exists_small_residual`,
  `Papers.«arxiv-2101.00101».exists_nonneg_dual_of_small_residual`,
  `Papers.«arxiv-2101.00101».inconsistent_of_primalMultiplier_gt`: approximate residual
  inconsistency certificate $\|b A\|_2 < (b \cdot \overline{1}) / 4^L$ and
  $b \cdot \mathbf{1} > 4^L$ termination.
- `Papers.«arxiv-2101.00101».dmaSimplex_eq_convexHull`,
  `Papers.«arxiv-2101.00101».simplexCenter_mem_dmaSimplex`: vertex convex-hull representation
  and barycenter containment of $\triangleleft^B$.
- `Papers.«arxiv-2101.00101».dmaSimplex_volume_eq`,
  `Papers.«arxiv-2101.00101».dmaSimplex_volume_real_eq`,
  `Papers.«arxiv-2101.00101».neg_log_volume_real_dmaSimplex`: Lebesgue volume and negative log
  volume of $\triangleleft^B$.
- `Papers.«arxiv-2101.00101».exists_pivot_or_inconsistent_of_center_not_feasible`,
  `Papers.«arxiv-2101.00101».exists_pivot_of_center_not_feasible`: existence of a positive-gain
  pivot when the simplex center violates $A x > \mathbf{0}$.

## Source correspondence

- `main.tex`, Section 1.1 (`The Idea`, lines 62–76), Section 1.2
  (`Some Comparisons`, lines 86–90), and Section 2 (`Main Algorithm and Analysis`, line 150).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Hahn–Banach / Gordan Inconsistency Equivalence -/

/-- **Hahn–Banach / Gordan inconsistency equivalence.** For any real $m \times n$ matrix $A$, the
strict system $A x > \mathbf{0}$ has no solution if and only if there exists a nonnegative nonzero
vector $b \ge \mathbf{0}$ such that $b A = \mathbf{0}$. -/
theorem inconsistent_iff_exists_nonneg_dual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (A *ᵥ x) i) ↔
      ∃ b : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b i) ∧ b ≠ 0 ∧ b ᵥ* A = 0 := by
  have hscale : (∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (A *ᵥ x) i) ↔
      (∃ y : Fin n → ℝ, (-A) *ᵥ y ≤ (-1 : Fin m → ℝ)) := by
    constructor
    · rintro ⟨x, hx⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, fun i ↦ Fin.elim0 i⟩
      · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
        let t : ℝ := Finset.univ.inf' hne fun i : Fin m ↦ (A *ᵥ x) i
        have ht_pos : 0 < t := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hx i
        refine ⟨t⁻¹ • x, fun i ↦ ?_⟩
        have hti : t ≤ (A *ᵥ x) i := Finset.inf'_le _ (Finset.mem_univ i)
        simp only [Matrix.neg_mulVec, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.one_apply]
        have hmul : 1 ≤ t⁻¹ * (A *ᵥ x) i := by
          calc
            (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht_pos.ne').symm
            _ ≤ t⁻¹ * (A *ᵥ x) i := mul_le_mul_of_nonneg_left hti (inv_nonneg.mpr ht_pos.le)
        linarith
    · rintro ⟨y, hy⟩
      refine ⟨y, fun i ↦ ?_⟩
      have hi : ((-A) *ᵥ y) i ≤ -1 := hy i
      simp only [Matrix.neg_mulVec, Pi.neg_apply] at hi
      linarith
  rw [hscale, (-A).exists_mulVec_le_iff_not_exists_dual (-1), Classical.not_not]
  refine exists_congr fun b ↦ ?_
  have hnonneg : (0 ≤ b) ↔ ∀ i : Fin m, 0 ≤ b i := Iff.rfl
  rw [hnonneg]
  refine and_congr_right fun hb_nonneg ↦ ?_
  have hvec : ((-A)ᵀ *ᵥ b = 0) ↔ (b ᵥ* A = 0) := by
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero, Matrix.mulVec_transpose]
  have hdot : (b ⬝ᵥ (-1 : Fin m → ℝ) < 0) ↔ b ≠ 0 := by
    have hsum : b ⬝ᵥ (-1 : Fin m → ℝ) = -(∑ i : Fin m, b i) := by
      simp [dotProduct]
    rw [hsum, Left.neg_neg_iff]
    constructor
    · intro hpos hb0
      subst hb0
      simp at hpos
    · intro hb_ne
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, b i ≠ 0 := Function.ne_iff.mp hb_ne
      have hi₀_pos : 0 < b i₀ := lt_of_le_of_ne (hb_nonneg i₀) (Ne.symm hi₀)
      exact Finset.sum_pos' (fun i _ ↦ hb_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  rw [hvec, hdot, and_comm]

/-! ### Basic Feasible Witness Norm Bound and Approximate Residual Certificate -/

private noncomputable def activeRowSpan {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v : Fin n → ℝ | ∃ i : Fin m, (M *ᵥ x) i = 1 ∧ M i = v}

private lemma exists_unit_lower_bound_of_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hfeas : ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (M *ᵥ x) i) :
    ∃ x : Fin n → ℝ, ∀ i : Fin m, 1 ≤ (M *ᵥ x) i := by
  obtain ⟨x, hx⟩ := hfeas
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    let t : ℝ := Finset.univ.inf' hne fun i : Fin m ↦ (M *ᵥ x) i
    have ht_pos : 0 < t := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hx i
    refine ⟨t⁻¹ • x, fun i ↦ ?_⟩
    have hti : t ≤ (M *ᵥ x) i := Finset.inf'_le _ (Finset.mem_univ i)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    calc
      (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht_pos.ne').symm
      _ ≤ t⁻¹ * (M *ᵥ x) i := mul_le_mul_of_nonneg_left hti (inv_nonneg.mpr ht_pos.le)

private lemma injective_mulVec_of_initialSelector_isUnit {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) M)) :
    Function.Injective M.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro d hd
  have hMd : M *ᵥ d = 0 := hd
  have hCd : dualMatrix (initialSelector n m) M *ᵥ d = 0 := by
    rw [dualMatrix_def, ← Matrix.mulVec_mulVec, hMd, Matrix.mulVec_zero]
  obtain ⟨u, hu⟩ := hC0
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = 0 := by
    calc
      (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = (↑u⁻¹ * ↑u) *ᵥ d := by rw [Units.inv_mul]
      _ = ↑u⁻¹ *ᵥ (dualMatrix (initialSelector n m) M *ᵥ d) := by
          rw [hu, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hCd, Matrix.mulVec_zero]
  simpa using h1

private lemma exists_active_row_increase {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hinj : Function.Injective M.mulVecLin) {x : Fin n → ℝ}
    (hx : ∀ i : Fin m, 1 ≤ (M *ᵥ x) i)
    (hrk : Module.finrank ℝ (activeRowSpan M x) < n) :
    ∃ x' : Fin n → ℝ, (∀ i : Fin m, 1 ≤ (M *ᵥ x') i) ∧
      Module.finrank ℝ (activeRowSpan M x) + 1 ≤ Module.finrank ℝ (activeRowSpan M x') := by
  let Act := {i : Fin m // (M *ᵥ x) i = 1}
  let M_act : Matrix Act (Fin n) ℝ := M.submatrix Subtype.val id
  have hrange_le : LinearMap.range M_actᵀ.mulVecLin ≤ activeRowSpan M x := by
    rintro _ ⟨w, rfl⟩
    rw [activeRowSpan]
    have hsum : M_actᵀ *ᵥ w = ∑ a : Act, w a • M a.1 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change M a.1 j * w a = w a * M a.1 j
      exact mul_comm _ _
    change M_actᵀ *ᵥ w ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (w a)
      (Submodule.subset_span ⟨a.1, a.2, rfl⟩)
  have hfinrank_range : Module.finrank ℝ (LinearMap.range M_act.mulVecLin) < n := by
    have hrank_eq : Module.finrank ℝ (LinearMap.range M_act.mulVecLin) =
        Module.finrank ℝ (LinearMap.range M_actᵀ.mulVecLin) := by
      simpa [Matrix.rank] using M_act.rank_transpose.symm
    rw [hrank_eq]
    exact lt_of_le_of_lt (Submodule.finrank_mono hrange_le) hrk
  have hsum_dim := LinearMap.finrank_range_add_finrank_ker M_act.mulVecLin
  rw [Module.finrank_fin_fun] at hsum_dim
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M_act.mulVecLin) := by omega
  have hker_nontriv : Nontrivial (LinearMap.ker M_act.mulVecLin) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨d₀, hd₀_mem⟩, hd₀_ne⟩ := exists_ne (0 : LinearMap.ker M_act.mulVecLin)
  have hd₀_ne' : d₀ ≠ 0 := fun h ↦ hd₀_ne (Subtype.ext h)
  have hMd₀_ne : M *ᵥ d₀ ≠ 0 := fun h ↦ hd₀_ne' (hinj (by simpa using h))
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i : Fin m, (M *ᵥ d₀) i ≠ 0 := Function.ne_iff.mp hMd₀_ne
  have hex_pos_dir : ∃ d : Fin n → ℝ,
      (∀ i : Fin m, (M *ᵥ x) i = 1 → (M *ᵥ d) i = 0) ∧
      ∃ i : Fin m, 0 < (M *ᵥ d) i := by
    rcases lt_trichotomy ((M *ᵥ d₀) i₀) 0 with hlt | heq | hgt
    · refine ⟨-d₀, fun i hi ↦ ?_, i₀, ?_⟩
      · have hzero' : (M *ᵥ d₀) i = 0 := congrFun hd₀_mem ⟨i, hi⟩
        simp [Matrix.mulVec_neg, hzero']
      · simp [Matrix.mulVec_neg, hlt]
    · exact False.elim (hi₀_ne heq)
    · refine ⟨d₀, fun i hi ↦ ?_, i₀, hgt⟩
      exact congrFun hd₀_mem ⟨i, hi⟩
  obtain ⟨d, hd_act, i₁, hi₁_pos⟩ := hex_pos_dir
  let P : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < (M *ᵥ d) i
  have hP : P.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_pos⟩⟩
  let ratio : Fin m → ℝ := fun i ↦ ((M *ᵥ x) i - 1) / (M *ᵥ d) i
  obtain ⟨i_star, hi_star_mem, hi_star_min⟩ := Finset.exists_min_image P ratio hP
  have hi_star_pos : 0 < (M *ᵥ d) i_star := (Finset.mem_filter.mp hi_star_mem).2
  have hi_star_gt : 1 < (M *ᵥ x) i_star := by
    refine lt_of_le_of_ne (hx i_star) fun heq ↦ ?_
    have h0 := hd_act i_star heq.symm
    linarith
  let t : ℝ := ratio i_star
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hi_star_gt) hi_star_pos
  let x' : Fin n → ℝ := x - t • d
  refine ⟨x', fun i ↦ ?_, ?_⟩
  · have hMx' : (M *ᵥ x') i = (M *ᵥ x) i - t * (M *ᵥ d) i := by
      simp [x', Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hMx']
    by_cases hdi : 0 < (M *ᵥ d) i
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
      have hle : t ≤ ratio i := hi_star_min i hiP
      have hmul : t * (M *ᵥ d) i ≤ (M *ᵥ x) i - 1 := (le_div_iff₀ hdi).mp hle
      linarith
    · push Not at hdi
      have hnonpos : t * (M *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdi
      linarith [hx i]
  · have hsub : activeRowSpan M x ≤ activeRowSpan M x' := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.subset_span ⟨i, ?_, rfl⟩
      simp [x', Matrix.mulVec_sub, Matrix.mulVec_smul, hi, hd_act i hi]
    have hi_star_act' : (M *ᵥ x') i_star = 1 := by
      have hMx' : (M *ᵥ x') i_star = (M *ᵥ x) i_star - t * (M *ᵥ d) i_star := by
        simp [x', Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [hMx']
      have hmul : t * (M *ᵥ d) i_star = (M *ᵥ x) i_star - 1 :=
        div_mul_cancel₀ _ hi_star_pos.ne'
      linarith
    have hnot_mem : M i_star ∉ activeRowSpan M x := by
      intro hmem
      have horth : ∀ v ∈ activeRowSpan M x, v ⬝ᵥ d = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨i, hi, rfl⟩
          exact hd_act i hi
        | zero => simp
        | add u v _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
        | smul c u _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
      have h0 : M i_star ⬝ᵥ d = 0 := horth (M i_star) hmem
      have hpos : 0 < M i_star ⬝ᵥ d := hi_star_pos
      linarith
    have hstrict : activeRowSpan M x < activeRowSpan M x' :=
      lt_of_le_of_ne hsub fun heq ↦
        hnot_mem (heq ▸ Submodule.subset_span ⟨i_star, hi_star_act', rfl⟩)
    have hlt_dim : Module.finrank ℝ (activeRowSpan M x) <
        Module.finrank ℝ (activeRowSpan M x') :=
      Submodule.finrank_lt_finrank_of_lt hstrict
    omega

private lemma exists_full_active_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hinj : Function.Injective M.mulVecLin)
    (hfeas : ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (M *ᵥ x) i) :
    ∃ (x : Fin n → ℝ) (ι : Fin n → Fin m),
      (∀ i : Fin m, 1 ≤ (M *ᵥ x) i) ∧
      (∀ r : Fin n, (M *ᵥ x) (ι r) = 1) ∧
      LinearIndependent ℝ (fun r : Fin n ↦ M (ι r)) := by
  obtain ⟨x₀, hx₀⟩ := exists_unit_lower_bound_of_pos M hfeas
  have hind : ∀ (k : ℕ) (x : Fin n → ℝ), (∀ i : Fin m, 1 ≤ (M *ᵥ x) i) →
      n - Module.finrank ℝ (activeRowSpan M x) ≤ k →
      ∃ x' : Fin n → ℝ, (∀ i : Fin m, 1 ≤ (M *ᵥ x') i) ∧
        Module.finrank ℝ (activeRowSpan M x') = n := by
    intro k
    induction k with
    | zero =>
      intro x hx hdiff
      have hle : Module.finrank ℝ (activeRowSpan M x) ≤ n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (activeRowSpan M x)
      exact ⟨x, hx, by omega⟩
    | succ k ih =>
      intro x hx hdiff
      have hle : Module.finrank ℝ (activeRowSpan M x) ≤ n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (activeRowSpan M x)
      by_cases heq : Module.finrank ℝ (activeRowSpan M x) = n
      · exact ⟨x, hx, heq⟩
      · obtain ⟨x', hx', hstep⟩ := exists_active_row_increase M hinj hx (by omega)
        exact ih x' hx' (by omega)
  obtain ⟨x, hx, hdim⟩ := hind n x₀ hx₀ (by omega)
  let S : Set (Fin n → ℝ) := {v : Fin n → ℝ | ∃ i : Fin m, (M *ᵥ x) i = 1 ∧ M i = v}
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ := exists_linearIndependent ℝ S
  have hspan_eq : Submodule.span ℝ t = activeRowSpan M x :=
    le_antisymm (Submodule.span_mono ht_sub) hspan_t.symm.le
  classical
  have : Finite t := hli_t.finite
  have : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = n := by
    have hli_on : LinearIndepOn ℝ id t := by
      simpa using hli_t.linearIndepOn_id
    have hfr := finrank_span_set_eq_card (R := ℝ) (s := t) hli_on
    rw [hspan_eq, hdim, Set.toFinset_card] at hfr
    exact hfr.symm
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  have hex_row : ∀ r : Fin n, ∃ i : Fin m, (M *ᵥ x) i = 1 ∧ M i = (e r).1 :=
    fun r ↦ ht_sub (e r).2
  choose ι hι_act hι_eq using hex_row
  refine ⟨x, ι, hx, hι_act, ?_⟩
  have hli_e : LinearIndependent ℝ (fun r : Fin n ↦ ((e r).1 : Fin n → ℝ)) :=
    hli_t.comp e e.injective
  have hfun : (fun r : Fin n ↦ M (ι r)) = (fun r : Fin n ↦ ((e r).1 : Fin n → ℝ)) := by
    ext r j
    exact congrFun (hι_eq r) j
  rwa [hfun]

private lemma abs_submatrix_inv_entry_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n ≤ 2 ^ l)
    (ι : Fin n → Fin m) (hli : LinearIndependent ℝ (fun r : Fin n ↦ (intToRealMatrix A) (ι r)))
    (j k : Fin n) :
    |((intToRealMatrix A).submatrix ι id)⁻¹ j k| ≤ (4 : ℝ) ^ ((n - 1) * l) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  rw [Nat.succ_sub_one]
  let A_J : Matrix (Fin n'.succ) (Fin n'.succ) ℤ := A.submatrix ι id
  let M_J : Matrix (Fin n'.succ) (Fin n'.succ) ℝ := (intToRealMatrix A).submatrix ι id
  have hMJ_map : M_J = A_J.map Int.cast := by
    ext r c
    simp [M_J, A_J, intToRealMatrix_apply]
  have hMJ_unit : IsUnit M_J := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact hli
  have hdet_ne : M_J.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hMJ_unit).ne_zero
  have hdet_cast : M_J.det = (A_J.det : ℝ) := by
    rw [hMJ_map]
    exact ((Int.castRingHom ℝ).map_det A_J).symm
  have hdet_ge : (1 : ℝ) ≤ |M_J.det| := by
    rw [hdet_cast] at hdet_ne ⊢
    have hint_ne : A_J.det ≠ 0 := Int.cast_ne_zero.mp hdet_ne
    have hint_one : (1 : ℤ) ≤ |A_J.det| := Int.one_le_abs hint_ne
    exact_mod_cast hint_one
  change |M_J⁻¹ j k| ≤ (4 : ℝ) ^ (n' * l)
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Ring.inverse_eq_inv, abs_inv]
  have hinv_le : |M_J.det|⁻¹ * |M_J.adjugate j k| ≤ 1 * |M_J.adjugate j k| := by
    gcongr
    exact inv_le_one_of_one_le₀ hdet_ge
  rw [one_mul] at hinv_le
  refine hinv_le.trans ?_
  rw [Matrix.adjugate_apply]
  refine (Matrix.abs_det_le_prod_sum_abs (M_J.updateRow k (Pi.single j (1 : ℝ)))).trans ?_
  have hrow : ∀ r : Fin n'.succ,
      (∑ c : Fin n'.succ, |(M_J.updateRow k (Pi.single j (1 : ℝ))) r c|) ≤
        if r = k then (1 : ℝ) else (4 : ℝ) ^ l := by
    intro r
    by_cases hrk : r = k
    · subst hrk
      simp only [ite_true, Matrix.updateRow_self]
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [hcj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · simp only [hrk, ite_false, Matrix.updateRow_ne hrk]
      have hentry : ∀ c ∈ (Finset.univ : Finset (Fin n'.succ)), |M_J r c| ≤ (2 : ℝ) ^ l := by
        intro c _
        simpa [M_J, intToRealMatrix_apply] using hA (ι r) c
      refine (Finset.sum_le_sum hentry).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hns_le : (n'.succ : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hnl
      calc
        (n'.succ : ℝ) * (2 : ℝ) ^ l ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ l := by gcongr
        _ = ((2 : ℝ) * 2) ^ l := by rw [← mul_pow]
        _ = (4 : ℝ) ^ l := by norm_num
  refine (Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _)
    (fun r _ ↦ hrow r)).trans ?_
  rw [Finset.prod_ite, Finset.filter_eq' Finset.univ k, Finset.filter_ne' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, Nat.succ_sub_one, one_mul,
    ← pow_mul]
  rw [mul_comm]

/-- **Basic feasible witness norm bound.** If $A \in \mathbb{Z}^{m \times n}$ has
$1 \le n < 2^l$, $n \le m$, $|A_{i,j}| < 2^l$, $L = n l$, linearly independent leading $n$ rows,
and $A x > \mathbf{0}$ is feasible, then there exists $x^* \in \mathbb{R}^n$ satisfying
$A x^* \ge \mathbf{1}$ and $\|x^*\|_2 \le 4^L$. -/
theorem exists_unit_witness_norm_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hfeas : ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ x) i) :
    ∃ x : Fin n → ℝ, (∀ i : Fin m, 1 ≤ (intToRealMatrix A *ᵥ x) i) ∧
      Real.sqrt (∑ j : Fin n, x j ^ 2) ≤ (4 : ℝ) ^ (n * l) := by
  let M : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  have hinj : Function.Injective M.mulVecLin :=
    injective_mulVec_of_initialSelector_isUnit hC0
  obtain ⟨x, ι, hx, hι_act, hli⟩ := exists_full_active_rows M hinj hfeas
  let M_J : Matrix (Fin n) (Fin n) ℝ := M.submatrix ι id
  have hMJ_unit : IsUnit M_J := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact hli
  have hMJ_x : M_J *ᵥ x = fun _ : Fin n ↦ (1 : ℝ) := by
    ext r
    exact hι_act r
  have hx_eq : x = M_J⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) := by
    have hinv : M_J⁻¹ * M_J = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMJ_unit)
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M_J⁻¹ * M_J) *ᵥ x := by rw [hinv]
      _ = M_J⁻¹ *ᵥ (M_J *ᵥ x) := (Matrix.mulVec_mulVec x M_J⁻¹ M_J).symm
      _ = M_J⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) := by rw [hMJ_x]
  have hx_coord : ∀ j : Fin n, |x j| ≤ (2 : ℝ) ^ l * (4 : ℝ) ^ ((n - 1) * l) := by
    intro j
    rw [hx_eq, Matrix.mulVec, dotProduct]
    have hsum_le : |∑ k : Fin n, M_J⁻¹ j k * 1| ≤ ∑ k : Fin n, |M_J⁻¹ j k| := by
      simpa using Finset.abs_sum_le_sum_abs (fun k : Fin n ↦ M_J⁻¹ j k * 1) Finset.univ
    refine hsum_le.trans ?_
    have hentry : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        |M_J⁻¹ j k| ≤ (4 : ℝ) ^ ((n - 1) * l) :=
      fun k _ ↦ abs_submatrix_inv_entry_le A (fun r c ↦ le_of_lt (hA r c)) hn (le_of_lt hnl)
        ι hli j k
    refine (Finset.sum_le_sum hentry).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast le_of_lt hnl
    gcongr
  refine ⟨x, hx, ?_⟩
  have hsq_sum : (∑ j : Fin n, x j ^ 2) ≤ ((4 : ℝ) ^ (n * l)) ^ 2 := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        x j ^ 2 ≤ ((2 : ℝ) ^ l * (4 : ℝ) ^ ((n - 1) * l)) ^ 2 := by
      intro j _
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ l * (4 : ℝ) ^ ((n - 1) * l) := by positivity
      rw [sq_le_sq, abs_of_nonneg hnonneg]
      exact hx_coord j
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast le_of_lt hnl
    have hpow2 : (2 : ℝ) ^ (3 * l) ≤ (4 : ℝ) ^ (2 * l) := by
      have h4 : (4 : ℝ) ^ (2 * l) = (2 : ℝ) ^ (4 * l) := by
        calc
          (4 : ℝ) ^ (2 * l) = ((2 : ℝ) ^ 2) ^ (2 * l) := by norm_num
          _ = (2 : ℝ) ^ (2 * (2 * l)) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (4 * l) := by
            congr 1
            ring
      rw [h4]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp : 2 * l + 2 * ((n - 1) * l) = 2 * (n * l) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    calc
      (n : ℝ) * ((2 : ℝ) ^ l * (4 : ℝ) ^ ((n - 1) * l)) ^ 2
        ≤ (2 : ℝ) ^ l * ((2 : ℝ) ^ l * (4 : ℝ) ^ ((n - 1) * l)) ^ 2 := by gcongr
      _ = ((2 : ℝ) ^ l * ((2 : ℝ) ^ l) ^ 2) * ((4 : ℝ) ^ ((n - 1) * l)) ^ 2 := by ring
      _ = (2 : ℝ) ^ (3 * l) * (4 : ℝ) ^ (2 * ((n - 1) * l)) := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          congr 2
          · ring
          · ring
      _ ≤ (4 : ℝ) ^ (2 * l) * (4 : ℝ) ^ (2 * ((n - 1) * l)) := by gcongr
      _ = (4 : ℝ) ^ (2 * l + 2 * ((n - 1) * l)) := by rw [← pow_add]
      _ = (4 : ℝ) ^ (2 * (n * l)) := by rw [hexp]
      _ = ((4 : ℝ) ^ (n * l)) ^ 2 := by rw [pow_mul']
  exact (Real.sqrt_le_sqrt hsq_sum).trans (le_of_eq (Real.sqrt_sq (by positivity)))

/-- **Approximate residual inconsistency certificate.** Under the bit-length and rank assumptions
of `exists_unit_witness_norm_le`, if $b \ge \mathbf{0}$ ($b \ne \mathbf{0}$) satisfies
$\|b A\|_2 < (b \cdot \overline{1}) / 4^L$, then $A x > \mathbf{0}$ is inconsistent. -/
theorem inconsistent_of_small_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {b : Fin m → ℝ} (hb_nonneg : ∀ i : Fin m, 0 ≤ b i)
    (hres : Real.sqrt (∑ j : Fin n, (b ᵥ* intToRealMatrix A) j ^ 2) <
      (∑ i : Fin m, b i) / (4 : ℝ) ^ (n * l)) :
    ¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ x) i := by
  intro hfeas
  obtain ⟨x, hx_ge, hx_norm⟩ := exists_unit_witness_norm_le A hA hn hnl hnm hC0 hfeas
  let M : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  have hlower : ∑ i : Fin m, b i ≤ b ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      b i = b i * 1 := (mul_one (b i)).symm
      _ ≤ b i * (M *ᵥ x) i := mul_le_mul_of_nonneg_left (hx_ge i) (hb_nonneg i)
  have hcs : b ⬝ᵥ (M *ᵥ x) ≤
      Real.sqrt (∑ j : Fin n, (b ᵥ* M) j ^ 2) * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
    rw [Matrix.dotProduct_mulVec]
    exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (b ᵥ* M) x
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (n * l) := by positivity
  have hupper : b ⬝ᵥ (M *ᵥ x) ≤
      Real.sqrt (∑ j : Fin n, (b ᵥ* M) j ^ 2) * (4 : ℝ) ^ (n * l) :=
    hcs.trans (mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg _))
  have hdiv : (∑ i : Fin m, b i) / (4 : ℝ) ^ (n * l) ≤
      Real.sqrt (∑ j : Fin n, (b ᵥ* M) j ^ 2) :=
    (div_le_iff₀ hpow_pos).mpr (hlower.trans hupper)
  exact not_lt_of_ge hdiv hres

/-- Corollary of `inconsistent_of_small_residual` and `inconsistent_iff_exists_nonneg_dual`: an
approximate residual certificate $\|b A\|_2 < (b \cdot \overline{1}) / 4^L$ implies the existence
of an exact nonnegative dual certificate $b' \ge \mathbf{0}$, $b' \ne \mathbf{0}$,
$b' A = \mathbf{0}$. -/
theorem exists_nonneg_dual_of_small_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {b : Fin m → ℝ} (hb_nonneg : ∀ i : Fin m, 0 ≤ b i)
    (hres : Real.sqrt (∑ j : Fin n, (b ᵥ* intToRealMatrix A) j ^ 2) <
      (∑ i : Fin m, b i) / (4 : ℝ) ^ (n * l)) :
    ∃ b' : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b' i) ∧ b' ≠ 0 ∧ b' ᵥ* intToRealMatrix A = 0 :=
  (inconsistent_iff_exists_nonneg_dual (intToRealMatrix A)).mp
    (inconsistent_of_small_residual A hA hn hnl hnm hC0 hb_nonneg hres)

/-- **Approximate residual inconsistency equivalence.** Under the bit-length and rank assumptions
of `exists_unit_witness_norm_le`, the strict system $A x > \mathbf{0}$ is inconsistent if and only
if there exists a nonnegative vector $b \ge \mathbf{0}$ satisfying
$\|b A\|_2 < (b \cdot \overline{1}) / 4^L$. -/
theorem inconsistent_iff_exists_small_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) :
    (¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ x) i) ↔
      ∃ b : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b i) ∧
        Real.sqrt (∑ j : Fin n, (b ᵥ* intToRealMatrix A) j ^ 2) <
          (∑ i : Fin m, b i) / (4 : ℝ) ^ (n * l) := by
  constructor
  · intro hincons
    obtain ⟨b, hb_nonneg, hb_ne, hbA⟩ :=
      (inconsistent_iff_exists_nonneg_dual (intToRealMatrix A)).mp hincons
    refine ⟨b, hb_nonneg, ?_⟩
    have hb_sum_pos : 0 < ∑ i : Fin m, b i := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb_ne
      have hi₀_pos : 0 < b i₀ := lt_of_le_of_ne (hb_nonneg i₀) (Ne.symm hi₀)
      exact Finset.sum_pos' (fun i _ ↦ hb_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (n * l) := by positivity
    simpa [hbA] using div_pos hb_sum_pos hpow_pos
  · rintro ⟨b, hb_nonneg, hres⟩
    exact inconsistent_of_small_residual A hA hn hnl hnm hC0 hb_nonneg hres

private lemma abs_det_le_prod_row_l2 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    |M.det| ≤ ∏ i : Fin k, Real.sqrt (∑ j : Fin k, M i j ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ WithLp.toLp 2 (M i)
  have hmat : b.toBasis.toMatrix v = Mᵀ := by
    ext j i
    simp [Module.Basis.toMatrix_apply, b, v]
  have hdet : b.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]
  have hhad := OrthonormalBasis.norm_det_le_prod_norm b v
  rw [hdet, Real.norm_eq_abs] at hhad
  refine hhad.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  simp [v, Real.norm_eq_abs, sq_abs]

private lemma abs_submatrix_inv_entry_hadamard_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ (2 : ℝ) ^ l)
    (ι : Fin n → Fin m) (hli : LinearIndependent ℝ (fun r : Fin n ↦ (intToRealMatrix A) (ι r)))
    (j k : Fin n) :
    |((intToRealMatrix A).submatrix ι id)⁻¹ j k| ≤
      (Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l) ^ (n - 1) := by
  let A_J : Matrix (Fin n) (Fin n) ℤ := A.submatrix ι id
  let M_J : Matrix (Fin n) (Fin n) ℝ := (intToRealMatrix A).submatrix ι id
  have hMJ_map : M_J = A_J.map Int.cast := by
    ext r c
    simp [M_J, A_J, intToRealMatrix_apply]
  have hMJ_unit : IsUnit M_J := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact hli
  have hdet_ne : M_J.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hMJ_unit).ne_zero
  have hdet_cast : M_J.det = (A_J.det : ℝ) := by
    rw [hMJ_map]
    exact ((Int.castRingHom ℝ).map_det A_J).symm
  have hdet_ge : (1 : ℝ) ≤ |M_J.det| := by
    rw [hdet_cast] at hdet_ne ⊢
    have hint_ne : A_J.det ≠ 0 := Int.cast_ne_zero.mp hdet_ne
    have hint_one : (1 : ℤ) ≤ |A_J.det| := Int.one_le_abs hint_ne
    exact_mod_cast hint_one
  change |M_J⁻¹ j k| ≤ _
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Ring.inverse_eq_inv, abs_inv]
  have hinv_le : |M_J.det|⁻¹ * |M_J.adjugate j k| ≤ 1 * |M_J.adjugate j k| := by
    gcongr
    exact inv_le_one_of_one_le₀ hdet_ge
  rw [one_mul] at hinv_le
  refine hinv_le.trans ?_
  rw [Matrix.adjugate_apply]
  let N : Matrix (Fin n) (Fin n) ℝ := M_J.updateRow k (Pi.single j (1 : ℝ))
  let N' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
    if r = k then (if c = j then 1 else 0) else if c = j then 0 else M_J r c
  have hdet_eq : N.det = N'.det := by
    rw [← Matrix.det_transpose N, ← Matrix.det_transpose N']
    simp only [Matrix.det_apply', Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ k = j
    · congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hrk : r = k
      · subst hrk
        simp [N, N', hσ]
      · have hne : σ r ≠ j := by
          rw [← hσ]
          exact σ.injective.ne hrk
        simp [N, N', hrk, hne]
    · have hzero1 : (∏ r : Fin n, N r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [N, hσ])
      have hzero2 : (∏ r : Fin n, N' r (σ r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [N', hσ])
      rw [hzero1, hzero2]
  rw [show (M_J.updateRow k (Pi.single j (1 : ℝ))).det = N'.det from hdet_eq]
  refine (abs_det_le_prod_row_l2 N').trans ?_
  have hrow : ∀ r : Fin n,
      Real.sqrt (∑ c : Fin n, N' r c ^ 2) ≤
        if r = k then 1 else Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l := by
    intro r
    by_cases hrk : r = k
    · subst hrk
      simp only [ite_true]
      have hsum1 : ∑ c : Fin n, N' r c ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [N']
        · intro c _ hcj
          simp [N', hcj]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rw [hsum1, Real.sqrt_one]
    · simp only [hrk, ite_false]
      have hsum_le : ∑ c : Fin n, N' r c ^ 2 ≤
          ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hj0 : N' r j ^ 2 = 0 := by simp [N', hrk]
        rw [hj0, zero_add]
        have hterm : ∀ c ∈ Finset.univ.erase j, N' r c ^ 2 ≤ ((2 : ℝ) ^ l) ^ 2 := by
          intro c hc
          have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
          have hc_eq : N' r c = M_J r c := by simp [N', hrk, hcj]
          rw [hc_eq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [M_J, intToRealMatrix_apply] using hA (ι r) c) 2
        refine (Finset.sum_le_sum hterm).trans ?_
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
      have hsq_eq : Real.sqrt (((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l) ^ 2) =
          Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
      rw [← hsq_eq]
      exact Real.sqrt_le_sqrt hsum_le
  refine (Finset.prod_le_prod₀ (fun r _ ↦ Real.sqrt_nonneg _) (fun r _ ↦ hrow r)).trans ?_
  rw [Finset.prod_ite, Finset.filter_eq' Finset.univ k, Finset.filter_ne' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, one_mul]
  exact le_rfl

/-- **Termination certificate from large dual weight sum.** When $1 \le n < 2^l$, $n \le m$,
$|A_{i,j}| < 2^l$, $L = n l$, and $C = B A$ is invertible with $b = d B \ge \mathbf{0}$, growing
$b \cdot \mathbf{1} > 4^L$ certifies that $A x > \mathbf{0}$ is inconsistent. -/
theorem inconsistent_of_primalMultiplier_gt {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {B : Matrix (Fin n) (Fin m) ℝ} (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hb_nonneg : ∀ i : Fin m, 0 ≤ primalMultiplier B (intToRealMatrix A) i)
    (hb_gt : (4 : ℝ) ^ (n * l) <
      ∑ i : Fin m, primalMultiplier B (intToRealMatrix A) i) :
    ¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ x) i := by
  intro hfeas
  let M : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  have hinj : Function.Injective M.mulVecLin :=
    injective_mulVec_of_initialSelector_isUnit hC0
  obtain ⟨x, ι, hx_ge, hι_act, hli⟩ := exists_full_active_rows M hinj hfeas
  let M_J : Matrix (Fin n) (Fin n) ℝ := M.submatrix ι id
  have hMJ_unit : IsUnit M_J := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact hli
  have hMJ_x : M_J *ᵥ x = fun _ : Fin n ↦ (1 : ℝ) := by
    ext r
    exact hι_act r
  have hx_eq : x = M_J⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) := by
    have hinv : M_J⁻¹ * M_J = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMJ_unit)
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M_J⁻¹ * M_J) *ᵥ x := by rw [hinv]
      _ = M_J⁻¹ *ᵥ (M_J *ᵥ x) := (Matrix.mulVec_mulVec x M_J⁻¹ M_J).symm
      _ = M_J⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) := by rw [hMJ_x]
  have hbA : primalMultiplier B M ᵥ* M = leadingRowSum M :=
    primalMultiplier_vecMul_eq hC
  have hlower : ∑ i : Fin m, primalMultiplier B M i ≤ primalMultiplier B M ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      primalMultiplier B M i = primalMultiplier B M i * 1 := (mul_one _).symm
      _ ≤ primalMultiplier B M i * (M *ᵥ x) i :=
          mul_le_mul_of_nonneg_left (hx_ge i) (hb_nonneg i)
  have hcs : primalMultiplier B M ⬝ᵥ (M *ᵥ x) ≤
      Real.sqrt (∑ j : Fin n, leadingRowSum M j ^ 2) * Real.sqrt (∑ j : Fin n, x j ^ 2) := by
    rw [Matrix.dotProduct_mulVec, hbA]
    exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (leadingRowSum M) x
  have hu_coord : ∀ j : Fin n, |leadingRowSum M j| ≤ (n : ℝ) * (2 : ℝ) ^ l := by
    intro j
    rw [leadingRowSum_eq_sum hnm, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hentry : ∀ k ∈ (Finset.univ : Finset (Fin n)), |M (Fin.castLE hnm k) j| ≤ (2 : ℝ) ^ l :=
      fun k _ ↦ by simpa [M, intToRealMatrix_apply] using le_of_lt (hA (Fin.castLE hnm k) j)
    refine (Finset.sum_le_sum hentry).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hu_sq : ∑ j : Fin n, leadingRowSum M j ^ 2 ≤ (n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        leadingRowSum M j ^ 2 ≤ ((n : ℝ) * (2 : ℝ) ^ l) ^ 2 := by
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_coord j) 2
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      ← pow_mul]
    ring_nf
    exact le_rfl
  have hx_coord : ∀ j : Fin n,
      |x j| ≤ (n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l) ^ (n - 1) := by
    intro j
    rw [hx_eq, Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hentry : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        |M_J⁻¹ j k * 1| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l) ^ (n - 1) := by
      intro k _
      rw [mul_one]
      exact abs_submatrix_inv_entry_hadamard_le A (fun r c ↦ le_of_lt (hA r c)) ι hli j k
    refine (Finset.sum_le_sum hentry).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hx_sq : ∑ j : Fin n, x j ^ 2 ≤
      (n : ℝ) ^ 3 * ((n - 1 : ℕ) : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * ((n - 1) * l)) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        x j ^ 2 ≤ ((n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ l) ^ (n - 1)) ^ 2 := by
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx_coord j) 2
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul,
      ← pow_mul]
    have hexp : (2 : ℝ) ^ (l * ((n - 1) * 2)) = (2 : ℝ) ^ (2 * ((n - 1) * l)) := by
      congr 1
      ring
    rw [hexp]
    ring_nf
    exact le_rfl
  have hl1 : 1 ≤ l := by
    by_contra hl0
    have : l = 0 := by omega
    subst this
    omega
  have hprod_sq_lt :
      (∑ j : Fin n, leadingRowSum M j ^ 2) * (∑ j : Fin n, x j ^ 2) <
        ((4 : ℝ) ^ (n * l)) ^ 2 := by
    have h4eq : ((4 : ℝ) ^ (n * l)) ^ 2 = (2 : ℝ) ^ (2 * (n * l)) * (2 : ℝ) ^ (2 * (n * l)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simp only [Nat.cast_one, one_pow, mul_one, one_mul, Nat.sub_self, pow_zero]
        at hu_sq hx_sq ⊢
      have hx1 : ∑ j : Fin 1, x j ^ 2 ≤ 1 := by simpa using hx_sq
      have hu1 : ∑ j : Fin 1, leadingRowSum M j ^ 2 < (2 : ℝ) ^ (2 * l) := by
        have hlt0 : |leadingRowSum M 0| < (2 : ℝ) ^ l := by
          have h0 := hA (Fin.castLE hnm 0) 0
          have heq : leadingRowSum M 0 = (A (Fin.castLE hnm 0) 0 : ℝ) := by
            rw [leadingRowSum_eq_sum hnm, Finset.sum_apply, Fin.sum_univ_one]
            simp [M, intToRealMatrix_apply]
          simpa [heq] using h0
        have hsq0 : leadingRowSum M 0 ^ 2 < ((2 : ℝ) ^ l) ^ 2 := by
          rw [← sq_abs (leadingRowSum M 0)]
          exact pow_lt_pow_left₀ hlt0 (abs_nonneg _) (by norm_num)
        rw [Fin.sum_univ_one]
        simpa [← pow_mul, mul_comm l 2] using hsq0
      have hmul1 : (∑ j : Fin 1, leadingRowSum M j ^ 2) * (∑ j : Fin 1, x j ^ 2) <
          (2 : ℝ) ^ (2 * l) := by
        calc
          (∑ j : Fin 1, leadingRowSum M j ^ 2) * (∑ j : Fin 1, x j ^ 2)
            ≤ (∑ j : Fin 1, leadingRowSum M j ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hx1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ∑ j : Fin 1, leadingRowSum M j ^ 2 := mul_one _
          _ < (2 : ℝ) ^ (2 * l) := hu1
      have hpow2 : (2 : ℝ) ^ (2 * l) < (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * l) := by
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * l) :=
          one_lt_pow₀ (by norm_num) (by omega)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * l)]
      simp only [one_mul] at h4eq
      rw [h4eq]
      exact lt_trans hmul1 hpow2
    · have hl2 : 2 ≤ l := by
        by_contra hl1'
        have : l = 1 := by omega
        subst this
        omega
      have hbase := mul_le_mul hu_sq hx_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)
      have hpow_comb : ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
          ((2 : ℝ) ^ 3 * ((2 - 1 : ℕ) : ℝ) ^ (2 - 1) * (2 : ℝ) ^ (2 * ((2 - 1) * l))) =
          (64 : ℝ) * (2 : ℝ) ^ (4 * l) := by
        calc
          ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
              ((2 : ℝ) ^ 3 * ((2 - 1 : ℕ) : ℝ) ^ (2 - 1) * (2 : ℝ) ^ (2 * ((2 - 1) * l)))
            = (64 : ℝ) * ((2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * l)) := by
              norm_num
              ring
          _ = (64 : ℝ) * (2 : ℝ) ^ (4 * l) := by
              rw [← pow_add]
              ring_nf
      have h64_lt : (64 : ℝ) < (2 : ℝ) ^ (4 * l) := by
        have h1 : (64 : ℝ) < (2 : ℝ) ^ 8 := by norm_num
        have h2 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (4 * l) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact lt_of_lt_of_le h1 h2
      rw [h4eq]
      have hle_64 : (∑ j : Fin 2, leadingRowSum M j ^ 2) * (∑ j : Fin 2, x j ^ 2) ≤
          (64 : ℝ) * (2 : ℝ) ^ (4 * l) :=
        hbase.trans_eq hpow_comb
      have hlt_pow : (64 : ℝ) * (2 : ℝ) ^ (4 * l) <
          (2 : ℝ) ^ (2 * (2 * l)) * (2 : ℝ) ^ (2 * (2 * l)) := by
        have hid : 2 * (2 * l) = 4 * l := by ring
        rw [hid]
        exact mul_lt_mul_of_pos_right h64_lt (by positivity)
      exact lt_of_le_of_lt hle_64 hlt_pow
    · rcases Nat.lt_trichotomy n 4 with hn3' | rfl | hn5
      · have hn_eq : n = 3 := by omega
        subst hn_eq
        have hl2 : 2 ≤ l := by
          by_contra hl1'
          have : l = 1 := by omega
          subst this
          omega
        have hbase := mul_le_mul hu_sq hx_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
        have hpow_comb : ((3 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
            ((3 : ℝ) ^ 3 * ((3 - 1 : ℕ) : ℝ) ^ (3 - 1) * (2 : ℝ) ^ (2 * ((3 - 1) * l))) =
            (2916 : ℝ) * (2 : ℝ) ^ (6 * l) := by
          calc
            ((3 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
                ((3 : ℝ) ^ 3 * ((3 - 1 : ℕ) : ℝ) ^ (3 - 1) * (2 : ℝ) ^ (2 * ((3 - 1) * l)))
              = (2916 : ℝ) * ((2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (4 * l)) := by
                norm_num
                ring
            _ = (2916 : ℝ) * (2 : ℝ) ^ (6 * l) := by
                rw [← pow_add]
                ring_nf
        have h2916_lt : (2916 : ℝ) < (2 : ℝ) ^ (6 * l) := by
          have h1 : (2916 : ℝ) < (2 : ℝ) ^ 12 := by norm_num
          have h2 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ (6 * l) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact lt_of_lt_of_le h1 h2
        rw [h4eq]
        have hle_2916 : (∑ j : Fin 3, leadingRowSum M j ^ 2) * (∑ j : Fin 3, x j ^ 2) ≤
            (2916 : ℝ) * (2 : ℝ) ^ (6 * l) :=
          hbase.trans_eq hpow_comb
        have hlt_pow : (2916 : ℝ) * (2 : ℝ) ^ (6 * l) <
            (2 : ℝ) ^ (2 * (3 * l)) * (2 : ℝ) ^ (2 * (3 * l)) := by
          have hid : 2 * (3 * l) = 6 * l := by ring
          rw [hid]
          exact mul_lt_mul_of_pos_right h2916_lt (by positivity)
        exact lt_of_le_of_lt hle_2916 hlt_pow
      · have hl3 : 3 ≤ l := by
          by_contra hl2'
          have : l ≤ 2 := by omega
          have hpow_le : 2 ^ l ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
          omega
        have hbase := mul_le_mul hu_sq hx_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
        have hpow_comb : ((4 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
            ((4 : ℝ) ^ 3 * ((4 - 1 : ℕ) : ℝ) ^ (4 - 1) * (2 : ℝ) ^ (2 * ((4 - 1) * l))) =
            (110592 : ℝ) * (2 : ℝ) ^ (8 * l) := by
          calc
            ((4 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
                ((4 : ℝ) ^ 3 * ((4 - 1 : ℕ) : ℝ) ^ (4 - 1) * (2 : ℝ) ^ (2 * ((4 - 1) * l)))
              = (110592 : ℝ) * ((2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (6 * l)) := by
                norm_num
                ring
            _ = (110592 : ℝ) * (2 : ℝ) ^ (8 * l) := by
                rw [← pow_add]
                ring_nf
        have h110592_lt : (110592 : ℝ) < (2 : ℝ) ^ (8 * l) := by
          have h1 : (110592 : ℝ) < (2 : ℝ) ^ 24 := by norm_num
          have h2 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (8 * l) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact lt_of_lt_of_le h1 h2
        rw [h4eq]
        have hle_110592 : (∑ j : Fin 4, leadingRowSum M j ^ 2) * (∑ j : Fin 4, x j ^ 2) ≤
            (110592 : ℝ) * (2 : ℝ) ^ (8 * l) :=
          hbase.trans_eq hpow_comb
        have hlt_pow : (110592 : ℝ) * (2 : ℝ) ^ (8 * l) <
            (2 : ℝ) ^ (2 * (4 * l)) * (2 : ℝ) ^ (2 * (4 * l)) := by
          have hid : 2 * (4 * l) = 8 * l := by ring
          rw [hid]
          exact mul_lt_mul_of_pos_right h110592_lt (by positivity)
        exact lt_of_le_of_lt hle_110592 hlt_pow
      · have hbase := mul_le_mul hu_sq hx_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
        have hnm_le : ((n - 1 : ℕ) : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ (n - 1) := by
          gcongr
          have : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
          exact_mod_cast this
        have hpow_comb : ((n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
            ((n : ℝ) ^ 3 * ((n - 1 : ℕ) : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * ((n - 1) * l))) ≤
            (n : ℝ) ^ (n + 5) * (2 : ℝ) ^ (2 * (n * l)) := by
          calc
            ((n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
                ((n : ℝ) ^ 3 * ((n - 1 : ℕ) : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * ((n - 1) * l)))
              ≤ ((n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * l)) *
                  ((n : ℝ) ^ 3 * (n : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * ((n - 1) * l))) := by gcongr
            _ = ((n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (n : ℝ) ^ (n - 1)) *
                  ((2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * ((n - 1) * l))) := by ring
            _ = (n : ℝ) ^ (n + 5) * (2 : ℝ) ^ (2 * (n * l)) := by
                  rw [← pow_add, ← pow_add, ← pow_add]
                  congr 1
                  · congr 1
                    omega
                  · congr 1
                    have hsub : 2 * l + 2 * ((n - 1) * l) = 2 * (n * l) := by
                      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
                      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
                      ring
                    exact hsub
        have hn_lt : (n : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast hnl
        have hnpow_lt : (n : ℝ) ^ (n + 5) < (2 : ℝ) ^ ((n + 5) * l) := by
          have h1 : (n : ℝ) ^ (n + 5) < ((2 : ℝ) ^ l) ^ (n + 5) :=
            pow_lt_pow_left₀ hn_lt (Nat.cast_nonneg n) (by omega)
          rwa [← pow_mul, mul_comm l (n + 5)] at h1
        have h2pow_le : (2 : ℝ) ^ ((n + 5) * l) ≤ (2 : ℝ) ^ (2 * (n * l)) := by
          apply pow_le_pow_right₀ (by norm_num)
          have h5 : n + 5 ≤ 2 * n := by omega
          calc
            (n + 5) * l ≤ (2 * n) * l := Nat.mul_le_mul_right l h5
            _ = 2 * (n * l) := by ring
        rw [h4eq]
        calc
          (∑ j : Fin n, leadingRowSum M j ^ 2) * (∑ j : Fin n, x j ^ 2)
            ≤ (n : ℝ) ^ (n + 5) * (2 : ℝ) ^ (2 * (n * l)) := hbase.trans hpow_comb
          _ < (2 : ℝ) ^ ((n + 5) * l) * (2 : ℝ) ^ (2 * (n * l)) :=
              mul_lt_mul_of_pos_right hnpow_lt (by positivity)
          _ ≤ (2 : ℝ) ^ (2 * (n * l)) * (2 : ℝ) ^ (2 * (n * l)) := by gcongr
  have hsqrt_lt :
      Real.sqrt (∑ j : Fin n, leadingRowSum M j ^ 2) * Real.sqrt (∑ j : Fin n, x j ^ 2) <
        (4 : ℝ) ^ (n * l) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (n * l))]
    exact Real.sqrt_lt_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hprod_sq_lt
  linarith [hlower.trans hcs]

/-! ### Simplex Convex-Hull Characterization and Volume Formula -/

/-- The enclosing simplex $\triangleleft^B$ is convex. -/
theorem convex_dmaSimplex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (dmaSimplex B A) := by
  intro x hx y hy a b ha hb hab
  rw [mem_dmaSimplex_iff] at hx hy ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * (leadingRowSum A ⬝ᵥ x) + b * (leadingRowSum A ⬝ᵥ y)
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith

/-- The origin belongs to $\triangleleft^B$. -/
theorem zero_mem_dmaSimplex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ dmaSimplex B A := by
  rw [mem_dmaSimplex_iff]
  simp

/-- Each nonzero vertex $v_k = V \overline{e}_k / d_k$ belongs to $\triangleleft^B$ when $C = B A$
is invertible and $d_k > 0$. -/
theorem simplexVertex_mem_dmaSimplex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) (k : Fin n) :
    simplexVertex B A k ∈ dmaSimplex B A := by
  rw [mem_dmaSimplex_iff]
  refine ⟨fun r ↦ ?_, le_of_eq (leadingRowSum_dotProduct_simplexVertex (hd k).ne')⟩
  rw [dualMatrix_mulVec_simplexVertex hC k r]
  split_ifs
  · exact inv_nonneg.mpr (hd k).le
  · exact le_rfl

/-- The barycenter $\mathbf{v} / (n + 1)$ of $\triangleleft^B$ belongs to $\triangleleft^B$ when
$C = B A$ is invertible and $d > \mathbf{0}$. -/
theorem simplexCenter_mem_dmaSimplex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    simplexCenter B A ∈ dmaSimplex B A := by
  rw [mem_dmaSimplex_iff]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [simplexCenter_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      simplexVertexSum_def, Matrix.mulVec_sum, Finset.sum_apply]
    refine mul_nonneg (inv_nonneg.mpr hn1.le) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact ((mem_dmaSimplex_iff).mp (simplexVertex_mem_dmaSimplex hC hd k)).1 r
  · rw [simplexCenter_def, dotProduct_smul, smul_eq_mul, simplexVertexSum_def, dotProduct_sum]
    have hsum : (∑ k : Fin n, leadingRowSum A ⬝ᵥ simplexVertex B A k) = (n : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ leadingRowSum_dotProduct_simplexVertex (hd k).ne']
      simp
    rw [hsum, inv_mul_le_one₀ hn1]
    linarith

private lemma vector_eq_sum_simplexVertex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) (x : Fin n → ℝ) :
    x = ∑ k : Fin n, (dualWeights B A k * (dualMatrix B A *ᵥ x) k) • simplexVertex B A k := by
  have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, simplexVertex_apply, smul_eq_mul]
  have hterm : ∀ k : Fin n,
      (dualWeights B A k * (dualMatrix B A *ᵥ x) k) *
        ((dualWeights B A k)⁻¹ * invDualMatrix B A j k) =
      invDualMatrix B A j k * (dualMatrix B A *ᵥ x) k := by
    intro k
    have hdk : dualWeights B A k ≠ 0 := hd k
    calc
      (dualWeights B A k * (dualMatrix B A *ᵥ x) k) *
          ((dualWeights B A k)⁻¹ * invDualMatrix B A j k)
        = (dualWeights B A k * (dualWeights B A k)⁻¹) *
            (invDualMatrix B A j k * (dualMatrix B A *ᵥ x) k) := by ring
      _ = invDualMatrix B A j k * (dualMatrix B A *ᵥ x) k := by
          rw [mul_inv_cancel₀ hdk, one_mul]
  simp_rw [hterm]
  have hmul : (invDualMatrix B A *ᵥ (dualMatrix B A *ᵥ x)) j = x j := by
    rw [Matrix.mulVec_mulVec, hVC, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using hmul.symm

private lemma sum_dualWeights_mul_dualMatrix_mulVec {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A)) (x : Fin n → ℝ) :
    ∑ k : Fin n, dualWeights B A k * (dualMatrix B A *ᵥ x) k = leadingRowSum A ⬝ᵥ x := by
  have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  have hdC : dualWeights B A ᵥ* dualMatrix B A = leadingRowSum A := by
    rw [dualWeights_def, Matrix.vecMul_vecMul, hVC, Matrix.vecMul_one]
  calc
    ∑ k : Fin n, dualWeights B A k * (dualMatrix B A *ᵥ x) k
      = dualWeights B A ⬝ᵥ (dualMatrix B A *ᵥ x) := rfl
    _ = (dualWeights B A ᵥ* dualMatrix B A) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = leadingRowSum A ⬝ᵥ x := by rw [hdC]

/-- **Convex-hull representation of $\triangleleft^B$.** When $C = B A$ is invertible and
$d > \mathbf{0}$, the enclosing simplex $\triangleleft^B$ equals the convex hull of
$\{\mathbf{0}\} \cup \{v_k \mid k < n\}$. -/
theorem dmaSimplex_eq_convexHull {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    dmaSimplex B A = convexHull ℝ (insert (0 : Fin n → ℝ) (Set.range (simplexVertex B A))) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_dmaSimplex_iff] at hx
    let α : Fin n → ℝ := fun k ↦ dualWeights B A k * (dualMatrix B A *ᵥ x) k
    have hα_nonneg : ∀ k : Fin n, 0 ≤ α k :=
      fun k ↦ mul_nonneg (hd k).le (hx.1 k)
    have hα_sum : ∑ k : Fin n, α k = leadingRowSum A ⬝ᵥ x :=
      sum_dualWeights_mul_dualMatrix_mulVec hC x
    let α₀ : ℝ := 1 - ∑ k : Fin n, α k
    have hα₀_nonneg : 0 ≤ α₀ := by
      dsimp [α₀]
      linarith [hx.2]
    let w : Option (Fin n) → ℝ := fun o ↦ o.elim α₀ α
    let z : Option (Fin n) → (Fin n → ℝ) := fun o ↦ o.elim 0 (simplexVertex B A)
    have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
      intro o _
      cases o with
      | none => exact hα₀_nonneg
      | some k => exact hα_nonneg k
    have hw_sum : ∑ o : Option (Fin n), w o = 1 := by
      rw [Fintype.sum_option]
      dsimp [w, α₀]
      ring
    have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
        z o ∈ insert (0 : Fin n → ℝ) (Set.range (simplexVertex B A)) := by
      intro o _
      cases o with
      | none => exact Set.mem_insert _ _
      | some k => exact Set.mem_insert_of_mem _ ⟨k, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Option (Fin n)))
      hw_nonneg (by linarith) hz_mem
    have hcm_eq : (Finset.univ : Finset (Option (Fin n))).centerMass w z = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fintype.sum_option]
      dsimp [w, z]
      rw [smul_zero, zero_add]
      exact (vector_eq_sum_simplexVertex hC (fun k ↦ (hd k).ne') x).symm
    rwa [hcm_eq] at hcm
  · refine (convex_dmaSimplex B A).convexHull_subset_iff.mpr ?_
    rintro x (rfl | ⟨k, rfl⟩)
    · exact zero_mem_dmaSimplex B A
    · exact simplexVertex_mem_dmaSimplex hC hd k

private theorem integral_sub_sum_pow_fullSimplex (m : ℕ) :
    ∀ n : ℕ, ∫ u in TauCeti.fullSimplex m, (1 - ∑ i : Fin m, u i) ^ n =
      (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  induction m with
  | zero =>
    intro n
    have hv : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) =
        MeasureTheory.Measure.pi fun _ ↦ MeasureTheory.volume from rfl,
        MeasureTheory.Measure.pi_of_empty]
      simp
    have hpre := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    have hvLp : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      simpa [hv] using hpre
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [TauCeti.fullSimplex_zero_eq_univ, MeasureTheory.Measure.real, hvLp, div_self hn]
  | succ m ih =>
    intro n
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (1 - ∑ i : Fin (m + 1), u i) ^ n := by
      have hu : ∀ i : Fin (m + 1), Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u i :=
        fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
      fun_prop
    rw [TauCeti.setIntegral_fullSimplex_eq_iterated
      (hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex _)) 0]
    have hinner (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
        ∫ t in Set.Icc 0 (1 - ∑ k, y k),
          (1 - ∑ i : Fin (m + 1), (WithLp.toLp 2 (Fin.insertNth 0 t y) :
            EuclideanSpace ℝ (Fin (m + 1))) i) ^ n =
          (1 - ∑ k, y k) ^ (n + 1) / (n + 1 : ℝ) := by
      set S : ℝ := 1 - ∑ k, y k
      have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
      have hsum : ∀ t : ℝ, 1 - ∑ i : Fin (m + 1),
          (WithLp.toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i = S - t :=
        fun t ↦ by simp [S, Fin.sum_univ_succ]; ring
      simp_rw [hsum]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) S, sub_self, sub_zero,
        integral_pow]
      simp [S]
    have hchg : ∫ y in TauCeti.coordinateSimplex (Fin m), (1 - ∑ k, y k) ^ (n + 1) / (n + 1 : ℝ) =
        ∫ u in TauCeti.fullSimplex m, (1 - ∑ k, u k) ^ (n + 1) / (n + 1 : ℝ) := by
      have hpre : WithLp.ofLp ⁻¹' TauCeti.coordinateSimplex (Fin m) = TauCeti.fullSimplex m := by
        ext u
        simp [TauCeti.mem_coordinateSimplex, TauCeti.mem_fullSimplex_iff]
      rw [← (PiLp.volume_preserving_ofLp (Fin m)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding, hpre]
    rw [MeasureTheory.setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet
      hinner, hchg]
    simp_rw [div_eq_mul_inv]
    rw [MeasureTheory.integral_mul_const, ih (n + 1)]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmn : ((m + 1 + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show m + (n + 1) = m + 1 + n by omega, Nat.factorial_succ n]
    push_cast
    field_simp [hn1, hmn]

private theorem volume_coordinateSimplex_fin (m : ℕ) :
    MeasureTheory.volume (TauCeti.coordinateSimplex (Fin m)) =
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) := by
  have hreal : MeasureTheory.volume.real (TauCeti.fullSimplex m) = (m.factorial : ℝ)⁻¹ := by
    simpa [one_div] using integral_sub_sum_pow_fullSimplex m 0
  have hfull : MeasureTheory.volume (TauCeti.fullSimplex m) =
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) := by
    rw [← hreal, MeasureTheory.Measure.real,
      ENNReal.ofReal_toReal (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne]
  have hpre : WithLp.ofLp ⁻¹' TauCeti.coordinateSimplex (Fin m) = TauCeti.fullSimplex m := by
    ext u
    simp [TauCeti.mem_coordinateSimplex, TauCeti.mem_fullSimplex_iff]
  rw [← (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (TauCeti.isClosed_coordinateSimplex (Fin m)).measurableSet.nullMeasurableSet, hpre, hfull]

/-- **Lebesgue volume of $\triangleleft^B$ (`ℝ≥0∞` form).** When $C = B A$ is invertible and
$d > \mathbf{0}$, $\mathrm{vol}(\triangleleft^B) = (n! |\det(D C)|)^{-1}$. -/
theorem dmaSimplex_volume_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    MeasureTheory.volume (dmaSimplex B A) =
      ENNReal.ofReal (((Nat.factorial n : ℝ) * |scaledDualDet B A|)⁻¹) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (dualWeights B A) * dualMatrix B A
  have hM_det : M.det = scaledDualDet B A := (scaledDualDet_def B A).symm
  have hdet_ne : scaledDualDet B A ≠ 0 := by
    rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne') ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, hM_det]
    exact Ne.isUnit hdet_ne
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := M.toLin'
  have hT_det : LinearMap.det T = scaledDualDet B A := by
    rw [LinearMap.det_toLin', hM_det]
  have himg : T '' dmaSimplex B A = TauCeti.coordinateSimplex (Fin n) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [TauCeti.mem_coordinateSimplex]
      rw [mem_dmaSimplex_iff] at hx
      have hTy : ∀ k : Fin n, T x k = dualWeights B A k * (dualMatrix B A *ᵥ x) k := by
        intro k
        simp [T, M, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [hTy k]
        exact mul_nonneg (hd k).le (hx.1 k)
      · simp_rw [hTy]
        rw [sum_dualWeights_mul_dualMatrix_mulVec hC x]
        exact hx.2
    · intro hy
      rw [TauCeti.mem_coordinateSimplex] at hy
      have hM_inv : M * M⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit)
      refine ⟨M⁻¹ *ᵥ y, ?_, ?_⟩
      · rw [mem_dmaSimplex_iff]
        have hMx : ∀ k : Fin n,
            dualWeights B A k * (dualMatrix B A *ᵥ (M⁻¹ *ᵥ y)) k = y k := by
          intro k
          have h1 : (M *ᵥ (M⁻¹ *ᵥ y)) k = y k := by
            rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
          have h2 : (M *ᵥ (M⁻¹ *ᵥ y)) k =
              dualWeights B A k * (dualMatrix B A *ᵥ (M⁻¹ *ᵥ y)) k := by
            simp [M, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
          rw [← h2, h1]
        refine ⟨fun k ↦ ?_, ?_⟩
        · have hk : 0 ≤ dualWeights B A k * (dualMatrix B A *ᵥ (M⁻¹ *ᵥ y)) k := by
            rw [hMx k]
            exact hy.1 k
          exact nonneg_of_mul_nonneg_right hk (hd k)
        · rw [← sum_dualWeights_mul_dualMatrix_mulVec hC (M⁻¹ *ᵥ y)]
          simp_rw [hMx]
          exact hy.2
      · simp [T, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hM_inv]
  have hhaar :=
    MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume T (dmaSimplex B A)
  rw [himg, hT_det, volume_coordinateSimplex_fin n] at hhaar
  have habs_pos : 0 < |scaledDualDet B A| := abs_pos.mpr hdet_ne
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : ENNReal.ofReal |scaledDualDet B A| *
      ENNReal.ofReal (((Nat.factorial n : ℝ) * |scaledDualDet B A|)⁻¹) =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_mul habs_pos.le]
    congr 1
    field_simp [habs_pos.ne', hfac_pos.ne']
  rw [← hmul] at hhaar
  have hne_zero : ENNReal.ofReal |scaledDualDet B A| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr habs_pos).ne'
  have hne_top : ENNReal.ofReal |scaledDualDet B A| ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hne_zero hne_top).mp hhaar.symm

/-- **Real-valued Lebesgue volume of $\triangleleft^B$.** When $C = B A$ is invertible and
$d > \mathbf{0}$, $\mathrm{vol}(\triangleleft^B) = (n! |\det(D C)|)^{-1}$. -/
theorem dmaSimplex_volume_real_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    MeasureTheory.volume.real (dmaSimplex B A) =
      ((Nat.factorial n : ℝ) * |scaledDualDet B A|)⁻¹ := by
  rw [MeasureTheory.Measure.real, dmaSimplex_volume_eq hC hd,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]

/-- **Negative log-volume potential formula.** When $C = B A$ is invertible and $d > \mathbf{0}$,
$-\log \mathrm{vol}(\triangleleft^B) = \log(n! |\det(D C)|)$. -/
theorem neg_log_volume_real_dmaSimplex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    -Real.log (MeasureTheory.volume.real (dmaSimplex B A)) =
      Real.log ((Nat.factorial n : ℝ) * |scaledDualDet B A|) := by
  rw [dmaSimplex_volume_real_eq hC hd, Real.log_inv, neg_neg]

/-! ### Pivot Existence When Simplex Barycenter Fails Feasibility -/

private lemma row_eq_sum_simplexVertex_dualMatrix {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) (w : Fin n → ℝ) :
    w = ∑ k : Fin n, (dualWeights B A k * (w ⬝ᵥ simplexVertex B A k)) • dualMatrix B A k := by
  have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, simplexVertex_def, dotProduct_smul, smul_eq_mul]
  have hterm : ∀ k : Fin n,
      (dualWeights B A k * ((dualWeights B A k)⁻¹ * (w ⬝ᵥ (invDualMatrix B A).col k))) *
        dualMatrix B A k j =
      (w ⬝ᵥ (invDualMatrix B A).col k) * dualMatrix B A k j := by
    intro k
    have hdk : dualWeights B A k ≠ 0 := hd k
    calc
      (dualWeights B A k * ((dualWeights B A k)⁻¹ * (w ⬝ᵥ (invDualMatrix B A).col k))) *
          dualMatrix B A k j
        = (dualWeights B A k * (dualWeights B A k)⁻¹) *
            ((w ⬝ᵥ (invDualMatrix B A).col k) * dualMatrix B A k j) := by ring
      _ = (w ⬝ᵥ (invDualMatrix B A).col k) * dualMatrix B A k j := by
          rw [mul_inv_cancel₀ hdk, one_mul]
  simp_rw [hterm]
  have hmul : ((w ᵥ* invDualMatrix B A) ᵥ* dualMatrix B A) j = w j := by
    rw [Matrix.vecMul_vecMul, hVC, Matrix.vecMul_one]
  simpa [Matrix.vecMul, dotProduct, Matrix.col_apply] using hmul.symm

/-- **Pivot or inconsistency dichotomy.** Suppose $B \ge \mathbf{0}$ entrywise, $C = B A$ is
invertible, and $d > \mathbf{0}$. Whenever the simplex center $\mathbf{v} / (n + 1)$ violates
$A x > \mathbf{0}$, either there exist a violated constraint $i$ and vertex index $j$ satisfying
$a_i \cdot \mathbf{v} \le 0$ and $a_i \cdot v_j = \max_k a_i \cdot v_k > 0$, or there exists a
nonnegative nonzero dual certificate $b \ge \mathbf{0}$ with $b \ne \mathbf{0}$ and
$b A = \mathbf{0}$. -/
theorem exists_pivot_or_inconsistent_of_center_not_feasible {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hB : ∀ k i, 0 ≤ B k i) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (hcenter : ¬ ∀ i : Fin m, 0 < (A *ᵥ simplexCenter B A) i) :
    (∃ (i : Fin m) (j : Fin n),
      A i ⬝ᵥ simplexVertexSum B A ≤ 0 ∧
      (∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) ∧
      0 < A i ⬝ᵥ simplexVertex B A j) ∨
    (∃ b : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b i) ∧ b ≠ 0 ∧ b ᵥ* A = 0) := by
  push Not at hcenter
  obtain ⟨i, hi_le⟩ := hcenter
  have hsum_le : A i ⬝ᵥ simplexVertexSum B A ≤ 0 := by
    rw [simplexCenter_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi_le
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact nonpos_of_mul_nonpos_right hi_le (inv_pos.mpr hn1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · right
    refine ⟨Pi.single i (1 : ℝ), fun r ↦ ?_, ?_, ?_⟩
    · by_cases hr : r = i
      · subst hr
        simp
      · simp [hr]
    · intro h0
      have := congrFun h0 i
      simp at this
    · ext j
      exact Fin.elim0 j
  · have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    obtain ⟨j, _, hj_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun k : Fin n ↦ A i ⬝ᵥ simplexVertex B A k) huniv
    by_cases hj_pos : 0 < A i ⬝ᵥ simplexVertex B A j
    · exact Or.inl ⟨i, j, hsum_le, fun k ↦ hj_max k (Finset.mem_univ k), hj_pos⟩
    · right
      push Not at hj_pos
      have hk_nonpos : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ 0 :=
        fun k ↦ (hj_max k (Finset.mem_univ k)).trans hj_pos
      let b : Fin m → ℝ := Pi.single i (1 : ℝ) +
        ∑ k : Fin n, (dualWeights B A k * (-(A i ⬝ᵥ simplexVertex B A k))) • B k
      refine ⟨b, fun r ↦ ?_, ?_, ?_⟩
      · dsimp [b]
        rw [Finset.sum_apply]
        refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
        · by_cases hr : r = i
          · subst hr
            simp
          · simp [hr]
        · rw [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (mul_nonneg (hd k).le (neg_nonneg.mpr (hk_nonpos k))) (hB k r)
      · intro hb0
        have hbi : 1 ≤ b i := by
          dsimp [b]
          rw [Pi.single_eq_same, Finset.sum_apply]
          have hsum_nonneg : 0 ≤ ∑ k : Fin n,
              ((dualWeights B A k * (-(A i ⬝ᵥ simplexVertex B A k))) • B k) i := by
            refine Finset.sum_nonneg fun k _ ↦ ?_
            rw [Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (mul_nonneg (hd k).le (neg_nonneg.mpr (hk_nonpos k))) (hB k i)
          linarith
        have hbi0 : b i = 0 := by
          rw [hb0]
          rfl
        linarith
      · have hdecomp := row_eq_sum_simplexVertex_dualMatrix hC (fun k ↦ (hd k).ne') (A i)
        ext c
        dsimp [b]
        rw [Matrix.add_vecMul, Matrix.single_vecMul, one_smul, Matrix.sum_vecMul, Pi.add_apply,
          Finset.sum_apply, Matrix.row_apply]
        have hrow_eq : ∀ k : Fin n, (B k ᵥ* A) c = dualMatrix B A k c := fun k ↦ by
          simp [Matrix.vecMul, dualMatrix_apply, Matrix.mul_apply, dotProduct]
        simp_rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hrow_eq, mul_neg, neg_mul,
          Finset.sum_neg_distrib]
        have hAi : A i c = ∑ k : Fin n,
            dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k) * dualMatrix B A k c := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hdecomp c
        linarith

/-- **Pivot existence for feasible systems.** When $B \ge \mathbf{0}$ entrywise, $C = B A$ is
invertible, $d > \mathbf{0}$, and $A x > \mathbf{0}$ is consistent, any barycenter
$\mathbf{v} / (n + 1)$ failing $A x > \mathbf{0}$ yields a pivot pair $(i, j)$ with
$a_i \cdot \mathbf{v} \le 0$ and $a_i \cdot v_j = \max_k a_i \cdot v_k > 0$. -/
theorem exists_pivot_of_center_not_feasible {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hB : ∀ k i, 0 ≤ B k i) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (hfeas : ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (A *ᵥ x) i)
    (hcenter : ¬ ∀ i : Fin m, 0 < (A *ᵥ simplexCenter B A) i) :
    ∃ (i : Fin m) (j : Fin n),
      A i ⬝ᵥ simplexVertexSum B A ≤ 0 ∧
      (∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) ∧
      0 < A i ⬝ᵥ simplexVertex B A j := by
  rcases exists_pivot_or_inconsistent_of_center_not_feasible hB hC hd hcenter with hpiv | hdual
  · exact hpiv
  · exact False.elim ((inconsistent_iff_exists_nonneg_dual A).mpr hdual hfeas)

end Papers.arxiv_2101_00101
