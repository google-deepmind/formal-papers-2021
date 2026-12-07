module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2112_11029.VidenskiiNodes

import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Videnskii's Moving-Node Interpolation Theorem

This module formalizes Videnskii's moving-node interpolation theorem for differentiable Chebyshev
systems with the derivative Haar property on `[a, b]` (`arXiv:2112.11029v3`, Section 9, `sec:app`,
`thm:vid`), together with its all-interior-nodes specialization and algebraic monomial instances,
unconditionally under standard Lean axioms. Foundational system properties and counterexamples live
in `VidenskiiSystem`, and critical-point and node constructions live in `VidenskiiNodes`.

## Main declarations

* `Papers.arxiv_2112_11029.videnskiiLogMap`,
  `Papers.arxiv_2112_11029.continuous_videnskiiLogMap`,
  `Papers.arxiv_2112_11029.isLocalHomeomorph_videnskiiLogMap`,
  `Papers.arxiv_2112_11029.isProperMap_videnskiiLogMap`,
  `Papers.arxiv_2112_11029.bijective_videnskiiLogMap`: continuity, local homeomorphism,
  properness, and global bijectivity of `videnskiiLogMap`.
* `Papers.arxiv_2112_11029.videnskii_moving_node_interpolation`,
  `Papers.arxiv_2112_11029.videnskii_moving_node_all_interior`,
  `Papers.arxiv_2112_11029.videnskii_moving_node_monomials`: main moving-node theorems.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:app` (`thm:vid`,
  `eq:Videnskiipolynomial`).

## Formalization Notes

* See `VidenskiiSystem` for counterexamples to omitted `v j > 0`, `n - 1` derivative-zero
  bounds, and `1 ≤ k ≤ n - 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2112_11029
open Filter Function Metric Set Topology

private theorem neg_one_pow_mul_self (j : ℕ) (x : ℝ) : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * x) = x := by
  rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]

private theorem abs_neg_one_pow_mul (j : ℕ) (x : ℝ) : |(-1 : ℝ) ^ j * x| = |x| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Logarithmic signed-amplitude map `x ↦ (log ((-1)^j * P(domainNodes j)))` on
`videnskiiDomain`. -/
def videnskiiLogMap {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) (x : videnskiiDomain hn i r a b ξ₀) (j : Fin (n + 1)) : ℝ :=
  Real.log ((-1 : ℝ) ^ (j : ℕ) *
    videnskiiCombo φ (comboCoeff a φ x.1) (domainNodes hn i r a φ ξ₀ x.1 j))

/-- Unapplied unfolding equation for `videnskiiLogMap`. -/
theorem videnskiiLogMap_def {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) : videnskiiLogMap hn i r a b φ ξ₀ =
      fun (x : videnskiiDomain hn i r a b ξ₀) (j : Fin (n + 1)) ↦ Real.log ((-1 : ℝ) ^ (j : ℕ) *
        videnskiiCombo φ (comboCoeff a φ x.1) (domainNodes hn i r a φ ξ₀ x.1 j)) := by rfl

/-- Pointwise evaluation of `videnskiiLogMap`. -/
theorem videnskiiLogMap_apply {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) (x : videnskiiDomain hn i r a b ξ₀) (j : Fin (n + 1)) :
    videnskiiLogMap hn i r a b φ ξ₀ x j = Real.log ((-1 : ℝ) ^ (j : ℕ) *
      videnskiiCombo φ (comboCoeff a φ x.1) (domainNodes hn i r a φ ξ₀ x.1 j)) := by rfl

/-- Continuity of `videnskiiLogMap` on `videnskiiDomain`. -/
theorem continuous_videnskiiLogMap {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hir : i + r ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b) :
    Continuous (videnskiiLogMap (by omega : 2 ≤ n) i r a b φ ξ₀) := by
  classical
  let hn : 2 ≤ n := by omega
  refine continuous_pi fun j ↦ ?_
  have hsum (s : Finset (Fin (n + 1))) : Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦
      ∑ k ∈ s, comboCoeff a φ x.1 k * φ k (domainNodes hn i r a φ ξ₀ x.1 j)) :=
    Finset.induction_on s continuous_const fun k s hk ih ↦ by
      simp only [Finset.sum_insert hk]
      exact (((continuous_apply k).comp (continuous_comboCoeff hφ)).mul
        ((hφ.contDiffOn k).continuousOn.comp_continuous (continuous_domainNodes hφ j) fun x ↦
          domainNodes_mem_Icc hi hr hir hφ hξa hξb x.2 j)).add ih
  rw [show (fun x : videnskiiDomain hn i r a b ξ₀ ↦ videnskiiLogMap hn i r a b φ ξ₀ x j) =
      fun x ↦ Real.log ((-1 : ℝ) ^ (j : ℕ) *
        ∑ k : Fin (n + 1), comboCoeff a φ x.1 k * φ k (domainNodes hn i r a φ ξ₀ x.1 j)) by
    ext x; rw [videnskiiLogMap_apply, videnskiiCombo_apply]]
  exact (continuous_const.mul (hsum Finset.univ)).log fun x ↦ by
    simpa [videnskiiCombo_apply] using
      ((domainNodes_spec hi hr hir hφ hξa hξb x.2).2.2.2.2 j).ne'

/-- `videnskiiLogMap` is a local homeomorphism on `videnskiiDomain`. -/
theorem isLocalHomeomorph_videnskiiLogMap {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hir : i + r ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b) :
    IsLocalHomeomorph (videnskiiLogMap (by omega : 2 ≤ n) i r a b φ ξ₀) := by
  classical
  let hn : 2 ≤ n := by omega
  refine isLocalHomeomorph_of_locally_injOn (videnskiiDomain_isOpen hn i r a b ξ₀)
    (continuous_videnskiiLogMap hi hr hir hφ hξa hξb) fun x₀ ↦ ?_
  obtain ⟨h0₀, hlast₀, hinter₀, hmono₀, -⟩ := domainNodes_spec hi hr hir hφ hξa hξb x₀.2
  let ξx₀ := domainNodes hn i r a φ ξ₀ x₀.1
  let α : Fin n → ℝ := fun m ↦ (ξx₀ m.castSucc + x₀.1 m.succ) / 2
  let β : Fin n → ℝ := fun m ↦ (x₀.1 m.succ + ξx₀ m.succ) / 2
  have hαβ (m : Fin n) : ξx₀ m.castSucc < α m ∧ α m < x₀.1 m.succ ∧
      x₀.1 m.succ < β m ∧ β m < ξx₀ m.succ := by
    have h := hinter₀ m; refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [α, β, ξx₀] <;> linarith
  have hβα (m₁ m₂ : Fin n) (hm : m₁ < m₂) : β m₁ < α m₂ :=
    ((hαβ m₁).2.2.2.trans_le (hmono₀.monotone (Fin.succ_le_castSucc_iff.mpr hm))).trans (hαβ m₂).1
  let V : Set (videnskiiDomain hn i r a b ξ₀) := (⋂ m : Fin n, {x | x.1 m.succ ∈ Ioo (α m) (β m)}) ∩
    ⋂ j : {j : Fin (n + 1) // 1 ≤ (j : ℕ) ∧ (j : ℕ) < n},
      {x | domainNodes hn i r a φ ξ₀ x.1 j.1 ∈ Ioo (β ⟨(j.1 : ℕ) - 1, by omega⟩) (α ⟨j.1, j.2.2⟩)}
  have hV_open : IsOpen V := (isOpen_iInter_of_finite fun m : Fin n ↦
    isOpen_Ioo.preimage ((continuous_apply m.succ).comp continuous_subtype_val)).inter
      (isOpen_iInter_of_finite fun j : {j : Fin (n + 1) // 1 ≤ (j : ℕ) ∧ (j : ℕ) < n} ↦
        isOpen_Ioo.preimage (continuous_domainNodes hφ j.1))
  have hx₀V : x₀ ∈ V := ⟨mem_iInter.mpr fun m ↦ ⟨(hαβ m).2.1, (hαβ m).2.2.1⟩, mem_iInter.mpr fun j ↦
    ⟨by convert (hαβ ⟨(j.1 : ℕ) - 1, by omega⟩).2.2.2 using 2; ext; simp; omega,
      by convert (hαβ ⟨j.1, j.2.2⟩).1 using 2; ext; simp⟩⟩
  refine ⟨V, hV_open, hx₀V, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
  let c₁ := comboCoeff a φ x₁.1; let c₂ := comboCoeff a φ x₂.1
  let ξ₁ := domainNodes hn i r a φ ξ₀ x₁.1; let ξ₂ := domainNodes hn i r a φ ξ₀ x₂.1
  have hsp₁ := domainNodes_spec hi hr hir hφ hξa hξb x₁.2
  have hsp₂ := domainNodes_spec hi hr hir hφ hξa hξb x₂.2
  have hc₁_sp := comboCoeff_spec hφ x₁.2; have hc₂_sp := comboCoeff_spec hφ x₂.2
  have hx₁m := mem_videnskiiDomain_iff.mp x₁.2
  have hx₂m := mem_videnskiiDomain_iff.mp x₂.2
  have hval_eq (j : Fin (n + 1)) : (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ c₁ (ξ₁ j) =
      (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ c₂ (ξ₂ j) :=
    Real.log_injOn_pos (hsp₁.2.2.2.2 j) (hsp₂.2.2.2.2 j) (congrFun heq j)
  have hζ_ex (j : Fin (n + 1)) : ∃ y, videnskiiCombo φ (c₁ - c₂) y = 0 ∧
      ((j : ℕ) = 0 → y = a) ∧ ((j : ℕ) = n → y = b) ∧
      ∀ hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n, y ∈ Ioo (β ⟨(j : ℕ) - 1, by omega⟩) (α ⟨j, hj.2⟩) := by
    by_cases hξ_eq : ξ₁ j = ξ₂ j
    · refine ⟨ξ₁ j, (mul_eq_zero.mp (by rw [videnskiiCombo_sub, mul_sub, hval_eq j, hξ_eq,
        sub_self])).resolve_left (pow_ne_zero _ (by norm_num)),
        fun h0 ↦ by rw [show j = 0 from Fin.ext (by simp [h0])]; exact hsp₁.1,
        fun hn' ↦ by
          rw [show j = Fin.last n from Fin.ext (by simp [Fin.last, hn'])]; exact hsp₁.2.1,
        fun hj ↦ mem_iInter.mp hx₁.2 ⟨j, hj⟩⟩
    · have hmov : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n ∧ i ≤ (j : ℕ) ∧ (j : ℕ) < i + r := by
        by_contra h
        exact hξ_eq (by dsimp [ξ₁, ξ₂]; rw [domainNodes_apply, domainNodes_apply,
          dite_eq_right h, dite_eq_right h])
      let hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n := ⟨hmov.1, hmov.2.1⟩
      let k : Fin (n - 1) := ⟨(j : ℕ) - 1, by omega⟩
      have hk_eq : (k : ℕ) + 1 = (j : ℕ) := by simp [k]; omega
      have hξ₁_in : ξ₁ j ∈ Ioo (β ⟨k, by omega⟩) (α ⟨j, hj.2⟩) := mem_iInter.mp hx₁.2 ⟨j, hj⟩
      have hξ₂_in : ξ₂ j ∈ Ioo (β ⟨k, by omega⟩) (α ⟨j, hj.2⟩) := mem_iInter.mp hx₂.2 ⟨j, hj⟩
      have hIoo_sub (x : videnskiiDomain hn i r a b ξ₀) (hx : x ∈ V) :
          Ioo (β ⟨k, by omega⟩) (α ⟨j, hj.2⟩) ⊆
            Icc (x.1 (Fin.succ ⟨k, by omega⟩)) (x.1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) :=
        fun _ hu ↦ ⟨((mem_iInter.mp hx.1 ⟨k, by omega⟩).2.trans hu.1).le, (hu.2.trans
          ((by convert (mem_iInter.mp hx.1 ⟨j, hj.2⟩).1 using 2; ext; simp; omega) :
            α ⟨j, hj.2⟩ < x.1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩))).le⟩
      have hξ₁_crit : ξ₁ j = critPt hn φ c₁ (fun m ↦ x₁.1 m.succ) k := by
        dsimp [ξ₁, c₁, k]; rw [domainNodes_apply, dite_eq_left hmov, domainCrit_apply]
      have hξ₂_crit : ξ₂ j = critPt hn φ c₂ (fun m ↦ x₂.1 m.succ) k := by
        dsimp [ξ₂, c₂, k]; rw [domainNodes_apply, dite_eq_left hmov, domainCrit_apply]
      have hlt₁ := (critPt_strictMax_on_Icc hn hφ (hc₁_sp.1.symm ▸ hx₁m.1) hx₁m.2.1 hx₁m.2.2.1
        hx₁m.2.2.2.1 hc₁_sp.2.1 k (hIoo_sub x₁ hx₁ hξ₂_in)).2 (hξ₁_crit ▸ Ne.symm hξ_eq)
      have hlt₂ := (critPt_strictMax_on_Icc hn hφ (hc₂_sp.1.symm ▸ hx₂m.1) hx₂m.2.1 hx₂m.2.2.1
        hx₂m.2.2.2.1 hc₂_sp.2.1 k (hIoo_sub x₂ hx₂ hξ₁_in)).2 (hξ₂_crit ▸ hξ_eq)
      rw [hk_eq, ← hξ₁_crit, hval_eq j] at hlt₁; rw [hk_eq, ← hξ₂_crit, ← hval_eq j] at hlt₂
      obtain ⟨y, hy_in, hy_eq⟩ := isPreconnected_Ioo.intermediate_value₂ hξ₂_in hξ₁_in
        ((continuousOn_const (c := (-1 : ℝ) ^ (j : ℕ))).mul ((videnskiiCombo_continuousOn hφ
          (c₁ - c₂)).mono fun _ hu ↦ ⟨(succ_mem_Icc hφ.lt x₁.2 _).1.trans (hIoo_sub x₁ hx₁ hu).1,
            (hIoo_sub x₁ hx₁ hu).2.trans (succ_mem_Icc hφ.lt x₁.2 _).2⟩))
        (continuousOn_const (c := (0 : ℝ)))
        (by rw [Pi.mul_apply, videnskiiCombo_sub, mul_sub]; dsimp [c₁, c₂]; linarith)
        (by rw [Pi.mul_apply, videnskiiCombo_sub, mul_sub]; dsimp [c₁, c₂]; linarith)
      exact ⟨y, (mul_eq_zero.mp hy_eq).resolve_left (pow_ne_zero _ (by norm_num)),
        fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ hy_in⟩
  let ζ : Fin (n + 1) → ℝ := fun j ↦ (hζ_ex j).choose
  have hζ_lt_α (j : Fin (n + 1)) (hj : (j : ℕ) < n) : ζ j < α ⟨j, hj⟩ := by
    by_cases h0 : (j : ℕ) = 0
    · dsimp only [ζ]; rw [(hζ_ex j).choose_spec.2.1 h0]
      exact (h0₀.symm.trans_le (hmono₀.monotone (Fin.zero_le _))).trans_lt (hαβ ⟨j, hj⟩).1
    · exact ((hζ_ex j).choose_spec.2.2.2 ⟨by omega, hj⟩).2
  have hβ_lt_ζ (j : Fin (n + 1)) (hj : 1 ≤ (j : ℕ)) : β ⟨(j : ℕ) - 1, by omega⟩ < ζ j := by
    by_cases hjn : (j : ℕ) < n
    · exact ((hζ_ex j).choose_spec.2.2.2 ⟨hj, hjn⟩).1
    · dsimp only [ζ]; rw [(hζ_ex j).choose_spec.2.2.1 (by omega)]
      exact (hαβ ⟨(j : ℕ) - 1, by omega⟩).2.2.2.trans_le
        ((hmono₀.monotone (Fin.le_last _)).trans_eq hlast₀)
  have hζ_mono : StrictMono ζ := fun j₁ j₂ hlt ↦ by
    have hj1 : (j₁ : ℕ) < n := by have := j₂.2; have := Fin.lt_def.mp hlt; omega
    have hj2 : 1 ≤ (j₂ : ℕ) := by have := Fin.lt_def.mp hlt; omega
    have hβ_le : β ⟨j₁, hj1⟩ ≤ β ⟨(j₂ : ℕ) - 1, by omega⟩ := by
      rcases eq_or_lt_of_le (show (⟨j₁, hj1⟩ : Fin n) ≤ ⟨(j₂ : ℕ) - 1, by omega⟩ from
        Fin.le_iff_val_le_val.mpr (by simp; have := Fin.lt_def.mp hlt; omega)) with he | hlt'
      · rw [he]
      · exact (hβα _ _ hlt').le.trans ((hαβ _).2.1.trans (hαβ _).2.2.1).le
    exact (((hζ_lt_α j₁ hj1).trans ((hαβ _).2.1.trans (hαβ _).2.2.1)).trans_le hβ_le).trans
      (hβ_lt_ζ j₂ hj2)
  have hζ_ab (j : Fin (n + 1)) : ζ j ∈ Icc a b :=
    ⟨((hζ_ex 0).choose_spec.2.1 rfl).symm.trans_le (hζ_mono.monotone (Fin.zero_le j)),
      (hζ_mono.monotone (Fin.le_last j)).trans_eq ((hζ_ex (Fin.last n)).choose_spec.2.2.1 rfl)⟩
  have hc_eq : comboCoeff a φ x₁.1 = comboCoeff a φ x₂.1 := sub_eq_zero.mp
    (eq_zero_of_videnskiiCombo_eq_zero_at_nodes hφ hζ_mono.injective hζ_ab
      fun j ↦ (hζ_ex j).choose_spec.1)
  refine Subtype.ext (funext fun p ↦ ?_); cases p using Fin.cases with
  | zero => exact hc₁_sp.1.symm.trans (by rw [hc_eq]; exact hc₂_sp.1)
  | succ m =>
    obtain ⟨m', hm'_eq⟩ : x₂.1 m.succ ∈ range (fun m' : Fin n ↦ x₁.1 m'.succ) :=
      (combo_zero_set_eq_range hn hφ (hc₁_sp.1.symm ▸ hx₁m.1) hx₁m.2.1 hx₁m.2.2.1
        hx₁m.2.2.2.1 hc₁_sp.2.1).2.2 ▸
          ⟨succ_mem_Icc hφ.lt x₂.2 m, by rw [hc_eq]; exact hc₂_sp.2.1 m⟩
    have h_in₁ : x₁.1 m'.succ ∈ Ioo (α m') (β m') := mem_iInter.mp hx₁.1 m'
    have h_in₂ : x₂.1 m.succ ∈ Ioo (α m) (β m) := mem_iInter.mp hx₂.1 m
    dsimp only at hm'_eq; rw [← hm'_eq] at h_in₂; rcases lt_trichotomy m' m with hlt | rfl | hgt
    · exact absurd ((h_in₁.2.trans (hβα m' m hlt)).trans h_in₂.1) (lt_irrefl _)
    · exact hm'_eq
    · exact absurd ((h_in₂.2.trans (hβα m m' hgt)).trans h_in₁.1) (lt_irrefl _)

private theorem collapse_interval_of_deriv_ne_zero {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {cseq : ℕ → Fin (n + 1) → ℝ} {cLim : Fin (n + 1) → ℝ}
    (hcLim_ne : cLim ≠ 0) (hc_lim : Tendsto cseq atTop (𝓝 cLim)) {αseq βseq : ℕ → ℝ} {α₀ β₀ : ℝ}
    (hα : Tendsto αseq atTop (𝓝 α₀)) (hβ : Tendsto βseq atTop (𝓝 β₀))
    (hα_ab : α₀ ∈ Icc a b) (hβ_ab : β₀ ∈ Icc a b)
    (hord : ∀ l, a ≤ αseq l ∧ αseq l < βseq l ∧ βseq l ≤ b)
    (hder : ∀ l x, x ∈ Ioo (αseq l) (βseq l) → deriv (videnskiiCombo φ (cseq l)) x ≠ 0)
    (hPα : Tendsto (fun l ↦ videnskiiCombo φ (cseq l) (αseq l)) atTop (𝓝 0))
    (hPβ : Tendsto (fun l ↦ videnskiiCombo φ (cseq l) (βseq l)) atTop (𝓝 0)) : α₀ = β₀ := by
  refine eq_of_le_of_not_lt
    (le_of_tendsto_of_tendsto hα hβ (Eventually.of_forall fun l ↦ (hord l).2.1.le)) fun hlt ↦
      (Ioo_infinite hlt) ((hφ.zeros_ncard_le hcLim_ne).1.subset fun y hy ↦
        ⟨⟨hα_ab.1.trans hy.1.le, hy.2.le.trans hβ_ab.2⟩, ?_⟩)
  have hy_ab : y ∈ Icc a b := ⟨hα_ab.1.trans hy.1.le, hy.2.le.trans hβ_ab.2⟩
  have hbd : ∀ᶠ l in atTop, |videnskiiCombo φ (cseq l) y| ≤
      max |videnskiiCombo φ (cseq l) (αseq l)| |videnskiiCombo φ (cseq l) (βseq l)| :=
    (((tendsto_order.mp hα).2 y hy.1).and ((tendsto_order.mp hβ).1 y hy.2)).mono fun l ⟨h1, h2⟩ ↦
      abs_le_max_of_deriv_ne_zero_on_Ioo (hord l).2.1.le ((videnskiiCombo_continuousOn hφ _).mono
        (Icc_subset_Icc (hord l).1 (hord l).2.2)) (hder l) y ⟨h1.le, h2.le⟩
  have hy0 := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbd (by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hPα).max
      (tendsto_zero_iff_norm_tendsto_zero.mp hPβ))
  exact tendsto_nhds_unique (tendsto_videnskiiCombo hφ hc_lim (fun _ ↦ hy_ab) hy_ab
    tendsto_const_nhds) (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hy0))

private theorem fixed_node_hit_collapse {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hir : i + r ≤ n)
    {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ : Fin (n + 1) → ℝ} {wLim : Fin (n + 1) → ℝ} {cLim : Fin (n + 1) → ℝ}
    (hcLim_ne : cLim ≠ 0) {zseq : ℕ → videnskiiDomain (by omega : 2 ≤ n) i r a b ξ₀}
    (hz_lim : Tendsto (fun l ↦ (zseq l).1) atTop (𝓝 wLim))
    {cHat : ℕ → Fin (n + 1) → ℝ} (hcHat_lim : Tendsto cHat atTop (𝓝 cLim))
    (hcHat_z : ∀ l (m : Fin n), videnskiiCombo φ (cHat l) ((zseq l).1 m.succ) = 0)
    (hno_crit : ∀ l {x : ℝ}, x ∈ Ioo a b →
      (∀ k : Fin (n - 1), x ≠ domainCrit (by omega : 2 ≤ n) a φ (zseq l).1 k) →
      deriv (videnskiiCombo φ (cHat l)) x ≠ 0)
    (hw_ab : ∀ m : Fin n, wLim m.succ ∈ Icc a b)
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (hdfix : d < i ∨ i + r ≤ d)
    (hjd_ab : ξ₀ ⟨d, by omega⟩ ∈ Icc a b)
    (hPξ : Tendsto (fun l ↦ videnskiiCombo φ (cHat l) (ξ₀ ⟨d, by omega⟩)) atTop (𝓝 0)) :
    wLim (Fin.succ ⟨d - 1, by omega⟩) = ξ₀ ⟨d, by omega⟩ ∨
      wLim (Fin.succ ⟨d, hdn⟩) = ξ₀ ⟨d, by omega⟩ := by
  let hn : 2 ≤ n := by omega
  let jd : Fin (n + 1) := ⟨d, by omega⟩; let kd : Fin (n - 1) := ⟨d - 1, by omega⟩
  have hiff : isFixedInteriorFin i r ⟨d, hdn⟩ :=
    isFixedInteriorFin_iff.mpr (hdfix.imp (fun h ↦ ⟨hd1, h⟩) id)
  have hcs : (⟨d, hdn⟩ : Fin n).castSucc = Fin.succ ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
  by_cases hev_ge : ∃ N : ℕ, ∀ l ≥ N, ξ₀ jd ≤ domainCrit hn a φ (zseq l).1 kd
  · left; obtain ⟨N, hN⟩ := hev_ge; let ψ' : ℕ → ℕ := fun l ↦ l + N
    have hψ' : StrictMono ψ' := fun _ _ hlt ↦ Nat.add_lt_add_right hlt N
    refine collapse_interval_of_deriv_ne_zero hφ hcLim_ne (hcHat_lim.comp hψ'.tendsto_atTop)
      (((continuous_apply _).continuousAt.tendsto.comp hz_lim).comp hψ'.tendsto_atTop)
      tendsto_const_nhds (hw_ab _) hjd_ab (fun l ↦ ⟨(succ_mem_Icc hφ.lt (zseq (ψ' l)).2 _).1,
        hcs ▸ ((mem_videnskiiDomain_iff.mp (zseq (ψ' l)).2).2.2.2.2 ⟨d, hdn⟩ hiff).1,
        hjd_ab.2⟩)
      (fun l x hx ↦ hno_crit (ψ' l) ⟨(succ_mem_Icc hφ.lt (zseq (ψ' l)).2 _).1.trans_lt hx.1,
        hx.2.trans_le hjd_ab.2⟩ fun k hk ↦ ?_)
      (Tendsto.congr (fun l ↦ (hcHat_z (ψ' l) ⟨d - 1, by omega⟩).symm) tendsto_const_nhds)
      (hPξ.comp hψ'.tendsto_atTop)
    have hcm := domainCrit_mem_Ioo hφ (zseq (ψ' l)).2 k
    obtain ⟨-, -, hm, -, hfix_all⟩ := mem_videnskiiDomain_iff.mp (zseq (ψ' l)).2
    have hfix := hfix_all ⟨d, hdn⟩ hiff
    rcases lt_trichotomy k kd with hlt_k | rfl | hgt_k
    · exact not_lt_of_ge (hcm.2.le.trans (hm.monotone
        (Fin.le_iff_val_le_val.mpr (by have := Fin.lt_def.mp hlt_k; simp; omega)))) (hk ▸ hx.1)
    · exact not_lt_of_ge (hN (l + N) (Nat.le_add_left N l)) (hk ▸ hx.2)
    · have hk_gt : d - 1 < (k : ℕ) := Fin.lt_def.mp hgt_k
      exact not_lt_of_ge (hfix.2.le.trans ((hm.monotone (Fin.le_iff_val_le_val.mpr
        (by simp; omega) : (⟨d, hdn⟩ : Fin n) ≤ ⟨(k : ℕ), by have := k.2; omega⟩)).trans
          hcm.1.le)) (hk ▸ hx.2)
  · right; have hfreq (N : ℕ) : ∃ l ≥ N, domainCrit hn a φ (zseq l).1 kd < ξ₀ jd := by
      by_contra! hge; exact hev_ge ⟨N, hge⟩
    let ψ' : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ pl ↦ (hfreq (pl + 1)).choose
    have hψ' : StrictMono ψ' := strictMono_nat_of_lt_succ fun k ↦ (hfreq (ψ' k + 1)).choose_spec.1
    have hψ'_lt (l : ℕ) : domainCrit hn a φ (zseq (ψ' l)).1 kd < ξ₀ jd := by
      cases l with | zero => exact (hfreq 0).choose_spec.2 | succ _ => exact (hfreq _).choose_spec.2
    symm; refine collapse_interval_of_deriv_ne_zero hφ hcLim_ne (hcHat_lim.comp hψ'.tendsto_atTop)
      tendsto_const_nhds (((continuous_apply _).continuousAt.tendsto.comp hz_lim).comp
        hψ'.tendsto_atTop) hjd_ab (hw_ab _) (fun l ↦ ⟨hjd_ab.1,
          ((mem_videnskiiDomain_iff.mp (zseq (ψ' l)).2).2.2.2.2 ⟨d, hdn⟩ hiff).2,
          (succ_mem_Icc hφ.lt (zseq (ψ' l)).2 _).2⟩)
      (fun l x hx ↦ hno_crit (ψ' l) ⟨hjd_ab.1.trans_lt hx.1,
        hx.2.trans_le (succ_mem_Icc hφ.lt (zseq (ψ' l)).2 _).2⟩ fun k hk ↦ ?_)
      (hPξ.comp hψ'.tendsto_atTop)
      (Tendsto.congr (fun l ↦ (hcHat_z (ψ' l) ⟨d, hdn⟩).symm) tendsto_const_nhds)
    have hcm := domainCrit_mem_Ioo hφ (zseq (ψ' l)).2 k
    obtain ⟨-, -, hm, -, hfix_all⟩ := mem_videnskiiDomain_iff.mp (zseq (ψ' l)).2
    have hfix := hfix_all ⟨d, hdn⟩ hiff
    rcases lt_trichotomy k kd with hlt_k | rfl | hgt_k
    · have hlt_d : (zseq (ψ' l)).1 (Fin.succ ⟨d - 1, by omega⟩) < ξ₀ jd := by
        simpa only [← hcs, ← show (⟨d, hdn⟩ : Fin n).castSucc = jd from Fin.ext (by simp [jd])]
          using hfix.1
      exact not_lt_of_ge ((hcm.2.le.trans (hm.monotone
        (Fin.le_iff_val_le_val.mpr (by have := Fin.lt_def.mp hlt_k; simp; omega) :
          (⟨(k : ℕ) + 1, by omega⟩ : Fin n) ≤ ⟨d - 1, by omega⟩))).trans hlt_d.le) (hk ▸ hx.1)
    · exact not_lt_of_ge (hψ'_lt l).le (hk ▸ hx.1)
    · have hk_gt : d - 1 < (k : ℕ) := Fin.lt_def.mp hgt_k
      exact not_lt_of_ge ((hm.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))).trans
        hcm.1.le) (hk ▸ hx.2)

/-- `videnskiiLogMap` is a proper map on `videnskiiDomain`. -/
theorem isProperMap_videnskiiLogMap {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hir : i + r ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hξ_mono : ∀ j k : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) →
      ((k : ℕ) < i ∨ i + r ≤ (k : ℕ)) → j < k → ξ₀ j < ξ₀ k) :
    IsProperMap (videnskiiLogMap (by omega : 2 ≤ n) i r a b φ ξ₀) := by
  classical
  let hn : 2 ≤ n := by omega
  let Ψ := videnskiiLogMap hn i r a b φ ξ₀
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_videnskiiLogMap hi hr hir hφ hξa hξb, fun K hK ↦ ?_⟩
  rw [isCompact_iff_isSeqCompact]; intro xseq hxseq
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_closedBall (0 : Fin (n + 1) → ℝ)
  let mMin : ℝ := Real.exp (-max R 0); let mMax : ℝ := Real.exp (max R 0)
  have hmMin_pos : 0 < mMin := Real.exp_pos _
  have hval_bd (l : ℕ) (j : Fin (n + 1)) : mMin ≤ (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ
      (comboCoeff a φ (xseq l).1) (domainNodes hn i r a φ ξ₀ (xseq l).1 j) ∧
      (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ (comboCoeff a φ (xseq l).1)
        (domainNodes hn i r a φ ξ₀ (xseq l).1 j) ≤ mMax := by
    have hnorm : |Ψ (xseq l) j| ≤ max R 0 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Ψ (xseq l)) j).trans
        ((by simpa [mem_closedBall, dist_zero_right] using hR_sub (hxseq l) :
          ‖Ψ (xseq l)‖ ≤ R).trans (le_max_left _ _))
    rw [← Real.exp_log ((domainNodes_spec hi hr hir hφ hξa hξb (xseq l).2).2.2.2.2 j)]
    exact ⟨Real.exp_monotone (abs_le.mp hnorm).1, Real.exp_monotone (abs_le.mp hnorm).2⟩
  have hx_bd (l : ℕ) : (xseq l).1 ∈ closedBall (0 : Fin (n + 1) → ℝ) (max mMax (max |a| |b|)) := by
    rw [mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (le_trans (Real.exp_pos _).le (le_max_left _ _))]
    intro p; rw [Real.norm_eq_abs]; cases p using Fin.cases with
    | zero =>
      have h0 := (hval_bd l 0).2
      rw [(domainNodes_spec hi hr hir hφ hξa hξb (xseq l).2).1, Fin.val_zero, pow_zero, one_mul,
        (comboCoeff_spec hφ (xseq l).2).1] at h0
      exact (abs_of_pos (mem_videnskiiDomain_iff.mp (xseq l).2).1 ▸ h0).trans (le_max_left _ _)
    | succ m =>
      have hm := succ_mem_Icc hφ.lt (xseq l).2 m
      exact (abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hm.1),
        hm.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩).trans (le_max_right _ _)
  obtain ⟨wLim, -, φ₁, hφ₁_mono, hw_lim⟩ := (isCompact_closedBall _ _).isSeqCompact hx_bd
  let yseq : ℕ → videnskiiDomain hn i r a b ξ₀ := fun l ↦ xseq (φ₁ l)
  have hy_lim : Tendsto (fun l ↦ (yseq l).1) atTop (𝓝 wLim) := hw_lim
  have hξ_ab_of {j : Fin (n + 1)} (hj : (j : ℕ) < i ∨ i + r ≤ (j : ℕ)) : ξ₀ j ∈ Icc a b := by
    refine ⟨hξa ▸ ?_, hξb ▸ ?_⟩
    · rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hlt; · rfl
      exact (hξ_mono 0 j (Or.inl hi) hj hlt).le
    · rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt; · rfl
      exact (hξ_mono j (Fin.last n) hj (Or.inr hir) hlt).le
  have hc_bdd : ∃ B : ℝ, ∀ l, comboCoeff a φ (yseq l).1 ∈ closedBall (0 : Fin (n + 1) → ℝ) B := by
    by_contra! hunb'
    have hunb (M : ℝ) : ∃ l : ℕ, M < ‖comboCoeff a φ (yseq l).1‖ :=
      let ⟨l, hl⟩ := hunb' M; ⟨l, not_le.mp fun hle ↦ hl (by simpa [dist_zero_right] using hle)⟩
    let C : ℕ → Fin (n + 1) → ℝ := fun l ↦ comboCoeff a φ (yseq l).1
    let idx : ℕ → ℕ := Nat.rec (hunb 1).choose fun k pk ↦
      (hunb (max ((k : ℝ) + 2) (1 + ∑ m ∈ Finset.range (pk + 1), ‖C m‖))).choose
    have hidx_gt (k : ℕ) : max ((k : ℝ) + 2) (1 + ∑ m ∈ Finset.range (idx k + 1), ‖C m‖) <
        ‖C (idx (k + 1))‖ :=
      (hunb (max ((k : ℝ) + 2) (1 + ∑ m ∈ Finset.range (idx k + 1), ‖C m‖))).choose_spec
    have hidx_ge (k : ℕ) : (k : ℝ) + 1 ≤ ‖C (idx k)‖ := by
      cases k with
      | zero =>
        have h0 := (hunb 1).choose_spec.le; change 1 ≤ ‖C (idx 0)‖ at h0; push_cast; linarith
      | succ k => push_cast; linarith
          [le_max_left ((k : ℝ) + 2) (1 + ∑ m ∈ Finset.range (idx k + 1), ‖C m‖), hidx_gt k]
    have hidx_pos (k : ℕ) : 1 ≤ ‖C (idx k)‖ := by linarith [Nat.cast_nonneg (α := ℝ) k, hidx_ge k]
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
      by_contra hle
      have hle_sum : ‖C (idx (k + 1))‖ ≤ ∑ m ∈ Finset.range (idx k + 1), ‖C m‖ :=
        Finset.single_le_sum (fun m _ ↦ norm_nonneg (C m))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
      linarith [le_max_right ((k : ℝ) + 2) (1 + ∑ m ∈ Finset.range (idx k + 1), ‖C m‖), hidx_gt k]
    let cHat : ℕ → Fin (n + 1) → ℝ := fun k ↦ ‖C (idx k)‖⁻¹ • C (idx k)
    have hcHat_mem (k : ℕ) : cHat k ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      have hpos : 0 < ‖C (idx k)‖ := zero_lt_one.trans_le (hidx_pos k)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨cLim, hcLim_sph, φ₂, hφ₂_mono, hcHat_lim⟩ :=
      (isCompact_sphere _ _).isSeqCompact hcHat_mem
    have hcLim_ne : cLim ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp hcLim_sph; rw [h0, norm_zero] at this; norm_num at this
    let zseq : ℕ → videnskiiDomain hn i r a b ξ₀ := fun l ↦ yseq (idx (φ₂ l))
    have hz_lim : Tendsto (fun l ↦ (zseq l).1) atTop (𝓝 wLim) :=
      hy_lim.comp (hidx_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop)
    have hw_ab (m : Fin n) : wLim m.succ ∈ Icc a b := isClosed_Icc.mem_of_tendsto
      ((continuous_apply m.succ).continuousAt.tendsto.comp hz_lim)
      (Eventually.of_forall fun l ↦ succ_mem_Icc hφ.lt (zseq l).2 m)
    have hw_mono : Monotone (fun m : Fin n ↦ wLim m.succ) := fun _ _ hm ↦
      le_of_tendsto_of_tendsto ((continuous_apply _).continuousAt.tendsto.comp hz_lim)
        ((continuous_apply _).continuousAt.tendsto.comp hz_lim)
        (Eventually.of_forall fun l ↦ (mem_videnskiiDomain_iff.mp (zseq l).2).2.2.1.monotone hm)
    have hcHat_z (l : ℕ) (m : Fin n) : videnskiiCombo φ (cHat (φ₂ l)) ((zseq l).1 m.succ) = 0 := by
      dsimp only [cHat, C, zseq]
      rw [videnskiiCombo_smul, (comboCoeff_spec hφ (yseq (idx (φ₂ l))).2).2.1 m, mul_zero]
    have hnd_zero (j : Fin (n + 1)) :
        Tendsto (fun l ↦ videnskiiCombo φ (cHat (φ₂ l)) (domainNodes hn i r a φ ξ₀ (zseq l).1 j))
          atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun l : ℕ ↦ mMax / ((φ₂ l : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := mMax)).div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ₂_mono.tendsto_atTop)
      refine squeeze_zero_norm (fun l ↦ ?_) hdiv0
      have hpos : 0 < ‖C (idx (φ₂ l))‖ := zero_lt_one.trans_le (hidx_pos (φ₂ l))
      have hbd := hval_bd (φ₁ (idx (φ₂ l))) j
      have habs : |videnskiiCombo φ (C (idx (φ₂ l)))
          (domainNodes hn i r a φ ξ₀ (zseq l).1 j)| ≤ mMax := by
        rw [← abs_neg_one_pow_mul (j : ℕ), abs_of_pos (hmMin_pos.trans_le hbd.1)]; exact hbd.2
      dsimp only [cHat]; rw [videnskiiCombo_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right habs hpos.le).trans (div_le_div_of_nonneg_left
        (Real.exp_pos _).le (by positivity : (0 : ℝ) < (φ₂ l : ℝ) + 1) (hidx_ge (φ₂ l)))
    have hno_crit (l : ℕ) {x : ℝ} (hx : x ∈ Ioo a b)
        (hne : ∀ k : Fin (n - 1), x ≠ domainCrit hn a φ (zseq l).1 k) :
        deriv (videnskiiCombo φ (cHat (φ₂ l))) x ≠ 0 := fun hder0 ↦ by
      have hpos : 0 < ‖C (idx (φ₂ l))‖ := zero_lt_one.trans_le (hidx_pos (φ₂ l))
      have hd := (videnskiiCombo_differentiableAt hφ (C (idx (φ₂ l))) hx).hasDerivAt.const_mul
        ‖C (idx (φ₂ l))‖⁻¹
      rw [show (fun u ↦ ‖C (idx (φ₂ l))‖⁻¹ * videnskiiCombo φ (C (idx (φ₂ l))) u) =
        videnskiiCombo φ (cHat (φ₂ l)) by ext u; dsimp [cHat]; rw [videnskiiCombo_smul]] at hd
      rw [hd.deriv] at hder0; obtain ⟨ha_l, hz_l, -⟩ := comboCoeff_spec hφ (zseq l).2
      have hzm := mem_videnskiiDomain_iff.mp (zseq l).2
      obtain ⟨k, hk_eq⟩ : x ∈ range (critPt hn φ (C (idx (φ₂ l))) fun m ↦ (zseq l).1 m.succ) :=
        (critPt_spec hn hφ (ha_l.symm ▸ hzm.1) hzm.2.1 hzm.2.2.1 hzm.2.2.2.1 hz_l).2.2 ▸
          ⟨hx, (mul_eq_zero.mp hder0).resolve_left (inv_ne_zero hpos.ne')⟩
      exact hne k (by rw [domainCrit_apply]; exact hk_eq.symm)
    have hfix_hit (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) (hdfix : d < i ∨ i + r ≤ d) :
        wLim (Fin.succ ⟨d - 1, by omega⟩) = ξ₀ ⟨d, by omega⟩ ∨
          wLim (Fin.succ ⟨d, hdn⟩) = ξ₀ ⟨d, by omega⟩ :=
      fixed_node_hit_collapse hi hr hir hφ hcLim_ne hz_lim hcHat_lim hcHat_z hno_crit hw_ab
        hd1 hdn hdfix (hξ_ab_of hdfix) (by
          have heq (l : ℕ) : domainNodes hn i r a φ ξ₀ (zseq l).1 ⟨d, by omega⟩ =
              ξ₀ ⟨d, by omega⟩ := by
            rw [domainNodes_apply]; split_ifs with hm; · exfalso; simp at hm; omega
            · rfl
          simpa [heq] using hnd_zero ⟨d, by omega⟩)
    have hw_first : wLim (⟨0, by omega⟩ : Fin n).succ = a := by
      symm; refine collapse_interval_of_deriv_ne_zero hφ hcLim_ne hcHat_lim tendsto_const_nhds
        ((continuous_apply _).continuousAt.tendsto.comp hz_lim) (left_mem_Icc.mpr hφ.lt.le)
        (hw_ab _) (fun l ↦ ⟨le_rfl, (mem_videnskiiDomain_iff.mp (zseq l).2).2.1,
          (succ_mem_Icc hφ.lt (zseq l).2 _).2⟩)
        (fun l x hx ↦ hno_crit l ⟨hx.1, hx.2.trans_le (succ_mem_Icc hφ.lt (zseq l).2 _).2⟩
          fun k hk ↦ not_lt_of_ge (((mem_videnskiiDomain_iff.mp (zseq l).2).2.2.1.monotone
            (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans
              (domainCrit_mem_Ioo hφ (zseq l).2 k).1.le) (hk ▸ hx.2))
        (by have heq (l : ℕ) : domainNodes hn i r a φ ξ₀ (zseq l).1 0 = a :=
              (domainNodes_spec hi hr hir hφ hξa hξb (zseq l).2).1
            simpa [heq] using hnd_zero 0)
        (Tendsto.congr (fun l ↦ (hcHat_z l ⟨0, by omega⟩).symm) tendsto_const_nhds)
    have hw_last : wLim (⟨n - 1, by omega⟩ : Fin n).succ = b := by
      refine collapse_interval_of_deriv_ne_zero hφ hcLim_ne hcHat_lim
        ((continuous_apply _).continuousAt.tendsto.comp hz_lim) tendsto_const_nhds
        (hw_ab _) (right_mem_Icc.mpr hφ.lt.le)
        (fun l ↦ ⟨(succ_mem_Icc hφ.lt (zseq l).2 _).1,
          (mem_videnskiiDomain_iff.mp (zseq l).2).2.2.2.1, le_rfl⟩)
        (fun l x hx ↦ hno_crit l ⟨(succ_mem_Icc hφ.lt (zseq l).2 _).1.trans_lt hx.1, hx.2⟩
          fun k hk ↦ not_lt_of_ge ((domainCrit_mem_Ioo hφ (zseq l).2 k).2.le.trans
            ((mem_videnskiiDomain_iff.mp (zseq l).2).2.2.1.monotone (Fin.le_iff_val_le_val.mpr
              (by simp only; have := k.2; omega)))) (hk ▸ hx.1))
        (Tendsto.congr (fun l ↦ (hcHat_z l ⟨n - 1, by omega⟩).symm) tendsto_const_nhds)
        (by have heq (l : ℕ) : domainNodes hn i r a φ ξ₀ (zseq l).1 (Fin.last n) = b :=
              (domainNodes_spec hi hr hir hφ hξa hξb (zseq l).2).2.1
            simpa [heq] using hnd_zero (Fin.last n))
    have hmov_eq (k : Fin (n - 1)) (hki : i ≤ (k : ℕ) + 1) (hkr : (k : ℕ) + 1 < i + r) :
        wLim (Fin.succ ⟨k, by omega⟩) = wLim (Fin.succ ⟨(k : ℕ) + 1, by omega⟩) := by
      let j : Fin (n + 1) := ⟨(k : ℕ) + 1, by omega⟩
      have hdom_eq (l : ℕ) :
          domainNodes hn i r a φ ξ₀ (zseq l).1 j = domainCrit hn a φ (zseq l).1 k := by
        rw [domainNodes_apply]; split_ifs with hm
        · exact congrArg (domainCrit hn a φ (zseq l).1) (Fin.ext (by simp [j]))
        · exfalso; simp [j] at hm; omega
      refine eq_of_le_of_not_lt (hw_mono (Fin.le_iff_val_le_val.mpr (by simp))) fun hlt ↦
        (Ioo_infinite hlt) ((hφ.zeros_ncard_le hcLim_ne).1.subset fun y hy ↦ ⟨⟨(hw_ab _).1.trans
          hy.1.le, hy.2.le.trans (hw_ab _).2⟩, ?_⟩)
      have hy_ab : y ∈ Icc a b := ⟨(hw_ab _).1.trans hy.1.le, hy.2.le.trans (hw_ab _).2⟩
      have hev : ∀ᶠ l in atTop, y ∈ Icc ((zseq l).1 (Fin.succ ⟨k, by omega⟩))
          ((zseq l).1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) :=
        (((tendsto_order.mp ((continuous_apply _).continuousAt.tendsto.comp hz_lim)).2 y hy.1).and
          ((tendsto_order.mp ((continuous_apply _).continuousAt.tendsto.comp hz_lim)).1 y
            hy.2)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
      have hbd_ev : ∀ᶠ l in atTop, |videnskiiCombo φ (cHat (φ₂ l)) y| ≤
          |videnskiiCombo φ (cHat (φ₂ l)) (domainNodes hn i r a φ ξ₀ (zseq l).1 j)| :=
        hev.mono fun l hl ↦ by
          have hpos : 0 < ‖C (idx (φ₂ l))‖ := zero_lt_one.trans_le (hidx_pos (φ₂ l))
          obtain ⟨ha_l, hz_l, -⟩ := comboCoeff_spec hφ (zseq l).2
          have hzm := mem_videnskiiDomain_iff.mp (zseq l).2
          have hmax := (critPt_strictMax_on_Icc hn hφ (ha_l.symm ▸ hzm.1) hzm.2.1
            hzm.2.2.1 hzm.2.2.2.1 hz_l k hl).1
          have hsign := (domainNodes_spec hi hr hir hφ hξa hξb (zseq l).2).2.2.2.2 j
          have hnonneg : 0 ≤ (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ (C (idx (φ₂ l))) y := by
            rcases eq_or_lt_of_le hl.1 with rfl | hgt; · rw [hz_l, mul_zero]
            rcases eq_or_lt_of_le hl.2 with rfl | hlt'; · rw [hz_l, mul_zero]
            have he1 := extZero_mk_succ a b (fun m ↦ (zseq l).1 m.succ) (show (k : ℕ) < n by omega)
            have he2 := extZero_mk_succ a b (fun m ↦ (zseq l).1 m.succ)
              (show (k : ℕ) + 1 < n by omega)
            exact ((sign_combo_pos_on_Ioo hn hφ (ha_l.symm ▸ hzm.1) hzm.2.1
              hzm.2.2.1 hzm.2.2.2.1 hz_l).1 j y
                (by simpa [j, he1, he2] using And.intro hgt hlt')).le
          have hy_abs : |videnskiiCombo φ (C (idx (φ₂ l))) y| =
              (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ (C (idx (φ₂ l))) y := by
            rw [← abs_of_nonneg hnonneg, abs_neg_one_pow_mul]
          have hm_abs : |videnskiiCombo φ (C (idx (φ₂ l)))
              (domainNodes hn i r a φ ξ₀ (zseq l).1 j)| = (-1 : ℝ) ^ ((k : ℕ) + 1) *
                videnskiiCombo φ (C (idx (φ₂ l))) (domainCrit hn a φ (zseq l).1 k) := by
            rw [← abs_neg_one_pow_mul (j : ℕ), abs_of_pos hsign, hdom_eq l]
          dsimp only [cHat]; rw [videnskiiCombo_smul, videnskiiCombo_smul, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hpos)]
          exact mul_le_mul_of_nonneg_left
            (by rw [hy_abs, hm_abs, domainCrit_apply]; exact hmax) (inv_nonneg.mpr hpos.le)
      exact tendsto_nhds_unique (tendsto_videnskiiCombo hφ hcHat_lim (fun _ ↦ hy_ab) hy_ab
        tendsto_const_nhds) (tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa using squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbd_ev
            (tendsto_zero_iff_norm_tendsto_zero.mp (hnd_zero j))))
    have hmov_all : ∀ (m : ℕ) (hm : i - 1 ≤ m) (hmn : m ≤ i + r - 1),
        wLim (Fin.succ ⟨m, by omega⟩) = wLim (Fin.succ ⟨i - 1, by omega⟩) := fun m ↦ by
      induction m with
      | zero => intro hm _; exact congrArg (fun u : Fin n ↦ wLim u.succ) (Fin.ext (by simp; omega))
      | succ m ih =>
        intro hm hmn; rcases eq_or_lt_of_le hm with heq_m | _
        · exact congrArg (fun u : Fin n ↦ wLim u.succ) (Fin.ext (by simp [heq_m]))
        · exact (hmov_eq ⟨m, by omega⟩ (by simp; omega) (by simp; omega)).symm.trans
            (ih (by omega) (by omega))
    have hleft_eq : ∀ (d : ℕ) (hd : d < i), wLim (Fin.succ ⟨d, by omega⟩) = ξ₀ ⟨d, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hξa]; exact hw_first
      | succ d ih =>
        intro hd; rcases hfix_hit (d + 1) (by omega) (by omega) (Or.inl hd) with hp | hc
        · exact absurd ((ih (by omega)).symm.trans hp) (hξ_mono ⟨d, by omega⟩ ⟨d + 1, by omega⟩
            (Or.inl (by simp; omega)) (Or.inl (by simp; omega)) (Fin.mk_lt_mk.mpr (by omega))).ne
        · exact hc
    have hright_eq : ∀ (t : ℕ) (ht : t ≤ n - (i + r)),
        wLim (Fin.succ ⟨n - 1 - t, by omega⟩) = ξ₀ ⟨n - t, by omega⟩ := by
      intro t; induction t with
      | zero =>
        intro _; simp only [Nat.sub_zero]
        rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hξb]; exact hw_last
      | succ t ih =>
        intro ht; rcases hfix_hit (n - t - 1) (by omega) (by omega) (Or.inr (by omega)) with
          hp | hc
        · rw [show (⟨n - 1 - (t + 1), by omega⟩ : Fin n) = ⟨n - t - 1 - 1, by omega⟩ from
            Fin.ext (by simp; omega), show (⟨n - (t + 1), by omega⟩ : Fin (n + 1)) =
            ⟨n - t - 1, by omega⟩ from Fin.ext (by simp; omega)]; exact hp
        · have hidx_eq : (⟨n - t - 1, by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx_eq] at hc; exact absurd (hc.symm.trans (ih (by omega))) (hξ_mono ⟨n - t - 1,
            by omega⟩ ⟨n - t, by omega⟩ (Or.inr (by simp; omega)) (Or.inr (by simp; omega))
            (Fin.mk_lt_mk.mpr (by omega))).ne
    have hlt_piv := hξ_mono ⟨i - 1, by omega⟩ ⟨i + r, by omega⟩ (Or.inl (by simp; omega))
      (Or.inr (by simp)) (Fin.mk_lt_mk.mpr (by omega))
    have hrp : wLim (Fin.succ ⟨i + r - 1, by omega⟩) = ξ₀ ⟨i + r, by omega⟩ := by
      rw [show (⟨i + r - 1, by omega⟩ : Fin n) = ⟨n - 1 - (n - (i + r)), by omega⟩ from
        Fin.ext (by simp; omega), show (⟨i + r, by omega⟩ : Fin (n + 1)) =
        ⟨n - (n - (i + r)), by omega⟩ from Fin.ext (by simp; omega)]
      exact hright_eq (n - (i + r)) le_rfl
    exact hlt_piv.ne ((hleft_eq (i - 1) (by omega)).symm.trans
      ((hmov_all (i + r - 1) (by omega) le_rfl).symm.trans hrp))
  obtain ⟨B, hy_cb⟩ := hc_bdd
  obtain ⟨cLim, -, φ₂, hφ₂_mono, hc_lim⟩ := (isCompact_closedBall _ _).isSeqCompact hy_cb
  let uSeq : ℕ → videnskiiDomain hn i r a b ξ₀ := fun l ↦ yseq (φ₂ l)
  have hu_lim : Tendsto (fun l ↦ (uSeq l).1) atTop (𝓝 wLim) := hy_lim.comp hφ₂_mono.tendsto_atTop
  have hw_ab (m : Fin n) : wLim m.succ ∈ Icc a b := isClosed_Icc.mem_of_tendsto
    ((continuous_apply m.succ).continuousAt.tendsto.comp hu_lim)
    (Eventually.of_forall fun l ↦ succ_mem_Icc hφ.lt (uSeq l).2 m)
  have hw_zero (m : Fin n) : videnskiiCombo φ cLim (wLim m.succ) = 0 := tendsto_nhds_unique
    (tendsto_videnskiiCombo hφ hc_lim (fun l ↦ succ_mem_Icc hφ.lt (uSeq l).2 m) (hw_ab m)
      ((continuous_apply m.succ).continuousAt.tendsto.comp hu_lim))
    (Tendsto.congr (fun l ↦ ((comboCoeff_spec hφ (uSeq l).2).2.1 m).symm) tendsto_const_nhds)
  have hnd_ge (j : Fin (n + 1)) (p₀ : ℝ) (hp₀ : p₀ ∈ Icc a b)
      (hp_lim : Tendsto (fun l ↦ domainNodes hn i r a φ ξ₀ (uSeq l).1 j) atTop (𝓝 p₀)) :
      mMin ≤ (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ cLim p₀ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_videnskiiCombo hφ hc_lim (fun l ↦ domainNodes_mem_Icc hi hr hir hφ hξa hξb
        (uSeq l).2 j) hp₀ hp_lim).const_mul _) (Eventually.of_forall fun l ↦ (hval_bd _ j).1)
  have hPa_ge : mMin ≤ videnskiiCombo φ cLim a := by
    simpa using hnd_ge 0 a (left_mem_Icc.mpr hφ.lt.le) (Tendsto.congr (fun l ↦
      ((domainNodes_spec hi hr hir hφ hξa hξb (uSeq l).2).1).symm) tendsto_const_nhds)
  have hPb_ge : mMin ≤ (-1 : ℝ) ^ n * videnskiiCombo φ cLim b := by
    simpa [Fin.last] using hnd_ge (Fin.last n) b (right_mem_Icc.mpr hφ.lt.le)
      (Tendsto.congr (fun l ↦ ((domainNodes_spec hi hr hir hφ hξa hξb (uSeq l).2).2.1).symm)
        tendsto_const_nhds)
  have hw_in_dom : wLim ∈ videnskiiDomain hn i r a b ξ₀ := by
    have hw0 : 0 < wLim 0 := hmMin_pos.trans_le ((tendsto_nhds_unique
      (tendsto_videnskiiCombo hφ hc_lim (fun _ ↦ left_mem_Icc.mpr hφ.lt.le)
        (left_mem_Icc.mpr hφ.lt.le) tendsto_const_nhds)
      (Tendsto.congr (fun l ↦ ((comboCoeff_spec hφ (uSeq l).2).1).symm)
        ((continuous_apply 0).continuousAt.tendsto.comp hu_lim))) ▸ hPa_ge)
    have hw_gt_a : a < wLim (⟨0, by omega⟩ : Fin n).succ :=
      lt_of_le_of_ne (hw_ab _).1 fun heq ↦ (hmMin_pos.trans_le hPa_ge).ne' (heq.symm ▸ hw_zero _)
    have hw_lt_b : wLim (⟨n - 1, by omega⟩ : Fin n).succ < b := lt_of_le_of_ne (hw_ab _).2 fun heq ↦
      (hmMin_pos.trans_le hPb_ge).ne' (by rw [← heq, hw_zero, mul_zero])
    have hw_mono : Monotone (fun m : Fin n ↦ wLim m.succ) := fun m₁ m₂ hm ↦
      le_of_tendsto_of_tendsto ((continuous_apply _).continuousAt.tendsto.comp hu_lim)
        ((continuous_apply _).continuousAt.tendsto.comp hu_lim)
        (Eventually.of_forall fun l ↦
          (mem_videnskiiDomain_iff.mp (uSeq l).2).2.2.1.monotone hm)
    have hstep (k : ℕ) (hk : k + 1 < n) :
        wLim (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ < wLim (⟨k + 1, hk⟩ : Fin n).succ := by
      let m₁ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩; let m₂ : Fin n := ⟨k + 1, hk⟩
      have hle : wLim m₁.succ ≤ wLim m₂.succ := hw_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))
      refine lt_of_le_of_ne hle fun heq ↦ ?_; let j1 : Fin (n + 1) := ⟨k + 1, by omega⟩
      have hnd_sand (l : ℕ) : (uSeq l).1 m₁.succ < domainNodes hn i r a φ ξ₀ (uSeq l).1 j1 ∧
          domainNodes hn i r a φ ξ₀ (uSeq l).1 j1 < (uSeq l).1 m₂.succ :=
        have hin := (domainNodes_spec hi hr hir hφ hξa hξb (uSeq l).2).2.2.1
        ⟨(hin m₁).2, (hin m₂).1⟩
      have hge := hnd_ge j1 (wLim m₁.succ) (hw_ab _)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le
          ((continuous_apply _).continuousAt.tendsto.comp hu_lim)
          (heq ▸ ((continuous_apply _).continuousAt.tendsto.comp hu_lim))
          (fun l ↦ (hnd_sand l).1.le) (fun l ↦ (hnd_sand l).2.le))
      rw [hw_zero, mul_zero] at hge; exact hmMin_pos.not_ge hge
    have hw_strict : StrictMono (fun m : Fin n ↦ wLim m.succ) := fun m₁ m₂ hm ↦
      (hstep m₁ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hm)) m₂.2)).trans_le
        (hw_mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hm))))
    refine mem_videnskiiDomain_iff.mpr ⟨hw0, hw_gt_a, hw_strict, hw_lt_b, fun j hj ↦ ?_⟩
    have hjf := isFixedInteriorFin_iff.mp hj
    have hj_pos : 1 ≤ (j : ℕ) := by rcases hjf with ⟨h, -⟩ | h <;> omega
    let jj : Fin (n + 1) := j.castSucc
    have hjj_fix : (jj : ℕ) < i ∨ i + r ≤ (jj : ℕ) := by
      simp only [jj, Fin.val_castSucc]; rcases hjf with ⟨-, h⟩ | h <;> omega
    have hdom_jj (l : ℕ) : domainNodes hn i r a φ ξ₀ (uSeq l).1 jj = ξ₀ jj := by
      rw [domainNodes_apply]; split_ifs with hm
      · exfalso; rcases hjj_fix with hlt | hge <;> omega
      · rfl
    have hPξ_ne : videnskiiCombo φ cLim (ξ₀ jj) ≠ 0 := fun h0 ↦ by
      have hge := hnd_ge jj (ξ₀ jj) (hξ_ab_of hjj_fix)
        (Tendsto.congr (fun l ↦ (hdom_jj l).symm) tendsto_const_nhds)
      rw [h0, mul_zero] at hge; exact hmMin_pos.not_ge hge
    have hcs_eq : j.castSucc = Fin.succ ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext (by simp; omega)
    have hle1 : wLim j.castSucc ≤ ξ₀ j.castSucc := le_of_tendsto_of_tendsto
      ((continuous_apply _).continuousAt.tendsto.comp hu_lim) tendsto_const_nhds
      (Eventually.of_forall fun l ↦ ((mem_videnskiiDomain_iff.mp (uSeq l).2).2.2.2.2 j hj).1.le)
    have hle2 : ξ₀ j.castSucc ≤ wLim j.succ := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_apply _).continuousAt.tendsto.comp hu_lim)
      (Eventually.of_forall fun l ↦ ((mem_videnskiiDomain_iff.mp (uSeq l).2).2.2.2.2 j hj).2.le)
    have hjj_cs : jj = j.castSucc := rfl
    exact ⟨lt_of_le_of_ne hle1 fun heq ↦ hPξ_ne (by rw [hjj_cs, ← heq, hcs_eq, hw_zero]),
      lt_of_le_of_ne hle2 fun heq ↦ hPξ_ne (by rw [hjj_cs, heq, hw_zero])⟩
  let xLim : videnskiiDomain hn i r a b ξ₀ := ⟨wLim, hw_in_dom⟩
  have hxLim_tend : Tendsto uSeq atTop (𝓝 xLim) := tendsto_subtype_rng.mpr hu_lim
  refine ⟨xLim, hK.isClosed.mem_of_tendsto ((continuous_videnskiiLogMap hi hr hir hφ hξa
    hξb).continuousAt.tendsto.comp hxLim_tend) (Eventually.of_forall fun l ↦ hxseq (φ₁ (φ₂ l))),
    φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, hxLim_tend⟩

/-- `videnskiiLogMap` is bijective from `videnskiiDomain` onto `Fin (n + 1) → ℝ`. -/
theorem bijective_videnskiiLogMap {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hir : i + r ≤ n)
    {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hξ_mono : ∀ j k : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) →
      ((k : ℕ) < i ∨ i + r ≤ (k : ℕ)) → j < k → ξ₀ j < ξ₀ k) :
    Bijective (videnskiiLogMap (by omega : 2 ≤ n) i r a b φ ξ₀) :=
  have : ContractibleSpace (videnskiiDomain (by omega : 2 ≤ n) i r a b ξ₀) :=
    (videnskiiDomain_convex _ i r a b ξ₀).contractibleSpace
      (videnskiiDomain_nonempty hi hr hir hξa hξb hξ_mono)
  (isLocalHomeomorph_videnskiiLogMap hi hr hir hφ hξa hξb).bijective_of_isProperMap
    (isProperMap_videnskiiLogMap hi hr hir hφ hξa hξb hξ_mono)

/-- **Videnskii's Moving-Node Interpolation Theorem** (`arXiv:2112.11029v3`, Section 9,
`thm:vid`, sharp repaired statement): for `1 ≤ i`, `1 ≤ r`, `i + r ≤ n`, a `C¹`
Videnskii–Chebyshev system `φ` on `[a, b]`, `v > 0`, and strictly increasing outer fixed nodes
`a = ξ₀ 0 < ... < ξ₀ (i - 1) < ξ₀ (i + r) < ... < ξ₀ n = b`, there exists a unique pair `(ξ, c)`
agreeing with `ξ₀` on the fixed indices, strictly increasing, interpolating
`videnskiiCombo φ c (ξ j) = (-1) ^ j * v j`, and satisfying `deriv (videnskiiCombo φ c) (ξ k) = 0`
at every moving node `i ≤ k < i + r`. -/
theorem videnskii_moving_node_interpolation {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hir : i + r ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {v : Fin (n + 1) → ℝ} (hv : ∀ j : Fin (n + 1), 0 < v j)
    {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hξ_mono : ∀ j k : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) →
      ((k : ℕ) < i ∨ i + r ≤ (k : ℕ)) → j < k → ξ₀ j < ξ₀ k) :
    ∃! p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      (∀ j : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) → p.1 j = ξ₀ j) ∧ StrictMono p.1 ∧
        (∀ j : Fin (n + 1), videnskiiCombo φ p.2 (p.1 j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
        (∀ k : Fin (n + 1), i ≤ (k : ℕ) → (k : ℕ) < i + r →
          deriv (videnskiiCombo φ p.2) (p.1 k) = 0) := by
  let hn : 2 ≤ n := by omega
  have hbij := bijective_videnskiiLogMap hi hr hir hφ hξa hξb hξ_mono
  obtain ⟨x₀, hx₀_eq⟩ := hbij.2 (fun j ↦ Real.log (v j))
  let ξ_sol := domainNodes hn i r a φ ξ₀ x₀.1; let c_sol := comboCoeff a φ x₀.1
  have hsp₀ := domainNodes_spec hi hr hir hφ hξa hξb x₀.2; have hc₀ := comboCoeff_spec hφ x₀.2
  have hx₀m := mem_videnskiiDomain_iff.mp x₀.2
  have hcr₀ := critPt_spec hn hφ (hc₀.1.symm ▸ hx₀m.1) hx₀m.2.1 hx₀m.2.2.1 hx₀m.2.2.2.1 hc₀.2.1
  refine ⟨(ξ_sol, c_sol), ⟨fun j hj ↦ ?_, hsp₀.2.2.2.1, fun j ↦ ?_, fun k hki hkr ↦ ?_⟩, ?_⟩
  · dsimp only [ξ_sol]; rw [domainNodes_apply]; split_ifs; exacts [by omega, rfl]
  · dsimp only
    rw [← neg_one_pow_mul_self (j : ℕ) (videnskiiCombo φ c_sol (ξ_sol j)),
      Real.log_injOn_pos (hsp₀.2.2.2.2 j) (hv j) (congrFun hx₀_eq j)]
  · dsimp only [ξ_sol]
    have hm : 1 ≤ (k : ℕ) ∧ (k : ℕ) < n ∧ i ≤ (k : ℕ) ∧ (k : ℕ) < i + r := by omega
    rw [domainNodes_apply, dite_eq_left hm, domainCrit_apply]
    exact (hcr₀.1 ⟨(k : ℕ) - 1, by omega⟩).2
  · rintro ⟨ξ, c⟩ ⟨hξ_fix, hξ_strict, hval, hder⟩
    dsimp only at hξ_fix hξ_strict hval hder
    have hξ0 : ξ 0 = a := (hξ_fix 0 (Or.inl hi)).trans hξa
    have hξn : ξ (Fin.last n) = b := (hξ_fix (Fin.last n) (Or.inr hir)).trans hξb
    have hξ_ab (j : Fin (n + 1)) : ξ j ∈ Icc a b :=
      ⟨hξ0 ▸ hξ_strict.monotone (Fin.zero_le j), hξn ▸ hξ_strict.monotone (Fin.le_last j)⟩
    have hz_ex (m : Fin n) : ∃ z ∈ Ioo (ξ m.castSucc) (ξ m.succ), videnskiiCombo φ c z = 0 := by
      have hlt := hξ_strict m.castSucc_lt_succ
      have hs1 : 0 < (-1 : ℝ) ^ (m : ℕ) * videnskiiCombo φ c (ξ m.castSucc) := by
        rw [← Fin.val_castSucc m, hval m.castSucc, neg_one_pow_mul_self]; exact hv m.castSucc
      have hs2 : (-1 : ℝ) ^ (m : ℕ) * videnskiiCombo φ c (ξ m.succ) < 0 := by
        rw [hval m.succ, Fin.val_succ, pow_succ, ← mul_assoc]
        nlinarith [hv m.succ, show (-1 : ℝ) ^ (m : ℕ) * (-1 : ℝ) ^ (m : ℕ) = 1 by
          rw [← mul_pow]; norm_num]
      obtain ⟨z, hz_in, hz0⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr hlt.le)
        (left_mem_Icc.mpr hlt.le) (continuousOn_const.mul ((videnskiiCombo_continuousOn hφ c).mono
          (Icc_subset_Icc (hξ_ab _).1 (hξ_ab _).2))) continuousOn_const hs2.le hs1.le
      exact ⟨z, ⟨lt_of_le_of_ne hz_in.1 fun e ↦ hs1.ne' (e ▸ hz0),
        lt_of_le_of_ne hz_in.2 fun e ↦ hs2.ne (e ▸ hz0)⟩,
        (mul_eq_zero.mp hz0).resolve_left (pow_ne_zero _ (by norm_num))⟩
    let w : Fin (n + 1) → ℝ := Fin.cases (v 0) fun m ↦ (hz_ex m).choose
    have hw_spec (m : Fin n) : w m.succ ∈ Ioo (ξ m.castSucc) (ξ m.succ) ∧
        videnskiiCombo φ c (w m.succ) = 0 := by simpa [w] using (hz_ex m).choose_spec
    have hw_mono : StrictMono (fun m : Fin n ↦ w m.succ) := fun m₁ m₂ hm ↦
      ((hw_spec m₁).1.2.trans_le
        (hξ_strict.monotone (Fin.succ_le_castSucc_iff.mpr hm))).trans (hw_spec m₂).1.1
    have hw_dom : w ∈ videnskiiDomain hn i r a b ξ₀ := by
      refine mem_videnskiiDomain_iff.mpr ⟨hv 0, hξ0 ▸ (hw_spec ⟨0, by omega⟩).1.1, hw_mono, ?_,
        fun j hj ↦ ?_⟩
      · exact hξn ▸ (show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
          Fin.ext (by simp [Fin.last]; omega)) ▸ (hw_spec ⟨n - 1, by omega⟩).1.2
      · have hjf := isFixedInteriorFin_iff.mp hj
        have hj_pos : 1 ≤ (j : ℕ) := by rcases hjf with ⟨h, -⟩ | h <;> omega
        have hξ_eq := hξ_fix j.castSucc (by
          simp only [Fin.val_castSucc]; rcases hjf with ⟨-, h⟩ | h <;> omega)
        have hprev : j.castSucc = (⟨(j : ℕ) - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
        refine ⟨?_, hξ_eq ▸ (hw_spec j).1.1⟩
        rw [← hξ_eq]; nth_rw 1 [hprev]; rw [hprev]; exact (hw_spec ⟨(j : ℕ) - 1, by omega⟩).1.2
    have hPa : videnskiiCombo φ c a = w 0 := by simpa [w, hξ0] using hval 0
    have hc_eq : c = comboCoeff a φ w := sub_eq_zero.mp (eq_zero_of_videnskiiCombo_eq_zero_at_nodes
      hφ (zeroNodes_strictMono hw_dom).injective (zeroNodes_mem_Icc hφ.lt hw_dom) fun p ↦ by
        rw [videnskiiCombo_sub]; cases p using Fin.cases with
        | zero =>
          simp only [zeroNodes_apply, Fin.cases_zero, hPa, (comboCoeff_spec hφ hw_dom).1, sub_self]
        | succ m =>
          simp only [zeroNodes_apply, Fin.cases_succ, (hw_spec m).2,
            (comboCoeff_spec hφ hw_dom).2.1 m, sub_self])
    have hwm := mem_videnskiiDomain_iff.mp hw_dom
    have hcr_w :=
      critPt_spec hn hφ (hPa ▸ hv 0) hwm.2.1 hw_mono hwm.2.2.2.1 fun m ↦ (hw_spec m).2
    have hξ_eq_dom : ξ = domainNodes hn i r a φ ξ₀ w := by
      ext j; rw [domainNodes_apply]; split_ifs with hm
      · have hξj_oo : ξ j ∈ Ioo a b := ⟨hξ0 ▸ hξ_strict (Fin.pos_iff_ne_zero.mpr (Fin.ext_iff.ne.mpr
          (by simp only [Fin.val_zero]; omega))), hξn ▸ hξ_strict (Fin.lt_def.mpr
            (by simp [Fin.last]; omega))⟩
        obtain ⟨k', hk'_eq⟩ : ξ j ∈ range (critPt hn φ c fun m ↦ w m.succ) :=
          hcr_w.2.2 ▸ ⟨hξj_oo, hder j hm.2.2.1 hm.2.2.2⟩
        have h_in_w : ξ j ∈ Ioo (w (Fin.succ ⟨(j : ℕ) - 1, by omega⟩)) (w (Fin.succ ⟨j, hm.2.1⟩)) :=
          ⟨by convert (hw_spec ⟨(j : ℕ) - 1, by omega⟩).1.2 using 2; ext; simp; omega,
            (hw_spec ⟨j, hm.2.1⟩).1.1⟩
        have hk'_in := (hcr_w.1 k').1; rw [hk'_eq] at hk'_in
        have hk'_idx : k' = ⟨(j : ℕ) - 1, by omega⟩ := by
          rcases lt_trichotomy k' ⟨(j : ℕ) - 1, by omega⟩ with hlt | heq | hgt
          · have hlt' : (k' : ℕ) < (j : ℕ) - 1 := Fin.lt_def.mp hlt
            exact absurd (h_in_w.1.trans hk'_in.2) (not_lt_of_ge (hw_mono.monotone
              (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt'))))
          · exact heq
          · have hgt' : (j : ℕ) - 1 < (k' : ℕ) := Fin.lt_def.mp hgt
            exact absurd (hk'_in.1.trans h_in_w.2) (not_lt_of_ge (hw_mono.monotone
              (Fin.le_iff_val_le_val.mpr (by simp; omega) :
                (⟨j, hm.2.1⟩ : Fin n) ≤ ⟨k', by have := k'.2; omega⟩)))
        rw [domainCrit_apply, ← hc_eq, ← hk'_idx, hk'_eq]
      · exact hξ_fix j (by omega)
    have hlog_w : videnskiiLogMap hn i r a b φ ξ₀ ⟨w, hw_dom⟩ = fun j ↦ Real.log (v j) := by
      ext j; simp only [videnskiiLogMap_apply, ← hc_eq, ← hξ_eq_dom, hval j, neg_one_pow_mul_self]
    have hw_eq : w = x₀.1 := congrArg Subtype.val (hbij.1 (hlog_w.trans hx₀_eq.symm))
    exact Prod.ext (by rw [hξ_eq_dom, hw_eq]) (by rw [hc_eq, hw_eq])

/-- **Videnskii's Moving-Node Theorem (All Interior Nodes Moving)** (`arXiv:2112.11029v3`,
Section 9, `thm:vid` specialization `i = 1, r = n - 1` with repaired range `1 ≤ k ≤ n - 1`). -/
theorem videnskii_moving_node_all_interior {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {v : Fin (n + 1) → ℝ} (hv : ∀ j : Fin (n + 1), 0 < v j) :
    ∃! p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      p.1 0 = a ∧ p.1 (Fin.last n) = b ∧ StrictMono p.1 ∧
        (∀ j : Fin (n + 1), videnskiiCombo φ p.2 (p.1 j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
        (∀ k : Fin (n + 1), 1 ≤ (k : ℕ) → (k : ℕ) ≤ n - 1 →
          deriv (videnskiiCombo φ p.2) (p.1 k) = 0) := by
  let ξ₀ : Fin (n + 1) → ℝ := fun j ↦ if (j : ℕ) = 0 then a else b
  obtain ⟨p, hp, hp_uniq⟩ := videnskii_moving_node_interpolation (i := 1) (r := n - 1) le_rfl
    (by omega) (by omega) hφ hv (ξ₀ := ξ₀) (by simp [ξ₀]) (by simp [ξ₀, Fin.last]; omega)
    fun j k hj _ hlt ↦ by
      have hj0 : (j : ℕ) = 0 := by
        have hlt' := Fin.lt_def.mp hlt; have := k.2; rcases hj with h | h <;> omega
      have hk_pos : (k : ℕ) ≠ 0 := by have := Fin.lt_def.mp hlt; omega
      dsimp only [ξ₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos]
      exact hφ.lt
  refine ⟨p, ⟨by simpa [ξ₀] using hp.1 0 (Or.inl zero_lt_one), ?_, hp.2.1, hp.2.2.1,
    fun k hk1 hkn ↦ hp.2.2.2 k hk1 (by omega)⟩, ?_⟩
  · simpa [ξ₀, Fin.last, show n ≠ 0 by omega] using
      hp.1 (Fin.last n) (Or.inr (by simp [Fin.last]; omega))
  · rintro q ⟨hq0, hqn, hq_mono, hq_val, hq_der⟩
    refine hp_uniq q ⟨fun j hj ↦ ?_, hq_mono, hq_val, fun k hk1 hkr ↦ hq_der k hk1 (by omega)⟩
    rcases hj with hj0 | hjn
    · rw [show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]; simpa [ξ₀] using hq0
    · rw [show j = Fin.last n from Fin.ext (by simp [Fin.last]; have := j.2; omega)]
      simpa [ξ₀, Fin.last, show n ≠ 0 by omega] using hqn

/-- **Concrete Algebraic Polynomial Moving-Node Interpolation** on `1, x, ..., x ^ n`. -/
theorem videnskii_moving_node_monomials {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hir : i + r ≤ n) {a b : ℝ} (hab : a < b) {v : Fin (n + 1) → ℝ}
    (hv : ∀ j : Fin (n + 1), 0 < v j) {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a)
    (hξb : ξ₀ (Fin.last n) = b)
    (hξ_mono : ∀ j k : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) →
      ((k : ℕ) < i ∨ i + r ≤ (k : ℕ)) → j < k → ξ₀ j < ξ₀ k) :
    ∃! p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      (∀ j : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) → p.1 j = ξ₀ j) ∧ StrictMono p.1 ∧
        (∀ j : Fin (n + 1),
          videnskiiCombo (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) p.2 (p.1 j) =
            (-1 : ℝ) ^ (j : ℕ) * v j) ∧
        (∀ k : Fin (n + 1), i ≤ (k : ℕ) → (k : ℕ) < i + r →
          deriv (videnskiiCombo (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) p.2) (p.1 k) =
            0) :=
  videnskii_moving_node_interpolation hi hr hir (isVidenskiiChebyshevSystem_monomials n hab) hv
    hξa hξb hξ_mono

end Papers.arxiv_2112_11029
