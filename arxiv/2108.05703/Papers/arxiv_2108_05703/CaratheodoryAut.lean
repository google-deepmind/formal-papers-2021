module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukund Madhav Mishra, Rachna Aggarwal,
   "Group of isometries of the Hilbert ball equipped with the Caratheodory metric",
   arXiv:2108.05703, https://arxiv.org/abs/2108.05703. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Carathéodory–Poincaré Metric and Automorphism Group of the Complex Hilbert Ball

This module formalizes the Carathéodory–Poincaré metric $C_D$ and the biholomorphic automorphism
group $\mathrm{Aut}(B)$ of the open unit ball $B$ of a complex inner product or Hilbert space $H$,
following Section 2 (lines 49–57) of Mukund Madhav Mishra and Rachna Aggarwal,
*"Group of isometries of Hilbert ball equipped with the Carathéodory metric"*, `arXiv:2108.05703v2`
(building on T. Franzoni and E. Vesentini, *Holomorphic maps and invariant distances*, 1980).

Note on inner-product conventions: `arXiv:2108.05703v2` writes $\langle x, y \rangle$ linear in the
first argument $x$ and conjugate-linear in the second argument $y$, whereas Mathlib's
`inner ℂ u v` (`⟪u, v⟫_ℂ`) is conjugate-linear in `u` and linear in `v`. Accordingly, the source
pairing $\langle x, x_0 \rangle$ is represented by `inner ℂ x₀ x`.

## Main declarations

* `Papers.arxiv_2108_05703.poincareCaratheodoryDist`: the Carathéodory–Poincaré pseudo-distance
  $C_D(x, y) = \sup_{f \in \mathrm{Hol}(D, \Delta)} \rho(f(x), f(y))$, related to
  `Complex.caratheodoryDistOn` via `Real.artanh`, coinciding with `TauCeti.hyperbolicDist` on the
  unit disc, satisfying holomorphic contraction, metric axioms on `Metric.ball (0 : H) 1` with
  closed form `Real.artanh ‖Complex.unitBallMobius x y‖`, and radial contraction
  `C_B(r • x, r • y) ≤ r * C_B(x, y)` for `0 ≤ r < 1`.
* `Papers.arxiv_2108_05703.CaratheodoryBall`: type wrapper equipping
  `{x : H // x ∈ Metric.ball 0 1}` with the `MetricSpace` structure of
  `poincareCaratheodoryDist`, together with topological equivalence to the norm subspace topology,
  norm subballs `{‖x‖ ≤ r}` (`0 ≤ r < 1`), and `CompleteSpace` when `[CompleteSpace H]`.
* `Papers.arxiv_2108_05703.HilbertBallAut`: the group $\mathrm{Aut}(B)$ of biholomorphic
  automorphisms of `Metric.ball (0 : H) 1`, acting by Carathéodory–Poincaré isometries and
  transitively on $B$.
* `Papers.arxiv_2108_05703.hilbertBallLinOp`, `Papers.arxiv_2108_05703.hilbertBallMoebius`,
  `Papers.arxiv_2108_05703.hilbertBallMoebiusDomain`,
  `Papers.arxiv_2108_05703.hilbertBallMoebiusAut`,
  `Papers.arxiv_2108_05703.hilbertBallUnitaryAut`: the operators $T_{x_0}$, Möbius maps
  $f_{x_0} = -\Phi_{x_0}$ on $B_{x_0} = \{x : \|x\| \|x_0\| < 1\}$, and induced automorphisms of
  $B$.
* `Papers.arxiv_2108_05703.HilbertBallAut.exists_unitary_mul_moebius`: Franzoni–Vesentini
  factorization expressing every $F \in \mathrm{Aut}(B)$ on a complex Hilbert space as
  $U \circ f_{x_0}$ for a unitary operator $U$ and $x_0 \in B$.

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`, Section 2, lines 49–57):
* Lines 52–54 ($C_D$, coincidence with $\rho$ on $\Delta$, holomorphic contraction, metric and
  completeness on $B$): `poincareCaratheodoryDist`, `poincareCaratheodoryDist_eq_artanh`,
  `poincareCaratheodoryDist_unitDisc`, `poincareCaratheodoryDist_unitBall`,
  `poincareCaratheodoryDist_smul_le`, `CaratheodoryBall`, `CaratheodoryBall.instMetricSpace`,
  `CaratheodoryBall.instCompleteSpace`.
* Lines 54–57 ($\mathrm{Aut}(B)$, isometry property, $T_{x_0}$, $f_{x_0}$ on $B_{x_0}$,
  transitivity, and $F = U \circ f_{x_0}$): `HilbertBallAut`, `hilbertBallLinOp`,
  `hilbertBallMoebius`, `hilbertBallMoebiusDomain`, `hilbertBallMoebiusAut`,
  `hilbertBallUnitaryAut`, `HilbertBallAut.exists_apply_eq`,
  `HilbertBallAut.exists_unitary_mul_moebius`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate NNReal Topology

namespace Papers.arxiv_2108_05703

open Complex InnerProductSpace

/-! ### Part 1: Carathéodory–Poincaré pseudo-distance -/

section PoincareCaratheodoryGeneral
variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
/-- The Carathéodory–Poincaré pseudo-distance
`C_D(x, y) = sSup {ρ(f x, f y) | f ∈ Hol(D, Δ)}` on a subset `D` of a complex normed space `E`,
where `Δ = Metric.ball (0 : ℂ) 1` carries `TauCeti.hyperbolicDist`. -/
noncomputable def poincareCaratheodoryDist (D : Set E) (x y : E) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
    MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}
/-- Definitional unfolding of `Complex.poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_def (D : Set E) (x y : E) :
    poincareCaratheodoryDist D x y = sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)} := by rfl
private lemma poincareCaratheodorySet_nonempty (D : Set E) (x y : E) :
    {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}.Nonempty :=
  ⟨0, fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, by simp⟩
/-- Lower bound for `Complex.poincareCaratheodoryDist` from an admissible holomorphic map into the
unit disc when the defining set is bounded above. -/
theorem le_poincareCaratheodoryDist_of_bddAbove {D : Set E} {x y : E}
    (hbdd : BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)})
    {f : E → ℂ} (hf : DifferentiableOn ℂ f D) (hmaps : MapsTo f D (Metric.ball (0 : ℂ) 1)) :
    TauCeti.hyperbolicDist (f x) (f y) ≤ poincareCaratheodoryDist D x y :=
  le_csSup hbdd ⟨f, hf, hmaps, rfl⟩
/-- Upper-bound characterization of `Complex.poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_le {D : Set E} {x y : E} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ f : E → ℂ, DifferentiableOn ℂ f D → MapsTo f D (Metric.ball (0 : ℂ) 1) →
      TauCeti.hyperbolicDist (f x) (f y) ≤ M) :
    poincareCaratheodoryDist D x y ≤ M := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}
  · refine csSup_le (poincareCaratheodorySet_nonempty D x y) ?_
    rintro _ ⟨f, hf, hm, rfl⟩; exact hM f hf hm
  · rw [poincareCaratheodoryDist_def, Real.sSup_of_not_bddAbove hbdd]; exact hM0
/-- Nonnegativity of `Complex.poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_nonneg (D : Set E) (x y : E) :
    0 ≤ poincareCaratheodoryDist D x y := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}
  · simpa using le_poincareCaratheodoryDist_of_bddAbove hbdd (differentiableOn_const 0)
      (fun _ _ ↦ mem_ball_self zero_lt_one)
  · rw [poincareCaratheodoryDist_def, Real.sSup_of_not_bddAbove hbdd]
@[simp] theorem poincareCaratheodoryDist_self (D : Set E) (x : E) :
    poincareCaratheodoryDist D x x = 0 :=
  le_antisymm (poincareCaratheodoryDist_le le_rfl fun _ _ _ ↦ by simp)
    (poincareCaratheodoryDist_nonneg D x x)
/-- Symmetry of `Complex.poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_comm (D : Set E) (x y : E) :
    poincareCaratheodoryDist D x y = poincareCaratheodoryDist D y x := by
  rw [poincareCaratheodoryDist_def, poincareCaratheodoryDist_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, TauCeti.hyperbolicDist_comm]
private lemma not_bddAbove_hyperbolic_of_not_bddAbove_pseudo {D : Set E} {x y : E}
    (hbdd : ¬ BddAbove {t : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ t = TauCeti.pseudoHyperbolicExpr (f x) (f y)}) :
    ¬ BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)} := by
  rintro ⟨M, hM⟩
  have hnot1 : ¬ (1 ∈ upperBounds {t : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ t = TauCeti.pseudoHyperbolicExpr (f x) (f y)}) :=
    fun h1 ↦ hbdd ⟨1, h1⟩
  rw [mem_upperBounds] at hnot1; push Not at hnot1
  obtain ⟨_, ⟨f, hf, hm, rfl⟩, hgt1⟩ := hnot1
  rw [TauCeti.pseudoHyperbolicExpr_def, norm_div] at hgt1
  set N₀ : ℝ := ‖f x - f y‖
  set Q : ℝ → ℝ := fun c ↦ ‖(1 : ℂ) - ((c : ℂ) ^ 2) * (starRingEnd ℂ (f y) * f x)‖
  have hQ1_pos : 0 < Q 1 := by
    by_contra hle; push Not at hle
    have hQ1_zero : Q 1 = 0 := le_antisymm hle (norm_nonneg _)
    simp only [Q, Complex.ofReal_one, one_pow, one_mul] at hQ1_zero
    rw [hQ1_zero, div_zero] at hgt1; linarith
  have hQ1_lt_N₀ : Q 1 < N₀ := by
    have hQ1_eq : Q 1 = ‖(1 : ℂ) - starRingEnd ℂ (f y) * f x‖ := by simp [Q]
    rwa [← hQ1_eq, lt_div_iff₀ hQ1_pos, one_mul] at hgt1
  have hN₀_pos : 0 < N₀ := hQ1_pos.trans hQ1_lt_N₀
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  let t : ℝ := Real.tanh B
  have ht_pos : 0 < t := by
    dsimp only [t]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hB_pos) (Real.cosh_pos B)
  have ht_lt : t < 1 := Real.tanh_lt_one B
  let ψ : ℝ → ℝ := fun c ↦ c * N₀ - t * Q c
  have hQ_cont : Continuous Q :=
    (continuous_const.sub ((Complex.continuous_ofReal.pow 2).mul continuous_const)).norm
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    ((continuous_id.mul continuous_const).sub (continuous_const.mul hQ_cont)).continuousOn
  have hψ0 : ψ 0 < 0 := by simp [ψ, Q, ht_pos]
  have hψ1 : 0 < ψ 1 := by
    dsimp only [ψ]; rw [one_mul]; nlinarith [mul_lt_mul_of_pos_right ht_lt hQ1_pos]
  obtain ⟨c, hc_mem, hψc⟩ := intermediate_value_Icc zero_le_one hψ_cont ⟨hψ0.le, hψ1.le⟩
  have hQc_ne : Q c ≠ 0 := fun hQc0 ↦ by
    have hcN : c * N₀ = 0 := by
      dsimp only [ψ] at hψc; rw [hQc0, mul_zero, sub_zero] at hψc; exact hψc
    have hc0' : c = 0 := (mul_eq_zero.mp hcN).resolve_right hN₀_pos.ne'
    subst hc0'; simp [Q] at hQc0
  let g : E → ℂ := fun z ↦ (c : ℂ) * f z
  have hg_diff : DifferentiableOn ℂ g D := (differentiableOn_const (c : ℂ)).mul hf
  have hg_maps : MapsTo g D (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hm hz)
    calc ‖(c : ℂ) * f z‖ = c * ‖f z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_mem.1]
      _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right hc_mem.2 (norm_nonneg _)
      _ < 1 := by linarith
  have hp_eq : TauCeti.pseudoHyperbolicExpr (g x) (g y) = t := by
    rw [TauCeti.pseudoHyperbolicExpr_def, norm_div]
    have hnum : ‖g x - g y‖ = c * N₀ := by
      dsimp only [g, N₀]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_mem.1]
    have hden : ‖(1 : ℂ) - starRingEnd ℂ (g y) * g x‖ = Q c := by
      dsimp only [g, Q]; congr 1; simp only [map_mul, Complex.conj_ofReal]; ring
    rw [hnum, hden, div_eq_iff hQc_ne]; dsimp only [ψ] at hψc; linarith
  have hB_le : B ≤ M := by
    have hval : TauCeti.hyperbolicDist (g x) (g y) = B := by
      rw [TauCeti.hyperbolicDist_def, hp_eq, Real.artanh_tanh]
    linarith [hM ⟨g, hg_diff, hg_maps, rfl⟩]
  dsimp only [B] at hB_le; linarith [le_max_left M 0]
/-- Whenever `Complex.caratheodoryDistOn D x y < 1`, the Carathéodory–Poincaré pseudo-distance
equals `Real.artanh (Complex.caratheodoryDistOn D x y)`. -/
theorem poincareCaratheodoryDist_eq_artanh {D : Set E} {x y : E}
    (hlt : caratheodoryDistOn D x y < 1) :
    poincareCaratheodoryDist D x y = Real.artanh (caratheodoryDistOn D x y) := by
  let Sp : Set ℝ := {t : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
    MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ t = TauCeti.pseudoHyperbolicExpr (f x) (f y)}
  let Sρ : Set ℝ := {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧
    MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}
  have hSp_ne : Sp.Nonempty :=
    ⟨0, fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, by simp⟩
  by_cases hbdd : BddAbove Sp
  · set c : ℝ := caratheodoryDistOn D x y
    have hc_eq : sSup Sp = c := (caratheodoryDistOn_def D x y).symm
    have hc_nonneg : 0 ≤ c := by
      rw [← hc_eq]
      exact le_csSup hbdd ⟨fun _ ↦ 0, differentiableOn_const 0,
        fun _ _ ↦ mem_ball_self zero_lt_one, by simp⟩
    have hupper : ∀ f : E → ℂ, DifferentiableOn ℂ f D → MapsTo f D (Metric.ball (0 : ℂ) 1) →
        TauCeti.hyperbolicDist (f x) (f y) ≤ Real.artanh c := fun f hf hm ↦ by
      have hp_le : TauCeti.pseudoHyperbolicExpr (f x) (f y) ≤ c := by
        rw [← hc_eq]; exact le_csSup hbdd ⟨f, hf, hm, rfl⟩
      rw [TauCeti.hyperbolicDist_def]
      exact Real.artanh_le_artanh
        (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (f x) (f y)]) hlt hp_le
    have hSρ_bdd : BddAbove Sρ :=
      ⟨Real.artanh c, by rintro _ ⟨f, hf, hm, rfl⟩; exact hupper f hf hm⟩
    refine le_antisymm (poincareCaratheodoryDist_le (Real.artanh_nonneg hc_nonneg) hupper) ?_
    refine le_of_forall_lt fun b hb ↦ ?_
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact lt_of_lt_of_le hb0 (poincareCaratheodoryDist_nonneg D x y)
    · have htanh_lt : Real.tanh b < sSup Sp := by
        rw [hc_eq]
        exact (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩
          ⟨by linarith, hlt⟩).mp (by rwa [Real.artanh_tanh])
      obtain ⟨_, ⟨f, hf, hm, rfl⟩, htf⟩ := exists_lt_of_lt_csSup hSp_ne htanh_lt
      have hpf_lt : TauCeti.pseudoHyperbolicExpr (f x) (f y) < 1 :=
        (le_csSup hbdd ⟨f, hf, hm, rfl⟩).trans_lt (hc_eq.trans_lt hlt)
      have hbf : b < TauCeti.hyperbolicDist (f x) (f y) := by
        rw [TauCeti.hyperbolicDist_def, ← Real.artanh_tanh b]
        exact (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩
          ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (f x) (f y)], hpf_lt⟩).mpr htf
      exact hbf.trans_le (le_poincareCaratheodoryDist_of_bddAbove hSρ_bdd hf hm)
  · have hc0 : caratheodoryDistOn D x y = 0 := by
      rw [caratheodoryDistOn_def]; exact Real.sSup_of_not_bddAbove hbdd
    rw [hc0, Real.artanh_zero, poincareCaratheodoryDist_def,
      Real.sSup_of_not_bddAbove (not_bddAbove_hyperbolic_of_not_bddAbove_pseudo hbdd)]
/-- **Holomorphic distance-decreasing property** of `Complex.poincareCaratheodoryDist` when the
source set of hyperbolic distances is bounded above. -/
theorem poincareCaratheodoryDist_map_le_of_bddAbove {D₁ : Set E₁} {D₂ : Set E₂} {F : E₁ → E₂}
    (hF : DifferentiableOn ℂ F D₁) (hmaps : MapsTo F D₁ D₂) {x y : E₁}
    (hbdd : BddAbove {r : ℝ | ∃ f : E₁ → ℂ, DifferentiableOn ℂ f D₁ ∧
      MapsTo f D₁ (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}) :
    poincareCaratheodoryDist D₂ (F x) (F y) ≤ poincareCaratheodoryDist D₁ x y :=
  poincareCaratheodoryDist_le (poincareCaratheodoryDist_nonneg D₁ x y) fun _ hf hfmaps ↦
    le_poincareCaratheodoryDist_of_bddAbove hbdd (hf.comp hF hmaps) (hfmaps.comp hmaps)
private lemma hyperbolicDist_apply_zero_le_artanh_norm {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hmaps : MapsTo f (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1))
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    TauCeti.hyperbolicDist (f z) (f 0) ≤ Real.artanh ‖z‖ := by
  have hf0 : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  let M : ℂ → ℂ := fun w ↦ (w - f 0) / (1 - starRingEnd ℂ (f 0) * w)
  have hM_diff : DifferentiableOn ℂ (M ∘ f) (Metric.ball (0 : E) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hf0).comp hf hmaps
  have hM_maps : MapsTo (M ∘ f) (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1) := fun w hw ↦
    ball_subset_closedBall
      ((TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hf0) (hmaps hw))
  have hle : TauCeti.pseudoHyperbolicExpr (f z) (f 0) ≤ ‖z‖ := by
    rw [TauCeti.pseudoHyperbolicExpr_def]
    exact norm_le_norm_of_mapsTo_ball hM_diff hM_maps (by simp [M]) (mem_ball_zero_iff.mp hz)
  rw [TauCeti.hyperbolicDist_def]
  exact Real.artanh_le_artanh (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (f z) (f 0)])
    (mem_ball_zero_iff.mp hz) hle
/-- On `Metric.ball (0 : E) 1`, the set of hyperbolic distances `ρ(f x, f y)` over holomorphic maps
`f : Metric.ball (0 : E) 1 → Metric.ball (0 : ℂ) 1` is bounded above for all `x, y` in the ball. -/
theorem poincareCaratheodoryDist_bddAbove_ball {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : E) 1) ∧
      MapsTo f (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) ∧
      r = TauCeti.hyperbolicDist (f x) (f y)} := by
  refine ⟨Real.artanh ‖x‖ + Real.artanh ‖y‖, ?_⟩
  rintro _ ⟨f, hf, hmaps, rfl⟩
  have h0 : (0 : E) ∈ Metric.ball (0 : E) 1 := mem_ball_self zero_lt_one
  calc TauCeti.hyperbolicDist (f x) (f y)
      ≤ TauCeti.hyperbolicDist (f x) (f 0) + TauCeti.hyperbolicDist (f y) (f 0) := by
        simpa [TauCeti.hyperbolicDist_comm (f 0) (f y)] using
          TauCeti.hyperbolicDist_triangle (hmaps hx) (hmaps hy) (hmaps h0)
    _ ≤ Real.artanh ‖x‖ + Real.artanh ‖y‖ :=
        add_le_add (hyperbolicDist_apply_zero_le_artanh_norm hf hmaps hx)
          (hyperbolicDist_apply_zero_le_artanh_norm hf hmaps hy)
/-- Lower bound for `poincareCaratheodoryDist (Metric.ball (0 : E) 1)` from an admissible map. -/
theorem le_poincareCaratheodoryDist_ball {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hmaps : MapsTo f (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1)) :
    TauCeti.hyperbolicDist (f x) (f y) ≤ poincareCaratheodoryDist (Metric.ball (0 : E) 1) x y :=
  le_poincareCaratheodoryDist_of_bddAbove (poincareCaratheodoryDist_bddAbove_ball hx hy) hf hmaps
/-- Strict `< 1` bound for `Complex.caratheodoryDistOn` on `Metric.ball (0 : E) 1`. -/
theorem caratheodoryDistOn_ball_lt_one {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    caratheodoryDistOn (Metric.ball (0 : E) 1) x y < 1 := by
  set B : ℝ := Real.artanh ‖x‖ + Real.artanh ‖y‖
  refine (caratheodoryDistOn_le (M := Real.tanh B) fun f hf hmaps ↦ ?_).trans_lt
    (Real.tanh_lt_one B)
  have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.mp (hmaps hx)
  have hfy : ‖f y‖ < 1 := mem_ball_zero_iff.mp (hmaps hy)
  have h0 : (0 : E) ∈ Metric.ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hd_le : TauCeti.hyperbolicDist (f x) (f y) ≤ B :=
    (TauCeti.hyperbolicDist_triangle (hmaps hx) (hmaps hy) (hmaps h0)).trans
      (by rw [TauCeti.hyperbolicDist_comm (f 0) (f y)]
          exact add_le_add (hyperbolicDist_apply_zero_le_artanh_norm hf hmaps hx)
            (hyperbolicDist_apply_zero_le_artanh_norm hf hmaps hy))
  rw [TauCeti.hyperbolicDist_def] at hd_le
  exact (Real.artanh_le_artanh_iff
    ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (f x) (f y)],
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hfx hfy⟩
    ⟨Real.neg_one_lt_tanh B, Real.tanh_lt_one B⟩).mp (by rwa [Real.artanh_tanh])
/-- On `Metric.ball (0 : E) 1`, `poincareCaratheodoryDist` equals `Real.artanh ∘ caratheodoryDistOn`
for all points in the ball. -/
theorem poincareCaratheodoryDist_ball_eq_artanh {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : E) 1) x y =
      Real.artanh (caratheodoryDistOn (Metric.ball (0 : E) 1) x y) :=
  poincareCaratheodoryDist_eq_artanh (caratheodoryDistOn_ball_lt_one hx hy)
/-- **Schwarz–Pick contraction** for holomorphic maps from `Metric.ball (0 : E₁) 1` into `D₂`. -/
theorem poincareCaratheodoryDist_ball_map_le {D₂ : Set E₂} {F : E₁ → E₂}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : E₁) 1))
    (hmaps : MapsTo F (Metric.ball (0 : E₁) 1) D₂)
    {x y : E₁} (hx : x ∈ Metric.ball (0 : E₁) 1) (hy : y ∈ Metric.ball (0 : E₁) 1) :
    poincareCaratheodoryDist D₂ (F x) (F y) ≤
      poincareCaratheodoryDist (Metric.ball (0 : E₁) 1) x y :=
  poincareCaratheodoryDist_map_le_of_bddAbove hF hmaps
    (poincareCaratheodoryDist_bddAbove_ball hx hy)
/-- Triangle inequality for `Complex.poincareCaratheodoryDist` on `Metric.ball (0 : E) 1`. -/
theorem poincareCaratheodoryDist_ball_triangle {x y z : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1)
    (hz : z ∈ Metric.ball (0 : E) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : E) 1) x z ≤
      poincareCaratheodoryDist (Metric.ball (0 : E) 1) x y +
        poincareCaratheodoryDist (Metric.ball (0 : E) 1) y z :=
  poincareCaratheodoryDist_le
    (add_nonneg (poincareCaratheodoryDist_nonneg _ x y) (poincareCaratheodoryDist_nonneg _ y z))
    fun _ hf hmaps ↦
      (TauCeti.hyperbolicDist_triangle (hmaps hx) (hmaps hz) (hmaps hy)).trans
        (add_le_add (le_poincareCaratheodoryDist_ball hx hy hf hmaps)
          (le_poincareCaratheodoryDist_ball hy hz hf hmaps))
/-- Coincidence of `Complex.poincareCaratheodoryDist` with `TauCeti.hyperbolicDist` on the open
unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem poincareCaratheodoryDist_unitDisc {x y : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : ℂ) 1) x y = TauCeti.hyperbolicDist x y := by
  rw [poincareCaratheodoryDist_ball_eq_artanh hx hy, caratheodoryDistOn_unitDisc hx hy,
    TauCeti.hyperbolicDist_def]
/-- **Radial contraction of the Poincaré metric on the unit disc**: for `0 ≤ r < 1` and
`w₁, w₂ ∈ Metric.ball (0 : ℂ) 1`, scaling by `r` contracts `TauCeti.hyperbolicDist` by `r`. -/
theorem hyperbolicDist_real_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1) (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist ((r : ℂ) * w₁) ((r : ℂ) * w₂) ≤
      r * TauCeti.hyperbolicDist w₁ w₂ := by
  rw [mem_ball_zero_iff] at hw₁ hw₂
  obtain ⟨p, γ, γ', hp0, hγ_cont, hγ_deriv, hγ'_cont, hγ_mem, hγ0, hγp, hlen⟩ :=
    TauCeti.exists_hyperbolicLength_eq_hyperbolicDist hw₁ hw₂
  let δ : ℝ → ℂ := fun t ↦ (r : ℂ) * γ t
  let δ' : ℝ → ℂ := fun t ↦ (r : ℂ) * γ' t
  have hδ_cont : ContinuousOn δ (uIcc 0 p) := by
    rw [uIcc_of_le hp0]; exact continuousOn_const.mul hγ_cont
  have hδ'_cont : ContinuousOn δ' (uIcc 0 p) := by
    rw [uIcc_of_le hp0]; exact continuousOn_const.mul hγ'_cont
  have hδ_deriv : ∀ t ∈ uIoo 0 p, HasDerivAt δ (δ' t) t := by
    rw [uIoo_of_le hp0]; exact fun t ht ↦ (hγ_deriv t ht).const_mul (r : ℂ)
  have hδ_mem : ∀ t ∈ uIcc 0 p, ‖δ t‖ < 1 := by
    rw [uIcc_of_le hp0]; intro t ht; dsimp only [δ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖γ t‖ ≤ 1 * ‖γ t‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg _)
      _ < 1 := by linarith [hγ_mem t ht]
  have hdist_le : TauCeti.hyperbolicDist ((r : ℂ) * w₁) ((r : ℂ) * w₂) ≤
      TauCeti.hyperbolicLength δ 0 p := by
    simpa [δ, hγ0, hγp] using
      TauCeti.hyperbolicDist_le_hyperbolicLength hδ_cont hδ_deriv hδ'_cont hδ_mem
  have hlen_δ : TauCeti.hyperbolicLength δ 0 p ≤ r * TauCeti.hyperbolicLength γ 0 p := by
    rw [TauCeti.hyperbolicLength_eq_integral hp0 (by rwa [← uIoo_of_le hp0]),
      TauCeti.hyperbolicLength_eq_integral hp0 hγ_deriv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hp0
      (TauCeti.intervalIntegrable_norm_div_one_sub_norm_sq hδ_cont hδ'_cont hδ_mem)
      ((TauCeti.intervalIntegrable_norm_div_one_sub_norm_sq
        (by rwa [uIcc_of_le hp0]) (by rwa [uIcc_of_le hp0])
        (by rwa [uIcc_of_le hp0])).const_mul r) fun t ht ↦ ?_
    dsimp only [δ, δ']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr0
    have hγt_lt : ‖γ t‖ < 1 := hγ_mem t ht
    have hden1 : 0 < 1 - ‖γ t‖ ^ 2 := by nlinarith [norm_nonneg (γ t)]
    have h2 : r ^ 2 ≤ 1 := by nlinarith
    exact div_le_div_of_nonneg_left (norm_nonneg _) hden1
      (by rw [mul_pow]; nlinarith [sq_nonneg ‖γ t‖])
  rw [hlen] at hlen_δ; exact hdist_le.trans hlen_δ
/-- **Radial contraction of `Complex.poincareCaratheodoryDist`** on `Metric.ball (0 : E) 1`: for
`0 ≤ r < 1` and `x, y ∈ Metric.ball (0 : E) 1`,
`poincareCaratheodoryDist B (r • x) (r • y) ≤ r * poincareCaratheodoryDist B x y`. -/
theorem poincareCaratheodoryDist_smul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : E) 1) (r • x) (r • y) ≤
      r * poincareCaratheodoryDist (Metric.ball (0 : E) 1) x y := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  refine poincareCaratheodoryDist_le
    (mul_nonneg hr0 (poincareCaratheodoryDist_nonneg _ x y)) fun f hf hmaps ↦ ?_
  have hf0 : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  let M : ℂ → ℂ := fun w ↦ (w - f 0) / (1 - starRingEnd ℂ (f 0) * w)
  let g : E → ℂ := M ∘ f
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : E) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hf0).comp hf hmaps
  have hg_maps : MapsTo g (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hf0).comp hmaps
  have hg0 : g 0 = 0 := by simp [g, M]
  have hr_maps : MapsTo (fun w : E ↦ (r : ℂ) • w) (Metric.ball (0 : E) 1)
      (Metric.ball (0 : E) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]; nlinarith [norm_nonneg w]
  let h : E → ℂ := fun w ↦ (r : ℂ)⁻¹ • g ((r : ℂ) • w)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : E) 1) :=
    (hg_diff.comp ((differentiable_id.const_smul (r : ℂ)).differentiableOn) hr_maps).const_smul
      (r : ℂ)⁻¹
  have hh_maps : MapsTo h (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hgw : ‖g ((r : ℂ) • w)‖ ≤ ‖(r : ℂ) • w‖ :=
      norm_le_norm_of_mapsTo_ball hg_diff (fun z hz ↦ ball_subset_closedBall (hg_maps hz)) hg0
        (mem_ball_zero_iff.mp (hr_maps hw))
    rw [mem_ball_zero_iff] at hw ⊢
    dsimp only [h]
    rw [smul_eq_mul, inv_mul_eq_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0,
      div_lt_iff₀ hr_pos, one_mul]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0] at hgw
    exact hgw.trans_lt ((mul_lt_mul_of_pos_left hw hr_pos).trans_eq (mul_one r))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hgx : g (r • x) = (r : ℂ) * h x := by
    dsimp only [h]; rw [coe_smul, smul_eq_mul, mul_inv_cancel_left₀ hr_ne]
  have hgy : g (r • y) = (r : ℂ) * h y := by
    dsimp only [h]; rw [coe_smul, smul_eq_mul, mul_inv_cancel_left₀ hr_ne]
  have hrx : r • x ∈ Metric.ball (0 : E) 1 := by rw [← coe_smul]; exact hr_maps hx
  have hry : r • y ∈ Metric.ball (0 : E) 1 := by rw [← coe_smul]; exact hr_maps hy
  have hiso : TauCeti.hyperbolicDist (g (r • x)) (g (r • y)) =
      TauCeti.hyperbolicDist (f (r • x)) (f (r • y)) := by
    simpa [g, M] using TauCeti.hyperbolicDist_unitDiscMoebius (Complex.UnitDisc.mk (f 0) hf0)
      (Complex.UnitDisc.mk (f (r • x)) (mem_ball_zero_iff.mp (hmaps hrx)))
      (Complex.UnitDisc.mk (f (r • y)) (mem_ball_zero_iff.mp (hmaps hry)))
  calc TauCeti.hyperbolicDist (f (r • x)) (f (r • y))
      = TauCeti.hyperbolicDist ((r : ℂ) * h x) ((r : ℂ) * h y) := by rw [← hiso, hgx, hgy]
    _ ≤ r * TauCeti.hyperbolicDist (h x) (h y) :=
        hyperbolicDist_real_mul_le hr0 hr1 (hh_maps hx) (hh_maps hy)
    _ ≤ r * poincareCaratheodoryDist (Metric.ball (0 : E) 1) x y :=
        mul_le_mul_of_nonneg_left (le_poincareCaratheodoryDist_ball hx hy hh_diff hh_maps) hr0

end PoincareCaratheodoryGeneral

section PoincareCaratheodoryUnitBall
variable {H E₁ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
/-- Closed form of `Complex.caratheodoryDistOn` on the open unit ball `Metric.ball (0 : H) 1` of a
complex inner product space: `c_B(x, y) = ‖Complex.unitBallMobius x y‖`. -/
theorem caratheodoryDistOn_unitBall {x y : H}
    (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    caratheodoryDistOn (Metric.ball (0 : H) 1) x y = ‖unitBallMobius x y‖ := by
  rw [← caratheodoryDistOn_of_isBiholomorphicOn (isBiholomorphicOn_unitBallMobius hx) hx hy,
    unitBallMobius_self, caratheodoryDistOn_comm,
    caratheodoryDistOn_unitBall_zero (mapsTo_unitBallMobius hx hy)]
/-- Closed form of `Complex.poincareCaratheodoryDist` on the open unit ball `Metric.ball (0 : H) 1`
of a complex inner product space: `C_B(x, y) = Real.artanh ‖Complex.unitBallMobius x y‖`. -/
theorem poincareCaratheodoryDist_unitBall {x y : H}
    (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y = Real.artanh ‖unitBallMobius x y‖ := by
  rw [poincareCaratheodoryDist_ball_eq_artanh hx hy, caratheodoryDistOn_unitBall hx hy]
/-- At the origin on the right, `C_B(x, 0) = Real.artanh ‖x‖` for `x ∈ Metric.ball (0 : H) 1`. -/
theorem poincareCaratheodoryDist_unitBall_zero_right {x : H} (hx : x ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) x 0 = Real.artanh ‖x‖ := by
  rw [poincareCaratheodoryDist_comm, poincareCaratheodoryDist_unitBall (mem_ball_self zero_lt_one)
    hx, unitBallMobius_zero_left, norm_neg]
/-- At the origin on the left, `C_B(0, y) = Real.artanh ‖y‖` for `y ∈ Metric.ball (0 : H) 1`. -/
theorem poincareCaratheodoryDist_unitBall_zero_left {y : H} (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) 0 y = Real.artanh ‖y‖ := by
  rw [poincareCaratheodoryDist_comm, poincareCaratheodoryDist_unitBall_zero_right hy]
/-- Separation of points for `Complex.poincareCaratheodoryDist` on `Metric.ball (0 : H) 1`. -/
theorem poincareCaratheodoryDist_unitBall_eq_zero_iff {x y : H}
    (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ poincareCaratheodoryDist_self _ x⟩
  rw [poincareCaratheodoryDist_unitBall hx hy, Real.artanh_eq_zero_iff] at h
  have hlt : ‖unitBallMobius x y‖ < 1 := mem_ball_zero_iff.mp (mapsTo_unitBallMobius hx hy)
  have hnn : 0 ≤ ‖unitBallMobius x y‖ := norm_nonneg _
  have hzero : unitBallMobius x y = 0 := by
    rcases h with h | h | h <;> [linarith; exact norm_eq_zero.mp h; linarith]
  have hinv := congrArg (unitBallMobius x) hzero
  rw [unitBallMobius_unitBallMobius hx hy, unitBallMobius_zero_right] at hinv
  exact hinv.symm
/-- Holomorphic maps into `Metric.ball (0 : H) 1` decrease `poincareCaratheodoryDist` whenever the
source pseudo-distance set is bounded above. -/
theorem poincareCaratheodoryDist_map_unitBall_le {D : Set E₁} {F : E₁ → H}
    (hF : DifferentiableOn ℂ F D) (hmaps : MapsTo F D (Metric.ball (0 : H) 1)) {x y : E₁}
    (hbdd : BddAbove {r : ℝ | ∃ f : E₁ → ℂ, DifferentiableOn ℂ f D ∧
      MapsTo f D (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.hyperbolicDist (f x) (f y)}) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) (F x) (F y) ≤
      poincareCaratheodoryDist D x y :=
  poincareCaratheodoryDist_map_le_of_bddAbove hF hmaps hbdd
/-- **Schwarz–Pick contraction on the Hilbert ball**: every holomorphic self-map of
`Metric.ball (0 : H) 1` is distance-decreasing for `Complex.poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_unitBall_self_map_le {F : H → H}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : H) 1))
    (hmaps : MapsTo F (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    {x y : H} (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) (F x) (F y) ≤
      poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y :=
  poincareCaratheodoryDist_ball_map_le hF hmaps hx hy
/-- Biholomorphic invariance of `Complex.poincareCaratheodoryDist` on `Metric.ball (0 : H) 1`. -/
theorem poincareCaratheodoryDist_unitBall_of_isBiholomorphicOn {F : H → H}
    (hF : IsBiholomorphicOn F (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    {x y : H} (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) (F x) (F y) =
      poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y := by
  obtain ⟨-, hbij, -⟩ := isBiholomorphicOn_iff.mp hF
  rw [poincareCaratheodoryDist_ball_eq_artanh (hbij.mapsTo hx) (hbij.mapsTo hy),
    poincareCaratheodoryDist_ball_eq_artanh hx hy,
    caratheodoryDistOn_of_isBiholomorphicOn hF hx hy]
/-- Global `2`-Lipschitz lower bound on `Metric.ball (0 : H) 1`:
`‖x - y‖ ≤ 2 * poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y`. -/
theorem norm_sub_le_two_mul_poincareCaratheodoryDist_unitBall {x y : H}
    (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    ‖x - y‖ ≤ 2 * poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  let u : H := ((‖x - y‖ : ℂ)⁻¹) • (x - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub)]
  let L : H →L[ℂ] ℂ := innerSL ℂ u
  have hLm : MapsTo L (Metric.ball (0 : H) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_inner_le_norm u w).trans_lt (by rwa [hu, one_mul])
  have hLdiff : ‖L x - L y‖ = ‖x - y‖ := by
    rw [← map_sub]
    have hnz : (‖x - y‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsub)
    have hval : L (x - y) = (‖x - y‖ : ℂ) := by
      change inner ℂ (((‖x - y‖ : ℂ)⁻¹) • (x - y)) (x - y) = (‖x - y‖ : ℂ)
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        map_inv₀, conj_ofReal, sq, inv_mul_cancel_left₀ hnz]
    rw [hval, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : ‖x - y‖ ≤ 2 * TauCeti.pseudoHyperbolicExpr (L x) (L y) := by
    rw [← hLdiff]
    exact TauCeti.norm_sub_le_two_mul_pseudoHyperbolicExpr
      (mem_ball_zero_iff.mp (hLm hx)) (mem_ball_zero_iff.mp (hLm hy))
  have h2 : TauCeti.pseudoHyperbolicExpr (L x) (L y) ≤
      caratheodoryDistOn (Metric.ball (0 : H) 1) x y :=
    le_caratheodoryDistOn hx hy L.differentiable.differentiableOn hLm
  have h3 : caratheodoryDistOn (Metric.ball (0 : H) 1) x y ≤
      poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y := by
    rw [poincareCaratheodoryDist_ball_eq_artanh hx hy]
    exact Real.self_le_artanh (caratheodoryDistOn_nonneg hx hy)
      (caratheodoryDistOn_ball_lt_one hx hy)
  linarith
/-- Weighted norm upper bound on `Metric.ball (0 : H) 1`:
`poincareCaratheodoryDist B x y ≤ ‖x - y‖ / √((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))`. -/
theorem poincareCaratheodoryDist_unitBall_le_div_sqrt {x y : H}
    (hx : x ∈ Metric.ball (0 : H) 1) (hy : y ∈ Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y ≤
      ‖x - y‖ / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hdef_pos : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y])
  set p : ℝ := ‖unitBallMobius x y‖
  have hp_lt : p < 1 := mem_ball_zero_iff.mp (mapsTo_unitBallMobius hx hy)
  have hp_nn : 0 ≤ p := norm_nonneg _
  set c : ℂ := inner ℂ x y
  have hc_lt : ‖c‖ < 1 :=
    (norm_inner_le_norm x y).trans_lt (by nlinarith [norm_nonneg x, norm_nonneg y])
  have hD_pos : 0 < ‖1 - c‖ := by
    have hle : 1 - ‖c‖ ≤ ‖(1 : ℂ) - c‖ := by simpa using norm_sub_norm_le (1 : ℂ) c
    linarith
  have hid := one_sub_norm_unitBallMobius_sq hx hy
  change 1 - p ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / ‖1 - c‖ ^ 2 at hid
  have hD_sq : ‖1 - c‖ ^ 2 = 1 - 2 * c.re + ‖c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq c]
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
  have hsub_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * c.re + ‖y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ]; simp only [RCLike.re_to_complex, c]
  have hcs_sq : ‖c‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg c) (norm_inner_le_norm x y) 2
  have hpD_sq : (p * ‖1 - c‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hmul : (1 - p ^ 2) * ‖1 - c‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
      rw [hid, div_mul_cancel₀ _ (pow_ne_zero 2 hD_pos.ne')]
    nlinarith [mul_pow p ‖1 - c‖ 2]
  have hpD_le : p * ‖1 - c‖ ≤ ‖x - y‖ := (abs_le_of_sq_le_sq' hpD_sq (norm_nonneg _)).2
  have hsinh : Real.sinh (Real.artanh p) =
      p * ‖1 - c‖ / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    rw [Real.sinh_artanh ⟨by linarith, hp_lt⟩, hid, Real.sqrt_div hdef_pos.le,
      Real.sqrt_sq hD_pos.le, div_div_eq_mul_div]
  rw [poincareCaratheodoryDist_unitBall hx hy]
  exact (Real.self_le_sinh_iff.mpr (Real.artanh_nonneg hp_nn)).trans
    (hsinh ▸ div_le_div_of_nonneg_right hpD_le (Real.sqrt_nonneg _))
/-- Uniform `(1 - r ^ 2)⁻¹`-Lipschitz upper bound for `Complex.poincareCaratheodoryDist` on closed
norm subballs `{z : H | ‖z‖ ≤ r}` (`0 ≤ r < 1`). -/
theorem poincareCaratheodoryDist_unitBall_le_div_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x y : H} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) x y ≤ ‖x - y‖ / (1 - r ^ 2) := by
  have hx_ball : x ∈ Metric.ball (0 : H) 1 := mem_ball_zero_iff.mpr (hx.trans_lt hr1)
  have hy_ball : y ∈ Metric.ball (0 : H) 1 := mem_ball_zero_iff.mpr (hy.trans_lt hr1)
  have hr_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1x : 1 - r ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2]
  have h1y : 1 - r ^ 2 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hsqrt : 1 - r ^ 2 ≤ Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    rw [← Real.sqrt_sq hr_pos.le]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h1x h1y hr_pos.le (by linarith))
  exact (poincareCaratheodoryDist_unitBall_le_div_sqrt hx_ball hy_ball).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hr_pos hsqrt)

end PoincareCaratheodoryUnitBall

/-! ### Part 1B: The Carathéodory–Poincaré metric space `CaratheodoryBall H` -/
/-- Type wrapper equipping the open unit ball `{x : H // x ∈ Metric.ball (0 : H) 1}` of a complex
inner product space `H` with the Carathéodory–Poincaré metric `Complex.poincareCaratheodoryDist`. -/
@[ext]
structure CaratheodoryBall (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Underlying vector in `H`. -/
  val : H
  /-- Proof that `val` lies in `Metric.ball (0 : H) 1`. -/
  property : val ∈ Metric.ball (0 : H) 1
attribute [coe] CaratheodoryBall.val

namespace CaratheodoryBall
section MetricAndTopology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Coercion from `CaratheodoryBall H` to the ambient space `H`. -/
instance instCoeOut : CoeOut (CaratheodoryBall H) H := ⟨val⟩
/-- Origin of `CaratheodoryBall H`. -/
instance instZero : Zero (CaratheodoryBall H) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
@[simp] theorem coe_zero : ((0 : CaratheodoryBall H) : H) = 0 := rfl
@[simp] theorem coe_mk (x : H) (hx : x ∈ Metric.ball (0 : H) 1) :
    ((⟨x, hx⟩ : CaratheodoryBall H) : H) = x := rfl
/-- Strictly sub-unit norm of any point in `CaratheodoryBall H`. -/
theorem norm_coe_lt_one (x : CaratheodoryBall H) : ‖(x : H)‖ < 1 := mem_ball_zero_iff.mp x.property
/-- Injectivity of coercion `CaratheodoryBall H → H`. -/
theorem coe_injective : Injective (fun x : CaratheodoryBall H ↦ (x : H)) :=
  fun _ _ h ↦ CaratheodoryBall.ext h
/-- Canonical bijection between `CaratheodoryBall H` and `{x : H // x ∈ Metric.ball (0 : H) 1}`. -/
def equivSubtype : CaratheodoryBall H ≃ {x : H // x ∈ Metric.ball (0 : H) 1} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem coe_equivSubtype (x : CaratheodoryBall H) :
    (equivSubtype x : H) = (x : H) := by rfl
@[simp] theorem coe_equivSubtype_symm (x : {x : H // x ∈ Metric.ball (0 : H) 1}) :
    ((equivSubtype.symm x : CaratheodoryBall H) : H) = (x : H) := by rfl
/-- The Carathéodory–Poincaré `MetricSpace` structure on `CaratheodoryBall H`. -/
noncomputable instance instMetricSpace : MetricSpace (CaratheodoryBall H) where
  dist x y := poincareCaratheodoryDist (Metric.ball (0 : H) 1) x.1 y.1
  dist_self x := poincareCaratheodoryDist_self _ x.1
  dist_comm x y := poincareCaratheodoryDist_comm _ x.1 y.1
  dist_triangle x y z := poincareCaratheodoryDist_ball_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h :=
    CaratheodoryBall.ext ((poincareCaratheodoryDist_unitBall_eq_zero_iff x.2 y.2).mp h)
@[simp, grind =] theorem dist_eq (x y : CaratheodoryBall H) :
    dist x y = poincareCaratheodoryDist (Metric.ball (0 : H) 1) (x : H) (y : H) := rfl
/-- Closed form of the Carathéodory–Poincaré distance on `CaratheodoryBall H` via
`Complex.unitBallMobius`. -/
theorem dist_eq_artanh_norm_unitBallMobius (x y : CaratheodoryBall H) :
    dist x y = Real.artanh ‖Complex.unitBallMobius (x : H) (y : H)‖ :=
  poincareCaratheodoryDist_unitBall x.2 y.2
/-- Distance to the origin in `CaratheodoryBall H` equals `Real.artanh ‖(x : H)‖`. -/
theorem dist_zero_right (x : CaratheodoryBall H) : dist x 0 = Real.artanh ‖(x : H)‖ :=
  poincareCaratheodoryDist_unitBall_zero_right x.2
/-- Closed Carathéodory balls centered at `0` coincide with closed norm balls of radius
`Real.tanh R`. -/
theorem dist_zero_le_iff_norm_le_tanh (x : CaratheodoryBall H) (R : ℝ) :
    dist x 0 ≤ R ↔ ‖(x : H)‖ ≤ Real.tanh R := by
  have hx1 : (-1 : ℝ) < ‖(x : H)‖ := by linarith [norm_nonneg (x : H)]
  rw [dist_zero_right]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Real.artanh_le_artanh_iff ⟨hx1, x.norm_coe_lt_one⟩
      ⟨Real.neg_one_lt_tanh R, Real.tanh_lt_one R⟩).mp (by rwa [Real.artanh_tanh])
  · simpa only [Real.artanh_tanh] using Real.artanh_le_artanh hx1 (Real.tanh_lt_one R) h
/-- Coercion `CaratheodoryBall H → H` is globally `2`-Lipschitz. -/
theorem lipschitzWith_coe : LipschitzWith 2 (fun x : CaratheodoryBall H ↦ (x : H)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, NNReal.coe_ofNat] using
      norm_sub_le_two_mul_poincareCaratheodoryDist_unitBall x.2 y.2
/-- Continuity of coercion `CaratheodoryBall H → H`. -/
theorem continuous_coe : Continuous (fun x : CaratheodoryBall H ↦ (x : H)) :=
  lipschitzWith_coe.continuous
/-- Continuity of `equivSubtype : CaratheodoryBall H → {x : H // x ∈ Metric.ball (0 : H) 1}`. -/
theorem continuous_equivSubtype : Continuous (equivSubtype (H := H)) :=
  continuous_coe.subtype_mk _
/-- Continuity of `equivSubtype.symm` on `{x : H // x ∈ Metric.ball (0 : H) 1}`. -/
theorem continuous_equivSubtype_symm : Continuous (equivSubtype (H := H)).symm := by
  rw [continuous_iff_continuousAt]; intro y; rw [Metric.continuousAt_iff]; intro ε hε
  let r : ℝ := (1 + ‖(y : H)‖) / 2
  have hy_lt : ‖(y : H)‖ < 1 := mem_ball_zero_iff.mp y.2
  have hr_gt : ‖(y : H)‖ < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr_gt.le
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  let δ : ℝ := min (r - ‖(y : H)‖) (ε * (1 - r ^ 2))
  refine ⟨δ, lt_min (by linarith) (mul_pos hε h1r), fun x hxy ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hxy
  have hxr : ‖(x : H)‖ ≤ r := by
    have h1 : ‖(x : H)‖ - ‖(y : H)‖ ≤ ‖(x : H) - (y : H)‖ := norm_sub_norm_le _ _
    have h2 : ‖(x : H) - (y : H)‖ < r - ‖(y : H)‖ := hxy.trans_le (min_le_left _ _)
    linarith
  have hdist_le := poincareCaratheodoryDist_unitBall_le_div_one_sub_sq hr0 hr1 hxr hr_gt.le
  rw [dist_eq, coe_equivSubtype_symm, coe_equivSubtype_symm]
  exact hdist_le.trans_lt ((div_lt_iff₀ h1r).mpr (hxy.trans_le (min_le_right _ _)))
/-- **Topological equivalence with the norm unit ball**: the identity map between
`CaratheodoryBall H` and `{x : H // x ∈ Metric.ball (0 : H) 1}` is a homeomorphism. -/
def homeomorphSubtype : CaratheodoryBall H ≃ₜ {x : H // x ∈ Metric.ball (0 : H) 1} where
  toEquiv := equivSubtype
  continuous_toFun := continuous_equivSubtype
  continuous_invFun := continuous_equivSubtype_symm
@[simp] theorem homeomorphSubtype_apply (x : CaratheodoryBall H) :
    homeomorphSubtype x = equivSubtype x := by rfl
@[simp] theorem homeomorphSubtype_symm_apply (x : {x : H // x ∈ Metric.ball (0 : H) 1}) :
    homeomorphSubtype.symm x = equivSubtype.symm x := by rfl
/-- Coercion `CaratheodoryBall H → H` is a topological embedding. -/
theorem isEmbedding_coe : Topology.IsEmbedding (fun x : CaratheodoryBall H ↦ (x : H)) :=
  Topology.IsEmbedding.subtypeVal.comp homeomorphSubtype.isEmbedding
/-- Coercion `CaratheodoryBall H → H` is an open embedding onto `Metric.ball (0 : H) 1`. -/
theorem isOpenEmbedding_coe : Topology.IsOpenEmbedding (fun x : CaratheodoryBall H ↦ (x : H)) :=
  (isOpen_ball (x := (0 : H)) (ε := 1)).isOpenEmbedding_subtypeVal.comp
    homeomorphSubtype.isOpenEmbedding
/-- The metric topology on `CaratheodoryBall H` equals the subspace topology induced by the ambient
norm of `H`. -/
theorem topologicalSpace_eq_induced :
    (inferInstance : TopologicalSpace (CaratheodoryBall H)) =
      TopologicalSpace.induced (fun x : CaratheodoryBall H ↦ (x : H)) inferInstance :=
  isEmbedding_coe.isInducing.eq_induced
/-- Canonical bijection between the closed subball `{x : CaratheodoryBall H // ‖(x : H)‖ ≤ r}` and
the closed norm ball `{x : H // ‖x‖ ≤ r}` for `r < 1`. -/
def subballEquiv {r : ℝ} (hr1 : r < 1) :
    {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} ≃ {x : H // ‖x‖ ≤ r} where
  toFun x := ⟨(x.1 : H), x.2⟩
  invFun x := ⟨⟨x.1, mem_ball_zero_iff.mpr (x.2.trans_lt hr1)⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem coe_subballEquiv {r : ℝ} (hr1 : r < 1)
    (x : {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r}) :
    (subballEquiv hr1 x : H) = (x.1 : H) := by rfl
@[simp] theorem coe_subballEquiv_symm {r : ℝ} (hr1 : r < 1) (x : {x : H // ‖x‖ ≤ r}) :
    (((subballEquiv hr1).symm x : {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r}).1 : H) = (x : H) := by
  rfl
/-- `subballEquiv hr1` is `2`-Lipschitz from the Carathéodory metric to the norm metric. -/
theorem lipschitzWith_subballEquiv {r : ℝ} (hr1 : r < 1) :
    LipschitzWith 2 (subballEquiv (H := H) hr1) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat] using
      norm_sub_le_two_mul_poincareCaratheodoryDist_unitBall x.1.2 y.1.2
/-- `(subballEquiv hr1).symm` is `(1 - r ^ 2)⁻¹`-Lipschitz from the norm metric to the
Carathéodory metric for `0 ≤ r < 1`. -/
theorem lipschitzWith_subballEquiv_symm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    LipschitzWith ⟨(1 - r ^ 2)⁻¹, inv_nonneg.mpr (by nlinarith)⟩
      (subballEquiv (H := H) hr1).symm :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Subtype.dist_eq, CaratheodoryBall.dist_eq, coe_subballEquiv_symm, coe_subballEquiv_symm,
      Subtype.dist_eq, dist_eq_norm]
    change poincareCaratheodoryDist (Metric.ball (0 : H) 1) (x : H) (y : H) ≤
      (1 - r ^ 2)⁻¹ * ‖(x : H) - (y : H)‖
    rw [← div_eq_inv_mul]
    exact poincareCaratheodoryDist_unitBall_le_div_one_sub_sq hr0 hr1 x.2 y.2
/-- **Bi-Lipschitz uniform equivalence on `{‖x‖ ≤ r}` (`0 ≤ r < 1`)**: the Carathéodory–Poincaré
metric and the ambient norm induce uniformly equivalent metrics on closed subballs of radius
`r < 1`. -/
def subballUniformEquiv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} ≃ᵤ {x : H // ‖x‖ ≤ r} where
  toEquiv := subballEquiv hr1
  uniformContinuous_toFun := (lipschitzWith_subballEquiv hr1).uniformContinuous
  uniformContinuous_invFun := (lipschitzWith_subballEquiv_symm hr0 hr1).uniformContinuous
/-- On `{x : CaratheodoryBall H // ‖(x : H)‖ ≤ r}` (`0 ≤ r < 1`), inclusion into `H` is
`IsUniformInducing`. -/
theorem isUniformInducing_subball_coe {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsUniformInducing (fun x : {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} ↦ (x.1 : H)) :=
  (Isometry.of_dist_eq fun _ _ ↦ rfl : Isometry (Subtype.val : {x : H // ‖x‖ ≤ r} → H))
    |>.isUniformInducing.comp (subballUniformEquiv hr0 hr1).isUniformInducing

end MetricAndTopology

section Completeness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Every closed norm subball `{x : CaratheodoryBall H // ‖(x : H)‖ ≤ r}` (`0 ≤ r < 1`) is complete
in the Carathéodory–Poincaré metric when `H` is complete. -/
theorem completeSpace_subball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    CompleteSpace {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} := by
  have hclosed : IsClosed {x : H | ‖x‖ ≤ r} := isClosed_le continuous_norm continuous_const
  have : CompleteSpace {x : H // ‖x‖ ≤ r} := hclosed.completeSpace_coe
  exact (subballUniformEquiv (H := H) hr0 hr1).completeSpace_iff.mpr inferInstance
/-- **Completeness of the Hilbert ball under the Carathéodory–Poincaré metric**: when `H` is a
complex Hilbert space (`[CompleteSpace H]`), `CaratheodoryBall H` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (CaratheodoryBall H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨R, hR⟩ := hu.isBounded_range.subset_closedBall (0 : CaratheodoryBall H)
  let M : ℝ := max R 0
  let r : ℝ := Real.tanh M
  have hr0 : 0 ≤ r := Real.tanh_nonneg (le_max_right R 0)
  have hr1 : r < 1 := Real.tanh_lt_one M
  have hu_mem : ∀ n : ℕ, ‖(u n : H)‖ ≤ r := fun n ↦
    (dist_zero_le_iff_norm_le_tanh (u n) M).mp
      ((mem_closedBall.mp (hR (mem_range_self n))).trans (le_max_left R 0))
  let _ : CompleteSpace {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} := completeSpace_subball hr0 hr1
  let v : ℕ → {x : CaratheodoryBall H // ‖(x : H)‖ ≤ r} := fun n ↦ ⟨u n, hu_mem n⟩
  have hv_cauchy : CauchySeq v := by rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨L.1, continuous_subtype_val.tendsto L |>.comp hL⟩

end Completeness
end CaratheodoryBall

/-! ### Part 2: Group of biholomorphic automorphisms `Aut(B)` -/
/-- Group of biholomorphic automorphisms `Aut(B)` of the open unit ball `Metric.ball (0 : H) 1`
of a complex inner product space `H`. -/
structure HilbertBallAut (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    extends Metric.ball (0 : H) 1 ≃ Metric.ball (0 : H) 1 where
  /-- Complex differentiability of the zero-extended forward map on `Metric.ball (0 : H) 1`. -/
  differentiableOn_extend :
    DifferentiableOn ℂ
      (fun x : H ↦ @dite H (x ∈ Metric.ball (0 : H) 1) (Classical.propDecidable _)
        (fun hx ↦ (toEquiv ⟨x, hx⟩ : H)) (fun _ ↦ 0))
      (Metric.ball (0 : H) 1)
  /-- Complex differentiability of the zero-extended inverse map on `Metric.ball (0 : H) 1`. -/
  differentiableOn_symm_extend :
    DifferentiableOn ℂ
      (fun x : H ↦ @dite H (x ∈ Metric.ball (0 : H) 1) (Classical.propDecidable _)
        (fun hx ↦ (toEquiv.symm ⟨x, hx⟩ : H)) (fun _ ↦ 0))
      (Metric.ball (0 : H) 1)

namespace HilbertBallAut
section BasicGroupAndIsometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Function coercion of `HilbertBallAut H` as a self-map of `Metric.ball (0 : H) 1`. -/
instance instCoeFun :
    CoeFun (HilbertBallAut H) (fun _ ↦ Metric.ball (0 : H) 1 → Metric.ball (0 : H) 1) :=
  ⟨fun F ↦ F.toEquiv⟩
/-- Injectivity of the forgetful map `HilbertBallAut.toEquiv`. -/
theorem toEquiv_injective :
    Injective (HilbertBallAut.toEquiv :
      HilbertBallAut H → (Metric.ball (0 : H) 1 ≃ Metric.ball (0 : H) 1))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
/-- Two automorphisms of `Metric.ball (0 : H) 1` are equal if they agree pointwise in `H`. -/
@[ext] theorem ext {F G : HilbertBallAut H}
    (h : ∀ x : Metric.ball (0 : H) 1, (F x : H) = (G x : H)) : F = G :=
  toEquiv_injective (Equiv.ext fun x ↦ Subtype.ext (h x))
/-- Ambient extension of `F : HilbertBallAut H` to `H → H`, equal to `0` outside
`Metric.ball (0 : H) 1`. -/
noncomputable def extend (F : HilbertBallAut H) (x : H) : H :=
  @dite H (x ∈ Metric.ball (0 : H) 1) (Classical.propDecidable _)
    (fun hx ↦ (F ⟨x, hx⟩ : H)) (fun _ ↦ 0)
/-- Definitional unfolding of `HilbertBallAut.extend`. -/
theorem extend_def (F : HilbertBallAut H) (x : H) :
    F.extend x = @dite H (x ∈ Metric.ball (0 : H) 1) (Classical.propDecidable _)
      (fun hx ↦ (F ⟨x, hx⟩ : H)) (fun _ ↦ 0) := by rfl
/-- Pointwise evaluation of `F.extend` on `x ∈ Metric.ball (0 : H) 1`. -/
theorem extend_of_mem (F : HilbertBallAut H) {x : H} (hx : x ∈ Metric.ball (0 : H) 1) :
    F.extend x = (F ⟨x, hx⟩ : H) := by
  rw [extend_def, dite_eq_left_of_eq_true (eq_true hx)]
@[simp, grind =] theorem extend_coe (F : HilbertBallAut H) (x : Metric.ball (0 : H) 1) :
    F.extend x = (F x : H) :=
  F.extend_of_mem x.2
/-- `F.extend` maps `Metric.ball (0 : H) 1` into itself. -/
theorem mapsTo_extend (F : HilbertBallAut H) :
    MapsTo F.extend (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) := fun x hx ↦ by
  rw [extend_of_mem F hx]; exact (F ⟨x, hx⟩).2
/-- `F.extend` is complex differentiable on `Metric.ball (0 : H) 1`. -/
theorem differentiableOn_extend' (F : HilbertBallAut H) :
    DifferentiableOn ℂ F.extend (Metric.ball (0 : H) 1) :=
  F.differentiableOn_extend
/-- Inverse automorphism of `F : HilbertBallAut H`. -/
@[symm] def symm (F : HilbertBallAut H) : HilbertBallAut H where
  toEquiv := F.toEquiv.symm
  differentiableOn_extend := F.differentiableOn_symm_extend
  differentiableOn_symm_extend := by simpa using F.differentiableOn_extend
/-- Underlying equivalence of `F.symm` equals `F.toEquiv.symm`. -/
theorem symm_toEquiv (F : HilbertBallAut H) : F.symm.toEquiv = F.toEquiv.symm := by rfl
@[simp] theorem symm_symm (F : HilbertBallAut H) : F.symm.symm = F := by rfl
@[simp] theorem symm_apply_apply (F : HilbertBallAut H) (x : Metric.ball (0 : H) 1) :
    F.symm (F x) = x := F.toEquiv.symm_apply_apply x
@[simp] theorem apply_symm_apply (F : HilbertBallAut H) (x : Metric.ball (0 : H) 1) :
    F (F.symm x) = x := F.toEquiv.apply_symm_apply x
/-- Left-inverse relation between `F.symm.extend` and `F.extend` on `Metric.ball (0 : H) 1`. -/
theorem leftInvOn_extend (F : HilbertBallAut H) :
    LeftInvOn F.symm.extend F.extend (Metric.ball (0 : H) 1) := fun x hx ↦ by
  rw [extend_of_mem F hx, extend_coe, symm_apply_apply]
/-- Right-inverse relation between `F.symm.extend` and `F.extend` on `Metric.ball (0 : H) 1`. -/
theorem rightInvOn_extend (F : HilbertBallAut H) :
    RightInvOn F.symm.extend F.extend (Metric.ball (0 : H) 1) := fun x hx ↦ by
  rw [extend_of_mem F.symm hx, extend_coe, apply_symm_apply]
/-- `F.extend` is biholomorphic on `Metric.ball (0 : H) 1`. -/
theorem isBiholomorphicOn_extend (F : HilbertBallAut H) :
    Complex.IsBiholomorphicOn F.extend (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) :=
  Complex.IsBiholomorphicOn.of_inv F.differentiableOn_extend' F.symm.differentiableOn_extend'
    F.mapsTo_extend F.symm.mapsTo_extend F.leftInvOn_extend F.rightInvOn_extend
/-- Smart constructor building an element of `HilbertBallAut H` from mutually inverse holomorphic
self-maps `f, g : H → H` of `Metric.ball (0 : H) 1`. -/
def ofBiholomorphicOn {f g : H → H}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : H) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : H) 1))
    (hf_maps : MapsTo f (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hg_maps : MapsTo g (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hleft : LeftInvOn g f (Metric.ball (0 : H) 1))
    (hright : RightInvOn g f (Metric.ball (0 : H) 1)) : HilbertBallAut H where
  toEquiv :=
    { toFun := fun x ↦ ⟨f x.1, hf_maps x.2⟩
      invFun := fun y ↦ ⟨g y.1, hg_maps y.2⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.2)
      right_inv := fun y ↦ Subtype.ext (hright y.2) }
  differentiableOn_extend := hf.congr fun _ hx ↦ dite_eq_left_of_eq_true (eq_true hx)
  differentiableOn_symm_extend := hg.congr fun _ hx ↦ dite_eq_left_of_eq_true (eq_true hx)
@[simp, grind =] theorem ofBiholomorphicOn_coe_apply {f g : H → H}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : H) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : H) 1))
    (hf_maps : MapsTo f (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hg_maps : MapsTo g (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hleft : LeftInvOn g f (Metric.ball (0 : H) 1))
    (hright : RightInvOn g f (Metric.ball (0 : H) 1)) (x : Metric.ball (0 : H) 1) :
    (ofBiholomorphicOn hf hg hf_maps hg_maps hleft hright x : H) = f x := by rfl
@[simp] theorem ofBiholomorphicOn_symm {f g : H → H}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : H) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : H) 1))
    (hf_maps : MapsTo f (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hg_maps : MapsTo g (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1))
    (hleft : LeftInvOn g f (Metric.ball (0 : H) 1))
    (hright : RightInvOn g f (Metric.ball (0 : H) 1)) :
    (ofBiholomorphicOn hf hg hf_maps hg_maps hleft hright).symm =
      ofBiholomorphicOn hg hf hg_maps hf_maps hright hleft := by
  ext x; rfl
/-- Identity element of `HilbertBallAut H`. -/
instance instOne : One (HilbertBallAut H) where
  one := ofBiholomorphicOn differentiableOn_id differentiableOn_id (mapsTo_id _) (mapsTo_id _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Group multiplication `(F * G) x = F (G x)` on `HilbertBallAut H`. -/
instance instMul : Mul (HilbertBallAut H) where
  mul F G :=
    { toEquiv := G.toEquiv.trans F.toEquiv
      differentiableOn_extend :=
        (F.differentiableOn_extend'.comp G.differentiableOn_extend' G.mapsTo_extend).congr
          fun x hx ↦ by
            rw [dite_eq_left_of_eq_true (eq_true hx), Function.comp_apply, extend_of_mem G hx,
              extend_coe]; rfl
      differentiableOn_symm_extend :=
        (G.symm.differentiableOn_extend'.comp F.symm.differentiableOn_extend'
          F.symm.mapsTo_extend).congr fun x hx ↦ by
            rw [dite_eq_left_of_eq_true (eq_true hx), Function.comp_apply, extend_of_mem F.symm hx,
              extend_coe]; rfl }
/-- Group inversion `F⁻¹ = F.symm` on `HilbertBallAut H`. -/
instance instInv : Inv (HilbertBallAut H) := ⟨symm⟩
@[simp, grind =] theorem one_apply (x : Metric.ball (0 : H) 1) : (1 : HilbertBallAut H) x = x := by
  ext; rfl
@[simp, grind =] theorem mul_apply (F G : HilbertBallAut H) (x : Metric.ball (0 : H) 1) :
    (F * G) x = F (G x) := rfl
@[simp, grind =] theorem inv_apply (F : HilbertBallAut H) (x : Metric.ball (0 : H) 1) :
    F⁻¹ x = F.symm x := rfl
/-- Inversion on `HilbertBallAut H` agrees with `HilbertBallAut.symm`. -/
theorem inv_eq_symm (F : HilbertBallAut H) : F⁻¹ = F.symm := rfl
/-- Group structure on `HilbertBallAut H` under composition. -/
instance instGroup : Group (HilbertBallAut H) where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel F := by ext x; simp
/-- Canonical action of `HilbertBallAut H` on `Metric.ball (0 : H) 1`. -/
instance instMulActionBall : MulAction (HilbertBallAut H) (Metric.ball (0 : H) 1) where
  smul F x := F x
  one_smul _ := one_apply _
  mul_smul _ _ _ := rfl
@[simp] theorem smul_ball_eq (F : HilbertBallAut H) (x : Metric.ball (0 : H) 1) : F • x = F x := rfl
/-- **Every biholomorphic automorphism of `Metric.ball (0 : H) 1` is an isometry** for the
Carathéodory–Poincaré metric `poincareCaratheodoryDist`. -/
theorem poincareCaratheodoryDist_eq (F : HilbertBallAut H) (x y : Metric.ball (0 : H) 1) :
    poincareCaratheodoryDist (Metric.ball (0 : H) 1) (F x : H) (F y : H) =
      poincareCaratheodoryDist (Metric.ball (0 : H) 1) (x : H) (y : H) := by
  rw [← F.extend_coe x, ← F.extend_coe y]
  exact poincareCaratheodoryDist_unitBall_of_isBiholomorphicOn
    F.isBiholomorphicOn_extend x.2 y.2
/-- Induced `IsometryEquiv` of `CaratheodoryBall H` from `F : HilbertBallAut H`. -/
noncomputable def toCaratheodoryIsometryEquiv (F : HilbertBallAut H) :
    CaratheodoryBall H ≃ᵢ CaratheodoryBall H where
  toEquiv := CaratheodoryBall.equivSubtype.trans
    (F.toEquiv.trans CaratheodoryBall.equivSubtype.symm)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦
    F.poincareCaratheodoryDist_eq ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
@[simp] theorem coe_toCaratheodoryIsometryEquiv_apply (F : HilbertBallAut H)
    (x : CaratheodoryBall H) :
    (F.toCaratheodoryIsometryEquiv x : H) = (F ⟨x.1, x.2⟩ : H) := by rfl
/-- Every `F : HilbertBallAut H` acts as a metric `Isometry` on `CaratheodoryBall H`. -/
theorem isometry_toCaratheodory (F : HilbertBallAut H) :
    Isometry F.toCaratheodoryIsometryEquiv :=
  F.toCaratheodoryIsometryEquiv.isometry

end BasicGroupAndIsometry
end HilbertBallAut

/-! ### Part 2B: Operators `T_{x_0}`, Möbius maps `f_{x_0}`, and domain `B_{x_0}` -/

section MoebiusDomain
variable {H : Type*} [NormedAddCommGroup H]
/-- Maximal open ball domain `B_{x_0} = {x : H | ‖x‖ * ‖x₀‖ < 1}` on which the Möbius map `f_{x_0}`
is holomorphic (`= H` when `x₀ = 0`, and `{x : H | ‖x‖ < 1 / ‖x₀‖}` when `x₀ ≠ 0`). -/
def hilbertBallMoebiusDomain (x₀ : H) : Set H := {x : H | ‖x‖ * ‖x₀‖ < 1}
/-- Definitional unfolding of `InnerProductSpace.hilbertBallMoebiusDomain`. -/
theorem hilbertBallMoebiusDomain_def (x₀ : H) :
    hilbertBallMoebiusDomain x₀ = {x : H | ‖x‖ * ‖x₀‖ < 1} := by rfl
@[simp, grind =] theorem mem_hilbertBallMoebiusDomain_iff {x₀ x : H} :
    x ∈ hilbertBallMoebiusDomain x₀ ↔ ‖x‖ * ‖x₀‖ < 1 := by rfl
/-- When `x₀ ≠ 0`, `hilbertBallMoebiusDomain x₀ = {x : H | ‖x‖ < 1 / ‖x₀‖}`. -/
theorem hilbertBallMoebiusDomain_eq_of_ne_zero {x₀ : H} (hx₀ : x₀ ≠ 0) :
    hilbertBallMoebiusDomain x₀ = {x : H | ‖x‖ < 1 / ‖x₀‖} := by
  ext x
  simp only [mem_hilbertBallMoebiusDomain_iff, Set.mem_ofPred_eq,
    lt_div_iff₀ (norm_pos_iff.mpr hx₀)]
@[simp] theorem hilbertBallMoebiusDomain_zero : hilbertBallMoebiusDomain (0 : H) = Set.univ := by
  ext x; simp
/-- `hilbertBallMoebiusDomain x₀` is an open subset of `H`. -/
theorem isOpen_hilbertBallMoebiusDomain (x₀ : H) : IsOpen (hilbertBallMoebiusDomain x₀) :=
  isOpen_lt (continuous_norm.mul continuous_const) continuous_const
/-- When `‖x₀‖ ≤ 1`, the open unit ball `Metric.ball (0 : H) 1` is contained in `B_{x_0}`. -/
theorem ball_subset_hilbertBallMoebiusDomain {x₀ : H} (hx₀ : ‖x₀‖ ≤ 1) :
    Metric.ball (0 : H) 1 ⊆ hilbertBallMoebiusDomain x₀ := fun x hx ↦ by
  rw [mem_ball_zero_iff] at hx
  rw [mem_hilbertBallMoebiusDomain_iff]
  calc ‖x‖ * ‖x₀‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hx₀ (norm_nonneg x)
    _ < 1 := by linarith

end MoebiusDomain

section MoebiusAndUnitary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The continuous `ℂ`-linear operator
`T_{x_0}(x) = (⟪x₀, x⟫_ℂ / (1 + √(1 - ‖x₀‖ ^ 2))) • x₀ + √(1 - ‖x₀‖ ^ 2) • x` on `H`. -/
noncomputable def hilbertBallLinOp (x₀ : H) : H →L[ℂ] H :=
  ((1 + Real.sqrt (1 - ‖x₀‖ ^ 2) : ℝ) : ℂ)⁻¹ • (innerSL ℂ x₀).smulRight x₀ +
    (Real.sqrt (1 - ‖x₀‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ H
/-- Definitional unfolding of `InnerProductSpace.hilbertBallLinOp`. -/
theorem hilbertBallLinOp_def (x₀ : H) :
    hilbertBallLinOp x₀ =
      ((1 + Real.sqrt (1 - ‖x₀‖ ^ 2) : ℝ) : ℂ)⁻¹ • (innerSL ℂ x₀).smulRight x₀ +
        (Real.sqrt (1 - ‖x₀‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ H := by rfl
@[simp, grind =] theorem hilbertBallLinOp_apply (x₀ x : H) :
    hilbertBallLinOp x₀ x =
      (inner ℂ x₀ x / (1 + (Real.sqrt (1 - ‖x₀‖ ^ 2) : ℂ))) • x₀ +
        (Real.sqrt (1 - ‖x₀‖ ^ 2) : ℂ) • x := by
  simp [hilbertBallLinOp_def, smul_smul, inv_mul_eq_div]
@[simp] theorem hilbertBallLinOp_zero : hilbertBallLinOp (0 : H) = ContinuousLinearMap.id ℂ H := by
  ext x; simp
@[simp] theorem hilbertBallLinOp_neg (x₀ : H) : hilbertBallLinOp (-x₀) = hilbertBallLinOp x₀ := by
  ext x; simp [hilbertBallLinOp_apply, neg_div, neg_smul, smul_neg]
/-- For `‖x₀‖ ≤ 1`, `T_{x_0}(x_0) = x_0`. -/
theorem hilbertBallLinOp_self {x₀ : H} (hx₀ : ‖x₀‖ ≤ 1) :
    hilbertBallLinOp x₀ x₀ = x₀ := by
  rw [hilbertBallLinOp_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  set s : ℝ := Real.sqrt (1 - ‖x₀‖ ^ 2)
  have hs_nn : 0 ≤ 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
  have hs_pos : 0 < 1 + s := by dsimp only [s]; positivity
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast hs_pos.ne'
  rw [← add_smul]
  have hcoef : (((‖x₀‖ : ℂ) ^ 2) / (1 + (s : ℂ)) + (s : ℂ)) = 1 := by
    have hsq : s ^ 2 = 1 - ‖x₀‖ ^ 2 := Real.sq_sqrt hs_nn
    rw [div_add', div_eq_one_iff_eq h1s_ne]
    · exact_mod_cast (by nlinarith : ‖x₀‖ ^ 2 + s * (1 + s) = 1 + s)
    · exact h1s_ne
  rw [hcoef, one_smul]
/-- On the orthogonal complement `{x | ⟪x₀, x⟫_ℂ = 0}`, `T_{x_0}` acts as scalar multiplication by
`√(1 - ‖x₀‖ ^ 2)`. -/
theorem hilbertBallLinOp_of_inner_eq_zero {x₀ x : H} (h : inner ℂ x₀ x = 0) :
    hilbertBallLinOp x₀ x = (Real.sqrt (1 - ‖x₀‖ ^ 2) : ℂ) • x := by
  simp [h]
/-- Franzoni–Vesentini Möbius map `f_{x_0}(x) = T_{x_0}((x - x₀) / (1 - ⟪x₀, x⟫_ℂ))` on `H`. -/
noncomputable def hilbertBallMoebius (x₀ x : H) : H :=
  hilbertBallLinOp x₀ ((1 - inner ℂ x₀ x)⁻¹ • (x - x₀))
/-- Definitional unfolding of `InnerProductSpace.hilbertBallMoebius`. -/
theorem hilbertBallMoebius_def (x₀ x : H) :
    hilbertBallMoebius x₀ x = hilbertBallLinOp x₀ ((1 - inner ℂ x₀ x)⁻¹ • (x - x₀)) := by rfl
/-- Scalar-factored evaluation of `InnerProductSpace.hilbertBallMoebius`. -/
theorem hilbertBallMoebius_apply (x₀ x : H) :
    hilbertBallMoebius x₀ x = (1 - inner ℂ x₀ x)⁻¹ • hilbertBallLinOp x₀ (x - x₀) := by
  rw [hilbertBallMoebius_def, map_smul]
/-- **Relation to Rudin's involutive Möbius map**: for `x₀ ∈ Metric.ball (0 : H) 1` and all `x : H`,
`hilbertBallMoebius x₀ x = -Complex.unitBallMobius x₀ x`. -/
theorem hilbertBallMoebius_eq_neg_unitBallMobius {x₀ : H}
    (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) (x : H) :
    hilbertBallMoebius x₀ x = -Complex.unitBallMobius x₀ x := by
  by_cases hx₀0 : x₀ = 0
  · subst hx₀0; simp [hilbertBallMoebius_def]
  · rw [mem_ball_zero_iff] at hx₀
    rw [hilbertBallMoebius_apply, Complex.unitBallMobius_of_ne_zero hx₀0, ← smul_neg]
    congr 1
    rw [map_sub, hilbertBallLinOp_self hx₀.le, hilbertBallLinOp_apply]
    set s : ℝ := Real.sqrt (1 - ‖x₀‖ ^ 2)
    have hs_nn : 0 ≤ 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
    have ha_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀0)
    have h1s_pos : 0 < 1 + s := by dsimp only [s]; positivity
    have ha2_ne : (‖x₀‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have h1s_ne : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast h1s_pos.ne'
    have hprod : (1 - (s : ℂ)) * (1 + (s : ℂ)) = (‖x₀‖ ^ 2 : ℂ) := by
      have hr : (1 - s) * (1 + s) = ‖x₀‖ ^ 2 := by nlinarith [Real.sq_sqrt hs_nn]
      exact_mod_cast hr
    set c : ℂ := inner ℂ x₀ x
    have hcoef : c / (1 + (s : ℂ)) = c / (‖x₀‖ ^ 2 : ℂ) - (s : ℂ) * (c / (‖x₀‖ ^ 2 : ℂ)) := by
      rw [show c / (‖x₀‖ ^ 2 : ℂ) - (s : ℂ) * (c / (‖x₀‖ ^ 2 : ℂ)) =
        (c * (1 - (s : ℂ))) / (‖x₀‖ ^ 2 : ℂ) by ring,
        div_eq_div_iff h1s_ne ha2_ne, ← hprod]; ring
    rw [hcoef, sub_smul, smul_sub, smul_smul]; abel
@[simp] theorem hilbertBallMoebius_zero_left (x : H) : hilbertBallMoebius (0 : H) x = x := by
  simp [hilbertBallMoebius_def]
@[simp] theorem hilbertBallMoebius_self (x₀ : H) : hilbertBallMoebius x₀ x₀ = 0 := by
  simp [hilbertBallMoebius_def]
@[simp] theorem hilbertBallMoebius_zero_right {x₀ : H} (hx₀ : ‖x₀‖ ≤ 1) :
    hilbertBallMoebius x₀ 0 = -x₀ := by
  rw [hilbertBallMoebius_apply, inner_zero_right, sub_zero, inv_one, one_smul, zero_sub, map_neg,
    hilbertBallLinOp_self hx₀]
@[simp] theorem hilbertBallMoebius_neg_neg (x₀ x : H) :
    hilbertBallMoebius (-x₀) (-x) = -hilbertBallMoebius x₀ x := by
  rw [hilbertBallMoebius_apply, hilbertBallMoebius_apply, inner_neg_left, inner_neg_right, neg_neg,
    hilbertBallLinOp_neg, show -x - -x₀ = -(x - x₀) by abel, map_neg, smul_neg]
private lemma one_sub_inner_ne_zero_of_mem_domain {x₀ x : H}
    (hx : x ∈ hilbertBallMoebiusDomain x₀) : 1 - inner ℂ x₀ x ≠ 0 := by
  intro h0
  have heq : inner ℂ x₀ x = 1 := (sub_eq_zero.mp h0).symm
  have h1 : (1 : ℝ) = ‖inner ℂ x₀ x‖ := by rw [heq, norm_one]
  have h2 : ‖inner ℂ x₀ x‖ ≤ ‖x‖ * ‖x₀‖ := by rw [mul_comm]; exact norm_inner_le_norm x₀ x
  linarith [mem_hilbertBallMoebiusDomain_iff.mp hx]
/-- `hilbertBallMoebius x₀` is holomorphic on `hilbertBallMoebiusDomain x₀` (`B_{x_0}`). -/
theorem differentiableOn_hilbertBallMoebius (x₀ : H) :
    DifferentiableOn ℂ (hilbertBallMoebius x₀) (hilbertBallMoebiusDomain x₀) := by
  have heq : hilbertBallMoebius x₀ = fun x ↦
      hilbertBallLinOp x₀ ((1 - innerSL ℂ x₀ x)⁻¹ • (x - x₀)) := by ext x; rfl
  rw [heq]
  refine (hilbertBallLinOp x₀).differentiable.comp_differentiableOn ?_
  refine (((differentiableOn_const (1 : ℂ)).sub
    (innerSL ℂ x₀).differentiable.differentiableOn).inv
    fun _ hx ↦ one_sub_inner_ne_zero_of_mem_domain hx).smul
    (differentiableOn_id.sub (differentiableOn_const x₀))
/-- For `x₀ ∈ Metric.ball (0 : H) 1`, `hilbertBallMoebius x₀` is holomorphic on
`Metric.ball (0 : H) 1`. -/
theorem differentiableOn_hilbertBallMoebius_ball {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    DifferentiableOn ℂ (hilbertBallMoebius x₀) (Metric.ball (0 : H) 1) :=
  (differentiableOn_hilbertBallMoebius x₀).mono
    (ball_subset_hilbertBallMoebiusDomain (mem_ball_zero_iff.mp hx₀).le)
/-- For `x₀ ∈ Metric.ball (0 : H) 1`, `hilbertBallMoebius x₀` maps `Metric.ball (0 : H) 1` into
itself. -/
theorem mapsTo_hilbertBallMoebius_ball {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    MapsTo (hilbertBallMoebius x₀) (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) := fun x hx ↦ by
  rw [hilbertBallMoebius_eq_neg_unitBallMobius hx₀ x, mem_ball_zero_iff, norm_neg]
  exact mem_ball_zero_iff.mp (Complex.mapsTo_unitBallMobius hx₀ hx)
/-- Inverse law `f_{-x₀}(f_{x₀}(x)) = x` on `Metric.ball (0 : H) 1`. -/
@[simp] theorem hilbertBallMoebius_neg_apply {x₀ x : H}
    (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) (hx : x ∈ Metric.ball (0 : H) 1) :
    hilbertBallMoebius (-x₀) (hilbertBallMoebius x₀ x) = x := by
  rw [hilbertBallMoebius_eq_neg_unitBallMobius hx₀ x, hilbertBallMoebius_neg_neg,
    hilbertBallMoebius_eq_neg_unitBallMobius hx₀, neg_neg,
    Complex.unitBallMobius_unitBallMobius hx₀ hx]
/-- Inverse law `f_{x₀}(f_{-x₀}(x)) = x` on `Metric.ball (0 : H) 1`. -/
@[simp] theorem hilbertBallMoebius_apply_neg {x₀ x : H}
    (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) (hx : x ∈ Metric.ball (0 : H) 1) :
    hilbertBallMoebius x₀ (hilbertBallMoebius (-x₀) x) = x := by
  have hnx₀ : -x₀ ∈ Metric.ball (0 : H) 1 := by simpa using hx₀
  simpa using hilbertBallMoebius_neg_apply hnx₀ hx
/-- Bundled Möbius automorphism `f_{x_0} ∈ Aut(B)` for `x₀ ∈ Metric.ball (0 : H) 1`. -/
noncomputable def hilbertBallMoebiusAut {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    HilbertBallAut H :=
  have hnx₀ : -x₀ ∈ Metric.ball (0 : H) 1 := by simpa using hx₀
  HilbertBallAut.ofBiholomorphicOn
    (differentiableOn_hilbertBallMoebius_ball hx₀) (differentiableOn_hilbertBallMoebius_ball hnx₀)
    (mapsTo_hilbertBallMoebius_ball hx₀) (mapsTo_hilbertBallMoebius_ball hnx₀)
    (fun _ hx ↦ hilbertBallMoebius_neg_apply hx₀ hx)
    (fun _ hx ↦ hilbertBallMoebius_apply_neg hx₀ hx)
@[simp, grind =] theorem hilbertBallMoebiusAut_coe_apply {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1)
    (x : Metric.ball (0 : H) 1) :
    (hilbertBallMoebiusAut hx₀ x : H) = hilbertBallMoebius x₀ x := by rfl
@[simp] theorem hilbertBallMoebiusAut_inv {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    (hilbertBallMoebiusAut hx₀)⁻¹ =
      hilbertBallMoebiusAut (by simpa using hx₀ : -x₀ ∈ Metric.ball (0 : H) 1) := by
  ext x; rfl
@[simp] theorem hilbertBallMoebiusAut_apply_self {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    hilbertBallMoebiusAut hx₀ ⟨x₀, hx₀⟩ = ⟨0, mem_ball_self zero_lt_one⟩ := by
  ext; simp
/-- Evaluation of `hilbertBallMoebiusAut hx₀` at the origin equals `-x₀`. -/
theorem hilbertBallMoebiusAut_apply_zero {x₀ : H} (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) :
    (hilbertBallMoebiusAut hx₀ ⟨0, mem_ball_self zero_lt_one⟩ : H) = -x₀ := by
  simp [(mem_ball_zero_iff.mp hx₀).le]
/-- Bundled automorphism of `Metric.ball (0 : H) 1` induced by a surjective `ℂ`-linear isometry
`L : H ≃ₗᵢ[ℂ] H`. -/
def hilbertBallLinearIsometryAut (L : H ≃ₗᵢ[ℂ] H) : HilbertBallAut H :=
  HilbertBallAut.ofBiholomorphicOn
    L.toContinuousLinearEquiv.differentiable.differentiableOn
    L.symm.toContinuousLinearEquiv.differentiable.differentiableOn
    (fun z hz ↦ by rw [mem_ball_zero_iff] at hz ⊢; simpa using hz)
    (fun z hz ↦ by rw [mem_ball_zero_iff] at hz ⊢; simpa using hz)
    (fun z _ ↦ L.symm_apply_apply z) (fun z _ ↦ L.apply_symm_apply z)
@[simp, grind =] theorem hilbertBallLinearIsometryAut_coe_apply (L : H ≃ₗᵢ[ℂ] H)
    (x : Metric.ball (0 : H) 1) :
    (hilbertBallLinearIsometryAut L x : H) = L x := by rfl
/-- **Transitivity of `HilbertBallAut H` on `Metric.ball (0 : H) 1`**: for any points `x, y` in the
open unit ball, there exists `F : HilbertBallAut H` mapping `x` to `y`. -/
theorem HilbertBallAut.exists_apply_eq (x y : Metric.ball (0 : H) 1) :
    ∃ F : HilbertBallAut H, F x = y :=
  ⟨(hilbertBallMoebiusAut y.2)⁻¹ * hilbertBallMoebiusAut x.2,
    Subtype.ext (by simp [(mem_ball_zero_iff.mp y.2).le])⟩
/-- `HilbertBallAut H` acts pretransitively on `Metric.ball (0 : H) 1`. -/
instance HilbertBallAut.instIsPretransitive :
    MulAction.IsPretransitive (HilbertBallAut H) (Metric.ball (0 : H) 1) where
  exists_smul_eq := HilbertBallAut.exists_apply_eq
/-- **Cartan linearity on the complex inner-product unit ball**: every origin-fixing automorphism
`G : HilbertBallAut H` restricts a surjective `ℂ`-linear isometry `L : H ≃ₗᵢ[ℂ] H`. -/
theorem HilbertBallAut.exists_linearIsometryEquiv_of_apply_zero (G : HilbertBallAut H)
    (hG0 : (G ⟨0, mem_ball_self zero_lt_one⟩ : H) = 0) :
    ∃ L : H ≃ₗᵢ[ℂ] H, G = hilbertBallLinearIsometryAut L := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have h0 : (0 : H) ∈ Metric.ball (0 : H) 1 := mem_ball_self zero_lt_one
  set f : H → H := G.extend
  set g : H → H := G.symm.extend
  have hf : DifferentiableOn ℂ f (Metric.ball (0 : H) 1) := G.differentiableOn_extend'
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : H) 1) := G.symm.differentiableOn_extend'
  have hf_maps : MapsTo f (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) := G.mapsTo_extend
  have hg_maps : MapsTo g (Metric.ball (0 : H) 1) (Metric.ball (0 : H) 1) := G.symm.mapsTo_extend
  have hleft : LeftInvOn g f (Metric.ball (0 : H) 1) := G.leftInvOn_extend
  have hright : RightInvOn g f (Metric.ball (0 : H) 1) := G.rightInvOn_extend
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [G.extend_of_mem h0]; exact hG0
  have hg0 : g 0 = 0 := by have h := hleft h0; rwa [hf0] at h
  have hnorm_eq : ∀ z ∈ Metric.ball (0 : H) 1, ‖f z‖ = ‖z‖ := fun z hz ↦ by
    have hle1 : ‖f z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hf
      (fun w hw ↦ ball_subset_closedBall (hf_maps hw)) hf0 (mem_ball_zero_iff.mp hz)
    have hle2 : ‖g (f z)‖ ≤ ‖f z‖ := Complex.norm_le_norm_of_mapsTo_ball hg
      (fun w hw ↦ ball_subset_closedBall (hg_maps hw)) hg0 (mem_ball_zero_iff.mp (hf_maps hz))
    rw [hleft hz] at hle2; exact le_antisymm hle1 hle2
  have hlin : ∀ z ∈ Metric.ball (0 : H) 1, f z = fderiv ℂ f 0 z := fun z₀ hz₀ ↦ by
    rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
    · simp [hf0]
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    let R₁ : ℝ := 1 / ‖z₀‖
    have hR₁_gt_one : 1 < R₁ := (one_lt_div hz₀_pos).mpr hz₀_lt
    have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁_gt_one
    let φ : ℂ → H := fun ζ ↦ f (ζ • z₀)
    have hφ_maps_ball : MapsTo (fun ζ : ℂ ↦ ζ • z₀) (Metric.ball (0 : ℂ) R₁)
        (Metric.ball (0 : H) 1) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff] at hζ ⊢; rwa [norm_smul, ← lt_div_iff₀ hz₀_pos]
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R₁) :=
      hf.comp (differentiable_id.smul_const z₀).differentiableOn hφ_maps_ball
    have hφ0 : φ 0 = 0 := by simp [φ, hf0]
    have hφ_maps_cl : MapsTo φ (Metric.ball (0 : ℂ) R₁) (Metric.closedBall (φ 0) 1) := by
      rw [hφ0]; exact fun ζ hζ ↦ ball_subset_closedBall (hf_maps (hφ_maps_ball hζ))
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [mem_ball_zero_iff, norm_one]; exact hR₁_gt_one
    have hdslope : dslope φ 0 1 = f z₀ := by
      rw [dslope_of_ne _ one_ne_zero, slope_def_module, hφ0]; simp [φ]
    have hdslope_norm : ‖dslope φ 0 1‖ = 1 / R₁ := by
      rw [hdslope, hnorm_eq z₀ hz₀]; dsimp only [R₁]; rw [one_div_one_div]
    have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
      hφ_diff hφ_maps_cl h1_mem hdslope_norm
    have hev : φ =ᶠ[𝓝 0] (fun ζ : ℂ ↦ ζ • f z₀) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR₁_pos] with ζ hζ
      simpa [hφ0, hdslope] using haff hζ
    have hd1 : HasDerivAt φ (f z₀) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const (f z₀)).congr_of_eventuallyEq
        hev
    have hd2 : HasDerivAt φ (fderiv ℂ f 0 z₀) 0 := by
      have hf_at : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • z₀) := by
        rw [zero_smul]; exact (hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasFDerivAt
      have hsmul : HasDerivAt (fun ζ : ℂ ↦ ζ • z₀) z₀ (0 : ℂ) := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℂ)).smul_const z₀
      exact hf_at.comp_hasDerivAt (0 : ℂ) hsmul
    exact hd1.unique hd2
  let eL : H ≃L[ℂ] H :=
    Complex.fderivEquivOfOpen isOpen_ball isOpen_ball hf_maps hg_maps hleft hright hf hg h0
  have heL_norm : ∀ v : H, ‖eL v‖ = ‖v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let c : ℝ := (2 * ‖v‖)⁻¹
    have hc_pos : 0 < c := by positivity
    have hcv_mem : (c : ℂ) • v ∈ Metric.ball (0 : H) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      dsimp only [c]; field_simp; norm_num
    have h1 : ‖eL ((c : ℂ) • v)‖ = ‖(c : ℂ) • v‖ := by
      rw [Complex.fderivEquivOfOpen_apply, ← hlin _ hcv_mem, hnorm_eq _ hcv_mem]
    rw [map_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le] at h1
    exact mul_left_cancel₀ hc_pos.ne' h1
  refine ⟨{ toLinearEquiv := eL.toLinearEquiv, norm_map' := heL_norm }, ?_⟩
  ext z
  change (G z : H) = eL z.1
  rw [← G.extend_coe z, Complex.fderivEquivOfOpen_apply]
  exact hlin z.1 z.2

end MoebiusAndUnitary

section CompleteHilbertSpaceAut
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Bundled unitary automorphism of `Metric.ball (0 : H) 1` induced by `U : unitary (H →L[ℂ] H)` on
a complex Hilbert space `H`. -/
noncomputable def hilbertBallUnitaryAut (U : unitary (H →L[ℂ] H)) : HilbertBallAut H :=
  hilbertBallLinearIsometryAut (Unitary.linearIsometryEquiv U)
/-- Definitional unfolding of `InnerProductSpace.hilbertBallUnitaryAut`. -/
theorem hilbertBallUnitaryAut_def (U : unitary (H →L[ℂ] H)) :
    hilbertBallUnitaryAut U = hilbertBallLinearIsometryAut (Unitary.linearIsometryEquiv U) := by rfl
@[simp, grind =] theorem hilbertBallUnitaryAut_coe_apply (U : unitary (H →L[ℂ] H))
    (x : Metric.ball (0 : H) 1) :
    (hilbertBallUnitaryAut U x : H) = (U : H →L[ℂ] H) x := by rfl
@[simp] theorem hilbertBallUnitaryAut_one :
    hilbertBallUnitaryAut (1 : unitary (H →L[ℂ] H)) = 1 := by ext x; rfl
@[simp] theorem hilbertBallUnitaryAut_mul (U V : unitary (H →L[ℂ] H)) :
    hilbertBallUnitaryAut (U * V) = hilbertBallUnitaryAut U * hilbertBallUnitaryAut V := by
  ext x; rfl
@[simp] theorem hilbertBallUnitaryAut_inv (U : unitary (H →L[ℂ] H)) :
    hilbertBallUnitaryAut U⁻¹ = (hilbertBallUnitaryAut U)⁻¹ :=
  mul_left_cancel (by
    rw [← hilbertBallUnitaryAut_mul, mul_inv_cancel, hilbertBallUnitaryAut_one, mul_inv_cancel])
/-- `hilbertBallUnitaryAut` is injective on `unitary (H →L[ℂ] H)`. -/
theorem hilbertBallUnitaryAut_injective :
    Injective (hilbertBallUnitaryAut (H := H)) := fun U V hUV ↦ by
  ext v
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℝ := (2 * ‖v‖)⁻¹
  have hc_pos : 0 < c := by positivity
  have hcv : (c : ℂ) • v ∈ Metric.ball (0 : H) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]; field_simp; norm_num
  have happ : (hilbertBallUnitaryAut U ⟨(c : ℂ) • v, hcv⟩ : H) =
      (hilbertBallUnitaryAut V ⟨(c : ℂ) • v, hcv⟩ : H) := by rw [hUV]
  simp only [hilbertBallUnitaryAut_coe_apply, map_smul] at happ
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hc_pos.ne') happ
/-- Every origin-fixing automorphism `G : HilbertBallAut H` on a complex Hilbert space is of the
form `hilbertBallUnitaryAut U` for some unitary operator `U : unitary (H →L[ℂ] H)`. -/
theorem HilbertBallAut.exists_unitary_of_apply_zero (G : HilbertBallAut H)
    (hG0 : (G ⟨0, mem_ball_self zero_lt_one⟩ : H) = 0) :
    ∃ U : unitary (H →L[ℂ] H), G = hilbertBallUnitaryAut U := by
  obtain ⟨L, rfl⟩ := G.exists_linearIsometryEquiv_of_apply_zero hG0
  refine ⟨Unitary.linearIsometryEquiv.symm L, ?_⟩
  rw [hilbertBallUnitaryAut_def, MulEquiv.apply_symm_apply]
/-- **Franzoni–Vesentini characterization of `Aut(B)`**: on a complex Hilbert space `H`, every
biholomorphic automorphism `F : HilbertBallAut H` of `Metric.ball (0 : H) 1` factors as
`hilbertBallUnitaryAut U * hilbertBallMoebiusAut hx₀` for some `x₀ ∈ Metric.ball (0 : H) 1` and
some unitary operator `U : unitary (H →L[ℂ] H)`. -/
theorem HilbertBallAut.exists_unitary_mul_moebius (F : HilbertBallAut H) :
    ∃ (x₀ : H) (hx₀ : x₀ ∈ Metric.ball (0 : H) 1) (U : unitary (H →L[ℂ] H)),
      F = hilbertBallUnitaryAut U * hilbertBallMoebiusAut hx₀ := by
  let b₀ : Metric.ball (0 : H) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let p : Metric.ball (0 : H) 1 := F⁻¹ b₀
  let x₀ : H := p.1
  have hx₀ : x₀ ∈ Metric.ball (0 : H) 1 := p.2
  let G : HilbertBallAut H := F * (hilbertBallMoebiusAut hx₀)⁻¹
  have hmoeb_inv : (hilbertBallMoebiusAut hx₀)⁻¹ b₀ = p := by
    rw [HilbertBallAut.inv_apply]
    have h := (hilbertBallMoebiusAut hx₀).symm_apply_apply p
    rwa [show p = ⟨x₀, hx₀⟩ from rfl, hilbertBallMoebiusAut_apply_self] at h
  have hG0 : (G b₀ : H) = 0 := by
    change (F ((hilbertBallMoebiusAut hx₀)⁻¹ b₀) : H) = 0
    rw [hmoeb_inv]
    change (F (F.symm b₀) : H) = 0
    rw [F.apply_symm_apply]
  obtain ⟨U, hU⟩ := G.exists_unitary_of_apply_zero hG0
  refine ⟨x₀, hx₀, U, ?_⟩
  calc F = G * hilbertBallMoebiusAut hx₀ := by
          dsimp only [G]; exact (inv_mul_cancel_right F (hilbertBallMoebiusAut hx₀)).symm
    _ = hilbertBallUnitaryAut U * hilbertBallMoebiusAut hx₀ := by rw [hU]
/-- **Uniqueness in the Franzoni–Vesentini factorization**: two factorizations
`U₁ ∘ f_{x₁}` and `U₂ ∘ f_{x₂}` define the same automorphism of `Metric.ball (0 : H) 1` if and only
if `U₁ = U₂` and `x₁ = x₂`. -/
theorem HilbertBallAut.unitary_mul_moebius_eq_iff {x₁ x₂ : H}
    {hx₁ : x₁ ∈ Metric.ball (0 : H) 1} {hx₂ : x₂ ∈ Metric.ball (0 : H) 1}
    {U₁ U₂ : unitary (H →L[ℂ] H)} :
    hilbertBallUnitaryAut U₁ * hilbertBallMoebiusAut hx₁ =
      hilbertBallUnitaryAut U₂ * hilbertBallMoebiusAut hx₂ ↔ U₁ = U₂ ∧ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hU, hx⟩ ↦ by subst hx; rw [hU]⟩
  let b₀ : Metric.ball (0 : H) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hinv_eq : (hilbertBallUnitaryAut U₁ * hilbertBallMoebiusAut hx₁)⁻¹ b₀ =
      (hilbertBallUnitaryAut U₂ * hilbertBallMoebiusAut hx₂)⁻¹ b₀ := by rw [h]
  have heval : ∀ {x : H} (hx : x ∈ Metric.ball (0 : H) 1) (U : unitary (H →L[ℂ] H)),
      ((hilbertBallUnitaryAut U * hilbertBallMoebiusAut hx)⁻¹ b₀ : H) = x := fun {x} hx U ↦ by
    rw [mul_inv_rev, HilbertBallAut.mul_apply, ← hilbertBallUnitaryAut_inv]
    have hub₀ : hilbertBallUnitaryAut U⁻¹ b₀ = b₀ :=
      Subtype.ext ((hilbertBallUnitaryAut_coe_apply U⁻¹ b₀).trans
        (map_zero ((U⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)))
    rw [hub₀, HilbertBallAut.inv_apply]
    have hs := (hilbertBallMoebiusAut hx).symm_apply_apply ⟨x, hx⟩
    rw [hilbertBallMoebiusAut_apply_self] at hs
    exact congrArg Subtype.val hs
  have hx_eq : x₁ = x₂ := by
    have hv := congrArg Subtype.val hinv_eq
    rwa [heval hx₁ U₁, heval hx₂ U₂] at hv
  subst hx_eq
  exact ⟨hilbertBallUnitaryAut_injective (mul_right_cancel h), rfl⟩

end CompleteHilbertSpaceAut
end Papers.arxiv_2108_05703
end
