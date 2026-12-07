module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2110_11211.ModelProblem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak and Strong Scaling Ratios, Layer-0 Processor Invariance, and Manufactured Poisson Benchmark

Formalizes the weak and strong scaling coarse-to-fine degree-of-freedom ratios, isotropic
multi-dimensional weak-scaling discretization identity, layer-`0` processor count invariance under
`P̂ = 2^{L - 8}`, and manufactured `d`-dimensional Poisson benchmark solution of Section 4
(`experiments.tex`) from M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious
domain decomposition method based on space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`)
under standard Lean axioms:

1. **Weak and strong scaling ratios and isotropic level identity**: coarse-to-fine
   degree-of-freedom ratio identities for scaled (`q = 2^{S - 4}`, ratio `16`) and fixed
   (`q > 0`) weak scaling, dimension-independent total degree-of-freedom identity
   `∏_j 2^{(S + k)/d} = P · 2^S` for the isotropic level vector
   `l = (⌊(S + log₂ P)/d⌋, …, ⌊(S + log₂ P)/d⌋)` when `d ∣ (S + k)` and `P = 2^k`, and
   `L`-independent strong-scaling ratio `2^{12} / P` for `q = 2^{L - 12}` together with exact
   parameter coincidence at `P = 256`.
2. **Layer-`0` processor invariance under `P̂ = 2^{L - 8}`**: exact evaluation
   `layerProcessors (2^{L - 8}) d 0 = 2^{L + d - 9}` for `1 ≤ d` and `8 ≤ L`, characterization of
   equal layer-`0` processor counts by `L₁ + d₁ = L₂ + d₂`, and comparison with the unshifted
   exponent `2^{L + d - 1}` (including concrete evaluation at `d = 2, L = 15`).
3. **Manufactured `d`-dimensional Poisson benchmark and concrete `2`-dimensional witness**:
   manufactured solution `Papers.arxiv_2110_11211.manufacturedPoissonSol`
   (`u(x) = ‖x‖₂ ∏_i sin(π x_i)`), homogeneous Dirichlet boundary vanishing on `∂([0, 1]^d)`,
   strict interior positivity on `(0, 1)^d`, smoothness away from the origin and on `(0, 1)^d`,
   and a concrete `2`-dimensional witness combining stiffness, pre-scaling, unit-energy
   normalization, and manufactured-solution properties.

## Main declarations

- `Papers.arxiv_2110_11211.weakScaling_fineToCoarseRatio_scaled`,
  `Papers.arxiv_2110_11211.weakScaling_fineToCoarseRatio_fixed`,
  `Papers.arxiv_2110_11211.weakScaling_fineToCoarseRatio_fixed_strictMono`,
  `Papers.arxiv_2110_11211.isotropicWeakScalingLevel_approx_dof`
- `Papers.arxiv_2110_11211.strongScaling_fineToCoarseRatio`,
  `Papers.arxiv_2110_11211.strongScaling_fineToCoarseRatio_sixteen_eighteen_twenty`,
  `Papers.arxiv_2110_11211.strongScaling_eq_weakScaling_at_256`
- `Papers.arxiv_2110_11211.layerProcessors_zero_eq`,
  `Papers.arxiv_2110_11211.layerProcessors_zero_eq_iff`,
  `Papers.arxiv_2110_11211.layerProcessors_zero_ne_claim`,
  `Papers.arxiv_2110_11211.layerProcessors_zero_ne_unshifted`
- `Papers.arxiv_2110_11211.manufacturedPoissonSol`,
  `Papers.arxiv_2110_11211.manufacturedPoissonSol_eq_zero_of_boundary`,
  `Papers.arxiv_2110_11211.manufacturedPoissonSol_pos_of_mem_Ioo`,
  `Papers.arxiv_2110_11211.contDiffAt_manufacturedPoissonSol`,
  `Papers.arxiv_2110_11211.contDiffAt_manufacturedPoissonSol_of_mem_Ioo`,
  `Papers.arxiv_2110_11211.exists_modelProblem_witness_dim_two`

## Source correspondence

- `experiments.tex`:
  - Lines 57, 148–166: `weakScaling_fineToCoarseRatio_scaled`,
    `weakScaling_fineToCoarseRatio_fixed`, `weakScaling_fineToCoarseRatio_fixed_strictMono`.
  - Lines 180–186: `isotropicWeakScalingLevel_approx_dof`, `weakScaling_fineToCoarseRatio_scaled`.
  - Lines 194–211: `strongScaling_fineToCoarseRatio`,
    `strongScaling_fineToCoarseRatio_sixteen_eighteen_twenty`,
    `strongScaling_eq_weakScaling_at_256`, `weakScaling_fineToCoarseRatio_scaled`.
  - Lines 217–226, ``: `manufacturedPoissonSol`,
    `manufacturedPoissonSol_eq_zero_of_boundary`, `manufacturedPoissonSol_pos_of_mem_Ioo`,
    `contDiffAt_manufacturedPoissonSol`, `contDiffAt_manufacturedPoissonSol_of_mem_Ioo`,
    `exists_modelProblem_witness_dim_two`.
  - Lines 238, 250: `layerProcessors_zero_eq`, `layerProcessors_zero_eq_iff`,
    `layerProcessors_zero_ne_claim`, `layerProcessors_zero_ne_unshifted`.

## Formalization Notes

In `experiments.tex` (line 250, `arXiv:2110.11211v3`), under the
parallelization factor `P̂ = 2^{L - 8}` from line 238, the layer-`0` processor count per
subproblem is `2^{L + d - 9}` rather than `2^{L + d - 1}`, preserving `L + d` invariance.
Verified in `Papers.arxiv_2110_11211.layerProcessors_zero_eq`,
`Papers.arxiv_2110_11211.layerProcessors_zero_eq_iff`,
`Papers.arxiv_2110_11211.layerProcessors_zero_ne_claim`, and
`Papers.arxiv_2110_11211.layerProcessors_zero_ne_unshifted`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_11211

/-! ### 1. Weak and Strong Scaling Ratios and Isotropic Level Identity -/

section ScalingRatios

/-- **Weak-scaling coarse-to-fine DOF ratio for scaled `q = 2 ^ (S - 4)`**: when `N = P * 2 ^ S`
with `P ≠ 0` and `4 ≤ S`, choosing `q = 2 ^ (S - 4)` gives the constant ratio
`(N : ℝ) / (P * q : ℝ) = 16`, independent of both `P` and `S`. -/
theorem weakScaling_fineToCoarseRatio_scaled {P S : ℕ} (hP : P ≠ 0) (hS : 4 ≤ S) :
    ((P * 2 ^ S : ℕ) : ℝ) / ((P * 2 ^ (S - 4) : ℕ) : ℝ) = 16 := by
  have hsplit : 2 ^ S = 2 ^ (S - 4) * 16 := by
    have hexp : S = (S - 4) + 4 := by omega
    rw [hexp, pow_add]
    norm_num
  rw [hsplit]
  have hP_real : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have hq_real : ((2 ^ (S - 4) : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Weak-scaling coarse-to-fine DOF ratio for fixed `q`**: when `N = P * 2 ^ S` with `P ≠ 0`,
`(N : ℝ) / (P * q : ℝ) = 2 ^ S / q`, independent of `P` and proportional to `2 ^ S`. -/
theorem weakScaling_fineToCoarseRatio_fixed {P : ℕ} (hP : P ≠ 0) (S q : ℕ) :
    ((P * 2 ^ S : ℕ) : ℝ) / ((P * q : ℕ) : ℝ) = (2 : ℝ) ^ S / (q : ℝ) := by
  have hP_real : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  push_cast
  exact mul_div_mul_left ((2 : ℝ) ^ S) (q : ℝ) hP_real

/-- For fixed `q > 0` and `P ≠ 0`, the weak-scaling fine-to-coarse ratio `(P * 2 ^ S) / (P * q)`
grows strictly with the subdomain level parameter `S`. -/
theorem weakScaling_fineToCoarseRatio_fixed_strictMono {P q : ℕ} (hP : P ≠ 0) (hq : 0 < q) :
    StrictMono fun S : ℕ ↦ ((P * 2 ^ S : ℕ) : ℝ) / ((P * q : ℕ) : ℝ) := by
  intro S₁ S₂ hlt
  dsimp only
  rw [weakScaling_fineToCoarseRatio_fixed hP S₁ q, weakScaling_fineToCoarseRatio_fixed hP S₂ q]
  exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hlt) (Nat.cast_pos.mpr hq)

/-- **Dimension-independent approximate DOF product for isotropic weak scaling**: for the
isotropic level vector with coordinate level `(S + k) / d` where `P = 2 ^ k` and `d ∣ S + k`, the
product `∏ _ : Fin d, 2 ^ ((S + k) / d)` equals `P * 2 ^ S`, independent of `d`. -/
theorem isotropicWeakScalingLevel_approx_dof {d S k P : ℕ} (hdvd : d ∣ S + k) (hP : P = 2 ^ k) :
    (∏ _ : Fin d, 2 ^ ((S + k) / d)) = P * 2 ^ S := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Nat.div_mul_cancel hdvd, pow_add, hP, mul_comm]

/-- **Strong-scaling coarse-to-fine DOF ratio for `N = 2 ^ L` and `q = 2 ^ (L - 12)`**: for
`P ≠ 0` and `12 ≤ L`, `(N : ℝ) / (P * q : ℝ) = 2 ^ 12 / P`, independent of `L`. -/
theorem strongScaling_fineToCoarseRatio {P L : ℕ} (hP : P ≠ 0) (hL : 12 ≤ L) :
    ((2 ^ L : ℕ) : ℝ) / ((P * 2 ^ (L - 12) : ℕ) : ℝ) = (2 : ℝ) ^ 12 / (P : ℝ) := by
  have hexp : L = (L - 12) + 12 := by omega
  have hP_real : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have hq_real : ((2 ^ (L - 12) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hexp, pow_add]
  push_cast
  field_simp
  norm_num

/-- At `L = 16, 18, 20` and any `P ≠ 0`, the strong-scaling fine-to-coarse ratios with
`q = 2 ^ (L - 12)` are identical and equal `4096 / P`. -/
theorem strongScaling_fineToCoarseRatio_sixteen_eighteen_twenty {P : ℕ} (hP : P ≠ 0) :
    ((2 ^ 16 : ℕ) : ℝ) / ((P * 2 ^ (16 - 12) : ℕ) : ℝ) = 4096 / (P : ℝ) ∧
      ((2 ^ 18 : ℕ) : ℝ) / ((P * 2 ^ (18 - 12) : ℕ) : ℝ) = 4096 / (P : ℝ) ∧
      ((2 ^ 20 : ℕ) : ℝ) / ((P * 2 ^ (20 - 12) : ℕ) : ℝ) = 4096 / (P : ℝ) := by
  have h4096 : ((2 : ℝ) ^ 12) = 4096 := by norm_num
  exact ⟨(strongScaling_fineToCoarseRatio hP (by decide)).trans (by rw [h4096]),
    (strongScaling_fineToCoarseRatio hP (by decide)).trans (by rw [h4096]),
    (strongScaling_fineToCoarseRatio hP (by decide)).trans (by rw [h4096])⟩

/-- At `P = 256 = 2 ^ 8` and `L = S + 8` (`4 ≤ S`, e.g., `S = 8, 10, 12` corresponding to
`L = 16, 18, 20`), the strong-scaling parameters `(N = 2 ^ L, q = 2 ^ (L - 12))` coincide
identically with the scaled weak-scaling parameters `(N = 256 * 2 ^ S, q = 2 ^ (S - 4))`. -/
theorem strongScaling_eq_weakScaling_at_256 {S : ℕ} (hS : 4 ≤ S) :
    2 ^ (S + 8) = 256 * 2 ^ S ∧
      2 ^ (S + 8 - 12) = 2 ^ (S - 4) ∧
      ((2 ^ (S + 8) : ℕ) : ℝ) / ((256 * 2 ^ (S + 8 - 12) : ℕ) : ℝ) = 16 := by
  refine ⟨by rw [pow_add]; ring, congrArg (2 ^ ·) (by omega), ?_⟩
  rw [strongScaling_fineToCoarseRatio (by decide : 256 ≠ 0) (by omega : 12 ≤ S + 8)]
  norm_num

end ScalingRatios

/-! ### 2. Layer-0 Processor Count and `L + d` Invariance -/

section LayerZeroProcessors

/-- **Exact layer-0 processor count under `P̂ = 2 ^ (L - 8)`**: for `1 ≤ d` and `8 ≤ L`, each
subproblem on combination layer `0` uses `2 ^ (L + d - 9)` processors. -/
theorem layerProcessors_zero_eq {d L : ℕ} (hd : 1 ≤ d) (hL : 8 ≤ L) :
    layerProcessors (2 ^ (L - 8)) d 0 = 2 ^ (L + d - 9) := by
  rw [layerProcessors_def, Nat.sub_zero, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- **Invariance of layer-0 processor count with respect to `L + d`**: for `1 ≤ d₁, 1 ≤ d₂` and
`8 ≤ L₁, 8 ≤ L₂`, two parameter pairs `(d₁, L₁)` and `(d₂, L₂)` assign the same number of
processors per layer-`0` subproblem under `P̂ = 2 ^ (L - 8)` iff `L₁ + d₁ = L₂ + d₂`. -/
theorem layerProcessors_zero_eq_iff {d₁ L₁ d₂ L₂ : ℕ} (hd₁ : 1 ≤ d₁) (hL₁ : 8 ≤ L₁)
    (hd₂ : 1 ≤ d₂) (hL₂ : 8 ≤ L₂) :
    layerProcessors (2 ^ (L₁ - 8)) d₁ 0 = layerProcessors (2 ^ (L₂ - 8)) d₂ 0 ↔
      L₁ + d₁ = L₂ + d₂ := by
  rw [layerProcessors_zero_eq hd₁ hL₁, layerProcessors_zero_eq hd₂ hL₂]
  constructor
  · intro hpow
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
    omega
  · intro hsum
    exact congrArg (2 ^ ·) (by omega)

/-- Concrete evaluation at `d = 2, L = 15`: with `P̂ = 2 ^ (15 - 8) = 2 ^ 7`,
`layerProcessors (2 ^ (15 - 8)) 2 0 = 256`, which is distinct from `2 ^ (15 + 2 - 1) = 65536`. -/
theorem layerProcessors_zero_ne_claim :
    layerProcessors (2 ^ (15 - 8)) 2 0 = 256 ∧
      layerProcessors (2 ^ (15 - 8)) 2 0 ≠ 2 ^ (15 + 2 - 1) := by
  rw [layerProcessors_zero_eq (by decide) (by decide)]
  norm_num

/-- Comparison with the unshifted exponent `L + d - 1`: for every `1 ≤ d` and `8 ≤ L`,
`layerProcessors (2 ^ (L - 8)) d 0 ≠ 2 ^ (L + d - 1)`. -/
theorem layerProcessors_zero_ne_unshifted {d L : ℕ} (hd : 1 ≤ d) (hL : 8 ≤ L) :
    layerProcessors (2 ^ (L - 8)) d 0 ≠ 2 ^ (L + d - 1) := by
  rw [layerProcessors_zero_eq hd hL]
  intro hpow
  have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
  omega

end LayerZeroProcessors

/-! ### 3. Manufactured Poisson Benchmark and Concrete Two-Dimensional Witness -/

section ManufacturedBenchmark

/-- Manufactured benchmark function `u(x) = ‖x‖₂ ∏_{i = 0}^{d - 1} sin(π x_i)` on
`EuclideanSpace ℝ (Fin d)` for the `d`-dimensional Poisson problem on `[0, 1]^d`. -/
noncomputable def manufacturedPoissonSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ * ∏ i : Fin d, Real.sin (Real.pi * x i)

/-- Definitional unfolding of `manufacturedPoissonSol`. -/
theorem manufacturedPoissonSol_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    manufacturedPoissonSol d x = ‖x‖ * ∏ i : Fin d, Real.sin (Real.pi * x i) := by rfl

/-- `manufacturedPoissonSol d` vanishes at the origin. -/
@[simp, grind =] theorem manufacturedPoissonSol_zero (d : ℕ) :
    manufacturedPoissonSol d 0 = 0 := by simp [manufacturedPoissonSol_def]

/-- In dimension `0`, `manufacturedPoissonSol 0` vanishes identically. -/
@[simp] theorem manufacturedPoissonSol_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    manufacturedPoissonSol 0 x = 0 := by rw [Subsingleton.elim x 0, manufacturedPoissonSol_zero]

/-- **Homogeneous Dirichlet boundary vanishing**: if at least one coordinate `x i` lies on the
boundary `{0, 1}` of `[0, 1]^d`, then `manufacturedPoissonSol d x = 0`. -/
theorem manufacturedPoissonSol_eq_zero_of_boundary {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ i : Fin d, x i = 0 ∨ x i = 1) :
    manufacturedPoissonSol d x = 0 := by
  rcases hx with ⟨i, hi⟩
  have hsin : Real.sin (Real.pi * x i) = 0 := by rcases hi with h | h <;> simp [h]
  rw [manufacturedPoissonSol_def, Finset.prod_eq_zero (Finset.mem_univ i) hsin, mul_zero]

/-- **Strict interior positivity on `(0, 1)^d`**: for `1 ≤ d`, if every coordinate `x i` lies in
the open unit interval `Set.Ioo 0 1`, then `0 < manufacturedPoissonSol d x`. -/
theorem manufacturedPoissonSol_pos_of_mem_Ioo {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, x i ∈ Set.Ioo 0 1) :
    0 < manufacturedPoissonSol d x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx ⟨0, hd⟩).1.ne' (by simp [h0])
  rw [manufacturedPoissonSol_def]
  refine mul_pos (norm_pos_iff.mpr hx_ne) (Finset.prod_pos fun i _ ↦ ?_)
  rcases hx i with ⟨hi0, hi1⟩
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hi0) (by nlinarith [Real.pi_pos])

/-- **Smoothness away from the origin**: for every `x : EuclideanSpace ℝ (Fin d)` with `x ≠ 0`,
`manufacturedPoissonSol d` satisfies `ContDiffAt ℝ ⊤` at `x`. -/
theorem contDiffAt_manufacturedPoissonSol {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (manufacturedPoissonSol d) x := by
  have hnorm : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hprod : ContDiffAt ℝ ⊤
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, Real.sin (Real.pi * y i)) x := by
    refine contDiffAt_prod fun i _ ↦ ?_
    have hcoord : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((contDiff_const.mul hcoord).sin).contDiffAt
  exact hnorm.mul hprod

/-- **Interior smoothness on `(0, 1)^d`**: for `1 ≤ d`, `manufacturedPoissonSol d` satisfies
`ContDiffAt ℝ ⊤` at every point `x` of the open unit cube `(0, 1)^d`. -/
theorem contDiffAt_manufacturedPoissonSol_of_mem_Ioo {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, x i ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ ⊤ (manufacturedPoissonSol d) x := by
  refine contDiffAt_manufacturedPoissonSol fun h0 ↦ ?_
  have hcoord : x ⟨0, hd⟩ = 0 := by simp [h0]
  exact (hx ⟨0, hd⟩).1.ne' hcoord

/-- **Concrete `2`-dimensional nontrivial witness**: on the anisotropic grid `l = (2, 1)` (`3`
interior nodes, hence `Nontrivial`), `modelStiffnessMatrix l` has constant diagonal `40`,
`preScaledModelMatrix l` is positive definite with unit diagonal, `unitEnergyNormalize` produces a
unit-energy initial vector on the `3`-node grid, and `manufacturedPoissonSol 2` is strictly
positive at `(1 / 2, 1 / 2)` while vanishing on the boundary `(1, 1 / 2)`. -/
theorem exists_modelProblem_witness_dim_two :
    let l : Fin 2 → ℕ := anisoExtremeLevel 1 2
    Nontrivial (∀ j : Fin 2, Fin (anisoInteriorCount l j)) ∧
      interiorGridDOF l = 3 ∧
      (∀ x, modelStiffnessMatrix l x x = 40) ∧
      (preScaledModelMatrix l).PosDef ∧
      (∀ x, preScaledModelMatrix l x x = 1) ∧
      (∃ v : EuclideanSpace ℝ (∀ j : Fin 2, Fin (anisoInteriorCount l j)),
        v ≠ 0 ∧ (modelStiffnessMatrix l).energyNorm
          (unitEnergyNormalize (modelStiffnessMatrix l) v) = 1) ∧
      0 < manufacturedPoissonSol 2 (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∧
      manufacturedPoissonSol 2 (WithLp.toLp 2 ![1, 1 / 2]) = 0 := by
  let l : Fin 2 → ℕ := anisoExtremeLevel 1 2
  have hl0 : l 0 = 2 := anisoExtremeLevel_zero 1 2
  have hl1 : l 1 = 1 := anisoExtremeLevel_succ 1 2 0
  have hnt : Nontrivial (∀ j : Fin 2, Fin (anisoInteriorCount l j)) := by
    refine ⟨(anisoExtremeGridEquiv 1 2).symm ⟨0, by decide⟩,
      (anisoExtremeGridEquiv 1 2).symm ⟨1, by decide⟩, fun h ↦ ?_⟩
    have h01 : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
      (anisoExtremeGridEquiv 1 2).symm.injective h
    exact absurd (congrArg Fin.val h01) (by decide)
  have hdof : interiorGridDOF l = 3 := by
    rw [interiorGridDOF_def, Fin.prod_univ_two, hl0, hl1]; norm_num
  have hdiag : ∀ x, modelStiffnessMatrix l x x = 40 := fun x ↦ by
    rw [modelStiffnessMatrix_apply_same, Fin.sum_univ_two, hl0, hl1]; norm_num
  let v : EuclideanSpace ℝ (∀ j : Fin 2, Fin (anisoInteriorCount l j)) :=
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv_ne : v ≠ 0 := fun hv0 ↦ one_ne_zero
    (congr_fun (congrArg WithLp.ofLp hv0) ((anisoExtremeGridEquiv 1 2).symm ⟨0, by decide⟩))
  refine ⟨hnt, hdof, hdiag, posDef_preScaledModelMatrix (by decide) l,
    preScaledModelMatrix_apply_same (by decide) l,
    ⟨v, hv_ne, energyNorm_unitEnergyNormalize (posDef_modelStiffnessMatrix (by decide) l) hv_ne⟩,
    manufacturedPoissonSol_pos_of_mem_Ioo (by decide) (fun _ ↦ by simp; norm_num),
    manufacturedPoissonSol_eq_zero_of_boundary ⟨0, Or.inr rfl⟩⟩

end ManufacturedBenchmark

end Papers.arxiv_2110_11211
