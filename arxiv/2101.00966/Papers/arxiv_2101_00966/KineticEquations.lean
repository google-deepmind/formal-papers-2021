module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.MeanFieldModel
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kinetic Equations of the Mean-Field Foam Model

Formalization of Section 4 of Joseph Klobusicky, "Markov models of coarsening in two-dimensional
foams with edge rupture" (`arXiv:2101.00966v2`, `manuscript.tex:916-1125`).

## Main declarations

* `sideSum`, `sideSumGeFour`, `kinP`, `kinPTilde`, `rateQE`, `rateQF`, `pairProb`, `kernelKF`:
  limiting kinetic side sums, selection probabilities, collision rates, and face-merging kernel.
* `gainEdge`, `lossEdge`, `gainFace`, `lossFace`, `totalGrowthH`: creation/annihilation rates and
  growth operator `H_n[u]`.
* `scaledMeanFieldSpace`, `probQ_eq_kinP_of_scaled`, `probQTilde_eq_kinPTilde_of_scaled`:
  scaling-limit agreement between `MeanFieldModel` neighbor weights and kinetic probabilities.
* `pmfKinP`, `pmfKinPPair`, `pmfCondPair`, `integral_cond_indicator_count`: conditional
  expectation derivation of `H_{n,-}^F` from `(Σ₁, Σ₂) | (Σ₁, Σ₂) ≠ (3, 3)`.
* `totalGrowthH_three`, `totalGrowthH_four`, `totalGrowthH_five`, `totalGrowthH_six`:
  explicit formulas for `H₃, H₄, H₅, H₆`.
* `gainFaceMod`, `lossFaceMod`, `gainFaceMod_sub_lossFaceMod`: 4-gon merging cancellation.
* `totalGrowthH_eq_ode1`, `ode0RHS_eq_ode1RHS`: equivalence of (`ode0`) and (`ode1`).
* `tsum_totalGrowthH`, `tsum_mul_totalGrowthH`: zeroth and first moment sums (`-1` and `-6`).
* `smol_sq_diff`, `m2Smol`, `hasDerivAt_m2Smol`, `eq_m2Smol_of_hasDerivAt`: Smoluchowski
  squared cluster size difference (`adiff`) and second-moment blowup (`smol2momode`).
* `foam_face_sq_diff`, `foam_edge_sq_diff`, `foam1nd`, `exactFoam2ndRHS`, `literalFoam2ndRHS`,
  `foam1nd_eq_exactFoam2ndRHS`: foam second moment identity with the repaired `+ 126 u_3^2`
  numerator sign.

## Source correspondence

* `manuscript.tex:953-1015`: rates, kernels, and conditional expectation (`pprob` to `hplus0`).
* `manuscript.tex:1018-1027`: explicit `H₃, H₄, H₅, H₆`.
* `manuscript.tex:1034-1061`: (`ode0`), (`ode1`), 4-gon cancellation, and (`hsums`).
* `manuscript.tex:1098-1121`: Smoluchowski (`adiff`-`smol2momode`) and foam (`foam1nd`-`foam2nd`).

## Formalization notes

* `manuscript.tex:1120` (`foam2nd`): the paper writes `- 126 u_3^2` in the numerator of the first
  fraction; excluding `(3, 3)` subtracts `(-14) * (3 u_3)^2 = -126 u_3^2`, yielding `+ 126 u_3^2`
  (`exactFoam2ndRHS`). `literalFoam2ndRHS` preserves the printed sign for `ErrataCounterexamples`.
* `manuscript.tex:1060` (`hsums`): `∑_{n ≥ 3} n H_n[u] = -6` requires finite second moment
  `Summable (k^2 * u_k)` for absolute convergence; `tsum_mul_totalGrowthH` assumes it explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_00966

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

private theorem summable_ite_ge {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    Summable (fun k : ℕ ↦ if N ≤ k then f k else 0) :=
  (summable_nat_add_iff N).1 (((summable_nat_add_iff N).2 hf).congr fun k ↦ by
    have hk : N ≤ k + N := by omega
    simp [hk])

private theorem summable_ite_of_nonneg {α : Type*} {f : α → ℝ} (hf : Summable f)
    (hnn : ∀ x, 0 ≤ f x) (P : α → Prop) [DecidablePred P] :
    Summable (fun x ↦ if P x then f x else 0) :=
  hf.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hnn x; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hnn x])

private theorem tsum_prod_of_summable {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    ∑' p : ℕ × ℕ, f p = ∑' i : ℕ, ∑' j : ℕ, f (i, j) :=
  hf.tsum_prod' fun _ ↦ hf.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).2

private theorem tsum_comm_of_summable {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    (∑' i : ℕ, ∑' j : ℕ, f i j) = ∑' j : ℕ, ∑' i : ℕ, f i j := by
  have hf' : Summable fun p : ℕ × ℕ ↦ f p.2 p.1 := hf.comp_injective Prod.swap_injective
  rw [← tsum_prod_of_summable hf, ← tsum_prod_of_summable hf']
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq fun p ↦ f p.1 p.2).symm

section RatesAndKernels

/-- Total side density `S(u) = \sum_{k \ge 3} k u_k` (`manuscript.tex:954`). -/
def sideSum (u : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, if 3 ≤ k then (k : ℝ) * u k else 0

theorem sideSum_def (u : ℕ → ℝ) :
    sideSum u = ∑' k : ℕ, if 3 ≤ k then (k : ℝ) * u k else 0 := by rfl

/-- Total side density on polygons with at least 4 sides `\widetilde S(u)` (`manuscript.tex:959`).
-/
def sideSumGeFour (u : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, if 4 ≤ k then (k : ℝ) * u k else 0

theorem sideSumGeFour_def (u : ℕ → ℝ) :
    sideSumGeFour u = ∑' k : ℕ, if 4 ≤ k then (k : ℝ) * u k else 0 := by rfl

/-- Limiting face-merging selection probability `p_n = n u_n / S(u)` for `n \ge 3`
(`manuscript.tex:954`). -/
def kinP (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if 3 ≤ n then (n : ℝ) * u n else 0) / sideSum u

theorem kinP_def (u : ℕ → ℝ) (n : ℕ) :
    kinP u n = (if 3 ≤ n then (n : ℝ) * u n else 0) / sideSum u := by rfl

/-- Limiting edge-merging selection probability `\widetilde p_n` for `n \ge 4`
(`manuscript.tex:958`). -/
def kinPTilde (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if 4 ≤ n then (n : ℝ) * u n else 0) / sideSumGeFour u

theorem kinPTilde_def (u : ℕ → ℝ) (n : ℕ) :
    kinPTilde u n = (if 4 ≤ n then (n : ℝ) * u n else 0) / sideSumGeFour u := by rfl

/-- Edge-merging rate `q_n^E = n \mathbf{1}_{n \ge 4} / \widetilde S(u)`
(`manuscript.tex:965`). -/
def rateQE (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if 4 ≤ n then (n : ℝ) else 0) / sideSumGeFour u

theorem rateQE_def (u : ℕ → ℝ) (n : ℕ) :
    rateQE u n = (if 4 ≤ n then (n : ℝ) else 0) / sideSumGeFour u := by rfl

/-- Face-merging rate `q_n^F` (`manuscript.tex:995`). -/
def rateQF (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 3 then 3 / (sideSum u * (1 + kinP u 3))
  else if 4 ≤ n then (n : ℝ) / (sideSum u * (1 - (kinP u 3) ^ 2))
  else 0

theorem rateQF_def (u : ℕ → ℝ) (n : ℕ) :
    rateQF u n =
      if n = 3 then 3 / (sideSum u * (1 + kinP u 3))
      else if 4 ≤ n then (n : ℝ) / (sideSum u * (1 - (kinP u 3) ^ 2))
      else 0 := by rfl

/-- Conditioned face-merging pair probability `p_{i,j} = p_i p_j / (1 - p_3^2)` for
`(i, j) \neq (3, 3)` (`manuscript.tex:1005`). -/
def pairProb (u : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if (i, j) ≠ (3, 3) then kinP u i * kinP u j / (1 - (kinP u 3) ^ 2) else 0

theorem pairProb_def (u : ℕ → ℝ) (i j : ℕ) :
    pairProb u i j =
      if (i, j) ≠ (3, 3) then kinP u i * kinP u j / (1 - (kinP u 3) ^ 2) else 0 := by rfl

/-- Face-merging collision kernel `K^F_{i,j}` (`manuscript.tex:1012`). -/
def kernelKF (u : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if 3 ≤ i ∧ 3 ≤ j ∧ (i, j) ≠ (3, 3) then (i : ℝ) * (j : ℝ) else 0) /
    ((sideSum u) ^ 2 * (1 - (kinP u 3) ^ 2))

theorem kernelKF_def (u : ℕ → ℝ) (i j : ℕ) :
    kernelKF u i j =
      (if 3 ≤ i ∧ 3 ≤ j ∧ (i, j) ≠ (3, 3) then (i : ℝ) * (j : ℝ) else 0) /
        ((sideSum u) ^ 2 * (1 - (kinP u 3) ^ 2)) := by rfl

/-- Edge-merging creation rate `H_{n,+}^E = 2 \widetilde p_{n+1}` (`manuscript.tex:965`). -/
def gainEdge (u : ℕ → ℝ) (n : ℕ) : ℝ := 2 * kinPTilde u (n + 1)

theorem gainEdge_def (u : ℕ → ℝ) (n : ℕ) : gainEdge u n = 2 * kinPTilde u (n + 1) := by rfl

/-- Edge-merging annihilation rate `H_{n,-}^E = 2 \widetilde p_n` (`manuscript.tex:974`). -/
def lossEdge (u : ℕ → ℝ) (n : ℕ) : ℝ := 2 * kinPTilde u n

theorem lossEdge_def (u : ℕ → ℝ) (n : ℕ) : lossEdge u n = 2 * kinPTilde u n := by rfl

/-- Face-merging creation rate `H_{n,+}^F = \sum_{i=3}^{n+1} p_{4+n-i,i}`
(`manuscript.tex:1013`). -/
def gainFace (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 3 (n + 1), pairProb u (4 + n - i) i

theorem gainFace_def (u : ℕ → ℝ) (n : ℕ) :
    gainFace u n = ∑ i ∈ Finset.Icc 3 (n + 1), pairProb u (4 + n - i) i := by rfl

/-- Face-merging annihilation rate `H_{n,-}^F = 2 q_n^F u_n` (`manuscript.tex:995`). -/
def lossFace (u : ℕ → ℝ) (n : ℕ) : ℝ := 2 * rateQF u n * u n

theorem lossFace_def (u : ℕ → ℝ) (n : ℕ) : lossFace u n = 2 * rateQF u n * u n := by rfl

/-- Total kinetic growth rate `H_n[u] = H_{n,+}^F + H_{n,+}^E - H_{n,-}^F - H_{n,-}^E`
(`manuscript.tex:940`). -/
def totalGrowthH (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  gainFace u n + gainEdge u n - lossFace u n - lossEdge u n

theorem totalGrowthH_def (u : ℕ → ℝ) (n : ℕ) :
    totalGrowthH u n = gainFace u n + gainEdge u n - lossFace u n - lossEdge u n := by rfl

theorem kinP_of_lt {u : ℕ → ℝ} {n : ℕ} (hn : n < 3) : kinP u n = 0 := by
  rw [kinP_def]; simp [show ¬ 3 ≤ n by omega]

theorem kinPTilde_of_lt {u : ℕ → ℝ} {n : ℕ} (hn : n < 4) : kinPTilde u n = 0 := by
  rw [kinPTilde_def]; simp [show ¬ 4 ≤ n by omega]

theorem pairProb_eq_zero_of_lt_left {u : ℕ → ℝ} {i j : ℕ} (hi : i < 3) :
    pairProb u i j = 0 := by
  rw [pairProb_def, kinP_of_lt hi]; split_ifs <;> simp

theorem pairProb_eq_zero_of_lt_right {u : ℕ → ℝ} {i j : ℕ} (hj : j < 3) :
    pairProb u i j = 0 := by
  rw [pairProb_def, kinP_of_lt hj]; split_ifs <;> simp

theorem kinPTilde_eq_rateQE_mul (u : ℕ → ℝ) (n : ℕ) :
    kinPTilde u n = rateQE u n * u n := by
  rw [kinPTilde_def, rateQE_def]; split_ifs <;> ring

theorem gainEdge_eq_rateQE (u : ℕ → ℝ) (n : ℕ) :
    gainEdge u n = 2 * rateQE u (n + 1) * u (n + 1) := by
  rw [gainEdge_def, kinPTilde_eq_rateQE_mul]; ring

theorem lossEdge_eq_rateQE (u : ℕ → ℝ) (n : ℕ) :
    lossEdge u n = 2 * rateQE u n * u n := by
  rw [lossEdge_def, kinPTilde_eq_rateQE_mul]; ring

theorem pairProb_eq_kernelKF (u : ℕ → ℝ) {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hij : (i, j) ≠ (3, 3)) :
    pairProb u i j = kernelKF u i j * u i * u j := by
  rw [pairProb_def, kernelKF_def, kinP_def, kinP_def]
  simp only [hi, hj, hij, ne_eq, not_false_eq_true, ↓reduceIte, and_self, div_eq_mul_inv,
    mul_inv]
  ring

theorem gainFace_eq_kernelKF (u : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    gainFace u n =
      ∑ i ∈ Finset.Icc 3 (n + 1), kernelKF u (4 + n - i) i * u (4 + n - i) * u i := by
  rw [gainFace_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hne : (4 + n - i, i) ≠ (3, 3) := fun heq ↦ by
    have h1 : 4 + n - i = 3 := congrArg Prod.fst heq
    have h2 : i = 3 := congrArg Prod.snd heq
    omega
  exact pairProb_eq_kernelKF u (by omega) hi.1 hne

theorem lossFace_eq_kinP (u : ℕ → ℝ) (n : ℕ) :
    lossFace u n =
      if n = 3 then 2 * kinP u 3 / (1 + kinP u 3)
      else if 4 ≤ n then 2 * kinP u n / (1 - (kinP u 3) ^ 2)
      else 0 := by
  rw [lossFace_def, rateQF_def]
  by_cases hn3 : n = 3
  · subst hn3
    simp only [↓reduceIte, kinP_def, le_refl, Nat.cast_ofNat, div_eq_mul_inv, mul_inv]
    ring
  · by_cases hn4 : 4 ≤ n
    · have hn3' : 3 ≤ n := by omega
      simp only [hn3, hn4, ↓reduceIte, kinP_def, hn3', le_refl, Nat.cast_ofNat, div_eq_mul_inv,
        mul_inv]
      ring
    · simp only [hn3, hn4, ↓reduceIte, mul_zero, zero_mul]

end RatesAndKernels

section ScalingLimitBridge

theorem sideCountNorm_eq_mul_sideSum {L : MeanFieldSpace} {u : ℕ → ℝ} {c : ℝ}
    (hL : ∀ k, L k = c * u k) :
    sideCountNorm L = c * sideSum u := by
  rw [sideCountNorm_def, sideSum_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by split_ifs <;> [rw [hL k]; skip] <;> ring

theorem sideCountGeFour_eq_mul_sideSumGeFour {L : MeanFieldSpace} {u : ℕ → ℝ} {c : ℝ}
    (hL : ∀ k, L k = c * u k) :
    sideCountGeFour L = c * sideSumGeFour u := by
  rw [sideCountGeFour_def, sideSumGeFour_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by split_ifs <;> [rw [hL k]; skip] <;> ring

theorem probQ_eq_kinP_of_scaled {L : MeanFieldSpace} {u : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ k, L k = c * u k) (n : ℕ) :
    probQ L n = kinP u n := by
  rw [probQ_def, kinP_def, sideCountNorm_eq_mul_sideSum hL]
  split_ifs
  · rw [hL n, show (n : ℝ) * (c * u n) = c * ((n : ℝ) * u n) by ring, mul_div_mul_left _ _ hc]
  · simp

theorem probQTilde_eq_kinPTilde_of_scaled {L : MeanFieldSpace} {u : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ k, L k = c * u k) (n : ℕ) :
    probQTilde L n = kinPTilde u n := by
  rw [probQTilde_def, kinPTilde_def, sideCountGeFour_eq_mul_sideSumGeFour hL]
  split_ifs
  · rw [hL n, show (n : ℝ) * (c * u n) = c * ((n : ℝ) * u n) by ring, mul_div_mul_left _ _ hc]
  · simp

private theorem memℓp_scaled {u : ℕ → ℝ} (hfin : Set.Finite {k : ℕ | u k ≠ 0}) (c : ℝ) :
    Memℓp (fun k : ℕ ↦ c * u k) 1 :=
  (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).2
    (summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ by
      simp [show u k = 0 from by_contra fun hne ↦ hk (hfin.mem_toFinset.2 hne)])

/-- Construct a `MeanFieldSpace` element `k \mapsto c \cdot u_k` from a finitely supported
sequence `u`. -/
def scaledMeanFieldSpace (u : ℕ → ℝ) (hfin : Set.Finite {k : ℕ | u k ≠ 0}) (c : ℝ) :
    MeanFieldSpace :=
  ⟨fun k ↦ c * u k, memℓp_scaled hfin c⟩

@[simp]
theorem scaledMeanFieldSpace_apply (u : ℕ → ℝ) (hfin : Set.Finite {k : ℕ | u k ≠ 0})
    (c : ℝ) (k : ℕ) :
    scaledMeanFieldSpace u hfin c k = c * u k := by rfl

theorem probQ_scaledMeanFieldSpace (u : ℕ → ℝ) (hfin : Set.Finite {k : ℕ | u k ≠ 0})
    {N : ℕ} (hN : 0 < N) (n : ℕ) :
    probQ (scaledMeanFieldSpace u hfin (N : ℝ)) n = kinP u n :=
  probQ_eq_kinP_of_scaled (Nat.cast_ne_zero.2 (by omega))
    (scaledMeanFieldSpace_apply u hfin (N : ℝ)) n

theorem probQTilde_scaledMeanFieldSpace (u : ℕ → ℝ) (hfin : Set.Finite {k : ℕ | u k ≠ 0})
    {N : ℕ} (hN : 0 < N) (n : ℕ) :
    probQTilde (scaledMeanFieldSpace u hfin (N : ℝ)) n = kinPTilde u n :=
  probQTilde_eq_kinPTilde_of_scaled (Nat.cast_ne_zero.2 (by omega))
    (scaledMeanFieldSpace_apply u hfin (N : ℝ)) n

theorem probQ_div_eq_kinP (L : MeanFieldState) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    probQ L.1 n = kinP (fun k ↦ L.1 k / (N : ℝ)) n := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact probQ_eq_kinP_of_scaled hN0 (fun k ↦ by field_simp [hN0]) n

theorem probQTilde_div_eq_kinPTilde (L : MeanFieldState) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    probQTilde L.1 n = kinPTilde (fun k ↦ L.1 k / (N : ℝ)) n := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact probQTilde_eq_kinPTilde_of_scaled hN0 (fun k ↦ by field_simp [hN0]) n

end ScalingLimitBridge

section ConditionalExpectation

theorem summable_mul_geThree {u : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) :
    Summable (fun k : ℕ ↦ if 3 ≤ k then (k : ℝ) * u k else 0) :=
  summable_ite_ge hsum 3

theorem summable_mul_geFour {u : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) :
    Summable (fun k : ℕ ↦ if 4 ≤ k then (k : ℝ) * u k else 0) :=
  summable_ite_ge hsum 4

theorem summable_kinP {u : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) :
    Summable (kinP u) := by
  rw [show kinP u = fun k : ℕ ↦ (if 3 ≤ k then (k : ℝ) * u k else 0) / sideSum u from
    funext (kinP_def u)]
  exact (summable_mul_geThree hsum).div_const (sideSum u)

theorem summable_kinPTilde {u : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) :
    Summable (kinPTilde u) := by
  rw [show kinPTilde u = fun k : ℕ ↦ (if 4 ≤ k then (k : ℝ) * u k else 0) / sideSumGeFour u from
    funext (kinPTilde_def u)]
  exact (summable_mul_geFour hsum).div_const (sideSumGeFour u)

theorem kinP_nonneg {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k) (hS : 0 ≤ sideSum u) (n : ℕ) :
    0 ≤ kinP u n := by
  rw [kinP_def]; refine div_nonneg ?_ hS
  split_ifs with hn
  · exact mul_nonneg (Nat.cast_nonneg _) (hu n hn)
  · exact le_rfl

theorem sideSum_eq_add_sideSumGeFour {u : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) :
    sideSum u = 3 * u 3 + sideSumGeFour u := by
  rw [sideSum_def, sideSumGeFour_def, (summable_mul_geThree hsum).tsum_eq_add_tsum_ite (3 : ℕ)]
  simp only [le_refl, ↓reduceIte, Nat.cast_ofNat]
  congr 1
  refine tsum_congr fun k ↦ ?_
  by_cases hk3 : k = 3
  · simp [hk3]
  · by_cases h3 : 3 ≤ k
    · simp [hk3, h3, show 4 ≤ k by omega]
    · simp [hk3, h3, show ¬ 4 ≤ k by omega]

theorem tsum_kinP_eq_one {u : ℕ → ℝ} (hS : sideSum u ≠ 0) :
    ∑' k : ℕ, kinP u k = 1 := by
  rw [show kinP u = fun k : ℕ ↦ (if 3 ≤ k then (k : ℝ) * u k else 0) / sideSum u from
    funext (kinP_def u), tsum_div_const, ← sideSum_def, div_self hS]

theorem sideSumGeFour_pos_of_kinP_three_lt_one {u : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) : 0 < sideSumGeFour u := by
  have hp3' : 3 * u 3 / sideSum u < 1 := by simpa [kinP_def] using hp3
  have h3u : 3 * u 3 < sideSum u := (div_lt_one hS).1 hp3'
  linarith [sideSum_eq_add_sideSumGeFour hsum]

theorem tsum_kinPTilde_eq_one {u : ℕ → ℝ} (hS4 : sideSumGeFour u ≠ 0) :
    ∑' k : ℕ, kinPTilde u k = 1 := by
  rw [show kinPTilde u = fun k : ℕ ↦ (if 4 ≤ k then (k : ℝ) * u k else 0) / sideSumGeFour u from
    funext (kinPTilde_def u), tsum_div_const, ← sideSumGeFour_def, div_self hS4]

/-- Probability mass function on `ℕ` with weights `p_n = n u_n / S(u)`. -/
def pmfKinP (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (kinP u n), by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (kinP_nonneg hu hS.le) (summable_kinP hsum),
      tsum_kinP_eq_one hS.ne', ENNReal.ofReal_one]⟩

@[simp]
theorem pmfKinP_apply (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) (n : ℕ) :
    pmfKinP u hu hsum hS n = ENNReal.ofReal (kinP u n) := by rfl

/-- Joint distribution of two iid draws `(\Sigma_1, \Sigma_2)` from `pmfKinP`. -/
def pmfKinPPair (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) : PMF (ℕ × ℕ) :=
  (pmfKinP u hu hsum hS).bind fun i ↦ (pmfKinP u hu hsum hS).map fun j ↦ (i, j)

@[simp]
theorem pmfKinPPair_apply (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) (p : ℕ × ℕ) :
    pmfKinPPair u hu hsum hS p = ENNReal.ofReal (kinP u p.1 * kinP u p.2) := by
  rw [pmfKinPPair, PMF.bind_apply]
  have hterm : ∀ i : ℕ,
      pmfKinP u hu hsum hS i * ((pmfKinP u hu hsum hS).map fun j ↦ (i, j)) p =
        if i = p.1 then pmfKinP u hu hsum hS p.1 * pmfKinP u hu hsum hS p.2 else 0 := by
    intro i
    rw [PMF.map_apply]
    by_cases hi : i = p.1
    · rw [tsum_eq_single p.2]
      · split_ifs with hp
        · simp [hi]
        · exact False.elim (hp (Prod.ext hi.symm rfl))
      · intro b hb
        split_ifs with hp
        · exact False.elim (hb (congrArg Prod.snd hp).symm)
        · rfl
    · rw [tsum_congr fun a ↦ by
        split_ifs with hp
        · exact False.elim (hi (congrArg Prod.fst hp).symm)
        · rfl, tsum_zero, mul_zero]; simp [hi]
  simp_rw [hterm]
  rw [tsum_ite_eq, pmfKinP_apply, pmfKinP_apply,
    ← ENNReal.ofReal_mul (kinP_nonneg hu hS.le p.1)]

theorem exists_ne_three_pos_kinP {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hS : 0 < sideSum u) (hp3 : kinP u 3 < 1) : ∃ k : ℕ, k ≠ 3 ∧ 0 < kinP u k := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ k, k ≠ 3 → kinP u k = 0 := fun k hk ↦
    le_antisymm (hnone k hk) (kinP_nonneg hu hS.le k)
  have hsum1 : ∑' k : ℕ, kinP u k = 1 := tsum_kinP_eq_one hS.ne'
  have honly : (∑' k : ℕ, kinP u k) = kinP u 3 := by
    have hrew : kinP u = fun k : ℕ ↦ if k = 3 then kinP u k else 0 := by
      funext k; split_ifs with hk
      · rfl
      · exact hzero k hk
    rw [hrew, tsum_ite_eq]; rfl
  linarith

theorem exists_non33_mem_support_pmfKinPPair {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    ∃ p ∈ {q : ℕ × ℕ | q ≠ (3, 3)}, p ∈ (pmfKinPPair u hu hsum hS).support := by
  obtain ⟨k, hk3, hkpos⟩ := exists_ne_three_pos_kinP hu hS hp3
  refine ⟨(k, k), fun heq ↦ hk3 (congrArg Prod.fst heq), ?_⟩
  rw [PMF.mem_support_iff, pmfKinPPair_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos hkpos hkpos

/-- Conditioned face-merging pair PMF `(Σ₁, Σ₂) | (Σ₁, Σ₂) ≠ (3, 3)` (`manuscript.tex:987-992`).
-/
def pmfCondPair (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) : PMF (ℕ × ℕ) :=
  (pmfKinPPair u hu hsum hS).filter {p : ℕ × ℕ | p ≠ (3, 3)}
    (exists_non33_mem_support_pmfKinPPair hu hsum hS hp3)

theorem kinP_three_sq_lt_one {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k) (hS : 0 ≤ sideSum u)
    (hp3 : kinP u 3 < 1) : (kinP u 3) ^ 2 < 1 := by
  have hnn : 0 ≤ kinP u 3 := kinP_nonneg hu hS 3
  nlinarith

theorem summable_kinP_prod {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 ≤ sideSum u) :
    Summable (fun p : ℕ × ℕ ↦ kinP u p.1 * kinP u p.2) :=
  (summable_kinP hsum).mul_of_nonneg (summable_kinP hsum) (kinP_nonneg hu hS) (kinP_nonneg hu hS)

theorem tsum_kinP_prod_eq_one {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) :
    ∑' p : ℕ × ℕ, kinP u p.1 * kinP u p.2 = 1 := by
  have hsp := summable_kinP_prod hu hsum hS.le
  rw [← (summable_kinP hsum).tsum_mul_tsum (summable_kinP hsum) hsp,
    tsum_kinP_eq_one hS.ne', mul_one]

private theorem tsum_ite_ne_three_three {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) :
    (∑' p : ℕ × ℕ, if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0) =
      1 - (kinP u 3) ^ 2 := by
  have hsplit := (summable_kinP_prod hu hsum hS.le).tsum_eq_add_tsum_ite ((3, 3) : ℕ × ℕ)
  rw [tsum_kinP_prod_eq_one hu hsum hS] at hsplit
  have hcon : (∑' p : ℕ × ℕ, if p = (3, 3) then 0 else kinP u p.1 * kinP u p.2) =
      ∑' p : ℕ × ℕ, if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0 :=
    tsum_congr fun p ↦ by by_cases hp : p = (3, 3) <;> simp [hp]
  have hsq : kinP u (3, 3).1 * kinP u (3, 3).2 = (kinP u 3) ^ 2 := by dsimp; ring
  linarith

theorem tsum_indicator_pmfKinPPair {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) :
    ∑' p : ℕ × ℕ,
      ({q : ℕ × ℕ | q ≠ (3, 3)}.indicator (pmfKinPPair u hu hsum hS)) p =
      ENNReal.ofReal (1 - (kinP u 3) ^ 2) := by
  have hsp := summable_kinP_prod hu hsum hS.le
  have hnn : ∀ p : ℕ × ℕ, 0 ≤ kinP u p.1 * kinP u p.2 := fun p ↦
    mul_nonneg (kinP_nonneg hu hS.le p.1) (kinP_nonneg hu hS.le p.2)
  have hsp_ite := summable_ite_of_nonneg hsp hnn (· ≠ (3, 3))
  have hnn_ite : ∀ p : ℕ × ℕ,
      0 ≤ (if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0) := fun p ↦ by
    split_ifs <;> [exact hnn p; exact le_rfl]
  have hind : (fun p : ℕ × ℕ ↦
      ({q : ℕ × ℕ | q ≠ (3, 3)}.indicator (pmfKinPPair u hu hsum hS)) p) =
      fun p : ℕ × ℕ ↦ ENNReal.ofReal (if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0) := by
    funext p; by_cases hp : p ≠ (3, 3)
    · simp [Set.indicator_of_mem, hp]
    · simp [Set.indicator_of_notMem, hp]
  rw [hind, ← ENNReal.ofReal_tsum_of_nonneg hnn_ite hsp_ite,
    tsum_ite_ne_three_three hu hsum hS]

theorem pairProb_nonneg {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k) (hS : 0 ≤ sideSum u)
    (hp3 : (kinP u 3) ^ 2 < 1) (i j : ℕ) : 0 ≤ pairProb u i j := by
  rw [pairProb_def]; split_ifs
  · exact div_nonneg (mul_nonneg (kinP_nonneg hu hS i) (kinP_nonneg hu hS j)) (by linarith)
  · exact le_rfl

theorem summable_pairProb {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) :
    Summable (fun p : ℕ × ℕ ↦ pairProb u p.1 p.2) := by
  have hfn : (fun p : ℕ × ℕ ↦ pairProb u p.1 p.2) =
      fun p : ℕ × ℕ ↦ (if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0) /
        (1 - (kinP u 3) ^ 2) := by
    funext p; rw [pairProb_def]; split_ifs <;> simp
  rw [hfn]
  have hsp := summable_kinP_prod hu hsum hS.le
  exact (summable_ite_of_nonneg hsp
    (fun p ↦ mul_nonneg (kinP_nonneg hu hS.le p.1) (kinP_nonneg hu hS.le p.2))
    (· ≠ (3, 3))).div_const _

@[simp]
theorem pmfCondPair_apply (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) (p : ℕ × ℕ) :
    pmfCondPair u hu hsum hS hp3 p = ENNReal.ofReal (pairProb u p.1 p.2) := by
  rw [pmfCondPair, PMF.filter_apply, tsum_indicator_pmfKinPPair]
  have hden_pos : 0 < 1 - (kinP u 3) ^ 2 := by linarith [kinP_three_sq_lt_one hu hS.le hp3]
  rw [pairProb_def]
  by_cases hp : p ≠ (3, 3)
  · rw [Set.indicator_of_mem hp, pmfKinPPair_apply, ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (mul_nonneg (kinP_nonneg hu hS.le p.1) (kinP_nonneg hu hS.le p.2))]
    simp [hp, div_eq_mul_inv]
  · simp [Set.indicator_of_notMem, hp]

theorem tsum_pairProb_prod_eq_one {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    ∑' p : ℕ × ℕ, pairProb u p.1 p.2 = 1 := by
  have hden_pos : 0 < 1 - (kinP u 3) ^ 2 := by linarith [kinP_three_sq_lt_one hu hS.le hp3]
  have hfn : (fun p : ℕ × ℕ ↦ pairProb u p.1 p.2) =
      fun p : ℕ × ℕ ↦ (if p ≠ (3, 3) then kinP u p.1 * kinP u p.2 else 0) /
        (1 - (kinP u 3) ^ 2) := by
    funext p; rw [pairProb_def]; split_ifs <;> simp
  rw [hfn, tsum_div_const, tsum_ite_ne_three_three hu hsum hS, div_self hden_pos.ne']

theorem tsum_pairProb_eq_one {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    ∑' i : ℕ, ∑' j : ℕ, (if (i, j) ≠ (3, 3) then pairProb u i j else 0) = 1 := by
  have hrew : ∀ i j : ℕ, (if (i, j) ≠ (3, 3) then pairProb u i j else 0) = pairProb u i j :=
    fun i j ↦ by rw [pairProb_def]; split_ifs <;> rfl
  simp_rw [hrew]
  rw [← tsum_prod_of_summable (summable_pairProb hu hsum hS),
    tsum_pairProb_prod_eq_one hu hsum hS hp3]

theorem cond_pmfKinPPair_eq_pmfCondPair (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    (pmfKinPPair u hu hsum hS).toMeasure[|{p : ℕ × ℕ | p ≠ (3, 3)}] =
      (pmfCondPair u hu hsum hS hp3).toMeasure := by
  ext s _
  rw [cond_apply (Set.to_countable _).measurableSet, PMF.toMeasure_apply_eq_tsum,
    PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p ∈ s
  · rw [Set.indicator_of_mem hp, pmfCondPair, PMF.filter_apply]
    by_cases hne : p ≠ (3, 3)
    · have hmem : p ∈ {p | p ≠ (3, 3)} ∩ s := ⟨hne, hp⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hne, mul_comm]
    · have hnmem : p ∉ {p | p ≠ (3, 3)} ∩ s := fun h ↦ hne h.1
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hne, mul_zero, zero_mul]
  · have hnmem : p ∉ {p | p ≠ (3, 3)} ∩ s := fun h ↦ hp h.2
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnmem, mul_zero]

theorem tsum_pairProb_row {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) (n : ℕ) :
    ∑' j : ℕ, pairProb u n j =
      if n = 3 then kinP u 3 / (1 + kinP u 3)
      else if 4 ≤ n then kinP u n / (1 - (kinP u 3) ^ 2)
      else 0 := by
  have hden_pos : 0 < 1 - (kinP u 3) ^ 2 := by linarith [kinP_three_sq_lt_one hu hS.le hp3]
  have hsum1 : Summable (fun j : ℕ ↦ kinP u n * kinP u j / (1 - (kinP u 3) ^ 2)) :=
    ((summable_kinP hsum).mul_left _).div_const _
  by_cases hn3 : n = 3
  · subst hn3
    have hsplit := hsum1.tsum_eq_add_tsum_ite (3 : ℕ)
    have hfull : (∑' j : ℕ, kinP u 3 * kinP u j / (1 - (kinP u 3) ^ 2)) =
        kinP u 3 / (1 - (kinP u 3) ^ 2) := by
      rw [tsum_div_const, tsum_mul_left, tsum_kinP_eq_one hS.ne', mul_one]
    have hrew : (fun j : ℕ ↦ pairProb u 3 j) =
        fun j : ℕ ↦ if j = 3 then 0 else kinP u 3 * kinP u j / (1 - (kinP u 3) ^ 2) := by
      funext j; rw [pairProb_def]
      by_cases hj : j = 3
      · subst hj; simp
      · simp [hj, show (3, j) ≠ (3, 3) from fun h ↦ hj (congrArg Prod.snd h)]
    rw [hrew]
    have hdiff : (∑' j : ℕ, if j = 3 then 0 else kinP u 3 * kinP u j / (1 - (kinP u 3) ^ 2)) =
        kinP u 3 / (1 - (kinP u 3) ^ 2) - kinP u 3 * kinP u 3 / (1 - (kinP u 3) ^ 2) := by
      linarith
    rw [hdiff]
    simp only [↓reduceIte]
    have h1p : 1 + kinP u 3 ≠ 0 := by linarith [kinP_nonneg hu hS.le 3]
    have h1m : 1 - kinP u 3 ≠ 0 := by linarith
    field_simp [hden_pos.ne', h1p, h1m]; ring
  · by_cases hn4 : 4 ≤ n
    · have hrew : (fun j : ℕ ↦ pairProb u n j) =
          fun j : ℕ ↦ kinP u n * kinP u j / (1 - (kinP u 3) ^ 2) := by
        funext j; rw [pairProb_def]
        simp [show (n, j) ≠ (3, 3) from fun h ↦ hn3 (congrArg Prod.fst h)]
      rw [hrew, tsum_div_const, tsum_mul_left, tsum_kinP_eq_one hS.ne', mul_one]
      simp [hn3, hn4]
    · have h0 : ∀ j, pairProb u n j = 0 := fun _ ↦ pairProb_eq_zero_of_lt_left (by omega)
      simp_rw [h0]; simp [hn3, hn4]

theorem tsum_pairProb_col (u : ℕ → ℝ) (n : ℕ) :
    ∑' i : ℕ, pairProb u i n = ∑' j : ℕ, pairProb u n j := by
  refine tsum_congr fun i ↦ ?_
  rw [pairProb_def, pairProb_def]
  by_cases h : (i, n) = (3, 3)
  · rcases Prod.ext_iff.1 h with ⟨rfl, rfl⟩; simp
  · have h' : (n, i) ≠ (3, 3) := fun heq ↦ h (by rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩; rfl)
    simp [h, h', mul_comm]

theorem lossFace_eq_tsum_pairProb {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) (n : ℕ) :
    lossFace u n = (∑' j : ℕ, pairProb u n j) + (∑' i : ℕ, pairProb u i n) := by
  rw [tsum_pairProb_col, tsum_pairProb_row hu hsum hS hp3 n, lossFace_eq_kinP]
  split_ifs <;> ring

theorem integral_pmfCondPair_indicator_count (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) (n : ℕ) :
    ∫ p : ℕ × ℕ, ((if p.1 = n then (1 : ℝ) else 0) + (if p.2 = n then (1 : ℝ) else 0))
      ∂(pmfCondPair u hu hsum hS hp3).toMeasure = lossFace u n := by
  let μ := (pmfCondPair u hu hsum hS hp3).toMeasure
  let f : ℕ × ℕ → ℝ := fun p ↦
    (if p.1 = n then (1 : ℝ) else 0) + (if p.2 = n then (1 : ℝ) else 0)
  have hf_meas : AEStronglyMeasurable f μ :=
    (Measurable.of_discrete (α := ℕ × ℕ)).aestronglyMeasurable
  have hf_bd : ∀ᵐ p ∂μ, ‖f p‖ ≤ 2 := ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; split_ifs <;> linarith)]
    dsimp [f]; split_ifs <;> linarith
  rw [MeasureTheory.integral_countable (Integrable.of_bound hf_meas 2 hf_bd)]
  have hpp_nn := pairProb_nonneg hu hS.le (kinP_three_sq_lt_one hu hS.le hp3)
  have hreal : ∀ p : ℕ × ℕ, μ.real {p} = pairProb u p.1 p.2 := fun p ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (Set.to_countable _).measurableSet,
      pmfCondPair_apply, ENNReal.toReal_ofReal (hpp_nn p.1 p.2)]
  have hsum_p := summable_pairProb hu hsum hS
  have hsum1 : Summable (fun p : ℕ × ℕ ↦ pairProb u p.1 p.2 * if p.1 = n then 1 else 0) :=
    (summable_ite_of_nonneg hsum_p (fun p ↦ hpp_nn p.1 p.2) (fun p ↦ p.1 = n)).congr
      fun p ↦ by split_ifs <;> simp
  have hsum2 : Summable (fun p : ℕ × ℕ ↦ pairProb u p.1 p.2 * if p.2 = n then 1 else 0) :=
    (summable_ite_of_nonneg hsum_p (fun p ↦ hpp_nn p.1 p.2) (fun p ↦ p.2 = n)).congr
      fun p ↦ by split_ifs <;> simp
  have hrew : (fun p : ℕ × ℕ ↦ μ.real {p} • f p) =
      fun p : ℕ × ℕ ↦
        (pairProb u p.1 p.2 * (if p.1 = n then 1 else 0)) +
          (pairProb u p.1 p.2 * (if p.2 = n then 1 else 0)) := by
    funext p; rw [smul_eq_mul, hreal p]; dsimp [f]; ring
  rw [hrew, hsum1.tsum_add hsum2, tsum_prod_of_summable hsum1, tsum_prod_of_summable hsum2]
  have hleft : (∑' i : ℕ, ∑' j : ℕ, pairProb u i j * if i = n then (1 : ℝ) else 0) =
      ∑' j : ℕ, pairProb u n j := by
    have h1 : (fun i : ℕ ↦ ∑' j : ℕ, pairProb u i j * if i = n then (1 : ℝ) else 0) =
        fun i : ℕ ↦ if i = n then ∑' j : ℕ, pairProb u n j else 0 := by
      funext i; by_cases hi : i = n <;> simp [hi]
    rw [h1, tsum_ite_eq]
  have hright : (∑' i : ℕ, ∑' j : ℕ, pairProb u i j * if j = n then (1 : ℝ) else 0) =
      ∑' i : ℕ, pairProb u i n :=
    tsum_congr fun i ↦ by
      have h2 : (fun j : ℕ ↦ pairProb u i j * if j = n then (1 : ℝ) else 0) =
          fun j : ℕ ↦ if j = n then pairProb u i n else 0 := by
        funext j; by_cases hj : j = n <;> simp [hj]
      rw [h2, tsum_ite_eq]
  rw [hleft, hright, lossFace_eq_tsum_pairProb hu hsum hS hp3 n]

theorem integral_cond_indicator_count (u : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) (n : ℕ) :
    ∫ p : ℕ × ℕ, ((if p.1 = n then (1 : ℝ) else 0) + (if p.2 = n then (1 : ℝ) else 0))
      ∂((pmfKinPPair u hu hsum hS).toMeasure[|{p : ℕ × ℕ | p ≠ (3, 3)}]) =
      if n = 3 then 2 * kinP u 3 / (1 + kinP u 3)
      else if 4 ≤ n then 2 * kinP u n / (1 - (kinP u 3) ^ 2)
      else 0 := by
  rw [cond_pmfKinPPair_eq_pmfCondPair u hu hsum hS hp3,
    integral_pmfCondPair_indicator_count u hu hsum hS hp3 n, lossFace_eq_kinP]

end ConditionalExpectation

section ExplicitGrowthFormulas

theorem totalGrowthH_three (u : ℕ → ℝ) :
    totalGrowthH u 3 =
      2 * kinP u 3 * kinP u 4 / (1 - (kinP u 3) ^ 2) - 2 * kinP u 3 / (1 + kinP u 3) +
        2 * kinPTilde u 4 := by
  rw [totalGrowthH_def, gainFace_def, gainEdge_def, lossFace_eq_kinP, lossEdge_def,
    kinPTilde_of_lt (by omega : 3 < 4)]
  have hIcc : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  rw [show (3 + 1 : ℕ) = 4 by rfl, hIcc, Finset.sum_pair (by decide)]
  norm_num [pairProb_def]; ring

theorem totalGrowthH_four (u : ℕ → ℝ) :
    totalGrowthH u 4 =
      ((kinP u 4) ^ 2 + 2 * (kinP u 3 * kinP u 5 - kinP u 4)) / (1 - (kinP u 3) ^ 2) +
        2 * (kinPTilde u 5 - kinPTilde u 4) := by
  rw [totalGrowthH_def, gainFace_def, gainEdge_def, lossFace_eq_kinP, lossEdge_def]
  have hIcc : Finset.Icc 3 5 = ({3, 4, 5} : Finset ℕ) := by decide
  rw [show (4 + 1 : ℕ) = 5 by rfl, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num [pairProb_def]; simp only [add_div]; ring

theorem totalGrowthH_five (u : ℕ → ℝ) :
    totalGrowthH u 5 =
      2 * (kinP u 3 * kinP u 6 + kinP u 4 * kinP u 5 - kinP u 5) / (1 - (kinP u 3) ^ 2) +
        2 * (kinPTilde u 6 - kinPTilde u 5) := by
  rw [totalGrowthH_def, gainFace_def, gainEdge_def, lossFace_eq_kinP, lossEdge_def]
  have hIcc : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by decide
  rw [show (5 + 1 : ℕ) = 6 by rfl, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num [pairProb_def]; ring

theorem totalGrowthH_six (u : ℕ → ℝ) :
    totalGrowthH u 6 =
      (2 * (kinP u 3 * kinP u 7 + kinP u 4 * kinP u 6 - kinP u 6) + (kinP u 5) ^ 2) /
          (1 - (kinP u 3) ^ 2) +
        2 * (kinPTilde u 7 - kinPTilde u 6) := by
  rw [totalGrowthH_def, gainFace_def, gainEdge_def, lossFace_eq_kinP, lossEdge_def]
  have hIcc : Finset.Icc 3 7 = ({3, 4, 5, 6, 7} : Finset ℕ) := by decide
  rw [show (6 + 1 : ℕ) = 7 by rfl, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num [pairProb_def]; simp only [add_div]; ring

end ExplicitGrowthFormulas

section FourGonCancellation

/-- Modified face-merging gain omitting the `C_n + C_4 \rightharpoonup C_n` terms `i = 4`
and `i = n` (`manuscript.tex:1041-1051`). -/
def gainFaceMod (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 3 (n + 1), if i = 4 ∨ i = n then 0 else pairProb u (4 + n - i) i

theorem gainFaceMod_def (u : ℕ → ℝ) (n : ℕ) :
    gainFaceMod u n =
      ∑ i ∈ Finset.Icc 3 (n + 1),
        if i = 4 ∨ i = n then 0 else pairProb u (4 + n - i) i := by rfl

/-- Modified face-merging loss omitting the `C_n + C_4 \rightharpoonup C_n` terms `p_{n,4}`
and `p_{4,n}` (accounting for the single shared `p_{4,4}` term when `n = 4`;
`manuscript.tex:1041-1051`). -/
def lossFaceMod (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' i : ℕ, ((if i ≠ 4 then pairProb u n i else 0) +
    (if i ≠ 4 then pairProb u i n else 0))) +
    if n = 4 then pairProb u 4 4 else 0

theorem lossFaceMod_def (u : ℕ → ℝ) (n : ℕ) :
    lossFaceMod u n =
      (∑' i : ℕ, ((if i ≠ 4 then pairProb u n i else 0) +
        (if i ≠ 4 then pairProb u i n else 0))) +
        if n = 4 then pairProb u 4 4 else 0 := by rfl

theorem gainFace_eq_gainFaceMod_add {u : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) :
    gainFace u n =
      gainFaceMod u n + pairProb u n 4 + if n = 4 then 0 else pairProb u 4 n := by
  rw [gainFace_def, gainFaceMod_def]
  have h4 : 4 ∈ Finset.Icc 3 (n + 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hn_mem : n ∈ Finset.Icc 3 (n + 1) := Finset.mem_Icc.2 ⟨hn, by omega⟩
  by_cases hn4 : n = 4
  · subst hn4
    have hite : (∑ i ∈ Finset.Icc 3 5, pairProb u (4 + 4 - i) i) =
        ∑ i ∈ Finset.Icc 3 5,
          ((if i = 4 ∨ i = 4 then 0 else pairProb u (4 + 4 - i) i) +
            if i = 4 then pairProb u 4 4 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = 4 <;> simp [hi]
    rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Icc 3 5) 4
      (fun _ ↦ pairProb u 4 4)]
    simp [Finset.mem_Icc]
  · have hite : (∑ i ∈ Finset.Icc 3 (n + 1), pairProb u (4 + n - i) i) =
        ∑ i ∈ Finset.Icc 3 (n + 1),
          ((if i = 4 ∨ i = n then 0 else pairProb u (4 + n - i) i) +
            (if i = 4 then pairProb u n 4 else 0) +
            if i = n then pairProb u 4 n else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi4 : i = 4
        · subst hi4; simp [Ne.symm hn4]
        · by_cases hin : i = n
          · subst hin; simp [hi4]
          · simp [hi4, hin]
    rw [hite, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.Icc 3 (n + 1)) 4 (fun _ ↦ pairProb u n 4),
      Finset.sum_ite_eq' (Finset.Icc 3 (n + 1)) n (fun _ ↦ pairProb u 4 n)]
    simp [h4, hn_mem, hn4]

theorem gainFaceMod_sub_lossFaceMod {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) {n : ℕ} (hn : 3 ≤ n) :
    gainFaceMod u n - lossFaceMod u n = gainFace u n - lossFace u n := by
  have hsum_p := summable_pairProb hu hsum hS
  have hpp_nn := pairProb_nonneg hu hS.le (kinP_three_sq_lt_one hu hS.le hp3)
  have hrow : Summable (fun j : ℕ ↦ pairProb u n j) :=
    hsum_p.comp_injective (i := fun j ↦ (n, j)) fun _ _ h ↦ (Prod.ext_iff.1 h).2
  have hcol : Summable (fun j : ℕ ↦ pairProb u j n) :=
    hsum_p.comp_injective (i := fun j ↦ (j, n)) fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hrow_ne := summable_ite_of_nonneg hrow (fun i ↦ hpp_nn n i) (· ≠ 4)
  have hcol_ne := summable_ite_of_nonneg hcol (fun i ↦ hpp_nn i n) (· ≠ 4)
  have hs1 : (∑' i : ℕ, pairProb u n i) =
      pairProb u n 4 + ∑' i : ℕ, if i ≠ 4 then pairProb u n i else 0 := by
    rw [hrow.tsum_eq_add_tsum_ite (4 : ℕ)]
    congr 1; exact tsum_congr fun i ↦ by by_cases hi : i = 4 <;> simp [hi]
  have hs2 : (∑' i : ℕ, pairProb u i n) =
      pairProb u 4 n + ∑' i : ℕ, if i ≠ 4 then pairProb u i n else 0 := by
    rw [hcol.tsum_eq_add_tsum_ite (4 : ℕ)]
    congr 1; exact tsum_congr fun i ↦ by by_cases hi : i = 4 <;> simp [hi]
  have hloss : lossFace u n =
      lossFaceMod u n + pairProb u n 4 + if n = 4 then 0 else pairProb u 4 n := by
    rw [lossFace_eq_tsum_pairProb hu hsum hS hp3 n, hs1, hs2, lossFaceMod_def,
      hrow_ne.tsum_add hcol_ne]
    by_cases hn4 : n = 4
    · subst hn4; simp only [↓reduceIte]; ring
    · simp only [hn4, ↓reduceIte]; ring
  rw [gainFace_eq_gainFaceMod_add hn, hloss]; ring

end FourGonCancellation

section OdeEquivalenceAndMomentSums

/-- Right-hand side of the kinetic ODE (`ode0`) for `n`-gon density (`manuscript.tex:940`). -/
def ode0RHS (u : ℕ → ℝ) (γ : ℝ) (n : ℕ) : ℝ :=
  γ * (gainFace u n + gainEdge u n - lossFace u n - lossEdge u n)

theorem ode0RHS_def (u : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    ode0RHS u γ n = γ * (gainFace u n + gainEdge u n - lossFace u n - lossEdge u n) := by rfl

/-- Right-hand side of the expanded kinetic ODE (`ode1`) (`manuscript.tex:1035`). -/
def ode1RHS (u : ℕ → ℝ) (γ : ℝ) (n : ℕ) : ℝ :=
  γ * ((∑ i ∈ Finset.Icc 3 (n + 1), kernelKF u (4 + n - i) i * u (4 + n - i) * u i) +
    2 * rateQE u (n + 1) * u (n + 1) - 2 * rateQF u n * u n - 2 * rateQE u n * u n)

theorem ode1RHS_def (u : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    ode1RHS u γ n =
      γ * ((∑ i ∈ Finset.Icc 3 (n + 1), kernelKF u (4 + n - i) i * u (4 + n - i) * u i) +
        2 * rateQE u (n + 1) * u (n + 1) - 2 * rateQF u n * u n - 2 * rateQE u n * u n) := by
  rfl

theorem totalGrowthH_eq_ode1 (u : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    totalGrowthH u n =
      (∑ i ∈ Finset.Icc 3 (n + 1), kernelKF u (4 + n - i) i * u (4 + n - i) * u i) +
        2 * rateQE u (n + 1) * u (n + 1) - 2 * rateQF u n * u n - 2 * rateQE u n * u n := by
  rw [totalGrowthH_def, gainFace_eq_kernelKF u hn, gainEdge_eq_rateQE u n,
    lossFace_def, lossEdge_eq_rateQE u n]

theorem ode0RHS_eq_ode1RHS (u : ℕ → ℝ) (γ : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    ode0RHS u γ n = ode1RHS u γ n := by
  rw [ode0RHS_def, ode1RHS_def, ← totalGrowthH_def, totalGrowthH_eq_ode1 u hn]

theorem ode0_iff_ode1 (u : ℝ → ℕ → ℝ) (γ : ℝ) (t : ℝ) (du : ℝ → ℕ → ℝ) :
    (∀ n : ℕ, 3 ≤ n → du t n = ode0RHS (u t) γ n) ↔
      (∀ n : ℕ, 3 ≤ n → du t n = ode1RHS (u t) γ n) := by
  constructor <;> intro h n hn
  · rw [h n hn, ode0RHS_eq_ode1RHS (u t) γ hn]
  · rw [h n hn, ← ode0RHS_eq_ode1RHS (u t) γ hn]

private abbrev faceIndexS1 : Set (ℕ × ℕ) :=
  {q : ℕ × ℕ | 3 ≤ q.1 ∧ 3 ≤ q.2 ∧ q.2 ≤ q.1 + 1}

private abbrev faceIndexS2 : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p ≠ (3, 3)}

private def faceIndexEquiv : faceIndexS1 ≃ faceIndexS2 where
  toFun q := ⟨(4 + q.1.1 - q.1.2, q.1.2), by
    rcases q with ⟨⟨n, i⟩, hn, hi, hin⟩; dsimp only
    refine ⟨by omega, hi, fun heq ↦ ?_⟩
    have h1 : 4 + n - i = 3 := congrArg Prod.fst heq
    have h2 : i = 3 := congrArg Prod.snd heq
    omega⟩
  invFun p := ⟨(p.1.1 + p.1.2 - 4, p.1.2), by
    rcases p with ⟨⟨a, b⟩, ha, hb, hab⟩; dsimp only
    refine ⟨?_, hb, by omega⟩
    by_cases ha3 : a = 3
    · have hb3 : b ≠ 3 := fun h ↦ hab (Prod.ext ha3 h)
      omega
    · omega⟩
  left_inv q := by
    rcases q with ⟨⟨n, i⟩, hn, hi, hin⟩
    apply Subtype.ext; apply Prod.ext
    · dsimp only; omega
    · rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ha, hb, hab⟩
    apply Subtype.ext; apply Prod.ext
    · dsimp only
      by_cases ha3 : a = 3
      · have hb3 : b ≠ 3 := fun h ↦ hab (Prod.ext ha3 h)
        omega
      · omega
    · rfl

private theorem summable_weighted_gainFace {u : ℕ → ℝ} (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hpp : ∀ i j, 0 ≤ pairProb u i j)
    (hw_prod : Summable (fun p : ℕ × ℕ ↦ w (p.1 + p.2 - 4) * pairProb u p.1 p.2)) :
    Summable (fun n : ℕ ↦ if 3 ≤ n then w n * gainFace u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then w n * gainFace u n else 0) =
        ∑' p : ℕ × ℕ, w (p.1 + p.2 - 4) * pairProb u p.1 p.2 := by
  classical
  let F1 : ℕ × ℕ → ℝ := fun q ↦
    if q ∈ faceIndexS1 then w q.1 * pairProb u (4 + q.1 - q.2) q.2 else 0
  let F2 : ℕ × ℕ → ℝ := fun p ↦
    if p ∈ faceIndexS2 then w (p.1 + p.2 - 4) * pairProb u p.1 p.2 else 0
  have hF2_eq : F2 = fun p : ℕ × ℕ ↦ w (p.1 + p.2 - 4) * pairProb u p.1 p.2 := by
    funext ⟨a, b⟩; dsimp only [F2]
    by_cases hp : (a, b) ∈ faceIndexS2
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      by_cases h3a : 3 ≤ a
      · by_cases h3b : 3 ≤ b
        · have hab : (a, b) = (3, 3) := by by_contra hne; exact hp ⟨h3a, h3b, hne⟩
          simp [pairProb_def, hab]
        · simp [pairProb_eq_zero_of_lt_right (show b < 3 by omega)]
      · simp [pairProb_eq_zero_of_lt_left (show a < 3 by omega)]
  have hF2_sum : Summable F2 := hF2_eq ▸ hw_prod
  have hcompat : ∀ q : faceIndexS1, F1 q.1 = F2 (faceIndexEquiv q).1 := by
    rintro ⟨⟨n, i⟩, hn, hi, hin⟩
    have hq : (n, i) ∈ faceIndexS1 := ⟨hn, hi, hin⟩
    have hp := (faceIndexEquiv ⟨(n, i), hq⟩).2
    have hid : (faceIndexEquiv ⟨(n, i), hq⟩).1.1 +
        (faceIndexEquiv ⟨(n, i), hq⟩).1.2 - 4 = n := by
      change (4 + n - i) + i - 4 = n; omega
    simp only [F1, F2, hq, hp, ↓reduceIte, hid]; rfl
  have hS1_sum : Summable (fun q : faceIndexS1 ↦ F1 q.1) :=
    ((faceIndexEquiv.summable_iff (f := fun p : faceIndexS2 ↦ F2 p.1)).2
      (hF2_sum.subtype (· ∈ faceIndexS2))).congr fun q ↦ (hcompat q).symm
  have hF1_null : ∀ q ∉ Set.range (Subtype.val : faceIndexS1 → ℕ × ℕ), F1 q = 0 :=
    fun q hq ↦ by
      dsimp only [F1]; split_ifs with hm
      · exact False.elim (hq ⟨⟨q, hm⟩, rfl⟩)
      · rfl
  have hF1_sum : Summable F1 := (Subtype.val_injective.summable_iff hF1_null).1 hS1_sum
  have hF1_nn : 0 ≤ F1 := fun q ↦ by
    dsimp only [F1]; split_ifs
    · exact mul_nonneg (hw q.1) (hpp (4 + q.1 - q.2) q.2)
    · exact le_rfl
  have hprod_equiv := (summable_prod_of_nonneg hF1_nn).1 hF1_sum
  have hslice : (fun n : ℕ ↦ ∑' i : ℕ, F1 (n, i)) =
      fun n : ℕ ↦ if 3 ≤ n then w n * gainFace u n else 0 := by
    funext n; by_cases hn : 3 ≤ n
    · simp only [hn, ↓reduceIte, gainFace_def, Finset.mul_sum]
      have hfin : (fun i : ℕ ↦ F1 (n, i)) =
          fun i : ℕ ↦
            if i ∈ Finset.Icc 3 (n + 1) then w n * pairProb u (4 + n - i) i else 0 := by
        funext i; dsimp only [F1]
        by_cases hi : i ∈ Finset.Icc 3 (n + 1)
        · rw [Finset.mem_Icc] at hi; simp [hn, hi.1, hi.2]
        · have hnot : (n, i) ∉ faceIndexS1 := fun h ↦ hi (Finset.mem_Icc.2 ⟨h.2.1, h.2.2⟩)
          simp [hi, hnot]
      rw [hfin, tsum_eq_sum (s := Finset.Icc 3 (n + 1)) (fun i hi ↦ by simp [hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · have h0 : ∀ i : ℕ, F1 (n, i) = 0 := fun i ↦ by
        dsimp only [F1]; split_ifs with hm
        · exact False.elim (hn hm.1)
        · rfl
      simp [h0, hn]
  refine ⟨hslice ▸ hprod_equiv.2, ?_⟩
  rw [← hslice, ← tsum_prod_of_summable hF1_sum]
  have hts_eq : ∑' q : ℕ × ℕ, F1 q = ∑' q : faceIndexS1, F1 q.1 :=
    (Subtype.val_injective.tsum_eq fun q hq ↦ by
      rw [Function.mem_support] at hq
      by_contra hnot; exact hq (hF1_null q hnot)).symm
  have heqv : (∑' q : faceIndexS1, F1 q.1) = ∑' p : faceIndexS2, F2 p.1 := by
    rw [← faceIndexEquiv.tsum_eq (fun p : faceIndexS2 ↦ F2 p.1)]
    exact tsum_congr hcompat
  have hF2_sub : ∑' p : faceIndexS2, F2 p.1 = ∑' p : ℕ × ℕ, F2 p :=
    Subtype.val_injective.tsum_eq fun p hp ↦ by
      rw [Function.mem_support] at hp; dsimp only [F2] at hp
      by_contra hnot; split_ifs at hp with hm
      · exact hnot ⟨⟨p, hm⟩, rfl⟩
      · exact hp rfl
  rw [hts_eq, heqv, hF2_sub, hF2_eq]

private theorem tsum_lossFace_weighted {u : ℕ → ℝ} (w : ℕ → ℝ) (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u) (hp3 : kinP u 3 < 1)
    (hw : ∀ n, 0 ≤ w n)
    (hw1 : Summable (fun p : ℕ × ℕ ↦ w p.1 * pairProb u p.1 p.2))
    (hw2 : Summable (fun p : ℕ × ℕ ↦ w p.2 * pairProb u p.1 p.2)) :
    Summable (fun n : ℕ ↦ if 3 ≤ n then w n * lossFace u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then w n * lossFace u n else 0) =
        (∑' p : ℕ × ℕ, w p.1 * pairProb u p.1 p.2) +
          (∑' p : ℕ × ℕ, w p.2 * pairProb u p.1 p.2) := by
  have hpp := pairProb_nonneg hu hS.le (kinP_three_sq_lt_one hu hS.le hp3)
  have hnn1 : ∀ p : ℕ × ℕ, 0 ≤ w p.1 * pairProb u p.1 p.2 :=
    fun p ↦ mul_nonneg (hw p.1) (hpp p.1 p.2)
  have hnn2 : ∀ p : ℕ × ℕ, 0 ≤ w p.1 * pairProb u p.2 p.1 :=
    fun p ↦ mul_nonneg (hw p.1) (hpp p.2 p.1)
  have hw2' : Summable (fun p : ℕ × ℕ ↦ w p.1 * pairProb u p.2 p.1) :=
    hw2.comp_injective Prod.swap_injective
  have hrow : Summable (fun n : ℕ ↦ ∑' j : ℕ, w n * pairProb u n j) :=
    ((summable_prod_of_nonneg hnn1).1 hw1).2
  have hcol : Summable (fun n : ℕ ↦ ∑' i : ℕ, w n * pairProb u i n) :=
    ((summable_prod_of_nonneg hnn2).1 hw2').2
  have hrew : (fun n : ℕ ↦ if 3 ≤ n then w n * lossFace u n else 0) =
      fun n : ℕ ↦ (∑' j : ℕ, w n * pairProb u n j) + (∑' i : ℕ, w n * pairProb u i n) := by
    funext n; split_ifs with hn
    · rw [lossFace_eq_tsum_pairProb hu hsum hS hp3 n, tsum_mul_left, tsum_mul_left]; ring
    · have hlt : n < 3 := by omega
      have h0 : ∀ k, w n * pairProb u n k = 0 := fun _ ↦ by
        rw [pairProb_eq_zero_of_lt_left hlt, mul_zero]
      have h0' : ∀ k, w n * pairProb u k n = 0 := fun _ ↦ by
        rw [pairProb_eq_zero_of_lt_right hlt, mul_zero]
      simp [h0, h0']
  rw [hrew]
  refine ⟨hrow.add hcol, ?_⟩
  rw [hrow.tsum_add hcol, ← tsum_prod_of_summable hw1,
    ← tsum_comm_of_summable (f := fun i j ↦ w j * pairProb u i j) hw2,
    ← tsum_prod_of_summable hw2]

private theorem summable_edge_shift {f : ℕ → ℝ} (hf : Summable f) (hf0 : f 0 = 0) :
    Summable (fun n : ℕ ↦ f (n + 1)) ∧ (∑' n : ℕ, f (n + 1)) = ∑' k : ℕ, f k := by
  refine ⟨(summable_nat_add_iff 1).2 hf, ?_⟩
  have hsh := hf.tsum_eq_zero_add
  rw [hf0, zero_add] at hsh
  exact hsh.symm

theorem tsum_totalGrowthH {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    ∑' n : ℕ, (if 3 ≤ n then totalGrowthH u n else 0) = -1 := by
  have hS4 : 0 < sideSumGeFour u := sideSumGeFour_pos_of_kinP_three_lt_one hsum hS hp3
  have hsum_p := summable_pairProb hu hsum hS
  have hpp := pairProb_nonneg hu hS.le (kinP_three_sq_lt_one hu hS.le hp3)
  have hgainF := summable_weighted_gainFace (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
    hpp (by simpa using hsum_p)
  have hlossF := tsum_lossFace_weighted (fun _ ↦ (1 : ℝ)) hu hsum hS hp3
    (fun _ ↦ by norm_num) (by simpa using hsum_p) (by simpa using hsum_p)
  have hs_all : Summable (fun k : ℕ ↦ 2 * kinPTilde u k) := (summable_kinPTilde hsum).mul_left 2
  have h0 : 2 * kinPTilde u 0 = 0 := by rw [kinPTilde_of_lt (by omega)]; ring
  have hsh := summable_edge_shift hs_all h0
  have hgainE : Summable (fun n : ℕ ↦ if 3 ≤ n then gainEdge u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then gainEdge u n else 0) = 2 := by
    have hrew : (fun n : ℕ ↦ if 3 ≤ n then gainEdge u n else 0) =
        fun n : ℕ ↦ 2 * kinPTilde u (n + 1) := by
      funext n; rw [gainEdge_def]; split_ifs with hn
      · rfl
      · rw [kinPTilde_of_lt (by omega)]; ring
    rw [hrew]; refine ⟨hsh.1, ?_⟩
    rw [hsh.2, tsum_mul_left, tsum_kinPTilde_eq_one hS4.ne', mul_one]
  have hlossE : Summable (fun n : ℕ ↦ if 3 ≤ n then lossEdge u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then lossEdge u n else 0) = 2 := by
    have hrew : (fun n : ℕ ↦ if 3 ≤ n then lossEdge u n else 0) =
        fun n : ℕ ↦ 2 * kinPTilde u n := by
      funext n; rw [lossEdge_def]; split_ifs with hn
      · rfl
      · rw [kinPTilde_of_lt (by omega)]; ring
    rw [hrew]; exact ⟨hs_all, by rw [tsum_mul_left, tsum_kinPTilde_eq_one hS4.ne', mul_one]⟩
  have hsplit : (fun n : ℕ ↦ if 3 ≤ n then totalGrowthH u n else 0) =
      fun n : ℕ ↦
        (if 3 ≤ n then gainFace u n else 0) + (if 3 ≤ n then gainEdge u n else 0) -
          (if 3 ≤ n then lossFace u n else 0) - (if 3 ≤ n then lossEdge u n else 0) := by
    funext n; split_ifs <;> [exact totalGrowthH_def u n; ring]
  have hgf1 : Summable (fun n : ℕ ↦ if 3 ≤ n then gainFace u n else 0) := by simpa using hgainF.1
  have hgf2 : ∑' n : ℕ, (if 3 ≤ n then gainFace u n else 0) = 1 := by
    simpa [tsum_pairProb_prod_eq_one hu hsum hS hp3] using hgainF.2
  have hlf1 : Summable (fun n : ℕ ↦ if 3 ≤ n then lossFace u n else 0) := by simpa using hlossF.1
  have hlf2 : ∑' n : ℕ, (if 3 ≤ n then lossFace u n else 0) = 2 := by
    have ht := hlossF.2
    simp only [one_mul, tsum_pairProb_prod_eq_one hu hsum hS hp3] at ht
    linarith
  rw [hsplit, ((hgf1.add hgainE.1).sub hlf1).tsum_sub hlossE.1,
    (hgf1.add hgainE.1).tsum_sub hlf1, hgf1.tsum_add hgainE.1,
    hgf2, hgainE.2, hlf2, hlossE.2]
  norm_num

theorem summable_mul_of_summable_sq_mul {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * u k)) :
    Summable (fun k : ℕ ↦ (k : ℝ) * u k) := by
  have h1_ge3 : Summable (fun k : ℕ ↦ if 3 ≤ k then (k : ℝ) * u k else 0) :=
    (summable_ite_ge hsum2 3).of_nonneg_of_le
      (fun k ↦ by
        split_ifs with hk
        · exact mul_nonneg (Nat.cast_nonneg _) (hu k hk)
        · exact le_rfl)
      (fun k ↦ by
        split_ifs with hk
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hk2 (hu k hk)
        · exact le_rfl)
  exact (summable_nat_add_iff 3).1 (((summable_nat_add_iff 3).2 h1_ge3).congr fun k ↦ by
    have hk : 3 ≤ k + 3 := by omega
    simp [hk])

theorem tsum_mul_totalGrowthH {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * u k)) (hS : 0 < sideSum u)
    (hp3 : kinP u 3 < 1) :
    ∑' n : ℕ, (if 3 ≤ n then (n : ℝ) * totalGrowthH u n else 0) = -6 := by
  have hsum := summable_mul_of_summable_sq_mul hu hsum2
  have hS4 : 0 < sideSumGeFour u := sideSumGeFour_pos_of_kinP_three_lt_one hsum hS hp3
  have hden_pos : 0 < 1 - (kinP u 3) ^ 2 := by linarith [kinP_three_sq_lt_one hu hS.le hp3]
  have hmul_kinP : Summable (fun k : ℕ ↦ (k : ℝ) * kinP u k) := by
    have hrew : (fun k : ℕ ↦ (k : ℝ) * kinP u k) =
        fun k : ℕ ↦ (if 3 ≤ k then (k : ℝ) ^ 2 * u k else 0) / sideSum u := by
      funext k; rw [kinP_def]; split_ifs <;> ring
    rw [hrew]; exact (summable_ite_ge hsum2 3).div_const _
  have hmul_kinP_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) * kinP u k := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (kinP_nonneg hu hS.le k)
  have hpp := pairProb_nonneg hu hS.le (kinP_three_sq_lt_one hu hS.le hp3)
  have hp1_pair : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * pairProb u p.1 p.2) := by
    have hprod := hmul_kinP.mul_of_nonneg (summable_kinP hsum) hmul_kinP_nn (kinP_nonneg hu hS.le)
    exact (hprod.div_const (1 - (kinP u 3) ^ 2)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hpp p.1 p.2))
      (fun p ↦ by
        rw [pairProb_def]; split_ifs
        · rw [show ((p.1 : ℝ) * kinP u p.1 * kinP u p.2) / (1 - (kinP u 3) ^ 2) =
              (p.1 : ℝ) * (kinP u p.1 * kinP u p.2 / (1 - (kinP u 3) ^ 2)) by ring]
        · rw [mul_zero]
          exact div_nonneg (mul_nonneg (hmul_kinP_nn p.1) (kinP_nonneg hu hS.le p.2)) hden_pos.le)
  have hp2_pair : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * pairProb u p.1 p.2) := by
    have hprod := (summable_kinP hsum).mul_of_nonneg hmul_kinP (kinP_nonneg hu hS.le) hmul_kinP_nn
    exact (hprod.div_const (1 - (kinP u 3) ^ 2)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hpp p.1 p.2))
      (fun p ↦ by
        rw [pairProb_def]; split_ifs
        · rw [show (kinP u p.1 * ((p.2 : ℝ) * kinP u p.2)) / (1 - (kinP u 3) ^ 2) =
              (p.2 : ℝ) * (kinP u p.1 * kinP u p.2 / (1 - (kinP u 3) ^ 2)) by ring]
        · rw [mul_zero]
          exact div_nonneg (mul_nonneg (kinP_nonneg hu hS.le p.1) (hmul_kinP_nn p.2)) hden_pos.le)
  have hsum_p := summable_pairProb hu hsum hS
  have hgainF : Summable (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * gainFace u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then (n : ℝ) * gainFace u n else 0) =
        (∑' p : ℕ × ℕ, (p.1 : ℝ) * pairProb u p.1 p.2) +
          (∑' p : ℕ × ℕ, (p.2 : ℝ) * pairProb u p.1 p.2) - 4 := by
    have hbd : Summable (fun p : ℕ × ℕ ↦ ((p.1 + p.2 - 4 : ℕ) : ℝ) * pairProb u p.1 p.2) := by
      refine (hp1_pair.add hp2_pair).of_nonneg_of_le
        (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hpp p.1 p.2)) fun p ↦ ?_
      have hle_nat : ((p.1 + p.2 - 4 : ℕ) : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        exact_mod_cast Nat.sub_le (p.1 + p.2) 4
      nlinarith [hpp p.1 p.2]
    obtain ⟨hs, hts⟩ := summable_weighted_gainFace (fun n ↦ (n : ℝ))
      (fun n ↦ Nat.cast_nonneg n) hpp hbd
    refine ⟨hs, ?_⟩
    have hrew : (fun p : ℕ × ℕ ↦ ((p.1 + p.2 - 4 : ℕ) : ℝ) * pairProb u p.1 p.2) =
        fun p : ℕ × ℕ ↦
          (p.1 : ℝ) * pairProb u p.1 p.2 + (p.2 : ℝ) * pairProb u p.1 p.2 -
            4 * pairProb u p.1 p.2 := by
      funext ⟨a, b⟩
      by_cases ha3 : 3 ≤ a
      · by_cases hb3 : 3 ≤ b
        · by_cases hab : (a, b) = (3, 3)
          · simp [pairProb_def, hab]
          · rw [Nat.cast_sub (by omega : 4 ≤ a + b), Nat.cast_add]; push_cast; ring
        · simp [pairProb_eq_zero_of_lt_right (show b < 3 by omega)]
      · simp [pairProb_eq_zero_of_lt_left (show a < 3 by omega)]
    rw [hts, hrew, (hp1_pair.add hp2_pair).tsum_sub (hsum_p.mul_left 4),
      hp1_pair.tsum_add hp2_pair, tsum_mul_left, tsum_pairProb_prod_eq_one hu hsum hS hp3, mul_one]
  have hlossF := tsum_lossFace_weighted (fun n ↦ (n : ℝ)) hu hsum hS hp3
    (fun n ↦ Nat.cast_nonneg n) hp1_pair hp2_pair
  have hmul_kinPTilde : Summable (fun k : ℕ ↦ (k : ℝ) * kinPTilde u k) := by
    have hrew : (fun k : ℕ ↦ (k : ℝ) * kinPTilde u k) =
        fun k : ℕ ↦ (if 4 ≤ k then (k : ℝ) ^ 2 * u k else 0) / sideSumGeFour u := by
      funext k; rw [kinPTilde_def]; split_ifs <;> ring
    rw [hrew]; exact (summable_ite_ge hsum2 4).div_const _
  have hs1_all : Summable (fun k : ℕ ↦ 2 * (k : ℝ) * kinPTilde u k) := by
    simpa [mul_assoc] using hmul_kinPTilde.mul_left 2
  have hs2_all : Summable (fun k : ℕ ↦ 2 * kinPTilde u k) := (summable_kinPTilde hsum).mul_left 2
  have hsh1 := summable_edge_shift hs1_all (by simp)
  have hsh2 := summable_edge_shift hs2_all (by rw [kinPTilde_of_lt (by omega)]; ring)
  have hgainE : Summable (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * gainEdge u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then (n : ℝ) * gainEdge u n else 0) =
        2 * (∑' k : ℕ, (k : ℝ) * kinPTilde u k) - 2 := by
    have hrew : (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * gainEdge u n else 0) =
        fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) * kinPTilde u (n + 1) - 2 * kinPTilde u (n + 1) := by
      funext n; rw [gainEdge_def]; split_ifs with hn
      · push_cast; ring
      · rw [kinPTilde_of_lt (by omega)]; ring
    rw [hrew]; refine ⟨hsh1.1.sub hsh2.1, ?_⟩
    rw [hsh1.1.tsum_sub hsh2.1, hsh1.2, hsh2.2,
      show (fun k : ℕ ↦ 2 * (k : ℝ) * kinPTilde u k) =
        fun k : ℕ ↦ 2 * ((k : ℝ) * kinPTilde u k) by funext k; ring,
      tsum_mul_left, tsum_mul_left, tsum_kinPTilde_eq_one hS4.ne', mul_one]
  have hlossE : Summable (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * lossEdge u n else 0) ∧
      (∑' n : ℕ, if 3 ≤ n then (n : ℝ) * lossEdge u n else 0) =
        2 * (∑' k : ℕ, (k : ℝ) * kinPTilde u k) := by
    have hrew : (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * lossEdge u n else 0) =
        fun n : ℕ ↦ 2 * ((n : ℝ) * kinPTilde u n) := by
      funext n; rw [lossEdge_def]; split_ifs with hn
      · ring
      · rw [kinPTilde_of_lt (by omega)]; ring
    rw [hrew]; exact ⟨hmul_kinPTilde.mul_left 2, tsum_mul_left⟩
  have hsplit : (fun n : ℕ ↦ if 3 ≤ n then (n : ℝ) * totalGrowthH u n else 0) =
      fun n : ℕ ↦
        (if 3 ≤ n then (n : ℝ) * gainFace u n else 0) +
          (if 3 ≤ n then (n : ℝ) * gainEdge u n else 0) -
          (if 3 ≤ n then (n : ℝ) * lossFace u n else 0) -
          (if 3 ≤ n then (n : ℝ) * lossEdge u n else 0) := by
    funext n; by_cases hn : 3 ≤ n
    · simp [hn, totalGrowthH_def]; ring
    · simp [hn]
  rw [hsplit, ((hgainF.1.add hgainE.1).sub hlossF.1).tsum_sub hlossE.1,
    (hgainF.1.add hgainE.1).tsum_sub hlossF.1, hgainF.1.tsum_add hgainE.1,
    hgainF.2, hgainE.2, hlossF.2, hlossE.2]
  ring

end OdeEquivalenceAndMomentSums

section SmoluchowskiSecondMoment

theorem smol_sq_diff (i j : ℝ) : (i + j) ^ 2 - i ^ 2 - j ^ 2 = 2 * i * j := by ring

/-- Blowup solution `m_2^S(t) = (1 - t)^{-1}` for Smoluchowski's multiplicative second-moment
ODE on `[0, 1)` (`manuscript.tex:1107`). -/
def m2Smol (t : ℝ) : ℝ := (1 - t)⁻¹

theorem m2Smol_def (t : ℝ) : m2Smol t = (1 - t)⁻¹ := by rfl

theorem m2Smol_zero : m2Smol 0 = 1 := by rw [m2Smol_def]; norm_num

theorem m2Smol_pos {t : ℝ} (ht : t < 1) : 0 < m2Smol t := by
  rw [m2Smol_def]; exact inv_pos.2 (sub_pos.2 ht)

theorem hasDerivAt_m2Smol {t : ℝ} (ht : t < 1) :
    HasDerivAt m2Smol ((m2Smol t) ^ 2) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext x; simp
    · norm_num
  have hinv := hsub.inv (sub_ne_zero.2 (ne_of_gt ht))
  change HasDerivAt m2Smol (-(-1) / (1 - t) ^ 2) t at hinv
  convert hinv using 1
  rw [m2Smol_def]; field_simp [sub_ne_zero.2 (ne_of_gt ht)]

theorem eq_m2Smol_of_hasDerivAt {m : ℝ → ℝ} (hm0 : m 0 = 1)
    (hm_pos : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < m s)
    (hm_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt m ((m s) ^ 2) s)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    m t = m2Smol t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hm0, m2Smol_zero]
  · let g : ℝ → ℝ := fun s ↦ (m s)⁻¹ - (1 - s)
    have hg_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g 0 s := by
      intro s hs
      have h1 := (hm_deriv s hs).inv (ne_of_gt (hm_pos s hs))
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
        · ext x; simp
        · norm_num
      have hdiff := h1.sub h2
      convert hdiff using 1
      field_simp [ne_of_gt (hm_pos s hs)]; ring
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos
      (fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_deriv s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hgt0 : g t = g 0 := by
      have hsub : (g t - g 0) / (t - 0) = 0 := hc.symm
      rw [div_eq_zero_iff] at hsub
      rcases hsub with h | h <;> linarith
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hm0]; norm_num
    have hinv_eq : (m t)⁻¹ = 1 - t := by dsimp [g] at hgt0; linarith
    rw [← inv_inv (m t), hinv_eq, m2Smol_def]

end SmoluchowskiSecondMoment

section FoamSecondMoment

theorem foam_face_sq_diff (i j : ℝ) :
    (i + j - 4) ^ 2 - i ^ 2 - j ^ 2 = 2 * i * j - 8 * (i + j) + 16 := by ring

theorem foam_edge_sq_diff (k : ℝ) : (k - 1) ^ 2 - k ^ 2 = -2 * k + 1 := by ring

/-- First moment `m_1(u) = \sum_{j \ge 3} j u_j` (`manuscript.tex:1110`). -/
def moment1 (u : ℕ → ℝ) : ℝ := ∑' j : ℕ, if 3 ≤ j then (j : ℝ) * u j else 0

theorem moment1_def (u : ℕ → ℝ) :
    moment1 u = ∑' j : ℕ, if 3 ≤ j then (j : ℝ) * u j else 0 := by rfl

@[simp]
theorem moment1_eq_sideSum (u : ℕ → ℝ) : moment1 u = sideSum u := by rfl

/-- Second moment `m_2(u) = \sum_{j \ge 3} j^2 u_j` (`manuscript.tex:1110`). -/
def moment2 (u : ℕ → ℝ) : ℝ := ∑' j : ℕ, if 3 ≤ j then (j : ℝ) ^ 2 * u j else 0

theorem moment2_def (u : ℕ → ℝ) :
    moment2 u = ∑' j : ℕ, if 3 ≤ j then (j : ℝ) ^ 2 * u j else 0 := by rfl

/-- Formal growth rate of the second moment Eq. (`foam1nd`) (`manuscript.tex:1119`). -/
def foam1nd (u : ℕ → ℝ) : ℝ :=
  (∑' p : ℕ × ℕ,
      if 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ (p.1, p.2) ≠ (3, 3) then
        (2 * (p.1 : ℝ) * (p.2 : ℝ) - 8 * ((p.1 : ℝ) + (p.2 : ℝ)) + 16) *
          kernelKF u p.1 p.2 * u p.1 * u p.2
      else 0) +
    2 * ∑' k : ℕ, if 4 ≤ k then (-2 * (k : ℝ) + 1) * rateQE u k * u k else 0

theorem foam1nd_def (u : ℕ → ℝ) :
    foam1nd u =
      (∑' p : ℕ × ℕ,
          if 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ (p.1, p.2) ≠ (3, 3) then
            (2 * (p.1 : ℝ) * (p.2 : ℝ) - 8 * ((p.1 : ℝ) + (p.2 : ℝ)) + 16) *
              kernelKF u p.1 p.2 * u p.1 * u p.2
          else 0) +
        2 * ∑' k : ℕ, if 4 ≤ k then (-2 * (k : ℝ) + 1) * rateQE u k * u k else 0 := by rfl

/-- Corrected right-hand side of Eq. (`foam2nd`) (`manuscript.tex:1120`), repairing the printed
`- 126 u_3^2` to `+ 126 u_3^2`. -/
def exactFoam2ndRHS (m1 m2 u3 : ℝ) : ℝ :=
  (2 * m2 ^ 2 - 16 * m1 * m2 + 16 * m1 ^ 2 + 126 * u3 ^ 2) /
      (m1 ^ 2 * (1 - (3 * u3 / m1) ^ 2)) -
    (4 * m2 - 2 * m1 - 30 * u3) / (m1 - 3 * u3)

theorem exactFoam2ndRHS_def (m1 m2 u3 : ℝ) :
    exactFoam2ndRHS m1 m2 u3 =
      (2 * m2 ^ 2 - 16 * m1 * m2 + 16 * m1 ^ 2 + 126 * u3 ^ 2) /
          (m1 ^ 2 * (1 - (3 * u3 / m1) ^ 2)) -
        (4 * m2 - 2 * m1 - 30 * u3) / (m1 - 3 * u3) := by rfl

/-- Literal printed right-hand side of Eq. (`foam2nd`) (`manuscript.tex:1120`) with `- 126 u_3^2`,
provided for counterexample formalization. -/
def literalFoam2ndRHS (m1 m2 u3 : ℝ) : ℝ :=
  (2 * m2 ^ 2 - 16 * m1 * m2 + 16 * m1 ^ 2 - 126 * u3 ^ 2) /
      (m1 ^ 2 * (1 - (3 * u3 / m1) ^ 2)) -
    (4 * m2 - 2 * m1 - 30 * u3) / (m1 - 3 * u3)

theorem literalFoam2ndRHS_def (m1 m2 u3 : ℝ) :
    literalFoam2ndRHS m1 m2 u3 =
      (2 * m2 ^ 2 - 16 * m1 * m2 + 16 * m1 ^ 2 - 126 * u3 ^ 2) /
          (m1 ^ 2 * (1 - (3 * u3 / m1) ^ 2)) -
        (4 * m2 - 2 * m1 - 30 * u3) / (m1 - 3 * u3) := by rfl

theorem foam1nd_eq_exactFoam2ndRHS {u : ℕ → ℝ} (hu : ∀ k, 3 ≤ k → 0 ≤ u k)
    (hsum2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * u k)) (hS : 0 < sideSum u)
    (h3u : 3 * u 3 < sideSum u) :
    foam1nd u = exactFoam2ndRHS (moment1 u) (moment2 u) (u 3) := by
  have hsum1 := summable_mul_of_summable_sq_mul hu hsum2
  let f1 : ℕ → ℝ := fun k ↦ if 3 ≤ k then (k : ℝ) * u k else 0
  let f2 : ℕ → ℝ := fun k ↦ if 3 ≤ k then (k : ℝ) ^ 2 * u k else 0
  have hf1_nn : ∀ k, 0 ≤ f1 k := fun k ↦ by
    dsimp only [f1]; split_ifs with hk
    · exact mul_nonneg (Nat.cast_nonneg _) (hu k hk)
    · exact le_rfl
  have hf2_nn : ∀ k, 0 ≤ f2 k := fun k ↦ by
    dsimp only [f2]; split_ifs with hk
    · exact mul_nonneg (sq_nonneg _) (hu k hk)
    · exact le_rfl
  have hf1_sum : Summable f1 := summable_mul_geThree hsum1
  have hf2_sum : Summable f2 := summable_ite_ge hsum2 3
  have hf1_tsum : ∑' k, f1 k = moment1 u := by rw [moment1_def]
  have hf2_tsum : ∑' k, f2 k = moment2 u := by rw [moment2_def]
  have h22 := hf2_sum.mul_of_nonneg hf2_sum hf2_nn hf2_nn
  have h21 := hf2_sum.mul_of_nonneg hf1_sum hf2_nn hf1_nn
  have h12 := hf1_sum.mul_of_nonneg hf2_sum hf1_nn hf2_nn
  have h11 := hf1_sum.mul_of_nonneg hf1_sum hf1_nn hf1_nn
  let G : ℕ × ℕ → ℝ := fun p ↦
    2 * (f2 p.1 * f2 p.2) - 8 * (f2 p.1 * f1 p.2) -
      8 * (f1 p.1 * f2 p.2) + 16 * (f1 p.1 * f1 p.2)
  have hG_sum : Summable G :=
    (((h22.mul_left 2).sub (h21.mul_left 8)).sub (h12.mul_left 8)).add (h11.mul_left 16)
  have hG_tsum : ∑' p : ℕ × ℕ, G p =
      2 * (moment2 u) ^ 2 - 16 * moment1 u * moment2 u + 16 * (moment1 u) ^ 2 := by
    have hrew : G = fun p : ℕ × ℕ ↦
        (2 * (f2 p.1 * f2 p.2) - 8 * (f2 p.1 * f1 p.2) - 8 * (f1 p.1 * f2 p.2)) +
          16 * (f1 p.1 * f1 p.2) := rfl
    rw [hrew, (((h22.mul_left 2).sub (h21.mul_left 8)).sub (h12.mul_left 8)).tsum_add
        (h11.mul_left 16),
      ((h22.mul_left 2).sub (h21.mul_left 8)).tsum_sub (h12.mul_left 8),
      (h22.mul_left 2).tsum_sub (h21.mul_left 8),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      ← hf2_sum.tsum_mul_tsum hf2_sum h22, ← hf2_sum.tsum_mul_tsum hf1_sum h21,
      ← hf1_sum.tsum_mul_tsum hf2_sum h12, ← hf1_sum.tsum_mul_tsum hf1_sum h11,
      hf1_tsum, hf2_tsum]
    ring
  have hG_33 : G (3, 3) = -126 * (u 3) ^ 2 := by dsimp [G, f1, f2]; norm_num; ring
  have hG_ne : (∑' p : ℕ × ℕ, if p ≠ (3, 3) then G p else 0) =
      2 * (moment2 u) ^ 2 - 16 * moment1 u * moment2 u + 16 * (moment1 u) ^ 2 +
        126 * (u 3) ^ 2 := by
    have hsplit := hG_sum.tsum_eq_add_tsum_ite ((3, 3) : ℕ × ℕ)
    have hcon : (∑' p : ℕ × ℕ, if p = (3, 3) then 0 else G p) =
        ∑' p : ℕ × ℕ, if p ≠ (3, 3) then G p else 0 :=
      tsum_congr fun p ↦ by by_cases hp : p = (3, 3) <;> simp [hp]
    linarith
  have hm1_eq : moment1 u = sideSum u := rfl
  have hp3_eq : kinP u 3 = 3 * u 3 / moment1 u := by rw [kinP_def, hm1_eq]; norm_num
  have hface_rew : (fun p : ℕ × ℕ ↦
      if 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ (p.1, p.2) ≠ (3, 3) then
        (2 * (p.1 : ℝ) * (p.2 : ℝ) - 8 * ((p.1 : ℝ) + (p.2 : ℝ)) + 16) *
          kernelKF u p.1 p.2 * u p.1 * u p.2
      else 0) =
      fun p : ℕ × ℕ ↦
        (if p ≠ (3, 3) then G p else 0) /
          ((moment1 u) ^ 2 * (1 - (3 * u 3 / moment1 u) ^ 2)) := by
    funext ⟨i, j⟩
    by_cases h3i : 3 ≤ i
    · by_cases h3j : 3 ≤ j
      · by_cases hij : (i, j) ≠ (3, 3)
        · simp only [h3i, h3j, hij, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
          rw [kernelKF_def]
          simp only [h3i, h3j, hij, ne_eq, not_false_eq_true, ↓reduceIte, and_self, ← hp3_eq,
            ← hm1_eq]
          dsimp only [G, f1, f2]; simp only [h3i, h3j, ↓reduceIte]; ring
        · simp [not_not.1 hij]
      · have hij_or : ¬ (3 ≤ i ∧ 3 ≤ j ∧ (i, j) ≠ (3, 3)) := fun h ↦ h3j h.2.1
        simp only [hij_or, ↓reduceIte]
        by_cases hne : (i, j) ≠ (3, 3) <;> [dsimp only [G, f1, f2]; skip] <;> simp [h3j, hne]
    · have hij_or : ¬ (3 ≤ i ∧ 3 ≤ j ∧ (i, j) ≠ (3, 3)) := fun h ↦ h3i h.1
      simp only [hij_or, ↓reduceIte]
      by_cases hne : (i, j) ≠ (3, 3) <;> [dsimp only [G, f1, f2]; skip] <;> simp [h3i, hne]
  have hS4_eq : sideSumGeFour u = moment1 u - 3 * u 3 := by
    have hs := sideSum_eq_add_sideSumGeFour hsum1; linarith [hm1_eq]
  have hf1_ge4_sum := summable_ite_of_nonneg hf1_sum hf1_nn (4 ≤ ·)
  have hf2_ge4_sum := summable_ite_of_nonneg hf2_sum hf2_nn (4 ≤ ·)
  have hf1_ge4_tsum : ∑' k : ℕ, (if 4 ≤ k then f1 k else 0) = moment1 u - 3 * u 3 := by
    rw [← hS4_eq, sideSumGeFour_def]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f1]; split_ifs with h4 h3
    · rfl
    · omega
    · rfl
  have hf2_ge4_tsum : ∑' k : ℕ, (if 4 ≤ k then f2 k else 0) = moment2 u - 9 * u 3 := by
    have hsplit2 := hf2_sum.tsum_eq_add_tsum_ite (3 : ℕ)
    have h3val : f2 3 = 9 * u 3 := by dsimp [f2]; norm_num
    have hrew2 : (fun k : ℕ ↦ if k = 3 then 0 else f2 k) =
        fun k : ℕ ↦ if 4 ≤ k then f2 k else 0 := by
      funext k; dsimp only [f2]
      by_cases hk3 : k = 3
      · simp [hk3]
      · by_cases h3 : 3 ≤ k
        · simp [hk3, h3, show 4 ≤ k by omega]
        · simp [hk3, h3, show ¬ 4 ≤ k by omega]
    rw [h3val, hrew2, hf2_tsum] at hsplit2; linarith
  have hedge_rew : (fun k : ℕ ↦ if 4 ≤ k then (-2 * (k : ℝ) + 1) * rateQE u k * u k else 0) =
      fun k : ℕ ↦
        ((-2 : ℝ) * (if 4 ≤ k then f2 k else 0) + (if 4 ≤ k then f1 k else 0)) /
          (moment1 u - 3 * u 3) := by
    funext k; by_cases hk4 : 4 ≤ k
    · have hk3 : 3 ≤ k := by omega
      simp only [hk4, ↓reduceIte]; rw [rateQE_def, hS4_eq]; simp only [hk4, ↓reduceIte]
      dsimp only [f1, f2]; simp only [hk3, ↓reduceIte]; ring
    · simp [hk4]
  have hS_ne : moment1 u ≠ 0 := by rw [hm1_eq]; exact hS.ne'
  have hp3_nonneg : 0 ≤ 3 * u 3 / moment1 u := by
    rw [hm1_eq]; exact div_nonneg (mul_nonneg (by norm_num) (hu 3 (by omega))) hS.le
  have hp3_lt : 3 * u 3 / moment1 u < 1 := (div_lt_one (hm1_eq ▸ hS)).2 (hm1_eq ▸ h3u)
  have hden1 : (moment1 u) ^ 2 * (1 - (3 * u 3 / moment1 u) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hS_ne) (by nlinarith)
  have hden2 : moment1 u - 3 * u 3 ≠ 0 := by linarith [hm1_eq ▸ h3u]
  rw [foam1nd_def, hface_rew, tsum_div_const, hG_ne, hedge_rew, tsum_div_const,
    (hf2_ge4_sum.mul_left (-2)).tsum_add hf1_ge4_sum, tsum_mul_left, hf2_ge4_tsum, hf1_ge4_tsum,
    exactFoam2ndRHS_def]
  field_simp [hden1, hden2]; ring

end FoamSecondMoment

end Papers.arxiv_2101_00966
