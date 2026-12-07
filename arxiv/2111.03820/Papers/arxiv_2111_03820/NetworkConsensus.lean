module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03820.Defs
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Network Consensus, Inexact Proximal Transformation, and Error Bounds (`arXiv:2111.03820v2`)

Formalizes Section IV and Appendices B–C of Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, and
Lihua Xie, *Distributed stochastic proximal algorithm with random reshuffling for non-smooth
finite-sum optimization* (`arXiv:2111.03820v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2111_03820.netGamma`, `Papers.arxiv_2111_03820.netXi`,
  `Papers.arxiv_2111_03820.abs_commMatrix_sub_inv_le`,
  `Papers.arxiv_2111_03820.norm_epochConsensus_sub_mean_le`:
  Nedić–Ozdaglar (2009) Proposition 1 consensus bounds (`\eqref{vsubbarv}`).
* `Papers.arxiv_2111_03820.barx_inner_step`,
  `Papers.arxiv_2111_03820.epochConsensusMean_eq_sum`,
  `Papers.arxiv_2111_03820.norm_gradError_le`,
  `Papers.arxiv_2111_03820.proxError_le`, `Papers.arxiv_2111_03820.aver_up`:
  exact centralized transformation (`Proposition \ref{aver_up}`).
* `Papers.arxiv_2111_03820.ite_seq_a`, `Papers.arxiv_2111_03820.ite_seq_b`,
  `Papers.arxiv_2111_03820.ite_seq_c`: iterate norm and consensus bounds (`Lemma \ref{ite_seq}`).
* `Papers.arxiv_2111_03820.Cq`, `Papers.arxiv_2111_03820.Cq1`,
  `Papers.arxiv_2111_03820.Cq2`, `Papers.arxiv_2111_03820.qbound_lemma`,
  `Papers.arxiv_2111_03820.seqBe`, `Papers.arxiv_2111_03820.seqBeps`,
  `Papers.arxiv_2111_03820.seqBsqrtEps`, `Papers.arxiv_2111_03820.e_sum_pro`,
  `Papers.arxiv_2111_03820.sum_seqBe_le`, `Papers.arxiv_2111_03820.sum_seqBe_sq_le`,
  `Papers.arxiv_2111_03820.sum_mul_seqBeps_le`,
  `Papers.arxiv_2111_03820.sum_sqrt_mul_seqBsqrtEps_le`:
  polynomial-geometric error bounds (`Lemma \ref{qbound_lemma}`, `Proposition \ref{e_sum_pro}`).

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `Proposition \ref{aver_up}` & Appendix B `\eqref{xave_up}`–`\eqref{norm_vare}` (L685–701,
  L1124–1166): `barx_inner_step`, `epochConsensusMean_eq_sum`, `norm_gradError_le`,
  `proxError_le`, `aver_up`.
* `\eqref{vsubbarv}` (L1169, L1226–1231): `netGamma`, `netXi`, `abs_commMatrix_sub_inv_le`,
  `norm_epochConsensus_sub_mean_le`.
* `Lemma \ref{ite_seq}` & `\eqref{xn}`–`\eqref{ite_c}` (L1170–1252): `ite_seq_a`,
  `ite_seq_b_of_one_le`, `ite_seq_b`, `ite_seq_c`, `ite_seq_c'`.
* `Lemma \ref{qbound_lemma}` (L1255–1303): `Cq`, `Cq1`, `Cq2`, `qbound_lemma`.
* `Proposition \ref{e_sum_pro}` & `\eqref{bet}`–`\eqref{sqrtbvapt}` (L727–732, L1304–1337):
  `seqBe`, `seqBeps`, `seqBsqrtEps`, `e_sum_pro`, `summable_seqBe`,
  `summable_seqGammaBepsBound`, `summable_seqSqrtGammaBsqrtEpsBound`.

## Formalization Notes

* `qbound_lemma` holds unconditionally as stated in L1255–1260 by direct telescoping of
  `ite_seq_a` (`Cq2 = 0`), avoiding the sign flip in L1299 documented in
  `README.md#formalization-notes` Item 2.
-/

public section

namespace Papers.arxiv_2111_03820

open Filter Finset
open scoped BigOperators Matrix RealInnerProductSpace

variable {m n d : ℕ}

private lemma sum_fin_const_real (c : ℝ) : ∑ _j : Fin m, c = (m : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma inv_mul_sum_fin_le (hm : 0 < m) {f : Fin m → ℝ} {c : ℝ} (h : ∀ j, f j ≤ c) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, f j ≤ c := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ h j).trans_eq
    (sum_fin_const_real c)) (inv_nonneg.mpr hm_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])

private lemma norm_agentMean_sub_const_le (hm : 0 < m) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖agentMean u - x‖ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j - x‖ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show agentMean u - x = (m : ℝ)⁻¹ • ∑ j : Fin m, (u j - x) by
    rw [agentMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))

private lemma norm_agentMean_sub_le (hm : 0 < m) {u v : Fin m → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (h : ∀ j, ‖u j - v j‖ ≤ c) : ‖agentMean u - agentMean v‖ ≤ c := by
  rw [agentMean_def, agentMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))).trans
    (inv_mul_sum_fin_le hm h)

private lemma agentMean_eq_apply_of_eq_one (hm : m = 1)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) : agentMean v = v j := by
  rw [agentMean_def, Finset.sum_eq_single j (fun k _ hne ↦ absurd (Fin.ext (by omega)) hne)
    (fun h ↦ absurd (Finset.mem_univ j) h), hm]
  simp

/-! ### 1. Nedić–Ozdaglar (2009) Proposition 1 consensus bounds -/

section NedicOzdaglar

/-- Network consensus constant `Γ = 2 * (1 + η^(-(m - 1) * B)) / (1 - η^((m - 1) * B))`. -/
noncomputable def netGamma (m : ℕ) (N : TimeVaryingNetwork m) : ℝ :=
  2 * (1 + N.η ^ (-(((m - 1) * N.B : ℕ) : ℝ))) / (1 - N.η ^ (((m - 1) * N.B : ℕ)))

/-- Definitional formula for `netGamma`. -/
theorem netGamma_def (m : ℕ) (N : TimeVaryingNetwork m) : netGamma m N =
    2 * (1 + N.η ^ (-(((m - 1) * N.B : ℕ) : ℝ))) / (1 - N.η ^ (((m - 1) * N.B : ℕ))) := by
  rfl

/-- Network contraction factor `Ξ = (1 - η^((m - 1) * B))^(1 / ((m - 1) * B))`. -/
noncomputable def netXi (m : ℕ) (N : TimeVaryingNetwork m) : ℝ :=
  (1 - N.η ^ ((m - 1) * N.B)) ^ (((((m - 1) * N.B : ℕ) : ℝ))⁻¹)

/-- Definitional formula for `netXi`. -/
theorem netXi_def (m : ℕ) (N : TimeVaryingNetwork m) :
    netXi m N = (1 - N.η ^ ((m - 1) * N.B)) ^ (((((m - 1) * N.B : ℕ) : ℝ))⁻¹) := by rfl

/-- At `m = 1`, `netGamma 1 N = 0`. -/
@[simp] theorem netGamma_one (N : TimeVaryingNetwork 1) : netGamma 1 N = 0 := by
  simp [netGamma_def]

/-- At `m = 1`, `netXi 1 N = 1`. -/
@[simp] theorem netXi_one (N : TimeVaryingNetwork 1) : netXi 1 N = 1 := by
  simp [netXi_def]

private lemma one_le_block_len (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N) :
    1 ≤ (m - 1) * N.B := by
  simpa using Nat.mul_le_mul (by omega : 1 ≤ m - 1) hN.B_pos

private lemma eta_pow_block_lt_one (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N) :
    N.η ^ ((m - 1) * N.B) < 1 :=
  pow_lt_one₀ hN.η_pos.le hN.η_lt_one (by have := one_le_block_len hm hN; omega)

/-- Nonnegativity of `netGamma m N` under `Assumption2 N`. -/
theorem netGamma_nonneg {N : TimeVaryingNetwork m} (hN : Assumption2 N) : 0 ≤ netGamma m N :=
  div_nonneg (by have := Real.rpow_nonneg hN.η_pos.le (-(((m - 1) * N.B : ℕ) : ℝ)); linarith)
    (sub_nonneg.mpr (pow_le_one₀ hN.η_pos.le hN.η_lt_one.le))

/-- Strict lower bound `4 < netGamma m N` for `2 ≤ m` under `Assumption2 N`. -/
theorem four_lt_netGamma (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N) :
    4 < netGamma m N := by
  have hlt := eta_pow_block_lt_one hm hN
  have hinv : 1 < N.η ^ (-(((m - 1) * N.B : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hN.η_pos.le, Real.rpow_natCast]
    exact (one_lt_inv₀ (pow_pos hN.η_pos _)).mpr hlt
  rw [netGamma_def, lt_div_iff₀ (sub_pos.mpr hlt)]; linarith [pow_pos hN.η_pos ((m - 1) * N.B)]

private lemma inv_one_sub_eta_pow_le_netGamma (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) : (1 - N.η ^ ((m - 1) * N.B))⁻¹ ≤ netGamma m N := by
  rw [netGamma_def, div_eq_mul_inv]
  have hden := sub_pos.mpr (eta_pow_block_lt_one hm hN)
  have hr := Real.rpow_nonneg hN.η_pos.le (-(((m - 1) * N.B : ℕ) : ℝ))
  exact le_mul_of_one_le_left (inv_nonneg.mpr hden.le) (by linarith)

/-- Strict positivity `0 < netXi m N` for `2 ≤ m` under `Assumption2 N`. -/
theorem netXi_pos (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N) : 0 < netXi m N :=
  Real.rpow_pos_of_pos (sub_pos.mpr (eta_pow_block_lt_one hm hN)) _

/-- Strict upper bound `netXi m N < 1` for `2 ≤ m` under `Assumption2 N`. -/
theorem netXi_lt_one (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N) :
    netXi m N < 1 := by
  have hlen := one_le_block_len hm hN
  have hpos := sub_pos.mpr (eta_pow_block_lt_one hm hN)
  exact Real.rpow_lt_one hpos.le (by linarith [pow_pos hN.η_pos ((m - 1) * N.B)]) (by positivity)

/-- Nonnegativity `0 ≤ netXi m N` for all `m` under `Assumption2 N`. -/
theorem netXi_nonneg {N : TimeVaryingNetwork m} (hN : Assumption2 N) : 0 ≤ netXi m N := by
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp [netXi_def]
  · exact (netXi_pos (by omega) hN).le

/-- Upper bound `netXi m N ≤ 1` for all `m` under `Assumption2 N`. -/
theorem netXi_le_one {N : TimeVaryingNetwork m} (hN : Assumption2 N) : netXi m N ≤ 1 := by
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp [netXi_def]
  · exact (netXi_lt_one (by omega) hN).le

private lemma netXi_pow_succ_le {N : TimeVaryingNetwork m} (hN : Assumption2 N) (t : ℕ) :
    netXi m N ^ (t + 1) ≤ netXi m N ^ t := by
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (netXi_nonneg hN) t) (netXi_le_one hN)

/-- Product lower bound `1 ≤ netGamma m N * netXi m N` for `2 ≤ m` under `Assumption2 N`. -/
theorem one_le_netGamma_mul_netXi (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) : 1 ≤ netGamma m N * netXi m N := by
  have hpos := sub_pos.mpr (eta_pow_block_lt_one hm hN)
  have hle : 1 - N.η ^ ((m - 1) * N.B) ≤ 1 := by linarith [pow_pos hN.η_pos ((m - 1) * N.B)]
  have hlen : (1 : ℝ) ≤ ((m - 1) * N.B : ℕ) := by exact_mod_cast one_le_block_len hm hN
  have hxi := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hpos hle (inv_le_one_of_one_le₀ hlen))
  exact (inv_mul_cancel₀ hpos.ne').symm.trans_le
    (mul_le_mul (inv_one_sub_eta_pow_le_netGamma hm hN) hxi hpos.le (netGamma_nonneg hN))

private lemma mul_le_transitionProd_add {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    {s d₁ d₂ : ℕ} {v j u : Fin m} :
    Matrix.transitionProd N.adj (s + d₂) d₁ v j * Matrix.transitionProd N.adj s d₂ j u ≤
      Matrix.transitionProd N.adj s (d₁ + d₂) v u := by
  rw [Matrix.transitionProd_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun a ↦ Matrix.transitionProd N.adj (s + d₂) d₁ v a *
    Matrix.transitionProd N.adj s d₂ a u) (fun a _ ↦ mul_nonneg
    (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)
    (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)) (Finset.mem_univ j)

private lemma pow_eta_le_transitionProd_diag {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (s d : ℕ) (w : Fin m) : N.η ^ d ≤ Matrix.transitionProd N.adj s d w w := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', show d + 1 = 1 + d by omega]
    have h1 : N.η ≤ Matrix.transitionProd N.adj (s + d) 1 w w := by
      simpa using hN.diag_ge (s + d) w
    exact (mul_le_mul h1 ih (pow_nonneg hN.η_pos.le d)
      (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)).trans
      (mul_le_transitionProd_add hN)

private lemma pow_eta_le_transitionProd_block {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (k l : ℕ) (v j : Fin m) (hl : l < N.B) (hpos : 0 < N.adj (k + l) v j) :
    N.η ^ N.B ≤ Matrix.transitionProd N.adj k N.B v j := by
  have h1 : N.η ≤ Matrix.transitionProd N.adj (k + l) 1 v j := by
    simpa using hN.pos_ge (k + l) v j hpos
  have hmid : N.η ^ (l + 1) ≤ Matrix.transitionProd N.adj k (l + 1) v j := by
    rw [pow_succ', show l + 1 = 1 + l by omega]
    exact (mul_le_mul h1 (pow_eta_le_transitionProd_diag hN k l j) (pow_nonneg hN.η_pos.le l)
      (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)).trans
      (mul_le_transitionProd_add hN)
  rw [show N.B = (N.B - (l + 1)) + (l + 1) by omega, pow_add]
  exact (mul_le_mul (pow_eta_le_transitionProd_diag hN _ _ v) hmid (pow_nonneg hN.η_pos.le _)
    (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)).trans
    (mul_le_transitionProd_add hN)

private lemma mul_block_transitionProd_le {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    {s r : ℕ} {w j u : Fin m}
    (h1 : N.η ^ N.B ≤ Matrix.transitionProd N.adj (s + r * N.B) N.B w j)
    (h2 : N.η ^ (r * N.B) ≤ Matrix.transitionProd N.adj s (r * N.B) j u) :
    N.η ^ ((r + 1) * N.B) ≤ Matrix.transitionProd N.adj s ((r + 1) * N.B) w u := by
  rw [Nat.add_mul, one_mul, Nat.add_comm (r * N.B) N.B, pow_add]
  exact (mul_le_mul h1 h2 (pow_nonneg hN.η_pos.le _)
    (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)).trans
    (mul_le_transitionProd_add hN)

/-- **Reachability positivity over `(m - 1) * B` steps**: every entry of
`transitionProd N.adj s ((m - 1) * N.B)` is at least `N.η ^ ((m - 1) * N.B)`. -/
theorem pow_eta_le_transitionProd_mul (hm : 1 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (s : ℕ) (u v : Fin m) :
    N.η ^ ((m - 1) * N.B) ≤ Matrix.transitionProd N.adj s ((m - 1) * N.B) v u := by
  let R : ℕ → Finset (Fin m) := fun r ↦
    Finset.univ.filter fun w ↦ N.η ^ (r * N.B) ≤ Matrix.transitionProd N.adj s (r * N.B) w u
  have hmono : ∀ r : ℕ, R r ⊆ R (r + 1) := fun r w hw ↦ by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact mul_block_transitionProd_le hN (pow_eta_le_transitionProd_diag hN (s + r * N.B) N.B w) hw
  have hcard : ∀ r : ℕ, min (r + 1) m ≤ (R r).card := fun r ↦ by
    induction r with
    | zero => exact (min_le_left 1 m).trans (Finset.card_pos.mpr ⟨u, by simp [R]⟩)
    | succ r ih =>
      by_cases hfull : (R r).card = m
      · have := Finset.card_le_card (hmono r); omega
      · have hlt : (R r).card < m :=
          lt_of_le_of_ne ((R r).card_le_univ.trans_eq (Fintype.card_fin m)) hfull
        have hne : (R r : Set (Fin m)).Nonempty := Finset.card_pos.mp (by omega)
        have hnu : (R r : Set (Fin m)) ≠ Set.univ := fun hs ↦ hfull <| by
          simpa [Fintype.card_fin] using congrArg Finset.card (Finset.coe_eq_univ.mp hs)
        obtain ⟨j, hj, w, hw, hadj⟩ :=
          (hN.uniformlyConnected (s + r * N.B)).exists_adj_mem_notMem hne hnu
        simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_range] at hadj
        obtain ⟨l, hlB, hlpos⟩ := hadj
        simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hw_mem : w ∈ R (r + 1) := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          exact mul_block_transitionProd_le hN
            (pow_eta_le_transitionProd_block hN (s + r * N.B) l w j hlB hlpos) hj
        have hstep := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hw_mem, hmono r⟩)
        rw [Finset.card_insert_of_notMem (by simpa using hw)] at hstep; omega
  have hm_card : m ≤ (R (m - 1)).card := by
    have := hcard (m - 1); rwa [show min (m - 1 + 1) m = m by omega] at this
  have hv : v ∈ R (m - 1) := by
    rw [Finset.eq_univ_of_card _ (le_antisymm (R (m - 1)).card_le_univ
      (by rw [Fintype.card_fin]; omega))]
    exact Finset.mem_univ v
  simpa [R] using hv

/-- **Block Dobrushin contraction**: for `2 ≤ m`, every `(m - 1) * N.B`-step transition
product has Dobrushin coefficient at most `1 - N.η ^ ((m - 1) * N.B)`. -/
theorem dobrushinCoeff_transitionProd_le (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (s : ℕ) :
    @Matrix.dobrushinCoeff (Fin m) _ ⟨⟨0, by omega⟩⟩
        (Matrix.transitionProd N.adj s ((m - 1) * N.B)) ≤
      1 - N.η ^ ((m - 1) * N.B) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine Finset.sup'_le _ _ fun xy _ ↦ sub_le_sub_left ?_ 1
  let P := Matrix.transitionProd N.adj s ((m - 1) * N.B)
  exact (le_min (pow_eta_le_transitionProd_mul (by omega) hN s ⟨0, by omega⟩ xy.1)
    (pow_eta_le_transitionProd_mul (by omega) hN s ⟨0, by omega⟩ xy.2)).trans
    (Finset.single_le_sum (f := fun z : Fin m ↦ min (P xy.1 z) (P xy.2 z))
      (fun z _ ↦ le_min (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)
        (Matrix.transitionProd_nonneg hN.doublyStochastic _ _ _ _)) (Finset.mem_univ _))

private lemma abs_sub_mean_le_spanSeminorm (hm : 1 ≤ m) (v : Fin m → ℝ) (i : Fin m) :
    |v i - (m : ℝ)⁻¹ * ∑ a : Fin m, v a| ≤ @Matrix.spanSeminorm (Fin m) _ ⟨⟨0, hm⟩⟩ v := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show v i - (m : ℝ)⁻¹ * ∑ a : Fin m, v a = (m : ℝ)⁻¹ * ∑ a : Fin m, (v i - v a) by
    rw [Finset.sum_sub_distrib, sum_fin_const_real, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_ne,
      one_mul], abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun a _ ↦ Matrix.abs_sub_le_spanSeminorm v i a).trans_eq
      (sum_fin_const_real _)) (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq (by field_simp)

private lemma rpow_block_decay (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (d : ℕ) :
    (1 - N.η ^ ((m - 1) * N.B)) ^ (d / ((m - 1) * N.B)) ≤ netGamma m N * netXi m N ^ d := by
  set K := (m - 1) * N.B; set δ := 1 - N.η ^ K
  have hK := one_le_block_len hm hN; have hδ_pos := sub_pos.mpr (eta_pow_block_lt_one hm hN)
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith [pow_pos hN.η_pos K]
  have hexp : (d : ℝ) / K - 1 ≤ ((d / K : ℕ) : ℝ) := by
    have hmod : ((d % K : ℕ) : ℝ) < K := by exact_mod_cast Nat.mod_lt d hK
    have hdiv : (d : ℝ) = ((d / K : ℕ) : ℝ) * K + ((d % K : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod d K).symm.trans (by rw [mul_comm])
    rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hK)]; linarith
  have hrw : δ ^ ((d : ℝ) / K - 1) = δ⁻¹ * netXi m N ^ d := by
    rw [Real.rpow_sub hδ_pos, Real.rpow_one, div_eq_mul_inv (δ ^ _), mul_comm _ δ⁻¹, netXi_def,
      ← Real.rpow_natCast (δ ^ ((K : ℝ)⁻¹)) d, ← Real.rpow_mul hδ_pos.le,
      show (d : ℝ) / K = (K : ℝ)⁻¹ * d by ring]
  calc δ ^ (d / K) = δ ^ ((d / K : ℕ) : ℝ) := (Real.rpow_natCast δ (d / K)).symm
    _ ≤ δ ^ ((d : ℝ) / K - 1) := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt.le hexp
    _ = δ⁻¹ * netXi m N ^ d := hrw
    _ ≤ netGamma m N * netXi m N ^ d := mul_le_mul_of_nonneg_right
        (inv_one_sub_eta_pow_le_netGamma hm hN) (pow_nonneg (netXi_nonneg hN) d)

/-- Entrywise geometric consensus bound on arbitrary `d`-step transition products:
`|transitionProd N.adj s d i j - m⁻¹| ≤ netGamma m N * netXi m N ^ d`. -/
theorem abs_transitionProd_sub_inv_le (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (s d : ℕ) (i j : Fin m) :
    |Matrix.transitionProd N.adj s d i j - (m : ℝ)⁻¹| ≤ netGamma m N * netXi m N ^ d := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set K := (m - 1) * N.B; set δ := 1 - N.η ^ K
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (eta_pow_block_lt_one hm hN).le
  let u : Fin m → ℝ := Pi.single j 1
  have hu_span : Matrix.spanSeminorm u ≤ 1 := Matrix.spanSeminorm_le_iff.mpr fun x y ↦ by
    simp only [u, Pi.single_apply]; split_ifs <;> norm_num
  have hrowStoch : ∀ s₀ k,
      Matrix.transitionProd N.adj s₀ k ∈ Matrix.rowStochastic ℝ (Fin m) := fun s₀ k ↦
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (Matrix.transitionProd_mem_doublyStochastic hN.doublyStochastic s₀ k)).1
  have hblock : ∀ Q s₀ : ℕ,
      Matrix.spanSeminorm (Matrix.transitionProd N.adj s₀ (Q * K) *ᵥ u) ≤ δ ^ Q := by
    intro Q; induction Q with
    | zero => intro s₀; simpa using hu_span
    | succ Q ih =>
      intro s₀
      rw [Nat.add_mul, one_mul, Nat.add_comm (Q * K) K, Matrix.transitionProd_add,
        ← Matrix.mulVec_mulVec, pow_succ']
      exact (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul (hrowStoch _ _) _).trans
        (mul_le_mul (dobrushinCoeff_transitionProd_le hm hN _) (ih s₀)
          (Matrix.spanSeminorm_nonneg _) hδ_nn)
  let Q := d / K; let rem := d % K
  have hd_eq : d = rem + Q * K := by
    simpa [Q, rem, mul_comm, add_comm] using (Nat.div_add_mod d K).symm
  have hent : ∀ a, (Matrix.transitionProd N.adj s d *ᵥ u) a =
      Matrix.transitionProd N.adj s d a j := fun a ↦ by simp [u, Matrix.mulVec_single]
  have hcol : (m : ℝ)⁻¹ * ∑ a : Fin m, (Matrix.transitionProd N.adj s d *ᵥ u) a = (m : ℝ)⁻¹ := by
    simp_rw [hent, Matrix.sum_col_transitionProd hN.doublyStochastic s d j, mul_one]
  have hspan_d : Matrix.spanSeminorm (Matrix.transitionProd N.adj s d *ᵥ u) ≤ δ ^ Q := by
    rw [hd_eq, Matrix.transitionProd_add, ← Matrix.mulVec_mulVec]
    exact (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul (hrowStoch _ _) _).trans <|
      (mul_le_mul (Matrix.dobrushinCoeff_le_one (hrowStoch _ _)) (hblock Q s)
        (Matrix.spanSeminorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← hent i, ← hcol]
  exact (abs_sub_mean_le_spanSeminorm (by omega) _ i).trans
    (hspan_d.trans (rpow_block_decay hm hN d))

/-- Each communication matrix `commMatrix N t` is doubly stochastic under `Assumption2 N`. -/
theorem commMatrix_mem_doublyStochastic {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (t : ℕ) : commMatrix N t ∈ doublyStochastic ℝ (Fin m) := by
  rw [commMatrix_def]
  exact Matrix.timeVaryingTransition_mem_doublyStochastic hN.doublyStochastic _ _

/-- Entrywise consensus decay bound for `commMatrix N t` with exact exponent `t + 1`. -/
theorem abs_commMatrix_sub_inv_le (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (t : ℕ) (i j : Fin m) :
    |commMatrix N t i j - (m : ℝ)⁻¹| ≤ netGamma m N * netXi m N ^ (t + 1) := by
  rw [commMatrix_def, Matrix.timeVaryingTransition_of_le _ (Nat.le_add_right _ _),
    show commStart t + t + 1 - commStart t = t + 1 by omega]
  exact abs_transitionProd_sub_inv_le hm hN (commStart t) (t + 1) i j

/-- Entrywise consensus decay bound for `commMatrix N t` with exponent `t`. -/
theorem abs_commMatrix_sub_inv_le' (hm : 2 ≤ m) {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (t : ℕ) (i j : Fin m) :
    |commMatrix N t i j - (m : ℝ)⁻¹| ≤ netGamma m N * netXi m N ^ t :=
  (abs_commMatrix_sub_inv_le hm hN t i j).trans
    (mul_le_mul_of_nonneg_left (netXi_pow_succ_le hN t) (netGamma_nonneg hN))

/-- Consensus mean `v̄_t` equals the inner-end mean `x̄_t^n`. -/
theorem epochConsensusMean_eq_epochInnerMean (P : FiniteSumProblem m n d)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γ : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    epochConsensusMean P N γ x₀ ω t = epochInnerMean P N γ x₀ ω t n := by
  rw [epochConsensusMean_def, epochConsensus_def, epochInnerMean_def, agentMean_def, agentMean_def]
  congr 1; simp_rw [consensusVec_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← Finset.sum_smul,
      sum_col_of_mem_doublyStochastic (commMatrix_mem_doublyStochastic hN t) l, one_smul]

/-- For `m = 1`, consensus deviation `v_{j,t} - v̄_t` vanishes identically. -/
theorem epochConsensus_sub_mean_eq_zero_of_eq_one (hm : m = 1) (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (j : Fin m) :
    epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t = 0 := by
  rw [epochConsensusMean_def, agentMean_eq_apply_of_eq_one hm _ j, sub_self]

/-- Consensus deviation bound for `2 ≤ m` under `Assumption2 N`:
`‖v_{j,t} - v̄_t‖ ≤ Γ * Ξ^(t + 1) * ∑ l, ‖x_{l,t}^n‖`. -/
theorem norm_epochConsensus_sub_mean_le (hm : 2 ≤ m) (P : FiniteSumProblem m n d)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γ : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (j : Fin m) :
    ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ ≤
      netGamma m N * netXi m N ^ (t + 1) * ∑ l : Fin m, ‖epochInner P N γ x₀ ω t n l‖ := by
  rw [epochConsensusMean_eq_epochInnerMean P hN, epochConsensus_def, consensusVec_def,
    epochInnerMean_def, agentMean_def, Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun l _ ↦ (sub_smul (commMatrix N t j l) (m : ℝ)⁻¹ _).symm]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun l _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_commMatrix_sub_inv_le hm hN t j l)
      (norm_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm

/-- Consensus deviation bound with exponent `t`. -/
theorem norm_epochConsensus_sub_mean_le' (hm : 2 ≤ m) (P : FiniteSumProblem m n d)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γ : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (j : Fin m) :
    ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ ≤
      netGamma m N * netXi m N ^ t * ∑ l : Fin m, ‖epochInner P N γ x₀ ω t n l‖ :=
  (norm_epochConsensus_sub_mean_le hm P hN γ x₀ ω t j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (netXi_pow_succ_le hN t)
      (netGamma_nonneg hN)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

end NedicOzdaglar

/-! ### 2. Transformation of DPG-RR (`Proposition \ref{aver_up}`) -/

section AverUp

/-- Single inner-step mean identity:
`x̄_t^{i+1} = x̄_t^i - γ (∇ f̄_{π_t^i}(x̄_t^i) + e_t^i)` for `i < n`. -/
theorem barx_inner_step {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) {i : ℕ} (hi : i < n) :
    epochInnerMean P N γ x₀ ω t (i + 1) =
      epochInnerMean P N γ x₀ ω t i -
        γ • (gradient (P.sampleAvgFun (ω t ⟨i, hi⟩)) (epochInnerMean P N γ x₀ ω t i) +
          gradError P N γ x₀ ω t ⟨i, hi⟩) := by
  have hgrad : gradient (P.sampleAvgFun (ω t ⟨i, hi⟩)) (epochInnerMean P N γ x₀ ω t i) +
        gradError P N γ x₀ ω t ⟨i, hi⟩ = (m : ℝ)⁻¹ • ∑ j : Fin m,
        gradient (P.fLoc j (ω t ⟨i, hi⟩)) (epochInner P N γ x₀ ω t i j) := by
    rw [hA.gradient_sampleAvgFun_eq, gradError_def, ← smul_add, ← Finset.sum_add_distrib]
    exact congrArg ((m : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ by simp)
  rw [hgrad, epochInnerMean_def, epochInnerMean_def, agentMean_def, agentMean_def]
  have hs : ∀ j, epochInner P N γ x₀ ω t (i + 1) j = epochInner P N γ x₀ ω t i j -
      γ • gradient (P.fLoc j (ω t ⟨i, hi⟩)) (epochInner P N γ x₀ ω t i j) := fun j ↦ by
    rw [epochInner_def, innerIterates_succ_of_lt _ _ _ _ hi j, epochInner_def]
  simp_rw [hs, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
  simp_rw [smul_comm ((m : ℝ)⁻¹) γ]

private lemma epochInnerMean_eq_sub_sum_range {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ∀ k ≤ n, epochInnerMean P N γ x₀ ω t k = epochMean P N γ x₀ ω t -
      γ • ∑ i ∈ Finset.range k, (if hi : i < n then
        gradient (P.sampleAvgFun (ω t ⟨i, hi⟩)) (epochInnerMean P N γ x₀ ω t i) +
          gradError P N γ x₀ ω t ⟨i, hi⟩ else 0) := by
  intro k; induction k with
  | zero => intro _; simp [epochInnerMean_def, epochInner_def, epochMean_def]
  | succ k ih =>
    intro hk; have hk' : k < n := hk
    rw [barx_inner_step hA N γ x₀ ω t hk']
    conv_lhs => arg 1; rw [ih hk'.le]
    rw [Finset.sum_range_succ]; simp only [hk', ↓reduceDIte, smul_add]; abel

/-- Telescoped epoch mean identity:
`v̄_t = x̄_t - γ ∑_{i=0}^{n-1} (∇ f̄_{π_t^i}(x̄_t^i) + e_t^i)`. -/
theorem epochConsensusMean_eq_sum {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γ : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    epochConsensusMean P N γ x₀ ω t = epochMean P N γ x₀ ω t - γ • ∑ i : Fin n,
      (gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
        gradError P N γ x₀ ω t i) := by
  rw [epochConsensusMean_eq_epochInnerMean P hN,
    epochInnerMean_eq_sub_sum_range hA N γ x₀ ω t n le_rfl, ← Fin.sum_univ_eq_sum_range]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.isLt, ↓reduceDIte]

/-- Subgradient characterization: `γ⁻¹ • (x - prox_{γ, φ}(x)) ∈ ∂φ(prox_{γ, φ}(x))`. -/
theorem smul_sub_proximalReal_mem_subdiff {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    γ⁻¹ • (x - proximalReal P.φ γ x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun y ↦ (P.φ y : EReal)) (proximalReal P.φ γ x) := by
  simpa only [proximalReal_def, Real.coe_toNNReal γ hγ.le] using
    TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe P.φ)
      (convex_epigraph_coe hA.φ_convex) (lowerSemicontinuous_coe hA.continuous_phi)
      (Real.toNNReal_pos.mpr hγ) x

/-- Strict step bound `‖prox_{γ, φ}(x) - x‖ < γ * G_φ` for `0 < γ`. -/
theorem norm_proximalReal_sub_lt {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖proximalReal P.φ γ x - x‖ < γ * P.Gφ := by
  have hlt := hA.subgrad_bound _ _ (smul_sub_proximalReal_mem_subdiff hA hγ x)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), norm_sub_rev] at hlt
  exact (inv_mul_lt_iff₀ hγ).mp hlt

/-- Strict bound `γ⁻¹ * ‖z_{t+1} - v̄_t‖ < G_φ` on the exact centralized proximal step. -/
theorem inv_mul_norm_exactProxCenter_sub_lt {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    γ⁻¹ * ‖exactProxCenter P N γ x₀ ω t - epochConsensusMean P N γ x₀ ω t‖ < P.Gφ := by
  have hlt := norm_proximalReal_sub_lt hA hγ (epochConsensusMean P N γ x₀ ω t)
  rw [← exactProxCenter_def] at hlt; exact (inv_mul_lt_iff₀ hγ).mpr hlt

/-- Gradient averaging error bound: `‖e_t^i‖ ≤ (L / m) * ∑_j ‖x_{j,t}^i - x̄_t^i‖`. -/
theorem norm_gradError_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    ‖gradError P N γ x₀ ω t i‖ ≤ (P.L / m) * ∑ j : Fin m,
      ‖epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val‖ := by
  rw [gradError_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hsum : ‖∑ j : Fin m, (gradient (P.fLoc j (ω t i)) (epochInner P N γ x₀ ω t i.val j) -
        gradient (P.fLoc j (ω t i)) (epochInnerMean P N γ x₀ ω t i.val))‖ ≤
      P.L * ∑ j : Fin m, ‖epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val‖ :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (hA.smooth_loc j (ω t i)).lipschitz _ _).trans_eq
        (Finset.mul_sum _ _ _).symm
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    (by rw [div_eq_mul_inv]; ring)

/-- Nonnegativity of the proximal approximation error `proxError` for `0 < γ`. -/
theorem proxError_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    0 ≤ proxError P N γ x₀ ω t := by
  rw [proxError_def]; have := hA.Gφ_pos.le; positivity

/-- Proximal approximation error bound:
`ε_{t+1} ≤ (2 * G_φ / m) * ∑_j ‖v_{j,t} - v̄_t‖ + (2γ)⁻¹ * (m⁻¹ * ∑_j ‖v_{j,t} - v̄_t‖)^2`. -/
theorem proxError_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    proxError P N γ x₀ ω t ≤ (2 * P.Gφ / m) * ∑ j : Fin m,
        ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ +
      (2 * γ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖) ^ 2 := by
  set xbarNext := epochMean P N γ x₀ ω (t + 1)
  set vbar := epochConsensusMean P N γ x₀ ω t
  set zNext := exactProxCenter P N γ x₀ ω t
  have hxz : ‖xbarNext - zNext‖ ≤
      (m : ℝ)⁻¹ * ∑ j : Fin m, ‖epochConsensus P N γ x₀ ω t j - vbar‖ := by
    dsimp only [xbarNext]
    rw [epochMean_def]
    refine (norm_agentMean_sub_const_le hA.hm _ zNext).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg m)))
    dsimp only [zNext]
    rw [outerIterates_succ, exactProxCenter_def, ← epochInner_def, ← epochConsensus_def]
    exact prox_nonexpansive hA.φ_convex hA.continuous_phi hγ _ _
  have hsubg : P.Gφ + γ⁻¹ * ‖zNext - vbar‖ ≤ 2 * P.Gφ := by
    linarith [inv_mul_norm_exactProxCenter_sub_lt hA N hγ x₀ ω t]
  have h1 : ‖xbarNext - zNext‖ * (P.Gφ + γ⁻¹ * ‖zNext - vbar‖) ≤
      (2 * P.Gφ / m) * ∑ j : Fin m, ‖epochConsensus P N γ x₀ ω t j - vbar‖ :=
    (mul_le_mul hxz hsubg (by have := hA.Gφ_pos.le; positivity) (mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have h2 : ‖xbarNext - zNext‖ ^ 2 / (2 * γ) ≤
      (2 * γ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖epochConsensus P N γ x₀ ω t j - vbar‖) ^ 2 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxz 2) (by positivity)
  rw [proxError_def]; exact add_le_add h1 h2

/-- Centralized `ε_{t+1}`-inexact proximal representation of the average iterate `x̄_{t+1}` together
with upper bounds on `gradError` and `proxError`. -/
theorem aver_up {P : FiniteSumProblem m n d} (hA : Assumption1 P) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    (epochMean P N γ x₀ ω (t + 1) ∈
      inexactProxReal P.φ γ (proxError P N γ x₀ ω t)
        (epochMean P N γ x₀ ω t - γ • ∑ i : Fin n,
          (gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
            gradError P N γ x₀ ω t i))) ∧
      (∀ i : Fin n, ‖gradError P N γ x₀ ω t i‖ ≤ (P.L / m) * ∑ j : Fin m,
        ‖epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val‖) ∧
      (proxError P N γ x₀ ω t ≤ (2 * P.Gφ / m) * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ +
        (2 * γ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖) ^ 2) := by
  refine ⟨?_, norm_gradError_le hA N γ x₀ ω t, proxError_le hA N hγ x₀ ω t⟩
  rw [← epochConsensusMean_eq_sum hA hN γ x₀ ω t,
    mem_inexactProxReal_iff_le_proximalReal hA.φ_convex hA.continuous_phi hγ]
  set xbarNext := epochMean P N γ x₀ ω (t + 1)
  set vbar := epochConsensusMean P N γ x₀ ω t
  set zNext := exactProxCenter P N γ x₀ ω t
  have hphi : P.φ xbarNext - P.φ zNext ≤ P.Gφ * ‖xbarNext - zNext‖ :=
    (le_abs_self _).trans (hA.abs_phi_sub_le xbarNext zNext)
  have hnorm_sq : ‖xbarNext - vbar‖ ^ 2 ≤
      ‖xbarNext - zNext‖ ^ 2 + 2 * (‖xbarNext - zNext‖ * ‖zNext - vbar‖) + ‖zNext - vbar‖ ^ 2 := by
    rw [show xbarNext - vbar = (xbarNext - zNext) + (zNext - vbar) by abel, norm_add_sq_real]
    linarith [real_inner_le_norm (xbarNext - zNext) (zNext - vbar)]
  have hdiv_sq : ‖xbarNext - vbar‖ ^ 2 / (2 * γ) ≤ ‖xbarNext - zNext‖ ^ 2 / (2 * γ) +
      ‖xbarNext - zNext‖ * (γ⁻¹ * ‖zNext - vbar‖) + ‖zNext - vbar‖ ^ 2 / (2 * γ) :=
    (div_le_div_of_nonneg_right hnorm_sq (by positivity : 0 ≤ 2 * γ)).trans_eq (by
      field_simp [hγ.ne'])
  rw [proxError_def, ← exactProxCenter_def]
  change P.φ xbarNext + ‖xbarNext - vbar‖ ^ 2 / (2 * γ) ≤
    ‖xbarNext - zNext‖ * (P.Gφ + γ⁻¹ * ‖zNext - vbar‖) + ‖xbarNext - zNext‖ ^ 2 / (2 * γ) +
      (P.φ zNext + ‖zNext - vbar‖ ^ 2 / (2 * γ))
  linarith

end AverUp

/-! ### 3. Iterate and consensus sequence bounds (`Lemma \ref{ite_seq}`) -/

section IterateBounds

private lemma norm_innerIterates_sub_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {γ : ℝ} (hγ : 0 ≤ γ) (σ : Equiv.Perm (Fin n))
    (xStart : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    ∀ k ≤ n, ‖innerIterates P γ σ xStart k j - xStart j‖ ≤ γ * (k : ℝ) * P.Gf := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk; have hk' : k < n := hk
    rw [innerIterates_succ_of_lt P γ σ xStart hk' j]
    have hstep : ‖γ • gradient (P.fLoc j (σ ⟨k, hk'⟩)) (innerIterates P γ σ xStart k j)‖ ≤
        γ * P.Gf := by
      rw [norm_smul, Real.norm_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (hA.grad_bound j (σ ⟨k, hk'⟩) _).le hγ
    have hsub := norm_sub_le (innerIterates P γ σ xStart k j - xStart j)
      (γ • gradient (P.fLoc j (σ ⟨k, hk'⟩)) (innerIterates P γ σ xStart k j))
    rw [show innerIterates P γ σ xStart k j -
        γ • gradient (P.fLoc j (σ ⟨k, hk'⟩)) (innerIterates P γ σ xStart k j) - xStart j =
      (innerIterates P γ σ xStart k j - xStart j) -
        γ • gradient (P.fLoc j (σ ⟨k, hk'⟩)) (innerIterates P γ σ xStart k j) by abel]
    have := hsub.trans (add_le_add (ih hk'.le) hstep); push_cast; linarith

/-- Drift bound during inner SGD steps: `‖x_{j,t}^k - x_{j,t}‖ ≤ γ * n * G_f` for `k ≤ n`. -/
theorem norm_epochInner_sub_outerIterates_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n))
    (t : ℕ) {k : ℕ} (hk : k ≤ n) (j : Fin m) :
    ‖epochInner P N γ x₀ ω t k j - outerIterates P N γ x₀ ω t j‖ ≤ γ * (n : ℝ) * P.Gf := by
  rw [epochInner_def]
  exact (norm_innerIterates_sub_le hA hγ (ω t) _ j k hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hγ) hA.Gf_pos.le)

/-- Single proximal step drift: `‖x_{j,t+1} - v_{j,t}‖ ≤ γ * G_φ`. -/
theorem norm_outerIterates_succ_sub_epochConsensus_le {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n))
    (t : ℕ) (j : Fin m) :
    ‖outerIterates P N γ x₀ ω (t + 1) j - epochConsensus P N γ x₀ ω t j‖ ≤ γ * P.Gφ := by
  rw [outerIterates_succ, epochConsensus_def, epochInner_def]
  exact (norm_proximalReal_sub_lt hA hγ _).le

/-- Base epoch inner norm bound at `t = 0`: `∑_j ‖x_{j,0}^n‖ ≤ ∑_j ‖x₀ j‖ + m γ n G_f`. -/
theorem sum_norm_epochInner_zero_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) :
    ∑ j : Fin m, ‖epochInner P N γ x₀ ω 0 n j‖ ≤
      (∑ j : Fin m, ‖x₀ j‖) + (m : ℝ) * γ * (n : ℝ) * P.Gf := by
  have hj : ∀ j : Fin m, ‖epochInner P N γ x₀ ω 0 n j‖ ≤ ‖x₀ j‖ + γ * (n : ℝ) * P.Gf := fun j ↦ by
    have h := norm_epochInner_sub_outerIterates_le hA N hγ x₀ ω 0 le_rfl j
    rw [outerIterates_zero] at h
    have htri := norm_add_le (epochInner P N γ x₀ ω 0 n j - x₀ j) (x₀ j)
    rw [sub_add_cancel] at htri; linarith
  exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq
    (by rw [Finset.sum_add_distrib, sum_fin_const_real]; ring)

/-- One-epoch growth bound on end-of-epoch iterate norms: for all `m ≥ 1` and `1 ≤ t`,
`∑_j ‖x_{j,t}^n‖ ≤ ∑_j ‖x_{j,t-1}^n‖ + m * γ * (G_φ + n * G_f)`. -/
theorem ite_seq_a {P : FiniteSumProblem m n d} (hA : Assumption1 P) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    ∑ j : Fin m, ‖epochInner P N γ x₀ ω t n j‖ ≤
      (∑ j : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n j‖) +
        (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [Nat.add_sub_cancel]
  have hinner : ∀ j : Fin m, ‖epochInner P N γ x₀ ω (k + 1) n j‖ ≤
      ‖epochConsensus P N γ x₀ ω k j‖ + γ * P.Gφ + γ * (n : ℝ) * P.Gf := fun j ↦ by
    have h1 := norm_epochInner_sub_outerIterates_le hA N hγ.le x₀ ω (k + 1) le_rfl j
    have h2 := norm_outerIterates_succ_sub_epochConsensus_le hA N hγ x₀ ω k j
    have htri := (norm_add_le (epochInner P N γ x₀ ω (k + 1) n j -
        outerIterates P N γ x₀ ω (k + 1) j) ((outerIterates P N γ x₀ ω (k + 1) j -
        epochConsensus P N γ x₀ ω k j) + epochConsensus P N γ x₀ ω k j)).trans
      (add_le_add le_rfl (norm_add_le _ _))
    rw [show (epochInner P N γ x₀ ω (k + 1) n j - outerIterates P N γ x₀ ω (k + 1) j) +
        ((outerIterates P N γ x₀ ω (k + 1) j - epochConsensus P N γ x₀ ω k j) +
          epochConsensus P N γ x₀ ω k j) = epochInner P N γ x₀ ω (k + 1) n j by abel] at htri
    linarith
  have hcons : ∑ j : Fin m, ‖epochConsensus P N γ x₀ ω k j‖ ≤
      ∑ l : Fin m, ‖epochInner P N γ x₀ ω k n l‖ :=
    calc ∑ j : Fin m, ‖epochConsensus P N γ x₀ ω k j‖
        ≤ ∑ j : Fin m, ∑ l : Fin m, commMatrix N k j l * ‖epochInner P N γ x₀ ω k n l‖ :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [epochConsensus_def, consensusVec_def]
            exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic
                (commMatrix_mem_doublyStochastic hN k))])
      _ = ∑ l : Fin m, ‖epochInner P N γ x₀ ω k n l‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic
              (commMatrix_mem_doublyStochastic hN k) l, one_mul]
  exact (Finset.sum_le_sum fun j _ ↦ hinner j).trans (by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fin_const_real, sum_fin_const_real]
    linarith)

private lemma norm_outerIterates_succ_sub_le (hm : 2 ≤ m) {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n))
    (k : ℕ) (l j : Fin m) :
    ‖outerIterates P N γ x₀ ω (k + 1) l - outerIterates P N γ x₀ ω (k + 1) j‖ ≤
      2 * netGamma m N * netXi m N ^ (k + 1) * ∑ p : Fin m, ‖epochInner P N γ x₀ ω k n p‖ := by
  have h1 : ‖outerIterates P N γ x₀ ω (k + 1) l - outerIterates P N γ x₀ ω (k + 1) j‖ ≤
      ‖epochConsensus P N γ x₀ ω k l - epochConsensus P N γ x₀ ω k j‖ := by
    simp only [outerIterates_succ, epochConsensus_def, epochInner_def]
    exact prox_nonexpansive hA.φ_convex hA.continuous_phi hγ _ _
  have h2 := norm_sub_le (epochConsensus P N γ x₀ ω k l - epochConsensusMean P N γ x₀ ω k)
    (epochConsensus P N γ x₀ ω k j - epochConsensusMean P N γ x₀ ω k)
  rw [show (epochConsensus P N γ x₀ ω k l - epochConsensusMean P N γ x₀ ω k) -
      (epochConsensus P N γ x₀ ω k j - epochConsensusMean P N γ x₀ ω k) =
    epochConsensus P N γ x₀ ω k l - epochConsensus P N γ x₀ ω k j by abel] at h2
  linarith [norm_epochConsensus_sub_mean_le hm P hN γ x₀ ω k l,
    norm_epochConsensus_sub_mean_le hm P hN γ x₀ ω k j]

/-- Consecutive outer-iterate step norm bound for `2 ≤ m` and `1 ≤ t`. -/
theorem ite_seq_b_of_one_le (hm : 2 ≤ m) {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ}
    (ht : 1 ≤ t) :
    ∑ j : Fin m, ‖outerIterates P N γ x₀ ω (t + 1) j - outerIterates P N γ x₀ ω t j‖ ≤
      2 * (m : ℝ) * netGamma m N * netXi m N ^ (t - 1) *
          (∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖) +
        (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [Nat.add_sub_cancel]
  have hcons_j : ∀ j : Fin m,
      ‖epochConsensus P N γ x₀ ω (k + 1) j - outerIterates P N γ x₀ ω (k + 1) j‖ ≤
        γ * (n : ℝ) * P.Gf +
          2 * netGamma m N * netXi m N ^ k * ∑ l : Fin m, ‖epochInner P N γ x₀ ω k n l‖ := by
    intro j
    have hrow := sum_row_of_mem_doublyStochastic (commMatrix_mem_doublyStochastic hN (k + 1)) j
    have hsplit : epochConsensus P N γ x₀ ω (k + 1) j - outerIterates P N γ x₀ ω (k + 1) j =
        ∑ l : Fin m, commMatrix N (k + 1) j l •
          ((epochInner P N γ x₀ ω (k + 1) n l - outerIterates P N γ x₀ ω (k + 1) l) +
            (outerIterates P N γ x₀ ω (k + 1) l - outerIterates P N γ x₀ ω (k + 1) j)) := by
      rw [epochConsensus_def, consensusVec_def]
      conv_lhs => arg 2; rw [show outerIterates P N γ x₀ ω (k + 1) j =
          ∑ l : Fin m, commMatrix N (k + 1) j l • outerIterates P N γ x₀ ω (k + 1) j by
        rw [← Finset.sum_smul, hrow, one_smul]]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← smul_sub]; congr 1; abel
    have hpair : ∀ l : Fin m,
        ‖outerIterates P N γ x₀ ω (k + 1) l - outerIterates P N γ x₀ ω (k + 1) j‖ ≤
          2 * netGamma m N * netXi m N ^ k * ∑ p : Fin m, ‖epochInner P N γ x₀ ω k n p‖ :=
      fun l ↦ (norm_outerIterates_succ_sub_le hm hA hN hγ x₀ ω k l j).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (netXi_pow_succ_le hN k)
          (by positivity [netGamma_nonneg hN])) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [hsplit]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hrow, one_mul])
    have hnn := nonneg_of_mem_doublyStochastic (commMatrix_mem_doublyStochastic hN (k + 1))
      (i := j) (j := l)
    rw [norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_epochInner_sub_outerIterates_le hA N hγ.le x₀ ω (k + 1) le_rfl l) (hpair l))) hnn
  have hj : ∀ j : Fin m,
      ‖outerIterates P N γ x₀ ω (k + 1 + 1) j - outerIterates P N γ x₀ ω (k + 1) j‖ ≤
        2 * netGamma m N * netXi m N ^ k * (∑ l : Fin m, ‖epochInner P N γ x₀ ω k n l‖) +
          γ * (P.Gφ + (n : ℝ) * P.Gf) := fun j ↦ by
    have h1 := norm_outerIterates_succ_sub_epochConsensus_le hA N hγ x₀ ω (k + 1) j
    have h2 := hcons_j j
    have htri := norm_add_le (outerIterates P N γ x₀ ω (k + 1 + 1) j -
      epochConsensus P N γ x₀ ω (k + 1) j)
      (epochConsensus P N γ x₀ ω (k + 1) j - outerIterates P N γ x₀ ω (k + 1) j)
    rw [show (outerIterates P N γ x₀ ω (k + 1 + 1) j - epochConsensus P N γ x₀ ω (k + 1) j) +
        (epochConsensus P N γ x₀ ω (k + 1) j - outerIterates P N γ x₀ ω (k + 1) j) =
      outerIterates P N γ x₀ ω (k + 1 + 1) j - outerIterates P N γ x₀ ω (k + 1) j by abel] at htri
    linarith
  exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (by rw [sum_fin_const_real]; ring)

/-- Consecutive outer-iterate step norm bound for `2 ≤ m` and `2 ≤ t`:
`∑_j ‖x_{j,t+1} - x_{j,t}‖ ≤ 2 m Γ Ξ^(t-1) ∑_l ‖x_{l,t-1}^n‖ + m γ (G_φ + n G_f)`. -/
theorem ite_seq_b (hm : 2 ≤ m) {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ}
    (ht : 2 ≤ t) :
    ∑ j : Fin m, ‖outerIterates P N γ x₀ ω (t + 1) j - outerIterates P N γ x₀ ω t j‖ ≤
      2 * (m : ℝ) * netGamma m N * netXi m N ^ (t - 1) *
          (∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖) +
        (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf) :=
  ite_seq_b_of_one_le hm hA hN hγ x₀ ω (by omega)

/-- Per-agent consensus bound (`t ≥ 1`, `2 ≤ m`):
`‖x_{j,t} - x̄_t‖ ≤ 2 Γ Ξ^t ∑_l ‖x_{l,t-1}^n‖`. -/
theorem norm_outerIterates_sub_epochMean_le (hm : 2 ≤ m) {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t)
    (j : Fin m) :
    ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ ≤
      2 * netGamma m N * netXi m N ^ t * ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, norm_sub_rev, epochMean_def]
  refine (norm_agentMean_sub_const_le hA.hm _ _).trans (inv_mul_sum_fin_le hA.hm fun p ↦ ?_)
  rw [norm_sub_rev]
  exact norm_outerIterates_succ_sub_le hm hA hN hγ x₀ ω k j p

/-- Per-agent consensus bound with exponent `t - 1`. -/
theorem norm_outerIterates_sub_epochMean_le' (hm : 2 ≤ m) {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t)
    (j : Fin m) :
    ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ ≤
      2 * netGamma m N * netXi m N ^ (t - 1) *
        ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact (norm_outerIterates_sub_epochMean_le hm hA hN hγ x₀ ω ht j).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using netXi_pow_succ_le hN k)
      (by positivity [netGamma_nonneg hN])) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Summed outer-iterate consensus bound for `2 ≤ m` and `1 ≤ t`:
`∑_j ‖x_{j,t} - x̄_t‖ ≤ 2 m Γ Ξ^t ∑_l ‖x_{l,t-1}^n‖`. -/
theorem ite_seq_c (hm : 2 ≤ m) {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ}
    (ht : 1 ≤ t) :
    ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ ≤
      2 * (m : ℝ) * netGamma m N * netXi m N ^ t *
        ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖ :=
  (Finset.sum_le_sum fun j _ ↦ norm_outerIterates_sub_epochMean_le hm hA hN hγ x₀ ω ht j).trans_eq
    (by rw [sum_fin_const_real]; ring)

/-- Summed outer-iterate consensus bound with exponent `t - 1`. -/
theorem ite_seq_c' (hm : 2 ≤ m) {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) {t : ℕ}
    (ht : 1 ≤ t) :
    ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ ≤
      2 * (m : ℝ) * netGamma m N * netXi m N ^ (t - 1) *
        ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖ :=
  (Finset.sum_le_sum fun j _ ↦ norm_outerIterates_sub_epochMean_le' hm hA hN hγ x₀ ω ht j).trans_eq
    (by rw [sum_fin_const_real]; ring)

/-- For `m = 1`, outer consensus error `x_{j,t} - x̄_t` is identically zero. -/
theorem outerIterates_sub_epochMean_eq_zero_of_eq_one (hm : m = 1) (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (j : Fin m) :
    outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t = 0 := by
  rw [epochMean_def, agentMean_eq_apply_of_eq_one hm _ j, sub_self]

/-- For `m = 1`, gradient averaging error `e_t^i` is identically zero. -/
theorem gradError_eq_zero_of_eq_one (hm : m = 1) (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    gradError P N γ x₀ ω t i = 0 := by
  rw [gradError_def]
  have hsum : ∑ j : Fin m, (gradient (P.fLoc j (ω t i)) (epochInner P N γ x₀ ω t i.val j) -
        gradient (P.fLoc j (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [epochInnerMean_def, agentMean_eq_apply_of_eq_one hm _ j, sub_self]
  rw [hsum, smul_zero]

/-- For `m = 1`, proximal error `ε_{t+1}` is identically zero. -/
theorem proxError_eq_zero_of_eq_one (hm : m = 1) (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : proxError P N γ x₀ ω t = 0 := by
  rw [proxError_def]
  have j₀ : Fin m := ⟨0, by omega⟩
  have hx : epochMean P N γ x₀ ω (t + 1) = exactProxCenter P N γ x₀ ω t := by
    rw [epochMean_def, agentMean_eq_apply_of_eq_one hm _ j₀, outerIterates_succ,
      ← epochInner_def, ← epochConsensus_def, exactProxCenter_def, epochConsensusMean_def,
      agentMean_eq_apply_of_eq_one hm _ j₀]
  simp [hx]

end IterateBounds

/-! ### 4. Polynomial-geometric bounds (`Lemma \ref{qbound_lemma}`, `Proposition \ref{e_sum_pro}`)
-/

section PolyGeomBounds

/-- Constant term `C_q(γ) = ∑_j ‖x₀ j‖ + m γ n G_f` in the end-of-epoch iterate norm envelope. -/
noncomputable def Cq (P : FiniteSumProblem m n d) (γ : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin m, ‖x₀ j‖) + (m : ℝ) * γ * (n : ℝ) * P.Gf

/-- Definitional formula for `Cq`. -/
theorem Cq_def (P : FiniteSumProblem m n d) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Cq P γ x₀ = (∑ j : Fin m, ‖x₀ j‖) + (m : ℝ) * γ * (n : ℝ) * P.Gf := by rfl

/-- Linear coefficient `C_q^1(γ) = m γ (G_φ + n G_f)` in the end-of-epoch iterate norm envelope. -/
noncomputable def Cq1 (P : FiniteSumProblem m n d) (γ : ℝ) : ℝ :=
  (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf)

/-- Definitional formula for `Cq1`. -/
theorem Cq1_def (P : FiniteSumProblem m n d) (γ : ℝ) :
    Cq1 P γ = (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf) := by rfl

/-- Quadratic coefficient `C_q^2(γ) = 0` in the end-of-epoch iterate norm envelope. -/
noncomputable def Cq2 (_P : FiniteSumProblem m n d) (_γ : ℝ) : ℝ := 0

/-- Definitional formula for `Cq2`. -/
theorem Cq2_def (P : FiniteSumProblem m n d) (γ : ℝ) : Cq2 P γ = 0 := by rfl

/-- Nonnegativity of `Cq` under `Assumption1 P` and `0 ≤ γ`. -/
theorem Cq_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P) {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : 0 ≤ Cq P γ x₀ := by
  rw [Cq_def]; have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (x₀ j)
  have := hA.Gf_pos.le; positivity

/-- Nonnegativity of `Cq1` under `Assumption1 P` and `0 ≤ γ`. -/
theorem Cq1_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ Cq1 P γ := by
  rw [Cq1_def]; have := hA.Gφ_pos.le; have := hA.Gf_pos.le; positivity

/-- Nonnegativity of `Cq2`. -/
theorem Cq2_nonneg (P : FiniteSumProblem m n d) (γ : ℝ) : 0 ≤ Cq2 P γ := by rw [Cq2_def]

/-- Uniform `γ ≤ γMax` quadratic envelope on end-of-epoch iterate norms: for every `t : ℕ`,
`∑_j ‖x_{j,t}^n‖ ≤ C_q(γMax) + C_q^1(γMax) * t + C_q^2(γMax) * t^2`. -/
theorem qbound_lemma {P : FiniteSumProblem m n d} (hA : Assumption1 P) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ∑ j : Fin m, ‖epochInner P N γ x₀ ω t n j‖ ≤
      Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2 := by
  rw [Cq_def, Cq1_def, Cq2_def, zero_mul, add_zero]
  have hgf := hA.Gf_pos.le; have hgp := hA.Gφ_pos.le
  induction t with
  | zero => simpa using (sum_norm_epochInner_zero_le hA N hγ.le x₀ ω).trans (by gcongr)
  | succ t ih =>
    have hstep := ite_seq_a hA hN hγ x₀ ω (t := t + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    have hmon : (m : ℝ) * γ * (P.Gφ + (n : ℝ) * P.Gf) ≤
        (m : ℝ) * γMax * (P.Gφ + (n : ℝ) * P.Gf) := by gcongr
    exact (hstep.trans (add_le_add ih hmon)).trans_eq (by push_cast; ring)

/-- Polynomial-geometric majorant `b_{e,t}` for consensus gradient errors (vanishes when `m ≤ 1`).
-/
noncomputable def seqBe (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else 2 * P.L * netGamma m N * netXi m N ^ (t - 1) *
    (Cq P γMax x₀ + Cq1 P γMax * ((t - 1 : ℕ) : ℝ) + Cq2 P γMax * ((t - 1 : ℕ) : ℝ) ^ 2)

/-- Definitional formula for `seqBe`. -/
theorem seqBe_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqBe P N γMax x₀ t = if m ≤ 1 then 0
    else 2 * P.L * netGamma m N * netXi m N ^ (t - 1) *
      (Cq P γMax x₀ + Cq1 P γMax * ((t - 1 : ℕ) : ℝ) + Cq2 P γMax * ((t - 1 : ℕ) : ℝ) ^ 2) := by
  rfl

/-- Polynomial-geometric majorant `b_{ε,t}` for proximal errors `ε_{t+1}` (vanishes when `m ≤ 1`).
-/
noncomputable def seqBeps (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γ γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
    2 * P.Gφ * netGamma m N * netXi m N ^ t * ct +
      (2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2

/-- Definitional formula for `seqBeps`. -/
theorem seqBeps_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γ γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqBeps P N γ γMax x₀ t = if m ≤ 1 then 0
    else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      2 * P.Gφ * netGamma m N * netXi m N ^ t * ct +
        (2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2 := by rfl

/-- Polynomial-geometric majorant `b_{√ε,t}` for `√(ε_{t+1})` (vanishes when `m ≤ 1`). -/
noncomputable def seqBsqrtEps (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
    Real.sqrt (2 * P.Gφ * netGamma m N) * Real.sqrt (netXi m N ^ t) *
        (Real.sqrt (Cq P γMax x₀) + Real.sqrt (Cq1 P γMax * (t : ℝ)) +
          Real.sqrt (Cq2 P γMax) * (t : ℝ)) +
      (Real.sqrt (2 * γ))⁻¹ * (netGamma m N * netXi m N ^ t * ct)

/-- Definitional formula for `seqBsqrtEps`. -/
theorem seqBsqrtEps_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γ γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqBsqrtEps P N γ γMax x₀ t = if m ≤ 1 then 0
    else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      Real.sqrt (2 * P.Gφ * netGamma m N) * Real.sqrt (netXi m N ^ t) *
          (Real.sqrt (Cq P γMax x₀) + Real.sqrt (Cq1 P γMax * (t : ℝ)) +
            Real.sqrt (Cq2 P γMax) * (t : ℝ)) +
        (Real.sqrt (2 * γ))⁻¹ * (netGamma m N * netXi m N ^ t * ct) := by rfl

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    Real.sqrt (x ^ t) = Real.sqrt x ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx t), ih, pow_succ]

private lemma sqrt_nat_le_self (t : ℕ) : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
  · simp
  · have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg t, by nlinarith⟩

/-- Nonnegativity of `seqBe`. -/
theorem seqBe_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ seqBe P N γMax x₀ t := by
  rw [seqBe_def]; split_ifs
  · exact le_rfl
  · have := hA.L_pos.le; have := netGamma_nonneg hN; have := pow_nonneg (netXi_nonneg hN) (t - 1)
    have := Cq_nonneg hA hγMax x₀; have := Cq1_nonneg hA hγMax; have := Cq2_nonneg P γMax
    positivity

/-- Nonnegativity of `seqBeps`. -/
theorem seqBeps_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 ≤ γ)
    (hγMax : 0 ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ seqBeps P N γ γMax x₀ t := by
  rw [seqBeps_def]; split_ifs
  · exact le_rfl
  · have := hA.Gφ_pos.le; have := netGamma_nonneg hN; have := pow_nonneg (netXi_nonneg hN) t
    have := Cq_nonneg hA hγMax x₀; have := Cq1_nonneg hA hγMax; have := Cq2_nonneg P γMax
    positivity

/-- Nonnegativity of `seqBsqrtEps`. -/
theorem seqBsqrtEps_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γ : ℝ) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ seqBsqrtEps P N γ γMax x₀ t := by
  rw [seqBsqrtEps_def]; split_ifs
  · exact le_rfl
  · have := netGamma_nonneg hN; have := pow_nonneg (netXi_nonneg hN) t
    have := Cq_nonneg hA hγMax x₀; have := Cq1_nonneg hA hγMax; have := Cq2_nonneg P γMax
    positivity

/-- Polynomial-geometric upper bound on `gradError`:
`‖e_t^i‖ ≤ seqBe ... t + γ * (2 * L * n * G_f)` for all `t : ℕ` and `i : Fin n`. -/
theorem norm_gradError_le_seqBe {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n))
    (t : ℕ) (i : Fin n) :
    ‖gradError P N γ x₀ ω t i‖ ≤ seqBe P N γMax x₀ t + γ * (2 * P.L * (n : ℝ) * P.Gf) := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by have := hA.hm; omega
    rw [gradError_eq_zero_of_eq_one hm_eq P N γ x₀ ω t i, norm_zero, seqBe_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), zero_add]
    have := hA.L_pos.le; have := hA.Gf_pos.le; positivity
  · have hm : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hA.hm
    have h_inner_mean :
        ‖epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω t‖ ≤ γ * (n : ℝ) * P.Gf := by
      rw [epochInnerMean_def, epochMean_def]
      exact norm_agentMean_sub_le hA.hm fun k ↦
        norm_epochInner_sub_outerIterates_le hA N hγ.le x₀ ω t i.isLt.le k
    have htri : ∀ j : Fin m,
        ‖epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val‖ ≤
          ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ + 2 * (γ * (n : ℝ) * P.Gf) :=
      fun j ↦ by
        have b1 := norm_epochInner_sub_outerIterates_le hA N hγ.le x₀ ω t i.isLt.le j
        have hsum := (norm_add_le
          (epochInner P N γ x₀ ω t i.val j - outerIterates P N γ x₀ ω t j)
          ((outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t) -
            (epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω t))).trans
          (add_le_add le_rfl (norm_sub_le _ _))
        rw [show (epochInner P N γ x₀ ω t i.val j - outerIterates P N γ x₀ ω t j) +
            ((outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t) -
              (epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω t)) =
          epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val by abel] at hsum
        linarith
    have hsum_j : (P.L / m) * ∑ j : Fin m,
          ‖epochInner P N γ x₀ ω t i.val j - epochInnerMean P N γ x₀ ω t i.val‖ ≤
        (P.L / m) * (∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖) +
          γ * (2 * P.L * (n : ℝ) * P.Gf) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ htri j)
        (div_nonneg hA.L_pos.le hm_pos.le)).trans_eq (by
          rw [Finset.sum_add_distrib, sum_fin_const_real, mul_add]; congr 1
          field_simp [hm_pos.ne'])
    have houter : (P.L / m) * ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖ ≤
        seqBe P N γMax x₀ t := by
      rw [seqBe_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
      · have hx0 : ∑ j : Fin m, ‖outerIterates P N γ x₀ ω 0 j - epochMean P N γ x₀ ω 0‖ ≤
            2 * ∑ l : Fin m, ‖x₀ l‖ := by
          simp only [epochMean_def, agentMean_def, outerIterates_zero]
          refine (Finset.sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans (add_le_add le_rfl ?_))
            |>.trans_eq (by rw [Finset.sum_add_distrib, sum_fin_const_real, ← mul_assoc,
              mul_inv_cancel₀ hm_pos.ne', one_mul, two_mul])
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
        have hcq : ∑ l : Fin m, ‖x₀ l‖ ≤ Cq P γMax x₀ := by
          rw [Cq_def]; have := hA.Gf_pos.le; have := hγ.le.trans hγMax
          linarith [show 0 ≤ (m : ℝ) * γMax * (n : ℝ) * P.Gf by positivity]
        have hgam : 1 ≤ netGamma m N := by linarith [four_lt_netGamma hm hN]
        have hdiv : P.L / m ≤ P.L := div_le_self hA.L_pos.le (by exact_mod_cast hA.hm)
        have hL := hA.L_pos.le; have hcq_nn := Cq_nonneg hA (hγ.le.trans hγMax) x₀
        calc (P.L / m) * ∑ j : Fin m, ‖outerIterates P N γ x₀ ω 0 j - epochMean P N γ x₀ ω 0‖
            ≤ (P.L / m) * (2 * ∑ l : Fin m, ‖x₀ l‖) :=
              mul_le_mul_of_nonneg_left hx0 (div_nonneg hL hm_pos.le)
          _ ≤ P.L * (2 * Cq P γMax x₀) := mul_le_mul hdiv (by linarith) (by positivity) hL
          _ ≤ 2 * P.L * netGamma m N * 1 * Cq P γMax x₀ := by
              rw [show P.L * (2 * Cq P γMax x₀) = 2 * P.L * 1 * 1 * Cq P γMax x₀ by ring]; gcongr
          _ = _ := by rw [Cq2_def]; simp
      · calc (P.L / m) * ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖
            ≤ (P.L / m) * (2 * (m : ℝ) * netGamma m N * netXi m N ^ (t - 1) *
                ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖) :=
              mul_le_mul_of_nonneg_left (ite_seq_c' hm hA hN hγ x₀ ω ht_pos)
                (div_nonneg hA.L_pos.le hm_pos.le)
          _ = 2 * P.L * netGamma m N * netXi m N ^ (t - 1) *
                ∑ l : Fin m, ‖epochInner P N γ x₀ ω (t - 1) n l‖ := by field_simp [hm_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (qbound_lemma hA hN hγ hγMax x₀ ω (t - 1))
              (by positivity [hA.L_pos.le, netGamma_nonneg hN, netXi_nonneg hN])
    exact (norm_gradError_le hA N γ x₀ ω t i).trans (hsum_j.trans (add_le_add houter le_rfl))

/-- Polynomial-geometric upper bound on `proxError`: `ε_{t+1} ≤ seqBeps ... t` for all `t : ℕ`. -/
theorem proxError_le_seqBeps {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    proxError P N γ x₀ ω t ≤ seqBeps P N γ γMax x₀ t := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by have := hA.hm; omega
    rw [proxError_eq_zero_of_eq_one hm_eq P N γ x₀ ω t, seqBeps_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
  · have hm : 2 ≤ m := by omega
    set ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
    have hmean : (m : ℝ)⁻¹ * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ ≤
        netGamma m N * netXi m N ^ t * ct :=
      (inv_mul_sum_fin_le hA.hm fun j ↦
        norm_epochConsensus_sub_mean_le' hm P hN γ x₀ ω t j).trans
        (mul_le_mul_of_nonneg_left (qbound_lemma hA hN hγ hγMax x₀ ω t)
          (mul_nonneg (netGamma_nonneg hN) (pow_nonneg (netXi_nonneg hN) t)))
    rw [seqBeps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
    have h1 : (2 * P.Gφ / m) * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ ≤
        2 * P.Gφ * netGamma m N * netXi m N ^ t * ct := by
      rw [show (2 * P.Gφ / m) * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖ =
          (2 * P.Gφ) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
            ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖) by
        rw [div_eq_mul_inv]; ring]
      exact (mul_le_mul_of_nonneg_left hmean (by positivity [hA.Gφ_pos.le])).trans_eq (by ring)
    have h2 : (2 * γ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m,
          ‖epochConsensus P N γ x₀ ω t j - epochConsensusMean P N γ x₀ ω t‖) ^ 2 ≤
        (2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hmean 2) (by positivity)
    exact (proxError_le hA N hγ x₀ ω t).trans (add_le_add h1 h2)

/-- Polynomial-geometric upper bound on `√(proxError)`: `√(ε_{t+1}) ≤ seqBsqrtEps ... t` for all
`t : ℕ`. -/
theorem sqrt_proxError_le_seqBsqrtEps {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    Real.sqrt (proxError P N γ x₀ ω t) ≤ seqBsqrtEps P N γ γMax x₀ t := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by have := hA.hm; omega
    rw [proxError_eq_zero_of_eq_one hm_eq P N γ x₀ ω t, Real.sqrt_zero, seqBsqrtEps_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
  · have hle := Real.sqrt_le_sqrt (proxError_le_seqBeps hA hN hγ hγMax x₀ ω t)
    rw [seqBeps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)] at hle
    rw [seqBsqrtEps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
    set cq := Cq P γMax x₀; set cq1 := Cq1 P γMax; set cq2 := Cq2 P γMax
    set ct := cq + cq1 * (t : ℝ) + cq2 * (t : ℝ) ^ 2
    have hγM := hγ.le.trans hγMax
    have hcq := Cq_nonneg hA hγM x₀; have hcq1 := Cq1_nonneg hA hγM; have hcq2 := Cq2_nonneg P γMax
    have hgam := netGamma_nonneg hN; have hxi := pow_nonneg (netXi_nonneg hN) t
    have hgp := hA.Gφ_pos.le; have hct : 0 ≤ ct := by positivity
    have hsplit := hle.trans (sqrt_add_le_sqrt_add_sqrt
      (by positivity : 0 ≤ 2 * P.Gφ * netGamma m N * netXi m N ^ t * ct)
      (by positivity : 0 ≤ (2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2))
    have hs1 : Real.sqrt (2 * P.Gφ * netGamma m N * netXi m N ^ t * ct) ≤
        Real.sqrt (2 * P.Gφ * netGamma m N) * Real.sqrt (netXi m N ^ t) *
          (Real.sqrt cq + Real.sqrt (cq1 * (t : ℝ)) + Real.sqrt cq2 * (t : ℝ)) := by
      rw [show 2 * P.Gφ * netGamma m N * netXi m N ^ t * ct =
          (2 * P.Gφ * netGamma m N) * netXi m N ^ t * ct by ring,
        Real.sqrt_mul (mul_nonneg (by positivity) hxi), Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ cq + cq1 * (t : ℝ))
        (by positivity : 0 ≤ cq2 * (t : ℝ) ^ 2)
      have h2 := sqrt_add_le_sqrt_add_sqrt hcq (by positivity : 0 ≤ cq1 * (t : ℝ))
      have h3 : Real.sqrt (cq2 * (t : ℝ) ^ 2) = Real.sqrt cq2 * (t : ℝ) := by
        rw [Real.sqrt_mul hcq2, Real.sqrt_sq (Nat.cast_nonneg t)]
      linarith
    have hs2 : Real.sqrt ((2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2) =
        (Real.sqrt (2 * γ))⁻¹ * (netGamma m N * netXi m N ^ t * ct) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr (by positivity)), Real.sqrt_inv,
        Real.sqrt_sq (by positivity)]
    linarith

/-- Unified polynomial-geometric error bounds for `gradError`, `proxError`, and `√(proxError)`. -/
theorem e_sum_pro {P : FiniteSumProblem m n d} (hA : Assumption1 P) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    (∀ i : Fin n, ‖gradError P N γ x₀ ω t i‖ ≤
        seqBe P N γMax x₀ t + γ * (2 * P.L * (n : ℝ) * P.Gf)) ∧
      proxError P N γ x₀ ω t ≤ seqBeps P N γ γMax x₀ t ∧
      Real.sqrt (proxError P N γ x₀ ω t) ≤ seqBsqrtEps P N γ γMax x₀ t :=
  ⟨norm_gradError_le_seqBe hA hN hγ hγMax x₀ ω t,
    proxError_le_seqBeps hA hN hγ hγMax x₀ ω t,
    sqrt_proxError_le_seqBsqrtEps hA hN hγ hγMax x₀ ω t⟩

/-- `γMax`-uniform polynomial-geometric majorant for `γ * seqBeps ... t` (`0 < γ ≤ γMax`). -/
noncomputable def seqGammaBepsBound (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
    2 * γMax * P.Gφ * netGamma m N * netXi m N ^ t * ct +
      2⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2

/-- Definitional formula for `seqGammaBepsBound`. -/
theorem seqGammaBepsBound_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqGammaBepsBound P N γMax x₀ t = if m ≤ 1 then 0
    else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      2 * γMax * P.Gφ * netGamma m N * netXi m N ^ t * ct +
        2⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2 := by rfl

/-- `γMax`-uniform polynomial-geometric majorant for `√(2γ) * seqBsqrtEps ... t`. -/
noncomputable def seqSqrtGammaBsqrtEpsBound (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
    Real.sqrt (2 * γMax) * Real.sqrt (2 * P.Gφ * netGamma m N) * Real.sqrt (netXi m N) ^ t *
        (Real.sqrt (Cq P γMax x₀) + Real.sqrt (Cq1 P γMax) * (t : ℝ) +
          Real.sqrt (Cq2 P γMax) * (t : ℝ)) +
      netGamma m N * netXi m N ^ t * ct

/-- Definitional formula for `seqSqrtGammaBsqrtEpsBound`. -/
theorem seqSqrtGammaBsqrtEpsBound_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqSqrtGammaBsqrtEpsBound P N γMax x₀ t = if m ≤ 1 then 0
    else let ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      Real.sqrt (2 * γMax) * Real.sqrt (2 * P.Gφ * netGamma m N) * Real.sqrt (netXi m N) ^ t *
          (Real.sqrt (Cq P γMax x₀) + Real.sqrt (Cq1 P γMax) * (t : ℝ) +
            Real.sqrt (Cq2 P γMax) * (t : ℝ)) +
        netGamma m N * netXi m N ^ t * ct := by rfl

private lemma summable_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c₀ c₁ c₂ : ℝ) :
    Summable fun k : ℕ ↦ (c₀ + c₁ * (k : ℝ) + c₂ * (k : ℝ) ^ 2) * r ^ k := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have s0 := (summable_geometric_of_lt_one hr0 hr1).mul_left c₀
  have s1 : Summable fun k : ℕ ↦ c₁ * ((k : ℝ) * r ^ k) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm).congr
      (fun k ↦ by simp only [pow_one])).mul_left c₁
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hrnorm).mul_left c₂
  exact ((s0.add s1).add s2).congr fun k ↦ by ring

private lemma summable_pred_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun t : ℕ ↦ f (t - 1) := by
  rw [← summable_nat_add_iff 1]; simpa using hf

/-- Summability of `seqBe P N γMax x₀`. -/
theorem summable_seqBe (P : FiniteSumProblem m n d) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Summable (seqBe P N γMax x₀) := by
  by_cases hm1 : m ≤ 1
  · change Summable fun t ↦ seqBe P N γMax x₀ t
    simp only [seqBe_def, hm1, ↓reduceIte, summable_zero]
  · have hs := summable_poly_geom (netXi_nonneg hN) (netXi_lt_one (by omega) hN)
      (2 * P.L * netGamma m N * Cq P γMax x₀) (2 * P.L * netGamma m N * Cq1 P γMax)
      (2 * P.L * netGamma m N * Cq2 P γMax)
    exact (summable_pred_of_summable hs).congr fun t ↦ by
      rw [seqBe_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]; ring

/-- Summability of `(seqBe P N γMax x₀ ·) ^ 2`. -/
theorem summable_seqBe_sq (P : FiniteSumProblem m n d) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Summable fun t : ℕ ↦ (seqBe P N γMax x₀ t) ^ 2 := by
  by_cases hm1 : m ≤ 1
  · simp only [seqBe_def, hm1, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, summable_zero]
  · have hxi1 : netXi m N ^ 2 < 1 := by
      have := netXi_lt_one (by omega) hN; have := netXi_nonneg hN; nlinarith
    set A := 2 * P.L * netGamma m N
    have hs := summable_poly_geom (sq_nonneg _) hxi1 (A ^ 2 * Cq P γMax x₀ ^ 2)
      (A ^ 2 * (2 * Cq P γMax x₀ * Cq1 P γMax)) (A ^ 2 * Cq1 P γMax ^ 2)
    exact (summable_pred_of_summable hs).congr fun t ↦ by
      rw [seqBe_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), Cq2_def]
      simp only [zero_mul, add_zero, A]
      rw [mul_pow, mul_pow, mul_pow, (pow_mul (netXi m N) 2 (t - 1)).symm]; ring

/-- Summability of `seqGammaBepsBound P N γMax x₀`. -/
theorem summable_seqGammaBepsBound (P : FiniteSumProblem m n d) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Summable (seqGammaBepsBound P N γMax x₀) := by
  by_cases hm1 : m ≤ 1
  · change Summable fun t ↦ seqGammaBepsBound P N γMax x₀ t
    simp only [seqGammaBepsBound_def, hm1, ↓reduceIte, summable_zero]
  · have hxi0 := netXi_nonneg hN; have hxi1 := netXi_lt_one (by omega) hN
    have hxi2_1 : netXi m N ^ 2 < 1 := by nlinarith
    set A := 2 * γMax * P.Gφ * netGamma m N
    have s1 := summable_poly_geom hxi0 hxi1 (A * Cq P γMax x₀) (A * Cq1 P γMax) (A * Cq2 P γMax)
    have s2 := summable_poly_geom (sq_nonneg _) hxi2_1
      (2⁻¹ * netGamma m N ^ 2 * Cq P γMax x₀ ^ 2)
      (2⁻¹ * netGamma m N ^ 2 * (2 * Cq P γMax x₀ * Cq1 P γMax))
      (2⁻¹ * netGamma m N ^ 2 * Cq1 P γMax ^ 2)
    exact (s1.add s2).congr fun t ↦ by
      rw [seqGammaBepsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), Cq2_def]
      simp only [zero_mul, add_zero, A]; rw [mul_pow, mul_pow, (pow_mul (netXi m N) 2 t).symm]
      ring

/-- Summability of `seqSqrtGammaBsqrtEpsBound P N γMax x₀`. -/
theorem summable_seqSqrtGammaBsqrtEpsBound (P : FiniteSumProblem m n d)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) (γMax : ℝ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Summable (seqSqrtGammaBsqrtEpsBound P N γMax x₀) := by
  by_cases hm1 : m ≤ 1
  · change Summable fun t ↦ seqSqrtGammaBsqrtEpsBound P N γMax x₀ t
    simp only [seqSqrtGammaBsqrtEpsBound_def, hm1, ↓reduceIte, summable_zero]
  · have hxi0 := netXi_nonneg hN; have hxi1 := netXi_lt_one (by omega) hN
    have hr1 : Real.sqrt (netXi m N) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hxi0 hxi1
    set K := Real.sqrt (2 * γMax) * Real.sqrt (2 * P.Gφ * netGamma m N)
    have s1 := summable_poly_geom (Real.sqrt_nonneg _) hr1 (K * Real.sqrt (Cq P γMax x₀))
      (K * (Real.sqrt (Cq1 P γMax) + Real.sqrt (Cq2 P γMax))) 0
    have s2 := summable_poly_geom hxi0 hxi1 (netGamma m N * Cq P γMax x₀)
      (netGamma m N * Cq1 P γMax) (netGamma m N * Cq2 P γMax)
    exact (s1.add s2).congr fun t ↦ by
      rw [seqSqrtGammaBsqrtEpsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
      simp only [K, zero_mul, add_zero]; ring

/-- Uniform-in-`(γ, T)` finite-sum bound for `seqBe`. -/
theorem sum_seqBe_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T, seqBe P N γMax x₀ t ≤ ∑' t : ℕ, seqBe P N γMax x₀ t :=
  (summable_seqBe P hN γMax x₀).sum_le_tsum (Finset.range T)
    (fun t _ ↦ seqBe_nonneg hA hN hγMax x₀ t)

/-- Uniform-in-`(γ, T)` finite-sum bound for `(seqBe ...)^2`. -/
theorem sum_seqBe_sq_le (P : FiniteSumProblem m n d) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (γMax : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T, (seqBe P N γMax x₀ t) ^ 2 ≤
      ∑' t : ℕ, (seqBe P N γMax x₀ t) ^ 2 :=
  (summable_seqBe_sq P hN γMax x₀).sum_le_tsum (Finset.range T) (fun _ _ ↦ sq_nonneg _)

/-- Uniform-in-`(γ, T)` finite-sum bound for `γ * seqBeps` when `0 < γ ≤ γMax`. -/
theorem sum_mul_seqBeps_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T, γ * seqBeps P N γ γMax x₀ t ≤
      ∑' t : ℕ, seqGammaBepsBound P N γMax x₀ t := by
  have hpt : ∀ t : ℕ, γ * seqBeps P N γ γMax x₀ t ≤ seqGammaBepsBound P N γMax x₀ t := fun t ↦ by
    by_cases hm1 : m ≤ 1
    · simp only [seqBeps_def, seqGammaBepsBound_def, hm1, ↓reduceIte, mul_zero, le_rfl]
    · rw [seqBeps_def, seqGammaBepsBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), mul_add]
      set ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      have hγM := hγ.le.trans hγMax
      have := Cq_nonneg hA hγM x₀; have := Cq1_nonneg hA hγM; have := Cq2_nonneg P γMax
      have := hA.Gφ_pos.le; have := netGamma_nonneg hN; have := pow_nonneg (netXi_nonneg hN) t
      have h1 : γ * (2 * P.Gφ * netGamma m N * netXi m N ^ t * ct) ≤
          2 * γMax * P.Gφ * netGamma m N * netXi m N ^ t * ct :=
        (mul_le_mul_of_nonneg_right hγMax (by positivity)).trans_eq (by ring)
      have h2 : γ * ((2 * γ)⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2) =
          2⁻¹ * (netGamma m N * netXi m N ^ t * ct) ^ 2 := by field_simp [hγ.ne']
      linarith
  have hnn : ∀ t, 0 ≤ seqGammaBepsBound P N γMax x₀ t := fun t ↦
    (mul_nonneg hγ.le (seqBeps_nonneg hA hN hγ.le (hγ.le.trans hγMax) x₀ t)).trans (hpt t)
  exact (Finset.sum_le_sum fun t _ ↦ hpt t).trans
    ((summable_seqGammaBepsBound P hN γMax x₀).sum_le_tsum (Finset.range T) fun t _ ↦ hnn t)

/-- Uniform-in-`(γ, T)` finite-sum bound for `√(2γ) * seqBsqrtEps` when `0 < γ ≤ γMax`. -/
theorem sum_sqrt_mul_seqBsqrtEps_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T, Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t ≤
      ∑' t : ℕ, seqSqrtGammaBsqrtEpsBound P N γMax x₀ t := by
  have hpt : ∀ t : ℕ, Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t ≤
      seqSqrtGammaBsqrtEpsBound P N γMax x₀ t := fun t ↦ by
    by_cases hm1 : m ≤ 1
    · simp only [seqBsqrtEps_def, seqSqrtGammaBsqrtEpsBound_def, hm1, ↓reduceIte, mul_zero, le_rfl]
    · rw [seqBsqrtEps_def, seqSqrtGammaBsqrtEpsBound_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), mul_add]
      set ct := Cq P γMax x₀ + Cq1 P γMax * (t : ℝ) + Cq2 P γMax * (t : ℝ) ^ 2
      have hγM := hγ.le.trans hγMax
      have hcq := Cq_nonneg hA hγM x₀; have hcq1 := Cq1_nonneg hA hγM
      have hcq2 := Cq2_nonneg P γMax
      have hsqrt_mul_t : Real.sqrt (Cq1 P γMax * (t : ℝ)) ≤ Real.sqrt (Cq1 P γMax) * (t : ℝ) := by
        rw [Real.sqrt_mul hcq1]
        exact mul_le_mul_of_nonneg_left (sqrt_nat_le_self t) (Real.sqrt_nonneg _)
      have hsqrt_g : Real.sqrt (2 * γ) ≤ Real.sqrt (2 * γMax) := Real.sqrt_le_sqrt (by linarith)
      have hs2_pos : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
      have hcancel : Real.sqrt (2 * γ) * ((Real.sqrt (2 * γ))⁻¹ *
          (netGamma m N * netXi m N ^ t * ct)) = netGamma m N * netXi m N ^ t * ct := by
        rw [← mul_assoc, mul_inv_cancel₀ hs2_pos.ne', one_mul]
      have h1 : Real.sqrt (2 * γ) * (Real.sqrt (2 * P.Gφ * netGamma m N) *
            Real.sqrt (netXi m N ^ t) * (Real.sqrt (Cq P γMax x₀) +
              Real.sqrt (Cq1 P γMax * (t : ℝ)) + Real.sqrt (Cq2 P γMax) * (t : ℝ))) ≤
          Real.sqrt (2 * γMax) * Real.sqrt (2 * P.Gφ * netGamma m N) *
            Real.sqrt (netXi m N) ^ t * (Real.sqrt (Cq P γMax x₀) +
              Real.sqrt (Cq1 P γMax) * (t : ℝ) + Real.sqrt (Cq2 P γMax) * (t : ℝ)) := by
        rw [sqrt_pow_of_nonneg (netXi_nonneg hN) t, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt_g (Real.sqrt_nonneg _))
          (pow_nonneg (Real.sqrt_nonneg _) t)) (by linarith) (by positivity) (by positivity)
      linarith
  have hnn : ∀ t, 0 ≤ seqSqrtGammaBsqrtEpsBound P N γMax x₀ t := fun t ↦
    (mul_nonneg (Real.sqrt_nonneg _)
      (seqBsqrtEps_nonneg hA hN γ (hγ.le.trans hγMax) x₀ t)).trans (hpt t)
  exact (Finset.sum_le_sum fun t _ ↦ hpt t).trans
    ((summable_seqSqrtGammaBsqrtEpsBound P hN γMax x₀).sum_le_tsum (Finset.range T)
      fun t _ ↦ hnn t)

end PolyGeomBounds

end Papers.arxiv_2111_03820
