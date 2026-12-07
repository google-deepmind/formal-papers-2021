module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Accelerated
   Gradient Tracking over Time-varying Graphs for Decentralized Optimization",
   arXiv:2104.02596 (v1), https://arxiv.org/abs/2104.02596. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02596.TimeVaryingWindow

/-!
# Block-Wise Geometric Consensus Contraction over Time-Varying Graphs

Windowed consensus maxima `tvWindowMax{S,X,Y,Z}`, windowed energy sums `tvWindowPhiSum`,
block contraction factor `tvRho`, and the block-wise geometric consensus contraction bound
(`Lemma \ref{lemma3}`), formalized in Lean under standard Lean axioms.

## Main declarations

* **Windowed maxima, energy sums, and contraction rate**:
  `Papers.arxiv_2104_02596.tvWindowMaxS`, `Papers.arxiv_2104_02596.tvWindowMaxX`,
  `Papers.arxiv_2104_02596.tvWindowMaxY`, `Papers.arxiv_2104_02596.tvWindowMaxZ`,
  `Papers.arxiv_2104_02596.tvWindowPhiSum`, `Papers.arxiv_2104_02596.tvRho`.
* **Block geometric consensus contraction bound**:
  `Papers.arxiv_2104_02596.tvAccGT_block_consensus_geometric_bound`,
  `tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 4.3:

* Section 4.3, equations (49)–(50) and Lemma 3, equation:
  `tvWindowMaxS`, `tvWindowMaxX`, `tvWindowMaxY`, `tvWindowMaxZ`, `tvWindowPhiSum`, `tvRho`,
  `tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple`,
  `tvAccGT_block_consensus_geometric_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Windowed Maxima and Block Geometric Consensus Bound -/

section WindowDefs

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum of `g` over the trailing `γ`-step window `{k + 1 - γ, ..., k}` (or `0` if `γ = 0`). -/
def tvWindowMax (g : ℕ → ℝ) (k γ : ℕ) : ℝ :=
  if hγ : 1 ≤ γ then
    (Finset.Icc (k + 1 - γ) k).sup' ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ g
  else 0

/-- Nonnegativity of `tvWindowMax` for a pointwise nonnegative sequence `g`. -/
lemma tvWindowMax_nonneg {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r) (k γ : ℕ) :
    0 ≤ tvWindowMax g k γ := by
  unfold tvWindowMax
  split_ifs with hγ
  · have hk : k ∈ Finset.Icc (k + 1 - γ) k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact le_trans (hg k) (Finset.le_sup' (f := g) hk)
  · exact le_rfl

/-- Pointwise bound `g r ≤ tvWindowMax g k γ` for any index `r` in `{k + 1 - γ, ..., k}`. -/
lemma le_tvWindowMax {g : ℕ → ℝ} {k γ r : ℕ} (hγ : 1 ≤ γ)
    (hr : r ∈ Finset.Icc (k + 1 - γ) k) :
    g r ≤ tvWindowMax g k γ := by
  unfold tvWindowMax
  simp only [hγ, ↓reduceDIte]
  exact Finset.le_sup' (f := g) hr

/-- Upper bound `tvWindowMax g k γ ≤ B` from a nonnegative pointwise upper bound on the window. -/
lemma tvWindowMax_le {g : ℕ → ℝ} {k γ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ r ∈ Finset.Icc (k + 1 - γ) k, g r ≤ B) :
    tvWindowMax g k γ ≤ B := by
  unfold tvWindowMax
  split_ifs with hγ
  · exact Finset.sup'_le _ _ h
  · exact hB

/-- Shifted-window characterization of `tvWindowMax g (k + γ) γ` over `{k + 1, ..., k + γ}`. -/
lemma tvWindowMax_add_eq (g : ℕ → ℝ) (k : ℕ) {γ : ℕ} (hγ : 1 ≤ γ) :
    tvWindowMax g (k + γ) γ =
      (Finset.Icc (k + 1) (k + γ)).sup'
        ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ g := by
  unfold tvWindowMax
  simp only [hγ, ↓reduceDIte]
  have hsub : k + γ + 1 - γ = k + 1 := by omega
  simp only [hsub]

/-- Windowed cumulative consensus energy sum `\Phi^{k, γ}` over `{k, ..., k + γ - 1}`. -/
def tvWindowPhiSum (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (f : ι → E → ℝ)
    (g : ι → E → E) (L τ : ℝ) (k γ : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc k (k + γ - 1), θ r ^ 2 * tvPhi f g L τ θ seq r

theorem tvWindowPhiSum_def (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (f : ι → E → ℝ)
    (g : ι → E → E) (L τ : ℝ) (k γ : ℕ) :
    tvWindowPhiSum seq θ f g L τ k γ =
      ∑ r ∈ Finset.Icc k (k + γ - 1), θ r ^ 2 * tvPhi f g L τ θ seq r := rfl

@[simp, grind =]
theorem tvWindowPhiSum_apply (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (f : ι → E → ℝ)
    (g : ι → E → E) (L τ : ℝ) (k γ : ℕ) :
    tvWindowPhiSum seq θ f g L τ k γ =
      ∑ r ∈ Finset.Icc k (k + γ - 1), θ r ^ 2 * tvPhi f g L τ θ seq r := rfl

end WindowDefs

section BlockGeometric

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Windowed maximum squared consensus norm `M_s^{k, γ}` over `{k - γ + 1, ..., k}`. -/
def tvWindowMaxS (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) : ℝ :=
  tvWindowMax (fun r ↦ ‖consensusProj (seq r).s‖ ^ 2) k γ

/-- Windowed maximum squared consensus norm `M_x^{k, γ}` over `{k - γ + 1, ..., k}`. -/
def tvWindowMaxX (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) : ℝ :=
  tvWindowMax (fun r ↦ ‖consensusProj (seq r).x‖ ^ 2) k γ

/-- Windowed maximum squared consensus norm `M_y^{k, γ}` over `{k - γ + 1, ..., k}`. -/
def tvWindowMaxY (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) : ℝ :=
  tvWindowMax (fun r ↦ ‖consensusProj (seq r).y‖ ^ 2) k γ

/-- Windowed maximum weighted squared consensus norm `M_z^{k, γ}` over `{k - γ + 1, ..., k}`. -/
def tvWindowMaxZ (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (k γ : ℕ) : ℝ :=
  tvWindowMax (fun r ↦ θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2) k γ

theorem tvWindowMaxS_def (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    tvWindowMaxS seq k γ = tvWindowMax (fun r ↦ ‖consensusProj (seq r).s‖ ^ 2) k γ := rfl

theorem tvWindowMaxX_def (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    tvWindowMaxX seq k γ = tvWindowMax (fun r ↦ ‖consensusProj (seq r).x‖ ^ 2) k γ := rfl

theorem tvWindowMaxY_def (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    tvWindowMaxY seq k γ = tvWindowMax (fun r ↦ ‖consensusProj (seq r).y‖ ^ 2) k γ := rfl

theorem tvWindowMaxZ_def (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (k γ : ℕ) :
    tvWindowMaxZ seq θ k γ =
      tvWindowMax (fun r ↦ θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2) k γ := rfl

/-- Nonnegativity of `tvWindowMaxS`. -/
lemma tvWindowMaxS_nonneg (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    0 ≤ tvWindowMaxS seq k γ :=
  tvWindowMax_nonneg (fun _ ↦ sq_nonneg _) k γ

/-- Nonnegativity of `tvWindowMaxX`. -/
lemma tvWindowMaxX_nonneg (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    0 ≤ tvWindowMaxX seq k γ :=
  tvWindowMax_nonneg (fun _ ↦ sq_nonneg _) k γ

/-- Nonnegativity of `tvWindowMaxY`. -/
lemma tvWindowMaxY_nonneg (seq : ℕ → AccGTIterate ι E) (k γ : ℕ) :
    0 ≤ tvWindowMaxY seq k γ :=
  tvWindowMax_nonneg (fun _ ↦ sq_nonneg _) k γ

/-- Nonnegativity of `tvWindowMaxZ`. -/
lemma tvWindowMaxZ_nonneg (seq : ℕ → AccGTIterate ι E) (θ : ℕ → ℝ) (k γ : ℕ) :
    0 ≤ tvWindowMaxZ seq θ k γ :=
  tvWindowMax_nonneg (fun _ ↦ by positivity) k γ

/-- Block-wise geometric contraction rate `\rho = (1 - (1 - \sigma_\gamma) / 5)^{1 / \gamma}`. -/
def tvRho (γ : ℕ) (σγ : ℝ) : ℝ :=
  (1 - (1 - σγ) / 5) ^ ((γ : ℝ)⁻¹)

theorem tvRho_def (γ : ℕ) (σγ : ℝ) :
    tvRho γ σγ = (1 - (1 - σγ) / 5) ^ ((γ : ℝ)⁻¹) := rfl

@[simp, grind =]
theorem tvRho_apply (γ : ℕ) (σγ : ℝ) :
    tvRho γ σγ = (1 - (1 - σγ) / 5) ^ ((γ : ℝ)⁻¹) := rfl

/-- Positivity of `tvRho γ σγ` for `0 ≤ σγ`. -/
lemma tvRho_pos {γ : ℕ} {σγ : ℝ} (hσ₀ : 0 ≤ σγ) : 0 < tvRho γ σγ := by
  rw [tvRho_def]
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Upper bound `tvRho γ σγ ≤ 1` for `0 ≤ σγ < 1`. -/
lemma tvRho_le_one {γ : ℕ} {σγ : ℝ} (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) :
    tvRho γ σγ ≤ 1 := by
  rw [tvRho_def]
  exact Real.rpow_le_one (by linarith) (by linarith) (by positivity)

/-- Identity `tvRho γ σγ ^ γ = 1 - (1 - σγ) / 5` for `1 ≤ γ` and `0 ≤ σγ`. -/
lemma tvRho_pow_gamma {γ : ℕ} (hγ : 1 ≤ γ) {σγ : ℝ} (hσ₀ : 0 ≤ σγ) :
    tvRho γ σγ ^ γ = 1 - (1 - σγ) / 5 := by
  have hγ_ne : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tvRho_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hγ_ne,
    Real.rpow_one]

private lemma sum_Icc_split_two (F : ℕ → ℝ) {k γ : ℕ} (hγ : 1 ≤ γ) (hk : γ ≤ k) :
    ∑ r ∈ Finset.Icc (k + 1 - γ) (k + γ), F r =
      (∑ r ∈ Finset.Icc (k + 1 - γ) k, F r) + (∑ r ∈ Finset.Icc (k + 1) (k + γ), F r) := by
  rw [← Finset.Ico_succ_right_eq_Icc (k + 1 - γ) (k + γ),
    ← Finset.Ico_succ_right_eq_Icc (k + 1 - γ) k,
    ← Finset.Ico_succ_right_eq_Icc (k + 1) (k + γ)]
  exact (Finset.sum_Ico_consecutive F (by omega : k + 1 - γ ≤ k + 1)
    (by omega : k + 1 ≤ k + γ + 1)).symm

private lemma sum_Icc_phi_split (F : ℕ → ℝ) {k γ : ℕ} (hγ : 1 ≤ γ) (hk : γ ≤ k) :
    ∑ r ∈ Finset.Icc (k - γ) (k + γ - 1), F r =
      (∑ r ∈ Finset.Icc (k - γ) ((k - γ) + γ - 1), F r) +
        (∑ r ∈ Finset.Icc k (k + γ - 1), F r) := by
  have h1 : (k - γ) + γ - 1 + 1 = k := by omega
  have h2 : k + γ - 1 + 1 = k + γ := by omega
  rw [← Finset.Ico_succ_right_eq_Icc (k - γ) (k + γ - 1),
    ← Finset.Ico_succ_right_eq_Icc (k - γ) ((k - γ) + γ - 1),
    ← Finset.Ico_succ_right_eq_Icc k (k + γ - 1)]
  simp only [Order.succ_eq_add_one, h2, h1]
  exact (Finset.sum_Ico_consecutive F (by omega : k - γ ≤ k)
    (by omega : k ≤ k + γ)).symm

private lemma sum_tvWindowMax_pair_le (g : ℕ → ℝ) {k γ : ℕ} (hγ : 1 ≤ γ) (hk : γ ≤ k) :
    ∑ r ∈ Finset.Icc (k + 1 - γ) (k + γ), g r ≤
      (γ : ℝ) * (tvWindowMax g k γ + tvWindowMax g (k + γ) γ) := by
  rw [sum_Icc_split_two g hγ hk]
  have hs1 : ∑ r ∈ Finset.Icc (k + 1 - γ) k, g r ≤ (γ : ℝ) * tvWindowMax g k γ := by
    calc ∑ r ∈ Finset.Icc (k + 1 - γ) k, g r
        ≤ ∑ _r ∈ Finset.Icc (k + 1 - γ) k, tvWindowMax g k γ :=
          Finset.sum_le_sum fun r hr ↦ le_tvWindowMax hγ hr
      _ = ((Finset.Icc (k + 1 - γ) k).card : ℝ) * tvWindowMax g k γ := by
          simp [nsmul_eq_mul]
      _ = (γ : ℝ) * tvWindowMax g k γ := by
          rw [Nat.card_Icc]; congr 1; exact_mod_cast (by omega : k + 1 - (k + 1 - γ) = γ)
  have hs2 : ∑ r ∈ Finset.Icc (k + 1) (k + γ), g r ≤ (γ : ℝ) * tvWindowMax g (k + γ) γ := by
    have hsub : k + γ + 1 - γ = k + 1 := by omega
    calc ∑ r ∈ Finset.Icc (k + 1) (k + γ), g r
        ≤ ∑ _r ∈ Finset.Icc (k + 1) (k + γ), tvWindowMax g (k + γ) γ :=
          Finset.sum_le_sum fun r hr ↦ le_tvWindowMax hγ (by simpa only [hsub] using hr)
      _ = ((Finset.Icc (k + 1) (k + γ)).card : ℝ) * tvWindowMax g (k + γ) γ := by
          simp [nsmul_eq_mul]
      _ = (γ : ℝ) * tvWindowMax g (k + γ) γ := by
          rw [Nat.card_Icc]; congr 1; exact_mod_cast (by omega : k + γ + 1 - (k + 1) = γ)
  linarith

private lemma tvAccGT_weights_bounds
    {c₀ c₁ c₂ c₃ γ σγ μ α L τ : ℝ}
    (hc₀ : c₀ = 4 * L ^ 2 * (1 + 1 / τ))
    (hc₁ : c₁ = (1 - σγ) ^ 2 / (81 * L ^ 2 * γ ^ 2 * (1 + 1 / τ)))
    (hc₂ : c₂ = 884 * γ ^ 2 / (1 - σγ) ^ 2)
    (hc₃ : c₃ = 4)
    (hγ : 1 ≤ γ) (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) (hL : 0 < L) (hτ : 0 < τ)
    (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * γ ^ 3 * Real.sqrt (1 + 1 / τ))) :
    8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ) ≤ c₁ * (1 - σγ) / 20 ∧
      4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ) ≤ c₂ * (1 - σγ) / 20 ∧
      4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
        8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ) ≤ c₃ * (1 - σγ) / 20 := by
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have h1σ_le : 1 - σγ ≤ 1 := by linarith
  have h1τ : 1 ≤ 1 + 1 / τ := le_add_of_nonneg_right (by positivity)
  have hα_sq : α ^ 2 ≤ (1 - σγ) ^ 6 / (3385 ^ 2 * L ^ 2 * γ ^ 6 * (1 + 1 / τ)) := by
    have hsq := pow_le_pow_left₀ hα₀ hα₁ 2
    have hsqrt_sq : Real.sqrt (1 + 1 / τ) ^ 2 = 1 + 1 / τ := Real.sq_sqrt (by positivity)
    calc α ^ 2
        ≤ ((1 - σγ) ^ 3 / (3385 * L * γ ^ 3 * Real.sqrt (1 + 1 / τ))) ^ 2 := hsq
      _ = (1 - σγ) ^ 6 / (3385 ^ 2 * L ^ 2 * γ ^ 6 * Real.sqrt (1 + 1 / τ) ^ 2) := by ring
      _ = (1 - σγ) ^ 6 / (3385 ^ 2 * L ^ 2 * γ ^ 6 * (1 + 1 / τ)) := by rw [hsqrt_sq]
  have hw1 : 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ) ≤ c₁ * (1 - σγ) / 20 := by
    have hnum : (7072 / 3385 ^ 2 : ℝ) ≤ 1 / 1620 := by norm_num
    have hpos : 0 ≤ (1 - σγ) ^ 3 / (L ^ 2 * γ ^ 2 * (1 + 1 / τ)) := by positivity
    calc 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)
        = (7072 * γ ^ 4 / (1 - σγ) ^ 3) * α ^ 2 := by
          rw [hc₂]; field_simp [h1σ.ne']; ring
      _ ≤ (7072 * γ ^ 4 / (1 - σγ) ^ 3) *
            ((1 - σγ) ^ 6 / (3385 ^ 2 * L ^ 2 * γ ^ 6 * (1 + 1 / τ))) := by gcongr
      _ = (7072 / 3385 ^ 2) * ((1 - σγ) ^ 3 / (L ^ 2 * γ ^ 2 * (1 + 1 / τ))) := by
          field_simp [h1σ.ne', hL.ne', (by positivity : γ ≠ 0), (by positivity : 1 + 1 / τ ≠ 0)]
      _ ≤ (1 / 1620) * ((1 - σγ) ^ 3 / (L ^ 2 * γ ^ 2 * (1 + 1 / τ))) :=
          mul_le_mul_of_nonneg_right hnum hpos
      _ = c₁ * (1 - σγ) / 20 := by
          rw [hc₁]
          field_simp [h1σ.ne', hL.ne', (by positivity : γ ≠ 0), (by positivity : 1 + 1 / τ ≠ 0)]
          ring
  have hterm1 : 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) = (16 / 81) * (1 - σγ) := by
    rw [hc₁, hc₀]
    field_simp [h1σ.ne', hL.ne', (by positivity : γ ≠ 0), (by positivity : 1 + 1 / τ ≠ 0)]
    ring
  have hw2 : 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ) ≤
      c₂ * (1 - σγ) / 20 := by
    have hterm2 : 11 * c₃ * γ ^ 2 / (1 - σγ) = 44 * γ ^ 2 / (1 - σγ) := by rw [hc₃]; ring
    have h1σ_le_γ : 1 - σγ ≤ γ ^ 2 / (1 - σγ) := by
      rw [le_div_iff₀ h1σ]
      calc (1 - σγ) * (1 - σγ) ≤ 1 * 1 := mul_le_mul h1σ_le h1σ_le h1σ.le zero_le_one
        _ ≤ γ * γ := mul_le_mul hγ hγ zero_le_one (by positivity)
        _ = γ ^ 2 := by ring
    have hnum : (3580 / 81 : ℝ) ≤ 884 / 20 := by norm_num
    have hpos : 0 ≤ γ ^ 2 / (1 - σγ) := by positivity
    rw [hterm1, hterm2]
    calc (16 / 81) * (1 - σγ) + 44 * γ ^ 2 / (1 - σγ)
        ≤ (16 / 81) * (γ ^ 2 / (1 - σγ)) + 44 * γ ^ 2 / (1 - σγ) := by gcongr
      _ = (3580 / 81) * (γ ^ 2 / (1 - σγ)) := by ring
      _ ≤ (884 / 20) * (γ ^ 2 / (1 - σγ)) := mul_le_mul_of_nonneg_right hnum hpos
      _ = c₂ * (1 - σγ) / 20 := by rw [hc₂]; field_simp [h1σ.ne']
  have hw3 : 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
      8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ) ≤ c₃ * (1 - σγ) / 20 := by
    have hμ_sq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ₀ hμL 2
    have h1σ_pow : (1 - σγ) ^ 3 ≤ (1 - σγ) := by
      calc (1 - σγ) ^ 3 = (1 - σγ) ^ 2 * (1 - σγ) := by ring
        _ ≤ 1 * (1 - σγ) := mul_le_mul_of_nonneg_right (by nlinarith [h1σ.le, h1σ_le]) h1σ.le
        _ = 1 - σγ := one_mul _
    have hγ_pow : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
    have hterm2 : 8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ) ≤
        (7072 / 3385 ^ 2) * (1 - σγ) := by
      calc 8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)
          = (7072 * γ ^ 4 / (1 - σγ) ^ 3) * μ ^ 2 * α ^ 2 := by
            rw [hc₂]; field_simp [h1σ.ne']; ring
        _ ≤ (7072 * γ ^ 4 / (1 - σγ) ^ 3) * L ^ 2 *
              ((1 - σγ) ^ 6 / (3385 ^ 2 * L ^ 2 * γ ^ 6 * (1 + 1 / τ))) := by gcongr
        _ = (7072 / 3385 ^ 2) * ((1 - σγ) ^ 3 / (γ ^ 2 * (1 + 1 / τ))) := by
            field_simp [h1σ.ne', hL.ne', (by positivity : γ ≠ 0), (by positivity : 1 + 1 / τ ≠ 0)]
        _ ≤ (7072 / 3385 ^ 2) * ((1 - σγ) / (1 * 1)) := by gcongr
        _ = (7072 / 3385 ^ 2) * (1 - σγ) := by ring
    have hnum : (16 / 81 + 7072 / 3385 ^ 2 : ℝ) ≤ 1 / 5 := by norm_num
    rw [hterm1]
    calc (16 / 81) * (1 - σγ) + 8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)
        ≤ (16 / 81) * (1 - σγ) + (7072 / 3385 ^ 2) * (1 - σγ) := by gcongr
      _ = (16 / 81 + 7072 / 3385 ^ 2) * (1 - σγ) := by ring
      _ ≤ (1 / 5) * (1 - σγ) := mul_le_mul_of_nonneg_right hnum h1σ.le
      _ = c₃ * (1 - σγ) / 20 := by rw [hc₃]; ring
  exact ⟨hw1, hw2, hw3⟩

private lemma tvAccGT_weights_combine
    {c₀ c₁ c₂ c₃ γ σγ μ α L τ : ℝ}
    (hc₀ : c₀ = 4 * L ^ 2 * (1 + 1 / τ))
    (hc₁ : c₁ = (1 - σγ) ^ 2 / (81 * L ^ 2 * γ ^ 2 * (1 + 1 / τ)))
    (hc₂ : c₂ = 884 * γ ^ 2 / (1 - σγ) ^ 2)
    (hc₃ : c₃ = 4)
    (hγ : 1 ≤ γ) (hσ₀ : 0 ≤ σγ) (hσ₁ : σγ < 1) (hL : 0 < L) (hτ : 0 < τ)
    (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * γ ^ 3 * Real.sqrt (1 + 1 / τ)))
    {Ms0 Ms1 Mz0 Mz1 Mx0 Mx1 PhiSum : ℝ}
    (hMs0 : 0 ≤ Ms0) (hMs1 : 0 ≤ Ms1) (hMz0 : 0 ≤ Mz0) (hMz1 : 0 ≤ Mz1)
    (hMx0 : 0 ≤ Mx0) (hMx1 : 0 ≤ Mx1) (hPhi : 0 ≤ PhiSum)
    (hMs : Ms1 ≤ ((1 + σγ) / 2) * Ms0 + (2 * γ / (1 - σγ)) * PhiSum +
      (4 * γ ^ 2 / (1 - σγ)) * (c₀ * Mz0 + c₀ * Mz1 + c₀ * Mx0 + c₀ * Mx1))
    (hMx : Mx1 ≤ ((1 + σγ) / 2) * Mx0 + (11 * γ ^ 2 / (1 - σγ)) * (Mz0 + Mz1))
    (hMz : Mz1 ≤ ((1 + σγ) / 2) * Mz0 +
      (8 * γ ^ 2 / (1 - σγ)) * (μ ^ 2 * α ^ 2 * Mx0 + μ ^ 2 * α ^ 2 * Mx1 +
        α ^ 2 * Ms0 + α ^ 2 * Ms1)) :
    c₁ * Ms1 + c₂ * Mz1 + c₃ * Mx1 ≤
      (1 - (1 - σγ) / 5) * (c₁ * Ms0 + c₂ * Mz0 + c₃ * Mx0) +
        (40 * c₁ * γ / (19 * (1 - σγ))) * PhiSum := by
  obtain ⟨hw1, hw2, hw3⟩ := tvAccGT_weights_bounds hc₀ hc₁ hc₂ hc₃
    hγ hσ₀ hσ₁ hL hτ hμ₀ hμL hα₀ hα₁
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hc₁_nn : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hc₃_nn : 0 ≤ c₃ := by rw [hc₃]; positivity
  let U0 := c₁ * Ms0 + c₂ * Mz0 + c₃ * Mx0
  let U1 := c₁ * Ms1 + c₂ * Mz1 + c₃ * Mx1
  have hcomb : U1 ≤
      (8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms1 +
        (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz1 +
        (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx1 +
        (c₁ * ((1 + σγ) / 2) + 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms0 +
        (c₂ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
          11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz0 +
        (c₃ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
          8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx0 +
        (2 * c₁ * γ / (1 - σγ)) * PhiSum := by
    calc U1 = c₁ * Ms1 + c₂ * Mz1 + c₃ * Mx1 := rfl
      _ ≤ c₁ * (((1 + σγ) / 2) * Ms0 + (2 * γ / (1 - σγ)) * PhiSum +
            (4 * γ ^ 2 / (1 - σγ)) * (c₀ * Mz0 + c₀ * Mz1 + c₀ * Mx0 + c₀ * Mx1)) +
          c₂ * (((1 + σγ) / 2) * Mz0 +
            (8 * γ ^ 2 / (1 - σγ)) * (μ ^ 2 * α ^ 2 * Mx0 + μ ^ 2 * α ^ 2 * Mx1 +
              α ^ 2 * Ms0 + α ^ 2 * Ms1)) +
          c₃ * (((1 + σγ) / 2) * Mx0 + (11 * γ ^ 2 / (1 - σγ)) * (Mz0 + Mz1)) := by gcongr
      _ = _ := by ring
  have hU_next :
      (8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms1 +
        (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz1 +
        (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx1 ≤
      ((1 - σγ) / 20) * U1 := by
    calc _ ≤ (c₁ * (1 - σγ) / 20) * Ms1 + (c₂ * (1 - σγ) / 20) * Mz1 +
            (c₃ * (1 - σγ) / 20) * Mx1 := by gcongr
      _ = ((1 - σγ) / 20) * U1 := by dsimp only [U1]; ring
  have hstep_c : (1 + σγ) / 2 + (1 - σγ) / 20 ≤ (3 + σγ) / 4 := by linarith
  have hU_prev :
      (c₁ * ((1 + σγ) / 2) + 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms0 +
        (c₂ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
          11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz0 +
        (c₃ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
          8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx0 ≤
      ((3 + σγ) / 4) * U0 := by
    have ha : c₁ * ((1 + σγ) / 2) + 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ) ≤
        ((3 + σγ) / 4) * c₁ :=
      calc c₁ * ((1 + σγ) / 2) + 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)
          ≤ c₁ * ((1 + σγ) / 2) + c₁ * (1 - σγ) / 20 := add_le_add le_rfl hw1
        _ = ((1 + σγ) / 2 + (1 - σγ) / 20) * c₁ := by ring
        _ ≤ ((3 + σγ) / 4) * c₁ := mul_le_mul_of_nonneg_right hstep_c hc₁_nn
    have hb : c₂ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
        11 * c₃ * γ ^ 2 / (1 - σγ) ≤ ((3 + σγ) / 4) * c₂ :=
      calc c₂ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ)
          = c₂ * ((1 + σγ) / 2) + (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
              11 * c₃ * γ ^ 2 / (1 - σγ)) := by ring
        _ ≤ c₂ * ((1 + σγ) / 2) + c₂ * (1 - σγ) / 20 := add_le_add le_rfl hw2
        _ = ((1 + σγ) / 2 + (1 - σγ) / 20) * c₂ := by ring
        _ ≤ ((3 + σγ) / 4) * c₂ := mul_le_mul_of_nonneg_right hstep_c hc₂_nn
    have hc : c₃ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
        8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ) ≤ ((3 + σγ) / 4) * c₃ :=
      calc c₃ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
            8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)
          = c₃ * ((1 + σγ) / 2) + (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
              8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) := by ring
        _ ≤ c₃ * ((1 + σγ) / 2) + c₃ * (1 - σγ) / 20 := add_le_add le_rfl hw3
        _ = ((1 + σγ) / 2 + (1 - σγ) / 20) * c₃ := by ring
        _ ≤ ((3 + σγ) / 4) * c₃ := mul_le_mul_of_nonneg_right hstep_c hc₃_nn
    calc _ ≤ (((3 + σγ) / 4) * c₁) * Ms0 + (((3 + σγ) / 4) * c₂) * Mz0 +
            (((3 + σγ) / 4) * c₃) * Mx0 := by gcongr
      _ = ((3 + σγ) / 4) * U0 := by dsimp only [U0]; ring
  have h19_pos : 0 < (19 + σγ) / 20 := by linarith
  have hrho_step : (3 + σγ) / 4 ≤ ((19 + σγ) / 20) * (1 - (1 - σγ) / 5) := by
    have hid : ((19 + σγ) / 20) * (1 - (1 - σγ) / 5) - (3 + σγ) / 4 =
        (1 - σγ) ^ 2 / 100 := by ring
    linarith [sq_nonneg (1 - σγ)]
  have hU0_nn : 0 ≤ U0 := by dsimp only [U0]; positivity
  have hscaled : ((19 + σγ) / 20) * U1 ≤
      ((19 + σγ) / 20) * ((1 - (1 - σγ) / 5) * U0) + (2 * c₁ * γ / (1 - σγ)) * PhiSum := by
    calc ((19 + σγ) / 20) * U1
        = U1 - ((1 - σγ) / 20) * U1 := by ring
      _ ≤ (((1 - σγ) / 20) * U1 + ((3 + σγ) / 4) * U0 + (2 * c₁ * γ / (1 - σγ)) * PhiSum) -
            ((1 - σγ) / 20) * U1 := by
          have hcomb' : U1 ≤
              ((8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms1 +
                (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) + 11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz1 +
                (4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
                  8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx1) +
              ((c₁ * ((1 + σγ) / 2) + 8 * c₂ * γ ^ 2 * α ^ 2 / (1 - σγ)) * Ms0 +
                (c₂ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
                  11 * c₃ * γ ^ 2 / (1 - σγ)) * Mz0 +
                (c₃ * ((1 + σγ) / 2) + 4 * c₁ * c₀ * γ ^ 2 / (1 - σγ) +
                  8 * c₂ * γ ^ 2 * μ ^ 2 * α ^ 2 / (1 - σγ)) * Mx0) +
              (2 * c₁ * γ / (1 - σγ)) * PhiSum := hcomb.trans_eq (by ring)
          exact sub_le_sub_right (hcomb'.trans (add_le_add (add_le_add hU_next hU_prev) le_rfl)) _
      _ = ((3 + σγ) / 4) * U0 + (2 * c₁ * γ / (1 - σγ)) * PhiSum := by ring
      _ ≤ (((19 + σγ) / 20) * (1 - (1 - σγ) / 5)) * U0 + (2 * c₁ * γ / (1 - σγ)) * PhiSum := by
          gcongr
      _ = ((19 + σγ) / 20) * ((1 - (1 - σγ) / 5) * U0) + (2 * c₁ * γ / (1 - σγ)) * PhiSum := by
          ring
  have hphi_nn : 0 ≤ (2 * c₁ * γ / (1 - σγ)) * PhiSum := by positivity
  have h19_ge : (19 / 20 : ℝ) ≤ (19 + σγ) / 20 := by linarith
  have hdiv_phi : ((2 * c₁ * γ / (1 - σγ)) * PhiSum) / ((19 + σγ) / 20) ≤
      (40 * c₁ * γ / (19 * (1 - σγ))) * PhiSum := by
    calc ((2 * c₁ * γ / (1 - σγ)) * PhiSum) / ((19 + σγ) / 20)
        ≤ ((2 * c₁ * γ / (1 - σγ)) * PhiSum) / (19 / 20) :=
          div_le_div_of_nonneg_left hphi_nn (by norm_num) h19_ge
      _ = (40 * c₁ * γ / (19 * (1 - σγ))) * PhiSum := by
          field_simp [h1σ.ne']
          ring
  calc U1
      = (((19 + σγ) / 20) * U1) / ((19 + σγ) / 20) := (mul_div_cancel_left₀ _ h19_pos.ne').symm
    _ ≤ (((19 + σγ) / 20) * ((1 - (1 - σγ) / 5) * U0) +
          (2 * c₁ * γ / (1 - σγ)) * PhiSum) / ((19 + σγ) / 20) :=
        div_le_div_of_nonneg_right hscaled h19_pos.le
    _ = (1 - (1 - σγ) / 5) * U0 +
          ((2 * c₁ * γ / (1 - σγ)) * PhiSum) / ((19 + σγ) / 20) := by
        rw [add_div, mul_div_cancel_left₀ _ h19_pos.ne']
    _ ≤ (1 - (1 - σγ) / 5) * U0 + (40 * c₁ * γ / (19 * (1 - σγ))) * PhiSum := by
        gcongr

private lemma tvAccGT_block_lyapunov_step
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g) (hμL : μ ≤ L)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ_pos : ∀ k, 0 < θ k) (hθ_anti : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1))
    (x₀ : PiLp 2 fun _ : ι ↦ E) {k : ℕ} (hk : γ ≤ k) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    let c₁ := (1 - σγ) ^ 2 / (81 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ))
    let c₂ := 884 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2
    let c₃ : ℝ := 4
    let U : ℕ → ℝ := fun m ↦
      c₁ * tvWindowMaxS seq m γ + c₂ * tvWindowMaxZ seq θ m γ + c₃ * tvWindowMaxX seq m γ
    U (k + γ) ≤ (1 - (1 - σγ) / 5) * U k +
      (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
        (tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ) := by
  intro seq c₁ c₂ c₃ U
  have hγ := hW.seq₁.one_le
  have hσ₀ := hW.seq₁.nonneg_sigma
  have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hL : 0 < L := hf.pos_L
  set c₀ := 4 * L ^ 2 * (1 + 1 / τ)
  have hp1 : 0 ≤ tvWindowPhiSum seq θ f g L τ (k - γ) γ :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (tvPhi_nonneg hf hτ θ seq r)
  have hp2 : 0 ≤ tvWindowPhiSum seq θ f g L τ k γ :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (tvPhi_nonneg hf hτ θ seq r)
  have hMs : tvWindowMaxS seq (k + γ) γ ≤
      ((1 + σγ) / 2) * tvWindowMaxS seq k γ +
        (2 * (γ : ℝ) / (1 - σγ)) *
          (tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ) +
        (4 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (c₀ * tvWindowMaxZ seq θ k γ + c₀ * tvWindowMaxZ seq θ (k + γ) γ +
            c₀ * tvWindowMaxX seq k γ + c₀ * tvWindowMaxX seq (k + γ) γ) := by
    have hB_nn : 0 ≤ ((1 + σγ) / 2) * tvWindowMaxS seq k γ +
        (2 * (γ : ℝ) / (1 - σγ)) *
          (tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ) +
        (4 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (c₀ * tvWindowMaxZ seq θ k γ + c₀ * tvWindowMaxZ seq θ (k + γ) γ +
            c₀ * tvWindowMaxX seq k γ + c₀ * tvWindowMaxX seq (k + γ) γ) := by
      have h1 := tvWindowMaxS_nonneg seq k γ
      have h2 := tvWindowMaxZ_nonneg seq θ k γ
      have h3 := tvWindowMaxZ_nonneg seq θ (k + γ) γ
      have h4 := tvWindowMaxX_nonneg seq k γ
      have h5 := tvWindowMaxX_nonneg seq (k + γ) γ
      positivity
    dsimp only [tvWindowMaxS]
    refine tvWindowMax_le hB_nn fun r hr ↦ ?_
    have hr' : r ∈ Finset.Icc (k + 1) (k + γ) := by
      simpa only [show k + γ + 1 - γ = k + 1 by omega] using hr
    have hr_mem := Finset.mem_Icc.mp hr'
    set t := r - 1
    have ht_eq : t + 1 = r := by omega
    have hb := (tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple
      hf hW hτ hα₀ hθ_pos hθ_anti hθ_le hθ_ratio x₀ (by omega : γ - 1 ≤ t)).1
    rw [ht_eq] at hb
    have hprev : ‖consensusProj (seq (r - γ)).s‖ ^ 2 ≤ tvWindowMaxS seq k γ := by
      rw [tvWindowMaxS_def]
      refine le_tvWindowMax (g := fun m ↦ ‖consensusProj (seq m).s‖ ^ 2)
        hγ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hphi_sub : ∑ m ∈ Finset.Icc (r - γ) t, θ m ^ 2 * tvPhi f g L τ θ seq m ≤
        tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ := by
      simp only [tvWindowPhiSum_apply]
      rw [← sum_Icc_phi_split (fun m ↦ θ m ^ 2 * tvPhi f g L τ θ seq m) hγ hk]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩)
        (fun m _ _ ↦ mul_nonneg (sq_nonneg _) (tvPhi_nonneg hf hτ θ seq m))
    have hzx_sub : ∑ m ∈ Finset.Icc (r - γ) t,
        (c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 + c₀ * ‖consensusProj (seq m).x‖ ^ 2) ≤
        2 * (γ : ℝ) * (c₀ * tvWindowMaxZ seq θ k γ + c₀ * tvWindowMaxZ seq θ (k + γ) γ +
          c₀ * tvWindowMaxX seq k γ + c₀ * tvWindowMaxX seq (k + γ) γ) := by
      have hsub : ∑ m ∈ Finset.Icc (r - γ) t,
          (c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 + c₀ * ‖consensusProj (seq m).x‖ ^ 2) ≤
          ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
            (c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq m).x‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by simp at hm hr'; omega, by simp at hm hr'; omega⟩)
          (fun m _ _ ↦ by positivity)
      have hz_sum := sum_tvWindowMax_pair_le
        (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) hγ hk
      have hx_sum := sum_tvWindowMax_pair_le
        (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) hγ hk
      dsimp only [tvWindowMaxZ, tvWindowMaxX]
      calc ∑ m ∈ Finset.Icc (r - γ) t,
            (c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 + c₀ * ‖consensusProj (seq m).x‖ ^ 2)
          ≤ c₀ * ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
              θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 +
            c₀ * ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
              ‖consensusProj (seq m).x‖ ^ 2 :=
            hsub.trans_eq (by simp [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum])
        _ ≤ c₀ * ((γ : ℝ) * (tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) k γ +
              tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) (k + γ) γ)) +
            c₀ * ((γ : ℝ) * (tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ)) := by
            gcongr
        _ = (γ : ℝ) * (c₀ * tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) k γ +
              c₀ * tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) (k + γ) γ +
              c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ) := by
            ring
        _ ≤ 2 * (γ : ℝ) * (c₀ * tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) k γ +
              c₀ * tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) (k + γ) γ +
              c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ) := by
            have hnn : 0 ≤ (γ : ℝ) * (c₀ * tvWindowMax
                (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) k γ +
                c₀ * tvWindowMax (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) (k + γ) γ +
                c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
                c₀ * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ) := by
              have h2 := tvWindowMax_nonneg
                (fun m ↦ mul_nonneg (sq_nonneg (θ m)) (sq_nonneg ‖consensusProj (seq m).z‖)) k γ
              have h3 := tvWindowMax_nonneg
                (fun m ↦ mul_nonneg (sq_nonneg (θ m)) (sq_nonneg ‖consensusProj (seq m).z‖))
                (k + γ) γ
              have h4 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).x‖) k γ
              have h5 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).x‖) (k + γ) γ
              positivity
            linarith
    have hsplit_sum : ∑ m ∈ Finset.Icc (r - γ) t,
        (θ m ^ 2 * tvPhi f g L τ θ seq m +
          c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 +
          c₀ * ‖consensusProj (seq m).x‖ ^ 2) =
        (∑ m ∈ Finset.Icc (r - γ) t, θ m ^ 2 * tvPhi f g L τ θ seq m) +
          ∑ m ∈ Finset.Icc (r - γ) t,
            (c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 +
              c₀ * ‖consensusProj (seq m).x‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    calc ‖consensusProj (seq r).s‖ ^ 2
        ≤ ((1 + σγ) / 2) * ‖consensusProj (seq (r - γ)).s‖ ^ 2 +
            (2 * (γ : ℝ) / (1 - σγ)) * ∑ m ∈ Finset.Icc (r - γ) t,
              (θ m ^ 2 * tvPhi f g L τ θ seq m +
                c₀ * θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 +
                c₀ * ‖consensusProj (seq m).x‖ ^ 2) := hb
      _ ≤ ((1 + σγ) / 2) * tvWindowMaxS seq k γ +
            (2 * (γ : ℝ) / (1 - σγ)) *
              ((tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ) +
                2 * (γ : ℝ) * (c₀ * tvWindowMaxZ seq θ k γ + c₀ * tvWindowMaxZ seq θ (k + γ) γ +
                  c₀ * tvWindowMaxX seq k γ + c₀ * tvWindowMaxX seq (k + γ) γ)) := by
          rw [hsplit_sum]
          gcongr
      _ = ((1 + σγ) / 2) * tvWindowMaxS seq k γ +
            (2 * (γ : ℝ) / (1 - σγ)) *
              (tvWindowPhiSum seq θ f g L τ (k - γ) γ + tvWindowPhiSum seq θ f g L τ k γ) +
            (4 * (γ : ℝ) ^ 2 / (1 - σγ)) *
              (c₀ * tvWindowMaxZ seq θ k γ + c₀ * tvWindowMaxZ seq θ (k + γ) γ +
                c₀ * tvWindowMaxX seq k γ + c₀ * tvWindowMaxX seq (k + γ) γ) := by
          ring
  have hMx : tvWindowMaxX seq (k + γ) γ ≤
      ((1 + σγ) / 2) * tvWindowMaxX seq k γ +
        (11 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) := by
    have hB_nn : 0 ≤ ((1 + σγ) / 2) * tvWindowMaxX seq k γ +
        (11 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) := by
      have h1 := tvWindowMaxX_nonneg seq k γ
      have h2 := tvWindowMaxZ_nonneg seq θ k γ
      have h3 := tvWindowMaxZ_nonneg seq θ (k + γ) γ
      positivity
    dsimp only [tvWindowMaxX]
    refine tvWindowMax_le hB_nn fun r hr ↦ ?_
    have hr' : r ∈ Finset.Icc (k + 1) (k + γ) := by
      simpa only [show k + γ + 1 - γ = k + 1 by omega] using hr
    have hr_mem := Finset.mem_Icc.mp hr'
    set t := r - 1
    have ht_eq : t + 1 = r := by omega
    have hb := (tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple
      hf hW hτ hα₀ hθ_pos hθ_anti hθ_le hθ_ratio x₀ (by omega : γ - 1 ≤ t)).2.1
    rw [ht_eq] at hb
    have hprev : ‖consensusProj (seq (r - γ)).x‖ ^ 2 ≤ tvWindowMaxX seq k γ := by
      rw [tvWindowMaxX_def]
      refine le_tvWindowMax (g := fun m ↦ ‖consensusProj (seq m).x‖ ^ 2)
        hγ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hz_sub : ∑ m ∈ Finset.Icc (t + 2 - γ) r, θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 ≤
        (γ : ℝ) * (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) := by
      have hsub : ∑ m ∈ Finset.Icc (t + 2 - γ) r, θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 ≤
          ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ), θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩)
          (fun m _ _ ↦ by positivity)
      exact hsub.trans (sum_tvWindowMax_pair_le
        (fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2) hγ hk)
    calc ‖consensusProj (seq r).x‖ ^ 2
        ≤ ((1 + σγ) / 2) * ‖consensusProj (seq (r - γ)).x‖ ^ 2 +
            ((55 / 10) * (γ : ℝ) / (1 - σγ)) *
              ∑ m ∈ Finset.Icc (t + 2 - γ) r, θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2 := hb
      _ ≤ ((1 + σγ) / 2) * tvWindowMaxX seq k γ +
            ((55 / 10) * (γ : ℝ) / (1 - σγ)) *
              ((γ : ℝ) * (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ)) := by
          gcongr
      _ ≤ ((1 + σγ) / 2) * tvWindowMaxX seq k γ +
            (11 * (γ : ℝ) ^ 2 / (1 - σγ)) *
              (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) := by
          have hz_nn : 0 ≤ tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ :=
            add_nonneg (tvWindowMaxZ_nonneg seq θ k γ) (tvWindowMaxZ_nonneg seq θ (k + γ) γ)
          have hpos : 0 ≤ (γ : ℝ) ^ 2 / (1 - σγ) *
              (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) := by positivity
          have h55 : ((55 / 10) * (γ : ℝ) / (1 - σγ)) *
                ((γ : ℝ) * (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ)) =
              (11 / 2) * ((γ : ℝ) ^ 2 / (1 - σγ) *
                (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ)) := by ring
          have h11 : (11 * (γ : ℝ) ^ 2 / (1 - σγ)) *
                (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ) =
              11 * ((γ : ℝ) ^ 2 / (1 - σγ) *
                (tvWindowMaxZ seq θ k γ + tvWindowMaxZ seq θ (k + γ) γ)) := by ring
          linarith
  have hMz : tvWindowMaxZ seq θ (k + γ) γ ≤
      ((1 + σγ) / 2) * tvWindowMaxZ seq θ k γ +
        (8 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (μ ^ 2 * α ^ 2 * tvWindowMaxX seq k γ + μ ^ 2 * α ^ 2 * tvWindowMaxX seq (k + γ) γ +
            α ^ 2 * tvWindowMaxS seq k γ + α ^ 2 * tvWindowMaxS seq (k + γ) γ) := by
    have hB_nn : 0 ≤ ((1 + σγ) / 2) * tvWindowMaxZ seq θ k γ +
        (8 * (γ : ℝ) ^ 2 / (1 - σγ)) *
          (μ ^ 2 * α ^ 2 * tvWindowMaxX seq k γ + μ ^ 2 * α ^ 2 * tvWindowMaxX seq (k + γ) γ +
            α ^ 2 * tvWindowMaxS seq k γ + α ^ 2 * tvWindowMaxS seq (k + γ) γ) := by
      have h1 := tvWindowMaxZ_nonneg seq θ k γ
      have h2 := tvWindowMaxX_nonneg seq k γ
      have h3 := tvWindowMaxX_nonneg seq (k + γ) γ
      have h4 := tvWindowMaxS_nonneg seq k γ
      have h5 := tvWindowMaxS_nonneg seq (k + γ) γ
      positivity
    dsimp only [tvWindowMaxZ]
    refine tvWindowMax_le hB_nn fun r hr ↦ ?_
    have hr' : r ∈ Finset.Icc (k + 1) (k + γ) := by
      simpa only [show k + γ + 1 - γ = k + 1 by omega] using hr
    have hr_mem := Finset.mem_Icc.mp hr'
    set t := r - 1
    have ht_eq : t + 1 = r := by omega
    have hb := (tvAccGT_window_consensus_bounds_of_isTimeVaryingConsensusTriple
      hf hW hτ hα₀ hθ_pos hθ_anti hθ_le hθ_ratio x₀ (by omega : γ - 1 ≤ t)).2.2
    rw [ht_eq] at hb
    have hprev : θ (r - γ) ^ 2 * ‖consensusProj (seq (r - γ)).z‖ ^ 2 ≤ tvWindowMaxZ seq θ k γ := by
      rw [tvWindowMaxZ_def]
      refine le_tvWindowMax (g := fun m ↦ θ m ^ 2 * ‖consensusProj (seq m).z‖ ^ 2)
        hγ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hxs_sub : ∑ m ∈ Finset.Icc (r - γ) t,
        (μ ^ 2 * α ^ 2 * ‖consensusProj (seq m).x‖ ^ 2 + α ^ 2 * ‖consensusProj (seq m).s‖ ^ 2) ≤
        2 * (γ : ℝ) * (μ ^ 2 * α ^ 2 * tvWindowMaxX seq k γ +
          μ ^ 2 * α ^ 2 * tvWindowMaxX seq (k + γ) γ +
          α ^ 2 * tvWindowMaxS seq k γ + α ^ 2 * tvWindowMaxS seq (k + γ) γ) := by
      have hsub : ∑ m ∈ Finset.Icc (r - γ) t,
          (μ ^ 2 * α ^ 2 * ‖consensusProj (seq m).x‖ ^ 2 +
            α ^ 2 * ‖consensusProj (seq m).s‖ ^ 2) ≤
          ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
            (μ ^ 2 * α ^ 2 * ‖consensusProj (seq m).x‖ ^ 2 +
              α ^ 2 * ‖consensusProj (seq m).s‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩)
          (fun m _ _ ↦ by positivity)
      have hx_sum := sum_tvWindowMax_pair_le
        (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) hγ hk
      have hs_sum := sum_tvWindowMax_pair_le
        (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) hγ hk
      dsimp only [tvWindowMaxX, tvWindowMaxS]
      calc ∑ m ∈ Finset.Icc (r - γ) t,
            (μ ^ 2 * α ^ 2 * ‖consensusProj (seq m).x‖ ^ 2 + α ^ 2 * ‖consensusProj (seq m).s‖ ^ 2)
          ≤ μ ^ 2 * α ^ 2 * ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
              ‖consensusProj (seq m).x‖ ^ 2 +
            α ^ 2 * ∑ m ∈ Finset.Icc (k + 1 - γ) (k + γ),
              ‖consensusProj (seq m).s‖ ^ 2 :=
            hsub.trans_eq (by simp [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum])
        _ ≤ μ ^ 2 * α ^ 2 * ((γ : ℝ) * (tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ)) +
            α ^ 2 * ((γ : ℝ) * (tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) k γ +
              tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) (k + γ) γ)) := by
            gcongr
        _ = (γ : ℝ) * (μ ^ 2 * α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              μ ^ 2 * α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ +
              α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) k γ +
              α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) (k + γ) γ) := by
            ring
        _ ≤ 2 * (γ : ℝ) * (μ ^ 2 * α ^ 2 * tvWindowMax
              (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
              μ ^ 2 * α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ +
              α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) k γ +
              α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) (k + γ) γ) := by
            have hnn : 0 ≤ (γ : ℝ) * (μ ^ 2 * α ^ 2 * tvWindowMax
                (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) k γ +
                μ ^ 2 * α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).x‖ ^ 2) (k + γ) γ +
                α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) k γ +
                α ^ 2 * tvWindowMax (fun m ↦ ‖consensusProj (seq m).s‖ ^ 2) (k + γ) γ) := by
              have h2 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).x‖) k γ
              have h3 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).x‖) (k + γ) γ
              have h4 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).s‖) k γ
              have h5 := tvWindowMax_nonneg (fun m ↦ sq_nonneg ‖consensusProj (seq m).s‖) (k + γ) γ
              positivity
            linarith
    calc θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2
        ≤ ((1 + σγ) / 2) * θ (r - γ) ^ 2 * ‖consensusProj (seq (r - γ)).z‖ ^ 2 +
            (4 * (γ : ℝ) / (1 - σγ)) * ∑ m ∈ Finset.Icc (r - γ) t,
              (μ ^ 2 * α ^ 2 * ‖consensusProj (seq m).x‖ ^ 2 +
                α ^ 2 * ‖consensusProj (seq m).s‖ ^ 2) := hb
      _ ≤ ((1 + σγ) / 2) * tvWindowMaxZ seq θ k γ +
            (4 * (γ : ℝ) / (1 - σγ)) *
              (2 * (γ : ℝ) * (μ ^ 2 * α ^ 2 * tvWindowMaxX seq k γ +
                μ ^ 2 * α ^ 2 * tvWindowMaxX seq (k + γ) γ +
                α ^ 2 * tvWindowMaxS seq k γ + α ^ 2 * tvWindowMaxS seq (k + γ) γ)) := by
          rw [mul_assoc ((1 + σγ) / 2)]
          gcongr
      _ = ((1 + σγ) / 2) * tvWindowMaxZ seq θ k γ +
            (8 * (γ : ℝ) ^ 2 / (1 - σγ)) *
              (μ ^ 2 * α ^ 2 * tvWindowMaxX seq k γ + μ ^ 2 * α ^ 2 * tvWindowMaxX seq (k + γ) γ +
                α ^ 2 * tvWindowMaxS seq k γ + α ^ 2 * tvWindowMaxS seq (k + γ) γ) := by
          ring
  exact tvAccGT_weights_combine rfl rfl rfl rfl (Nat.one_le_cast.mpr hγ) hσ₀ hσ₁ hL hτ
    hf.nonneg_mu hμL hα₀ hα₁
    (tvWindowMaxS_nonneg seq k γ) (tvWindowMaxS_nonneg seq (k + γ) γ)
    (tvWindowMaxZ_nonneg seq θ k γ) (tvWindowMaxZ_nonneg seq θ (k + γ) γ)
    (tvWindowMaxX_nonneg seq k γ) (tvWindowMaxX_nonneg seq (k + γ) γ)
    (add_nonneg hp1 hp2) hMs hMx hMz

private lemma sum_Ico_mul_gamma_eq_range (G : ℕ → ℝ) (t γ : ℕ) :
    ∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s =
      ∑ s ∈ Finset.range (t * γ), G s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive G (Nat.zero_le (t * γ)) (Nat.le_add_right (t * γ) γ)

private lemma sum_blocks_tvRho_le {γ : ℕ} (hγ : 1 ≤ γ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {F : ℕ → ℝ} (hF : ∀ s, 0 ≤ F s) (t : ℕ) :
    ∑ j ∈ Finset.range t, ρ ^ ((t - 1 - j) * γ) *
        ((∑ s ∈ Finset.Icc (j * γ) ((j + 1) * γ - 1), F s) +
          (∑ s ∈ Finset.Icc ((j + 1) * γ) ((j + 2) * γ - 1), F s)) ≤
      2 * ∑ s ∈ Finset.range ((t + 1) * γ),
        ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * F s := by
  let G : ℕ → ℝ := fun s ↦ ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * F s
  have hG : ∀ s, 0 ≤ G s := fun s ↦ mul_nonneg (Real.rpow_nonneg hρ₀.le _) (hF s)
  have hexp : ∀ j ∈ Finset.range t, ∀ s, j * γ ≤ s →
      ρ ^ ((t - 1 - j) * γ) * F s ≤ G s := by
    intro j hj s hjs
    have hjt : j < t := Finset.mem_range.mp hj
    have h1t : 1 ≤ t := by omega
    have hj_le : j ≤ t - 1 := by omega
    have hpow : ρ ^ ((t - 1 - j) * γ) =
        ρ ^ (((t : ℝ) - 1 - (j : ℝ)) * (γ : ℝ)) := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub hj_le, Nat.cast_sub h1t, Nat.cast_one]
    have hle : ((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ) ≤
        ((t : ℝ) - 1 - (j : ℝ)) * (γ : ℝ) := by
      have hjs' : (j : ℝ) * (γ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
      linarith
    have hrpow : ρ ^ ((t - 1 - j) * γ) ≤ ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) := by
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ₁ hle
    exact mul_le_mul_of_nonneg_right hrpow (hF s)
  have hterm : ∀ j ∈ Finset.range t,
      ρ ^ ((t - 1 - j) * γ) *
        ((∑ s ∈ Finset.Icc (j * γ) ((j + 1) * γ - 1), F s) +
          (∑ s ∈ Finset.Icc ((j + 1) * γ) ((j + 2) * γ - 1), F s)) ≤
      (∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s) +
        (∑ s ∈ Finset.Ico ((j + 1) * γ) ((j + 2) * γ), G s) := by
    intro j hj
    have h1 : (j + 1) * γ - 1 + 1 = (j + 1) * γ := by
      have : 1 ≤ (j + 1) * γ := Nat.mul_pos (Nat.succ_pos j) hγ
      omega
    have h2 : (j + 2) * γ - 1 + 1 = (j + 2) * γ := by
      have : 1 ≤ (j + 2) * γ := Nat.mul_pos (Nat.succ_pos (j + 1)) hγ
      omega
    rw [mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.Ico_succ_right_eq_Icc (j * γ) ((j + 1) * γ - 1),
      ← Finset.Ico_succ_right_eq_Icc ((j + 1) * γ) ((j + 2) * γ - 1)]
    simp only [Order.succ_eq_add_one, h1, h2]
    refine add_le_add
      (Finset.sum_le_sum fun s hs ↦ hexp j hj s (Finset.mem_Ico.mp hs).1)
      (Finset.sum_le_sum fun s hs ↦ hexp j hj s (by
        have := (Finset.mem_Ico.mp hs).1
        nlinarith))
  have hs1 : ∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s ≤
      ∑ s ∈ Finset.range ((t + 1) * γ), G s := by
    rw [sum_Ico_mul_gamma_eq_range G t γ]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hs
        nlinarith))
      (fun s _ _ ↦ hG s)
  have hs2 : ∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico ((j + 1) * γ) ((j + 2) * γ), G s ≤
      ∑ s ∈ Finset.range ((t + 1) * γ), G s := by
    have hshift : ∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico ((j + 1) * γ) ((j + 2) * γ), G s ≤
        ∑ j ∈ Finset.range (t + 1), ∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s := by
      rw [Finset.sum_range_succ']
      have h0 : 0 ≤ ∑ s ∈ Finset.Ico (0 * γ) ((0 + 1) * γ), G s :=
        Finset.sum_nonneg fun s _ ↦ hG s
      linarith
    rw [sum_Ico_mul_gamma_eq_range G (t + 1) γ] at hshift
    exact hshift
  calc ∑ j ∈ Finset.range t, ρ ^ ((t - 1 - j) * γ) *
        ((∑ s ∈ Finset.Icc (j * γ) ((j + 1) * γ - 1), F s) +
          (∑ s ∈ Finset.Icc ((j + 1) * γ) ((j + 2) * γ - 1), F s))
      ≤ ∑ j ∈ Finset.range t,
          ((∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s) +
            (∑ s ∈ Finset.Ico ((j + 1) * γ) ((j + 2) * γ), G s)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico (j * γ) ((j + 1) * γ), G s) +
          (∑ j ∈ Finset.range t, ∑ s ∈ Finset.Ico ((j + 1) * γ) ((j + 2) * γ), G s) :=
        Finset.sum_add_distrib
    _ ≤ (∑ s ∈ Finset.range ((t + 1) * γ), G s) +
          (∑ s ∈ Finset.range ((t + 1) * γ), G s) := add_le_add hs1 hs2
    _ = 2 * ∑ s ∈ Finset.range ((t + 1) * γ),
          ρ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * F s := by
        dsimp only [G]; ring

/-- Block-wise geometric contraction bound for the windowed consensus maxima `M_y^{(t+1)γ, γ}`
and `M_x^{(t+1)γ, γ}` for all `t : ℕ` under `IsTimeVaryingConsensusTriple`. -/
theorem tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingConsensusTriple W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ_pos : ∀ k, 0 < θ k) (hθ_anti : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    let C₄ := (1 - σγ) / (38 * L ^ 2 * (γ : ℝ) * (1 + 1 / τ))
    max (tvWindowMaxY seq ((t + 1) * γ) γ) (tvWindowMaxX seq ((t + 1) * γ) γ) ≤
      C₃ * tvRho γ σγ ^ (t * γ) +
        C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
          tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
            θ s ^ 2 * tvPhi f g L τ θ seq s := by
  intro seq C₃ C₄
  have hγ := hW.seq₁.one_le
  have hσ₀ := hW.seq₁.nonneg_sigma
  have hσ₁ := hW.seq₁.sigma_lt_one
  have h1σ : 0 < 1 - σγ := sub_pos.mpr hσ₁
  have hL : 0 < L := hf.pos_L
  have hρ_pos : 0 < tvRho γ σγ := tvRho_pos hσ₀
  have hρ_le : tvRho γ σγ ≤ 1 := tvRho_le_one hσ₀ hσ₁
  by_cases hdeg : IsEmpty ι ∨ Subsingleton E
  · have hMy : tvWindowMaxY seq ((t + 1) * γ) γ = 0 := by
      refine le_antisymm (tvWindowMax_le le_rfl fun r _ ↦ ?_) (tvWindowMaxY_nonneg seq _ γ)
      rcases hdeg with hE | hE
      · have hzero : consensusProj (seq r).y = 0 := by
          ext i; exact (IsEmpty.false i).elim
        rw [hzero, norm_zero, sq, mul_zero]
      · have hzero : consensusProj (seq r).y = 0 := by
          ext i; exact Subsingleton.elim _ _
        rw [hzero, norm_zero, sq, mul_zero]
    have hMx : tvWindowMaxX seq ((t + 1) * γ) γ = 0 := by
      refine le_antisymm (tvWindowMax_le le_rfl fun r _ ↦ ?_) (tvWindowMaxX_nonneg seq _ γ)
      rcases hdeg with hE | hE
      · have hzero : consensusProj (seq r).x = 0 := by
          ext i; exact (IsEmpty.false i).elim
        rw [hzero, norm_zero, sq, mul_zero]
      · have hzero : consensusProj (seq r).x = 0 := by
          ext i; exact Subsingleton.elim _ _
        rw [hzero, norm_zero, sq, mul_zero]
    rw [hMy, hMx, max_self]
    have hC3_nn : 0 ≤ C₃ := by
      have h1 := tvWindowMaxS_nonneg seq γ γ
      have h2 := tvWindowMaxZ_nonneg seq θ γ γ
      have h3 := tvWindowMaxX_nonneg seq γ γ
      positivity
    have hC4_nn : 0 ≤ C₄ := by positivity
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range ((t + 1) * γ),
        tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
          θ s ^ 2 * tvPhi f g L τ θ seq s :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (sq_nonneg _))
          (tvPhi_nonneg hf hτ θ seq s)
    exact add_nonneg (mul_nonneg hC3_nn (pow_nonneg hρ_pos.le _)) (mul_nonneg hC4_nn hsum_nn)
  · push Not at hdeg
    have : Nonempty ι := hdeg.1
    have : Nontrivial E := hdeg.2
    have hμL : μ ≤ L := hf.mu_le_L
    set c₁ := (1 - σγ) ^ 2 / (81 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ))
    set c₂ := 884 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2
    set c₃ : ℝ := 4
    let U : ℕ → ℝ := fun m ↦
      c₁ * tvWindowMaxS seq m γ + c₂ * tvWindowMaxZ seq θ m γ + c₃ * tvWindowMaxX seq m γ
    set rρ := 1 - (1 - σγ) / 5
    have hrρ_nn : 0 ≤ rρ := by dsimp only [rρ]; linarith [hσ₀]
    have hrρ_eq : tvRho γ σγ ^ γ = rρ := tvRho_pow_gamma hγ hσ₀
    have hU_ind : ∀ n : ℕ, U ((n + 1) * γ) ≤
        rρ ^ n * U γ + (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
          ∑ j ∈ Finset.range n, rρ ^ (n - 1 - j) *
            (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
              tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := tvAccGT_block_lyapunov_step hf hμL hW hτ hα₀ hα₁
          hθ_pos hθ_anti hθ_le hθ_ratio x₀ (by nlinarith : γ ≤ (n + 1) * γ)
        dsimp only at hstep
        have hsub1 : (n + 1) * γ - γ = n * γ := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
        have hadd1 : (n + 1) * γ + γ = (n + 1 + 1) * γ := by ring
        rw [hsub1, hadd1] at hstep
        have hmul := mul_le_mul_of_nonneg_left ih hrρ_nn
        have hsum_split : ∑ j ∈ Finset.range (n + 1), rρ ^ (n + 1 - 1 - j) *
            (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
              tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) =
            rρ * (∑ j ∈ Finset.range n, rρ ^ (n - 1 - j) *
              (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
                tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ)) +
              (tvWindowPhiSum seq θ f g L τ (n * γ) γ +
                tvWindowPhiSum seq θ f g L τ ((n + 1) * γ) γ) := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          have hexp : n - j = (n - 1 - j) + 1 := by omega
          rw [hexp, pow_succ']
          ring
        rw [hsum_split]
        calc U ((n + 1 + 1) * γ)
            ≤ rρ * U ((n + 1) * γ) + (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
                (tvWindowPhiSum seq θ f g L τ (n * γ) γ +
                  tvWindowPhiSum seq θ f g L τ ((n + 1) * γ) γ) := hstep
          _ ≤ rρ * (rρ ^ n * U γ + (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
                ∑ j ∈ Finset.range n, rρ ^ (n - 1 - j) *
                  (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
                    tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ)) +
                (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
                  (tvWindowPhiSum seq θ f g L τ (n * γ) γ +
                    tvWindowPhiSum seq θ f g L τ ((n + 1) * γ) γ) := by
              gcongr
          _ = rρ ^ (n + 1) * U γ + (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
                (rρ * ∑ j ∈ Finset.range n, rρ ^ (n - 1 - j) *
                  (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
                    tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) +
                  (tvWindowPhiSum seq θ f g L τ (n * γ) γ +
                    tvWindowPhiSum seq θ f g L τ ((n + 1) * γ) γ)) := by
              ring
    have hmax_le : 2 * max (tvWindowMaxY seq ((t + 1) * γ) γ) (tvWindowMaxX seq ((t + 1) * γ) γ) ≤
        U ((t + 1) * γ) := by
      have hMy : tvWindowMaxY seq ((t + 1) * γ) γ ≤
          2 * (tvWindowMaxZ seq θ ((t + 1) * γ) γ + tvWindowMaxX seq ((t + 1) * γ) γ) := by
        have hB_nn : 0 ≤ 2 * (tvWindowMaxZ seq θ ((t + 1) * γ) γ +
            tvWindowMaxX seq ((t + 1) * γ) γ) := by
          have h1 := tvWindowMaxZ_nonneg seq θ ((t + 1) * γ) γ
          have h2 := tvWindowMaxX_nonneg seq ((t + 1) * γ) γ
          positivity
        refine tvWindowMax_le hB_nn fun r hr ↦ ?_
        have hy := norm_consensusProj_tvAccGTSeq_y_le g W₁ W₂ W₃ μ α θ x₀ r
          (hθ_pos r).le (hθ_le r)
        have hsq : ‖consensusProj (seq r).y‖ ^ 2 ≤
            2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
          have h2 : (θ r * ‖consensusProj (seq r).z‖ + ‖consensusProj (seq r).x‖) ^ 2 ≤
              2 * (θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 + ‖consensusProj (seq r).x‖ ^ 2) := by
            nlinarith [sq_nonneg (θ r * ‖consensusProj (seq r).z‖ - ‖consensusProj (seq r).x‖)]
          exact (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans h2
        have hz_le : θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2 ≤
            tvWindowMaxZ seq θ ((t + 1) * γ) γ := by
          rw [tvWindowMaxZ_def]
          exact le_tvWindowMax (g := fun r ↦ θ r ^ 2 * ‖consensusProj (seq r).z‖ ^ 2) hγ hr
        have hx_le : ‖consensusProj (seq r).x‖ ^ 2 ≤
            tvWindowMaxX seq ((t + 1) * γ) γ := by
          rw [tvWindowMaxX_def]
          exact le_tvWindowMax (g := fun r ↦ ‖consensusProj (seq r).x‖ ^ 2) hγ hr
        linarith
      have hMs_nn := tvWindowMaxS_nonneg seq ((t + 1) * γ) γ
      have hMz_nn := tvWindowMaxZ_nonneg seq θ ((t + 1) * γ) γ
      have hMx_nn := tvWindowMaxX_nonneg seq ((t + 1) * γ) γ
      have h2_le_c2 : (4 : ℝ) ≤ c₂ := by
        have hγ1 : (1 : ℝ) ≤ γ := Nat.one_le_cast.mpr hγ
        have h1σ_sq : (1 - σγ) ^ 2 ≤ 1 := by nlinarith [h1σ.le]
        dsimp only [c₂]
        rw [le_div_iff₀ (sq_pos_of_pos h1σ)]
        nlinarith
      have hU_ge : 4 * (tvWindowMaxZ seq θ ((t + 1) * γ) γ + tvWindowMaxX seq ((t + 1) * γ) γ) ≤
          U ((t + 1) * γ) := by
        dsimp only [U, c₃]
        have h1 : 0 ≤ c₁ * tvWindowMaxS seq ((t + 1) * γ) γ := mul_nonneg (by positivity) hMs_nn
        have h2 : 4 * tvWindowMaxZ seq θ ((t + 1) * γ) γ ≤
            c₂ * tvWindowMaxZ seq θ ((t + 1) * γ) γ :=
          mul_le_mul_of_nonneg_right h2_le_c2 hMz_nn
        linarith
      rw [mul_max_of_nonneg _ _ zero_le_two, max_le_iff]
      constructor
      · linarith
      · linarith
    have hsum_blocks := sum_blocks_tvRho_le
      (F := fun s ↦ θ s ^ 2 * tvPhi f g L τ θ seq s) hγ hρ_pos hρ_le
      (fun s ↦ mul_nonneg (sq_nonneg (θ s)) (tvPhi_nonneg hf hτ θ seq s)) t
    have hrρ_pow : ∀ m : ℕ, rρ ^ m = tvRho γ σγ ^ (m * γ) := fun m ↦ by
      rw [← hrρ_eq, ← pow_mul, mul_comm]
    have hU_bound := hU_ind t
    simp only [hrρ_pow] at hU_bound
    have hsum_phi_nn : 0 ≤ ∑ s ∈ Finset.range ((t + 1) * γ),
        tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) * θ s ^ 2 * tvPhi f g L τ θ seq s :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (sq_nonneg _))
          (tvPhi_nonneg hf hτ θ seq s)
    have hC4_cmp : (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) ≤ C₄ := by
      have hnum : (40 / 1539 : ℝ) ≤ 1 / 38 := by norm_num
      have hpos : 0 ≤ (1 - σγ) / (L ^ 2 * (γ : ℝ) * (1 + 1 / τ)) := by positivity
      calc 40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))
          = (40 / 1539) * ((1 - σγ) / (L ^ 2 * (γ : ℝ) * (1 + 1 / τ))) := by
            dsimp only [c₁]
            field_simp [h1σ.ne', hL.ne', (by positivity : (γ : ℝ) ≠ 0),
              (by positivity : 1 + 1 / τ ≠ 0)]
            ring
        _ ≤ (1 / 38) * ((1 - σγ) / (L ^ 2 * (γ : ℝ) * (1 + 1 / τ))) :=
            mul_le_mul_of_nonneg_right hnum hpos
        _ = C₄ := by
            dsimp only [C₄]
            field_simp [hL.ne', (by positivity : (γ : ℝ) ≠ 0),
              (by positivity : 1 + 1 / τ ≠ 0)]
    have hU_le_2C3 : U γ / 2 = C₃ := by
      dsimp only [U, c₁, c₂, c₃, C₃]
      field_simp [h1σ.ne', hL.ne', (by positivity : (γ : ℝ) ≠ 0),
        (by positivity : 1 + 1 / τ ≠ 0)]
      ring
    have hsum_eq : ∑ j ∈ Finset.range t, tvRho γ σγ ^ ((t - 1 - j) * γ) *
        (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
          tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) ≤
        2 * ∑ s ∈ Finset.range ((t + 1) * γ),
          tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
            θ s ^ 2 * tvPhi f g L τ θ seq s := by
      have hrewrite : ∀ j : ℕ,
          tvWindowPhiSum seq θ f g L τ (j * γ) γ +
            tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ =
          (∑ s ∈ Finset.Icc (j * γ) ((j + 1) * γ - 1), θ s ^ 2 * tvPhi f g L τ θ seq s) +
            (∑ s ∈ Finset.Icc ((j + 1) * γ) ((j + 2) * γ - 1),
              θ s ^ 2 * tvPhi f g L τ θ seq s) := fun j ↦ by
        simp only [tvWindowPhiSum_apply]
        have h1 : j * γ + γ = (j + 1) * γ := by ring
        have h2 : (j + 1) * γ + γ = (j + 2) * γ := by ring
        rw [h1, h2]
      simp_rw [hrewrite]
      simpa only [mul_assoc] using hsum_blocks
    have hU_final : U ((t + 1) * γ) ≤ 2 * C₃ * tvRho γ σγ ^ (t * γ) +
        2 * C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
          tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
            θ s ^ 2 * tvPhi f g L τ θ seq s := by
      calc U ((t + 1) * γ)
          ≤ tvRho γ σγ ^ (t * γ) * U γ + (40 * c₁ * (γ : ℝ) / (19 * (1 - σγ))) *
              ∑ j ∈ Finset.range t, tvRho γ σγ ^ ((t - 1 - j) * γ) *
                (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
                  tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) := hU_bound
        _ ≤ tvRho γ σγ ^ (t * γ) * (2 * C₃) + C₄ *
              (2 * ∑ s ∈ Finset.range ((t + 1) * γ),
                tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
                  θ s ^ 2 * tvPhi f g L τ θ seq s) := by
            have h40_nn : 0 ≤ 40 * c₁ * (γ : ℝ) / (19 * (1 - σγ)) := by positivity
            have hC4_nn : 0 ≤ C₄ := by positivity
            have hsum_b_nn : 0 ≤ ∑ j ∈ Finset.range t, tvRho γ σγ ^ ((t - 1 - j) * γ) *
                (tvWindowPhiSum seq θ f g L τ (j * γ) γ +
                  tvWindowPhiSum seq θ f g L τ ((j + 1) * γ) γ) :=
              Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ_pos.le _)
                (add_nonneg
                  (Finset.sum_nonneg fun r _ ↦
                    mul_nonneg (sq_nonneg _) (tvPhi_nonneg hf hτ θ seq r))
                  (Finset.sum_nonneg fun r _ ↦
                    mul_nonneg (sq_nonneg _) (tvPhi_nonneg hf hτ θ seq r)))
            rw [← hU_le_2C3, mul_div_cancel₀ _ two_ne_zero]
            gcongr
        _ = 2 * C₃ * tvRho γ σγ ^ (t * γ) +
              2 * C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
                tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
                  θ s ^ 2 * tvPhi f g L τ θ seq s := by
            ring
    linarith

/-- Block-wise geometric contraction bound for the windowed consensus maxima `M_y^{(t+1)γ, γ}`
and `M_x^{(t+1)γ, γ}` under `IsTimeVaryingWeightTriple`. -/
theorem tvAccGT_block_consensus_geometric_bound
    {μ L : ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (hf : IsSmoothStrongConvexFamily μ L f g)
    {G₁ G₂ G₃ : ℕ → SimpleGraph ι} {W₁ W₂ W₃ : ℕ → Matrix ι ι ℝ} {γ : ℕ} {σγ : ℝ}
    (hW : IsTimeVaryingWeightTriple G₁ G₂ G₃ W₁ W₂ W₃ γ σγ)
    {τ α : ℝ} (hτ : 0 < τ) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (1 - σγ) ^ 3 / (3385 * L * (γ : ℝ) ^ 3 * Real.sqrt (1 + 1 / τ)))
    {θ : ℕ → ℝ} (hθ_pos : ∀ k, 0 < θ k) (hθ_anti : ∀ k, θ (k + 1) ≤ θ k)
    (hθ_le : ∀ k, θ k ≤ 1) (hθ_ratio : ∀ k, θ k ≤ (162 / 100) * θ (k + 1))
    (x₀ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    let seq := tvAccGTSeq g W₁ W₂ W₃ μ α θ x₀
    let C₃ := (1 - σγ) ^ 2 / (162 * L ^ 2 * (γ : ℝ) ^ 2 * (1 + 1 / τ)) * tvWindowMaxS seq γ γ +
      442 * (γ : ℝ) ^ 2 / (1 - σγ) ^ 2 * tvWindowMaxZ seq θ γ γ +
      2 * tvWindowMaxX seq γ γ
    let C₄ := (1 - σγ) / (38 * L ^ 2 * (γ : ℝ) * (1 + 1 / τ))
    max (tvWindowMaxY seq ((t + 1) * γ) γ) (tvWindowMaxX seq ((t + 1) * γ) γ) ≤
      C₃ * tvRho γ σγ ^ (t * γ) +
        C₄ * ∑ s ∈ Finset.range ((t + 1) * γ),
          tvRho γ σγ ^ (((t : ℝ) - 1) * (γ : ℝ) - (s : ℝ)) *
            θ s ^ 2 * tvPhi f g L τ θ seq s :=
  tvAccGT_block_consensus_geometric_bound_of_isTimeVaryingConsensusTriple
    hf hW.isTimeVaryingConsensusTriple hτ hα₀ hα₁ hθ_pos hθ_anti hθ_le hθ_ratio x₀ t

end BlockGeometric

end Papers.arxiv_2104_02596

end
