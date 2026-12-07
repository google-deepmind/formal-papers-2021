module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Derrick Wing Kwan
   Ng, Chau Yuen, Lu Gan, Lajos Hanzo, "Reconfigurable Intelligent Surface-Enhanced OFDM
   Communications via Delay Adjustable Metasurface", arXiv:2110.09291 (v1),
   https://arxiv.org/abs/2110.09291. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09291.SystemModel

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Complexity Strongest Tap Alignment (STA) Method

Formalization of Section V-A (`bare_jrnl_comsoc.tex` lines 208–241, equations `(19a)`–`(22)`
and Algorithm 2) of *Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay
Adjustable Metasurface* (`arXiv:2110.09291v1`).

## Main declarations

- `delayDomainEnergy`: total delay-domain CIR energy `∑_{i=0}^{N-1} |g̃_i|^2` in `(P6)` `(19a)`.
- `sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy`: Parseval equivalence
  `∑_n |d_n|^2 = N * delayDomainEnergy` (`N ≥ 1`), showing that omitting `p_n` in `(14a)` reduces
  `(P3-UB)` to `(P6)` up to the positive factor `N`.
- `unconstrainedStrongestTap`, `maxStrongestTap`, `feasibleTapScope`, `scopedStrongestTap`,
  `staMaxAlignedTap`, `staPhase`, `staReflection`, `staDelay`: the Strongest Tap Alignment
  (STA) construction `(20)`–`(22)` (`Algorithm 2`).
- `feasibleTapScope_nonempty_iff` and sufficient conditions for nonemptiness of `ℒ_k`.
- `reflectionFeasible_staReflection`, `delayFeasible_staDelay`: feasibility of `(φ^o, τ̄^o)` under
  `(9d)`–`(9f)`.
- `compositeCIR_sta_aligned_tap`, `delayDomainEnergy_sta_ge_aligned_sq`: coherent in-phase
  superposition of all selected strongest taps at `i₀ = l̃_max` and energy lower bound.
- `norm_sum_norm_le_unconstrained_sq`, `sum_norm_le_scoped_sq`: the true scalar inequality
  ("sum of maxima ≥ maximum of sum") in `bare_jrnl_comsoc.tex` line 223, together with the
  genuine-carrier counterexample `not_noDam_le_sta_energy` showing that the full delay-domain
  energy of the no-DAM baseline is not bounded above by STA in general.

## Source correspondence

- `bare_jrnl_comsoc.tex` Section V-A: equations `(19a)`–`(22)` and `Algorithm 2`.

## Formalization Notes

- `bare_jrnl_comsoc.tex` line 223 claims that the no-DAM strongest-sum-tap baseline serves as a
  lower bound of the STA method (`delayDomainEnergy noDAM ≤ delayDomainEnergy STA`) because
  "the sum of the maximum is greater than the maximum of the sum". While the scalar peak-sum
  inequality holds (`sum_norm_le_scoped_sq`), unaligned secondary multipath taps can add
  constructively under no-DAM and land on distinct taps under STA (`not_noDam_le_sta_energy`).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2110_09291

/-! ### Delay-Domain CIR Energy and Parseval Equivalence `(P6)` -/

section ParsevalEnergy

/-- Total delay-domain energy `∑_{i=0}^{N-1} |g̃_i|^2` of the superimposed composite CIR
(`bare_jrnl_comsoc.tex` eq. `(19a)`). -/
noncomputable def delayDomainEnergy {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : ℝ :=
  ∑ i : Fin N, ‖compositeCIR (N := N) L h φ τ i‖ ^ 2

theorem delayDomainEnergy_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    delayDomainEnergy (N := N) L h φ τ =
      ∑ i : Fin N, ‖compositeCIR (N := N) L h φ τ i‖ ^ 2 := by
  rfl

theorem delayDomainEnergy_nonneg {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    0 ≤ delayDomainEnergy (N := N) L h φ τ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Parseval equivalence between subcarrier CFR energy and delay-domain CIR energy
(`bare_jrnl_comsoc.tex` eqs. `(14a)` and `(19a)`): for `N ≥ 1`,
`∑ n, ‖d_n‖^2 = N * delayDomainEnergy L h φ τ`. -/
theorem sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy {K M N : ℕ} (hN : 1 ≤ N)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    ∑ n : Fin N, ‖subcarrierCFR (N := N) L h φ τ n‖ ^ 2 =
      (N : ℝ) * delayDomainEnergy (N := N) L h φ τ := by
  rw [subcarrierCFR_def, delayDomainEnergy_def]
  exact sum_norm_sq_dftMatrix_mulVec hN (compositeCIR (N := N) L h φ τ)

/-- Under equal transmit power allocation `p_n = P / N`, the `(P3-UB)` objective `(14a)` equals
`P * delayDomainEnergy` (`(19a)`). -/
theorem weighted_cfr_energy_equal_power {K M N : ℕ} (hN : 1 ≤ N) (P : ℝ)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    ∑ n : Fin N, ‖subcarrierCFR (N := N) L h φ τ n‖ ^ 2 * (P / (N : ℝ)) =
      P * delayDomainEnergy (N := N) L h φ τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Finset.sum_mul, sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy hN]
  field_simp [hNpos.ne']

end ParsevalEnergy

/-! ### Strongest Tap Alignment (STA) Construction `(20)`–`(22)` -/

section StrongestTapConstruction

/-- Unconstrained strongest tap index `l̂_{k,m} = argmax_{l ∈ Fin L_k} |h_{k,m}(l)|^2`
(`bare_jrnl_comsoc.tex` eq. `(20)`, indexed 0-based on `Fin L_k`). -/
noncomputable def unconstrainedStrongestTap {L_k : ℕ} (h_km : Fin L_k → ℂ) (hL : 0 < L_k) :
    Fin L_k :=
  Classical.choose <|
    Finset.exists_max_image Finset.univ (fun l : Fin L_k ↦ ‖h_km l‖ ^ 2)
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩

theorem unconstrainedStrongestTap_le_sq {L_k : ℕ} (h_km : Fin L_k → ℂ) (hL : 0 < L_k)
    (l : Fin L_k) :
    ‖h_km l‖ ^ 2 ≤ ‖h_km (unconstrainedStrongestTap h_km hL)‖ ^ 2 :=
  (Classical.choose_spec <|
    Finset.exists_max_image Finset.univ (fun j : Fin L_k ↦ ‖h_km j‖ ^ 2)
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩).2 l (Finset.mem_univ l)

theorem unconstrainedStrongestTap_le {L_k : ℕ} (h_km : Fin L_k → ℂ) (hL : 0 < L_k)
    (l : Fin L_k) :
    ‖h_km l‖ ≤ ‖h_km (unconstrainedStrongestTap h_km hL)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (unconstrainedStrongestTap_le_sq h_km hL l)

/-- Global maximum unconstrained strongest tap index `l̂_max = max_{k,m} l̂_{k,m}`
(`bare_jrnl_comsoc.tex` line 218). -/
noncomputable def maxStrongestTap {K M : ℕ} {L : Fin K → ℕ}
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) : ℕ :=
  Finset.univ.sup fun km : Fin K × Fin M ↦
    (unconstrainedStrongestTap (h km.1 km.2) (hL km.1) : ℕ)

theorem le_maxStrongestTap {K M : ℕ} {L : Fin K → ℕ}
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (k : Fin K) (m : Fin M) :
    (unconstrainedStrongestTap (h k m) (hL k) : ℕ) ≤ maxStrongestTap h hL :=
  Finset.le_sup (f := fun km : Fin K × Fin M ↦
    (unconstrainedStrongestTap (h km.1 km.2) (hL km.1) : ℕ)) (Finset.mem_univ (k, m))

theorem maxStrongestTap_le {K M : ℕ} {L : Fin K → ℕ}
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) {B : ℕ}
    (hB : ∀ k m, (unconstrainedStrongestTap (h k m) (hL k) : ℕ) ≤ B) :
    maxStrongestTap h hL ≤ B :=
  Finset.sup_le fun km _ ↦ hB km.1 km.2

/-- Feasible tap scope `ℒ_k = {l : Fin (L k) | l̂_max - τ̄'_k ≤ l ∧ l ≤ l̂_max}` for the `k`-th
RIS (`bare_jrnl_comsoc.tex` eq. `(21)`). -/
def feasibleTapScope {K : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) (lHatMax : ℕ)
    (k : Fin K) : Finset (Fin (L k)) :=
  Finset.univ.filter fun l : Fin (L k) ↦
    lHatMax - effectiveDelayBound τMax Ncp (L k) ≤ (l : ℕ) ∧ (l : ℕ) ≤ lHatMax

@[grind =]
theorem mem_feasibleTapScope {K : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) (lHatMax : ℕ)
    (k : Fin K) (l : Fin (L k)) :
    l ∈ feasibleTapScope τMax Ncp L lHatMax k ↔
      lHatMax - effectiveDelayBound τMax Ncp (L k) ≤ (l : ℕ) ∧ (l : ℕ) ≤ lHatMax := by
  simp [feasibleTapScope]

/-- Exact characterization of when `ℒ_k` is nonempty: `l̂_max - τ̄'_k < L_k`. -/
theorem feasibleTapScope_nonempty_iff {K : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) (lHatMax : ℕ)
    (k : Fin K) :
    (feasibleTapScope τMax Ncp L lHatMax k).Nonempty ↔
      lHatMax - effectiveDelayBound τMax Ncp (L k) < L k := by
  constructor
  · rintro ⟨l, hl⟩
    rw [mem_feasibleTapScope] at hl
    exact lt_of_le_of_lt hl.1 l.2
  · intro hlt
    refine ⟨⟨lHatMax - effectiveDelayBound τMax Ncp (L k), hlt⟩, ?_⟩
    rw [mem_feasibleTapScope]
    exact ⟨le_rfl, Nat.sub_le lHatMax _⟩

/-- Sufficient condition for `ℒ_k.Nonempty`: `0 < L_k` and `l̂_max ≤ L_k - 1 + τ̄'_k`. -/
theorem feasibleTapScope_nonempty_of_le_add {K : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (lHatMax : ℕ) (k : Fin K) (hLk : 0 < L k)
    (hl : lHatMax ≤ L k - 1 + effectiveDelayBound τMax Ncp (L k)) :
    (feasibleTapScope τMax Ncp L lHatMax k).Nonempty :=
  (feasibleTapScope_nonempty_iff τMax Ncp L lHatMax k).mpr (by omega)

/-- Sufficient condition for `ℒ_k.Nonempty`: `0 < L_k` and `l̂_max ≤ τ̄'_k`. -/
theorem feasibleTapScope_nonempty_of_le_effectiveDelayBound {K : ℕ} (τMax Ncp : ℕ)
    (L : Fin K → ℕ) (lHatMax : ℕ) (k : Fin K) (hLk : 0 < L k)
    (hl : lHatMax ≤ effectiveDelayBound τMax Ncp (L k)) :
    (feasibleTapScope τMax Ncp L lHatMax k).Nonempty :=
  feasibleTapScope_nonempty_of_le_add τMax Ncp L lHatMax k hLk (by omega)

/-- Sufficient CP and delay-range condition for `ℒ_k.Nonempty`: `0 < L_k`,
`L_k + l̂_max ≤ N_CP`, and `l̂_max ≤ τ̄_max`. -/
theorem feasibleTapScope_nonempty_of_cp_bound {K : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (lHatMax : ℕ) (k : Fin K) (hLk : 0 < L k)
    (hcp : L k + lHatMax ≤ Ncp) (hτ : lHatMax ≤ τMax) :
    (feasibleTapScope τMax Ncp L lHatMax k).Nonempty := by
  refine feasibleTapScope_nonempty_of_le_effectiveDelayBound τMax Ncp L lHatMax k hLk ?_
  rw [effectiveDelayBound_apply, le_min_iff]
  exact ⟨hτ, by omega⟩

/-- Scoped strongest tap `l̃_{k,m} = argmax_{l ∈ ℒ_k} |h_{k,m}(l)|^2`
(`bare_jrnl_comsoc.tex` eq. `(21)`). -/
noncomputable def scopedStrongestTap {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) (k : Fin K)
    (hScope : (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (m : Fin M) : Fin (L k) :=
  Classical.choose <|
    Finset.exists_max_image (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k)
      (fun l : Fin (L k) ↦ ‖h k m l‖ ^ 2) hScope

theorem scopedStrongestTap_mem {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) (k : Fin K)
    (hScope : (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (m : Fin M) :
    scopedStrongestTap τMax Ncp L h hL k hScope m ∈
      feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k :=
  (Classical.choose_spec <|
    Finset.exists_max_image (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k)
      (fun l : Fin (L k) ↦ ‖h k m l‖ ^ 2) hScope).1

theorem scopedStrongestTap_le_sq {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) (k : Fin K)
    (hScope : (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (m : Fin M) {l : Fin (L k)}
    (hl : l ∈ feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k) :
    ‖h k m l‖ ^ 2 ≤ ‖h k m (scopedStrongestTap τMax Ncp L h hL k hScope m)‖ ^ 2 :=
  (Classical.choose_spec <|
    Finset.exists_max_image (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k)
      (fun j : Fin (L k) ↦ ‖h k m j‖ ^ 2) hScope).2 l hl

theorem scopedStrongestTap_le {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) (k : Fin K)
    (hScope : (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (m : Fin M) {l : Fin (L k)}
    (hl : l ∈ feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k) :
    ‖h k m l‖ ≤ ‖h k m (scopedStrongestTap τMax Ncp L h hL k hScope m)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (scopedStrongestTap_le_sq τMax Ncp L h hL k hScope m hl)

/-- Maximum scoped strongest tap index `l̃_max = max_{k,m} l̃_{k,m}`
(`bare_jrnl_comsoc.tex` line 222). -/
noncomputable def staMaxAlignedTap {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) : ℕ :=
  Finset.univ.sup fun km : Fin K × Fin M ↦
    (scopedStrongestTap τMax Ncp L h hL km.1 (hScope km.1) km.2 : ℕ)

theorem le_staMaxAlignedTap {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (k : Fin K) (m : Fin M) :
    (scopedStrongestTap τMax Ncp L h hL k (hScope k) m : ℕ) ≤
      staMaxAlignedTap τMax Ncp L h hL hScope :=
  Finset.le_sup (f := fun km : Fin K × Fin M ↦
    (scopedStrongestTap τMax Ncp L h hL km.1 (hScope km.1) km.2 : ℕ)) (Finset.mem_univ (k, m))

theorem staMaxAlignedTap_le_maxStrongestTap {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) :
    staMaxAlignedTap τMax Ncp L h hL hScope ≤ maxStrongestTap h hL := by
  refine Finset.sup_le fun km _ ↦ ?_
  have hmem := scopedStrongestTap_mem τMax Ncp L h hL km.1 (hScope km.1) km.2
  rw [mem_feasibleTapScope] at hmem
  exact hmem.2

/-- Unit-modulus phase-canceling factor `e^{-j ∠ z}` (`star z / ‖z‖` for `z ≠ 0`, and `1`
when `z = 0` so constant modulus holds even on zero taps). -/
noncomputable def staPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

@[simp]
theorem staPhase_zero : staPhase 0 = 1 :=
  ite_eq_left_of_eq_true _ _ (eq_true rfl)

theorem staPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    staPhase z = star z / (‖z‖ : ℂ) :=
  ite_eq_right_of_eq_false _ _ (eq_false hz)

@[simp, grind =]
theorem norm_staPhase (z : ℂ) : ‖staPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [staPhase_of_ne_zero hz, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

theorem staPhase_mul_self (z : ℂ) : staPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [staPhase_of_ne_zero hz, div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul',
      sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- STA RIS reflection coefficient `φ^o_{k,m} = e^{-j ∠ h_{k,m}(l̃_{k,m})}`
(`bare_jrnl_comsoc.tex` eq. `(22)`). -/
noncomputable def staReflection {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (k : Fin K) (m : Fin M) : ℂ :=
  staPhase (h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m))

/-- STA DAM discrete delay `τ̄^o_{k,m} = l̃_max - l̃_{k,m}`
(`bare_jrnl_comsoc.tex` eq. `(22)`). -/
noncomputable def staDelay {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (k : Fin K) (m : Fin M) : ℕ :=
  staMaxAlignedTap τMax Ncp L h hL hScope -
    (scopedStrongestTap τMax Ncp L h hL k (hScope k) m : ℕ)

end StrongestTapConstruction

/-! ### Feasibility and Coherent Superposition Guarantees of STA -/

section StrongestTapGuarantees

/-- `staReflection` satisfies the unit-modulus constraint `(9d)` unconditionally. -/
theorem reflectionFeasible_staReflection {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) :
    ReflectionFeasible (staReflection τMax Ncp L h hL hScope) :=
  fun _ _ ↦ norm_staPhase _

/-- Every STA delay satisfies `0 ≤ τ̄^o_{k,m} ≤ τ̄'_k`. -/
theorem staDelay_le_effectiveDelayBound {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (k : Fin K) (m : Fin M) :
    staDelay τMax Ncp L h hL hScope k m ≤ effectiveDelayBound τMax Ncp (L k) := by
  have hmem := scopedStrongestTap_mem τMax Ncp L h hL k (hScope k) m
  rw [mem_feasibleTapScope] at hmem
  have hle := staMaxAlignedTap_le_maxStrongestTap τMax Ncp L h hL hScope
  rw [staDelay]
  omega

/-- `staDelay` satisfies the DAM delay and CP constraints `(9e)`–`(9f)` whenever `L_k ≤ N_CP`
and every `ℒ_k` is nonempty. -/
theorem delayFeasible_staDelay {K M : ℕ} (τMax Ncp : ℕ) {L : Fin K → ℕ}
    (hLcp : ∀ k, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) :
    DelayFeasible τMax Ncp L (staDelay τMax Ncp L h hL hScope) :=
  (delayFeasible_iff_le_effectiveDelayBound τMax Ncp hLcp _).mpr
    (staDelay_le_effectiveDelayBound τMax Ncp L h hL hScope)

/-- The aligned tap index `l̃_max` lies strictly below `N` whenever `1 ≤ N`, `N_CP ≤ N`,
and `L_k ≤ N_CP`. -/
theorem staMaxAlignedTap_lt_N {K M N : ℕ} (hN : 1 ≤ N) (τMax Ncp : ℕ) (hNcp : Ncp ≤ N)
    {L : Fin K → ℕ} (hLcp : ∀ k, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) :
    staMaxAlignedTap τMax Ncp L h hL hScope < N := by
  by_cases hKM : Nonempty (Fin K × Fin M)
  · rcases hKM with ⟨⟨k, m⟩⟩
    have h1 : (scopedStrongestTap τMax Ncp L h hL k (hScope k) m : ℕ) < L k :=
      (scopedStrongestTap τMax Ncp L h hL k (hScope k) m).2
    have h2 := (delayFeasible_staDelay τMax Ncp hLcp h hL hScope k m).2
    have h3 : (scopedStrongestTap τMax Ncp L h hL k (hScope k) m : ℕ) +
        staDelay τMax Ncp L h hL hScope k m = staMaxAlignedTap τMax Ncp L h hL hScope := by
      have hle := le_staMaxAlignedTap τMax Ncp L h hL hScope k m
      rw [staDelay]
      omega
    omega
  · have hemp : (Finset.univ : Finset (Fin K × Fin M)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hKM)
    rw [staMaxAlignedTap, hemp, Finset.sup_empty, bot_eq_zero]
    omega

/-- At tap `i₀ = l̃_max`, each element `(k, m)` contributes `|h_{k,m}(l̃_{k,m})|` in phase. -/
theorem compositeElementCIR_sta_aligned_tap {K M N : ℕ} (τMax Ncp : ℕ) (hNcp : Ncp ≤ N)
    {L : Fin K → ℕ} (hLcp : ∀ k, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (hlt : staMaxAlignedTap τMax Ncp L h hL hScope < N)
    (k : Fin K) (m : Fin M) :
    compositeElementCIR (N := N) L h
        (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) k m
        ⟨staMaxAlignedTap τMax Ncp L h hL hScope, hlt⟩ =
      (‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖ : ℂ) := by
  have hNpos : NeZero N := ⟨by omega⟩
  have hdel := (delayFeasible_staDelay τMax Ncp hLcp h hL hScope k m).2
  have hle := le_staMaxAlignedTap τMax Ncp L h hL hScope k m
  set lTilde := scopedStrongestTap τMax Ncp L h hL k (hScope k) m
  have hτ_le : staDelay τMax Ncp L h hL hScope k m ≤ staMaxAlignedTap τMax Ncp L h hL hScope := by
    rw [staDelay]
    omega
  have hτ_lt : staMaxAlignedTap τMax Ncp L h hL hScope <
      L k + staDelay τMax Ncp L h hL hScope k m := by
    have hlT : (lTilde : ℕ) < L k := lTilde.2
    rw [staDelay]
    omega
  rw [compositeElementCIR_apply,
    cyclicShiftMatrix_mulVec_of_zeroPad (hL k) (le_trans hdel hNcp)]
  simp only [hτ_le, hτ_lt, and_self, dite_true]
  have hidx : (⟨staMaxAlignedTap τMax Ncp L h hL hScope -
      staDelay τMax Ncp L h hL hScope k m, by omega⟩ : Fin (L k)) = lTilde := by
    ext
    dsimp [lTilde]
    rw [staDelay]
    omega
  rw [hidx, staReflection]
  exact staPhase_mul_self _

/-- At tap `i₀ = l̃_max`, the total composite CIR equals the coherent sum
`∑_{k,m} |h_{k,m}(l̃_{k,m})|`. -/
theorem compositeCIR_sta_aligned_tap {K M N : ℕ} (τMax Ncp : ℕ) (hNcp : Ncp ≤ N)
    {L : Fin K → ℕ} (hLcp : ∀ k, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (hlt : staMaxAlignedTap τMax Ncp L h hL hScope < N) :
    compositeCIR (N := N) L h
        (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope)
        ⟨staMaxAlignedTap τMax Ncp L h hL hScope, hlt⟩ =
      ∑ k : Fin K, ∑ m : Fin M,
        (‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖ : ℂ) := by
  rw [compositeCIR_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  exact compositeElementCIR_sta_aligned_tap τMax Ncp hNcp hLcp h hL hScope hlt k m

/-- Lower bound on the full `N`-tap delay-domain CIR energy under STA from the coherently
aligned tap `i₀ = l̃_max`:
`delayDomainEnergy L h φ^o τ̄^o ≥ (∑_{k,m} |h_{k,m}(l̃_{k,m})|)^2`. -/
theorem delayDomainEnergy_sta_ge_aligned_sq {K M N : ℕ} (hN : 1 ≤ N) (τMax Ncp : ℕ)
    (hNcp : Ncp ≤ N) {L : Fin K → ℕ} (hLcp : ∀ k, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty) :
    (∑ k : Fin K, ∑ m : Fin M,
      ‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖) ^ 2 ≤
      delayDomainEnergy (N := N) L h
        (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) := by
  have hlt := staMaxAlignedTap_lt_N hN τMax Ncp hNcp hLcp h hL hScope
  let i₀ : Fin N := ⟨staMaxAlignedTap τMax Ncp L h hL hScope, hlt⟩
  have hsingle : ‖compositeCIR (N := N) L h
      (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) i₀‖ ^ 2 ≤
      delayDomainEnergy (N := N) L h
        (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) := by
    rw [delayDomainEnergy_def]
    exact Finset.single_le_sum
      (f := fun i : Fin N ↦ ‖compositeCIR (N := N) L h
        (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hval := compositeCIR_sta_aligned_tap (N := N) τMax Ncp hNcp hLcp h hL hScope hlt
  have hnorm : ‖compositeCIR (N := N) L h
      (staReflection τMax Ncp L h hL hScope) (staDelay τMax Ncp L h hL hScope) i₀‖ =
      ∑ k : Fin K, ∑ m : Fin M,
        ‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖ := by
    rw [show i₀ = ⟨staMaxAlignedTap τMax Ncp L h hL hScope, hlt⟩ from rfl, hval]
    simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [hnorm] at hsingle
  exact hsingle

end StrongestTapGuarantees

/-! ### Comparison with No-DAM Baseline and Genuine-Carrier Counterexample -/

section BaselineComparison

/-- Scalar "sum of maxima ≥ maximum of sum" inequality (`bare_jrnl_comsoc.tex` line 223) for any
common tap `l : Fin N` and any tap family `lStar` dominating `zeroPad (h k m) l`. -/
theorem norm_sum_norm_le_sum_max_sq {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (l : Fin N) (lStar : (k : Fin K) → Fin M → Fin (L k))
    (hdom : ∀ k m, ‖zeroPad (h k m) l‖ ≤ ‖h k m (lStar k m)‖) :
    ‖∑ k : Fin K, ∑ m : Fin M, (‖zeroPad (h k m) l‖ : ℂ)‖ ^ 2 ≤
      (∑ k : Fin K, ∑ m : Fin M, ‖h k m (lStar k m)‖) ^ 2 := by
  have hnonneg1 : 0 ≤ ∑ k : Fin K, ∑ m : Fin M, ‖zeroPad (h k m) l‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle : ∑ k : Fin K, ∑ m : Fin M, ‖zeroPad (h k m) l‖ ≤
      ∑ k : Fin K, ∑ m : Fin M, ‖h k m (lStar k m)‖ :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ hdom k m
  simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hnonneg1]
  exact pow_le_pow_left₀ hnonneg1 hle 2

/-- Every common tap `l : Fin N` has summed amplitude squared bounded above by the squared sum
of unconstrained strongest tap amplitudes. -/
theorem norm_sum_norm_le_unconstrained_sq {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k) (l : Fin N) :
    ‖∑ k : Fin K, ∑ m : Fin M, (‖zeroPad (h k m) l‖ : ℂ)‖ ^ 2 ≤
      (∑ k : Fin K, ∑ m : Fin M, ‖h k m (unconstrainedStrongestTap (h k m) (hL k))‖) ^ 2 := by
  refine norm_sum_norm_le_sum_max_sq L h l (fun k m ↦ unconstrainedStrongestTap (h k m) (hL k)) ?_
  intro k m
  rw [zeroPad_apply]
  split_ifs with hl
  · exact unconstrainedStrongestTap_le (h k m) (hL k) ⟨l.1, hl⟩
  · simp [norm_nonneg]

/-- When a common tap index `l : ℕ` lies in `ℒ_k` for every `k`, its summed amplitude squared is
bounded above by the squared sum of scoped strongest tap amplitudes. -/
theorem sum_norm_le_scoped_sq {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hL : ∀ k, 0 < L k)
    (hScope : ∀ k, (feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty)
    (l : ℕ) (hl : ∀ k, ∃ hlk : l < L k,
      ⟨l, hlk⟩ ∈ feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k) :
    (∑ k : Fin K, ∑ m : Fin M, ‖h k m ⟨l, (hl k).1⟩‖) ^ 2 ≤
      (∑ k : Fin K, ∑ m : Fin M,
        ‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖) ^ 2 := by
  have hnonneg : 0 ≤ ∑ k : Fin K, ∑ m : Fin M, ‖h k m ⟨l, (hl k).1⟩‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle : ∑ k : Fin K, ∑ m : Fin M, ‖h k m ⟨l, (hl k).1⟩‖ ≤
      ∑ k : Fin K, ∑ m : Fin M,
        ‖h k m (scopedStrongestTap τMax Ncp L h hL k (hScope k) m)‖ :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦
      scopedStrongestTap_le τMax Ncp L h hL k (hScope k) m (hl k).2
  exact pow_le_pow_left₀ hnonneg hle 2

/-- Summed tap gain `|∑_{k,m} |h_{k,m}(l)||^2` at tap `l : Fin N` in the no-DAM baseline
(`bare_jrnl_comsoc.tex` line 223). -/
noncomputable def noDamTapGain {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (l : Fin N) : ℝ :=
  ‖∑ k : Fin K, ∑ m : Fin M, (‖zeroPad (h k m) l‖ : ℂ)‖ ^ 2

/-- Common tap index `l̃ = argmax_{l ∈ Fin N} |∑_{k,m} |h_{k,m}(l)||^2` for the no-DAM
baseline (`bare_jrnl_comsoc.tex` line 223). -/
noncomputable def noDamStrongestTap {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hN : 0 < N) : Fin N :=
  Classical.choose <|
    Finset.exists_max_image Finset.univ (noDamTapGain (N := N) L h) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

theorem noDamStrongestTap_le {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hN : 0 < N) (l : Fin N) :
    noDamTapGain (N := N) L h l ≤ noDamTapGain (N := N) L h (noDamStrongestTap L h hN) :=
  (Classical.choose_spec <|
    Finset.exists_max_image Finset.univ (noDamTapGain (N := N) L h)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩).2 l (Finset.mem_univ l)

/-- No-DAM reflection coefficients `φ^{noDAM}_{k,m} = e^{-j ∠ h_{k,m}(l̃)}`
(`bare_jrnl_comsoc.tex` line 223). -/
noncomputable def noDamReflection {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hN : 0 < N)
    (k : Fin K) (m : Fin M) : ℂ :=
  staPhase (zeroPad (h k m) (noDamStrongestTap (N := N) L h hN))

/-- No-DAM delay profile (`τ̄_{k,m} = 0` for all `k, m`). -/
@[expose] def noDamDelay {K M : ℕ} : Fin K → Fin M → ℕ :=
  fun _ _ ↦ 0

theorem noDamDelay_def {K M : ℕ} :
    (noDamDelay : Fin K → Fin M → ℕ) = fun _ _ ↦ 0 :=
  rfl

theorem reflectionFeasible_noDamReflection {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (hN : 0 < N) :
    ReflectionFeasible (noDamReflection (N := N) L h hN) :=
  fun _ _ ↦ norm_staPhase _

theorem delayFeasible_noDamDelay {K M : ℕ} (τMax Ncp : ℕ) {L : Fin K → ℕ}
    (hLcp : ∀ k, L k ≤ Ncp) :
    DelayFeasible τMax Ncp L (noDamDelay (K := K) (M := M)) :=
  fun k _ ↦ ⟨Nat.zero_le _, by simpa [noDamDelay] using hLcp k⟩

/-! #### Genuine-Carrier Counterexample to Line 223 Dominance Claim -/

/-- Channel lengths `L = [2, 2]` for a `K = 2, M = 1, N = 4, N_CP = 4, τ̄_max = 4` system. -/
@[expose] def counterL : Fin 2 → ℕ := ![2, 2]

theorem counterL_def : counterL = ![2, 2] := rfl

/-- Two-RIS single-element multipath CIRs `h_{0,0} = [10, 9]` and `h_{1,0} = [9, 10]`. -/
@[expose] def counterH : (k : Fin 2) → Fin 1 → Fin (counterL k) → ℂ
  | 0, 0 => ![(10 : ℂ), 9]
  | 1, 0 => ![(9 : ℂ), 10]

theorem counterH_zero : counterH 0 0 = ![(10 : ℂ), 9] := rfl

theorem counterH_one : counterH 1 0 = ![(9 : ℂ), 10] := rfl

theorem counterL_pos : ∀ k : Fin 2, 0 < counterL k := fun k ↦ by fin_cases k <;> decide

private theorem counterH_unconstrained_zero :
    unconstrainedStrongestTap (counterH 0 0) (counterL_pos 0) = ⟨0, counterL_pos 0⟩ := by
  have hle := unconstrainedStrongestTap_le_sq (counterH 0 0) (counterL_pos 0) ⟨0, counterL_pos 0⟩
  generalize hl : unconstrainedStrongestTap (counterH 0 0) (counterL_pos 0) = l at hle ⊢
  rcases l with ⟨v, hv⟩; have hv2 : v < 2 := hv; interval_cases v
  · rfl
  · exfalso
    change ‖(![(10 : ℂ), 9] : Fin 2 → ℂ) 0‖ ^ 2 ≤ ‖(![(10 : ℂ), 9] : Fin 2 → ℂ) 1‖ ^ 2 at hle
    norm_num at hle

private theorem counterH_unconstrained_one :
    unconstrainedStrongestTap (counterH 1 0) (counterL_pos 1) = ⟨1, by decide⟩ := by
  have hle := unconstrainedStrongestTap_le_sq (counterH 1 0) (counterL_pos 1) ⟨1, by decide⟩
  generalize hl : unconstrainedStrongestTap (counterH 1 0) (counterL_pos 1) = l at hle ⊢
  rcases l with ⟨v, hv⟩; have hv2 : v < 2 := hv; interval_cases v
  · exfalso
    change ‖(![(9 : ℂ), 10] : Fin 2 → ℂ) 1‖ ^ 2 ≤ ‖(![(9 : ℂ), 10] : Fin 2 → ℂ) 0‖ ^ 2 at hle
    norm_num at hle
  · rfl

private theorem counterH_maxStrongestTap : maxStrongestTap counterH counterL_pos = 1 := by
  refine le_antisymm (maxStrongestTap_le counterH counterL_pos fun k m ↦ ?_) ?_
  · fin_cases m; fin_cases k
    · dsimp; rw [counterH_unconstrained_zero]; decide
    · dsimp; rw [counterH_unconstrained_one]
  · have h := le_maxStrongestTap counterH counterL_pos 1 0
    rwa [counterH_unconstrained_one] at h

theorem counterH_scope :
    ∀ k : Fin 2,
      (feasibleTapScope 4 4 counterL (maxStrongestTap counterH counterL_pos) k).Nonempty := by
  intro k; rw [counterH_maxStrongestTap]
  refine feasibleTapScope_nonempty_of_le_effectiveDelayBound 4 4 counterL 1 k (counterL_pos k) ?_
  fin_cases k <;> decide

private theorem counterH_mem_scope (k : Fin 2) (l : Fin (counterL k)) :
    l ∈ feasibleTapScope 4 4 counterL (maxStrongestTap counterH counterL_pos) k := by
  rw [mem_feasibleTapScope, counterH_maxStrongestTap]; fin_cases k <;> fin_cases l <;> decide

private theorem counterH_scoped_zero :
    scopedStrongestTap 4 4 counterL counterH counterL_pos 0 (counterH_scope 0) 0 =
      ⟨0, counterL_pos 0⟩ := by
  have hle := scopedStrongestTap_le_sq 4 4 counterL counterH counterL_pos 0
    (counterH_scope 0) 0 (counterH_mem_scope 0 ⟨0, counterL_pos 0⟩)
  generalize hl :
    scopedStrongestTap 4 4 counterL counterH counterL_pos 0 (counterH_scope 0) 0 = l at hle ⊢
  rcases l with ⟨v, hv⟩; have hv2 : v < 2 := hv; interval_cases v
  · rfl
  · exfalso
    change ‖(![(10 : ℂ), 9] : Fin 2 → ℂ) 0‖ ^ 2 ≤ ‖(![(10 : ℂ), 9] : Fin 2 → ℂ) 1‖ ^ 2 at hle
    norm_num at hle

private theorem counterH_scoped_one :
    scopedStrongestTap 4 4 counterL counterH counterL_pos 1 (counterH_scope 1) 0 =
      ⟨1, by decide⟩ := by
  have hle := scopedStrongestTap_le_sq 4 4 counterL counterH counterL_pos 1
    (counterH_scope 1) 0 (counterH_mem_scope 1 ⟨1, by decide⟩)
  generalize hl :
    scopedStrongestTap 4 4 counterL counterH counterL_pos 1 (counterH_scope 1) 0 = l at hle ⊢
  rcases l with ⟨v, hv⟩; have hv2 : v < 2 := hv; interval_cases v
  · exfalso
    change ‖(![(9 : ℂ), 10] : Fin 2 → ℂ) 1‖ ^ 2 ≤ ‖(![(9 : ℂ), 10] : Fin 2 → ℂ) 0‖ ^ 2 at hle
    norm_num at hle
  · rfl

private theorem counterH_staMaxAlignedTap :
    staMaxAlignedTap 4 4 counterL counterH counterL_pos counterH_scope = 1 := by
  refine le_antisymm ?_ ?_
  · rw [staMaxAlignedTap]; refine Finset.sup_le fun ⟨k, m⟩ _ ↦ ?_
    fin_cases m; fin_cases k
    · dsimp; rw [counterH_scoped_zero]; decide
    · dsimp; rw [counterH_scoped_one]
  · have h := le_staMaxAlignedTap 4 4 counterL counterH counterL_pos counterH_scope 1 0
    rwa [counterH_scoped_one] at h

private theorem staPhase_of_pos_real {r : ℝ} (hr : 0 < r) : staPhase (r : ℂ) = 1 := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [staPhase_of_ne_zero hz, Complex.norm_real, Real.norm_of_nonneg hr.le, RCLike.star_def,
    Complex.conj_ofReal, div_self hz]

private theorem counterH_staReflection :
    staReflection 4 4 counterL counterH counterL_pos counterH_scope = fun _ _ ↦ 1 := by
  ext k m; fin_cases m; fin_cases k
  · dsimp [staReflection]; rw [counterH_scoped_zero]
    exact staPhase_of_pos_real (r := 10) (by norm_num)
  · dsimp [staReflection]; rw [counterH_scoped_one]
    exact staPhase_of_pos_real (r := 10) (by norm_num)

private theorem counterH_staDelay :
    staDelay 4 4 counterL counterH counterL_pos counterH_scope =
      fun k _ ↦ if k = 0 then 1 else 0 := by
  ext k m; fin_cases m; fin_cases k
  · dsimp [staDelay]; rw [counterH_staMaxAlignedTap, counterH_scoped_zero]; rfl
  · dsimp [staDelay]; rw [counterH_staMaxAlignedTap, counterH_scoped_one]; rfl

/-- Under STA on `counterH`, `τ̄^o = [1, 0]` aligns the strongest taps at tap `1` (`20`) while
splitting the secondary taps `9` onto taps `0` and `2`, giving `g̃^{STA} = [9, 20, 9, 0]` with
delay-domain energy `562`. -/
theorem counterH_sta_energy :
    delayDomainEnergy (N := 4) counterL counterH
      (staReflection 4 4 counterL counterH counterL_pos counterH_scope)
      (staDelay 4 4 counterL counterH counterL_pos counterH_scope) = 562 := by
  rw [delayDomainEnergy_def, counterH_staReflection, counterH_staDelay, Fin.sum_univ_four]
  have hcir : ∀ i : Fin 4,
      compositeCIR (N := 4) counterL counterH (fun _ _ ↦ 1)
          (fun k _ ↦ if k = 0 then 1 else 0) i = (![(9 : ℂ), 20, 9, 0] i) := by
    intro i; rw [compositeCIR_apply, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      compositeElementCIR_apply, one_mul, ↓reduceIte, one_ne_zero]
    rw [cyclicShiftMatrix_mulVec_of_zeroPad (counterL_pos 0) (by decide),
      cyclicShiftMatrix_mulVec_of_zeroPad (counterL_pos 1) (by decide)]
    fin_cases i <;> simp [counterL, counterH]; norm_num
  simp_rw [hcir]; norm_num

private theorem counterH_noDam_tap_zero_or_one :
    noDamStrongestTap (N := 4) counterL counterH (by decide) = 0 ∨
      noDamStrongestTap (N := 4) counterL counterH (by decide) = 1 := by
  have hle := noDamStrongestTap_le (N := 4) counterL counterH (by decide) 0
  generalize hl : noDamStrongestTap (N := 4) counterL counterH (by decide) = l at hle ⊢
  fin_cases l
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; simp [noDamTapGain, Fin.sum_univ_two, counterL, counterH] at hle; norm_num at hle
  · exfalso; simp [noDamTapGain, Fin.sum_univ_two, counterL, counterH] at hle; norm_num at hle

/-- Under the no-DAM strongest-sum-tap baseline on `counterH`, both taps add constructively in
`g̃^{noDAM} = [19, 19, 0, 0]`, giving delay-domain energy `722`. -/
theorem counterH_noDam_energy :
    delayDomainEnergy (N := 4) counterL counterH
      (noDamReflection (N := 4) counterL counterH (by decide)) noDamDelay = 722 := by
  have hrefl : noDamReflection (N := 4) counterL counterH (by decide) = fun _ _ ↦ 1 := by
    ext k m; rw [noDamReflection]
    rcases counterH_noDam_tap_zero_or_one with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
      fin_cases m <;> fin_cases k
    · exact staPhase_of_pos_real (r := 10) (by norm_num)
    · exact staPhase_of_pos_real (r := 9) (by norm_num)
    · exact staPhase_of_pos_real (r := 9) (by norm_num)
    · exact staPhase_of_pos_real (r := 10) (by norm_num)
  rw [delayDomainEnergy_def, hrefl, Fin.sum_univ_four]
  have hcir : ∀ i : Fin 4,
      compositeCIR (N := 4) counterL counterH (fun _ _ ↦ 1) noDamDelay i =
        (![(19 : ℂ), 19, 0, 0] i) := by
    intro i; rw [compositeCIR_apply, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      compositeElementCIR_apply, one_mul, noDamDelay]
    rw [cyclicShiftMatrix_mulVec_of_zeroPad (counterL_pos 0) (by decide),
      cyclicShiftMatrix_mulVec_of_zeroPad (counterL_pos 1) (by decide)]
    fin_cases i <;> simp [counterL, counterH] <;> norm_num
  simp_rw [hcir]; norm_num

/-- Counterexample refuting the general claim in `bare_jrnl_comsoc.tex` line 223 that the no-DAM
strongest-sum-tap baseline is always a lower bound of STA: here STA achieves delay-domain energy
`562 < 722` (and CFR energy `2248 < 2888`). -/
theorem not_noDam_le_sta_energy :
    delayDomainEnergy (N := 4) counterL counterH
        (staReflection 4 4 counterL counterH counterL_pos counterH_scope)
        (staDelay 4 4 counterL counterH counterL_pos counterH_scope) <
      delayDomainEnergy (N := 4) counterL counterH
        (noDamReflection (N := 4) counterL counterH (by decide)) noDamDelay := by
  rw [counterH_sta_energy, counterH_noDam_energy]; norm_num

theorem not_noDam_le_sta_cfr_energy :
    ∑ n : Fin 4, ‖subcarrierCFR (N := 4) counterL counterH
        (staReflection 4 4 counterL counterH counterL_pos counterH_scope)
        (staDelay 4 4 counterL counterH counterL_pos counterH_scope) n‖ ^ 2 <
      ∑ n : Fin 4, ‖subcarrierCFR (N := 4) counterL counterH
        (noDamReflection (N := 4) counterL counterH (by decide)) noDamDelay n‖ ^ 2 := by
  rw [sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy (by decide),
    sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy (by decide),
    counterH_sta_energy, counterH_noDam_energy]; norm_num

end BaselineComparison

end Papers.arxiv_2110_09291
