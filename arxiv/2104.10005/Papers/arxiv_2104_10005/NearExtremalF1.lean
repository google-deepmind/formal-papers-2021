module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.NearExtremalF1Uniform

import Mathlib.Tactic

/-!
# Near-Extremal `7 / 64` Analysis: Family `F₁(10⁻⁹)` Non-Uniform Case and Proposition 6.3

This module completes the formalization of Section 6.1 of `arXiv:2104.10005v4`
under standard Lean axioms, building on the uniform-case analysis in `NearExtremalF1Uniform` and
parameterized only by the three numerical lower bounds `D(0.34, 1.42)`, `D(0.43, 1.42)`, and
`Pr[X ≥ 1] ≥ 3 / 32`:

- **Non-uniform case (`20 δ < a₂ - a_{k₀ - 1}`)**:
  - `claim_f1_threequartercor`: `3 / 4 ≤ tailP1`.
  - `claim_f1_sum_a3_to_a6_lt`: `a₂ + a₃ + a₄ + a₅ < 1 + 2 δ`.
  - `claim_f1_exampletwo`: `7 ≤ k₀` (`a₇` is big).
  - `claim_f1_nothingtoosmall`: `7 / 100 ≤ a₃`.
  - `claim_f1_p2p3`: `3 / 64 ≤ tailP2 ∧ 3 / 64 ≤ tailP3`.
  - `claim_f1_lastingredient`: `a₃ - a_{k₀ - 1} ≤ 2 δ`.
  - `f1_nonuniform_endgame`: contradiction in both `a₂ ∉ (2 a_{k₀ - 1} - 8 δ, 2 a_{k₀ - 1} + 8 δ)`
    and `a₂ ∈ (2 a_{k₀ - 1} - 8 δ, 2 a_{k₀ - 1} + 8 δ)` (`k₀ ∈ {7..14}`).
- **Headline proposition**: `prop_firstpart_of_D` (Proposition 6.3).

## Source correspondence

- `editedarxivjune.tex`:
  - Section 6.1, Proposition 6.3 (lines 1104–1106): `prop_firstpart_of_D`.
  - Section 6.1, Claim 6.8 (lines 1228–1230): `claim_f1_threequartercor`.
  - Section 6.1, Claim 6.9 (lines 1251–1257): `claim_f1_sum_a3_to_a6_lt`.
  - Section 6.1, Claim 6.10 (lines 1260–1276): `claim_f1_exampletwo`.
  - Section 6.1, Claim 6.11 (lines 1297–1303): `claim_f1_nothingtoosmall`.
  - Section 6.1, Claim 6.12 (lines 1305–1320): `claim_f1_p2p3`.
  - Section 6.1, Claim 6.13 (lines 1322–1337): `claim_f1_lastingredient`.
  - Section 6.1, Non-uniform case endgame (lines 1339–1343): `f1_nonuniform_endgame`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Section 6.1: Non-Uniform Case (`20 δ < a₂ - a_{k₀ - 1}`) -/

/-- Claim 6.8 (Section 6.1): in the non-uniform case
`20 δ < a₂ - a_{k₀ - 1}`, we have `3 / 4 ≤ tailP1`. -/
theorem claim_f1_threequartercor {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hk6 :
      let h2 := hF1.two_le_length
      6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hnonunif :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      have hkn : k₀ ≤ n := bigCount_le_length a _
      20 * (1 / 2 - a ⟨1, by omega⟩) < a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩) :
    let h2 := hF1.two_le_length
    (3 / 4 : ℝ) ≤ tailP1 h2 a := by
  dsimp only at hk6 hnonunif ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, _, hτ0, hτ2δ, _, _, _⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  rw [tailP1_apply]
  have hne : (⟨0, by omega⟩ : Fin (n - 2)) ≠ ⟨k₀ - 3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ha2_big : τ ≤ a ⟨2, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨2, by omega⟩).mp (by dsimp; omega)
  have hak_big : τ ≤ a ⟨k₀ - 1, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨k₀ - 1, by omega⟩).mp (by dsimp; omega)
  refine cubeProb_abs_ge_of_obs_k2_two_indices hne (b := dropWeights 2 a) (δ := τ) hτ0 ?_ ?_ ?_
  · rw [dropWeights_apply, abs_of_pos (ha.pos _)]; exact ha2_big
  · rw [dropWeights_apply, abs_of_pos (ha.pos _)]
    simpa [show 2 + (k₀ - 3) = k₀ - 1 by omega] using hak_big
  · simp only [dropWeights_apply, abs_of_pos (ha.pos _)]
    have heq : (⟨2 + (k₀ - 3), by omega⟩ : Fin n) = ⟨k₀ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, abs_of_pos (by linarith)]
    linarith

/-- Non-uniform claim (Section 6.1): if `3 / 4 ≤ tailP1` and `Pr[|X| ≥ 1] < 7 / 32`, then
`a₂ + a₃ + a₄ + a₅ < 1 + 2 δ`. -/
theorem claim_f1_sum_a3_to_a6_lt {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk6 :
      let h2 := hF1.two_le_length
      6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hp1 :
      let h2 := hF1.two_le_length
      (3 / 4 : ℝ) ≤ tailP1 h2 a) :
    let h2 := hF1.two_le_length
    have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
    a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ + a ⟨5, by omega⟩ <
      1 + 2 * (1 / 2 - a ⟨1, by omega⟩) := by
  dsimp only at hk6 hp1 ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, _, _, _, h1_add_sub, _, _⟩
  have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
  by_contra hge
  push Not at hge
  have hpos_thr : 0 < 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by
    have : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hp3 : (1 / 16 : ℝ) ≤ tailP3 h2 a := by
    rw [tailP3_apply]
    have hkc := cubeProb_abs_ge_of_keyantichain (s := n - 2) (t := 4) (k := 4)
      (by omega) (by omega) (by omega) (b := dropWeights 2 a)
      (α := 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩) hpos_thr
      (fun i j hij ↦ by
        simp only [dropWeights_apply]
        exact ha.antitone (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hij) 2)))
      (fun i ↦ by rw [dropWeights_apply]; exact ha.pos _)
      (by
        rw [Fin.sum_univ_four]
        simp only [dropWeights_apply]
        change 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
          a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ + a ⟨5, by omega⟩
        linarith)
    have hval : Nat.sumLargestChoose 4 4 = 15 := by
      rw [Nat.sumLargestChoose_def]; decide
    rw [hval] at hkc
    linarith
  have hp2 : (1 / 16 : ℝ) ≤ tailP2 h2 a := hp3.trans (tailP3_le_tailP2 h2 ha.antitone)
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  linarith

/-- Claim 6.10 (Section 6.1): if `6 ≤ k₀`, `a₂ + a₃ + a₄ + a₅ < 1 + 2 δ`, and
the small-weight tail variance is `< δ / 1000`, then `a₆` is big (`7 ≤ k₀`). -/
theorem claim_f1_exampletwo {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hk6 :
      let h2 := hF1.two_le_length
      6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hsum6 :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ + a ⟨5, by omega⟩ <
        1 + 2 * (1 / 2 - a ⟨1, by omega⟩))
    (htail :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    let h2 := hF1.two_le_length
    7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) := by
  dsimp only at hk6 hsum6 htail ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, _, _, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
  have hkn : k₀ ≤ n := bigCount_le_length a _
  by_contra hk7
  have hk_eq : k₀ = 6 := by omega
  have htail6 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 < δ / 1000 := by
    simpa [hk_eq] using htail
  have hsplit : (1 : ℝ) = a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 +
      a ⟨3, by omega⟩ ^ 2 + a ⟨4, by omega⟩ ^ 2 + a ⟨5, by omega⟩ ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 := by
    have h := sum_sq_dropWeights 6 (by omega) a
    rw [ha.sum_sq, Fin.sum_univ_six, ← sum_sq_filter_ge_eq_drop (by omega)] at h
    simp only [takeWeights_apply] at h
    change ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 =
        1 - (a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 +
          a ⟨3, by omega⟩ ^ 2 + a ⟨4, by omega⟩ ^ 2 + a ⟨5, by omega⟩ ^ 2) at h
    linarith
  set A : ℝ := a ⟨2, by omega⟩ + a ⟨3, by omega⟩
  have ha0_lt : a ⟨0, by omega⟩ < 1 / 2 + δ := by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; dsimp [δ]; linarith
  have ha1_eq : a ⟨1, by omega⟩ = 1 / 2 - δ := by dsimp [δ]; linarith
  have ha2_le : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha3_le : a ⟨3, by omega⟩ ≤ a ⟨2, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha4_le : a ⟨4, by omega⟩ ≤ a ⟨3, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha5_le : a ⟨5, by omega⟩ ≤ a ⟨4, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha0_pos := ha.pos ⟨0, by omega⟩
  have ha2_pos := ha.pos ⟨2, by omega⟩
  have ha3_pos := ha.pos ⟨3, by omega⟩
  have ha4_pos := ha.pos ⟨4, by omega⟩
  have ha5_pos := ha.pos ⟨5, by omega⟩
  have hA_eq : A = a ⟨2, by omega⟩ + a ⟨3, by omega⟩ := rfl
  have h23_sq : a ⟨2, by omega⟩ ^ 2 + a ⟨3, by omega⟩ ^ 2 ≤ (1 / 2 - δ) * A := by
    nlinarith only [ha1_eq, ha2_le, ha3_le, ha2_pos, ha3_pos, hA_eq]
  have h45_sq : a ⟨4, by omega⟩ ^ 2 + a ⟨5, by omega⟩ ^ 2 ≤
      a ⟨4, by omega⟩ * (a ⟨4, by omega⟩ + a ⟨5, by omega⟩) := by
    nlinarith only [ha5_le, ha5_pos]
  have ha4_bound : a ⟨4, by omega⟩ ≤ (1 + 2 * δ) / 3 := by
    linarith only [hsum6, ha3_le, ha4_le, ha5_pos]
  have hA_bound : A ≤ 1 - 2 * δ := by linarith only [ha1_eq, ha2_le, ha3_le, hA_eq]
  have h45_lt : a ⟨4, by omega⟩ + a ⟨5, by omega⟩ < 1 + 2 * δ - A := by linarith only [hsum6, hA_eq]
  have hprod45 : a ⟨4, by omega⟩ * (a ⟨4, by omega⟩ + a ⟨5, by omega⟩) ≤
      ((1 + 2 * δ) / 3) * (1 + 2 * δ - A) := by
    nlinarith only [ha4_bound, h45_lt, ha4_pos, ha5_pos, hδ0]
  nlinarith only [hsplit, htail6, ha0_lt, ha0_pos, ha1_eq, h23_sq, h45_sq, hprod45, hA_bound,
    hδ0, hδ]

/-- Claim 6.11 (Section 6.1): if `7 ≤ k₀`, tail variance `< δ / 1000`, and
`Pr[|X| ≥ 1] < 7 / 32`, then `7 / 100 ≤ a₃`. -/
theorem claim_f1_nothingtoosmall {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk7 :
      let h2 := hF1.two_le_length
      7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (htail :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    let h2 := hF1.two_le_length
    have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
    (7 / 100 : ℝ) ≤ a ⟨3, by omega⟩ := by
  dsimp only at hk7 htail ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, _, _, _, _⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  by_contra hlt3
  push Not at hlt3
  have hk46 : 46 ≤ k₀ := by
    by_contra hklt
    have hk_le : k₀ - 3 ≤ 42 := by omega
    have hbig_sq := sum_sq_big_tail_bounds hF1 (by omega) hkn htail
    have hsplit : ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 =
        a ⟨2, by omega⟩ ^ 2 + ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2 := by
      have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin (k₀ - 2)))
        (fun j : Fin (k₀ - 2) ↦ a ⟨2 + j.1, by omega⟩ ^ 2)
        (Finset.mem_univ ⟨0, by omega⟩)).symm
      change ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 =
          a ⟨2, by omega⟩ ^ 2 +
            ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k₀ - 2)),
              a ⟨2 + j.1, by omega⟩ ^ 2 at h1
      rw [h1]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩)
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj ↦ ?_)
        (fun j _ ↦ by congr 1; congr 1; apply Fin.ext; dsimp; omega)
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    have ha2_le : a ⟨2, by omega⟩ ≤ 1 / 2 := by
      have h21 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
    have hrest_le : ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2 ≤
        ((k₀ - 3 : ℕ) : ℝ) * (7 / 100 : ℝ) ^ 2 := by
      calc
        ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2
            ≤ ∑ _ : Fin (k₀ - 3), (7 / 100 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj_le : a ⟨3 + j.1, by omega⟩ ≤ a ⟨3, by omega⟩ :=
                ha.antitone (Fin.mk_le_mk.mpr (by omega))
              have hj_pos := ha.pos ⟨3 + j.1, by omega⟩
              nlinarith only [hj_le, hj_pos, hlt3]
        _ = ((k₀ - 3 : ℕ) : ℝ) * (7 / 100 : ℝ) ^ 2 := by simp
    have hk_leR : ((k₀ - 3 : ℕ) : ℝ) ≤ 42 := by exact_mod_cast hk_le
    have ha2_pos := ha.pos ⟨2, by omega⟩
    nlinarith only [hbig_sq, hsplit, ha2_le, ha2_pos, hrest_le, hk_leR]
  have hp1 : (7 / 8 : ℝ) ≤ tailP1 h2 a := by
    have hkc := tailP1_ge_of_keyantichain_drop2 h2 ha 44 (by omega) hτ0 (by omega)
    rw [Nat.sumLargestChoose_one_left] at hkc
    have hbin := choose_half_div_two_pow_le 44
    have hsqrt : (1 / Real.sqrt (3 * (44 / 2 : ℕ) + 1) : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num), one_mul, one_mul,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  have hp2_nn : 0 ≤ tailP2 h2 a := by rw [tailP2_apply]; exact cubeProb_nonneg _
  have hp3_nn : 0 ≤ tailP3 h2 a := by rw [tailP3_apply]; exact cubeProb_nonneg _
  linarith

/-- Claim 6.12 (Section 6.1): if `7 ≤ k₀` and `7 / 100 ≤ a₃`, then
`3 / 64 ≤ tailP2` and `3 / 64 ≤ tailP3`. -/
theorem claim_f1_p2p3 {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hk7 :
      let h2 := hF1.two_le_length
      7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (ha3 :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      (7 / 100 : ℝ) ≤ a ⟨3, by omega⟩)
    (hD43 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      w ⟨0, by omega⟩ ≤ 43 / 100 →
      (3 / 100 : ℝ) < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω})
    (hOlesz : ∀ {m : ℕ} (_hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      (3 / 32 : ℝ) ≤ cubeProb {ω | 1 ≤ cubeRademacherSum w ω}) :
    let h2 := hF1.two_le_length
    (3 / 64 : ℝ) ≤ tailP2 h2 a ∧ (3 / 64 : ℝ) ≤ tailP3 h2 a := by
  dsimp only at hk7 ha3 ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, _, _, h1_add_sub, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
  have hp3 : (3 / 64 : ℝ) ≤ tailP3 h2 a := by
    by_cases ha2 : a ⟨2, by omega⟩ ≤ 3 / 10
    · have ha2_sq : a ⟨2, by omega⟩ ^ 2 ≤ (43 / 100 : ℝ) ^ 2 * (4999 / 10000 : ℝ) := by
        have ha2_pos := ha.pos ⟨2, by omega⟩
        nlinarith only [ha2, ha2_pos]
      rcases two_mul_D_lt_tailP3 hF1 (by omega) (by norm_num) ha2_sq hD43 with ⟨hp3_lt, _⟩
      linarith
    · push Not at ha2
      rcases isNormalizedWeights_rescale_drop (k := 4) (by omega) ha with ⟨hS_pos, hw_norm⟩
      set c := dropWeights 4 a
      set S := ∑ j : Fin (n - 4), c j ^ 2
      set w : Fin (n - 4) → ℝ := fun j ↦ c j / Real.sqrt S
      have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
      have hS_eq : S = 1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 -
          a ⟨2, by omega⟩ ^ 2 - a ⟨3, by omega⟩ ^ 2 := by
        have h := sum_sq_dropWeights 4 (by omega) a
        rw [ha.sum_sq, Fin.sum_univ_four] at h
        simp only [takeWeights_apply] at h
        change S = 1 - (a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 +
            a ⟨2, by omega⟩ ^ 2 + a ⟨3, by omega⟩ ^ 2) at h
        linarith
      have hS_gt : 1 / 2 - 2 * δ ^ 2 - a ⟨2, by omega⟩ ^ 2 - a ⟨3, by omega⟩ ^ 2 < S := by
        rw [hS_eq]
        have ha0_lt : a ⟨0, by omega⟩ < 1 / 2 + δ := by
          rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; dsimp [δ]; linarith
        have ha1_eq : a ⟨1, by omega⟩ = 1 / 2 - δ := by dsimp [δ]; linarith
        have ha0_pos := ha.pos ⟨0, by omega⟩
        nlinarith only [ha0_lt, ha1_eq, ha0_pos, hδ0]
      -- Show `1 + a₀ - a₁ ≤ a₂ + a₃ + √S` via concavity of the quadratic deficit.
      have hkey : 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
          a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + Real.sqrt S := by
        by_cases hle : 1 + 2 * δ ≤ a ⟨2, by omega⟩ + a ⟨3, by omega⟩
        · linarith
        · push Not at hle
          suffices hsq : (1 + 2 * δ - a ⟨2, by omega⟩ - a ⟨3, by omega⟩) ^ 2 ≤ S by
            have hle_rt : 1 + 2 * δ - a ⟨2, by omega⟩ - a ⟨3, by omega⟩ ≤ Real.sqrt S := by
              rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + 2 * δ - a ⟨2, by omega⟩ - a ⟨3, by omega⟩)]
              exact Real.sqrt_le_sqrt hsq
            linarith
          let g (x y : ℝ) : ℝ := (1 / 2 - 2 * δ ^ 2 - x ^ 2 - y ^ 2) - (1 + 2 * δ - x - y) ^ 2
          have hconc : ∀ (c b d u v t : ℝ), 0 ≤ c → u ≤ t → t ≤ v →
              0 ≤ -c * u ^ 2 + b * u + d → 0 ≤ -c * v ^ 2 + b * v + d →
              0 ≤ -c * t ^ 2 + b * t + d := by
            intro c' b' d' u v t hc hut htv hqu hqv
            rcases eq_or_lt_of_le (hut.trans htv) with huv | huv
            · subst huv; have : t = u := le_antisymm htv hut; subst this; exact hqu
            · have hid : (v - u) * (-c' * t ^ 2 + b' * t + d') =
                  (v - t) * (-c' * u ^ 2 + b' * u + d') + (t - u) * (-c' * v ^ 2 + b' * v + d') +
                    c' * (v - t) * (t - u) * (v - u) := by ring
              have hpos : 0 < v - u := by linarith
              have h1 : 0 ≤ (v - t) * (-c' * u ^ 2 + b' * u + d') :=
                mul_nonneg (by linarith) hqu
              have h2' : 0 ≤ (t - u) * (-c' * v ^ 2 + b' * v + d') :=
                mul_nonneg (by linarith) hqv
              have h3 : 0 ≤ c' * (v - t) * (t - u) * (v - u) := by positivity
              nlinarith only [hpos, hid, h1, h2', h3]
          set x : ℝ := a ⟨2, by omega⟩
          set y : ℝ := a ⟨3, by omega⟩
          have hx_le : x ≤ 1 / 2 - δ := by
            have h21 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ :=
              ha.antitone (Fin.mk_le_mk.mpr (by omega))
            dsimp [x, δ]; linarith
          have hy_le : y ≤ x := ha.antitone (Fin.mk_le_mk.mpr (by omega : (2 : ℕ) ≤ 3))
          have hg_x_07 : 0 ≤ g x (7 / 100) := by
            have hpoly : ∀ t : ℝ, g t (7 / 100) =
                -2 * t ^ 2 + (2 * (1 + 2 * δ) - 2 * (7 / 100)) * t +
                  (1 / 2 - 2 * δ ^ 2 - (7 / 100) ^ 2 - (1 + 2 * δ - 7 / 100) ^ 2) := fun t ↦ by
              dsimp [g]; ring
            rw [hpoly]
            refine hconc 2 _ _ (3 / 10) (1 / 2 - δ) x (by norm_num) ha2.le hx_le ?_ ?_
            · rw [← hpoly]; dsimp [g]; nlinarith only [hδ0, hδ]
            · rw [← hpoly]; dsimp [g]; nlinarith only [hδ0, hδ]
          have hg_x_x : 0 ≤ g x x := by
            have hpoly : ∀ t : ℝ, g t t =
                -6 * t ^ 2 + 4 * (1 + 2 * δ) * t +
                  (1 / 2 - 2 * δ ^ 2 - (1 + 2 * δ) ^ 2) := fun t ↦ by
              dsimp [g]; ring
            rw [hpoly]
            refine hconc 6 _ _ (3 / 10) (1 / 2 - δ) x (by norm_num) ha2.le hx_le ?_ ?_
            · rw [← hpoly]; dsimp [g]; nlinarith only [hδ0, hδ]
            · rw [← hpoly]; dsimp [g]; nlinarith only [hδ0, hδ]
          have hg_xy : 0 ≤ g x y := by
            have hpoly : ∀ t : ℝ, g x t =
                -2 * t ^ 2 + (2 * (1 + 2 * δ) - 2 * x) * t +
                  (1 / 2 - 2 * δ ^ 2 - x ^ 2 - (1 + 2 * δ - x) ^ 2) := fun t ↦ by
              dsimp [g]; ring
            rw [hpoly]
            refine hconc 2 _ _ (7 / 100) x y (by norm_num) ha3 hy_le ?_ ?_
            · rw [← hpoly]; exact hg_x_07
            · rw [← hpoly]; exact hg_x_x
          dsimp [g, x, y] at hg_xy
          linarith
      have holesz : (3 / 32 : ℝ) ≤ cubeProb {v : Fin (n - 4) → Bool |
          Real.sqrt S ≤ cubeRademacherSum c v} := by
        have h := hOlesz (by omega) w hw_norm
        have heq : {v : Fin (n - 4) → Bool | 1 ≤ cubeRademacherSum w v} =
            {v : Fin (n - 4) → Bool | Real.sqrt S ≤ cubeRademacherSum c v} := by
          ext v
          simp only [Set.mem_ofPred_eq]
          have hscale : cubeRademacherSum c v = Real.sqrt S * cubeRademacherSum w v := by
            simp only [cubeRademacherSum_apply, w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hsq_pos.ne']
          rw [hscale]
          exact ⟨fun hv ↦ by nlinarith only [hsq_pos, hv],
            fun hv ↦ by nlinarith only [hsq_pos, hv]⟩
        rwa [← heq]
      have holesz_neg : (3 / 32 : ℝ) ≤ cubeProb {v : Fin (n - 4) → Bool |
          cubeRademacherSum c v ≤ -Real.sqrt S} := by
        rw [cubeProb_le_neg_eq]; exact holesz
      let uPos : Fin 2 → Bool := fun _ ↦ false
      let uNeg : Fin 2 → Bool := fun _ ↦ true
      have hne : uPos ≠ uNeg := fun h ↦ by
        have := congrFun h ⟨0, by omega⟩; simp [uPos, uNeg] at this
      have hG_card : ({uPos, uNeg} : Finset (Fin 2 → Bool)).card = 2 := Finset.card_pair hne
      rw [tailP3_apply]
      have h := cubeProb_tail_drop2_prefix_ge (m := 2) (by omega) a
        (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩) {uPos, uNeg} (3 / 32) ?_
      · rw [hG_card] at h
        refine le_trans ?_ h
        norm_num
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · refine holesz.trans (cubeProb_mono fun v hv ↦ ?_)
          rw [Set.mem_ofPred_eq] at hv ⊢
          have hsum : cubeRademacherSum (takeWeights 2 (by omega) (dropWeights 2 a)) uPos =
              a ⟨2, by omega⟩ + a ⟨3, by omega⟩ := by
            rw [cubeRademacherSum_apply, Fin.sum_univ_two]
            simp only [takeWeights_apply, dropWeights_apply, uPos, boolSign_false, mul_one]
            rfl
          rw [hsum]
          exact le_trans (by linarith) (le_abs_self _)
        · refine holesz_neg.trans (cubeProb_mono fun v hv ↦ ?_)
          rw [Set.mem_ofPred_eq] at hv ⊢
          have hsum : cubeRademacherSum (takeWeights 2 (by omega) (dropWeights 2 a)) uNeg =
              -(a ⟨2, by omega⟩ + a ⟨3, by omega⟩) := by
            rw [cubeRademacherSum_apply, Fin.sum_univ_two]
            simp only [takeWeights_apply, dropWeights_apply, uNeg, boolSign_true]
            change a ⟨2, by omega⟩ * -1 + a ⟨3, by omega⟩ * -1 =
              -(a ⟨2, by omega⟩ + a ⟨3, by omega⟩)
            ring
          rw [hsum]
          exact le_trans (by linarith) (neg_le_abs _)
  exact ⟨hp3.trans (tailP3_le_tailP2 h2 ha.antitone), hp3⟩

/-- Claim 6.13 (Section 6.1): if `7 ≤ k₀`, `3 / 64 ≤ tailP2`,
`3 / 64 ≤ tailP3`, and `Pr[|X| ≥ 1] < 7 / 32`, then `a₃ - a_{k₀ - 1} ≤ 2 δ`. -/
theorem claim_f1_lastingredient {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk7 :
      let h2 := hF1.two_le_length
      7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hp2 :
      let h2 := hF1.two_le_length
      (3 / 64 : ℝ) ≤ tailP2 h2 a)
    (hp3 :
      let h2 := hF1.two_le_length
      (3 / 64 : ℝ) ≤ tailP3 h2 a) :
    let h2 := hF1.two_le_length
    let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
    have hkn : k₀ ≤ n := bigCount_le_length a _
    a ⟨3, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 2 * (1 / 2 - a ⟨1, by omega⟩) := by
  dsimp only at hk7 hp2 hp3 ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, _, hτ0, hτ2δ, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  by_contra hgt
  push Not at hgt
  -- Big weight lower bounds and antitone inequalities.
  have ha23 : a ⟨3, by omega⟩ ≤ a ⟨2, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha4k : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨4, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha3_big : τ ≤ a ⟨3, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨3, by omega⟩).mp (by dsimp; omega)
  have ha4_big : τ ≤ a ⟨4, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨4, by omega⟩).mp (by dsimp; omega)
  have ha5_big : τ ≤ a ⟨5, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨5, by omega⟩).mp (by dsimp; omega)
  have hak_big : τ ≤ a ⟨k₀ - 1, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨k₀ - 1, by omega⟩).mp (by dsimp; omega)
  have hp1 : (25 / 32 : ℝ) ≤ tailP1 h2 a := by
    rw [tailP1_apply]
    set b := dropWeights 2 a
    have hne02 : (⟨0, by omega⟩ : Fin (n - 2)) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hm1 := cubeProb_merge_two_coords b hne02 {x : ℝ | τ ≤ |x|}
    have hset : {ω : Fin (n - 2) → Bool | τ ≤ |cubeRademacherSum b ω|} =
        {ω : Fin (n - 2) → Bool | cubeRademacherSum b ω ∈ {x : ℝ | τ ≤ |x|}} := rfl
    rw [hset, hm1]
    set ι₁ := {i : Fin (n - 2) // i ≠ ⟨2, by omega⟩}
    let w1 (η : Bool) (i : ι₁) : ℝ :=
      if i.1 = ⟨0, by omega⟩ then b ⟨0, by omega⟩ + boolSign η * b ⟨2, by omega⟩ else b i.1
    -- Branch `η₁ = true` (`ε₃ ≠ ε₅`): apply `obs_k2` on `(a₃, a_{k₀ - 1})`.
    have hbranch_t : (3 / 4 : ℝ) ≤
        cubeProb {u : ι₁ → Bool | cubeRademacherSum (w1 true) u ∈ {x : ℝ | τ ≤ |x|}} := by
      let i₁ : ι₁ := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      let i₂ : ι₁ := ⟨⟨k₀ - 3, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hne12 : i₁ ≠ i₂ := by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [i₁, i₂] at this; omega
      have hw1 : w1 true i₁ = a ⟨3, by omega⟩ := by
        simp [w1, i₁, b, dropWeights_apply]
      have hw2 : w1 true i₂ = a ⟨k₀ - 1, by omega⟩ := by
        have hneq0 : i₂.1 ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [i₂] at this; omega
        simp only [w1, ite_eq_right_iff.mpr fun hc ↦ (hneq0 hc).elim, i₂, b, dropWeights_apply]
        congr 1; apply Fin.ext; dsimp; omega
      exact cubeProb_abs_ge_of_obs_k2_two_indices hne12 hτ0
        (by rw [hw1, abs_of_pos (ha.pos _)]; exact ha3_big)
        (by rw [hw2, abs_of_pos (ha.pos _)]; exact hak_big)
        (by rw [hw1, hw2, abs_of_pos (ha.pos _), abs_of_pos (ha.pos _), abs_of_pos (by linarith)]
            linarith)
    -- Branch `η₁ = false` (`ε₃ = ε₅`): merge `⟨0, _⟩` with `⟨3, _⟩`.
    let j0 : ι₁ := ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]⟩
    let j3 : ι₁ := ⟨⟨3, by omega⟩, by simp [Fin.ext_iff]⟩
    have hne03 : j0 ≠ j3 := by
      intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j0, j3] at this; omega
    have hm2 := cubeProb_merge_two_coords (w1 false) hne03 {x : ℝ | τ ≤ |x|}
    set ι₂ := {i : ι₁ // i ≠ j3}
    let w2 (η : Bool) (i : ι₂) : ℝ :=
      if i.1 = j0 then w1 false j0 + boolSign η * w1 false j3 else w1 false i.1
    let p0 : ι₂ := ⟨j0, hne03⟩
    let p1 : ι₂ := ⟨⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, by
      intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j3] at this; omega⟩
    let pk : ι₂ := ⟨⟨⟨k₀ - 3, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩, by
      intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j3] at this; omega⟩
    have hp01 : p0 ≠ p1 := by
      intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p0, p1, j0] at this; omega
    have hp0k : p0 ≠ pk := by
      intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p0, pk, j0] at this; omega
    have hp1k : p1 ≠ pk := by
      intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p1, pk] at this; omega
    have hw2_p1 : ∀ η, w2 η p1 = a ⟨3, by omega⟩ := fun η ↦ by
      have hne : p1.1 ≠ j0 := by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [p1, j0] at this; omega
      simp [w2, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, w1, p1, b, dropWeights_apply]
    have hw2_pk : ∀ η, w2 η pk = a ⟨k₀ - 1, by omega⟩ := fun η ↦ by
      have hne : pk.1 ≠ j0 := by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [pk, j0] at this; omega
      have hne' : pk.1.1 ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [pk] at this; omega
      simp only [w2, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim,
        w1, ite_eq_right_iff.mpr fun hc ↦ (hne' hc).elim, pk, b, dropWeights_apply]
      congr 1; apply Fin.ext; dsimp; omega
    have hw2_p0_f : w2 false p0 = a ⟨2, by omega⟩ + a ⟨4, by omega⟩ + a ⟨5, by omega⟩ := by
      simp only [w2, p0, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, boolSign_false, one_mul,
        w1, j0, j3, b, dropWeights_apply]
      have h30 : (⟨3, by omega⟩ : Fin (n - 2)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp only [ite_eq_right_iff.mpr fun hc ↦ (h30 hc).elim]
    have hbranch_ff : (7 / 8 : ℝ) ≤
        cubeProb {u : ι₂ → Bool | cubeRademacherSum (w2 false) u ∈ {x : ℝ | τ ≤ |x|}} := by
      have hc0_pos : 0 < w2 false p0 := by
        rw [hw2_p0_f]; linarith [ha.pos ⟨2, by omega⟩, ha.pos ⟨4, by omega⟩, ha.pos ⟨5, by omega⟩]
      refine cubeProb_abs_ge_of_obs_k3_three_indices hp01 hp0k hp1k hτ0 ?_ ?_ ?_ ?_
      · rw [hw2_pk, abs_of_pos (ha.pos _)]; exact hak_big
      · rw [hw2_p1, hw2_pk, abs_of_pos (ha.pos _), abs_of_pos (ha.pos _)]; linarith
      · rw [abs_of_pos hc0_pos, hw2_p0_f, hw2_p1, abs_of_pos (ha.pos _)]; linarith
      · rw [abs_of_pos hc0_pos, hw2_p0_f, hw2_p1, hw2_pk, abs_of_pos (ha.pos _),
          abs_of_pos (ha.pos _), abs_of_pos (by linarith)]
        linarith
    have hbranch_ft : (3 / 4 : ℝ) ≤
        cubeProb {u : ι₂ → Bool | cubeRademacherSum (w2 true) u ∈ {x : ℝ | τ ≤ |x|}} :=
      cubeProb_abs_ge_of_obs_k2_two_indices hp1k hτ0
        (by rw [hw2_p1, abs_of_pos (ha.pos _)]; exact ha3_big)
        (by rw [hw2_pk, abs_of_pos (ha.pos _)]; exact hak_big)
        (by rw [hw2_p1, hw2_pk, abs_of_pos (ha.pos _), abs_of_pos (ha.pos _),
              abs_of_pos (by linarith)]
            linarith)
    have hbranch_f : (13 / 16 : ℝ) ≤
        cubeProb {u : ι₁ → Bool | cubeRademacherSum (w1 false) u ∈ {x : ℝ | τ ≤ |x|}} := by
      rw [hm2]; dsimp only at hbranch_ff hbranch_ft ⊢; linarith
    dsimp only at hbranch_f hbranch_t ⊢
    linarith
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  linarith

/-- Non-uniform case endgame (Section 6.1): combining all structural claims yields a contradiction
with `Pr[|X| ≥ 1] < 7 / 32`. -/
theorem f1_nonuniform_endgame {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk7 :
      let h2 := hF1.two_le_length
      7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hnonunif :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      have hkn : k₀ ≤ n := bigCount_le_length a _
      20 * (1 / 2 - a ⟨1, by omega⟩) < a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩)
    (hsum6 :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ + a ⟨5, by omega⟩ <
        1 + 2 * (1 / 2 - a ⟨1, by omega⟩))
    (hp2 :
      let h2 := hF1.two_le_length
      (3 / 64 : ℝ) ≤ tailP2 h2 a)
    (hp3 :
      let h2 := hF1.two_le_length
      (3 / 64 : ℝ) ≤ tailP3 h2 a)
    (hlast :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      have hkn : k₀ ≤ n := bigCount_le_length a _
      a ⟨3, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 2 * (1 / 2 - a ⟨1, by omega⟩))
    (htail_lt :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    False := by
  dsimp only at hk7 hnonunif hsum6 hp2 hp3 hlast htail_lt
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  have ha3_big : τ ≤ a ⟨3, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨3, by omega⟩).mp (by dsimp; omega)
  have ha5_big : τ ≤ a ⟨5, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨5, by omega⟩).mp (by dsimp; omega)
  have hak_big : τ ≤ a ⟨k₀ - 1, by omega⟩ :=
    (lt_bigCount_iff ha.antitone τ ⟨k₀ - 1, by omega⟩).mp (by dsimp; omega)
  have ha4_ge : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨4, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha5_ge : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨5, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha4_le : a ⟨4, by omega⟩ ≤ a ⟨3, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha5_le : a ⟨5, by omega⟩ ≤ a ⟨3, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  by_cases hnear : a ⟨2, by omega⟩ ∈
      Set.Ioo (2 * a ⟨k₀ - 1, by omega⟩ - 8 * δ) (2 * a ⟨k₀ - 1, by omega⟩ + 8 * δ)
  · -- Subcase B: `a₂ ∈ (2 a_{k₀ - 1} - 8 δ, 2 a_{k₀ - 1} + 8 δ)`.
    rcases hnear with ⟨ha2_lo, ha2_hi⟩
    -- First show `k₀ ≤ 14` (`k ≤ 15`) via `obs_keyantichain`.
    have hk14 : k₀ ≤ 14 := by
      by_contra hgt14
      have hk15 : 15 ≤ k₀ := by omega
      have hp1 : (25 / 32 : ℝ) ≤ tailP1 h2 a := by
        have hkc := tailP1_ge_of_keyantichain_drop2 h2 ha 13 (by omega) hτ0 (by omega)
        have hval : Nat.sumLargestChoose 1 13 = 1716 := by
          rw [Nat.sumLargestChoose_one_left]; decide
        rw [hval] at hkc
        linarith
      linarith
    have hbig_sq := sum_sq_big_tail_bounds hF1 (by omega) hkn htail_lt
    have htiny := cor_f1_resttiny hkn hδ0 hδ htail_lt
    set x : ℝ := a ⟨k₀ - 1, by omega⟩
    have hx_pos : 0 < x := ha.pos _
    -- Squared-sum upper bound `(k₀ + 1) * x² + ...` gives explicit lower bound on `x`.
    have hsq_upper : ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 ≤
        (2 * x + 8 * δ) ^ 2 + ((k₀ - 3 : ℕ) : ℝ) * (x + 2 * δ) ^ 2 := by
      have hsplit : ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 =
          a ⟨2, by omega⟩ ^ 2 + ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2 := by
        have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin (k₀ - 2)))
          (fun j : Fin (k₀ - 2) ↦ a ⟨2 + j.1, by omega⟩ ^ 2)
          (Finset.mem_univ ⟨0, by omega⟩)).symm
        change ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 =
            a ⟨2, by omega⟩ ^ 2 +
              ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k₀ - 2)),
                a ⟨2 + j.1, by omega⟩ ^ 2 at h1
        rw [h1]
        congr 1
        symm
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩)
          (fun j _ ↦ Finset.mem_erase.mpr
            ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj ↦ ?_)
          (fun j _ ↦ by congr 1; congr 1; apply Fin.ext; dsimp; omega)
        have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [hsplit]
      have ha2_sq : a ⟨2, by omega⟩ ^ 2 ≤ (2 * x + 8 * δ) ^ 2 := by
        have ha2_pos := ha.pos ⟨2, by omega⟩
        nlinarith only [ha2_hi, ha2_pos, hx_pos, hδ0]
      have hrest : ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2 ≤
          ((k₀ - 3 : ℕ) : ℝ) * (x + 2 * δ) ^ 2 := by
        calc
          ∑ j : Fin (k₀ - 3), a ⟨3 + j.1, by omega⟩ ^ 2
              ≤ ∑ _ : Fin (k₀ - 3), (x + 2 * δ) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hj_le : a ⟨3 + j.1, by omega⟩ ≤ a ⟨3, by omega⟩ :=
                  ha.antitone (Fin.mk_le_mk.mpr (by omega))
                have hj_pos := ha.pos ⟨3 + j.1, by omega⟩
                nlinarith only [hj_le, hj_pos, hlast, hx_pos, hδ0]
          _ = ((k₀ - 3 : ℕ) : ℝ) * (x + 2 * δ) ^ 2 := by simp
      linarith
    -- Approximation error for `Y_head u` around `(2 ε₂ + ∑_{j=0}^{r-1} ε_{3+j}) * x`.
    have hhead_approx : ∀ (r : ℕ) (hr : k₀ = 3 + r) (u : Fin (1 + r) → Bool),
        |cubeRademacherSum (takeWeights (1 + r) (by omega) (dropWeights 2 a)) u -
          x * (2 * boolSign (u ⟨0, by omega⟩) +
            ∑ j : Fin r, boolSign (u ⟨1 + j.1, by omega⟩))| ≤
          (8 + 2 * (r : ℝ)) * δ := by
      intro r hr u
      rw [cubeRademacherSum_apply]
      have hsplit : ∑ i : Fin (1 + r),
            takeWeights (1 + r) (by omega) (dropWeights 2 a) i * boolSign (u i) =
          a ⟨2, by omega⟩ * boolSign (u ⟨0, by omega⟩) +
            ∑ j : Fin r, a ⟨3 + j.1, by omega⟩ * boolSign (u ⟨1 + j.1, by omega⟩) := by
        have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin (1 + r)))
          (fun i ↦ takeWeights (1 + r) (by omega) (dropWeights 2 a) i * boolSign (u i))
          (Finset.mem_univ ⟨0, by omega⟩)).symm
        rw [h1]
        simp only [takeWeights_apply, dropWeights_apply]
        congr 1
        symm
        refine Finset.sum_bij (fun j _ ↦ ⟨1 + j.1, by omega⟩)
          (fun j _ ↦ Finset.mem_erase.mpr
            ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj ↦ ?_)
          (fun j _ ↦ by congr 1; congr 1; apply Fin.ext; dsimp; omega)
        have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [hsplit]
      have hrew : a ⟨2, by omega⟩ * boolSign (u ⟨0, by omega⟩) +
            (∑ j : Fin r, a ⟨3 + j.1, by omega⟩ * boolSign (u ⟨1 + j.1, by omega⟩)) -
            x * (2 * boolSign (u ⟨0, by omega⟩) +
              ∑ j : Fin r, boolSign (u ⟨1 + j.1, by omega⟩)) =
          (a ⟨2, by omega⟩ - 2 * x) * boolSign (u ⟨0, by omega⟩) +
            ∑ j : Fin r, (a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩) := by
        rw [mul_add, Finset.mul_sum]
        have hsub : (∑ j : Fin r, a ⟨3 + j.1, by omega⟩ * boolSign (u ⟨1 + j.1, by omega⟩)) -
            ∑ j : Fin r, x * boolSign (u ⟨1 + j.1, by omega⟩) =
            ∑ j : Fin r, (a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      rw [hrew]
      have htri := abs_add_le ((a ⟨2, by omega⟩ - 2 * x) * boolSign (u ⟨0, by omega⟩))
        (∑ j : Fin r, (a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩))
      have hterm0 : |(a ⟨2, by omega⟩ - 2 * x) * boolSign (u ⟨0, by omega⟩)| ≤ 8 * δ := by
        rw [abs_mul, abs_boolSign, mul_one, abs_le]; constructor <;> linarith
      have hrest : |∑ j : Fin r, (a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩)| ≤
          (r : ℝ) * (2 * δ) := by
        calc
          |∑ j : Fin r, (a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩)|
              ≤ ∑ j : Fin r, |(a ⟨3 + j.1, by omega⟩ - x) * boolSign (u ⟨1 + j.1, by omega⟩)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin r, (2 * δ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_boolSign, mul_one]
              have hge : x ≤ a ⟨3 + j.1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
              have hle : a ⟨3 + j.1, by omega⟩ ≤ a ⟨3, by omega⟩ :=
                ha.antitone (Fin.mk_le_mk.mpr (by omega))
              rw [abs_of_nonneg (by linarith)]
              linarith
          _ = (r : ℝ) * (2 * δ) := by simp
      linarith
    -- Split `k₀ ∈ {7..14}` into:
    -- (1) `k₀` even (`r = k₀ - 3 ∈ {5, 7, 9, 11}` odd): `|S(u)| ≥ 1` for all `u` ⇒ `p₁ ≥ 999/1000`.
    -- (2) `k₀ ∈ {7, 9, 11}` (`r ≤ 8`): `x > 0.204` ⇒ `a₂ + a₃ + a₄ + a₅ > 1 + 2 δ` vs `hsum6`.
    -- (3) `k₀ = 13` (`r = 10`): `1628 / 2048` vectors have `|S(u)| ≥ 2`, giving `p₁ > 25 / 32`.
    by_cases heven : Even k₀
    · -- `k₀ ∈ {8, 10, 12, 14}`: `r = k₀ - 3` is odd, `x > 0.18`.
      set r := k₀ - 3
      have hr_odd : Odd r := by rcases heven with ⟨t, ht⟩; exact ⟨t - 2, by omega⟩
      have hx18 : (18 / 100 : ℝ) ≤ x := by
        by_contra hlt18
        push Not at hlt18
        have hr_leR : ((k₀ - 3 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : k₀ - 3 ≤ 11)
        nlinarith only [hbig_sq, hsq_upper, hlt18, hx_pos, hr_leR, hδ0, hδ]
      have hp1 : (999 / 1000 : ℝ) ≤ tailP1 h2 a := by
        rw [tailP1_apply]
        have h := cubeProb_tail_drop2_prefix_ge (m := 1 + r) (by omega) a τ Finset.univ
          (999 / 1000) ?_
        · have hcard :
              ((Finset.univ : Finset (Fin (1 + r) → Bool)).card : ℝ) / 2 ^ (1 + r) = 1 := by
            simp [Fintype.card_bool]
          rw [hcard, one_mul] at h
          exact h
        · intro u _
          have htiny' : cubeProb {v : Fin (n - (2 + (1 + r))) → Bool |
              (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights (2 + (1 + r)) a) v|} <
              1 / 1000 :=
            (show k₀ = 2 + (1 + r) by omega) ▸ htiny
          refine resttiny_slice_ge a htiny' τ _ ?_
          have happ := hhead_approx r (by omega) u
          have hS1 : (1 : ℝ) ≤ |2 * boolSign (u ⟨0, by omega⟩) +
              ∑ j : Fin r, boolSign (u ⟨1 + j.1, by omega⟩)| := by
            let u' : Fin r → Bool := fun j ↦ u ⟨1 + j.1, by omega⟩
            have hsum' := sum_boolSign_eq_two_mul_count_false u'
            change (1 : ℝ) ≤ |2 * boolSign (u ⟨0, by omega⟩) + ∑ j : Fin r, boolSign (u' j)|
            rw [hsum']
            rcases hr_odd with ⟨t, ht⟩
            set c := (Finset.univ.filter fun j : Fin r ↦ u' j = false).card
            rcases boolSign_eq_one_or_neg_one (u ⟨0, by omega⟩) with hb | hb <;> rw [hb]
            · have habs : (1 : ℤ) ≤ |2 * (1 : ℤ) + (2 * (c : ℤ) - (2 * t + 1 : ℤ))| := by
                rw [le_abs]; omega
              have habsR : (1 : ℝ) ≤ |2 * (1 : ℝ) + (2 * (c : ℝ) - ((2 * t + 1 : ℕ) : ℝ))| := by
                exact_mod_cast habs
              simpa [ht] using habsR
            · have habs : (1 : ℤ) ≤ |2 * (-1 : ℤ) + (2 * (c : ℤ) - (2 * t + 1 : ℤ))| := by
                rw [le_abs]; omega
              have habsR : (1 : ℝ) ≤ |2 * (-1 : ℝ) + (2 * (c : ℝ) - ((2 * t + 1 : ℕ) : ℝ))| := by
                exact_mod_cast habs
              simpa [ht] using habsR
          have hprod : x ≤ |x * (2 * boolSign (u ⟨0, by omega⟩) +
              ∑ j : Fin r, boolSign (u ⟨1 + j.1, by omega⟩))| := by
            rw [abs_mul, abs_of_pos hx_pos]; nlinarith only [hx_pos, hS1]
          have htri := abs_sub_abs_le_abs_sub
            (x * (2 * boolSign (u ⟨0, by omega⟩) + ∑ j : Fin r, boolSign (u ⟨1 + j.1, by omega⟩)))
            (cubeRademacherSum (takeWeights (1 + r) (by omega) (dropWeights 2 a)) u)
          rw [abs_sub_comm] at htri
          have hr_leR : (r : ℝ) ≤ 11 := by exact_mod_cast (by omega : r ≤ 11)
          have h30 : (8 + 2 * (r : ℝ)) * δ ≤ 30 * δ := by nlinarith only [hr_leR, hδ0]
          linarith
      linarith
    · -- `k₀` odd: either `k₀ ≤ 11` (`k₀ ∈ {7, 9, 11}`) or `k₀ = 13`.
      have hodd_cases : k₀ ≤ 11 ∨ k₀ = 13 := by
        rcases Nat.even_or_odd k₀ with hev | ⟨t, ht⟩
        · exact (heven hev).elim
        · omega
      rcases hodd_cases with hk11 | hk13
      · -- `k₀ ∈ {7, 9, 11}`: `x > 0.204` contradicts `hsum6`.
        have hx204 : (204 / 1000 : ℝ) < x := by
          by_contra hle204
          push Not at hle204
          have hr_leR : ((k₀ - 3 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : k₀ - 3 ≤ 8)
          nlinarith only [hbig_sq, hsq_upper, hle204, hx_pos, hr_leR, hδ0, hδ]
        have ha3_ge : x ≤ a ⟨3, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · -- `k₀ = 13` (`r = 10`, `m = 11`): `1628 / 2048` vectors satisfy `|S(u)| ≥ 2`.
        have hx188 : (188 / 1000 : ℝ) ≤ x := by
          by_contra hlt188
          push Not at hlt188
          have hr_eq : ((k₀ - 3 : ℕ) : ℝ) = 10 := by exact_mod_cast (by omega : k₀ - 3 = 10)
          rw [hr_eq] at hsq_upper
          nlinarith only [hbig_sq, hsq_upper, hlt188, hx_pos, hδ0, hδ]
        let cTail (u : Fin 11 → Bool) : ℕ :=
          (Finset.univ.filter fun j : Fin 10 ↦ u ⟨1 + j.1, by omega⟩ = false).card
        let Z : Finset (Fin 11 → Bool) := Finset.univ.filter fun u : Fin 11 → Bool ↦
          (u ⟨0, by omega⟩ = false ∧ cTail u = 4) ∨ (u ⟨0, by omega⟩ = true ∧ cTail u = 6)
        have hZ_card : Z.card = 420 := by
          let Zf := Finset.univ.filter fun u : Fin 11 → Bool ↦
            u ⟨0, by omega⟩ = false ∧ cTail u = 4
          let Zt := Finset.univ.filter fun u : Fin 11 → Bool ↦
            u ⟨0, by omega⟩ = true ∧ cTail u = 6
          have hZ_eq : Z = Zf ∪ Zt := by
            ext u; simp only [Z, Zf, Zt, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]
          have hdisj : Disjoint Zf Zt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
            rw [h1.1] at h2; cases h2.1
          have hcard_branch : ∀ (b0 : Bool) (c : ℕ),
              (Finset.univ.filter fun u : Fin 11 → Bool ↦
                u ⟨0, by omega⟩ = b0 ∧ cTail u = c).card = Nat.choose 10 c := fun b0 c ↦ by
            rw [← card_boolFun_count_false 10 c]
            refine Finset.card_bij (fun u _ j ↦ u ⟨1 + j.1, by omega⟩)
              (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)
              (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
              (fun v hv ↦ ?_)
            · funext i
              by_cases hi0 : i.1 = 0
              · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
                rw [hi, (Finset.mem_filter.mp hu₁).2.1, (Finset.mem_filter.mp hu₂).2.1]
              · have := congrFun h ⟨i.1 - 1, by omega⟩
                simpa [show (⟨1 + (i.1 - 1), by omega⟩ : Fin 11) = i from Fin.ext (by dsimp; omega)]
                  using this
            · refine ⟨fun i ↦ if h0 : i.1 = 0 then b0 else v ⟨i.1 - 1, by omega⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, by simp, ?_⟩
                dsimp [cTail]
                have hflt : (Finset.univ.filter fun j : Fin 10 ↦
                    (if 1 + j.1 = 0 then b0 else v ⟨1 + j.1 - 1, by omega⟩) = false) =
                    Finset.univ.filter fun j : Fin 10 ↦ v j = false := by
                  ext j; simp
                rw [hflt]
                exact (Finset.mem_filter.mp hv).2
              · funext j
                simp
          rw [hZ_eq, Finset.card_union_of_disjoint hdisj, hcard_branch false 4, hcard_branch true 6]
          decide
        let G11 : Finset (Fin 11 → Bool) := Finset.univ \ Z
        have hG11_card : G11.card = 1628 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, hZ_card]
          norm_num
        have hp1 : ((1628 : ℝ) / 2 ^ 11) * (999 / 1000 : ℝ) ≤ tailP1 h2 a := by
          rw [tailP1_apply, show (1628 : ℝ) = (G11.card : ℝ) by exact_mod_cast hG11_card.symm]
          refine cubeProb_tail_drop2_prefix_ge (m := 11) (by omega) a τ G11 (999 / 1000)
            fun u hu ↦ ?_
          have htiny' : cubeProb {v : Fin (n - (2 + 11)) → Bool |
              (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights (2 + 11) a) v|} < 1 / 1000 :=
            (show k₀ = 2 + 11 by omega) ▸ htiny
          refine resttiny_slice_ge a htiny' τ _ ?_
          have happ := hhead_approx 10 (by omega) u
          have hnotZ : u ∉ Z := (Finset.mem_sdiff.mp hu).2
          have hS2 : (2 : ℝ) ≤ |2 * boolSign (u ⟨0, by omega⟩) +
              ∑ j : Fin 10, boolSign (u ⟨1 + j.1, by omega⟩)| := by
            let u' : Fin 10 → Bool := fun j ↦ u ⟨1 + j.1, by omega⟩
            have hsum' := sum_boolSign_eq_two_mul_count_false u'
            change (2 : ℝ) ≤ |2 * boolSign (u ⟨0, by omega⟩) + ∑ j : Fin 10, boolSign (u' j)|
            rw [hsum']
            set c := cTail u
            have hc_eq : (Finset.univ.filter fun j : Fin 10 ↦ u' j = false).card = c := rfl
            rw [hc_eq]
            cases h0 : u ⟨0, by omega⟩
            · have hne4 : c ≠ 4 := fun h4 ↦
                hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h0, h4⟩⟩)
              rw [boolSign_false]
              have habs : (2 : ℤ) ≤ |2 * (1 : ℤ) + (2 * (c : ℤ) - 10)| := by
                rw [le_abs]; omega
              exact_mod_cast habs
            · have hne6 : c ≠ 6 := fun h6 ↦
                hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h0, h6⟩⟩)
              rw [boolSign_true]
              have habs : (2 : ℤ) ≤ |2 * (-1 : ℤ) + (2 * (c : ℤ) - 10)| := by
                rw [le_abs]; omega
              exact_mod_cast habs
          have hprod : 2 * x ≤ |x * (2 * boolSign (u ⟨0, by omega⟩) +
              ∑ j : Fin 10, boolSign (u ⟨1 + j.1, by omega⟩))| := by
            rw [abs_mul, abs_of_pos hx_pos]; nlinarith only [hx_pos, hS2]
          have htri := abs_sub_abs_le_abs_sub
            (x * (2 * boolSign (u ⟨0, by omega⟩) + ∑ j : Fin 10, boolSign (u ⟨1 + j.1, by omega⟩)))
            (cubeRademacherSum (takeWeights 11 (by omega) (dropWeights 2 a)) u)
          rw [abs_sub_comm] at htri
          have happ' :
              |cubeRademacherSum (takeWeights 11 (by omega) (dropWeights 2 a)) u -
                x * (2 * boolSign (u ⟨0, by omega⟩) +
                  ∑ j : Fin 10, boolSign (u ⟨1 + j.1, by omega⟩))| ≤
                28 * δ := by
            simpa [Nat.cast_ofNat] using happ.trans (by push_cast; linarith)
          linarith
        have hp1' : (25 / 32 : ℝ) ≤ tailP1 h2 a := le_trans (by norm_num) hp1
        linarith
  · -- Subcase A: `a₂ ∉ (2 a_{k₀ - 1} - 8 δ, 2 a_{k₀ - 1} + 8 δ)` (`8 δ ≤ |a₂ - 2 a_{k₀ - 1}|`).
    have hnonunif' : 20 * δ < a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ := hnonunif
    have hlast' : a ⟨3, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 2 * δ := hlast
    have hfar : a ⟨2, by omega⟩ ≤ 2 * a ⟨k₀ - 1, by omega⟩ - 8 * δ ∨
        2 * a ⟨k₀ - 1, by omega⟩ + 8 * δ ≤ a ⟨2, by omega⟩ := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnear
      exact hnear
    have hp1 : (25 / 32 : ℝ) ≤ tailP1 h2 a := by
      rw [tailP1_apply]
      set b := dropWeights 2 a
      have hne0k : (⟨0, by omega⟩ : Fin (n - 2)) ≠ ⟨k₀ - 3, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hm1 := cubeProb_merge_two_coords b hne0k {x : ℝ | τ ≤ |x|}
      have hset : {ω : Fin (n - 2) → Bool | τ ≤ |cubeRademacherSum b ω|} =
          {ω : Fin (n - 2) → Bool | cubeRademacherSum b ω ∈ {x : ℝ | τ ≤ |x|}} := rfl
      rw [hset, hm1]
      set ι₁ := {i : Fin (n - 2) // i ≠ ⟨k₀ - 3, by omega⟩}
      let w1 (η : Bool) (i : ι₁) : ℝ :=
        if i.1 = ⟨0, by omega⟩ then b ⟨0, by omega⟩ + boolSign η * b ⟨k₀ - 3, by omega⟩ else b i.1
      let j0 : ι₁ := ⟨⟨0, by omega⟩, hne0k⟩
      let j1 : ι₁ := ⟨⟨1, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      let j2 : ι₁ := ⟨⟨2, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      let j3 : ι₁ := ⟨⟨3, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hj03 : j0 ≠ j3 := by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j0, j3] at this; omega
      have hj12 : j1 ≠ j2 := by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j1, j2] at this; omega
      have hw1_j3 : ∀ η, w1 η j3 = a ⟨5, by omega⟩ := fun η ↦ by
        have hne : j3.1 ≠ ⟨0, by omega⟩ := by simp [j3, Fin.ext_iff]
        simp [w1, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, j3, b, dropWeights_apply]
      have hw1_j0_t : w1 true j0 = a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ := by
        simp only [w1, j0, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, boolSign_true, b,
          dropWeights_apply]
        have heq : (⟨2 + (k₀ - 3), by omega⟩ : Fin n) = ⟨k₀ - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; ring
      have hw1_j0_f : w1 false j0 = a ⟨2, by omega⟩ + a ⟨k₀ - 1, by omega⟩ := by
        simp only [w1, j0, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, boolSign_false, one_mul, b,
          dropWeights_apply]
        have heq : (⟨2 + (k₀ - 3), by omega⟩ : Fin n) = ⟨k₀ - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
      -- Branch `η₁ = true` (`A₁ᶜ`): apply `obs_k2` to `(a₂ - a_{k₀ - 1}, a₅)`.
      have hbranch_t : (3 / 4 : ℝ) ≤
          cubeProb {u : ι₁ → Bool | cubeRademacherSum (w1 true) u ∈ {x : ℝ | τ ≤ |x|}} := by
        have hdiff_pos : 0 < a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ := by linarith
        refine cubeProb_abs_ge_of_obs_k2_two_indices hj03 hτ0 ?_ ?_ ?_
        · rw [hw1_j0_t, abs_of_pos hdiff_pos]; linarith
        · rw [hw1_j3, abs_of_pos (ha.pos _)]; exact ha5_big
        · rw [hw1_j0_t, hw1_j3, abs_of_pos hdiff_pos, abs_of_pos (ha.pos _)]
          rcases hfar with hlo | hhi
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
      -- Branch `η₁ = false` (`A₁`): merge `(j1, j2)` (`a₃, a₄`).
      have hm2 := cubeProb_merge_two_coords (w1 false) hj12 {x : ℝ | τ ≤ |x|}
      set ι₂ := {i : ι₁ // i ≠ j2}
      let w2 (η : Bool) (i : ι₂) : ℝ :=
        if i.1 = j1 then w1 false j1 + boolSign η * w1 false j2 else w1 false i.1
      let p0 : ι₂ := ⟨j0, by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j0, j2] at this; omega⟩
      let p1 : ι₂ := ⟨j1, hj12⟩
      let p3 : ι₂ := ⟨j3, by
        intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [j3, j2] at this; omega⟩
      have hp01 : p0 ≠ p1 := by
        intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p0, p1, j0, j1] at this; omega
      have hp03 : p0 ≠ p3 := by
        intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p0, p3, j0, j3] at this; omega
      have hp13 : p1 ≠ p3 := by
        intro h; have := congrArg (fun x : ι₂ ↦ x.1.1.1) h; dsimp [p1, p3, j1, j3] at this; omega
      have hw2_p0 : ∀ η, w2 η p0 = a ⟨2, by omega⟩ + a ⟨k₀ - 1, by omega⟩ := fun η ↦ by
        have hne : p0.1 ≠ j1 := by
          intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [p0, j0, j1] at this; omega
        rw [show w2 η p0 = w1 false j0 by
          simp [w2, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, p0]]
        exact hw1_j0_f
      have hw2_p3 : ∀ η, w2 η p3 = a ⟨5, by omega⟩ := fun η ↦ by
        have hne : p3.1 ≠ j1 := by
          intro h; have := congrArg (fun x : ι₁ ↦ x.1.1) h; dsimp [p3, j3, j1] at this; omega
        rw [show w2 η p3 = w1 false j3 by
          simp [w2, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, p3]]
        exact hw1_j3 false
      have hw2_p1_f : w2 false p1 = a ⟨3, by omega⟩ + a ⟨4, by omega⟩ := by
        have hne1 : j1.1 ≠ ⟨0, by omega⟩ := by simp [j1, Fin.ext_iff]
        have hne2 : j2.1 ≠ ⟨0, by omega⟩ := by simp [j2, Fin.ext_iff]
        simp [w2, p1, w1, ite_eq_right_iff.mpr fun hc ↦ (hne1 hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hne2 hc).elim, j1, j2, b, dropWeights_apply]
      have hbranch_ff : (7 / 8 : ℝ) ≤
          cubeProb {u : ι₂ → Bool | cubeRademacherSum (w2 false) u ∈ {x : ℝ | τ ≤ |x|}} := by
        have hp0_pos : 0 < w2 false p0 := by
          rw [hw2_p0]; linarith [ha.pos ⟨2, by omega⟩, ha.pos ⟨k₀ - 1, by omega⟩]
        have hp1_pos : 0 < w2 false p1 := by
          rw [hw2_p1_f]; linarith [ha.pos ⟨3, by omega⟩, ha.pos ⟨4, by omega⟩]
        refine cubeProb_abs_ge_of_obs_k3_three_indices hp01 hp03 hp13 hτ0 ?_ ?_ ?_ ?_
        · rw [hw2_p3, abs_of_pos (ha.pos _)]; exact ha5_big
        · rw [abs_of_pos hp1_pos, hw2_p1_f, hw2_p3, abs_of_pos (ha.pos _)]; linarith
        · rw [abs_of_pos hp0_pos, abs_of_pos hp1_pos, hw2_p0, hw2_p1_f]; linarith
        · rw [abs_of_pos hp0_pos, abs_of_pos hp1_pos, hw2_p0, hw2_p1_f, hw2_p3,
            abs_of_pos (ha.pos _)]
          rcases hfar with hlo | hhi
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
      have hbranch_ft : (3 / 4 : ℝ) ≤
          cubeProb {u : ι₂ → Bool | cubeRademacherSum (w2 true) u ∈ {x : ℝ | τ ≤ |x|}} := by
        have hp0_pos : 0 < w2 true p0 := by
          rw [hw2_p0]; linarith [ha.pos ⟨2, by omega⟩, ha.pos ⟨k₀ - 1, by omega⟩]
        have ha25 : a ⟨5, by omega⟩ ≤ a ⟨2, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
        refine cubeProb_abs_ge_of_obs_k2_two_indices hp03 hτ0 ?_ ?_ ?_
        · rw [abs_of_pos hp0_pos, hw2_p0]; linarith
        · rw [hw2_p3, abs_of_pos (ha.pos _)]; exact ha5_big
        · rw [abs_of_pos hp0_pos, hw2_p0, hw2_p3, abs_of_pos (ha.pos _), abs_of_pos (by linarith)]
          linarith
      have hbranch_f : (13 / 16 : ℝ) ≤
          cubeProb {u : ι₁ → Bool | cubeRademacherSum (w1 false) u ∈ {x : ℝ | τ ≤ |x|}} := by
        rw [hm2]; dsimp only at hbranch_ff hbranch_ft ⊢; linarith
      dsimp only at hbranch_f hbranch_t ⊢
      linarith
    linarith

/-! ### Section 6.1: Proposition 6.3 -/

/-- Proposition 6.3 (Section 6.1): for every weight collection `a` in
`F₁(10⁻⁹)`, we have `7 / 64 ≤ Pr[X ≥ 1]`, given the three DP / Oleszkiewicz lower bounds. -/
theorem prop_firstpart_of_D {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hD34 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      w ⟨0, by omega⟩ ≤ 34 / 100 →
      (4 / 100 : ℝ) < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω})
    (hD43 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      w ⟨0, by omega⟩ ≤ 43 / 100 →
      (3 / 100 : ℝ) < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω})
    (hOlesz : ∀ {m : ℕ}, 1 ≤ m → ∀ (w : Fin m → ℝ), IsNormalizedWeights w →
      (3 / 32 : ℝ) ≤ cubeProb {ω | 1 ≤ cubeRademacherSum w ω}) :
    (7 / 64 : ℝ) ≤ cubeProb {ω | 1 ≤ cubeRademacherSum a ω} := by
  rw [cubeProb_ge_eq_half_abs_ge a (by norm_num : (0 : ℝ) < 1)]
  suffices h : (7 / 32 : ℝ) ≤ cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} by linarith
  by_contra hlt
  push Not at hlt
  rcases (inFamilyF1_iff _ a).mp hF1 with ⟨h2, ha, _, _⟩
  have haround := claim_f1_aroundhalffirst hF1 hlt
  dsimp only at haround
  have hsum5 : ∀ h5 : 5 ≤ n, a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ < 1 := by
    intro h5
    by_contra hge
    push Not at hge
    exact not_le_of_gt hlt (seven_div_32_le_of_sum_three_ge_one h5 ha hge)
  have hk6 := claim_f1_exampleone hF1 hsum5 haround.2
  have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
  by_cases hunif :
      a ⟨2, by omega⟩ - a ⟨bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) - 1, by omega⟩ ≤
        20 * (1 / 2 - a ⟨1, by omega⟩)
  · have hk10 := claim_f1_uniform_k_le_11 hF1 hlt hk6 hunif hD34
    exact f1_uniform_endgame hF1 hlt hk6 hk10 hunif (hsum5 (by omega)) haround.1 haround.2
  · push Not at hunif
    have hp1 := claim_f1_threequartercor hF1 hk6 hunif
    have hsum6 := claim_f1_sum_a3_to_a6_lt hF1 hlt hk6 hp1
    have hk7 := claim_f1_exampletwo hF1 hk6 hsum6 haround.2
    have ha3 := claim_f1_nothingtoosmall hF1 hlt hk7 haround.2
    rcases claim_f1_p2p3 hF1 hk7 ha3 hD43 hOlesz with ⟨hp2, hp3⟩
    have hlast := claim_f1_lastingredient hF1 hlt hk7 hp2 hp3
    exact f1_nonuniform_endgame hF1 hlt hk7 hunif hsum6 hp2 hp3 hlast haround.2

end Papers.arxiv_2104_10005
