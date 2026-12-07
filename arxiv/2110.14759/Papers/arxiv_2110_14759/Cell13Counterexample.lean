module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14759.Cell13Objective

import Papers.arxiv_2110_14759.Cell13Curve
import Papers.arxiv_2110_14759.ConvergenceRates

/-!
# Theorem 1 Cell (1, 3): Full-Sequence Non-Convergence Counterexample and Empty-Interior Repair

Resolves the asymptotic convergence claim of Theorem 1 Cell `(1, 3)` (`σ_g = 0`, `∑ α_k = ∞`,
`α_k → 0`) from Lê-Huu and Alahari (`arXiv:2110.14759v2`, Section 4.1, lines 417 & 427):

1. **Counterexample (`theorem1_cell13_asymptotic_counterexample`)**: On `EuclideanSpace ℝ (Fin 3)`
   (`E3`) with the `C^{1,1}` semi-concave objective `cell13F` and box regularizer
   `cell13G = charIndicator [-1, 1]^3` (`σ_g = 0`) from `Cell13Objective.lean`, there exists a
   valid generalized Frank-Wolfe trajectory with `0 < α_k`, `α_k → 0`, and `∑ α_k = ∞` along which
   `S(x^(k)) ≥ 1` infinitely often
   (`¬ Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0)`) and a cluster point
   of `(x^(k))` fails to be stationary.
2. **Sharp sufficient condition (`tendsto_condGradNorm_zero_of_empty_interior_stationaryValues`)**:
   Whenever the set `stationaryValues f gradf g` of stationary objective values
   `{F(z) | z ∈ dom g, -gradf z ∈ ∂g(z)}` has empty interior in `ℝ` (for instance, finite or
   countable stationary values, covering all polynomial/CRF energies on polytopes and all 1D
   problems), `(F(x^(k)))` converges and `S(x^(k)) → 0` unconditionally for every diminishing
   non-summable stepsize sequence.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-! ### Explicit 6-phase cyclic trajectory for the Cell `(1, 3)` counterexample -/

private def cycleLen (m : ℕ) : ℕ := 95 ^ m + 9 * 9 ^ m

private lemma cycleLen_pos (m : ℕ) : 0 < cycleLen m := by
  dsimp [cycleLen]; positivity

private def cycleStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => cycleStart m + cycleLen m

private lemma cycleStart_strictMono : StrictMono cycleStart :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [cycleStart]; have := cycleLen_pos m; omega

private lemma exists_cycle_pair (k : ℕ) :
    ∃ m s : ℕ, s < cycleLen m ∧ k = cycleStart m + s := by
  have hex : ∃ m, k < cycleStart (m + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (cycleStart_strictMono.id_le (k + 1))⟩
  let m := Nat.find hex
  have hm_lt : k < cycleStart (m + 1) := Nat.find_spec hex
  have hm_le : cycleStart m ≤ k := by
    by_cases hm0 : m = 0
    · rw [hm0, cycleStart]; exact Nat.zero_le k
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hm']
      by_contra hlt
      have hm_lt' : m' < m := hm' ▸ Nat.lt_succ_self m'
      exact absurd (lt_of_not_ge hlt) (Nat.find_min hex hm_lt')
  refine ⟨m, k - cycleStart m, ?_, by omega⟩
  rw [cycleStart] at hm_lt; omega

private noncomputable def cyclePhaseX (m s : ℕ) : E3 :=
  if s < 95 ^ m then
    embedCurve (gridStream m s)
  else if s < 95 ^ m + 9 ^ m then
    let j := s - 95 ^ m
    vec3 (1 / 2) (1 / 2) ((j : ℝ) / (2 * (9 ^ m : ℝ)))
  else if s < 95 ^ m + 5 * 9 ^ m then
    let j := s - (95 ^ m + 9 ^ m)
    vec3 ((3 * (9 ^ m : ℝ)) / (2 * (9 ^ m : ℝ) + j) - 1) (1 / 2) (1 / 2)
  else if s < 95 ^ m + 6 * 9 ^ m then
    let j := s - (95 ^ m + 5 * 9 ^ m)
    vec3 (-1 / 2) (1 / 2 - (j : ℝ) / (2 * (9 ^ m : ℝ))) (1 / 2)
  else if s < 95 ^ m + 8 * 9 ^ m then
    let j := s - (95 ^ m + 6 * 9 ^ m)
    vec3 (-1 / 2) 0 (1 / 2 - (j : ℝ) / (2 * (9 ^ m : ℝ)))
  else
    let j := s - (95 ^ m + 8 * 9 ^ m)
    vec3 ((j : ℝ) / (2 * (9 ^ m : ℝ)) - 1 / 2) 0 (-1 / 2)

private noncomputable def cyclePhaseP (m s : ℕ) : E3 :=
  if s < 95 ^ m then
    let x := embedCurve (gridStream m s)
    let x' := embedCurve (gridStream m (s + 1))
    x + ((9 : ℝ) ^ m) • (x' - x)
  else if s < 95 ^ m + 9 ^ m then
    let j := s - 95 ^ m
    vec3 (1 / 2) (1 / 2) ((j : ℝ) / (2 * (9 ^ m : ℝ)) + 1 / 2)
  else if s < 95 ^ m + 5 * 9 ^ m then
    vec3 (-1) (1 / 2) (1 / 2)
  else if s < 95 ^ m + 6 * 9 ^ m then
    let j := s - (95 ^ m + 5 * 9 ^ m)
    vec3 (-1 / 2) (-((j : ℝ) / (2 * (9 ^ m : ℝ)))) (1 / 2)
  else if s < 95 ^ m + 8 * 9 ^ m then
    let j := s - (95 ^ m + 6 * 9 ^ m)
    vec3 (-1 / 2) 0 (-((j : ℝ) / (2 * (9 ^ m : ℝ))))
  else
    let j := s - (95 ^ m + 8 * 9 ^ m)
    vec3 ((j : ℝ) / (2 * (9 ^ m : ℝ))) 0 (-1 / 2)

private noncomputable def cyclePhaseAlpha (m s : ℕ) : ℝ :=
  if s < 95 ^ m then (1 / 9 : ℝ) ^ m
  else if s < 95 ^ m + 9 ^ m then (1 / 9 : ℝ) ^ m
  else if s < 95 ^ m + 5 * 9 ^ m then
    let j := s - (95 ^ m + 9 ^ m)
    (1 : ℝ) / (2 * (9 ^ m : ℝ) + j + 1)
  else (1 / 9 : ℝ) ^ m

private noncomputable def cycleIndex (k : ℕ) : ℕ × ℕ :=
  let h := exists_cycle_pair k
  (h.choose, h.choose_spec.choose)

private lemma cycleIndex_spec (k : ℕ) :
    (cycleIndex k).2 < cycleLen (cycleIndex k).1 ∧
      k = cycleStart (cycleIndex k).1 + (cycleIndex k).2 :=
  (exists_cycle_pair k).choose_spec.choose_spec

private lemma cycleIndex_unique {m s m' s' : ℕ} (hs : s < cycleLen m) (hs' : s' < cycleLen m')
    (heq : cycleStart m + s = cycleStart m' + s') : m = m' ∧ s = s' := by
  have hcm : m = m' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : cycleStart (m + 1) ≤ cycleStart m' :=
        cycleStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
      rw [cycleStart] at h1; omega
    · have h1 : cycleStart (m' + 1) ≤ cycleStart m :=
        cycleStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
      rw [cycleStart] at h1; omega
  subst hcm; exact ⟨rfl, by omega⟩

private lemma cycleIndex_eq_of {m s : ℕ} (hs : s < cycleLen m) :
    cycleIndex (cycleStart m + s) = (m, s) := by
  have hsp := cycleIndex_spec (cycleStart m + s)
  have hu := cycleIndex_unique hsp.1 hs hsp.2.symm
  exact Prod.ext hu.1 hu.2

private noncomputable def cexX (k : ℕ) : E3 :=
  cyclePhaseX (cycleIndex k).1 (cycleIndex k).2

private noncomputable def cexP (k : ℕ) : E3 :=
  cyclePhaseP (cycleIndex k).1 (cycleIndex k).2

private noncomputable def cexAlpha (k : ℕ) : ℝ :=
  cyclePhaseAlpha (cycleIndex k).1 (cycleIndex k).2

private lemma cyclePhaseX_zero (m : ℕ) : cyclePhaseX m 0 = vec3 0 0 (-1 / 2) := by
  have hp : 0 < 95 ^ m := by positivity
  simp only [cyclePhaseX, hp, ↓reduceIte, gridStream_zero_eq]
  ext d; fin_cases d <;> simp [curvePhi_zero]; norm_num

private lemma cyclePhaseX_end (m : ℕ) :
    cyclePhaseX m (cycleLen m) = vec3 0 0 (-1 / 2) := by
  have h95 : ¬ (cycleLen m < 95 ^ m) := by dsimp [cycleLen]; omega
  have h1 : ¬ (cycleLen m < 95 ^ m + 9 ^ m) := by dsimp [cycleLen]; omega
  have h2 : ¬ (cycleLen m < 95 ^ m + 5 * 9 ^ m) := by dsimp [cycleLen]; omega
  have h3 : ¬ (cycleLen m < 95 ^ m + 6 * 9 ^ m) := by dsimp [cycleLen]; omega
  have h4 : ¬ (cycleLen m < 95 ^ m + 8 * 9 ^ m) := by dsimp [cycleLen]; omega
  simp only [cyclePhaseX, h95, h1, h2, h3, h4, ↓reduceIte]
  have hj : ((cycleLen m - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) = (9 ^ m : ℝ) := by
    exact_mod_cast (by dsimp [cycleLen]; omega : cycleLen m - (95 ^ m + 8 * 9 ^ m) = 9 ^ m)
  rw [hj]
  have hpos : (9 ^ m : ℝ) ≠ 0 := by positivity
  ext d; fin_cases d <;> simp; field_simp [hpos]; ring

private lemma vec3_ext {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    vec3 a₁ b₁ c₁ = vec3 a₂ b₂ c₂ := by
  subst ha hb hc; rfl

private lemma vec3_add_smul_sub (a₁ b₁ c₁ a₂ b₂ c₂ t : ℝ) :
    vec3 a₁ b₁ c₁ + t • (vec3 a₂ b₂ c₂ - vec3 a₁ b₁ c₁) =
      vec3 (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁)) (c₁ + t * (c₂ - c₁)) := by
  ext d; fin_cases d <;> simp

private lemma cyclePhaseX_step (m s : ℕ) (_hs : s < cycleLen m) :
    cyclePhaseX m (s + 1) =
      cyclePhaseX m s + cyclePhaseAlpha m s • (cyclePhaseP m s - cyclePhaseX m s) := by
  by_cases hs1 : s < 95 ^ m
  · have ha : cyclePhaseAlpha m s = (1 / 9 : ℝ) ^ m := by simp [cyclePhaseAlpha, hs1]
    rw [ha]
    have hnow : cyclePhaseX m s = embedCurve (gridStream m s) := by simp [cyclePhaseX, hs1]
    have hp : cyclePhaseP m s = embedCurve (gridStream m s) +
        ((9 : ℝ) ^ m) • (embedCurve (gridStream m (s + 1)) - embedCurve (gridStream m s)) := by
      simp [cyclePhaseP, hs1]
    rw [hnow, hp, add_sub_cancel_left, smul_smul, one_div, inv_pow,
      inv_mul_cancel₀ (by positivity : (9 : ℝ) ^ m ≠ 0), one_smul, add_sub_cancel]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs1) with hs1' | htop
    · simp [cyclePhaseX, hs1']
    · have hno : ¬ (s + 1 < 95 ^ m) := by omega
      have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
      have hyes : s + 1 < 95 ^ m + 9 ^ m := by omega
      simp only [cyclePhaseX, hno, hyes, ↓reduceIte]
      have hj0 : s + 1 - 95 ^ m = 0 := by omega
      rw [hj0, Nat.cast_zero, zero_div, ← Nat.succ_eq_add_one, htop, gridStream_top_eq]
      have h0 : vec3 (1 / 2) (1 / 2) 0 0 = embedCurve (fun _ ↦ ⟨94, by omega⟩) 0 := by
        rw [vec3_apply_0, embedCurve_apply_0]; erw [curvePhi_last 0]
      have h1 : vec3 (1 / 2) (1 / 2) 0 1 = embedCurve (fun _ ↦ ⟨94, by omega⟩) 1 := by
        rw [vec3_apply_1, embedCurve_apply_1]; erw [curvePhi_last 1]
      have h2 : vec3 (1 / 2) (1 / 2) 0 2 = embedCurve (fun _ ↦ ⟨94, by omega⟩) 2 := by
        rw [vec3_apply_2, embedCurve_apply_2]; erw [curvePhi_last 2]; norm_num
      ext d; fin_cases d; exacts [h0, h1, h2]
  · by_cases hs2 : s < 95 ^ m + 9 ^ m
    · have ha : cyclePhaseAlpha m s = (1 / 9 : ℝ) ^ m := by simp [cyclePhaseAlpha, hs1, hs2]
      have hnow : cyclePhaseX m s =
          vec3 (1 / 2) (1 / 2) (((s - 95 ^ m : ℕ) : ℝ) / (2 * 9 ^ m)) := by
        simp [cyclePhaseX, hs1, hs2]
      have hp : cyclePhaseP m s =
          vec3 (1 / 2) (1 / 2) (((s - 95 ^ m : ℕ) : ℝ) / (2 * 9 ^ m) + 1 / 2) := by
        simp [cyclePhaseP, hs1, hs2]
      have hnext : cyclePhaseX m (s + 1) =
          vec3 (1 / 2) (1 / 2) (((s - 95 ^ m : ℕ) : ℝ) / (2 * 9 ^ m) + (1 / 9 : ℝ) ^ m / 2) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs2) with hs2' | htop
        · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
          simp only [cyclePhaseX, hno1, hs2', ↓reduceIte]
          have hj : s + 1 - 95 ^ m = (s - 95 ^ m) + 1 := by omega
          rw [hj, Nat.cast_add, Nat.cast_one, one_div_pow]
          have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
          refine vec3_ext rfl rfl ?_
          field_simp [h9]
        · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
          have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
          have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
          have hyes3 : s + 1 < 95 ^ m + 5 * 9 ^ m := by omega
          simp only [cyclePhaseX, hno1, hno2, hyes3, ↓reduceIte]
          have hj0 : s + 1 - (95 ^ m + 9 ^ m) = 0 := by omega
          have hjm : ((s - 95 ^ m : ℕ) : ℝ) = (9 ^ m : ℝ) - 1 := by
            have : s - 95 ^ m = 9 ^ m - 1 := by omega
            have hle : 1 ≤ 9 ^ m := Nat.one_le_pow _ _ (by omega)
            rw [this, Nat.cast_sub hle]; push_cast; rfl
          rw [hj0, Nat.cast_zero, add_zero, hjm, one_div_pow]
          have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
          refine vec3_ext ?_ rfl ?_
          · field_simp [h9]; ring
          · field_simp [h9]; ring
      rw [hnext, hnow, hp, ha, vec3_add_smul_sub]
      refine vec3_ext (by ring) (by ring) (by ring)
    · by_cases hs3 : s < 95 ^ m + 5 * 9 ^ m
      · have ha : cyclePhaseAlpha m s =
            (1 : ℝ) / (2 * 9 ^ m + (s - (95 ^ m + 9 ^ m) : ℕ) + 1) := by
          simp [cyclePhaseAlpha, hs1, hs2, hs3]
        have hnow : cyclePhaseX m s =
            vec3 ((3 * (9 ^ m : ℝ)) / (2 * (9 ^ m : ℝ) + (s - (95 ^ m + 9 ^ m) : ℕ)) - 1)
              (1 / 2) (1 / 2) := by simp [cyclePhaseX, hs1, hs2, hs3]
        have hp : cyclePhaseP m s = vec3 (-1) (1 / 2) (1 / 2) := by
          simp [cyclePhaseP, hs1, hs2, hs3]
        have hnext : cyclePhaseX m (s + 1) =
            vec3 ((3 * (9 ^ m : ℝ)) / (2 * (9 ^ m : ℝ) + (s - (95 ^ m + 9 ^ m) : ℕ) + 1) - 1)
              (1 / 2) (1 / 2) := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs3) with hs3' | htop
          · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
            have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
            simp only [cyclePhaseX, hno1, hno2, hs3', ↓reduceIte]
            have hj : s + 1 - (95 ^ m + 9 ^ m) = (s - (95 ^ m + 9 ^ m)) + 1 := by omega
            rw [hj, Nat.cast_add, Nat.cast_one, add_assoc]
          · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
            have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
            have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
            have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
            have hyes4 : s + 1 < 95 ^ m + 6 * 9 ^ m := by omega
            simp only [cyclePhaseX, hno1, hno2, hno3, hyes4, ↓reduceIte]
            have hj0 : s + 1 - (95 ^ m + 5 * 9 ^ m) = 0 := by omega
            have hjm : ((s - (95 ^ m + 9 ^ m) : ℕ) : ℝ) = 4 * 9 ^ m - 1 := by
              have : s - (95 ^ m + 9 ^ m) = 4 * 9 ^ m - 1 := by omega
              have hle : 1 ≤ 4 * 9 ^ m := by omega
              rw [this, Nat.cast_sub hle]; push_cast; rfl
            rw [hj0, Nat.cast_zero, zero_div, sub_zero, hjm]
            have hdenom : 2 * (9 ^ m : ℝ) + (4 * (9 ^ m : ℝ) - 1) + 1 = 2 * (3 * (9 ^ m : ℝ)) := by
              ring
            have h39 : 3 * (9 ^ m : ℝ) ≠ 0 := by positivity
            refine vec3_ext ?_ rfl rfl
            rw [hdenom]
            calc (-1 / 2 : ℝ) = 1 / 2 - 1 := by norm_num
              _ = 3 * (9 ^ m : ℝ) / (2 * (3 * (9 ^ m : ℝ))) - 1 := by
                rw [mul_comm 2, div_mul_eq_div_div, div_self h39]
        rw [hnext, hnow, hp, ha, vec3_add_smul_sub]
        have hpos1 : (2 * (9 ^ m : ℝ) + ((s - (95 ^ m + 9 ^ m) : ℕ) : ℝ)) ≠ 0 := by positivity
        have hpos2 : (2 * (9 ^ m : ℝ) + ((s - (95 ^ m + 9 ^ m) : ℕ) : ℝ) + 1) ≠ 0 := by
          positivity
        refine vec3_ext ?_ (by ring) (by ring)
        field_simp [hpos1, hpos2]; ring
      · by_cases hs4 : s < 95 ^ m + 6 * 9 ^ m
        · have ha : cyclePhaseAlpha m s = (1 / 9 : ℝ) ^ m := by
            simp [cyclePhaseAlpha, hs1, hs2, hs3]
          have hnow : cyclePhaseX m s = vec3 (-1 / 2)
              (1 / 2 - ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m)) (1 / 2) := by
            simp [cyclePhaseX, hs1, hs2, hs3, hs4]
          have hp : cyclePhaseP m s =
              vec3 (-1 / 2) (-(((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m))) (1 / 2) := by
            simp [cyclePhaseP, hs1, hs2, hs3, hs4]
          have hnext : cyclePhaseX m (s + 1) =
              vec3 (-1 / 2) (1 / 2 - ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m) -
                (1 / 9 : ℝ) ^ m / 2) (1 / 2) := by
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs4) with hs4' | htop
            · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
              have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
              have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
              simp only [cyclePhaseX, hno1, hno2, hno3, hs4', ↓reduceIte]
              have hj : s + 1 - (95 ^ m + 5 * 9 ^ m) = (s - (95 ^ m + 5 * 9 ^ m)) + 1 := by omega
              rw [hj, Nat.cast_add, Nat.cast_one, one_div_pow]
              have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
              refine vec3_ext rfl ?_ rfl
              field_simp [h9]; ring
            · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
              have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
              have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
              have hno4 : ¬ (s + 1 < 95 ^ m + 6 * 9 ^ m) := by omega
              have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
              have hyes5 : s + 1 < 95 ^ m + 8 * 9 ^ m := by omega
              simp only [cyclePhaseX, hno1, hno2, hno3, hno4, hyes5, ↓reduceIte]
              have hj0 : s + 1 - (95 ^ m + 6 * 9 ^ m) = 0 := by omega
              have hjm : ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) = (9 ^ m : ℝ) - 1 := by
                have : s - (95 ^ m + 5 * 9 ^ m) = 9 ^ m - 1 := by omega
                have hle : 1 ≤ 9 ^ m := Nat.one_le_pow _ _ (by omega)
                rw [this, Nat.cast_sub hle]; push_cast; rfl
              rw [hj0, Nat.cast_zero, zero_div, sub_zero, hjm, one_div_pow]
              have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
              refine vec3_ext rfl ?_ rfl
              field_simp [h9]; ring
          rw [hnext, hnow, hp, ha, vec3_add_smul_sub]
          refine vec3_ext (by ring) (by ring) (by ring)
        · by_cases hs5 : s < 95 ^ m + 8 * 9 ^ m
          · have ha : cyclePhaseAlpha m s = (1 / 9 : ℝ) ^ m := by
              simp [cyclePhaseAlpha, hs1, hs2, hs3]
            have hnow : cyclePhaseX m s = vec3 (-1 / 2) 0
                (1 / 2 - ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m)) := by
              simp [cyclePhaseX, hs1, hs2, hs3, hs4, hs5]
            have hp : cyclePhaseP m s =
                vec3 (-1 / 2) 0 (-(((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m))) := by
              simp [cyclePhaseP, hs1, hs2, hs3, hs4, hs5]
            have hnext : cyclePhaseX m (s + 1) =
                vec3 (-1 / 2) 0 (1 / 2 - ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m) -
                  (1 / 9 : ℝ) ^ m / 2) := by
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs5) with hs5' | htop
              · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
                have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
                have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
                have hno4 : ¬ (s + 1 < 95 ^ m + 6 * 9 ^ m) := by omega
                simp only [cyclePhaseX, hno1, hno2, hno3, hno4, hs5', ↓reduceIte]
                have hj : s + 1 - (95 ^ m + 6 * 9 ^ m) =
                    (s - (95 ^ m + 6 * 9 ^ m)) + 1 := by omega
                rw [hj, Nat.cast_add, Nat.cast_one, one_div_pow]
                have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
                refine vec3_ext rfl rfl ?_
                field_simp [h9]; ring
              · have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
                have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
                have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
                have hno4 : ¬ (s + 1 < 95 ^ m + 6 * 9 ^ m) := by omega
                have hno5 : ¬ (s + 1 < 95 ^ m + 8 * 9 ^ m) := by omega
                simp only [cyclePhaseX, hno1, hno2, hno3, hno4, hno5, ↓reduceIte]
                have hj0 : s + 1 - (95 ^ m + 8 * 9 ^ m) = 0 := by omega
                have hjm : ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) = 2 * 9 ^ m - 1 := by
                  have : s - (95 ^ m + 6 * 9 ^ m) = 2 * 9 ^ m - 1 := by omega
                  have hle : 1 ≤ 2 * 9 ^ m := by
                    have : 1 ≤ 9 ^ m := Nat.one_le_pow _ _ (by omega); omega
                  rw [this, Nat.cast_sub hle]; push_cast; rfl
                rw [hj0, Nat.cast_zero, zero_div, zero_sub, hjm, one_div_pow]
                have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
                refine vec3_ext (by ring) rfl ?_
                field_simp [h9]; ring
            rw [hnext, hnow, hp, ha, vec3_add_smul_sub]
            refine vec3_ext (by ring) (by ring) (by ring)
          · have ha : cyclePhaseAlpha m s = (1 / 9 : ℝ) ^ m := by
              simp [cyclePhaseAlpha, hs1, hs2, hs3]
            have hnow : cyclePhaseX m s = vec3
                (((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m) - 1 / 2) 0 (-1 / 2) := by
              simp [cyclePhaseX, hs1, hs2, hs3, hs4, hs5]
            have hp : cyclePhaseP m s =
                vec3 (((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m)) 0 (-1 / 2) := by
              simp [cyclePhaseP, hs1, hs2, hs3, hs4, hs5]
            have hnext : cyclePhaseX m (s + 1) =
                vec3 (((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * 9 ^ m) - 1 / 2 +
                  (1 / 9 : ℝ) ^ m / 2) 0 (-1 / 2) := by
              have hno1 : ¬ (s + 1 < 95 ^ m) := by omega
              have hno2 : ¬ (s + 1 < 95 ^ m + 9 ^ m) := by omega
              have hno3 : ¬ (s + 1 < 95 ^ m + 5 * 9 ^ m) := by omega
              have hno4 : ¬ (s + 1 < 95 ^ m + 6 * 9 ^ m) := by omega
              have hno5 : ¬ (s + 1 < 95 ^ m + 8 * 9 ^ m) := by omega
              simp only [cyclePhaseX, hno1, hno2, hno3, hno4, hno5, ↓reduceIte]
              have hj : s + 1 - (95 ^ m + 8 * 9 ^ m) = (s - (95 ^ m + 8 * 9 ^ m)) + 1 := by omega
              rw [hj, Nat.cast_add, Nat.cast_one, one_div_pow]
              have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
              refine vec3_ext ?_ rfl rfl
              field_simp [h9]; ring
            rw [hnext, hnow, hp, ha, vec3_add_smul_sub]
            refine vec3_ext (by ring) (by ring) (by ring)

private lemma cyclePhaseP_mem_box (m s : ℕ) (hs : s < cycleLen m) :
    cyclePhaseP m s ∈ cell13Box := by
  rw [mem_cell13Box_iff]
  intro d
  by_cases hs1 : s < 95 ^ m
  · simp only [cyclePhaseP, hs1, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hx_b : |embedCurve (gridStream m s) d| ≤ 1 / 2 := by
      have h0 : |embedCurve (gridStream m s) 0| ≤ 1 / 2 := by
        simp only [embedCurve_apply_0]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg (gridStream m s) 0],
          by linarith [curvePhi_le_one (gridStream m s) 0]⟩
      have h1 : |embedCurve (gridStream m s) 1| ≤ 1 / 2 := by
        simp only [embedCurve_apply_1]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg (gridStream m s) 1],
          by linarith [curvePhi_le_one (gridStream m s) 1]⟩
      have h2 : |embedCurve (gridStream m s) 2| ≤ 1 / 2 := by
        simp only [embedCurve_apply_2]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg (gridStream m s) 2],
          by linarith [curvePhi_le_one (gridStream m s) 2]⟩
      fin_cases d; exacts [by simpa using h0, by simpa using h1, by simpa using h2]
    have hstep_d : |embedCurve (gridStream m (s + 1)) d - embedCurve (gridStream m s) d| ≤
        (1 / 9 : ℝ) ^ m / 2 := by
      have h0 : |embedCurve (gridStream m (s + 1)) 0 - embedCurve (gridStream m s) 0| ≤
          (1 / 9 : ℝ) ^ m / 2 := by
        have hg := gridStream_step_le m s hs1 0
        simp only [embedCurve_apply_0, ← sub_div, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h1 : |embedCurve (gridStream m (s + 1)) 1 - embedCurve (gridStream m s) 1| ≤
          (1 / 9 : ℝ) ^ m / 2 := by
        have hg := gridStream_step_le m s hs1 1
        simp only [embedCurve_apply_1, ← sub_div, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h2 : |embedCurve (gridStream m (s + 1)) 2 - embedCurve (gridStream m s) 2| ≤
          (1 / 9 : ℝ) ^ m / 2 := by
        have hg := gridStream_step_le m s hs1 2
        simp only [embedCurve_apply_2,
          show ∀ a b : ℝ, (a / 2 - 1 / 2) - (b / 2 - 1 / 2) = (a - b) / 2 by intro a b; ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      fin_cases d; exacts [by simpa using h0, by simpa using h1, by simpa using h2]
    have hmul :
        |(9 : ℝ) ^ m * (embedCurve (gridStream m (s + 1)) d - embedCurve (gridStream m s) d)| ≤
          1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (9 : ℝ) ^ m * |embedCurve (gridStream m (s + 1)) d - embedCurve (gridStream m s) d|
          ≤ (9 : ℝ) ^ m * ((1 / 9 : ℝ) ^ m / 2) := mul_le_mul_of_nonneg_left hstep_d (by positivity)
        _ = 1 / 2 := by rw [one_div, inv_pow]; field_simp [(by positivity : (9 : ℝ) ^ m ≠ 0)]
    exact (abs_add_le _ _).trans (by linarith)
  · by_cases hs2 : s < 95 ^ m + 9 ^ m
    · simp only [cyclePhaseP, hs1, hs2, ↓reduceIte]
      have hj : ((s - 95 ^ m : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 / 2 := by
        have hlt : ((s - 95 ^ m : ℕ) : ℝ) ≤ 9 ^ m := by
          exact_mod_cast (by omega : s - 95 ^ m ≤ 9 ^ m)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hj0 : 0 ≤ ((s - 95 ^ m : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) := by positivity
      fin_cases d
      · simp only [Fin.zero_eta, Fin.isValue, vec3_apply_0]; norm_num
      · simp only [Fin.mk_one, Fin.isValue, vec3_apply_1]; norm_num
      · simp only [Fin.reduceFinMk, vec3_apply_2]
        rw [abs_le]; constructor <;> linarith
    · by_cases hs3 : s < 95 ^ m + 5 * 9 ^ m
      · simp only [cyclePhaseP, hs1, hs2, hs3, ↓reduceIte]
        fin_cases d <;> simp <;> norm_num
      · by_cases hs4 : s < 95 ^ m + 6 * 9 ^ m
        · simp only [cyclePhaseP, hs1, hs2, hs3, hs4, ↓reduceIte]
          have hj : ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 / 2 := by
            have hlt : ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) ≤ 9 ^ m := by
              exact_mod_cast (by omega : s - (95 ^ m + 5 * 9 ^ m) ≤ 9 ^ m)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hj0 : 0 ≤ ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) := by positivity
          fin_cases d
          · simp only [Fin.zero_eta, Fin.isValue, vec3_apply_0]; norm_num
          · simp only [Fin.mk_one, Fin.isValue, vec3_apply_1, abs_neg]
            rw [abs_le]; constructor <;> linarith
          · simp only [Fin.reduceFinMk, vec3_apply_2]; norm_num
        · by_cases hs5 : s < 95 ^ m + 8 * 9 ^ m
          · simp only [cyclePhaseP, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
            have hj : ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 := by
              have hlt : ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) ≤ 2 * 9 ^ m := by
                exact_mod_cast (by omega : s - (95 ^ m + 6 * 9 ^ m) ≤ 2 * 9 ^ m)
              rw [div_le_one (by positivity)]; linarith
            have hj0 : 0 ≤ ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) := by
              positivity
            fin_cases d
            · simp only [Fin.zero_eta, Fin.isValue, vec3_apply_0]; norm_num
            · simp only [Fin.mk_one, Fin.isValue, vec3_apply_1, abs_zero]; norm_num
            · simp only [Fin.reduceFinMk, vec3_apply_2, abs_neg]
              rw [abs_le]; constructor <;> linarith
          · simp only [cyclePhaseP, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
            have hj : ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 / 2 := by
              have hlt : ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) ≤ 9 ^ m := by
                have := hs; dsimp [cycleLen] at this
                exact_mod_cast (by omega : s - (95 ^ m + 8 * 9 ^ m) ≤ 9 ^ m)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have hj0 : 0 ≤ ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) := by
              positivity
            fin_cases d
            · simp only [Fin.zero_eta, Fin.isValue, vec3_apply_0]
              rw [abs_le]; constructor <;> linarith
            · simp only [Fin.mk_one, Fin.isValue, vec3_apply_1, abs_zero]; norm_num
            · simp only [Fin.reduceFinMk, vec3_apply_2]; norm_num

private lemma cyclePhase_subproblem (m s : ℕ) (hs : s < cycleLen m) :
    IsGFWSubproblemSol cell13Gradf cell13G (cyclePhaseX m s) (cyclePhaseP m s) := by
  have hp_mem : cyclePhaseP m s ∈ cell13Box := cyclePhaseP_mem_box m s hs
  have hp_dom : cell13G (cyclePhaseP m s) ≠ ⊤ := (cell13G_eq_zero_iff _).2 hp_mem
  have hp_val : (cell13G (cyclePhaseP m s)).toReal = 0 := cell13G_toReal_of_mem hp_mem
  refine ⟨hp_dom, fun q hq ↦ ?_⟩
  have hq_mem : q ∈ cell13Box := (cell13G_eq_zero_iff _).1 hq
  have hq_val : (cell13G q).toReal = 0 := cell13G_toReal_of_mem hq_mem
  rw [hp_val, hq_val, add_zero, add_zero]
  by_cases hs1 : s < 95 ^ m
  · have hg0 : cell13Gradf (cyclePhaseX m s) = 0 := by
      simp [cyclePhaseX, hs1, cell13Gradf_on_K0]
    rw [hg0, inner_zero_left, inner_zero_left]
  · by_cases hs2 : s < 95 ^ m + 9 ^ m
    · have hz : ((s - 95 ^ m : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        have hlt : ((s - 95 ^ m : ℕ) : ℝ) ≤ 9 ^ m := by
          exact_mod_cast (by omega : s - 95 ^ m ≤ 9 ^ m)
        exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
      have hg0 : cell13Gradf (cyclePhaseX m s) = 0 := by
        simp only [cyclePhaseX, hs1, hs2, ↓reduceIte]
        exact cell13Gradf_on_Ktop hz
      rw [hg0, inner_zero_left, inner_zero_left]
    · by_cases hs3 : s < 95 ^ m + 5 * 9 ^ m
      · have hx : cyclePhaseX m s =
            vec3 ((3 * (9 ^ m : ℝ)) / (2 * (9 ^ m : ℝ) + (s - (95 ^ m + 9 ^ m) : ℕ)) - 1)
              (1 / 2) (1 / 2) := by simp [cyclePhaseX, hs1, hs2, hs3]
        have hp : cyclePhaseP m s = vec3 (-1) (1 / 2) (1 / 2) := by
          simp [cyclePhaseP, hs1, hs2, hs3]
        rw [hx, hp, cell13Gradf_on_bridge, real_inner_smul_left, real_inner_smul_left,
          inner_e3Zero, inner_e3Zero, vec3_apply_0]
        have hq0 : -1 ≤ q 0 := (abs_le.1 ((mem_cell13Box_iff q).1 hq_mem 0)).1
        exact mul_le_mul_of_nonneg_left hq0 (psiDeriv_nonneg _)
      · by_cases hs4 : s < 95 ^ m + 6 * 9 ^ m
        · have hy : (1 / 2 - ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ))) ∈
              Set.Icc (0 : ℝ) (1 / 2) := by
            have hlt : ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) ≤ 9 ^ m := by
              exact_mod_cast (by omega : s - (95 ^ m + 5 * 9 ^ m) ≤ 9 ^ m)
            have hle : ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            exact ⟨by linarith, by linarith [(by positivity :
              0 ≤ ((s - (95 ^ m + 5 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)))]⟩
          have hxK1 : cyclePhaseX m s ∈ K1 := by
            simp only [cyclePhaseX, hs1, hs2, hs3, hs4, ↓reduceIte]
            exact mem_K1_horiz hy
          rw [cell13Gradf_on_K1 hxK1, inner_zero_left, inner_zero_left]
        · by_cases hs5 : s < 95 ^ m + 8 * 9 ^ m
          · have hz : (1 / 2 - ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ))) ∈
                Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
              have hlt : ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) ≤ 2 * 9 ^ m := by
                exact_mod_cast (by omega : s - (95 ^ m + 6 * 9 ^ m) ≤ 2 * 9 ^ m)
              have hle : ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              exact ⟨by linarith, by linarith [(by positivity :
                0 ≤ ((s - (95 ^ m + 6 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)))]⟩
            have hxK1 : cyclePhaseX m s ∈ K1 := by
              simp only [cyclePhaseX, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
              exact mem_K1_vert hz
            rw [cell13Gradf_on_K1 hxK1, inner_zero_left, inner_zero_left]
          · have ht : (1 / 2 - ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ))) ∈
                Set.Icc (0 : ℝ) (1 / 2) := by
              have hlt : ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) ≤ 9 ^ m := by
                have := hs; dsimp [cycleLen] at this
                exact_mod_cast (by omega : s - (95 ^ m + 8 * 9 ^ m) ≤ 9 ^ m)
              have hle : ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              exact ⟨by linarith, by linarith [(by positivity :
                0 ≤ ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ)))]⟩
            have hx_eq : cyclePhaseX m s =
                vec3 (-(1 / 2 - ((s - (95 ^ m + 8 * 9 ^ m) : ℕ) : ℝ) / (2 * (9 ^ m : ℝ))))
                  0 (-1 / 2) := by
              simp only [cyclePhaseX, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
              congr 1; ring
            rw [hx_eq, cell13Gradf_on_K2 ht, inner_zero_left, inner_zero_left]

/-- **Theorem 1 Cell (1, 3) unconditional asymptotic counterexample** (`arXiv:2110.14759v2`,
Section 4.1, lines 417 & 427): for convex regularizer `σ_g = 0` (`g = charIndicator [-1, 1]^3`)
and diminishing non-summable stepsizes `0 < α_k`, `α_k → 0`, `∑ α_k = ∞`, the generalized
Frank-Wolfe trajectory can satisfy all standing hypotheses with bounded-below composite objective
while `S(x^(k)) ≥ 1` infinitely often (so `S(x^(k)) ↛ 0`) and `(x^(k))` admits a non-stationary
cluster point in `dom g`. -/
theorem theorem1_cell13_asymptotic_counterexample :
    ∃ (domf : Set E3) (Lf : ℝ) (f : E3 → ℝ) (gradf : E3 → E3) (g : E3 → EReal)
      (x p : ℕ → E3) (α : ℕ → ℝ),
      IsGFWAssumptions domf Lf 0 f gradf g ∧
      IsGFWTrajectory gradf g x p α ∧
      (∀ k, 0 < α k) ∧
      Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop ∧
      (∃ Fstar : ℝ, ∀ z, g z ≠ ⊤ → Fstar ≤ TauCeti.compositeObj f g z) ∧
      ¬ Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) ∧
      (∀ N : ℕ, ∃ k ≥ N, (1 : ℝ) ≤ condGradNorm gradf g (x k) (p k)) ∧
      (∃ xStar ∈ {z | g z ≠ ⊤},
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar)) ∧
        ¬ -gradf xStar ∈ TauCeti.subdifferential (innerₗ E3) g xStar) := by
  refine ⟨Metric.ball 0 3, cell13Lf, cell13F, cell13Gradf, cell13G, cexX, cexP, cexAlpha,
    isGFWAssumptions_cell13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun k ↦ ?_⟩
    · have hc0 : cycleIndex 0 = (0, 0) := by
        simpa [cycleStart] using cycleIndex_eq_of (cycleLen_pos 0)
      have hx0 : cexX 0 = vec3 0 0 (-1 / 2) := by
        dsimp [cexX]; rw [hc0, cyclePhaseX_zero]
      change cell13G (cexX 0) ≠ ⊤
      rw [cell13G_eq_zero_iff, hx0, mem_cell13Box_iff]
      intro d; fin_cases d <;> simp; norm_num
    · rcases cycleIndex_spec k with ⟨hs, hk⟩
      have hsub : IsGFWSubproblemSol cell13Gradf cell13G (cexX k) (cexP k) := by
        dsimp [cexX, cexP]; exact cyclePhase_subproblem _ _ hs
      have hα_pos : 0 < cexAlpha k := by
        dsimp only [cexAlpha, cyclePhaseAlpha]
        split_ifs <;> positivity
      have hα_le : cexAlpha k ≤ 1 := by
        dsimp only [cexAlpha, cyclePhaseAlpha]
        split_ifs
        · exact pow_le_one₀ (by norm_num) (by norm_num)
        · exact pow_le_one₀ (by norm_num) (by norm_num)
        · have hge1 : (1 : ℝ) ≤ 2 * (9 ^ (cycleIndex k).1 : ℝ) +
              ((cycleIndex k).2 - (95 ^ (cycleIndex k).1 + 9 ^ (cycleIndex k).1) : ℕ) + 1 := by
            have : (1 : ℝ) ≤ 9 ^ (cycleIndex k).1 := by
              exact_mod_cast Nat.one_le_pow _ _ (by omega)
            linarith [(by positivity : (0 : ℝ) ≤ ((cycleIndex k).2 -
              (95 ^ (cycleIndex k).1 + 9 ^ (cycleIndex k).1) : ℕ))]
          exact div_le_one_of_le₀ hge1 (by positivity)
        · exact pow_le_one₀ (by norm_num) (by norm_num)
      have hstep : cexX (k + 1) = cexX k + cexAlpha k • (cexP k - cexX k) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs) with hs1 | htop
        · have hk1 : k + 1 = cycleStart (cycleIndex k).1 + ((cycleIndex k).2 + 1) := by omega
          have hidx : cycleIndex (k + 1) = ((cycleIndex k).1, (cycleIndex k).2 + 1) := by
            rw [hk1]; exact cycleIndex_eq_of hs1
          dsimp only [cexX, cexP, cexAlpha]
          rw [hidx]
          exact cyclePhaseX_step _ _ hs
        · have hk1 : k + 1 = cycleStart ((cycleIndex k).1 + 1) + 0 := by
            calc k + 1 = cycleStart (cycleIndex k).1 + ((cycleIndex k).2 + 1) := by omega
              _ = cycleStart (cycleIndex k).1 + (cycleIndex k).2.succ := by
                  rw [Nat.succ_eq_add_one]
              _ = cycleStart ((cycleIndex k).1 + 1) + 0 := by
                  rw [cycleStart, add_zero, htop]
          have hidx : cycleIndex (k + 1) = ((cycleIndex k).1 + 1, 0) := by
            rw [hk1]; exact cycleIndex_eq_of (cycleLen_pos _)
          dsimp only [cexX, cexP, cexAlpha]
          rw [hidx, cyclePhaseX_zero, ← cyclePhaseX_end (cycleIndex k).1, ← htop]
          exact cyclePhaseX_step _ _ hs
      exact ⟨hsub, ⟨hα_pos.le, hα_le⟩, hstep⟩
  · intro k
    dsimp only [cexAlpha, cyclePhaseAlpha]
    split_ifs <;> positivity
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 9 : ℝ) < 1)
    refine ⟨cycleStart M, fun k hk ↦ ?_⟩
    have hm_le : M ≤ (cycleIndex k).1 := by
      by_contra hlt
      have hm1 : (cycleIndex k).1 + 1 ≤ M := Nat.lt_of_not_ge hlt
      have hlt2 : k < cycleStart ((cycleIndex k).1 + 1) := by
        have := (cycleIndex_spec k).1
        have := (cycleIndex_spec k).2
        rw [cycleStart]; omega
      have hle2 : cycleStart ((cycleIndex k).1 + 1) ≤ cycleStart M :=
        cycleStart_strictMono.monotone hm1
      omega
    have hα_pos : 0 < cexAlpha k := by
      dsimp only [cexAlpha, cyclePhaseAlpha]; split_ifs <;> positivity
    have hα_le : cexAlpha k ≤ (1 / 9 : ℝ) ^ M := by
      have hle_m : cexAlpha k ≤ (1 / 9 : ℝ) ^ (cycleIndex k).1 := by
        dsimp only [cexAlpha, cyclePhaseAlpha]
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · have hge : (9 ^ (cycleIndex k).1 : ℝ) ≤ 2 * (9 ^ (cycleIndex k).1 : ℝ) +
              ((cycleIndex k).2 - (95 ^ (cycleIndex k).1 + 9 ^ (cycleIndex k).1) : ℕ) + 1 := by
            linarith [(by positivity : (0 : ℝ) ≤ (9 ^ (cycleIndex k).1 : ℝ)),
              (by positivity : (0 : ℝ) ≤ ((cycleIndex k).2 -
                (95 ^ (cycleIndex k).1 + 9 ^ (cycleIndex k).1) : ℕ))]
          have h_eq : (1 / 9 : ℝ) ^ (cycleIndex k).1 = ((9 : ℝ) ^ (cycleIndex k).1)⁻¹ := by
            rw [← inv_pow]; norm_num
          rw [h_eq, one_div]
          exact inv_anti₀ (by positivity) hge
        · exact le_rfl
      exact hle_m.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hα_pos.le]
    exact hα_le.trans_lt hM
  · rw [tendsto_atTop_atTop]; intro b
    obtain ⟨M, hM⟩ := exists_nat_gt b
    refine ⟨cycleStart M, fun k hk ↦ ?_⟩
    have hcycle_ge : ∀ m : ℕ, (m : ℝ) ≤ ∑ i ∈ Finset.range (cycleStart m), cexAlpha i := by
      intro m; induction m with
      | zero => simp [cycleStart]
      | succ m ih =>
        rw [cycleStart, Finset.sum_range_add]
        have hphase1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (cycleLen m), cexAlpha (cycleStart m + i) := by
          have hsub : Finset.range (95 ^ m) ⊆ Finset.range (cycleLen m) := by
            intro j hj; simp only [Finset.mem_range] at hj ⊢; dsimp [cycleLen]; omega
          have hpos_sum : ∑ j ∈ Finset.range (95 ^ m), cexAlpha (cycleStart m + j) ≤
              ∑ j ∈ Finset.range (cycleLen m), cexAlpha (cycleStart m + j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
              dsimp only [cexAlpha, cyclePhaseAlpha]; split_ifs <;> positivity
          have heq1 : ∑ j ∈ Finset.range (95 ^ m), cexAlpha (cycleStart m + j) =
              ((95 : ℝ) ^ m) * (1 / 9 : ℝ) ^ m := by
            have hterm : ∀ j ∈ Finset.range (95 ^ m),
                cexAlpha (cycleStart m + j) = (1 / 9 : ℝ) ^ m := fun j hj ↦ by
              have hj' : j < 95 ^ m := Finset.mem_range.1 hj
              have hlen : j < cycleLen m := by dsimp [cycleLen]; omega
              dsimp only [cexAlpha]
              rw [cycleIndex_eq_of hlen]
              simp [cyclePhaseAlpha, hj']
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
          have hge1 : (1 : ℝ) ≤ ((95 : ℝ) ^ m) * (1 / 9 : ℝ) ^ m := by
            rw [← mul_pow, show (95 : ℝ) * (1 / 9) = 95 / 9 by ring]
            exact one_le_pow₀ (by norm_num)
          linarith
        push_cast; linarith
    have hsum_mono : ∑ i ∈ Finset.range (cycleStart M), cexAlpha i ≤
        ∑ i ∈ Finset.range (k + 1), cexAlpha i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ by
        dsimp only [cexAlpha, cyclePhaseAlpha]; split_ifs <;> positivity
    linarith [hcycle_ge M]
  · obtain ⟨xMin, _, hxMin⟩ := exists_isMinOn_compositeObj
      isGFWAssumptions_cell13.semiConcave isGFWAssumptions_cell13.strongConvex
    exact ⟨TauCeti.compositeObj cell13F cell13G xMin, fun z hz ↦ hxMin z hz⟩
  · intro htend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (1 / 2) (by norm_num)
    let m := N
    let s := 95 ^ m + 2 * 9 ^ m
    have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
    have hs_len : s < cycleLen m := by dsimp [s, cycleLen]; omega
    let k := cycleStart m + s
    have hk_ge : N ≤ k :=
      (cycleStart_strictMono.id_le N).trans (Nat.le_add_right _ _)
    have hidx : cycleIndex k = (m, s) := cycleIndex_eq_of hs_len
    have hs1 : ¬ (s < 95 ^ m) := by dsimp [s]; omega
    have hs2 : ¬ (s < 95 ^ m + 9 ^ m) := by dsimp [s]; omega
    have hs3 : s < 95 ^ m + 5 * 9 ^ m := by dsimp [s]; omega
    have hjm : ((s - (95 ^ m + 9 ^ m) : ℕ) : ℝ) = 9 ^ m := by
      have : s - (95 ^ m + 9 ^ m) = 9 ^ m := by dsimp [s]; omega
      exact_mod_cast this
    have hx_val : cexX k = vec3 0 (1 / 2) (1 / 2) := by
      dsimp only [cexX]
      rw [hidx]; simp only [cyclePhaseX, hs1, hs2, hs3, ↓reduceIte, hjm]
      have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
      ext d; fin_cases d <;> simp; field_simp [h9]; ring
    have hp_val : cexP k = vec3 (-1) (1 / 2) (1 / 2) := by
      dsimp only [cexP]; rw [hidx]; simp [cyclePhaseP, hs1, hs2, hs3]
    have hx_mem : cexX k ∈ cell13Box := by
      rw [hx_val, mem_cell13Box_iff]; intro d; fin_cases d <;> simp <;> norm_num
    have hp_mem : cexP k ∈ cell13Box := by
      rw [hp_val, mem_cell13Box_iff]; intro d; fin_cases d <;> simp <;> norm_num
    have hS : condGradNorm cell13Gradf cell13G (cexX k) (cexP k) = 2 := by
      rw [condGradNorm_apply, hx_val, hp_val, cell13Gradf_on_bridge,
        cell13G_toReal_of_mem (hx_val ▸ hx_mem),
        cell13G_toReal_of_mem (hp_val ▸ hp_mem),
        sub_zero, add_zero, real_inner_smul_left, inner_sub_right, inner_e3Zero, inner_e3Zero,
        psiDeriv_zero]
      simp
    have hbd := hN k hk_ge
    rw [Real.dist_eq, hS, sub_zero, abs_of_pos (by norm_num)] at hbd
    linarith
  · intro N
    let s := 95 ^ N + 2 * 9 ^ N
    have h9pos : 1 ≤ 9 ^ N := Nat.one_le_pow N 9 (by omega)
    have hs_len : s < cycleLen N := by dsimp [s, cycleLen]; omega
    let k := cycleStart N + s
    refine ⟨k, (cycleStart_strictMono.id_le N).trans (Nat.le_add_right _ _), ?_⟩
    have hidx : cycleIndex k = (N, s) := cycleIndex_eq_of hs_len
    have hs1 : ¬ (s < 95 ^ N) := by dsimp [s]; omega
    have hs2 : ¬ (s < 95 ^ N + 9 ^ N) := by dsimp [s]; omega
    have hs3 : s < 95 ^ N + 5 * 9 ^ N := by dsimp [s]; omega
    have hjm : ((s - (95 ^ N + 9 ^ N) : ℕ) : ℝ) = 9 ^ N := by
      have : s - (95 ^ N + 9 ^ N) = 9 ^ N := by dsimp [s]; omega
      exact_mod_cast this
    have hx_val : cexX k = vec3 0 (1 / 2) (1 / 2) := by
      dsimp only [cexX]
      rw [hidx]; simp only [cyclePhaseX, hs1, hs2, hs3, ↓reduceIte, hjm]
      have h9 : (9 ^ N : ℝ) ≠ 0 := by positivity
      ext d; fin_cases d <;> simp; field_simp [h9]; ring
    have hp_val : cexP k = vec3 (-1) (1 / 2) (1 / 2) := by
      dsimp only [cexP]; rw [hidx]; simp [cyclePhaseP, hs1, hs2, hs3]
    have hx_mem : cexX k ∈ cell13Box := by
      rw [hx_val, mem_cell13Box_iff]; intro d; fin_cases d <;> simp <;> norm_num
    have hp_mem : cexP k ∈ cell13Box := by
      rw [hp_val, mem_cell13Box_iff]; intro d; fin_cases d <;> simp <;> norm_num
    have hS : condGradNorm cell13Gradf cell13G (cexX k) (cexP k) = 2 := by
      rw [condGradNorm_apply, hx_val, hp_val, cell13Gradf_on_bridge,
        cell13G_toReal_of_mem (hx_val ▸ hx_mem),
        cell13G_toReal_of_mem (hp_val ▸ hp_mem),
        sub_zero, add_zero, real_inner_smul_left, inner_sub_right, inner_e3Zero, inner_e3Zero,
        psiDeriv_zero]
      simp
    linarith
  · let xStar : E3 := vec3 0 (1 / 2) (1 / 2)
    have hxStar_mem : xStar ∈ cell13Box := (mem_cell13Box_iff _).2 fun d ↦ by
      fin_cases d <;> simp [xStar] <;> norm_num
    have hxStar_dom : xStar ∈ {z | cell13G z ≠ ⊤} := (cell13G_eq_zero_iff _).2 hxStar_mem
    let φ : ℕ → ℕ := fun m ↦ cycleStart m + (95 ^ m + 2 * 9 ^ m)
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
      have h1 : 95 ^ m + 2 * 9 ^ m < cycleLen m := by dsimp [cycleLen]; omega
      have h2 : φ m < cycleStart (m + 1) := by
        dsimp [φ]; rw [cycleStart]; exact Nat.add_lt_add_left h1 _
      have h3 : cycleStart (m + 1) ≤ φ (m + 1) := Nat.le_add_right _ _
      exact h2.trans_le h3
    have hφ_val : ∀ m, cexX (φ m) = xStar := fun m ↦ by
      have h9pos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by omega)
      have hs_len : 95 ^ m + 2 * 9 ^ m < cycleLen m := by dsimp [cycleLen]; omega
      have hidx : cycleIndex (φ m) = (m, 95 ^ m + 2 * 9 ^ m) := cycleIndex_eq_of hs_len
      have hs1 : ¬ (95 ^ m + 2 * 9 ^ m < 95 ^ m) := by omega
      have hs2 : ¬ (95 ^ m + 2 * 9 ^ m < 95 ^ m + 9 ^ m) := by omega
      have hs3 : 95 ^ m + 2 * 9 ^ m < 95 ^ m + 5 * 9 ^ m := by omega
      have hjm : (((95 ^ m + 2 * 9 ^ m) - (95 ^ m + 9 ^ m) : ℕ) : ℝ) = 9 ^ m := by
        have : (95 ^ m + 2 * 9 ^ m) - (95 ^ m + 9 ^ m) = 9 ^ m := by omega
        exact_mod_cast this
      dsimp only [cexX, φ] at hidx ⊢
      rw [hidx]; simp only [cyclePhaseX, hs1, hs2, hs3, ↓reduceIte, hjm]
      have h9 : (9 ^ m : ℝ) ≠ 0 := by positivity
      ext d; fin_cases d <;> simp [xStar]; field_simp [h9]; ring
    refine ⟨xStar, hxStar_dom, ⟨φ, hφ_mono, by simp_rw [hφ_val]; exact tendsto_const_nhds⟩, ?_⟩
    intro hstat
    have hsub : IsGFWSubproblemSol cell13Gradf cell13G xStar (vec3 (-1) (1 / 2) (1 / 2)) := by
      have hp_mem : vec3 (-1) (1 / 2) (1 / 2) ∈ cell13Box := (mem_cell13Box_iff _).2 fun d ↦ by
        fin_cases d <;> simp <;> norm_num
      refine ⟨(cell13G_eq_zero_iff _).2 hp_mem, fun q hq ↦ ?_⟩
      have hq_mem : q ∈ cell13Box := (cell13G_eq_zero_iff _).1 hq
      rw [cell13G_toReal_of_mem hp_mem, cell13G_toReal_of_mem hq_mem, add_zero, add_zero]
      rw [show xStar = vec3 0 (1 / 2) (1 / 2) from rfl, cell13Gradf_on_bridge,
        real_inner_smul_left, real_inner_smul_left, inner_e3Zero, inner_e3Zero, vec3_apply_0]
      exact mul_le_mul_of_nonneg_left (abs_le.1 ((mem_cell13Box_iff q).1 hq_mem 0)).1
        (psiDeriv_nonneg _)
    have hS0 : condGradNorm cell13Gradf cell13G xStar (vec3 (-1) (1 / 2) (1 / 2)) = 0 :=
      (condGradNorm_eq_zero_iff_stationary
        isGFWAssumptions_cell13.strongConvex.ne_bot hxStar_dom hsub).2 hstat
    have hS2 : condGradNorm cell13Gradf cell13G xStar (vec3 (-1) (1 / 2) (1 / 2)) = 2 := by
      have hp_mem : vec3 (-1) (1 / 2) (1 / 2) ∈ cell13Box := (mem_cell13Box_iff _).2 fun d ↦ by
        fin_cases d <;> simp <;> norm_num
      rw [condGradNorm_apply, show xStar = vec3 0 (1 / 2) (1 / 2) from rfl, cell13Gradf_on_bridge,
        cell13G_toReal_of_mem hxStar_mem, cell13G_toReal_of_mem hp_mem,
        sub_zero, add_zero, real_inner_smul_left, inner_sub_right, inner_e3Zero, inner_e3Zero,
        psiDeriv_zero]
      simp
    linarith

/-! ### Sharp positive sufficient condition: empty interior of stationary objective values -/

/-- Set of composite objective values attained at stationary points `z ∈ dom g` with
`-gradf z ∈ ∂g(z)`. -/
@[expose]
def stationaryValues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (g : E → EReal) : Set ℝ :=
  (fun z ↦ TauCeti.compositeObj f g z) ''
    {z | g z ≠ ⊤ ∧ -gradf z ∈ TauCeti.subdifferential (innerₗ E) g z}

/-- Definitional unfolding of `stationaryValues`. -/
theorem stationaryValues_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (g : E → EReal) :
    stationaryValues f gradf g =
      (fun z ↦ TauCeti.compositeObj f g z) ''
        {z | g z ≠ ⊤ ∧ -gradf z ∈ TauCeti.subdifferential (innerₗ E) g z} := rfl

private lemma bdd_gradf_and_f_on_dom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) :
    (∃ G : ℝ, 0 ≤ G ∧ ∀ z, g z ≠ ⊤ → ‖gradf z‖ ≤ G) ∧
      (∃ Bf : ℝ, 0 ≤ Bf ∧ ∀ z, g z ≠ ⊤ → |f z| ≤ Bf) := by
  have hgrad_comp : IsCompact (gradf '' {z | g z ≠ ⊤}) :=
    hg.isCompact_dom.image_of_continuousOn
      ((continuousOn_grad_of_isSemiConcave hf).mono hg.dom_subset)
  have hf_cont : ContinuousOn f {z | g z ≠ ⊤} := fun z hz ↦
    (hf.hasFDerivAt (hg.dom_subset hz)).continuousAt.continuousWithinAt
  have hf_comp : IsCompact (f '' {z | g z ≠ ⊤}) :=
    hg.isCompact_dom.image_of_continuousOn hf_cont
  obtain ⟨R, hR⟩ := hgrad_comp.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hf_comp.isBounded.subset_closedBall 0
  refine ⟨⟨max R 0, le_max_right _ _, fun z hz ↦ ?_⟩,
    ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩⟩
  · have hmem := hR ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  · have hmem := hB ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)

private lemma isClosed_stationaryValues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) :
    IsClosed (stationaryValues f gradf g) := by
  rw [← isSeqClosed_iff_isClosed]
  intro v_seq v hv_mem hv_lim
  have hv_ex : ∀ n, ∃ z, g z ≠ ⊤ ∧
      -gradf z ∈ TauCeti.subdifferential (innerₗ E) g z ∧
      TauCeti.compositeObj f g z = v_seq n := fun n ↦ by
    rcases hv_mem n with ⟨z, ⟨hz1, hz2⟩, hz3⟩
    exact ⟨z, hz1, hz2, hz3⟩
  choose z_seq hz_dom hz_stat hz_eq using hv_ex
  obtain ⟨zStar, hzStar_dom, φ, hφ_mono, hz_lim⟩ :=
    hg.isCompact_dom.tendsto_subseq hz_dom
  have hp_sol : ∀ n, IsGFWSubproblemSol gradf g (z_seq n) (z_seq n) := fun n ↦
    (isGFWSubproblemSol_iff_neg_mem_subdifferential hg.ne_bot).2 (hz_stat n)
  have hS0 : ∀ n, condGradNorm gradf g (z_seq n) (z_seq n) = 0 := fun n ↦ by
    simp [condGradNorm_apply]
  have hstatStar := isStationary_of_subseq_tendsto_condGradNorm hf hg hz_dom hp_sol hz_lim
    (by simp_rw [hS0]; exact tendsto_const_nhds)
  have hf_lim : Tendsto (fun j ↦ f (z_seq (φ j))) atTop (𝓝 (f zStar)) :=
    (hf.hasFDerivAt (hg.dom_subset hzStar_dom)).continuousAt.tendsto.comp hz_lim
  have hg_lim_val : Tendsto (fun j ↦ (g (z_seq (φ j))).toReal) atTop (𝓝 (v - f zStar)) := by
    have hv_sub : Tendsto (fun j ↦ v_seq (φ j)) atTop (𝓝 v) :=
      hv_lim.comp hφ_mono.tendsto_atTop
    have heq : (fun j ↦ (g (z_seq (φ j))).toReal) =
        fun j ↦ v_seq (φ j) - f (z_seq (φ j)) := by
      ext j; rw [← hz_eq (φ j), TauCeti.compositeObj_def]; ring
    rw [heq]; exact hv_sub.sub hf_lim
  have hg_lsc : (g zStar).toReal ≤ v - f zStar := by
    have hlsc := hg.lowerSemicontinuous zStar
    have hE : ∀ ε > 0, (g zStar).toReal - ε ≤ v - f zStar := fun ε hε ↦ by
      have hev : ∀ᶠ x in 𝓝 zStar, ((g zStar).toReal - ε : ℝ) < g x := by
        refine hlsc (((g zStar).toReal - ε : ℝ) : EReal) ?_
        change (((g zStar).toReal - ε : ℝ) : EReal) < g zStar
        calc (((g zStar).toReal - ε : ℝ) : EReal)
            < ((g zStar).toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
          _ = g zStar := EReal.coe_toReal hzStar_dom (hg.ne_bot zStar)
      have hevj : ∀ᶠ j in atTop, (g zStar).toReal - ε ≤ (g (z_seq (φ j))).toReal := by
        filter_upwards [hz_lim.eventually hev] with j hj
        exact_mod_cast (EReal.coe_lt_coe_iff.1
          (hj.trans_eq (EReal.coe_toReal (hz_dom (φ j)) (hg.ne_bot _)).symm)).le
      exact ge_of_tendsto hg_lim_val hevj
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [hE ε hε]
  have hg_usc : v - f zStar ≤ (g zStar).toReal := by
    have hle_j : ∀ j, (g (z_seq (φ j))).toReal ≤
        (g zStar).toReal + ⟪gradf (z_seq (φ j)), zStar - z_seq (φ j)⟫ := fun j ↦ by
      have hsub := hg.toReal_add_inner_add_sq_le (hz_stat (φ j)) hzStar_dom
      have hσ : 0 ≤ (σg / 2) * ‖zStar - z_seq (φ j)‖ ^ 2 := by
        have := hg.nonneg; positivity
      rw [inner_neg_left] at hsub; linarith
    have hgrad_lim : Tendsto (fun j ↦ gradf (z_seq (φ j))) atTop (𝓝 (gradf zStar)) :=
      (continuousAt_grad_of_isSemiConcave hf (hg.dom_subset hzStar_dom)).tendsto.comp hz_lim
    have hinner_lim : Tendsto (fun j ↦ ⟪gradf (z_seq (φ j)), zStar - z_seq (φ j)⟫) atTop (𝓝 0) := by
      have hsub : Tendsto (fun j ↦ zStar - z_seq (φ j)) atTop (𝓝 (zStar - zStar)) :=
        tendsto_const_nhds.sub hz_lim
      simpa using hgrad_lim.inner hsub
    exact le_of_tendsto_of_tendsto' hg_lim_val
      (by simpa using tendsto_const_nhds.add hinner_lim) hle_j
  have hF_eq : TauCeti.compositeObj f g zStar = v := by
    rw [TauCeti.compositeObj_def]; linarith
  exact ⟨zStar, ⟨hzStar_dom, hstatStar.2⟩, hF_eq⟩

private lemma bdd_traj_obj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g)
    {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α) :
    ∃ Fstar Fmax : ℝ, ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k) ∧
      TauCeti.compositeObj f g (x k) ≤ Fmax := by
  obtain ⟨xMin, hxMin_dom, hxMin⟩ := exists_isMinOn_compositeObj hf hg
  obtain ⟨⟨G, hG0, hG⟩, ⟨Bf, hBf0, hBf⟩⟩ := bdd_gradf_and_f_on_dom hf hg
  let Ω := Metric.diam {z | g z ≠ ⊤}
  have hΩ0 : 0 ≤ Ω := Metric.diam_nonneg
  let C : ℝ := Lf * Ω ^ 2 / 2
  have hC0 : 0 ≤ C := by have := hf.nonneg; positivity
  let M0 : ℝ := Bf + G * Ω + |(g xMin).toReal|
  let Fmax : ℝ := max (TauCeti.compositeObj f g (x 0)) (M0 + C)
  refine ⟨TauCeti.compositeObj f g xMin, Fmax,
    fun k ↦ ⟨hxMin _ (htraj.mem_dom hg.convex_dom k), ?_⟩⟩
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hstep := compositeObj_sub_succ_ge_nonsummable hf hg htraj k
    have hS_lb : TauCeti.compositeObj f g (x k) - M0 ≤ condGradNorm gradf g (x k) (p k) := by
      have hp_sol := htraj.sol k
      have hS_ge : ⟪gradf (x k), x k - xMin⟫ + (g (x k)).toReal - (g xMin).toReal ≤
          condGradNorm gradf g (x k) (p k) := by
        have hp_le := hp_sol.le hxMin_dom
        rw [condGradNorm_apply, inner_sub_right, inner_sub_right]
        linarith
      have hdist : ‖x k - xMin‖ ≤ Ω := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hg.isCompact_dom.isBounded
          (htraj.mem_dom hg.convex_dom k) hxMin_dom
      have hinner : -(G * Ω) ≤ ⟪gradf (x k), x k - xMin⟫ := by
        have hcs := abs_real_inner_le_norm (gradf (x k)) (x k - xMin)
        have hgm : ‖gradf (x k)‖ * ‖x k - xMin‖ ≤ G * Ω :=
          mul_le_mul (hG _ (htraj.mem_dom hg.convex_dom k)) hdist (norm_nonneg _) hG0
        linarith [(neg_le_abs _).trans hcs]
      have hf_k : f (x k) ≤ Bf :=
        (le_abs_self _).trans (hBf _ (htraj.mem_dom hg.convex_dom k))
      have hg_min : (g xMin).toReal ≤ |(g xMin).toReal| := le_abs_self _
      rw [TauCeti.compositeObj_def]
      dsimp only [M0]
      linarith
    have hα0 : 0 ≤ α k := (htraj.step_mem_Icc k).1
    have hα1 : α k ≤ 1 := (htraj.step_mem_Icc k).2
    have hF_step : TauCeti.compositeObj f g (x (k + 1)) ≤
        (1 - α k) * TauCeti.compositeObj f g (x k) + α k * (M0 + C) := by
      have hα_sq : α k ^ 2 ≤ α k := by nlinarith
      have hC_eq : Lf * Ω ^ 2 * α k ^ 2 / 2 = C * α k ^ 2 := by dsimp [C]; ring
      rw [hC_eq] at hstep
      have h1 : α k * (TauCeti.compositeObj f g (x k) - M0) ≤
          α k * condGradNorm gradf g (x k) (p k) := mul_le_mul_of_nonneg_left hS_lb hα0
      have h2 : C * α k ^ 2 ≤ C * α k := mul_le_mul_of_nonneg_left hα_sq hC0
      linarith
    calc TauCeti.compositeObj f g (x (k + 1))
        ≤ (1 - α k) * TauCeti.compositeObj f g (x k) + α k * (M0 + C) := hF_step
      _ ≤ (1 - α k) * Fmax + α k * Fmax :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0)
      _ = Fmax := by ring

private lemma condGradNorm_pos_on_strip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g)
    {c d : ℝ} (hdisj : Disjoint (Set.Icc c d) (stationaryValues f gradf g)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z p : E, g z ≠ ⊤ → IsGFWSubproblemSol gradf g z p →
      TauCeti.compositeObj f g z ∈ Set.Icc c d → δ ≤ condGradNorm gradf g z p := by
  by_contra hno
  push Not at hno
  choose z_seq p_seq hz_dom hp_sol hz_mem hS_lt using fun n : ℕ ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨zStar, hzStar_dom, φ, hφ_mono, hz_lim⟩ :=
    hg.isCompact_dom.tendsto_subseq hz_dom
  have hS_lim : Tendsto (fun j ↦ condGradNorm gradf g (z_seq (φ j)) (p_seq (φ j))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop |>.atTop_add tendsto_const_nhds))
      (fun j ↦ condGradNorm_nonneg (hz_dom (φ j)) (hp_sol (φ j)))
      (fun j ↦ (hS_lt (φ j)).le)
  have hstatStar := isStationary_of_subseq_tendsto_condGradNorm hf hg hz_dom hp_sol hz_lim hS_lim
  obtain ⟨G, _, hG⟩ := (bdd_gradf_and_f_on_dom hf hg).1
  have hg_lim : Tendsto (fun j ↦ (g (z_seq (φ j))).toReal) atTop (𝓝 (g zStar).toReal) := by
    have hupper : ∀ ε > 0, ∀ᶠ j in atTop, (g (z_seq (φ j))).toReal ≤ (g zStar).toReal + ε := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hS_lim (ε / 2) (by positivity)
      have hGpos : 0 < G + 1 := by
        have : 0 ≤ G := (norm_nonneg (gradf zStar)).trans (hG zStar hzStar_dom); linarith
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hz_lim ((ε / 2) / (G + 1)) (by positivity)
      rw [eventually_atTop]
      refine ⟨max N1 N2, fun j hj ↦ ?_⟩
      have hjS : condGradNorm gradf g (z_seq (φ j)) (p_seq (φ j)) < ε / 2 := by
        have h := hN1 j (le_trans (le_max_left _ _) hj)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg
          (condGradNorm_nonneg (hz_dom (φ j)) (hp_sol (φ j)))] at h
      have hjz : ‖z_seq (φ j) - zStar‖ < (ε / 2) / (G + 1) := by
        have h := hN2 j (le_trans (le_max_right _ _) hj)
        rwa [dist_eq_norm] at h
      have hge_inner : ⟪gradf (z_seq (φ j)), z_seq (φ j) - zStar⟫ +
          (g (z_seq (φ j))).toReal - (g zStar).toReal ≤
          condGradNorm gradf g (z_seq (φ j)) (p_seq (φ j)) := by
        have hp_le := (hp_sol (φ j)).le hzStar_dom
        rw [condGradNorm_apply, inner_sub_right, inner_sub_right]; linarith
      have hcs : |⟪gradf (z_seq (φ j)), z_seq (φ j) - zStar⟫| ≤ ε / 2 := by
        have h1 := abs_real_inner_le_norm (gradf (z_seq (φ j))) (z_seq (φ j) - zStar)
        have h2 : ‖gradf (z_seq (φ j))‖ * ‖z_seq (φ j) - zStar‖ ≤
            (G + 1) * ((ε / 2) / (G + 1)) :=
          mul_le_mul ((hG _ (hz_dom (φ j))).trans (by linarith)) hjz.le (norm_nonneg _) hGpos.le
        have h3 : (G + 1) * ((ε / 2) / (G + 1)) = ε / 2 := by field_simp [hGpos.ne']
        linarith
      linarith [(neg_le_abs _).trans hcs]
    have hlower : ∀ ε > 0, ∀ᶠ j in atTop, (g zStar).toReal - ε ≤ (g (z_seq (φ j))).toReal := by
      intro ε hε
      have hlsc := hg.lowerSemicontinuous zStar
      have hev : ∀ᶠ x in 𝓝 zStar, ((g zStar).toReal - ε : ℝ) < g x := by
        refine hlsc (((g zStar).toReal - ε : ℝ) : EReal) ?_
        change (((g zStar).toReal - ε : ℝ) : EReal) < g zStar
        calc (((g zStar).toReal - ε : ℝ) : EReal)
            < ((g zStar).toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
          _ = g zStar := EReal.coe_toReal hzStar_dom (hg.ne_bot zStar)
      filter_upwards [hz_lim.eventually hev] with j hj
      exact_mod_cast (EReal.coe_lt_coe_iff.1
        (hj.trans_eq (EReal.coe_toReal (hz_dom (φ j)) (hg.ne_bot _)).symm)).le
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu := hupper (ε / 2) (by positivity)
    have hl := hlower (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := (hu.and hl).exists_forall_of_atTop
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN j hj
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hf_lim : Tendsto (fun j ↦ f (z_seq (φ j))) atTop (𝓝 (f zStar)) :=
    (hf.hasFDerivAt (hg.dom_subset hzStar_dom)).continuousAt.tendsto.comp hz_lim
  have hF_lim : Tendsto (fun j ↦ TauCeti.compositeObj f g (z_seq (φ j))) atTop
      (𝓝 (TauCeti.compositeObj f g zStar)) := by
    simp_rw [TauCeti.compositeObj_def]; exact hf_lim.add hg_lim
  have hF_mem : TauCeti.compositeObj f g zStar ∈ Set.Icc c d :=
    isClosed_Icc.mem_of_tendsto hF_lim (Eventually.of_forall fun j ↦ hz_mem (φ j))
  exact hdisj.notMem_of_mem_left hF_mem ⟨zStar, ⟨hzStar_dom, hstatStar.2⟩, rfl⟩

/-- **Sharp sufficient condition for Cell `(1, 3)` full-sequence convergence**: under
`IsSemiConcaveAssumption domf Lf f gradf` and `IsStrongConvexRegAssumption domf σg g` in any real
inner product space `E`, if the set `stationaryValues f gradf g` of stationary objective values has
empty interior in `ℝ`, then along every generalized Frank-Wolfe trajectory with diminishing
non-summable stepsizes (`α k → 0`, `∑ α k = ∞`), the composite objective sequence
`(TauCeti.compositeObj f g (x k))` converges and `condGradNorm gradf g (x k) (p k) → 0`. -/
theorem tendsto_condGradNorm_zero_of_empty_interior_stationaryValues {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g)
    (hempty : interior (stationaryValues f gradf g) = ∅)
    {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop) :
    (∃ Flim : ℝ, Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim)) ∧
      Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  obtain ⟨Fstar, Fmax, hF_bd⟩ := bdd_traj_obj hf hg htraj
  let Fseq : ℕ → ℝ := fun k ↦ TauCeti.compositeObj f g (x k)
  have hF_low : ∀ k, Fstar ≤ Fseq k := fun k ↦ (hF_bd k).1
  have hF_high : ∀ k, Fseq k ≤ Fmax := fun k ↦ (hF_bd k).2
  have hbu_le : IsBoundedUnder (· ≤ ·) atTop Fseq := Filter.isBoundedUnder_of ⟨Fmax, hF_high⟩
  have hbu_ge : IsBoundedUnder (· ≥ ·) atTop Fseq := Filter.isBoundedUnder_of ⟨Fstar, hF_low⟩
  let a : ℝ := liminf Fseq atTop
  let b : ℝ := limsup Fseq atTop
  have hab : a ≤ b := liminf_le_limsup hbu_le hbu_ge
  have ha_eq_b : a = b := by
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    have hopen : IsOpen (Set.Ioo a b \ stationaryValues f gradf g) :=
      isOpen_Ioo.sdiff (isClosed_stationaryValues hf hg)
    have hne_open : (Set.Ioo a b \ stationaryValues f gradf g).Nonempty := by
      by_contra hempty_diff
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty_diff
      have hsub : Set.Ioo a b ⊆ interior (stationaryValues f gradf g) :=
        interior_maximal hempty_diff isOpen_Ioo
      rw [hempty, Set.subset_empty_iff] at hsub
      have hmem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      rw [hsub] at hmem; exact hmem
    obtain ⟨m₀, hm₀⟩ := hne_open
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen m₀ hm₀
    let c := m₀ - r / 2
    let d := m₀ + r / 2
    have hcd : c < d := by dsimp [c, d]; linarith
    have hIcc_sub : Set.Icc c d ⊆ Set.Ioo a b \ stationaryValues f gradf g := fun z hz ↦ by
      dsimp [c, d] at hz
      exact hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2, hr_pos])
    have hac : a < c := (hIcc_sub (left_mem_Icc.2 hcd.le)).1.1
    have hdb : d < b := (hIcc_sub (right_mem_Icc.2 hcd.le)).1.2
    have hdisj : Disjoint (Set.Icc c d) (stationaryValues f gradf g) :=
      Set.disjoint_left.2 fun z hz hst ↦ (hIcc_sub hz).2 hst
    obtain ⟨δ, hδ_pos, hδ⟩ := condGradNorm_pos_on_strip hf hg hdisj
    let C : ℝ := Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 / 2
    have hC0 : 0 ≤ C := by have := hf.nonneg; positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hα_zero)
      (min (δ / (C + 1)) ((d - c) / (2 * (C + 1))))
      (lt_min (by positivity) (by positivity))
    have hinv : ∀ k ≥ K, Fseq k ≤ d → Fseq (k + 1) ≤ d := fun k hk hle ↦ by
      have hαk_bd := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (htraj.step_mem_Icc k).1] at hαk_bd
      have hstep := compositeObj_sub_succ_ge_nonsummable hf hg htraj k
      have hCeq : Lf * Metric.diam {z | g z ≠ ⊤} ^ 2 * α k ^ 2 / 2 = C * α k ^ 2 := by
        dsimp [C]; ring
      rw [hCeq] at hstep
      change α k * condGradNorm gradf g (x k) (p k) - C * α k ^ 2 ≤ Fseq k - Fseq (k + 1) at hstep
      by_cases hkc : c ≤ Fseq k
      · have hS_ge : δ ≤ condGradNorm gradf g (x k) (p k) :=
          hδ (x k) (p k) (htraj.mem_dom hg.convex_dom k) (htraj.sol k) ⟨hkc, hle⟩
        have hCα : C * α k ≤ δ := by
          have h1 : α k ≤ δ / (C + 1) := hαk_bd.le.trans (min_le_left _ _)
          have h2 : C * α k ≤ (C + 1) * α k := mul_le_mul_of_nonneg_right (by linarith)
            (htraj.step_mem_Icc k).1
          have h3 : (C + 1) * α k ≤ (C + 1) * (δ / (C + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h4 : (C + 1) * (δ / (C + 1)) = δ := by field_simp [(by linarith : C + 1 ≠ 0)]
          linarith
        have hnonneg : 0 ≤ α k * condGradNorm gradf g (x k) (p k) - C * α k ^ 2 := by
          have h1 : C * α k ^ 2 = α k * (C * α k) := by ring
          rw [h1, ← mul_sub]
          exact mul_nonneg (htraj.step_mem_Icc k).1 (by linarith)
        linarith
      · have hCα2 : C * α k ^ 2 < d - c := by
          have hα1 : α k ≤ 1 := (htraj.step_mem_Icc k).2
          have h1 : α k < (d - c) / (2 * (C + 1)) := hαk_bd.trans_le (min_le_right _ _)
          have h2 : C * α k ^ 2 ≤ (C + 1) * α k := by
            have hsq : α k ^ 2 ≤ α k := by nlinarith [(htraj.step_mem_Icc k).1]
            exact (mul_le_mul_of_nonneg_left hsq hC0).trans
              (mul_le_mul_of_nonneg_right (by linarith) (htraj.step_mem_Icc k).1)
          have h3 : (C + 1) * ((d - c) / (2 * (C + 1))) = (d - c) / 2 := by
            field_simp [(by linarith : C + 1 ≠ 0)]
          have h4 : (C + 1) * α k < (C + 1) * ((d - c) / (2 * (C + 1))) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
          linarith
        have hS0 : 0 ≤ α k * condGradNorm gradf g (x k) (p k) :=
          mul_nonneg (htraj.step_mem_Icc k).1
            (condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k))
        linarith
    have hk₀ : ∃ k₀ ≥ K, Fseq k₀ ≤ d := by
      have hev : ∃ᶠ k in atTop, Fseq k < d :=
        frequently_lt_of_liminf_lt hbu_le.isCoboundedUnder_flip (hac.trans hcd)
      obtain ⟨k₀, hk₀_lt, hk₀_ge⟩ := (hev.and_eventually (eventually_ge_atTop K)).exists
      exact ⟨k₀, hk₀_ge, hk₀_lt.le⟩
    obtain ⟨k₀, hk₀_ge, hk₀_le⟩ := hk₀
    have hall : ∀ n : ℕ, Fseq (k₀ + n) ≤ d := fun n ↦ by
      induction n with
      | zero => simpa using hk₀_le
      | succ n ih => exact hinv (k₀ + n) (by omega) ih
    have hev_le : ∀ᶠ k in atTop, Fseq k ≤ d := by
      rw [eventually_atTop]
      exact ⟨k₀, fun k hk ↦ by rw [show k = k₀ + (k - k₀) by omega]; exact hall _⟩
    have hsup_le : b ≤ d := limsup_le_of_le hbu_ge.isCoboundedUnder_le hev_le
    linarith
  have hF_lim : Tendsto Fseq atTop (𝓝 b) :=
    tendsto_of_liminf_eq_limsup ha_eq_b rfl hbu_le hbu_ge
  exact ⟨⟨b, hF_lim⟩,
    tendsto_condGradNorm_zero_of_nonsummable_diminishing_convergent_obj hf hg htraj hα_zero hα_div
      hF_low hF_lim⟩

end Papers.arxiv_2110_14759

end
