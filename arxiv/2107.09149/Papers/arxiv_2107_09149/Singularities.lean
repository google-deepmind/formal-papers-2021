module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.Poles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularities of $Q_k(X_m)$ and the Quadratic Recursion for $B(k, m)$

This module formalizes Proposition 4.3 (`\label{P:Q_k^m_singularities}`) and Proposition 4.4
(`\label{P:Bkm_recursion}`) of Azam and Richmond (`arXiv:2107.09149v1`), establishing the exact
pole order $2k$ and positive leading residue $B(k, m) > 0$ of $Q_k(X_m)$ at $x = 1$, strict
dominance of the pole at $x = 1$ over all complex singularities $z \neq 1$ for $k \ge 2$ (and for
$k = 1, m = 0$), punctured-neighborhood limit formulas, and the quadratic recursion for $B(k, m)$,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».ratFuncMap_singleVarRatFunc`,
  `Papers.«arxiv-2107.09149».ratFuncMap_singleVarSummandRir`: scalar-field extension invariance of
  $Q_k(X_m)$ and $R_{i, r}(X_m)$.
- `Papers.«arxiv-2107.09149».poleResidueB`, `Papers.«arxiv-2107.09149».poleResidueBRat`:
  leading pole constant $B(k, m) = \lim_{x \to 1} (1 - x)^{2k} Q_k(X_m)$ over `ℝ` and `ℚ`, with
  `poleResidueB_zero_left`, `poleResidueB_one_left`, `poleResidueB_pos`, and
  `tendsto_poleResidueB`.
- `Papers.«arxiv-2107.09149».poleOrderAt_singleVarRatFunc_one`,
  `Papers.«arxiv-2107.09149».isRegularAt_linFactor_pow_singleVarRatFunc`,
  `Papers.«arxiv-2107.09149».poleOrderAt_singleVarSummandRir_one`,
  `Papers.«arxiv-2107.09149».poleOrderAt_singleVarRatFunc_one_root_of_unity`: Proposition 4.3(1)
  exact pole order $2k$ and positive residue at $x = 1$, plus pole order $2$ of $Q_1(X_m)$ at
  every $(m + 1)$-st root of unity.
- `Papers.«arxiv-2107.09149».poleOrderAt_singleVarRatFunc_le`,
  `Papers.«arxiv-2107.09149».poleOrderAt_singleVarRatFunc_lt_of_ne_one`,
  `Papers.«arxiv-2107.09149».poleOrderAt_singleVarRatFunc_lt_of_two_le`: Proposition 4.3(2)
  bounding all complex poles $z \neq 1$ strictly below $2k$ when $k \ge 2$ (or $k = 1, m = 0$).
- `Papers.«arxiv-2107.09149».tendsto_first_summand_eq_zero`,
  `Papers.«arxiv-2107.09149».tendsto_singleVarSummandRir`,
  `Papers.«arxiv-2107.09149».poleResidueB_recursion`: Proposition 4.4 limit evaluation of each
  recursive summand and the quadratic recursion for $B(k, m)$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 4 (pp. 9–10, lines 643–659, `\label{P:Q_k^m_singularities}`):
  `poleOrderAt_singleVarRatFunc_one`, `isRegularAt_linFactor_pow_singleVarRatFunc`,
  `poleResidueB_pos`, `poleOrderAt_singleVarRatFunc_one_root_of_unity`,
  `poleOrderAt_singleVarRatFunc_lt_of_ne_one`, `poleOrderAt_singleVarRatFunc_lt_of_two_le`.
- Section 4 (p. 10, lines 664–689, `\label{P:Bkm_recursion}`, `\label{Eq:B_km_recursion}`):
  `poleResidueB`, `tendsto_poleResidueB`, `tendsto_first_summand_eq_zero`,
  `tendsto_singleVarSummandRir`, `poleResidueB_recursion`.

## Formalization notes

- In the proof of Proposition 4.3(2) (line 657), the auxiliary display for $Q_2(X_m)$ writes
  $(1 - x)^2$ instead of $(1 - x^{m+1})^2$ in the denominator
  (`erratum_singleVarRatFunc_two_display_ne` in `Poles.lean`). Using the exact formula
  `singleVarRatFunc_two`, coprimality of $m + 1$ and $m + 2$ shows that at every $z \neq 1$ at
  most one of $1 - z^{m+1}$ and $1 - z^{m+2}$ vanishes, so the pole order of $Q_2(X_m)$ at
  $z \neq 1$ is still at most $3 < 4$, leaving Proposition 4.3(2) intact.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries

namespace Papers.arxiv_2107_09149

/-! ### 1. Scalar-Field Extension Invariance of $Q_k(X_m)$ and $R_{i, r}(X_m)$ -/

/-- `ratFuncMap φ` commutes with `singleVarRatFunc` across any field homomorphism `φ : K →+* L`. -/
@[simp, grind =]
theorem ratFuncMap_singleVarRatFunc {K L : Type*} [Field K] [Field L] (φ : K →+* L) (k m : ℕ) :
    ratFuncMap φ (singleVarRatFunc K k m) = singleVarRatFunc L k m := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [singleVarRatFunc_recursion_general K hk m,
        singleVarRatFunc_recursion_general L hk m]
      simp only [map_add, map_div₀, map_mul, map_sum, ratFuncMap_algebraMap, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
      congr 1
      · congr 2
        · split_ifs <;> simp
        · exact ih (k - 1) (by omega) m
      · refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
        have hir : i < r := Finset.mem_range.mp hi
        rw [singleVarSummandRir_def, singleVarSummandRir_def]
        simp only [map_div₀, map_mul, ratFuncMap_algebraMap, Polynomial.map_sub,
          Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
          ih (k - r) (by omega) (r + m), ih i (by omega) m]

/-- `ratFuncMap φ` commutes with `singleVarSummandRir` across any `φ : K →+* L`. -/
@[simp, grind =]
theorem ratFuncMap_singleVarSummandRir {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (k m i r : ℕ) :
    ratFuncMap φ (singleVarSummandRir K k m i r) = singleVarSummandRir L k m i r := by
  rw [singleVarSummandRir_def, singleVarSummandRir_def]
  simp only [map_div₀, map_mul, ratFuncMap_algebraMap, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, ratFuncMap_singleVarRatFunc]

/-! ### 2. Leading Pole Constant $B(k, m)$ and Proposition 4.3(1) -/

/-- Leading pole residue constant
$$B(k, m) := \bigl((1 - X)^{2k} \cdot Q_k(X_m)\bigr)\big|_{X = 1} \in \mathbb{R}.$$ -/
noncomputable def poleResidueB (k m : ℕ) : ℝ :=
  ratEvalAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1

/-- Definitional unfolding of `poleResidueB`. -/
theorem poleResidueB_def (k m : ℕ) :
    poleResidueB k m = ratEvalAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1 := rfl

/-- Rational counterpart of `poleResidueB` evaluated in `RatFunc ℚ`. -/
noncomputable def poleResidueBRat (k m : ℕ) : ℚ :=
  ratEvalAt (linFactor ℚ 1 ^ (2 * k) * singleVarRatFunc ℚ k m) 1

/-- Definitional unfolding of `poleResidueBRat`. -/
theorem poleResidueBRat_def (k m : ℕ) :
    poleResidueBRat k m = ratEvalAt (linFactor ℚ 1 ^ (2 * k) * singleVarRatFunc ℚ k m) 1 := rfl

/-- Casting `poleResidueBRat k m` from `ℚ` to `ℝ` yields `poleResidueB k m`. -/
@[simp, grind =]
theorem cast_poleResidueBRat (k m : ℕ) : (poleResidueBRat k m : ℝ) = poleResidueB k m := by
  change algebraMap ℚ ℝ (ratEvalAt (linFactor ℚ 1 ^ (2 * k) * singleVarRatFunc ℚ k m) 1) = _
  rw [← ratEvalAt_ratFuncMap (algebraMap ℚ ℝ), map_mul, map_pow, ratFuncMap_linFactor,
    ratFuncMap_singleVarRatFunc, map_one, poleResidueB_def]

/-- Base value $B(0, m) = 1$ for all `m : ℕ`. -/
@[simp, grind =]
theorem poleResidueB_zero_left (m : ℕ) : poleResidueB 0 m = 1 := by
  simp [poleResidueB_def]

/-- Rational base value $B_{\mathbb{Q}}(0, m) = 1$ for all `m : ℕ`. -/
@[simp, grind =]
theorem poleResidueBRat_zero_left (m : ℕ) : poleResidueBRat 0 m = 1 := by
  simp [poleResidueBRat_def]

private noncomputable def firstSummandSingleVar (K : Type*) [Field K] (k m : ℕ) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (if k = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
      singleVarRatFunc K (k - 1) m) /
    algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m))

private theorem scaled_firstSummandSingleVar_eq {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    linFactor ℝ 1 ^ (2 * k - 1) * firstSummandSingleVar ℝ k m =
      algebraMap ℝ[X] (RatFunc ℝ) (if k = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
        (linFactor ℝ 1 / algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ (k + m))) *
        (linFactor ℝ 1 ^ (2 * (k - 1)) * singleVarRatFunc ℝ (k - 1) m) := by
  rw [firstSummandSingleVar, show 2 * k - 1 = 1 + 2 * (k - 1) by omega, pow_add, pow_one]
  ring

private theorem scaled_singleVarSummandRir_eq (k m i r : ℕ) :
    linFactor ℝ 1 ^ (2 * (k - r) + 2 * i + 2) * singleVarSummandRir ℝ k m i r =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ (k + m)) *
        (linFactor ℝ 1 / algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ (k + m))) *
        (linFactor ℝ 1 / algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ (r + m))) *
        (linFactor ℝ 1 ^ (2 * (k - r)) * singleVarRatFunc ℝ (k - r) (r + m)) *
        (linFactor ℝ 1 ^ (2 * i) * singleVarRatFunc ℝ i m) := by
  rw [singleVarSummandRir_def,
    show 2 * (k - r) + 2 * i + 2 = 1 + 1 + 2 * (k - r) + 2 * i by omega,
    pow_add, pow_add, pow_add, pow_one]
  ring

private theorem poleOrder_pos_and_recursion_core (k : ℕ) :
    (∀ m : ℕ,
      poleOrderAt (singleVarRatFunc ℝ k m) 1 = 2 * k ∧
      IsRegularAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1 ∧
      0 < poleResidueB k m) ∧
    (1 ≤ k → ∀ m : ℕ,
      poleResidueB k m =
        ∑ r ∈ Finset.Icc 1 k,
          poleResidueB (k - r) (r + m) * poleResidueB (r - 1) m /
            (((m + k : ℝ)) * ((m + r : ℝ)))) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨fun m ↦ ?_, fun h ↦ absurd h (by decide)⟩
      simp [poleResidueB_def]
    · have hstep : ∀ m : ℕ,
          (poleOrderAt (singleVarRatFunc ℝ k m) 1 = 2 * k ∧
            IsRegularAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1 ∧
            0 < poleResidueB k m) ∧
          poleResidueB k m =
            ∑ r ∈ Finset.Icc 1 k,
              poleResidueB (k - r) (r + m) * poleResidueB (r - 1) m /
                (((m + k : ℝ)) * ((m + r : ℝ))) := fun m ↦ by
        classical
        let pairs : Finset ((r : ℕ) × ℕ) := (Finset.Icc 1 k).sigma fun r ↦ Finset.range r
        let idx : Finset (Option ((r : ℕ) × ℕ)) :=
          insert none (pairs.image Option.some)
        let term : Option ((r : ℕ) × ℕ) → RatFunc ℝ := fun o ↦
          match o with
          | none => firstSummandSingleVar ℝ k m
          | some p => singleVarSummandRir ℝ k m p.2 p.1
        have hF_eq : singleVarRatFunc ℝ k m = ∑ o ∈ idx, term o := by
          rw [singleVarRatFunc_recursion_general ℝ hk m,
            Finset.sum_insert (by simp : none ∉ pairs.image Option.some),
            Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h), Finset.sum_sigma']
          rfl
        have hfirst_reg_val :
            IsRegularAt (linFactor ℝ 1 ^ (2 * k - 1) * firstSummandSingleVar ℝ k m) 1 ∧
            ratEvalAt (linFactor ℝ 1 ^ (2 * k - 1) * firstSummandSingleVar ℝ k m) 1 =
              poleResidueB (k - 1) m / (k + m : ℝ) := by
          obtain ⟨hdiv_reg, hdiv_val⟩ :=
            isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := k + m) (by omega)
          obtain ⟨_, hprev_reg, _⟩ := (ih (k - 1) (by omega)).1 m
          set pnum : ℝ[X] := if k = 1 then Polynomial.X ^ (m + 1) else Polynomial.X
          have hpnum_ev : pnum.eval 1 = 1 := by dsimp only [pnum]; split_ifs <;> simp
          have hreg12 := isRegularAt_mul (isRegularAt_algebraMap pnum 1) hdiv_reg
          rw [scaled_firstSummandSingleVar_eq hk m]
          refine ⟨isRegularAt_mul hreg12 hprev_reg, ?_⟩
          rw [ratEvalAt_mul hreg12 hprev_reg,
            ratEvalAt_mul (isRegularAt_algebraMap pnum 1) hdiv_reg,
            ratEvalAt_algebraMap, hpnum_ev, one_mul, hdiv_val, Nat.cast_add,
            ← poleResidueB_def, one_div_mul_eq_div]
        have hfirst_pos :
            0 < ratEvalAt (linFactor ℝ 1 ^ (2 * k - 1) * firstSummandSingleVar ℝ k m) 1 := by
          rw [hfirst_reg_val.2]
          have hBpos := ((ih (k - 1) (by omega)).1 m).2.2
          have hden_pos : (0 : ℝ) < (k + m : ℝ) := by positivity
          exact div_pos hBpos hden_pos
        have hfirst_ord : poleOrderAt (firstSummandSingleVar ℝ k m) 1 = 2 * k - 1 :=
          poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero hfirst_reg_val.1 hfirst_pos.ne'
        have hpair_reg_val : ∀ p ∈ pairs,
            IsRegularAt
              (linFactor ℝ 1 ^ (2 * (k - p.1) + 2 * p.2 + 2) *
                singleVarSummandRir ℝ k m p.2 p.1) 1 ∧
            ratEvalAt
              (linFactor ℝ 1 ^ (2 * (k - p.1) + 2 * p.2 + 2) *
                singleVarSummandRir ℝ k m p.2 p.1) 1 =
              poleResidueB (k - p.1) (p.1 + m) * poleResidueB p.2 m /
                (((k + m : ℝ)) * ((p.1 + m : ℝ))) := fun p hp ↦ by
          obtain ⟨hr, hi⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
          have hir : p.2 < p.1 := Finset.mem_range.mp hi
          obtain ⟨hdiv1_reg, hdiv1_val⟩ :=
            isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := k + m) (by omega)
          obtain ⟨hdiv2_reg, hdiv2_val⟩ :=
            isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := p.1 + m)
              (by omega)
          obtain ⟨_, hreg_kr, _⟩ := (ih (k - p.1) (by omega)).1 (p.1 + m)
          obtain ⟨_, hreg_i, _⟩ := (ih p.2 (by omega)).1 m
          have hregA := isRegularAt_algebraMap ((Polynomial.X : ℝ[X]) ^ (k + m)) 1
          have hreg1 := isRegularAt_mul hregA hdiv1_reg
          have hreg2 := isRegularAt_mul hreg1 hdiv2_reg
          have hreg3 := isRegularAt_mul hreg2 hreg_kr
          rw [scaled_singleVarSummandRir_eq]
          refine ⟨isRegularAt_mul hreg3 hreg_i, ?_⟩
          rw [ratEvalAt_mul hreg3 hreg_i, ratEvalAt_mul hreg2 hreg_kr,
            ratEvalAt_mul hreg1 hdiv2_reg, ratEvalAt_mul hregA hdiv1_reg,
            ratEvalAt_algebraMap, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
            hdiv1_val, hdiv2_val, Nat.cast_add, Nat.cast_add,
            ← poleResidueB_def, ← poleResidueB_def]
          field_simp
        have hpair_pos : ∀ p ∈ pairs,
            0 < ratEvalAt
              (linFactor ℝ 1 ^ (2 * (k - p.1) + 2 * p.2 + 2) *
                singleVarSummandRir ℝ k m p.2 p.1) 1 := fun p hp ↦ by
          obtain ⟨hr, hi⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
          have hir : p.2 < p.1 := Finset.mem_range.mp hi
          rw [(hpair_reg_val p hp).2]
          have hB1 := ((ih (k - p.1) (by omega)).1 (p.1 + m)).2.2
          have hB2 := ((ih p.2 (by omega)).1 m).2.2
          have hd1 : (0 : ℝ) < (k + m : ℝ) := by positivity
          have hd2 : (0 : ℝ) < (p.1 + m : ℝ) := by positivity
          exact div_pos (mul_pos hB1 hB2) (mul_pos hd1 hd2)
        have hpair_ord : ∀ p ∈ pairs,
            poleOrderAt (singleVarSummandRir ℝ k m p.2 p.1) 1 =
              2 * (k - p.1) + 2 * p.2 + 2 := fun p hp ↦
          poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero
            (hpair_reg_val p hp).1 (hpair_pos p hp).ne'
        have hidx_ne : idx.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
        have hterm_pos : ∀ o ∈ idx,
            0 < ratEvalAt (linFactor ℝ 1 ^ poleOrderAt (term o) 1 * term o) 1 := fun o ho ↦ by
          rcases Finset.mem_insert.mp ho with rfl | hmem
          · dsimp only [term]; rwa [hfirst_ord]
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
            change 0 < ratEvalAt
              (linFactor ℝ 1 ^ poleOrderAt (singleVarSummandRir ℝ k m p.2 p.1) 1 *
                singleVarSummandRir ℝ k m p.2 p.1) 1
            rw [hpair_ord p hp]
            exact hpair_pos p hp
        have hsup_eq : idx.sup' hidx_ne (fun o ↦ poleOrderAt (term o) 1) = 2 * k := by
          apply le_antisymm
          · refine Finset.sup'_le hidx_ne _ fun o ho ↦ ?_
            rcases Finset.mem_insert.mp ho with rfl | hmem
            · dsimp only [term]; rw [hfirst_ord]; omega
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
              obtain ⟨hr, hi⟩ := Finset.mem_sigma.mp hp
              have hrk := (Finset.mem_Icc.mp hr).2
              have hir := Finset.mem_range.mp hi
              change poleOrderAt (singleVarSummandRir ℝ k m p.2 p.1) 1 ≤ 2 * k
              rw [hpair_ord p hp]; omega
          · have hp0 : (⟨1, 0⟩ : (r : ℕ) × ℕ) ∈ pairs :=
              Finset.mem_sigma.mpr
                ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, Finset.mem_range.mpr zero_lt_one⟩
            have ho0 : Option.some (⟨1, 0⟩ : (r : ℕ) × ℕ) ∈ idx :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some hp0)
            have hval0 : poleOrderAt (term (Option.some ⟨1, 0⟩)) 1 = 2 * k := by
              change poleOrderAt (singleVarSummandRir ℝ k m 0 1) 1 = 2 * k
              rw [hpair_ord ⟨1, 0⟩ hp0]; dsimp; omega
            rw [← hval0]
            exact Finset.le_sup' (fun o ↦ poleOrderAt (term o) 1) ho0
        obtain ⟨hF_ord, hG_reg, hG_pos, hG_sum⟩ :=
          poleOrderAt_sum_eq_sup'_of_pos hidx_ne term 1 hterm_pos
        rw [hsup_eq, ← hF_eq] at hF_ord hG_reg hG_pos hG_sum
        rw [← poleResidueB_def] at hG_pos hG_sum
        refine ⟨⟨hF_ord, hG_reg, hG_pos⟩, ?_⟩
        rw [hG_sum]
        have hfilt_eq : idx.filter (fun o ↦ poleOrderAt (term o) 1 = 2 * k) =
            (Finset.Icc 1 k).image (fun r ↦ Option.some (⟨r, r - 1⟩ : (r : ℕ) × ℕ)) := by
          ext o
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨ho, heq⟩
            rcases Finset.mem_insert.mp ho with rfl | hmem
            · dsimp only [term] at heq; rw [hfirst_ord] at heq; omega
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
              obtain ⟨hr, hi⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
              have hir := Finset.mem_range.mp hi
              change poleOrderAt (singleVarSummandRir ℝ k m p.2 p.1) 1 = 2 * k at heq
              rw [hpair_ord p hp] at heq
              have hip : p.2 = p.1 - 1 := by omega
              refine ⟨p.1, hr, ?_⟩
              congr 1; exact Sigma.ext rfl (heq_of_eq hip.symm)
          · rintro ⟨r, hr, rfl⟩
            obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
            have hpr : (⟨r, r - 1⟩ : (r : ℕ) × ℕ) ∈ pairs :=
              Finset.mem_sigma.mpr ⟨hr, Finset.mem_range.mpr (by dsimp; omega)⟩
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some hpr), ?_⟩
            change poleOrderAt (singleVarSummandRir ℝ k m (r - 1) r) 1 = 2 * k
            rw [hpair_ord ⟨r, r - 1⟩ hpr]; dsimp; omega
        rw [hfilt_eq, Finset.sum_image (fun r₁ _ r₂ _ h ↦ by
          have hs := Option.some.inj h; exact congrArg Sigma.fst hs)]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
        have hpr : (⟨r, r - 1⟩ : (r : ℕ) × ℕ) ∈ pairs :=
          Finset.mem_sigma.mpr ⟨hr, Finset.mem_range.mpr (by dsimp; omega)⟩
        change ratEvalAt
          (linFactor ℝ 1 ^ poleOrderAt (singleVarSummandRir ℝ k m (r - 1) r) 1 *
            singleVarSummandRir ℝ k m (r - 1) r) 1 = _
        rw [hpair_ord ⟨r, r - 1⟩ hpr, (hpair_reg_val ⟨r, r - 1⟩ hpr).2]
        dsimp
        ring
      exact ⟨fun m ↦ (hstep m).1, fun _ m ↦ (hstep m).2⟩

/-- `singleVarRatFunc ℝ k m` has a pole of exact order `2 * k` at `x = 1`. -/
@[simp, grind =]
theorem poleOrderAt_singleVarRatFunc_one (k m : ℕ) :
    poleOrderAt (singleVarRatFunc ℝ k m) 1 = 2 * k :=
  ((poleOrder_pos_and_recursion_core k).1 m).1

/-- Over `ℂ`, `singleVarRatFunc ℂ k m` also has pole order `2 * k` at `1`. -/
@[simp, grind =]
theorem poleOrderAt_singleVarRatFunc_complex_one (k m : ℕ) :
    poleOrderAt (singleVarRatFunc ℂ k m) 1 = 2 * k := by
  rw [← ratFuncMap_singleVarRatFunc (algebraMap ℝ ℂ) k m,
    show (1 : ℂ) = algebraMap ℝ ℂ 1 from (map_one _).symm,
    poleOrderAt_ratFuncMap, poleOrderAt_singleVarRatFunc_one]

/-- `(1 - X)^{2k} * Q_k(X_m)` is regular at `x = 1`. -/
theorem isRegularAt_linFactor_pow_singleVarRatFunc (k m : ℕ) :
    IsRegularAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1 :=
  ((poleOrder_pos_and_recursion_core k).1 m).2.1

/-- **Positivity of $B(k, m)$**: for all `k, m : ℕ`, `0 < poleResidueB k m`. -/
theorem poleResidueB_pos (k m : ℕ) : 0 < poleResidueB k m :=
  ((poleOrder_pos_and_recursion_core k).1 m).2.2

/-- Expanded form of `poleResidueB_pos`: `0 < ratEvalAt ((1 - X)^{2k} * Q_k(X_m)) 1`. -/
theorem ratEvalAt_linFactor_pow_singleVarRatFunc_pos (k m : ℕ) :
    0 < ratEvalAt (linFactor ℝ 1 ^ (2 * k) * singleVarRatFunc ℝ k m) 1 :=
  poleResidueB_pos k m

/-- Exact pole order `2 * (k - r) + 2 * i + 2` of `singleVarSummandRir ℝ k m i r` at `x = 1`
for `1 ≤ r ≤ k` and `i < r`. -/
theorem poleOrderAt_singleVarSummandRir_one {k m i r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hir : i < r) :
    poleOrderAt (singleVarSummandRir ℝ k m i r) 1 = 2 * (k - r) + 2 * i + 2 := by
  obtain ⟨hdiv1_reg, hdiv1_val⟩ :=
    isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := k + m) (by omega)
  obtain ⟨hdiv2_reg, hdiv2_val⟩ :=
    isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := r + m) (by omega)
  have hreg_kr := isRegularAt_linFactor_pow_singleVarRatFunc (k - r) (r + m)
  have hreg_i := isRegularAt_linFactor_pow_singleVarRatFunc i m
  have hregA := isRegularAt_algebraMap ((Polynomial.X : ℝ[X]) ^ (k + m)) 1
  have hreg1 := isRegularAt_mul hregA hdiv1_reg
  have hreg2 := isRegularAt_mul hreg1 hdiv2_reg
  have hreg3 := isRegularAt_mul hreg2 hreg_kr
  have hreg_tot : IsRegularAt
      (linFactor ℝ 1 ^ (2 * (k - r) + 2 * i + 2) * singleVarSummandRir ℝ k m i r) 1 := by
    rw [scaled_singleVarSummandRir_eq]
    exact isRegularAt_mul hreg3 hreg_i
  have hval : ratEvalAt
      (linFactor ℝ 1 ^ (2 * (k - r) + 2 * i + 2) * singleVarSummandRir ℝ k m i r) 1 =
      poleResidueB (k - r) (r + m) * poleResidueB i m / (((k + m : ℝ)) * ((r + m : ℝ))) := by
    rw [scaled_singleVarSummandRir_eq, ratEvalAt_mul hreg3 hreg_i, ratEvalAt_mul hreg2 hreg_kr,
      ratEvalAt_mul hreg1 hdiv2_reg, ratEvalAt_mul hregA hdiv1_reg,
      ratEvalAt_algebraMap, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      hdiv1_val, hdiv2_val, Nat.cast_add, Nat.cast_add, ← poleResidueB_def, ← poleResidueB_def]
    field_simp
  have hpos : 0 < ratEvalAt
      (linFactor ℝ 1 ^ (2 * (k - r) + 2 * i + 2) * singleVarSummandRir ℝ k m i r) 1 := by
    rw [hval]
    have hk : 1 ≤ k := hr1.trans hrk
    have hB1 := poleResidueB_pos (k - r) (r + m)
    have hB2 := poleResidueB_pos i m
    have hd1 : (0 : ℝ) < (k + m : ℝ) := by positivity
    have hd2 : (0 : ℝ) < (r + m : ℝ) := by positivity
    exact div_pos (mul_pos hB1 hB2) (mul_pos hd1 hd2)
  exact poleOrderAt_eq_of_isRegularAt_of_ratEvalAt_ne_zero hreg_tot hpos.ne'

/-- Scaled evaluation of `singleVarSummandRir ℝ k m i r` at `x = 1` at its exact pole order
`2 * (k - r) + 2 * i + 2`. -/
theorem ratEvalAt_linFactor_pow_singleVarSummandRir {k m i r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hir : i < r) :
    ratEvalAt (linFactor ℝ 1 ^ (2 * (k - r) + 2 * i + 2) * singleVarSummandRir ℝ k m i r) 1 =
      poleResidueB (k - r) (r + m) * poleResidueB i m / (((k + m : ℝ)) * ((r + m : ℝ))) := by
  obtain ⟨hdiv1_reg, hdiv1_val⟩ :=
    isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := k + m) (by omega)
  obtain ⟨hdiv2_reg, hdiv2_val⟩ :=
    isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := r + m) (by omega)
  have hreg_kr := isRegularAt_linFactor_pow_singleVarRatFunc (k - r) (r + m)
  have hreg_i := isRegularAt_linFactor_pow_singleVarRatFunc i m
  have hregA := isRegularAt_algebraMap ((Polynomial.X : ℝ[X]) ^ (k + m)) 1
  have hreg1 := isRegularAt_mul hregA hdiv1_reg
  have hreg2 := isRegularAt_mul hreg1 hdiv2_reg
  have hreg3 := isRegularAt_mul hreg2 hreg_kr
  rw [scaled_singleVarSummandRir_eq, ratEvalAt_mul hreg3 hreg_i, ratEvalAt_mul hreg2 hreg_kr,
    ratEvalAt_mul hreg1 hdiv2_reg, ratEvalAt_mul hregA hdiv1_reg,
    ratEvalAt_algebraMap, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    hdiv1_val, hdiv2_val, Nat.cast_add, Nat.cast_add, ← poleResidueB_def, ← poleResidueB_def]
  field_simp

/-- Quadratic recursion for the leading pole residue $B(k, m)$ (`1 ≤ k`, `m : ℕ`):
$$B(k, m) = \sum_{r=1}^k \frac{B(k - r, r + m) B(r - 1, m)}{(m + k)(m + r)}.$$ -/
theorem poleResidueB_recursion {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    poleResidueB k m =
      ∑ r ∈ Finset.Icc 1 k,
        poleResidueB (k - r) (r + m) * poleResidueB (r - 1) m /
          (((m + k : ℝ)) * ((m + r : ℝ))) :=
  (poleOrder_pos_and_recursion_core k).2 hk m

/-- Closed-form evaluation $B(1, m) = \frac{1}{(m + 1)^2}$. -/
@[simp, grind =]
theorem poleResidueB_one_left (m : ℕ) : poleResidueB 1 m = 1 / ((m + 1 : ℝ) ^ 2) := by
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [poleResidueB_recursion le_rfl m, hIcc, Finset.sum_singleton, Nat.sub_self,
    poleResidueB_zero_left, poleResidueB_zero_left, mul_one, Nat.cast_one, sq]

private theorem rootMultiplicity_pow_eq {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (n : ℕ) (z : K) : (p ^ n).rootMultiplicity z = n * p.rootMultiplicity z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih,
      Nat.succ_mul]

/-- At `k = 1`, $Q_1(X_m)$ has a pole of exact order `2` at every $(m + 1)$-st root of unity
`z ∈ ℂ` (`z ^ (m + 1) = 1`). -/
theorem poleOrderAt_singleVarRatFunc_one_root_of_unity {m : ℕ} {z : ℂ}
    (hz : z ^ (m + 1) = 1) :
    poleOrderAt (singleVarRatFunc ℂ 1 m) z = 2 := by
  set p : ℂ[X] := 1 - Polynomial.X ^ (m + 1)
  have hp_ne : p ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  set N : ℂ[X] := 2 * Polynomial.X ^ (m + 1) - Polynomial.X ^ (2 * m + 2)
  have hN_ev : N.eval z ≠ 0 := by
    have hz2 : z ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = (m + 1) * 2 by omega, pow_mul, hz, one_pow]
    simp only [N, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, hz, hz2]
    norm_num
  have hmul : singleVarRatFunc ℂ 1 m * algebraMap ℂ[X] (RatFunc ℂ) (p ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) N := by
    rw [singleVarRatFunc_one ℂ m]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hp2_ne)
  have hp_root : p.IsRoot z := by
    simp [p, Polynomial.IsRoot.def, hz]
  have hp_mult_ge : 1 ≤ p.rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr hp_root
  have hp_mult_le : p.rootMultiplicity z ≤ 1 :=
    rootMultiplicity_one_sub_X_pow_le_one (by omega) z
  have hp_mult : p.rootMultiplicity z = 1 := le_antisymm hp_mult_le hp_mult_ge
  rw [poleOrderAt_eq_rootMultiplicity_of_eval_ne_zero hp2_ne hN_ev hmul,
    rootMultiplicity_pow_eq hp_ne 2 z, hp_mult, mul_one]

/-! ### 3. Punctured-Neighborhood Limits for Proposition 4.4 -/

/-- Punctured-neighborhood limit characterization of $B(k, m)$:
$$\lim_{x \to 1,\, x \neq 1} (1 - x)^{2k} Q_k(X_m)(x) = B(k, m).$$ -/
theorem tendsto_poleResidueB (k m : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 - x) ^ (2 * k) * ratEvalAt (singleVarRatFunc ℝ k m) x)
      (nhdsWithin 1 {1}ᶜ) (nhds (poleResidueB k m)) := by
  rw [poleResidueB_def]
  exact tendsto_sub_pow_mul_ratEvalAt_nhdsWithin (poleOrderAt_singleVarRatFunc_one k m).le

/-- In the recursion for $Q_k(X_m)$ (`1 ≤ k`), the first summand scaled by `(1 - x)^{2k}` tends to
`0` as `x → 1` (`x ≠ 1`), since its pole at `x = 1` has order `2k - 1 < 2k`. -/
theorem tendsto_first_summand_eq_zero {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 - x) ^ (2 * k) *
        ratEvalAt
          ((algebraMap ℝ[X] (RatFunc ℝ)
              (if k = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
              singleVarRatFunc ℝ (k - 1) m) /
            algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ (k + m))) x)
      (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
  change Filter.Tendsto
    (fun x : ℝ ↦ (1 - x) ^ (2 * k) * ratEvalAt (firstSummandSingleVar ℝ k m) x) _ _
  obtain ⟨hdiv_reg, _⟩ :=
    isRegularAt_and_ratEvalAt_linFactor_div_one_sub_X_pow (K := ℝ) (m := k + m) (by omega)
  have hprev_reg := isRegularAt_linFactor_pow_singleVarRatFunc (k - 1) m
  have hreg_2k1 : IsRegularAt (linFactor ℝ 1 ^ (2 * k - 1) * firstSummandSingleVar ℝ k m) 1 := by
    rw [scaled_firstSummandSingleVar_eq hk m]
    exact isRegularAt_mul
      (isRegularAt_mul (isRegularAt_algebraMap _ 1) hdiv_reg) hprev_reg
  have hle : poleOrderAt (firstSummandSingleVar ℝ k m) 1 ≤ 2 * k - 1 :=
    (poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul _ 1 (2 * k - 1)).mpr hreg_2k1
  have hlt : poleOrderAt (firstSummandSingleVar ℝ k m) 1 < 2 * k := by omega
  have hzero := (isRegularAt_and_ratEvalAt_eq_zero_of_poleOrderAt_lt hlt).2
  rw [← hzero]
  exact tendsto_sub_pow_mul_ratEvalAt_nhdsWithin hlt.le

/-- Punctured-neighborhood limit of $(1 - x)^{2k} R_{i, r}(X_m)(x)$ as $x \to 1$ ($x \neq 1$) for
`1 ≤ r ≤ k` and `i < r`: equals $\frac{B(k - r, r + m) B(r - 1, m)}{(k + m)(r + m)}$ when
`r = i + 1`, and `0` when `r > i + 1`. -/
theorem tendsto_singleVarSummandRir {k m i r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (hir : i < r) :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 - x) ^ (2 * k) * ratEvalAt (singleVarSummandRir ℝ k m i r) x)
      (nhdsWithin 1 {1}ᶜ)
      (nhds (if r = i + 1 then
          poleResidueB (k - r) (r + m) * poleResidueB (r - 1) m /
            (((k + m : ℝ)) * ((r + m : ℝ)))
        else 0)) := by
  have hord := poleOrderAt_singleVarSummandRir_one (m := m) hr1 hrk hir
  have hle : poleOrderAt (singleVarSummandRir ℝ k m i r) 1 ≤ 2 * k := by omega
  have hlim := tendsto_sub_pow_mul_ratEvalAt_nhdsWithin hle
  split_ifs with hri
  · have h2k : 2 * k = 2 * (k - r) + 2 * i + 2 := by omega
    have hi_eq : i = r - 1 := by omega
    have hev : ratEvalAt (linFactor ℝ 1 ^ (2 * k) * singleVarSummandRir ℝ k m i r) 1 =
        poleResidueB (k - r) (r + m) * poleResidueB (r - 1) m /
          (((k + m : ℝ)) * ((r + m : ℝ))) := by
      rw [h2k, ratEvalAt_linFactor_pow_singleVarSummandRir (m := m) hr1 hrk hir, hi_eq]
    rwa [hev] at hlim
  · have hlt : poleOrderAt (singleVarSummandRir ℝ k m i r) 1 < 2 * k := by omega
    rwa [(isRegularAt_and_ratEvalAt_eq_zero_of_poleOrderAt_lt hlt).2] at hlim

/-! ### 4. Proposition 4.3(2): Strict Dominance of the Pole at $x = 1$ -/

private theorem poleOrderAt_add_le {K : Type*} [Field K] (f g : RatFunc K) (a : K) :
    poleOrderAt (f + g) a ≤ max (poleOrderAt f a) (poleOrderAt g a) := by
  rw [poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul, mul_add]
  exact isRegularAt_add
    ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul f a _).mp (le_max_left _ _))
    ((poleOrderAt_le_iff_isRegularAt_linFactor_pow_mul g a _).mp (le_max_right _ _))

private theorem poleOrderAt_div_algebraMap_le {K : Type*} [Field K] (f : RatFunc K) {q : K[X]}
    (hq : q ≠ 0) (a : K) :
    poleOrderAt (f / algebraMap K[X] (RatFunc K) q) a ≤
      poleOrderAt f a + q.rootMultiplicity a := by
  have hrew : f / algebraMap K[X] (RatFunc K) q =
      f * (algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) q) := by
    rw [map_one, div_eq_mul_one_div]
  rw [hrew]
  refine (poleOrderAt_mul_le _ _ a).trans (Nat.add_le_add_left ?_ _)
  exact poleOrderAt_le_of_mul_eq_algebraMap hq
    (div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hq)) a

private theorem poleOrderAt_singleVarRatFunc_one_le (m : ℕ) (z : ℂ) :
    poleOrderAt (singleVarRatFunc ℂ 1 m) z ≤ 2 := by
  set p : ℂ[X] := 1 - Polynomial.X ^ (m + 1)
  have hp_ne : p ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  have hmul : singleVarRatFunc ℂ 1 m * algebraMap ℂ[X] (RatFunc ℂ) (p ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) (2 * Polynomial.X ^ (m + 1) - Polynomial.X ^ (2 * m + 2)) := by
    rw [singleVarRatFunc_one ℂ m]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hp2_ne)
  have hle := poleOrderAt_le_of_mul_eq_algebraMap hp2_ne hmul z
  rw [rootMultiplicity_pow_eq hp_ne 2 z] at hle
  have h1 : p.rootMultiplicity z ≤ 1 :=
    rootMultiplicity_one_sub_X_pow_le_one (K := ℂ) (m := m + 1) (by omega) z
  omega

private theorem poleOrderAt_singleVarRatFunc_one_zero_lt {z : ℂ} (hz : z ≠ 1) :
    poleOrderAt (singleVarRatFunc ℂ 1 0) z < 2 := by
  set p : ℂ[X] := 1 - Polynomial.X ^ (0 + 1)
  have hp_ne : p ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  have hmul : singleVarRatFunc ℂ 1 0 * algebraMap ℂ[X] (RatFunc ℂ) (p ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) (2 * Polynomial.X ^ (0 + 1) - Polynomial.X ^ (2 * 0 + 2)) := by
    rw [singleVarRatFunc_one ℂ 0]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hp2_ne)
  have hle := poleOrderAt_le_of_mul_eq_algebraMap hp2_ne hmul z
  have hnot_root : ¬ p.IsRoot z := by
    simp only [p, zero_add, pow_one, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    exact sub_ne_zero.mpr hz.symm
  rw [rootMultiplicity_pow_eq hp_ne 2 z, Polynomial.rootMultiplicity_eq_zero hnot_root,
    mul_zero] at hle
  omega

private theorem poleOrderAt_singleVarRatFunc_two_lt (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    poleOrderAt (singleVarRatFunc ℂ 2 m) z < 4 := by
  set p₁ : ℂ[X] := 1 - Polynomial.X ^ (m + 1)
  set p₂ : ℂ[X] := 1 - Polynomial.X ^ (m + 2)
  have hp₁ : p₁ ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hp₂ : p₂ ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hD : p₁ ^ 2 * p₂ ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp₁) (pow_ne_zero 3 hp₂)
  have hmul : singleVarRatFunc ℂ 2 m * algebraMap ℂ[X] (RatFunc ℂ) (p₁ ^ 2 * p₂ ^ 3) =
      algebraMap ℂ[X] (RatFunc ℂ)
        (3 * Polynomial.X ^ (m + 2) - Polynomial.X ^ (2 * m + 3) -
          3 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)) := by
    rw [singleVarRatFunc_two ℂ m]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hD)
  have hle := poleOrderAt_le_of_mul_eq_algebraMap hD hmul z
  rw [Polynomial.rootMultiplicity_mul hD, rootMultiplicity_pow_eq hp₁ 2 z,
    rootMultiplicity_pow_eq hp₂ 3 z] at hle
  have hcop : Nat.Coprime (m + 1) (m + 2) := by
    rw [show m + 2 = (m + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (m + 1))
  have hsum_le : p₁.rootMultiplicity z + p₂.rootMultiplicity z ≤ 1 := by
    rw [← Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁ hp₂)]
    exact rootMultiplicity_mul_one_sub_X_pow_le_one_of_coprime (by omega) (by omega) hcop hz
  omega

private theorem poleOrderAt_singleVarRatFunc_two_lt_core :
    ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, ∀ {z : ℂ}, z ≠ 1 →
      poleOrderAt (singleVarRatFunc ℂ k m) z < 2 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk m z hz
    rcases eq_or_lt_of_le hk with rfl | hk3
    · exact poleOrderAt_singleVarRatFunc_two_lt m hz
    · have hle_sub : ∀ l : ℕ, l < k → ∀ m' : ℕ,
          poleOrderAt (singleVarRatFunc ℂ l m') z ≤ 2 * l := fun l hl m' ↦ by
        rcases l with _ | _ | l'
        · simp
        · exact poleOrderAt_singleVarRatFunc_one_le m' z
        · exact (ih (l' + 2) hl (by omega) m' hz).le
      rw [singleVarRatFunc_recursion_of_two_le ℂ hk m]
      have hfirst_lt :
          poleOrderAt
            ((algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X * singleVarRatFunc ℂ (k - 1) m) /
              algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ (k + m))) z < 2 * k := by
        have hq : (1 - (Polynomial.X : ℂ[X]) ^ (k + m)) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
        have h1 := poleOrderAt_div_algebraMap_le
          (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X * singleVarRatFunc ℂ (k - 1) m) hq z
        have h2 := poleOrderAt_mul_le (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X)
          (singleVarRatFunc ℂ (k - 1) m) z
        rw [poleOrderAt_algebraMap, zero_add] at h2
        have h3 := ih (k - 1) (by omega) (by omega) m hz
        have h4 := rootMultiplicity_one_sub_X_pow_le_one (K := ℂ) (m := k + m) (by omega) z
        omega
      have hsum_le :
          poleOrderAt
            (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, singleVarSummandRir ℂ k m i r) z ≤
            2 * k - 1 := by
        refine poleOrderAt_sum_le _ _ z fun r hr ↦
          poleOrderAt_sum_le _ _ z fun i hi ↦ ?_
        obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
        have hir : i < r := Finset.mem_range.mp hi
        set q₁ : ℂ[X] := 1 - Polynomial.X ^ (k + m)
        set q₂ : ℂ[X] := 1 - Polynomial.X ^ (r + m)
        have hq₁ : q₁ ≠ 0 := one_sub_X_pow_ne_zero (by omega)
        have hq₂ : q₂ ≠ 0 := one_sub_X_pow_ne_zero (by omega)
        have hq₁₂ : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
        set numR : RatFunc ℂ :=
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ (k + m)) *
            singleVarRatFunc ℂ (k - r) (r + m) * singleVarRatFunc ℂ i m
        have hrew : singleVarSummandRir ℂ k m i r =
            numR / algebraMap ℂ[X] (RatFunc ℂ) (q₁ * q₂) := by
          rw [singleVarSummandRir_def, map_mul]
        rw [hrew]
        have hb_div := poleOrderAt_div_algebraMap_le numR hq₁₂ z
        have hb_num : poleOrderAt numR z ≤
            poleOrderAt (singleVarRatFunc ℂ (k - r) (r + m)) z +
              poleOrderAt (singleVarRatFunc ℂ i m) z := by
          refine (poleOrderAt_mul_le _ _ z).trans (Nat.add_le_add_right ?_ _)
          have hm := poleOrderAt_mul_le
            (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ (k + m)))
            (singleVarRatFunc ℂ (k - r) (r + m)) z
          rwa [poleOrderAt_algebraMap, zero_add] at hm
        have hmq₁ : q₁.rootMultiplicity z ≤ 1 :=
          rootMultiplicity_one_sub_X_pow_le_one (K := ℂ) (m := k + m) (by omega) z
        have hmq₂ : q₂.rootMultiplicity z ≤ 1 :=
          rootMultiplicity_one_sub_X_pow_le_one (K := ℂ) (m := r + m) (by omega) z
        have hmq₁₂ : (q₁ * q₂).rootMultiplicity z ≤ 2 := by
          rw [Polynomial.rootMultiplicity_mul hq₁₂]; omega
        by_cases hkr2 : 2 ≤ k - r
        · have h_kr := ih (k - r) (by omega) hkr2 (r + m) hz
          have h_i := hle_sub i (by omega) m
          omega
        · by_cases hkr1 : k - r = 1
          · have hcop : Nat.Coprime (k + m) (r + m) := by
              rw [show k + m = (r + m) + 1 by omega]
              exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (r + m))).symm
            have hcop_mult : (q₁ * q₂).rootMultiplicity z ≤ 1 :=
              rootMultiplicity_mul_one_sub_X_pow_le_one_of_coprime (by omega) (by omega) hcop hz
            have h_kr := hle_sub (k - r) (by omega) (r + m)
            have h_i := hle_sub i (by omega) m
            omega
          · have hr_eq : r = k := by omega
            subst hr_eq
            have h_kr : poleOrderAt (singleVarRatFunc ℂ (r - r) (r + m)) z = 0 := by simp
            by_cases hi_top : i = r - 1
            · subst hi_top
              have h_i := ih (r - 1) (by omega) (by omega) m hz
              omega
            · have h_i := hle_sub i (by omega) m
              omega
      have htot := poleOrderAt_add_le
        ((algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X * singleVarRatFunc ℂ (k - 1) m) /
          algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ (k + m)))
        (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, singleVarSummandRir ℂ k m i r) z
      omega

/-- Global complex pole-order upper bound: for every `k, m : ℕ` and `z : ℂ`,
`poleOrderAt (singleVarRatFunc ℂ k m) z ≤ 2 * k`. -/
theorem poleOrderAt_singleVarRatFunc_le (k m : ℕ) (z : ℂ) :
    poleOrderAt (singleVarRatFunc ℂ k m) z ≤ 2 * k := by
  by_cases hz1 : z = 1
  · subst hz1; rw [poleOrderAt_singleVarRatFunc_complex_one]
  · rcases k with _ | _ | k'
    · simp
    · exact poleOrderAt_singleVarRatFunc_one_le m z
    · exact (poleOrderAt_singleVarRatFunc_two_lt_core (k' + 2) (by omega) m hz1).le

/-- Strict dominance of the pole at `z = 1`: whenever `2 ≤ k ∨ (k = 1 ∧ m = 0)` and `z ∈ ℂ`
satisfies `z ≠ 1`, the pole order of `singleVarRatFunc ℝ k m` (extended to `RatFunc ℂ`) at `z` is
strictly less than `2 * k`. -/
theorem poleOrderAt_singleVarRatFunc_lt_of_ne_one {k m : ℕ}
    (hkm : 2 ≤ k ∨ (k = 1 ∧ m = 0)) {z : ℂ} (hz : z ≠ 1) :
    poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) (singleVarRatFunc ℝ k m)) z < 2 * k := by
  rw [ratFuncMap_singleVarRatFunc]
  rcases hkm with hk2 | ⟨rfl, rfl⟩
  · exact poleOrderAt_singleVarRatFunc_two_lt_core k hk2 m hz
  · simpa using poleOrderAt_singleVarRatFunc_one_zero_lt hz

/-- Specialization of `poleOrderAt_singleVarRatFunc_lt_of_ne_one` to `2 ≤ k` and arbitrary `m : ℕ`.
-/
theorem poleOrderAt_singleVarRatFunc_lt_of_two_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {z : ℂ}
    (hz : z ≠ 1) :
    poleOrderAt (ratFuncMap (algebraMap ℝ ℂ) (singleVarRatFunc ℝ k m)) z < 2 * k :=
  poleOrderAt_singleVarRatFunc_lt_of_ne_one (Or.inl hk) hz

end Papers.arxiv_2107_09149
