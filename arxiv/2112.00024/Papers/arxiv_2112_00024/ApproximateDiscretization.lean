module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.MeasurableDiscretization
public import Papers.arxiv_2112_00024.ApproximateSimulation

import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Continuous-Variable Discretization to `BPP` (`arXiv:2112.00024`)

This module connects the general measurable (possibly continuous-variable) ontological simulator of
`MeasurableDiscretization` to the polynomial-time bounded-error verifier of `ApproximateSimulation`,
and proves `A ∈ Cslib.Complexity.BPP enc` (`main.tex:344-345, 414-420`):

- `mem_BPP_of_approxDiscretizedFactorizedModel`,
  `no_approxDiscretizedFactorizedModel_of_not_mem_BPP`: majority amplification for
  `ApproxDiscretizedFactorizedModel F N`.
- `DiscretizableMeasurableModel`, `DiscretizableMeasurableModel.toApproxDiscretized`,
  `mem_BPP_of_discretizable_measurableFactorizedModel`,
  `no_discretizable_measurableFactorizedModel_of_not_mem_BPP`: any continuous-variable
  `MeasurableFactorizedModel` with polynomial-width measurable finite partitions `(q₁ n, q₂ n)`,
  polynomial-time discrete samplers, and total TV discretization error `≤ 1/6 - 1/gap` simulates
  the circuit in `BPP`.

(See `ContinuousWitness.lean` for an explicit joint non-vacuity witness on uncountable `(ℝ, ℝ)`.)
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Part 1: Bounded-Error `BPP` Amplification for `ApproxDiscretizedFactorizedModel` -/

namespace ApproxDiscretizedFactorizedModel

variable {F : UniformCircuitFamily} {N : ℕ} (M : ApproxDiscretizedFactorizedModel F N)

private lemma acceptCount_pad_trailing {α : Type} (V : α × List Bool → Bool) (a : α)
    {m L : ℕ} (hLe : m ≤ L)
    (hpref : ∀ u v : List Bool, u.length = m → V (a, u ++ v) = V (a, u)) :
    acceptCount V a L = acceptCount V a m * 2 ^ (L - m) := by
  have hsplit : L = m + (L - m) := (Nat.add_sub_of_le hLe).symm
  conv_lhs => rw [hsplit]
  rw [acceptCount_add]
  have hterm : ∀ u : Fin m → Bool,
      acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a (L - m) =
        if V (a, List.ofFn u) = true then 2 ^ (L - m) else 0 := fun u => by
    have hconst : ∀ w : List Bool,
        V (a, List.ofFn u ++ w) = (fun _ : α × List Bool => V (a, List.ofFn u)) (a, w) :=
      fun w => hpref (List.ofFn u) w List.length_ofFn
    rw [acceptCount_congr (V := fun x => V (x.1, List.ofFn u ++ x.2))
      (W := fun _ => V (a, List.ofFn u)) hconst]
    cases hval : V (a, List.ofFn u)
    · rw [acceptCount_false]; rfl
    · rw [acceptCount_true]; rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rfl

private def patchedSim {α : Type} (enc : α ↪ List Bool) (yesList : List (List Bool))
    (x : α × List Bool) : Bool :=
  if decide ((enc x.1).length ≤ N) then yesList.any fun w => w == enc x.1
  else M.simWord (enc x.1) x.2

private lemma computableInPolyTime_patchedSim {α : Type} (enc : α ↪ List Bool)
    (yesList : List (List Bool)) :
    ComputableInPolyTime (M.patchedSim enc yesList) (encPair enc encBits) encBool := by
  unfold patchedSim
  let encIn := encPair enc encBits
  have hword : ComputableInPolyTime (fun x : α × List Bool => enc x.1) encIn encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
  have hlen := ComputableInPolyTime.length_bits.comp hword
  have hcond := ComputableInPolyTime.unary_le.comp (hlen.prod (ComputableInPolyTime.const N))
  have hshort : ComputableInPolyTime (fun x : α × List Bool =>
      yesList.any fun w => w == enc x.1) encIn encBool :=
    ComputableInPolyTime.anyConst yesList fun w _ =>
      ComputableInPolyTime.beq (ComputableInPolyTime.const w) hword
  have hlong := M.computableInPolyTime_simWord.comp
    (hword.prod (ComputableInPolyTime.snd enc encBits))
  exact ComputableInPolyTime.ite' hcond hshort hlong

end ApproxDiscretizedFactorizedModel

private def allBitListsDisc : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitListsDisc k).map (false :: ·) ++ (allBitListsDisc k).map (true :: ·)

private lemma mem_allBitListsDisc : ∀ {k : ℕ} {w : List Bool},
    w ∈ allBitListsDisc k ↔ w.length = k
  | 0, w => by cases w <;> simp [allBitListsDisc]
  | k + 1, w => by
    cases w with
    | nil => simp [allBitListsDisc]
    | cons b ws =>
      cases b <;> simp [allBitListsDisc, mem_allBitListsDisc]

private noncomputable def shortYesWordsDisc {α : Type} (enc : α ↪ List Bool)
    (A : Set α) (N : ℕ) : List (List Bool) := by
  classical
  exact ((List.range (N + 1)).flatMap allBitListsDisc).filter fun w =>
    decide (∃ a ∈ A, enc a = w)

private lemma mem_shortYesWordsDisc_iff {α : Type} (enc : α ↪ List Bool) (A : Set α) (N : ℕ)
    (a : α) (ha : (enc a).length ≤ N) :
    enc a ∈ shortYesWordsDisc enc A N ↔ a ∈ A := by
  classical
  unfold shortYesWordsDisc
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, mem_allBitListsDisc,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a', ha', hEq⟩⟩
    exact enc.injective hEq ▸ ha'
  · intro hA
    exact ⟨⟨(enc a).length, Nat.lt_succ_of_le ha, rfl⟩, ⟨a, hA, rfl⟩⟩

private lemma polyBound_of_polyTime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ p : Polynomial ℕ, ∀ n : ℕ, f n ≤ p.eval n := by
  obtain ⟨c, d, h⟩ := Cslib.polynomiallyBounded_iff_le.mp hf.polynomiallyBounded
  exact ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using h n⟩

/-- **Bounded-Error Discretized `BPP` Simulation Theorem (`main.tex:344-345, 415-420`)**:
if `F` decides a decision problem `A` with `BQP` bounded error (`≥ 2/3` on `a ∈ A`, `≤ 1/3` on
`a ∉ A`) and admits an `ApproxDiscretizedFactorizedModel F N` (allowing `n`-dependent ontic spaces
up to `2 ^ poly(n)`, `n`-dependent random bits, stochastic gate transitions, and `≤ 1/6 - 1/gap`
approximation error), then by majority amplification **`A ∈ Cslib.Complexity.BPP enc`**. -/
theorem mem_BPP_of_approxDiscretizedFactorizedModel {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (F : UniformCircuitFamily) (N : ℕ)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (M : ApproxDiscretizedFactorizedModel F N) :
    A ∈ BPP enc := by
  obtain ⟨pw, hpw⟩ := polyBound_of_polyTime F.computableInPolyTime_width
  obtain ⟨pg, hpg⟩ := polyBound_of_polyTime
    ((ComputableInPolyTime.length_list encGateCode).comp F.computableInPolyTime_gates)
  obtain ⟨pi, hpi⟩ := polyBound_of_polyTime M.poly_initBits
  obtain ⟨pt, hpt⟩ := polyBound_of_polyTime M.poly_transBits
  obtain ⟨pr, hpr⟩ := polyBound_of_polyTime M.poly_readoutBits
  let p₀ : Polynomial ℕ := pw * pi + pg * pt + pr
  have hp₀_ge : ∀ n : ℕ, M.totalBits n ≤ p₀.eval n := fun n => by
    rw [M.totalBits_eq]
    simp only [p₀, Polynomial.eval_add, Polynomial.eval_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (hpw n) (hpi n))
      (Nat.mul_le_mul (hpg n) (hpt n))) (hpr n)
  let yesList := shortYesWordsDisc enc A N
  let V₀ : α × List Bool → Bool := M.patchedSim enc yesList
  have hV₀ : ComputableInPolyTime V₀ (encPair enc encBits) encBool :=
    M.computableInPolyTime_patchedSim enc yesList
  let r : Polynomial ℕ := Polynomial.C (M.gap ^ 2)
  let p : Polynomial ℕ := 2 * r * p₀
  let V : α × List Bool → Bool := Cslib.Complexity.repeatMajority enc r p₀ V₀
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool :=
    Cslib.Complexity.computableInPolyTime_repeatMajority hV₀ r p₀
  refine (mem_BPP (enc := enc)).mpr ⟨p, V, hV, fun a => ?_⟩
  have hp_eval : p.eval (enc a).length = 2 * M.gap ^ 2 * p₀.eval (enc a).length := by
    simp [p, r]
  have list_ofFn_cast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (u : BitString a₁),
      List.ofFn u = List.ofFn (cast (congrArg BitString h) u) := by
    rintro a₁ a₂ rfl u; rfl
  by_cases hle : (enc a).length ≤ N
  · classical
    have hVa : ∀ bits : List Bool, V₀ (a, bits) = decide (a ∈ A) := fun bits => by
      have hmem : (yesList.any fun w => w == enc a) = decide (a ∈ A) := by
        by_cases ha : a ∈ A
        · simp only [decide_eq_true ha, List.any_eq_true, beq_iff_eq]
          exact ⟨enc a, (mem_shortYesWordsDisc_iff enc A N a hle).mpr ha, rfl⟩
        · simp only [decide_eq_false ha, Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq,
            not_exists, not_and]
          intro w hw hEq
          exact ha ((mem_shortYesWordsDisc_iff enc A N a hle).mp (hEq ▸ hw))
      simp only [V₀, ApproxDiscretizedFactorizedModel.patchedSim, decide_eq_true hle, ↓reduceIte,
        hmem]
    constructor
    · intro ha
      change a ∈ A at ha
      rw [boundedErrorAt_true_iff]
      have hacc : acceptCount V a (p.eval (enc a).length) = 2 ^ p.eval (enc a).length := by
        have hc : ∀ w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = true :=
          fun w => by
            have hlen : p.eval (enc a).length =
                2 * r.eval (enc a).length * p₀.eval (enc a).length := by
              rw [hp_eval]; simp [r]
            let hw' : BitString (2 * r.eval (enc a).length * p₀.eval (enc a).length) :=
              cast (congrArg BitString hlen) w
            have hrep : V (a, List.ofFn w) =
                decide (r.eval (enc a).length <
                  (univ.filter fun i : Fin (2 * r.eval (enc a).length) =>
                    V₀ (a, List.ofFn (BitString.block hw' i)) = true).card) := by
              rw [list_ofFn_cast hlen w]
              exact Cslib.Complexity.repeatMajority_ofFn (V := V₀) a hw'
            rw [hrep]
            simp only [hVa, decide_eq_true ha, Finset.filter_true, Finset.card_univ,
              Fintype.card_fin, decide_eq_true_eq, r, Polynomial.eval_C]
            have hpos : 0 < M.gap ^ 2 := pow_pos M.hgap 2
            omega
        unfold acceptCount
        rw [Finset.filter_true_of_mem (fun w _ => hc w), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      rw [hacc]
      omega
    · intro ha
      change a ∉ A at ha
      rw [boundedErrorAt_false_iff]
      have hacc : acceptCount V a (p.eval (enc a).length) = 0 := by
        have hc : ∀ w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = false :=
          fun w => by
            have hlen : p.eval (enc a).length =
                2 * r.eval (enc a).length * p₀.eval (enc a).length := by
              rw [hp_eval]; simp [r]
            let hw' : BitString (2 * r.eval (enc a).length * p₀.eval (enc a).length) :=
              cast (congrArg BitString hlen) w
            have hrep : V (a, List.ofFn w) =
                decide (r.eval (enc a).length <
                  (univ.filter fun i : Fin (2 * r.eval (enc a).length) =>
                    V₀ (a, List.ofFn (BitString.block hw' i)) = true).card) := by
              rw [list_ofFn_cast hlen w]
              exact Cslib.Complexity.repeatMajority_ofFn (V := V₀) a hw'
            rw [hrep]
            simp [hVa, decide_eq_false ha]
        unfold acceptCount
        simp [hc]
      rw [hacc]
      exact Nat.zero_le _
  · have hgt : N < (enc a).length := Nat.lt_of_not_ge hle
    set m := M.totalBits (enc a).length
    set L := p₀.eval (enc a).length
    have hmL : m ≤ L := hp₀_ge (enc a).length
    have hVlong : ∀ w : List Bool, V₀ (a, w) = M.simWord (enc a) w := fun w => by
      simp [V₀, ApproxDiscretizedFactorizedModel.patchedSim, hle]
    have hpref : ∀ u v : List Bool, u.length = m → V₀ (a, u ++ v) = V₀ (a, u) := fun u v hu => by
      rw [hVlong, hVlong]
      refine M.simWord_depends_on_prefix (enc a) (u ++ v) u fun j hj => ?_
      have hju : j < u.length := hu.symm ▸ hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hju]
    have hpad : acceptCount V₀ a L = acceptCount V₀ a m * 2 ^ (L - m) :=
      ApproxDiscretizedFactorizedModel.acceptCount_pad_trailing V₀ a hmL hpref
    have hsim : acceptCount V₀ a m =
        acceptCount (fun q : α × List Bool => M.simWord (enc q.1) q.2) a m :=
      acceptCount_congr hVlong m
    have herr := M.acceptCount_simWord_eq enc a hgt
    rw [← hsim] at herr
    have hposL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hposm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpowL : (2 : ℝ) ^ L = (2 : ℝ) ^ m * (2 : ℝ) ^ (L - m) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hmL] : 2 ^ L = 2 ^ m * 2 ^ (L - m))
    have hprobL : ((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L =
        ((acceptCount V₀ a m : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      rw [hpad, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpowL]
      have hne : ((2 : ℝ) ^ (L - m)) ≠ 0 := by positivity
      field_simp [hne]
    have herrL : |((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L - F.acceptProb (enc a)| ≤
        (1 : ℝ) / 6 - 1 / (M.gap : ℝ) := by
      rw [hprobL]; exact herr
    have hblock_card : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (u : BitString (2 * a₁ * L)),
        (univ.filter fun i : Fin (2 * a₁) =>
          V₀ (a, List.ofFn (BitString.block u i)) = true).card =
        (univ.filter fun i : Fin (2 * a₂) =>
          V₀ (a, List.ofFn (BitString.block
            (cast (congrArg (fun k => BitString (2 * k * L)) h) u) i)) = true).card := by
      rintro a₁ a₂ rfl u; rfl
    have hV_eq : ∀ x : BitString (2 * M.gap ^ 2 * L),
        V (a, List.ofFn x) =
          decide (M.gap ^ 2 <
            (univ.filter fun i : Fin (2 * M.gap ^ 2) =>
              V₀ (a, List.ofFn (BitString.block x i)) = true).card) := fun x => by
      have hr_eval : M.gap ^ 2 = r.eval (enc a).length := by simp [r]
      have hrL : 2 * M.gap ^ 2 * L =
          2 * r.eval (enc a).length * p₀.eval (enc a).length := by simp [r, L]
      let x' : BitString (2 * r.eval (enc a).length * p₀.eval (enc a).length) :=
        cast (congrArg (fun k => BitString (2 * k * L)) hr_eval) x
      have hx_eq : List.ofFn x = List.ofFn x' := by
        simpa [x', hr_eval, L] using list_ofFn_cast hrL x
      have hrm := Cslib.Complexity.repeatMajority_ofFn (V := V₀) a x'
      rw [hx_eq, hblock_card hr_eval x]
      change repeatMajority enc r p₀ V₀ (a, List.ofFn x') = _
      rw [hrm]
      change decide (r.eval (enc a).length < #{i : Fin (2 * r.eval (enc a).length) |
          V₀ (a, List.ofFn (BitString.block x' i)) = true}) =
        decide (M.gap ^ 2 < #{i : Fin (2 * r.eval (enc a).length) |
          V₀ (a, List.ofFn (BitString.block x' i)) = true})
      by_cases hc : M.gap ^ 2 < #{i : Fin (2 * r.eval (enc a).length) |
          V₀ (a, List.ofFn (BitString.block x' i)) = true}
      · have hc' : r.eval (enc a).length < #{i : Fin (2 * r.eval (enc a).length) |
            V₀ (a, List.ofFn (BitString.block x' i)) = true} :=
          lt_of_eq_of_lt hr_eval.symm hc
        rw [decide_eq_true hc', decide_eq_true hc]
      · have hc' : ¬ (r.eval (enc a).length < #{i : Fin (2 * r.eval (enc a).length) |
            V₀ (a, List.ofFn (BitString.block x' i)) = true}) :=
          fun h => hc (lt_of_eq_of_lt hr_eval h)
        rw [decide_eq_false hc', decide_eq_false hc]
    constructor
    · intro ha
      have h23 : 2 / 3 ≤ F.acceptProb (enc a) := (hdec a).1 ha
      have hgap_real : (1 : ℝ) / 2 + 1 / (M.gap : ℝ) ≤
          ((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L := by
        have habs := abs_le.mp herrL
        linarith
      have hnat_adv : 2 * 2 ^ L ≤ M.gap * (2 * acceptCount V₀ a L - 2 ^ L) := by
        have hqpos : (0 : ℝ) < M.gap := by exact_mod_cast M.hgap
        have h1 : (2 : ℝ) * (2 : ℝ) ^ L ≤
            (M.gap : ℝ) * (2 * (acceptCount V₀ a L : ℝ) - (2 : ℝ) ^ L) := by
          have hmul := mul_le_mul_of_nonneg_left hgap_real
            (by positivity : (0 : ℝ) ≤ 2 * (M.gap : ℝ) * (2 : ℝ) ^ L)
          have hdiv : 2 * (M.gap : ℝ) * (2 : ℝ) ^ L * (1 / 2 + 1 / (M.gap : ℝ)) =
              (M.gap : ℝ) * (2 : ℝ) ^ L + 2 * (2 : ℝ) ^ L := by
            field_simp
          have hdiv2 : 2 * (M.gap : ℝ) * (2 : ℝ) ^ L *
              (((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L) =
              2 * (M.gap : ℝ) * (acceptCount V₀ a L : ℝ) := by
            field_simp
          linarith
        have hle_half : 2 ^ L ≤ 2 * acceptCount V₀ a L := by
          have h1' : (2 : ℝ) ^ L ≤ 2 * (acceptCount V₀ a L : ℝ) := by nlinarith
          exact_mod_cast h1'
        have h1' : ((2 * 2 ^ L : ℕ) : ℝ) ≤
            ((M.gap * (2 * acceptCount V₀ a L - 2 ^ L) : ℕ) : ℝ) := by
          rw [Nat.cast_mul 2, Nat.cast_mul M.gap, Nat.cast_sub hle_half]
          push_cast
          linarith
        exact_mod_cast h1'
      have h5 := BitString.five_mul_card_filter_card_filter_block_le
        (fun s : BitString L => V₀ (a, List.ofFn s) = true) hnat_adv
      have h4 : 4 * #{x : BitString (2 * M.gap ^ 2 * L) | ¬ (V (a, List.ofFn x) = true)} ≤
          2 ^ (2 * M.gap ^ 2 * L) := by
        have hsub : #{x : BitString (2 * M.gap ^ 2 * L) | ¬ (V (a, List.ofFn x) = true)} ≤
            #{x : BitString (2 * M.gap ^ 2 * L) |
              #{i : Fin (2 * M.gap ^ 2) | V₀ (a, List.ofFn (BitString.block x i)) = true} ≤
                M.gap ^ 2} := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hV_eq x, decide_eq_true_eq, not_lt] at hx
          exact hx.2
        omega
      have hB := BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
        (fun x : BitString (2 * M.gap ^ 2 * L) => V (a, List.ofFn x) = true) h4
      have hlen : p.eval (enc a).length = 2 * M.gap ^ 2 * L := hp_eval
      unfold BoundedErrorAt
      rw [hlen]
      exact hB
    · intro ha
      have h13 : F.acceptProb (enc a) ≤ 1 / 3 := (hdec a).2 ha
      have hgap_real : ((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L ≤
          1 / 2 - 1 / (M.gap : ℝ) := by
        have habs := abs_le.mp herrL
        linarith
      have hcard_false : #{s : BitString L | V₀ (a, List.ofFn s) = false} =
          2 ^ L - acceptCount V₀ a L := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString L)))
          (fun s => V₀ (a, List.ofFn s) = true)
        simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin] at hsum
        change acceptCount V₀ a L +
          #{s : BitString L | V₀ (a, List.ofFn s) = false} = 2 ^ L at hsum
        omega
      have hacc_le : 2 * acceptCount V₀ a L ≤ 2 ^ L := by
        have h1' : 2 * (acceptCount V₀ a L : ℝ) ≤ (2 : ℝ) ^ L := by
          have : (0 : ℝ) < 1 / (M.gap : ℝ) := by
            have : (0 : ℝ) < M.gap := by exact_mod_cast M.hgap
            positivity
          have hlt : ((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 1 / 2 := by linarith
          have := (div_le_iff₀ hposL).mp hlt
          linarith
        exact_mod_cast h1'
      have hacc_le_pow : acceptCount V₀ a L ≤ 2 ^ L := by omega
      have hnat_adv : 2 * 2 ^ L ≤
          M.gap * (2 * #{s : BitString L | V₀ (a, List.ofFn s) = false} - 2 ^ L) := by
        rw [hcard_false]
        have hqpos : (0 : ℝ) < M.gap := by exact_mod_cast M.hgap
        have h1 : (2 : ℝ) * (2 : ℝ) ^ L ≤
            (M.gap : ℝ) * (2 * ((2 : ℝ) ^ L - (acceptCount V₀ a L : ℝ)) - (2 : ℝ) ^ L) := by
          have hmul := mul_le_mul_of_nonneg_left hgap_real
            (by positivity : (0 : ℝ) ≤ 2 * (M.gap : ℝ) * (2 : ℝ) ^ L)
          have hdiv : 2 * (M.gap : ℝ) * (2 : ℝ) ^ L * (1 / 2 - 1 / (M.gap : ℝ)) =
              (M.gap : ℝ) * (2 : ℝ) ^ L - 2 * (2 : ℝ) ^ L := by
            field_simp
          have hdiv2 : 2 * (M.gap : ℝ) * (2 : ℝ) ^ L *
              (((acceptCount V₀ a L : ℕ) : ℝ) / (2 : ℝ) ^ L) =
              2 * (M.gap : ℝ) * (acceptCount V₀ a L : ℝ) := by
            field_simp
          linarith
        have hsub1 : (2 * (2 ^ L - acceptCount V₀ a L) - 2 ^ L : ℕ) =
            2 ^ L - 2 * acceptCount V₀ a L := by omega
        rw [hsub1]
        have h1' : ((2 * 2 ^ L : ℕ) : ℝ) ≤
            ((M.gap * (2 ^ L - 2 * acceptCount V₀ a L) : ℕ) : ℝ) := by
          rw [Nat.cast_mul 2, Nat.cast_mul M.gap, Nat.cast_sub hacc_le]
          push_cast
          linarith
        exact_mod_cast h1'
      have h5 := BitString.five_mul_card_filter_card_filter_block_le
        (fun s : BitString L => V₀ (a, List.ofFn s) = false) hnat_adv
      have h4 : 4 * #{x : BitString (2 * M.gap ^ 2 * L) | ¬ (V (a, List.ofFn x) = false)} ≤
          2 ^ (2 * M.gap ^ 2 * L) := by
        have hsub : #{x : BitString (2 * M.gap ^ 2 * L) | ¬ (V (a, List.ofFn x) = false)} ≤
            #{x : BitString (2 * M.gap ^ 2 * L) |
              #{i : Fin (2 * M.gap ^ 2) | V₀ (a, List.ofFn (BitString.block x i)) = false} ≤
                M.gap ^ 2} := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hV_eq x, Bool.not_eq_false, decide_eq_true_eq] at hx
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * M.gap ^ 2))))
            (fun i => V₀ (a, List.ofFn (BitString.block x i)) = true)
          simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hsum
          omega
        omega
      have hB := BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
        (fun x : BitString (2 * M.gap ^ 2 * L) => V (a, List.ofFn x) = false) h4
      have hlen : p.eval (enc a).length = 2 * M.gap ^ 2 * L := hp_eval
      unfold BoundedErrorAt
      rw [hlen]
      exact hB

/-- **Contrapositive for Bounded-Error Discretized Models (`main.tex:419-420`)**:
if `A ∉ BPP enc` and `F` decides `A` with `BQP` bounded error, then `F` admits **no**
`ApproxDiscretizedFactorizedModel F N` for any cutoff `N`. -/
theorem no_approxDiscretizedFactorizedModel_of_not_mem_BPP {α : Type} (enc : α ↪ List Bool)
    (A : Set α) (hnotBPP : A ∉ BPP enc) (F : UniformCircuitFamily)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (N : ℕ) :
    IsEmpty (ApproxDiscretizedFactorizedModel F N) :=
  ⟨fun M => hnotBPP (mem_BPP_of_approxDiscretizedFactorizedModel enc A F N hdec M)⟩

/-! ### Part 2: From Continuous-Variable `MeasurableFactorizedModel` to `BPP` -/

/-- Pushforward of the uniform distribution on a nonempty finite type `U` along `f : U → D`. -/
@[expose] noncomputable def uniformPush {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D]
    (hU : 0 < Fintype.card U) (f : U → D) : PMF D :=
  ⟨fun d => ((Finset.univ.filter fun u : U => f u = d).card : ℝ≥0∞) /
      (Fintype.card U : ℝ≥0∞),
    by
      have hsum : (∑ d : D, ((Finset.univ.filter fun u : U => f u = d).card : ℝ≥0∞)) =
          (Fintype.card U : ℝ≥0∞) := by
        norm_cast
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset D)) (f := f)
          (fun _ _ => Finset.mem_univ _)]
      have hne : (Fintype.card U : ℝ≥0∞) ≠ 0 := by exact_mod_cast hU.ne'
      have htop : (Fintype.card U : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have h1 : ∑ d : D, ((Finset.univ.filter fun u : U => f u = d).card : ℝ≥0∞) /
          (Fintype.card U : ℝ≥0∞) = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hne htop]
      rw [← h1]
      exact hasSum_fintype _⟩

theorem uniformPush_apply {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D]
    (hU : 0 < Fintype.card U) (f : U → D) (d : D) :
    uniformPush hU f d =
      ((Finset.univ.filter fun u : U => f u = d).card : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) :=
  rfl

private lemma uniformPush_toReal {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D]
    (hU : 0 < Fintype.card U) (f : U → D) (d : D) :
    (uniformPush hU f d).toReal =
      ((Finset.univ.filter fun u : U => f u = d).card : ℝ) / (Fintype.card U : ℝ) := by
  rw [uniformPush_apply, ENNReal.toReal_div]
  simp

private lemma uniformPush_equiv {U₁ U₂ D : Type*} [Fintype U₁] [Fintype U₂] [Fintype D]
    [DecidableEq D] (hU₁ : 0 < Fintype.card U₁) (hU₂ : 0 < Fintype.card U₂)
    (e : U₁ ≃ U₂) (f : U₂ → D) :
    uniformPush hU₁ (f ∘ e) = uniformPush hU₂ f := by
  ext d
  simp only [uniformPush_apply]
  rw [Fintype.card_congr e]
  congr 2
  refine Finset.card_equiv e fun u => ?_
  simp

private lemma uniformPush_map {U D E : Type*} [Fintype U] [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E]
    (hU : 0 < Fintype.card U) (f : U → D) (g : D → E) :
    (uniformPush hU f).map g = uniformPush hU (fun u => g (f u)) := by
  ext e
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformPush_apply, div_eq_mul_inv]
  have hsum_nat : (∑ d : D, if e = g d then (Finset.univ.filter fun u : U => f u = d).card
      else 0) = (Finset.univ.filter fun u : U => g (f u) = e).card := by
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun d => e = g d)]
    have hfilt : Finset.univ.filter (fun d : D => e = g d) =
        Finset.univ.filter (fun d : D => g d = e) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
    rw [hfilt]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun u : U => g (f u) = e)
      (t := Finset.univ.filter (fun d : D => g d = e))
      (f := f) fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    have hcongr : ∑ d ∈ Finset.univ.filter (fun d : D => g d = e),
        ((Finset.univ.filter fun u : U => g (f u) = e).filter fun u => f u = d).card =
        ∑ d ∈ Finset.univ.filter (fun d : D => g d = e),
          (Finset.univ.filter fun u : U => f u = d).card := by
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩
    rw [← hcongr, ← hfib]
  trans (∑ d : D, ((if e = g d then (Finset.univ.filter fun u => f u = d).card else 0 : ℕ) :
      ℝ≥0∞)) * (Fintype.card U : ℝ≥0∞)⁻¹
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  · congr 1
    rw [← Nat.cast_sum, hsum_nat]

private lemma uniformPush_bind {U₁ U₂ D E : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (hU₁ : 0 < Fintype.card U₁) (hU₂ : 0 < Fintype.card U₂)
    (hU₁₂ : 0 < Fintype.card (U₁ × U₂))
    (f₁ : U₁ → D) (f₂ : D → U₂ → E) :
    ((uniformPush hU₁ f₁).bind fun d => uniformPush hU₂ (f₂ d)) =
      uniformPush hU₁₂ (fun p : U₁ × U₂ => f₂ (f₁ p.1) p.2) := by
  ext e
  rw [PMF.bind_apply, tsum_fintype]
  simp only [uniformPush_apply, div_eq_mul_inv]
  have hsum_nat :
      ∑ d : D, (Finset.univ.filter fun u₁ : U₁ => f₁ u₁ = d).card *
          (Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card =
        (Finset.univ.filter fun p : U₁ × U₂ => f₂ (f₁ p.1) p.2 = e).card := by
    have hcongr :
        ∑ d : D, (Finset.univ.filter fun u₁ : U₁ => f₁ u₁ = d).card *
            (Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card =
          ∑ d : D, ∑ u₁ ∈ Finset.univ.filter (fun u₁ : U₁ => f₁ u₁ = d),
            (Finset.univ.filter fun u₂ : U₂ => f₂ (f₁ u₁) u₂ = e).card := by
      refine Finset.sum_congr rfl fun d _ => ?_
      trans ∑ _u₁ ∈ Finset.univ.filter (fun u₁ : U₁ => f₁ u₁ = d),
          (Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card
      · rw [Finset.sum_const, smul_eq_mul]
      · refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
        rw [hu₁]
    rw [hcongr, Finset.sum_fiberwise (Finset.univ : Finset U₁) f₁
      (fun u₁ => (Finset.univ.filter fun u₂ : U₂ => f₂ (f₁ u₁) u₂ = e).card)]
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  have hcast :
      (∑ d : D,
        ((Finset.univ.filter fun u₁ : U₁ => f₁ u₁ = d).card : ℝ≥0∞) *
          (↑(Fintype.card U₁))⁻¹ *
          (((Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card : ℝ≥0∞) *
            (↑(Fintype.card U₂))⁻¹)) =
      (∑ d : D,
        ((Finset.univ.filter fun u₁ : U₁ => f₁ u₁ = d).card : ℝ≥0∞) *
          ((Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card : ℝ≥0∞)) *
        ((↑(Fintype.card U₁))⁻¹ * (↑(Fintype.card U₂))⁻¹) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hcast]
  have hsum_cast :
      (∑ d : D,
        ((Finset.univ.filter fun u₁ : U₁ => f₁ u₁ = d).card : ℝ≥0∞) *
          ((Finset.univ.filter fun u₂ : U₂ => f₂ d u₂ = e).card : ℝ≥0∞)) =
      ((Finset.univ.filter fun p : U₁ × U₂ => f₂ (f₁ p.1) p.2 = e).card : ℝ≥0∞) := by
    norm_cast
  rw [hsum_cast, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
    (Or.inl (by exact_mod_cast hU₁.ne')) (Or.inl (ENNReal.natCast_ne_top _))]

private lemma piPMF_uniformPush {w : ℕ} {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D]
    (hU : 0 < Fintype.card U) (hUw : 0 < Fintype.card (Fin w → U)) (f : Fin w → U → D) :
    piPMF (fun i : Fin w => uniformPush hU (f i)) =
      uniformPush hUw (fun (u : Fin w → U) i => f i (u i)) := by
  classical
  ext g
  rw [piPMF_apply, uniformPush_apply]
  simp only [uniformPush_apply, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hcard_fun : (Fintype.card (Fin w → U) : ℝ≥0∞)⁻¹ = ((Fintype.card U : ℝ≥0∞)⁻¹) ^ w := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  rw [hcard_fun]
  congr 1
  have hpi :
      ∏ i : Fin w, (Finset.univ.filter fun u : U => f i u = g i).card =
        (Finset.univ.filter fun u : Fin w → U => (fun i => f i (u i)) = g).card := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext u
    simp [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
  exact_mod_cast hpi

private lemma list_zipIdx_succ {α : Type*} :
    ∀ (L : List α) (k : ℕ), L.zipIdx (k + 1) = (L.zipIdx k).map (fun p => (p.1, p.2 + 1))
  | [], _ => rfl
  | _ :: xs, k => by simp [List.zipIdx_cons, list_zipIdx_succ xs (k + 1)]

private lemma foldPMFKernels_uniformPush {D : Type*} [Fintype D] [DecidableEq D]
    (step : D → GateCode × List Bool → D) (tb : ℕ) :
    ∀ (L : List GateCode) {U : Type*} [Fintype U] [Nonempty U] (f₀ : U → D),
      foldPMFKernels (uniformPush (Fintype.card_pos (α := U)) f₀)
        (L.map fun gc => fun d =>
          uniformPush (Fintype.card_pos (α := Fin tb → Bool))
            (fun r => step d (gc, List.ofFn r))) =
      uniformPush (Fintype.card_pos (α := U × (Fin L.length → Fin tb → Bool)))
        (fun p =>
          (L.zipIdx.map fun gr =>
            (gr.1, if hidx : gr.2 < L.length then List.ofFn (p.2 ⟨gr.2, hidx⟩) else [])).foldl
            step (f₀ p.1))
  | [], U, _, _, f₀ => by
    simp only [List.map_nil, foldPMFKernels_nil, List.zipIdx_nil, List.foldl_nil]
    let e : U × (Fin 0 → Fin tb → Bool) ≃ U := Equiv.prodUnique U (Fin 0 → Fin tb → Bool)
    exact (uniformPush_equiv (Fintype.card_pos (α := U × (Fin 0 → Fin tb → Bool)))
      (Fintype.card_pos (α := U)) e f₀).symm
  | gc :: rest, U, _, _, f₀ => by
    simp only [List.map_cons, foldPMFKernels_cons]
    have hbind :
        ((uniformPush (Fintype.card_pos (α := U)) f₀).bind fun d =>
          uniformPush (Fintype.card_pos (α := Fin tb → Bool))
            (fun r => step d (gc, List.ofFn r))) =
        uniformPush (Fintype.card_pos (α := U × (Fin tb → Bool)))
          (fun p => step (f₀ p.1) (gc, List.ofFn p.2)) :=
      uniformPush_bind _ _ _ _ _
    rw [hbind, foldPMFKernels_uniformPush step tb rest]
    let e : (U × (Fin tb → Bool)) × (Fin rest.length → Fin tb → Bool) ≃
        U × (Fin (gc :: rest).length → Fin tb → Bool) :=
      { toFun := fun p => (p.1.1, Fin.cons p.1.2 p.2)
        invFun := fun q => ((q.1, q.2 0), fun i => q.2 i.succ)
        left_inv := fun ⟨⟨u, r⟩, vs⟩ => by ext <;> simp
        right_inv := fun ⟨u, vs⟩ => by
          ext i
          · rfl
          · refine Fin.cases ?_ ?_ i <;> simp }
    rw [← uniformPush_equiv
      (Fintype.card_pos (α := (U × (Fin tb → Bool)) × (Fin rest.length → Fin tb → Bool)))
      (Fintype.card_pos (α := U × (Fin (gc :: rest).length → Fin tb → Bool))) e]
    congr 1
    funext ⟨⟨u, r⟩, vs⟩
    simp only [Function.comp_def, e, List.zipIdx_cons, List.map_cons, Nat.zero_lt_succ,
      ↓reduceDIte, List.foldl_cons, List.length_cons]
    have hzip : rest.zipIdx 1 = (rest.zipIdx 0).map (fun gr => (gr.1, gr.2 + 1)) :=
      list_zipIdx_succ rest 0
    rw [hzip, List.map_map]
    congr 1
    refine List.map_congr_left fun gr hgr => ?_
    simp only [Function.comp_def]
    by_cases hlt : gr.2 < rest.length
    · have hlt1 : gr.2 + 1 < rest.length + 1 := Nat.succ_lt_succ hlt
      simp only [hlt, hlt1, ↓reduceDIte]
      congr 1
    · have hlt1 : ¬ (gr.2 + 1 < rest.length + 1) := by omega
      simp [hlt, hlt1]

/-- Section-local `Fintype` instance on `FactorizedOnticState` for finite factors. -/
local instance instFintypeFactorizedOnticStateDisc {w : ℕ} {Λ₁ Λ₂ : Type*}
    [Fintype Λ₁] [Fintype Λ₂] : Fintype (FactorizedOnticState w Λ₁ Λ₂) :=
  Fintype.ofEquiv ((Fin w → Λ₁) × ({p : Fin w × Fin w // p.1 < p.2} → Λ₂))
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.localState, s.pairState),
     fun _ => rfl, fun _ => rfl⟩

/-- Section-local `DecidableEq` instance on `FactorizedOnticState`. -/
noncomputable local instance instDecidableEqFactorizedOnticStateDisc {w : ℕ} {Λ₁ Λ₂ : Type*} :
    DecidableEq (FactorizedOnticState w Λ₁ Λ₂) :=
  Classical.decEq _

/-- A **discretizable continuous-variable locally factorized ontological model** for a
`Cslib.Quantum.UniformCircuitFamily` `F` (`main.tex:344-345, 414-420`):
bundles a general measurable (possibly continuous-variable) locally factorized model
`model n : MeasurableFactorizedModel (F.width n) (Λ₁ n) (Λ₂ n)` reproducing `F.acceptProb x` for
`N < x.length`, together with polynomial-width measurable finite partitions `(q₁ n, q₂ n)`,
polynomial-time discrete samplers (`initSample`, `updateH`, `updateNot`, `updateCnot`,
`updateToffoli`, `readoutSample`), and per-step TV error bounds summing to at most `1/6 - 1/gap`. -/
structure DiscretizableMeasurableModel (F : UniformCircuitFamily) (N : ℕ) where
  /-- Single-qubit measurable ontic space `Λ₁ n` at input length `n`. -/
  Λ₁ : ℕ → Type
  /-- Pairwise nonlocal measurable ontic space `Λ₂ n` at input length `n`. -/
  Λ₂ : ℕ → Type
  /-- Measurable space structure on `Λ₁ n`. -/
  [meas₁ : ∀ n, MeasurableSpace (Λ₁ n)]
  /-- Measurable space structure on `Λ₂ n`. -/
  [meas₂ : ∀ n, MeasurableSpace (Λ₂ n)]
  /-- Underlying measurable locally factorized ontological model at input length `n`. -/
  model : ∀ n, MeasurableFactorizedModel (F.width n) (Λ₁ n) (Λ₂ n)
  /-- Exact reproduction of `F.acceptProb x` by `model x.length` for `N < x.length`. -/
  continuous_reproduces : ∀ x : List Bool, N < x.length →
    (model x.length).simulateAcceptProb (F.width_pos x.length) (F.gates x.length)
      (inputState (F.width x.length) x) = F.acceptProb x
  /-- Bit-width bound for encoded single-qubit discretized states. -/
  stateBits₁ : ℕ → ℕ
  /-- Bit-width bound for encoded pairwise discretized states. -/
  stateBits₂ : ℕ → ℕ
  /-- Cardinality of the discretized single-qubit partition `Fin (k₁ n)`. -/
  k₁ : ℕ → ℕ
  /-- Cardinality of the discretized pairwise partition `Fin (k₂ n)`. -/
  k₂ : ℕ → ℕ
  hk₁ : ∀ n, 0 < k₁ n
  hk₂ : ∀ n, 0 < k₂ n
  hk₁_le : ∀ n, k₁ n ≤ 2 ^ stateBits₁ n
  hk₂_le : ∀ n, k₂ n ≤ 2 ^ stateBits₂ n
  poly_stateBits₁ : ComputableInPolyTime stateBits₁ encUnary encUnary
  poly_stateBits₂ : ComputableInPolyTime stateBits₂ encUnary encUnary
  /-- Number of uniform random bits per wire for discretized Step 1.a sampling. -/
  initBits : ℕ → ℕ
  /-- Number of uniform random bits per gate for discretized stochastic transition updates. -/
  transBits : ℕ → ℕ
  /-- Number of uniform random bits for discretized Step 4 qubit-`0` readout. -/
  readoutBits : ℕ → ℕ
  poly_initBits : ComputableInPolyTime initBits encUnary encUnary
  poly_transBits : ComputableInPolyTime transBits encUnary encUnary
  poly_readoutBits : ComputableInPolyTime readoutBits encUnary encUnary
  /-- Measurable finite partition map on `Λ₁ n`. -/
  q₁ : ∀ n, Λ₁ n → Fin (k₁ n)
  hq₁ : ∀ n d, MeasurableSet (q₁ n ⁻¹' {d})
  /-- Measurable finite partition map on `Λ₂ n`. -/
  q₂ : ∀ n, Λ₂ n → Fin (k₂ n)
  hq₂ : ∀ n d, MeasurableSet (q₂ n ⁻¹' {d})
  hq₂_zero : ∀ n, q₂ n (model n).pairZero = ⟨0, hk₂ n⟩
  /-- Polynomial-time discretized initial state sampler `(n, bit, coinBits) ↦ v < k₁ n`. -/
  initSample : ℕ → Bool → List Bool → ℕ
  initSample_lt : ∀ n b r, initSample n b r < k₁ n
  poly_initSample : ComputableInPolyTime
    (fun p : (ℕ × Bool) × List Bool => initSample p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encBool) encBits) encNat
  /-- Polynomial-time discretized Hadamard transition sampler. -/
  updateH : ℕ → ℕ → List Bool → ℕ
  updateH_lt : ∀ n v r, v < k₁ n → updateH n v r < k₁ n
  poly_updateH : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => updateH p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encNat
  /-- Polynomial-time discretized NOT transition sampler. -/
  updateNot : ℕ → ℕ → List Bool → ℕ
  updateNot_lt : ∀ n v r, v < k₁ n → updateNot n v r < k₁ n
  poly_updateNot : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => updateNot p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encNat
  /-- Polynomial-time discretized CNOT transition sampler. -/
  updateCnot : ℕ → ℕ × ℕ × ℕ → List Bool → ℕ × ℕ × ℕ
  updateCnot_lt : ∀ n vc vt vp r, vc < k₁ n → vt < k₁ n → vp < k₂ n →
    (updateCnot n (vc, vt, vp) r).1 < k₁ n ∧
    (updateCnot n (vc, vt, vp) r).2.1 < k₁ n ∧
    (updateCnot n (vc, vt, vp) r).2.2 < k₂ n
  poly_updateCnot : ComputableInPolyTime
    (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => updateCnot p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encBits)
    (encPair encNat (encPair encNat encNat))
  /-- Polynomial-time discretized Toffoli transition sampler. -/
  updateToffoli : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → List Bool → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  updateToffoli_lt : ∀ n v1 v2 vt p12 p1t p2t r,
    v1 < k₁ n → v2 < k₁ n → vt < k₁ n → p12 < k₂ n → p1t < k₂ n → p2t < k₂ n →
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.1 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.2.1 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.2.2 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.1 < k₂ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.2.1 < k₂ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.2.2 < k₂ n
  poly_updateToffoli : ComputableInPolyTime
    (fun p : (ℕ × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) × List Bool => updateToffoli p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary
      (encPair (encPair encNat (encPair encNat encNat))
        (encPair encNat (encPair encNat encNat))))
      encBits)
    (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
  /-- Polynomial-time discretized readout sampler on qubit `0`. -/
  readoutSample : ℕ → ℕ → List Bool → Bool
  poly_readoutSample : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => readoutSample p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encBool
  /-- Total-variation error bound per wire for initial-distribution discretization. -/
  errInit : ℕ → ℝ
  /-- Total-variation error bound per gate for transition-kernel discretization. -/
  errGate : ℕ → ℝ
  /-- Pointwise readout probability error bound for readout discretization. -/
  errMeas : ℕ → ℝ
  herrGate : ∀ n, 0 ≤ errGate n
  hinit_err : ∀ n (b : Bool),
    let _ : MeasurableSpace (Λ₁ n) := meas₁ n
    let _ : IsProbabilityMeasure ((model n).initMeas b) := (model n).isProb_init b
    tvDist (quantizePMF ((model n).initMeas b) (q₁ n) (hq₁ n))
      (uniformPush (Fintype.card_pos (α := Fin (initBits n) → Bool))
        (fun r => ⟨initSample n b (List.ofFn r), initSample_lt n b _⟩)) ≤ errInit n
  hstep_err : ∀ n (i : Fin (F.gates n).length)
      (s : FactorizedOnticState (F.width n) (Λ₁ n) (Λ₂ n)),
    let _ : MeasurableSpace (Λ₁ n) := meas₁ n
    let _ : MeasurableSpace (Λ₂ n) := meas₂ n
    let _ : MeasurableSpace (FactorizedOnticState (F.width n) (Λ₁ n) (Λ₂ n)) :=
      factorizedMeasSpace (F.width n) (Λ₁ n) (Λ₂ n)
    let _ : IsProbabilityMeasure (((model n).stepKernel (F.gates n)[i]).1 s) :=
      ((model n).stepKernel (F.gates n)[i]).2.isProbabilityMeasure s
    let qS : FactorizedOnticState (F.width n) (Λ₁ n) (Λ₂ n) →
        FactorizedOnticState (F.width n) (Fin (k₁ n)) (Fin (k₂ n)) :=
      fun s => ⟨fun j => q₁ n (s.localState j), fun p => q₂ n (s.pairState p)⟩
    let step := approxFactorizedStepCode (k₁ := k₁ n) (k₂ := k₂ n) (w := F.width n)
      (fun v r => ⟨updateH n v.1 r, updateH_lt n _ _ v.2⟩)
      (fun v r => ⟨updateNot n v.1 r, updateNot_lt n _ _ v.2⟩)
      (fun p r =>
        let o := updateCnot n (p.1.1, p.2.1.1, p.2.2.1) r
        let h := updateCnot_lt n _ _ _ r p.1.2 p.2.1.2 p.2.2.2
        (⟨o.1, h.1⟩, ⟨o.2.1, h.2.1⟩, ⟨o.2.2, h.2.2⟩))
      (fun p r =>
        let o := updateToffoli n
          ((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1.1, p.2.2.2.1)) r
        let h := updateToffoli_lt n _ _ _ _ _ _ r p.1.1.2 p.1.2.1.2 p.1.2.2.2
          p.2.1.2 p.2.2.1.2 p.2.2.2.2
        ((⟨o.1.1, h.1⟩, ⟨o.1.2.1, h.2.1⟩, ⟨o.1.2.2, h.2.2.1⟩),
         (⟨o.2.1, h.2.2.2.1⟩, ⟨o.2.2.1, h.2.2.2.2.1⟩, ⟨o.2.2.2, h.2.2.2.2.2⟩)))
    tvDist
      (quantizePMF (((model n).stepKernel (F.gates n)[i]).1 s) qS
        (quantize_factorizedState_measurable (q₁ n) (hq₁ n) (q₂ n) (hq₂ n)))
      (uniformPush (Fintype.card_pos (α := Fin (transBits n) → Bool))
        (fun r => step (qS s) ((F.gates n)[i], List.ofFn r))) ≤ errGate n
  hmeas_err : ∀ n (v : Λ₁ n),
    let _ : MeasurableSpace (Λ₁ n) := meas₁ n
    |((model n).readout v {true}).toReal -
      ((uniformPush (Fintype.card_pos (α := Fin (readoutBits n) → Bool))
        (fun r => readoutSample n (q₁ n v).1 (List.ofFn r))) true).toReal| ≤ errMeas n
  /-- Advantage margin parameter (`totalError ≤ 1/6 - 1/gap`). -/
  gap : ℕ
  hgap : 0 < gap
  herror_budget : ∀ n, N < n →
    (F.width n : ℝ) * errInit n + ((F.gates n).length : ℝ) * errGate n + errMeas n ≤
      (1 : ℝ) / 6 - 1 / (gap : ℝ)

namespace DiscretizableMeasurableModel

private noncomputable def discreteStep {F : UniformCircuitFamily} {N : ℕ}
    (M : DiscretizableMeasurableModel F N) (n : ℕ) :
    FactorizedOnticState (F.width n) (Fin (M.k₁ n)) (Fin (M.k₂ n)) →
      GateCode × List Bool →
      FactorizedOnticState (F.width n) (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
  approxFactorizedStepCode (k₁ := M.k₁ n) (k₂ := M.k₂ n) (w := F.width n)
    (fun v r => ⟨M.updateH n v.1 r, M.updateH_lt n _ _ v.2⟩)
    (fun v r => ⟨M.updateNot n v.1 r, M.updateNot_lt n _ _ v.2⟩)
    (fun p r =>
      let o := M.updateCnot n (p.1.1, p.2.1.1, p.2.2.1) r
      let h := M.updateCnot_lt n _ _ _ r p.1.2 p.2.1.2 p.2.2.2
      (⟨o.1, h.1⟩, ⟨o.2.1, h.2.1⟩, ⟨o.2.2, h.2.2⟩))
    (fun p r =>
      let o := M.updateToffoli n
        ((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1.1, p.2.2.2.1)) r
      let h := M.updateToffoli_lt n _ _ _ _ _ _ r p.1.1.2 p.1.2.1.2 p.1.2.2.2
        p.2.1.2 p.2.2.1.2 p.2.2.2.2
      ((⟨o.1.1, h.1⟩, ⟨o.1.2.1, h.2.1⟩, ⟨o.1.2.2, h.2.2.1⟩),
       (⟨o.2.1, h.2.2.2.1⟩, ⟨o.2.2.1, h.2.2.2.2.1⟩, ⟨o.2.2.2, h.2.2.2.2.2⟩)))

private noncomputable def initPMF {F : UniformCircuitFamily} {N : ℕ}
    (M : DiscretizableMeasurableModel F N) (n : ℕ) (b : Bool) : PMF (Fin (M.k₁ n)) :=
  uniformPush (Fintype.card_pos (α := Fin (M.initBits n) → Bool))
    (fun r => ⟨M.initSample n b (List.ofFn r), M.initSample_lt n b _⟩)

private noncomputable def stepPMF {F : UniformCircuitFamily} {N : ℕ}
    (M : DiscretizableMeasurableModel F N) (n : ℕ) (gc : GateCode)
    (d : FactorizedOnticState (F.width n) (Fin (M.k₁ n)) (Fin (M.k₂ n))) :
    PMF (FactorizedOnticState (F.width n) (Fin (M.k₁ n)) (Fin (M.k₂ n))) :=
  uniformPush (Fintype.card_pos (α := Fin (M.transBits n) → Bool))
    (fun r => M.discreteStep n d (gc, List.ofFn r))

private noncomputable def readoutPMF {F : UniformCircuitFamily} {N : ℕ}
    (M : DiscretizableMeasurableModel F N) (n : ℕ) (v : Fin (M.k₁ n)) : PMF Bool :=
  uniformPush (Fintype.card_pos (α := Fin (M.readoutBits n) → Bool))
    (fun r => M.readoutSample n v.1 (List.ofFn r))

/-- Extract an `ApproxDiscretizedFactorizedModel F N` from any `DiscretizableMeasurableModel F N`
via `MeasurableDiscretization.measurableFactorizedModel_discretize_error`. -/
def toApproxDiscretized {F : UniformCircuitFamily} {N : ℕ}
    (M : DiscretizableMeasurableModel F N) : ApproxDiscretizedFactorizedModel F N where
  stateBits₁ := M.stateBits₁
  stateBits₂ := M.stateBits₂
  k₁ := M.k₁
  k₂ := M.k₂
  hk₁ := M.hk₁
  hk₂ := M.hk₂
  hk₁_le := M.hk₁_le
  hk₂_le := M.hk₂_le
  poly_stateBits₁ := M.poly_stateBits₁
  poly_stateBits₂ := M.poly_stateBits₂
  initBits := M.initBits
  transBits := M.transBits
  readoutBits := M.readoutBits
  poly_initBits := M.poly_initBits
  poly_transBits := M.poly_transBits
  poly_readoutBits := M.poly_readoutBits
  initSample := M.initSample
  initSample_lt := M.initSample_lt
  poly_initSample := M.poly_initSample
  updateH := M.updateH
  updateH_lt := M.updateH_lt
  poly_updateH := M.poly_updateH
  updateNot := M.updateNot
  updateNot_lt := M.updateNot_lt
  poly_updateNot := M.poly_updateNot
  updateCnot := M.updateCnot
  updateCnot_lt := M.updateCnot_lt
  poly_updateCnot := M.poly_updateCnot
  updateToffoli := M.updateToffoli
  updateToffoli_lt := M.updateToffoli_lt
  poly_updateToffoli := M.poly_updateToffoli
  readoutSample := M.readoutSample
  poly_readoutSample := M.poly_readoutSample
  gap := M.gap
  hgap := M.hgap
  approx_reproduces x hx := by
    classical
    let n := x.length
    let w := F.width n
    let g := (F.gates n).length
    let _ : MeasurableSpace (M.Λ₁ n) := M.meas₁ n
    let _ : MeasurableSpace (M.Λ₂ n) := M.meas₂ n
    let μd₀ : PMF (FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) :=
      (piPMF fun i => M.initPMF n (inputState w x i)).map
        (fun loc => ⟨loc, fun _ => ⟨0, M.hk₂ n⟩⟩)
    let stepsd := (F.gates n).map (M.stepPMF n)
    have herr := measurableFactorizedModel_discretize_error (F.width_pos n) (M.hk₁ n) (M.hk₂ n)
      (M.model n) (M.q₁ n) (M.hq₁ n) (M.q₂ n) (M.hq₂ n) (M.hq₂_zero n)
      (M.initPMF n) (F.gates n) stepsd (by simp [stepsd]) (M.readoutPMF n)
      (inputState w x) (M.herrGate n) (M.hinit_err n)
      (fun i s => by
        simpa [stepsd, List.getElem_map, DiscretizableMeasurableModel.stepPMF,
          DiscretizableMeasurableModel.discreteStep] using M.hstep_err n i s)
      (M.hmeas_err n)
    have hinit_up : μd₀ =
        uniformPush (Fintype.card_pos (α := Fin w → Fin (M.initBits n) → Bool))
          (fun u => ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (u i)),
            M.initSample_lt n _ _⟩, fun _ => ⟨0, M.hk₂ n⟩⟩) := by
      unfold μd₀ initPMF
      rw [piPMF_uniformPush _ (Fintype.card_pos (α := Fin w → Fin (M.initBits n) → Bool)),
        uniformPush_map]
    have hfold_up : foldPMFKernels μd₀ stepsd =
        uniformPush (Fintype.card_pos (α := (Fin w → Fin (M.initBits n) → Bool) ×
            (Fin g → Fin (M.transBits n) → Bool)))
          (fun p =>
            ((F.gates n).zipIdx.map fun gr =>
              (gr.1, if hidx : gr.2 < g then List.ofFn (p.2 ⟨gr.2, hidx⟩) else [])).foldl
              (M.discreteStep n)
              ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (p.1 i)),
                M.initSample_lt n _ _⟩, fun _ => ⟨0, M.hk₂ n⟩⟩) := by
      rw [hinit_up]
      exact foldPMFKernels_uniformPush (M.discreteStep n) (M.transBits n) (F.gates n) _
    have hfinal_up : (foldPMFKernels μd₀ stepsd).bind
        (fun d => M.readoutPMF n (d.localState ⟨0, F.width_pos n⟩)) =
        uniformPush (Fintype.card_pos (α := (Fin w → Fin (M.initBits n) → Bool) ×
            (Fin g → Fin (M.transBits n) → Bool) × (Fin (M.readoutBits n) → Bool)))
          (fun uvz =>
            let s0 : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
              ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (uvz.1 i)),
                M.initSample_lt n _ _⟩, fun _ => ⟨0, M.hk₂ n⟩⟩
            let sD := ((F.gates n).zipIdx.map fun gr =>
              (gr.1, if hidx : gr.2 < g then List.ofFn (uvz.2.1 ⟨gr.2, hidx⟩) else [])).foldl
                (M.discreteStep n) s0
            M.readoutSample n (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn uvz.2.2)) := by
      rw [hfold_up]
      unfold readoutPMF
      rw [uniformPush_bind
        (Fintype.card_pos (α := (Fin w → Fin (M.initBits n) → Bool) ×
          (Fin g → Fin (M.transBits n) → Bool)))
        (Fintype.card_pos (α := Fin (M.readoutBits n) → Bool))
        (Fintype.card_pos (α := ((Fin w → Fin (M.initBits n) → Bool) ×
          (Fin g → Fin (M.transBits n) → Bool)) × (Fin (M.readoutBits n) → Bool)))]
      let e : (Fin w → Fin (M.initBits n) → Bool) ×
          (Fin g → Fin (M.transBits n) → Bool) × (Fin (M.readoutBits n) → Bool) ≃
          ((Fin w → Fin (M.initBits n) → Bool) ×
            (Fin g → Fin (M.transBits n) → Bool)) × (Fin (M.readoutBits n) → Bool) :=
        (Equiv.prodAssoc _ _ _).symm
      exact (uniformPush_equiv _ _ e _).symm
    have hprob_eq :
        ((foldPMFKernels μd₀ stepsd).bind
          (fun d => M.readoutPMF n (d.localState ⟨0, F.width_pos n⟩)) true).toReal =
        ((Finset.univ.filter fun uvz : (Fin w → Fin (M.initBits n) → Bool) ×
            (Fin g → Fin (M.transBits n) → Bool) × (Fin (M.readoutBits n) → Bool) =>
          (let s0 : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
            ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (uvz.1 i)),
              M.initSample_lt n _ _⟩, fun _ => ⟨0, M.hk₂ n⟩⟩
           let sD := ((F.gates n).zipIdx.map fun gr =>
            (gr.1, if hidx : gr.2 < g then List.ofFn (uvz.2.1 ⟨gr.2, hidx⟩) else [])).foldl
              (M.discreteStep n) s0
           M.readoutSample n
             (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn uvz.2.2)) = true).card : ℝ) /
          (2 : ℝ) ^ (w * M.initBits n + g * M.transBits n + M.readoutBits n) := by
      rw [hfinal_up, uniformPush_toReal]
      have hcard_prod : (Fintype.card ((Fin w → Fin (M.initBits n) → Bool) ×
          (Fin g → Fin (M.transBits n) → Bool) × (Fin (M.readoutBits n) → Bool)) : ℝ) =
          (2 : ℝ) ^ (w * M.initBits n + g * M.transBits n + M.readoutBits n) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm w, mul_comm g, add_assoc]
      rw [hcard_prod]
    dsimp only at herr
    rw [M.continuous_reproduces x hx] at herr
    rw [hprob_eq] at herr
    rw [abs_sub_comm] at herr
    exact herr.trans (M.herror_budget x.length hx)

end DiscretizableMeasurableModel

/-- **Continuous-Variable Discretization `BPP` Simulation Theorem (`main.tex:344-345, 414-420`)**:
if `F` decides `A` with `BQP` bounded error and admits a `DiscretizableMeasurableModel F N`
(an arbitrary continuous-variable `MeasurableFactorizedModel` with polynomial-width measurable
partitions, polynomial-time discrete samplers, and TV discretization error `≤ 1/6 - 1/gap`), then
**`A ∈ Cslib.Complexity.BPP enc`**. -/
theorem mem_BPP_of_discretizable_measurableFactorizedModel {α : Type} (enc : α ↪ List Bool)
    (A : Set α) (F : UniformCircuitFamily) (N : ℕ)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (M : DiscretizableMeasurableModel F N) :
    A ∈ BPP enc :=
  mem_BPP_of_approxDiscretizedFactorizedModel enc A F N hdec M.toApproxDiscretized

/-- **Contrapositive for Continuous-Variable Discretizable Models (`main.tex:419-420`)**:
if `A ∉ BPP enc` and `F` decides `A` with `BQP` bounded error, then `F` admits **no**
`DiscretizableMeasurableModel F N` for any cutoff `N`. -/
theorem no_discretizable_measurableFactorizedModel_of_not_mem_BPP {α : Type} (enc : α ↪ List Bool)
    (A : Set α) (hnotBPP : A ∉ BPP enc) (F : UniformCircuitFamily)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (N : ℕ) :
    IsEmpty (DiscretizableMeasurableModel F N) :=
  ⟨fun M => hnotBPP (mem_BPP_of_discretizable_measurableFactorizedModel enc A F N hdec M)⟩

end Papers.arxiv_2112_00024
