module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2104_04800.JetOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Smoothness, Restricted Total Derivatives, and Jacobi Last Multipliers

Formalizes the smoothness, top-coordinate linearity, restricted total derivative calculus, and
Jacobi last multiplier identity of Section 1 and Section 2 of C. Muriel and M. C. Nucci,
*Generalized symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`):

1. **General `iterDiffOp` smoothness and diagonal partial derivatives**: for any open set
   `V : Set ℝ` and smooth function `g : ℝ → ℝ` on `V`, `iterDiffOp g n` is `C^∞` on `{u₀ ∈ V}`
   in the finite jet coordinates `(u₀, ..., uₙ)` (`iterDiffOp_contDiff_and_diag`,
   `iterDiffOp_contDiffOn`), satisfies `∂_{uₙ}(D_g^n u) = 1` (`partialU_iterDiffOp_self`),
   vanishes under `∂_{uₗ}` for `l > n` (`partialU_iterDiffOp_of_gt`), and is affine with unit slope
   in the top coordinate `uₙ` (`iterDiffOp_update_top`).
2. **Specialization to the three parameter domains of `P_n = (D_t + k u^m)^n(u)`**:
   - Real exponents `m : ℝ` on `{u₀ > 0}` (`chainPoly_contDiff_and_diag`, `chainPoly_contDiffOn`,
     `partialU_chainPoly_self`, `partialU_chainPoly_of_gt`, `chainPoly_update_top`).
   - Integer exponents `m : ℤ` on `{u₀ ≠ 0}` (`chainPoly_int_contDiff_and_diag`,
     `chainPoly_int_contDiffOn`, `partialU_chainPoly_int_self`, `chainPoly_int_update_top`).
   - Natural exponents `m : ℕ` on all of `ℝ` (`chainPoly_nat_contDiff_and_diag`,
     `chainPoly_nat_contDiff`, `partialU_chainPoly_nat_self`, `chainPoly_nat_update_top`).
3. **Jet restriction `restrictJet` and restricted total derivative `A_n`**: restriction of jet
   points to `{P_n = 0}` (`restrictJet`, `chainPoly_restrictJet_eq_zero`), the restricted total
   derivative `A_n` (`restrictedTotalDeriv`,
   `restrictedTotalDeriv_eq_totalDeriv_of_chainPoly_eq_zero`), and the action of `A_n` on
   lower-order chain elements `P_{l-1}` (`restrictedTotalDeriv_chainPoly_lt`,
   `restrictedTotalDeriv_chainPoly_pred`).
4. **Jacobi last multiplier identity (Eq. (6))**: for `M_n = (P_{n-1})^{-(n+m)}`
   (`jacobiLastMultiplier`), proves `A_n(M_n) = k (n + m) u₀^m M_n` on `{u₀ > 0}` for `m : ℝ`
   (`restrictedTotalDeriv_jacobiLastMultiplier`), on `{u₀ ≠ 0}` for `m : ℤ`
   (`restrictedTotalDeriv_jacobiLastMultiplier_int`), and everywhere for `m : ℕ`.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset

/-! ### 1. General Smoothness and Diagonal Derivatives for `iterDiffOp` -/

private lemma iterDiffOp_indep_t (g : ℝ → ℝ) :
    ∀ (n : ℕ) (t s : ℝ) (u : ℕ → ℝ), iterDiffOp g n (t, u) = iterDiffOp g n (s, u)
  | 0, _, _, _ => rfl
  | n + 1, t, s, u => by
    have hind := iterDiffOp_indep_t g n
    have ht1 : (fun s' ↦ iterDiffOp g n (s', u)) = fun _ ↦ iterDiffOp g n (s, u) :=
      funext fun s' ↦ hind s' s u
    simp only [iterDiffOp_succ, diffOp_def, totalDeriv_def, partialT_def, partialU_def, jetU_mk,
      ht1, deriv_const, zero_add]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      have hupd : (fun x ↦ iterDiffOp g n (t, Function.update u j x)) =
          fun x ↦ iterDiffOp g n (s, Function.update u j x) :=
        funext fun x ↦ hind t s (Function.update u j x)
      rw [hupd]
    · rw [hind t s u]

private lemma partialT_iterDiffOp (g : ℝ → ℝ) (n : ℕ) (p : JetPoint) :
    partialT (iterDiffOp g n) p = 0 := by
  have hconst : (fun s ↦ iterDiffOp g n (s, p.2)) = fun _ ↦ iterDiffOp g n p :=
    funext fun s ↦ iterDiffOp_indep_t g n s p.1 p.2
  simp [partialT_def, hconst]

private lemma iterDiffOp_succ_update_top {g : ℝ → ℝ} {V : Set ℝ} {n : ℕ}
    (hdiag : ∀ q : JetPoint, jetU 0 q ∈ V → partialU n (iterDiffOp g n) q = 1)
    {p : JetPoint} (hp : jetU 0 p ∈ V) (s : ℝ) :
    iterDiffOp g (n + 1) (p.1, Function.update p.2 (n + 1) s) =
      iterDiffOp g (n + 1) p + (s - p.2 (n + 1)) := by
  let u_s : ℕ → ℝ := Function.update p.2 (n + 1) s
  have hu0 : u_s 0 = p.2 0 := Function.update_of_ne (by omega : (0 : ℕ) ≠ n + 1) s p.2
  have hFn_eq : iterDiffOp g n (p.1, u_s) = iterDiffOp g n p :=
    hasJetOrder_iterDiffOp g n p.1 u_s p.2 fun j hj ↦
      Function.update_of_ne (by omega : j ≠ n + 1) s p.2
  have hsum_eq :
      ∑ j ∈ range (n + 1), u_s (j + 1) * partialU j (iterDiffOp g n) (p.1, u_s) =
        (∑ j ∈ range n, p.2 (j + 1) * partialU j (iterDiffOp g n) p) + s := by
    rw [sum_range_succ]
    have hinit :
        ∑ j ∈ range n, u_s (j + 1) * partialU j (iterDiffOp g n) (p.1, u_s) =
          ∑ j ∈ range n, p.2 (j + 1) * partialU j (iterDiffOp g n) p := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := mem_range.mp hj
      have huv1 : u_s (j + 1) = p.2 (j + 1) :=
        Function.update_of_ne (by omega : j + 1 ≠ n + 1) s p.2
      have hpu : partialU j (iterDiffOp g n) (p.1, u_s) = partialU j (iterDiffOp g n) p := by
        rw [partialU_def, partialU_def]
        have huvj : u_s j = p.2 j := Function.update_of_ne (by omega : j ≠ n + 1) s p.2
        have hfun : (fun x ↦ iterDiffOp g n (p.1, Function.update u_s j x)) =
            fun x ↦ iterDiffOp g n (p.1, Function.update p.2 j x) := by
          ext x
          refine hasJetOrder_iterDiffOp g n p.1 _ _ fun r hr ↦ ?_
          by_cases hrj : r = j
          · subst hrj; simp
          · simp [Function.update_of_ne hrj, u_s,
              Function.update_of_ne (by omega : r ≠ n + 1)]
        dsimp only
        rw [huvj, hfun]
      rw [huv1, hpu]
    have htop_u : u_s (n + 1) = s := Function.update_self (n + 1) s p.2
    have htop_pu : partialU n (iterDiffOp g n) (p.1, u_s) = 1 := by
      refine hdiag (p.1, u_s) ?_
      simpa [jetU_def, hu0] using hp
    rw [hinit, htop_u, htop_pu, mul_one]
  have hsum_p :
      ∑ j ∈ range (n + 1), p.2 (j + 1) * partialU j (iterDiffOp g n) p =
        (∑ j ∈ range n, p.2 (j + 1) * partialU j (iterDiffOp g n) p) + p.2 (n + 1) := by
    rw [sum_range_succ, hdiag p hp, mul_one]
  simp only [iterDiffOp_succ, diffOp_def, totalDeriv_def, partialT_iterDiffOp, zero_add, jetU_mk]
  change (∑ j ∈ range (n + 1), u_s (j + 1) * partialU j (iterDiffOp g n) (p.1, u_s)) +
      g (u_s 0) * iterDiffOp g n (p.1, u_s) =
    (∑ j ∈ range (n + 1), p.2 (j + 1) * partialU j (iterDiffOp g n) p) +
      g (jetU 0 p) * iterDiffOp g n p + (s - p.2 (n + 1))
  rw [hsum_eq, hsum_p, hu0, hFn_eq, jetU_def]
  ring

private lemma partialU_iterDiffOp_eq_fderiv {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (n : ℕ) (t : ℝ)
    (hcd : ContDiffOn ℝ ⊤
      (fun y : Fin (n + 1) → ℝ ↦
        iterDiffOp g n (0, fun i ↦ if h : i ≤ n then y ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {y | y 0 ∈ V})
    (k : Fin (n + 1)) {x : Fin (n + 2) → ℝ} (hx : x 0 ∈ V) :
    partialU k.1 (iterDiffOp g n)
        (t, fun i ↦ if h : i ≤ n + 1 then x ⟨i, Nat.lt_succ_of_le h⟩ else 0) =
      fderiv ℝ
        (fun y : Fin (n + 1) → ℝ ↦
          iterDiffOp g n (0, fun i ↦ if h : i ≤ n then y ⟨i, Nat.lt_succ_of_le h⟩ else 0))
        (fun i : Fin (n + 1) ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (Pi.single k 1) := by
  let Fn : (Fin (n + 1) → ℝ) → ℝ :=
    fun y ↦ iterDiffOp g n (0, fun i ↦ if h : i ≤ n then y ⟨i, Nat.lt_succ_of_le h⟩ else 0)
  let u_x : ℕ → ℝ := fun i ↦ if h : i ≤ n + 1 then x ⟨i, Nat.lt_succ_of_le h⟩ else 0
  let y₀ : Fin (n + 1) → ℝ := fun i ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have hopen : IsOpen {y : Fin (n + 1) → ℝ | y 0 ∈ V} := hV.preimage (continuous_apply 0)
  have hy₀ : y₀ ∈ {y : Fin (n + 1) → ℝ | y 0 ∈ V} := hx
  have hdiff : DifferentiableAt ℝ Fn y₀ :=
    (hcd.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ y₀ + (s - u_x k.1) • Pi.single k 1)
      (Pi.single k 1) (u_x k.1) := by
    simpa using
      (((hasDerivAt_id' (u_x k.1)).sub_const (u_x k.1)).smul_const (Pi.single k 1)).const_add y₀
  have hfp : HasFDerivAt Fn (fderiv ℝ Fn y₀)
      (y₀ + (u_x k.1 - u_x k.1) • Pi.single k 1) := by
    simpa [sub_self] using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (Fn ∘ fun s : ℝ ↦ y₀ + (s - u_x k.1) • Pi.single k 1)
      (fderiv ℝ Fn y₀ (Pi.single k 1)) (u_x k.1) :=
    hfp.comp_hasDerivAt (u_x k.1) hline
  have hfun : (fun s ↦ iterDiffOp g n (t, Function.update u_x k.1 s)) =
      Fn ∘ fun s : ℝ ↦ y₀ + (s - u_x k.1) • Pi.single k 1 := by
    ext s
    dsimp only [Function.comp_apply, Fn]
    rw [iterDiffOp_indep_t g n t 0]
    refine hasJetOrder_iterDiffOp g n 0 _ _ fun i hi ↦ ?_
    have hi1 : i ≤ n + 1 := Nat.le_succ_of_le hi
    simp only [hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
    by_cases hik : i = k.1
    · subst hik
      simp [u_x]
    · have hfin : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) ≠ k := by
        intro h; exact hik (congrArg Fin.val h)
      rw [Function.update_of_ne hik, Pi.single_eq_of_ne hfin]
      simp [u_x, hi1]
  rw [partialU_def, hfun, hcomp.deriv]

/-- For any open set `V ⊆ ℝ` and smooth function `g : ℝ → ℝ` on `V`, every iterate
`iterDiffOp g n` is `C^∞` on `{x | x 0 ∈ V}` in the finite jet coordinates `(u₀, ..., uₙ)` and
satisfies the diagonal derivative identity `∂_{uₙ}(D_g^n u) = 1` on `{jetU 0 p ∈ V}`. -/
theorem iterDiffOp_contDiff_and_diag {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ ⊤ g V) :
    ∀ n : ℕ,
      (∀ t : ℝ, ContDiffOn ℝ ⊤
        (fun x : Fin (n + 1) → ℝ ↦
          iterDiffOp g n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
        {x | x 0 ∈ V}) ∧
      (∀ p : JetPoint, jetU 0 p ∈ V → partialU n (iterDiffOp g n) p = 1)
  | 0 => by
    refine ⟨fun t ↦ ?_, fun p _ ↦ partialU_jetU_self 0 p⟩
    have hfun :
        (fun x : Fin 1 → ℝ ↦
          iterDiffOp g 0 (t, fun i ↦ if h : i ≤ 0 then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)) =
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0 := by
      ext x
      simp [iterDiffOp_zero, jetU_mk]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.contDiffOn
  | n + 1 => by
    obtain ⟨hcd_n, hdiag_n⟩ := iterDiffOp_contDiff_and_diag hV hg n
    refine ⟨fun t ↦ ?_, fun p hp ↦ ?_⟩
    · let Un : Set (Fin (n + 1) → ℝ) := {y | y 0 ∈ V}
      let Usucc : Set (Fin (n + 2) → ℝ) := {x | x 0 ∈ V}
      have hUn : IsOpen Un := hV.preimage (continuous_apply 0)
      let Fn : (Fin (n + 1) → ℝ) → ℝ :=
        fun y ↦ iterDiffOp g n (0, fun i ↦ if h : i ≤ n then y ⟨i, Nat.lt_succ_of_le h⟩ else 0)
      have hFn : ContDiffOn ℝ ⊤ Fn Un := hcd_n 0
      let π : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 2)) (φ := fun _ ↦ ℝ)
            ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hmaps : Set.MapsTo π Usucc Un := fun x hx ↦ hx
      have hfderiv : ContDiffOn ℝ ⊤ (fderiv ℝ Fn) Un := hFn.fderiv_of_isOpen hUn le_top
      have hsum_cd : ContDiffOn ℝ ⊤
          (fun x : Fin (n + 2) → ℝ ↦
            ∑ k : Fin (n + 1),
              x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ *
                fderiv ℝ Fn (π x) (Pi.single k (1 : ℝ)))
          Usucc := by
        refine ContDiffOn.sum fun k _ ↦ ?_
        have hcoord : ContDiffOn ℝ ⊤
            (fun x : Fin (n + 2) → ℝ ↦ x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) Usucc :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 2)) (φ := fun _ ↦ ℝ)
            ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).contDiff.contDiffOn
        have hderiv_k : ContDiffOn ℝ ⊤
            (fun y : Fin (n + 1) → ℝ ↦ fderiv ℝ Fn y (Pi.single k (1 : ℝ))) Un :=
          hfderiv.clm_apply (contDiffOn_const (c := (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ)))
        exact hcoord.mul (hderiv_k.comp π.contDiff.contDiffOn hmaps)
      have hg_cd : ContDiffOn ℝ ⊤ (fun x : Fin (n + 2) → ℝ ↦ g (x 0)) Usucc :=
        hg.comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 2))
            (φ := fun _ ↦ ℝ) 0).contDiff.contDiffOn
          (fun _ hx ↦ hx)
      have hFn_cd : ContDiffOn ℝ ⊤ (fun x : Fin (n + 2) → ℝ ↦ Fn (π x)) Usucc :=
        hFn.comp π.contDiff.contDiffOn hmaps
      have htotal_cd : ContDiffOn ℝ ⊤
          (fun x : Fin (n + 2) → ℝ ↦
            (∑ k : Fin (n + 1),
              x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ *
                fderiv ℝ Fn (π x) (Pi.single k (1 : ℝ))) +
              g (x 0) * Fn (π x))
          Usucc := hsum_cd.add (hg_cd.mul hFn_cd)
      refine htotal_cd.congr fun x hx ↦ ?_
      let u_x : ℕ → ℝ := fun i ↦ if h : i ≤ n + 1 then x ⟨i, Nat.lt_succ_of_le h⟩ else 0
      have hu0 : u_x 0 = x 0 := by simp [u_x]
      have hFn_eq : iterDiffOp g n (t, u_x) = Fn (π x) := by
        dsimp only [Fn, π]
        rw [iterDiffOp_indep_t g n t 0]
        refine hasJetOrder_iterDiffOp g n 0 _ _ fun i hi ↦ ?_
        have hi1 : i ≤ n + 1 := Nat.le_succ_of_le hi
        simp [u_x, hi, hi1]
      have hsum_eq :
          ∑ k ∈ range (n + 1), u_x (k + 1) * partialU k (iterDiffOp g n) (t, u_x) =
            ∑ k : Fin (n + 1),
              x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ *
                fderiv ℝ Fn (π x) (Pi.single k (1 : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun k _ ↦ ?_
        have hk1 : k.1 + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp k.2)
        have huk : u_x (k.1 + 1) = x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ := by
          simp [u_x, hk1]
        have hpu := partialU_iterDiffOp_eq_fderiv hV n t (hcd_n 0) k hx
        rw [huk, hpu]
        rfl
      simp only [iterDiffOp_succ, diffOp_def, totalDeriv_def, partialT_iterDiffOp, zero_add,
        jetU_mk]
      rw [hsum_eq]
      change _ + g (u_x 0) * iterDiffOp g n (t, u_x) = _
      rw [hu0, hFn_eq]
    · have hfun :
          (fun s ↦ iterDiffOp g (n + 1) (p.1, Function.update p.2 (n + 1) s)) =
          fun s ↦ iterDiffOp g (n + 1) p + (s - p.2 (n + 1)) := by
        ext s; exact iterDiffOp_succ_update_top hdiag_n hp s
      have hd : HasDerivAt (fun s : ℝ ↦ iterDiffOp g (n + 1) p + (s - p.2 (n + 1)))
          1 (p.2 (n + 1)) := by
        simpa using ((hasDerivAt_id' (p.2 (n + 1))).sub_const (p.2 (n + 1))).const_add
          (iterDiffOp g (n + 1) p)
      rw [partialU_def, hfun, hd.deriv]

/-- Smoothness (`C^∞`) of `iterDiffOp g n` in the finite jet coordinates `(u₀, ..., uₙ)` on the
open set `{x | x 0 ∈ V}`. -/
theorem iterDiffOp_contDiffOn {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ ⊤ g V) (n : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        iterDiffOp g n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V} :=
  (iterDiffOp_contDiff_and_diag hV hg n).1 t

/-- Diagonal partial derivative identity `∂_{uₙ}(D_g^n u) = 1` on `{jetU 0 p ∈ V}`. -/
theorem partialU_iterDiffOp_self {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ ⊤ g V) (n : ℕ) {p : JetPoint} (hp : jetU 0 p ∈ V) :
    partialU n (iterDiffOp g n) p = 1 :=
  (iterDiffOp_contDiff_and_diag hV hg n).2 p hp

/-- Vanishing of higher partial derivatives `∂_{uₗ}(D_g^n u) = 0` for `n < l`. -/
theorem partialU_iterDiffOp_of_gt (g : ℝ → ℝ) {n l : ℕ} (hnl : n < l) (p : JetPoint) :
    partialU l (iterDiffOp g n) p = 0 :=
  partialU_eq_zero_of_hasJetOrder (hasJetOrder_iterDiffOp g n) hnl p

/-- Top-coordinate linearity of `iterDiffOp g n` for `n ≥ 1`: updating `uₙ` to any `s : ℝ` adds
`s - uₙ` whenever `jetU 0 p ∈ V`. -/
theorem iterDiffOp_update_top {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ ⊤ g V) {n : ℕ} (hn : 1 ≤ n) {p : JetPoint}
    (hp : jetU 0 p ∈ V) (s : ℝ) :
    iterDiffOp g n (p.1, Function.update p.2 n s) = iterDiffOp g n p + (s - p.2 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact iterDiffOp_succ_update_top (iterDiffOp_contDiff_and_diag hV hg k).2 hp s

/-! ### 2. Specialization to Real, Integer, and Natural Exponents -/

private lemma contDiffOn_power_mul_Ioi (k m : ℝ) :
    ContDiffOn ℝ ⊤ (fun u : ℝ ↦ k * u ^ m) (Set.Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hu ↦ ne_of_gt hu)

private lemma contDiffOn_power_mul_ne (k : ℝ) (m : ℤ) :
    ContDiffOn ℝ ⊤ (fun u : ℝ ↦ k * u ^ (m : ℝ)) {u : ℝ | u ≠ 0} := by
  have hfun : (fun u : ℝ ↦ k * u ^ (m : ℝ)) = fun u : ℝ ↦ k * u ^ m := by
    ext u; rw [Real.rpow_intCast]
  rw [hfun]
  exact contDiffOn_const.mul (contDiffOn_id.zpow (m := m) (Or.inl fun _ hu ↦ hu))

private lemma contDiffOn_power_mul_univ (k : ℝ) (m : ℕ) :
    ContDiffOn ℝ ⊤ (fun u : ℝ ↦ k * u ^ (m : ℝ)) Set.univ := by
  have hfun : (fun u : ℝ ↦ k * u ^ (m : ℝ)) = fun u : ℝ ↦ k * u ^ m := by
    ext u; rw [Real.rpow_natCast]
  rw [hfun]
  exact (contDiff_const.mul (contDiff_id.pow m)).contDiffOn

/-- Smoothness (`C^∞`) on `{u₀ > 0}` and diagonal derivative `∂_{uₙ} P_n = 1` for real exponents
`m : ℝ`. -/
theorem chainPoly_contDiff_and_diag (k m : ℝ) :
    ∀ n : ℕ,
      (∀ t : ℝ, ContDiffOn ℝ ⊤
        (fun x : Fin (n + 1) → ℝ ↦
          chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
        {x | 0 < x 0}) ∧
      (∀ p : JetPoint, 0 < jetU 0 p → partialU n (chainPoly k m n) p = 1) :=
  iterDiffOp_contDiff_and_diag isOpen_Ioi (contDiffOn_power_mul_Ioi k m)

/-- Smoothness (`C^∞`) of `chainPoly k m n` on `{x | 0 < x 0}` for real exponents `m : ℝ`. -/
theorem chainPoly_contDiffOn (k m : ℝ) (n : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | 0 < x 0} :=
  (chainPoly_contDiff_and_diag k m n).1 t

/-- Diagonal partial derivative `∂_{uₙ} P_n = 1` on `{u₀ > 0}` for real exponents `m : ℝ`. -/
theorem partialU_chainPoly_self (k m : ℝ) (n : ℕ) {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    partialU n (chainPoly k m n) p = 1 :=
  (chainPoly_contDiff_and_diag k m n).2 p hu0

/-- Vanishing of higher partial derivatives `∂_{uₗ} P_n = 0` for `n < l`. -/
theorem partialU_chainPoly_of_gt (k m : ℝ) {n l : ℕ} (hnl : n < l) (p : JetPoint) :
    partialU l (chainPoly k m n) p = 0 :=
  partialU_iterDiffOp_of_gt (fun u ↦ k * u ^ m) hnl p

/-- Top-coordinate linearity of `chainPoly k m n` on `{u₀ > 0}` for `n ≥ 1`. -/
theorem chainPoly_update_top (k m : ℝ) {n : ℕ} (hn : 1 ≤ n) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (s : ℝ) :
    chainPoly k m n (p.1, Function.update p.2 n s) = chainPoly k m n p + (s - p.2 n) :=
  iterDiffOp_update_top isOpen_Ioi (contDiffOn_power_mul_Ioi k m) hn hu0 s

/-- Smoothness (`C^∞`) on `{u₀ ≠ 0}` and diagonal derivative `∂_{uₙ} P_n = 1` for integer
exponents `m : ℤ`. -/
theorem chainPoly_int_contDiff_and_diag (k : ℝ) (m : ℤ) :
    ∀ n : ℕ,
      (∀ t : ℝ, ContDiffOn ℝ ⊤
        (fun x : Fin (n + 1) → ℝ ↦
          chainPoly k (m : ℝ) n
            (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
        {x | x 0 ≠ 0}) ∧
      (∀ p : JetPoint, jetU 0 p ≠ 0 → partialU n (chainPoly k (m : ℝ) n) p = 1) :=
  iterDiffOp_contDiff_and_diag isOpen_ne (contDiffOn_power_mul_ne k m)

/-- Smoothness (`C^∞`) of `chainPoly k (m : ℝ) n` on `{x | x 0 ≠ 0}` for integer exponents
`m : ℤ`. -/
theorem chainPoly_int_contDiffOn (k : ℝ) (m : ℤ) (n : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k (m : ℝ) n
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ≠ 0} :=
  (chainPoly_int_contDiff_and_diag k m n).1 t

/-- Diagonal partial derivative `∂_{uₙ} P_n = 1` on `{u₀ ≠ 0}` for integer exponents `m : ℤ`. -/
theorem partialU_chainPoly_int_self (k : ℝ) (m : ℤ) (n : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    partialU n (chainPoly k (m : ℝ) n) p = 1 :=
  (chainPoly_int_contDiff_and_diag k m n).2 p hu0

/-- Top-coordinate linearity of `chainPoly k (m : ℝ) n` on `{u₀ ≠ 0}` for `n ≥ 1`. -/
theorem chainPoly_int_update_top (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (s : ℝ) :
    chainPoly k (m : ℝ) n (p.1, Function.update p.2 n s) =
      chainPoly k (m : ℝ) n p + (s - p.2 n) :=
  iterDiffOp_update_top isOpen_ne (contDiffOn_power_mul_ne k m) hn hu0 s

/-- Global smoothness (`C^∞`) on `ℝ` and diagonal derivative `∂_{uₙ} P_n = 1` for natural
exponents `m : ℕ`. -/
theorem chainPoly_nat_contDiff_and_diag (k : ℝ) (m : ℕ) :
    ∀ n : ℕ,
      (∀ t : ℝ, ContDiff ℝ ⊤
        (fun x : Fin (n + 1) → ℝ ↦
          chainPoly k (m : ℝ) n
            (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))) ∧
      (∀ p : JetPoint, partialU n (chainPoly k (m : ℝ) n) p = 1) := by
  intro n
  obtain ⟨hcd, hdiag⟩ := iterDiffOp_contDiff_and_diag isOpen_univ (contDiffOn_power_mul_univ k m) n
  refine ⟨fun t ↦ contDiffOn_univ.mp ?_, fun p ↦ hdiag p (Set.mem_univ _)⟩
  have hset : {x : Fin (n + 1) → ℝ | x 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by
    ext x; simp
  change ContDiffOn ℝ ⊤
    (fun x : Fin (n + 1) → ℝ ↦
      iterDiffOp (fun u ↦ k * u ^ (m : ℝ)) n
        (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
    Set.univ
  rw [← hset]
  exact hcd t

/-- Global smoothness (`C^∞`) of `chainPoly k (m : ℝ) n` for natural exponents `m : ℕ`. -/
theorem chainPoly_nat_contDiff (k : ℝ) (m : ℕ) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k (m : ℝ) n
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)) :=
  (chainPoly_nat_contDiff_and_diag k m n).1 t

/-- Global diagonal partial derivative `∂_{uₙ} P_n = 1` for natural exponents `m : ℕ`. -/
theorem partialU_chainPoly_nat_self (k : ℝ) (m : ℕ) (n : ℕ) (p : JetPoint) :
    partialU n (chainPoly k (m : ℝ) n) p = 1 :=
  (chainPoly_nat_contDiff_and_diag k m n).2 p

/-- Global top-coordinate linearity of `chainPoly k (m : ℝ) n` for `n ≥ 1` and `m : ℕ`. -/
theorem chainPoly_nat_update_top (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : JetPoint) (s : ℝ) :
    chainPoly k (m : ℝ) n (p.1, Function.update p.2 n s) =
      chainPoly k (m : ℝ) n p + (s - p.2 n) :=
  iterDiffOp_update_top isOpen_univ (contDiffOn_power_mul_univ k m) hn (Set.mem_univ _) s

/-! ### 3. Jet Restriction and Restricted Total Derivative `A_n` -/

/-- Projection of a jet point `p = (t, u)` onto the hypersurface `{P_n = 0}` by adjusting the
top coordinate `uₙ` to `uₙ - P_n(p)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictJet (k m : ℝ) (n : ℕ) (p : JetPoint) : JetPoint :=
  (p.1, Function.update p.2 n (p.2 n - chainPoly k m n p))

theorem restrictJet_def (k m : ℝ) (n : ℕ) (p : JetPoint) :
    restrictJet k m n p = (p.1, Function.update p.2 n (p.2 n - chainPoly k m n p)) := rfl

/-- On `{P_n = 0}`, the restriction map `restrictJet k m n` is the identity. -/
theorem restrictJet_eq_self_of_chainPoly_eq_zero {k m : ℝ} {n : ℕ} {p : JetPoint}
    (hp : chainPoly k m n p = 0) : restrictJet k m n p = p := by
  simp [restrictJet, hp]

private lemma chainPoly_restrictJet_eq_zero_of_update (k m : ℝ) (n : ℕ) (p : JetPoint)
    (hupd : 1 ≤ n →
      chainPoly k m n (p.1, Function.update p.2 n (p.2 n - chainPoly k m n p)) =
        chainPoly k m n p + ((p.2 n - chainPoly k m n p) - p.2 n)) :
    chainPoly k m n (restrictJet k m n p) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [restrictJet, jetU_def]
  · rw [restrictJet_def, hupd hn]
    ring

/-- For real `m : ℝ` and `0 < jetU 0 p`, `restrictJet k m n p` lies on `{P_n = 0}`. -/
theorem chainPoly_restrictJet_eq_zero (k m : ℝ) (n : ℕ) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) :
    chainPoly k m n (restrictJet k m n p) = 0 :=
  chainPoly_restrictJet_eq_zero_of_update k m n p fun hn ↦
    chainPoly_update_top k m hn hu0 _

/-- For integer `m : ℤ` and `jetU 0 p ≠ 0`, `restrictJet k (m : ℝ) n p` lies on `{P_n = 0}`. -/
theorem chainPoly_int_restrictJet_eq_zero (k : ℝ) (m : ℤ) (n : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    chainPoly k (m : ℝ) n (restrictJet k (m : ℝ) n p) = 0 :=
  chainPoly_restrictJet_eq_zero_of_update k (m : ℝ) n p fun hn ↦
    chainPoly_int_update_top k m hn hu0 _

/-- For natural `m : ℕ` and any jet point `p`, `restrictJet k (m : ℝ) n p` lies on `{P_n = 0}`. -/
theorem chainPoly_nat_restrictJet_eq_zero (k : ℝ) (m : ℕ) (n : ℕ) (p : JetPoint) :
    chainPoly k (m : ℝ) n (restrictJet k (m : ℝ) n p) = 0 :=
  chainPoly_restrictJet_eq_zero_of_update k (m : ℝ) n p fun hn ↦
    chainPoly_nat_update_top k m hn p _

/-- Restricted total derivative operator `A_n F` along the equation manifold `{P_n = 0}`
(Section 2 of `arXiv:2104.04800v2`): `totalDeriv (n - 1) F` evaluated at `restrictJet k m n p`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictedTotalDeriv
    (k m : ℝ) (n : ℕ) (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  totalDeriv (n - 1) F (restrictJet k m n p)

theorem restrictedTotalDeriv_def (k m : ℝ) (n : ℕ) (F : JetPoint → ℝ) (p : JetPoint) :
    restrictedTotalDeriv k m n F p = totalDeriv (n - 1) F (restrictJet k m n p) := rfl

/-- Along `{P_n = 0}`, `restrictedTotalDeriv k m n` agrees with `totalDeriv (n - 1)`. -/
theorem restrictedTotalDeriv_eq_totalDeriv_of_chainPoly_eq_zero {k m : ℝ} {n : ℕ}
    {F : JetPoint → ℝ} {p : JetPoint} (hp : chainPoly k m n p = 0) :
    restrictedTotalDeriv k m n F p = totalDeriv (n - 1) F p := by
  rw [restrictedTotalDeriv_def, restrictJet_eq_self_of_chainPoly_eq_zero hp]

private lemma jetU_zero_restrictJet (k m : ℝ) {n : ℕ} (hn : 1 ≤ n) (p : JetPoint) :
    jetU 0 (restrictJet k m n p) = jetU 0 p := by
  simp only [restrictJet_def, Function.update_of_ne (by omega : (0 : ℕ) ≠ n), jetU_def]

/-- Action of `A_n` on lower-order chain elements `P_{l-1}` for `1 ≤ l ≤ n - 1`:
`A_n(P_{l-1}) = P_l - k u₀^m P_{l-1}`. -/
theorem restrictedTotalDeriv_chainPoly_lt (k m : ℝ) {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n - 1)
    (p : JetPoint) :
    restrictedTotalDeriv k m n (chainPoly k m (l - 1)) p =
      chainPoly k m l p - k * (jetU 0 p) ^ m * chainPoly k m (l - 1) p := by
  let q := restrictJet k m n p
  have hln_lt : l < n := by omega
  have hmono : totalDeriv (n - 1) (chainPoly k m (l - 1)) q =
      totalDeriv (l - 1) (chainPoly k m (l - 1)) q :=
    totalDeriv_mono (hasJetOrder_chainPoly k m (l - 1)) (by omega : l - 1 ≤ n - 1) q
  have hsucc : chainPoly k m l q =
      totalDeriv (l - 1) (chainPoly k m (l - 1)) q +
        k * (jetU 0 q) ^ m * chainPoly k m (l - 1) q := by
    have h := chainPoly_succ k m (l - 1) q
    rwa [Nat.sub_add_cancel hl1] at h
  have hq0 : jetU 0 q = jetU 0 p := jetU_zero_restrictJet k m (by omega) p
  have hql : chainPoly k m l q = chainPoly k m l p :=
    hasJetOrder_chainPoly k m l p.1 q.2 p.2 fun j hj ↦
      Function.update_of_ne (by omega : j ≠ n) _ p.2
  have hql1 : chainPoly k m (l - 1) q = chainPoly k m (l - 1) p :=
    hasJetOrder_chainPoly k m (l - 1) p.1 q.2 p.2 fun j hj ↦
      Function.update_of_ne (by omega : j ≠ n) _ p.2
  rw [hq0, hql, hql1] at hsucc
  rw [restrictedTotalDeriv_def]
  change totalDeriv (n - 1) (chainPoly k m (l - 1)) q = _
  rw [hmono]
  linarith

private lemma restrictedTotalDeriv_chainPoly_pred_of_restrict_zero (k m : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (p : JetPoint) (hq_zero : chainPoly k m n (restrictJet k m n p) = 0) :
    restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p := by
  let q := restrictJet k m n p
  have hsucc : chainPoly k m n q =
      totalDeriv (n - 1) (chainPoly k m (n - 1)) q +
        k * (jetU 0 q) ^ m * chainPoly k m (n - 1) q := by
    have h := chainPoly_succ k m (n - 1) q
    rwa [Nat.sub_add_cancel hn] at h
  have hq0 : jetU 0 q = jetU 0 p := jetU_zero_restrictJet k m hn p
  have hqn1 : chainPoly k m (n - 1) q = chainPoly k m (n - 1) p :=
    hasJetOrder_chainPoly k m (n - 1) p.1 q.2 p.2 fun j hj ↦
      Function.update_of_ne (by omega : j ≠ n) _ p.2
  change totalDeriv (n - 1) (chainPoly k m (n - 1)) q = _
  have hq_zero' : chainPoly k m n q = 0 := hq_zero
  rw [hq_zero', hq0, hqn1] at hsucc
  linarith

/-- Action of `A_n` on `P_{n-1}` for real `m : ℝ` on `{u₀ > 0}`:
`A_n(P_{n-1}) = -k u₀^m P_{n-1}`. -/
theorem restrictedTotalDeriv_chainPoly_pred (k m : ℝ) {n : ℕ} (hn : 1 ≤ n) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) :
    restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p :=
  restrictedTotalDeriv_chainPoly_pred_of_restrict_zero k m hn p
    (chainPoly_restrictJet_eq_zero k m n hu0)

/-- Action of `A_n` on `P_{n-1}` for integer `m : ℤ` on `{u₀ ≠ 0}`:
`A_n(P_{n-1}) = -k u₀^m P_{n-1}`. -/
theorem restrictedTotalDeriv_chainPoly_int_pred (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (chainPoly k (m : ℝ) (n - 1)) p =
      -k * (jetU 0 p) ^ (m : ℝ) * chainPoly k (m : ℝ) (n - 1) p :=
  restrictedTotalDeriv_chainPoly_pred_of_restrict_zero k (m : ℝ) hn p
    (chainPoly_int_restrictJet_eq_zero k m n hu0)

/-- Action of `A_n` on `P_{n-1}` for natural `m : ℕ` on all of `ℝ`:
`A_n(P_{n-1}) = -k u₀^m P_{n-1}`. -/
theorem restrictedTotalDeriv_chainPoly_nat_pred (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (p : JetPoint) :
    restrictedTotalDeriv k (m : ℝ) n (chainPoly k (m : ℝ) (n - 1)) p =
      -k * (jetU 0 p) ^ (m : ℝ) * chainPoly k (m : ℝ) (n - 1) p :=
  restrictedTotalDeriv_chainPoly_pred_of_restrict_zero k (m : ℝ) hn p
    (chainPoly_nat_restrictJet_eq_zero k m n p)

/-! ### 4. Jacobi Last Multiplier Identity (Eq. (6)) -/

/-- Jacobi last multiplier `M_n = (P_{n-1})^{-(n+m)}` of the `n`-th order chain equation `P_n = 0`
(Eq. (6) of `arXiv:2104.04800v2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def jacobiLastMultiplier (k m : ℝ) (n : ℕ) (p : JetPoint) : ℝ :=
  (chainPoly k m (n - 1) p) ^ (-(n + m : ℝ))

theorem jacobiLastMultiplier_def (k m : ℝ) (n : ℕ) (p : JetPoint) :
    jacobiLastMultiplier k m n p = (chainPoly k m (n - 1) p) ^ (-(n + m : ℝ)) := rfl

/-- `jacobiLastMultiplier k m n` has differential order at most `n - 1`. -/
theorem hasJetOrder_jacobiLastMultiplier (k m : ℝ) (n : ℕ) :
    HasJetOrder (n - 1) (jacobiLastMultiplier k m n) := by
  intro t u v huv
  simp only [jacobiLastMultiplier, hasJetOrder_chainPoly k m (n - 1) t u v huv]

private lemma chainPoly_differentiableAt_coord_of_contDiffOn {k m : ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun i ↦ if h : i ≤ d then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (d r : ℕ) {q : JetPoint} (hq : jetU 0 q ∈ V) :
    DifferentiableAt ℝ (fun x ↦ chainPoly k m d (q.1, Function.update q.2 r x)) (q.2 r) := by
  by_cases hr : r ≤ d
  · let fn : (Fin (d + 1) → ℝ) → ℝ :=
      fun x ↦ chainPoly k m d (q.1, fun i ↦ if h : i ≤ d then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)
    let y₀ : Fin (d + 1) → ℝ := fun i ↦ q.2 i.1
    have hopen : IsOpen {x : Fin (d + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
    have hy₀ : y₀ ∈ {x : Fin (d + 1) → ℝ | x 0 ∈ V} := hq
    have hdiff : DifferentiableAt ℝ fn y₀ :=
      ((hcd d q.1).contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
    let jr : Fin (d + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hline : HasDerivAt
        (fun x : ℝ ↦ y₀ + (x - q.2 r) • Pi.single jr 1) (Pi.single jr 1) (q.2 r) := by
      simpa using
        (((hasDerivAt_id' (q.2 r)).sub_const (q.2 r)).smul_const (Pi.single jr 1)).const_add y₀
    have hfp : HasFDerivAt fn (fderiv ℝ fn y₀) (y₀ + (q.2 r - q.2 r) • Pi.single jr 1) := by
      simpa [sub_self] using hdiff.hasFDerivAt
    have hcomp := (hfp.comp_hasDerivAt (q.2 r) hline).differentiableAt
    have heq : (fun x ↦ chainPoly k m d (q.1, Function.update q.2 r x)) =
        fn ∘ fun x : ℝ ↦ y₀ + (x - q.2 r) • Pi.single jr 1 := by
      ext x
      dsimp only [Function.comp_apply, fn, jr]
      refine hasJetOrder_chainPoly k m d q.1 _ _ fun a ha ↦ ?_
      simp only [ha, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
      by_cases har : a = r
      · subst har
        simp
      · have hfin : (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (d + 1)) ≠ jr := by
          intro h; exact har (congrArg Fin.val h)
        rw [Function.update_of_ne har, Pi.single_eq_of_ne hfin]
        ring
    rwa [heq]
  · have hc : (fun x ↦ chainPoly k m d (q.1, Function.update q.2 r x)) =
        fun _ ↦ chainPoly k m d q := by
      ext x
      exact hasJetOrder_chainPoly k m d q.1 _ _ fun a ha ↦ Function.update_of_ne (by omega) _ q.2
    rw [hc]
    exact differentiableAt_const _

private lemma restrictedTotalDeriv_jacobiLastMultiplier_aux (k m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hpred : restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p)
    (hdiff_u : ∀ r ≤ n - 1,
      DifferentiableAt ℝ
        (fun x ↦ chainPoly k m (n - 1)
          ((restrictJet k m n p).1, Function.update (restrictJet k m n p).2 r x))
        ((restrictJet k m n p).2 r)) :
    restrictedTotalDeriv k m n (jacobiLastMultiplier k m n) p =
      k * ((n : ℝ) + m) * (jetU 0 p) ^ m * jacobiLastMultiplier k m n p := by
  let q := restrictJet k m n p
  let α : ℝ := -(n + m : ℝ)
  have hqn1 : chainPoly k m (n - 1) q = chainPoly k m (n - 1) p :=
    hasJetOrder_chainPoly k m (n - 1) p.1 q.2 p.2 fun j hj ↦
      Function.update_of_ne (by omega : j ≠ n) _ p.2
  have hq_ne : chainPoly k m (n - 1) q ≠ 0 := by rwa [hqn1]
  have hpt_M : partialT (jacobiLastMultiplier k m n) q = 0 := by
    have hconst : (fun s ↦ jacobiLastMultiplier k m n (s, q.2)) =
        fun _ ↦ jacobiLastMultiplier k m n q := by
      ext s; simp [jacobiLastMultiplier, chainPoly_indep_t k m (n - 1) s q.1 q.2]
    simp [partialT_def, hconst]
  have hpu_M : ∀ r ∈ range (n - 1 + 1),
      partialU r (jacobiLastMultiplier k m n) q =
        α * (chainPoly k m (n - 1) q) ^ (α - 1) * partialU r (chainPoly k m (n - 1)) q := by
    intro r hr
    have hr_le : r ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hbase : chainPoly k m (n - 1) (q.1, Function.update q.2 r (q.2 r)) ≠ 0 := by
      simpa [Function.update_eq_self] using hq_ne
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ α)
        (α * (chainPoly k m (n - 1) (q.1, Function.update q.2 r (q.2 r))) ^ (α - 1))
        (chainPoly k m (n - 1) (q.1, Function.update q.2 r (q.2 r))) :=
      Real.hasDerivAt_rpow_const (Or.inl hbase)
    have hcomp := hpow.comp (q.2 r) (hdiff_u r hr_le).hasDerivAt
    have hderiv : partialU r (jacobiLastMultiplier k m n) q =
        α * (chainPoly k m (n - 1) (q.1, Function.update q.2 r (q.2 r))) ^ (α - 1) *
          partialU r (chainPoly k m (n - 1)) q := hcomp.deriv
    simpa [Function.update_eq_self] using hderiv
  have hsum :
      ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (jacobiLastMultiplier k m n) q =
        α * (chainPoly k m (n - 1) q) ^ (α - 1) *
          (partialT (chainPoly k m (n - 1)) q +
            ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (chainPoly k m (n - 1)) q) := by
    rw [partialT_chainPoly, zero_add, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [hpu_M r hr]
    ring
  have htot_Pn1 :
      partialT (chainPoly k m (n - 1)) q +
        ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (chainPoly k m (n - 1)) q =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p := by
    simpa [restrictedTotalDeriv_def, totalDeriv_def] using hpred
  have hrpow :
      (chainPoly k m (n - 1) p) ^ (α - 1) * chainPoly k m (n - 1) p =
        jacobiLastMultiplier k m n p := by
    have h := (Real.rpow_add_one hPn1 (α - 1)).symm
    have hexp : α - 1 + 1 = α := by ring
    rw [hexp] at h
    exact h
  rw [restrictedTotalDeriv_def, totalDeriv_def]
  change partialT (jacobiLastMultiplier k m n) q +
    ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (jacobiLastMultiplier k m n) q = _
  rw [hpt_M, zero_add, hsum, htot_Pn1, hqn1]
  calc
    α * (chainPoly k m (n - 1) p) ^ (α - 1) *
        (-k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p)
      = k * ((n : ℝ) + m) * (jetU 0 p) ^ m *
          ((chainPoly k m (n - 1) p) ^ (α - 1) * chainPoly k m (n - 1) p) := by
          dsimp only [α]; ring
    _ = k * ((n : ℝ) + m) * (jetU 0 p) ^ m * jacobiLastMultiplier k m n p := by
          rw [hrpow]

/-- **Jacobi last multiplier identity (Eq. (6))** for real exponents `m : ℝ` on
`{u₀ > 0}`: for `n ≥ 1` and `P_{n-1}(p) ≠ 0`, `A_n(M_n) = k (n + m) u₀^m M_n`. -/
theorem restrictedTotalDeriv_jacobiLastMultiplier (k m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    restrictedTotalDeriv k m n (jacobiLastMultiplier k m n) p =
      k * ((n : ℝ) + m) * (jetU 0 p) ^ m * jacobiLastMultiplier k m n p :=
  restrictedTotalDeriv_jacobiLastMultiplier_aux k m hn hPn1
    (restrictedTotalDeriv_chainPoly_pred k m hn hu0)
    (fun r _ ↦ chainPoly_differentiableAt_coord_of_contDiffOn isOpen_Ioi
      (chainPoly_contDiffOn k m) (n - 1) r ((jetU_zero_restrictJet k m hn p).symm ▸ hu0))

/-- **Jacobi last multiplier identity (Eq. (6))** for integer exponents `m : ℤ` on
`{u₀ ≠ 0}`: for `n ≥ 1` and `P_{n-1}(p) ≠ 0`, `A_n(M_n) = k (n + m) u₀^m M_n`. -/
theorem restrictedTotalDeriv_jacobiLastMultiplier_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (jacobiLastMultiplier k (m : ℝ) n) p =
      k * ((n : ℝ) + (m : ℝ)) * (jetU 0 p) ^ (m : ℝ) * jacobiLastMultiplier k (m : ℝ) n p :=
  restrictedTotalDeriv_jacobiLastMultiplier_aux k (m : ℝ) hn hPn1
    (restrictedTotalDeriv_chainPoly_int_pred k m hn hu0)
    (fun r _ ↦ chainPoly_differentiableAt_coord_of_contDiffOn isOpen_ne
      (chainPoly_int_contDiffOn k m) (n - 1) r
      ((jetU_zero_restrictJet k (m : ℝ) hn p).symm ▸ hu0))

/-- **Jacobi last multiplier identity (Eq. (6))** for natural exponents `m : ℕ` on
all of `ℝ`: for `n ≥ 1` and `P_{n-1}(p) ≠ 0`, `A_n(M_n) = k (n + m) u₀^m M_n`. -/
theorem restrictedTotalDeriv_jacobiLastMultiplier_nat (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (jacobiLastMultiplier k (m : ℝ) n) p =
      k * ((n : ℝ) + (m : ℝ)) * (jetU 0 p) ^ (m : ℝ) * jacobiLastMultiplier k (m : ℝ) n p :=
  restrictedTotalDeriv_jacobiLastMultiplier_aux k (m : ℝ) hn hPn1
    (restrictedTotalDeriv_chainPoly_nat_pred k m hn p)
    (fun r _ ↦ chainPoly_differentiableAt_coord_of_contDiffOn isOpen_univ
      (fun d t ↦ (chainPoly_nat_contDiff k m d t).contDiffOn) (n - 1) r (Set.mem_univ _))

end Papers.arxiv_2104_04800
