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

public import Papers.arxiv_2104_04800.ChainProlongation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Evolutionary Prolongation Calculus for Differential Chains

Formalizes the second-order mixed partial derivative commutativity
$\partial_{u_l}\partial_{u_i} P_n = \partial_{u_i}\partial_{u_l} P_n$, the recursive partial
derivative identities for $\partial_{u_r} P_{j+1}$, and the evolutionary prolongation invariance
$\mathrm{pr}^{(n)}(\rho \partial_u)(P_n) = 0$ along solutions of $P_n = 0$ whenever
$\mathbf{A}_n(\rho) = (u_1 / u_0 - k m u_0^m) \rho$ (Section 2, Eq. (11)–(17) of
`arXiv:2104.04800v2`), across all three exponent domains:

1. **Real exponents `m : ℝ` on `{u₀ > 0}`**:
   - `hasJetOrder_partialU_chainPoly`, `partialU_chainPoly_contDiffOn`,
     `partialU_partialU_chainPoly_comm`
   - `partialU_chainPoly_succ_zero`, `partialU_chainPoly_succ_succ`
   - `chainPoly_jetOf_contDiffOn`, `evolProlong_chainPoly_eq_zero`
2. **Integer exponents `m : ℤ` on `{u₀ ≠ 0}`**:
   - `partialU_chainPoly_int_contDiffOn`, `partialU_partialU_chainPoly_int_comm`
   - `partialU_chainPoly_int_succ_zero`, `partialU_chainPoly_int_succ_succ`
   - `chainPoly_int_jetOf_contDiffOn`, `evolProlong_chainPoly_int_eq_zero`
3. **Natural exponents `m : ℕ` (global `Set.univ` for partials/regularity, `{u₀ ≠ 0}` for
   prolongation invariance)**:
   - `partialU_chainPoly_nat_contDiff`, `partialU_partialU_chainPoly_nat_comm`
   - `partialU_chainPoly_nat_succ_zero`, `partialU_chainPoly_nat_succ_succ`
   - `chainPoly_nat_jetOf_contDiffOn`, `evolProlong_chainPoly_nat_eq_zero`
-/

public section

namespace Papers.arxiv_2104_04800

open Finset

/-! ### 1. Calculus Helpers on Open Sets -/

private lemma differentiableAt_iteratedDeriv_of_contDiffOn {N : WithTop ℕ∞} {r : ℕ}
    (hrN : (r : WithTop ℕ∞) < N) {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ N u s) {τ : ℝ} (hτ : τ ∈ s) :
    DifferentiableAt ℝ (iteratedDeriv r u) τ := by
  have hd_within : DifferentiableAt ℝ (iteratedDerivWithin r u s) τ :=
    (hu.differentiableOn_iteratedDerivWithin hrN hs_open.uniqueDiffOn).differentiableAt
      (hs_open.mem_nhds hτ)
  have hev : iteratedDerivWithin r u s =ᶠ[nhds τ] iteratedDeriv r u :=
    Filter.eventuallyEq_of_mem (hs_open.mem_nhds hτ) (iteratedDerivWithin_of_isOpen hs_open)
  exact hd_within.congr_of_eventuallyEq hev.symm

private lemma contDiffOn_iteratedDeriv_of_isOpen {n l : ℕ} (hln : l ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ ((n - l : ℕ)) (iteratedDeriv l g) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs_open.uniqueDiffOn]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hml : m + l ≤ n := by omega
    have hcont : ContinuousOn (iteratedDerivWithin (m + l) g s) s :=
      hg.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hml))
        hs_open.uniqueDiffOn
    refine hcont.congr fun x hx ↦ ?_
    rw [iteratedDerivWithin_of_isOpen hs_open hx, iteratedDerivWithin_of_isOpen hs_open hx,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  · have hml : m + l < n := by omega
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin (m + l) g s) s :=
      hg.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr hml))
        hs_open.uniqueDiffOn
    refine hdiff.congr fun x hx ↦ ?_
    rw [iteratedDerivWithin_of_isOpen hs_open hx, iteratedDerivWithin_of_isOpen hs_open hx,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]

/-! ### 2. Partial Derivatives of `P_n` and Mixed Partial Commutativity -/

private lemma partialU_chainPoly_eq_fderiv {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (n : ℕ) (t : ℝ)
    (hcd_n : ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (j : Fin (n + 1)) {p : JetPoint} (hu0 : jetU 0 p ∈ V) (ht : p.1 = t) :
    partialU j.1 (chainPoly k m n) p =
      fderiv ℝ
        (fun x : Fin (n + 1) → ℝ ↦
          chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
        (fun i : Fin (n + 1) ↦ p.2 i.1) (Pi.single j 1) := by
  subst ht
  let fn : (Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ chainPoly k m n (p.1, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)
  let y₀ : Fin (n + 1) → ℝ := fun i ↦ p.2 i.1
  have hy₀ : y₀ ∈ {y : Fin (n + 1) → ℝ | y 0 ∈ V} := hu0
  have hopen : IsOpen {y : Fin (n + 1) → ℝ | y 0 ∈ V} := hV.preimage (continuous_apply 0)
  have hdiff : DifferentiableAt ℝ fn y₀ :=
    (hcd_n.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ y₀ + (s - p.2 j.1) • Pi.single j 1)
      (Pi.single j 1) (p.2 j.1) := by
    simpa using
      (((hasDerivAt_id' (p.2 j.1)).sub_const (p.2 j.1)).smul_const (Pi.single j 1)).const_add y₀
  have hfp : HasFDerivAt fn (fderiv ℝ fn y₀)
      (y₀ + (p.2 j.1 - p.2 j.1) • Pi.single j 1) := by
    simpa [sub_self] using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fn ∘ fun s : ℝ ↦ y₀ + (s - p.2 j.1) • Pi.single j 1)
      (fderiv ℝ fn y₀ (Pi.single j 1)) (p.2 j.1) :=
    hfp.comp_hasDerivAt (p.2 j.1) hline
  have hfun : (fun s ↦ chainPoly k m n (p.1, Function.update p.2 j.1 s)) =
      fn ∘ fun s : ℝ ↦ y₀ + (s - p.2 j.1) • Pi.single j 1 := by
    ext s
    dsimp only [Function.comp_apply, fn]
    refine hasJetOrder_chainPoly k m n p.1 _ _ fun i hi ↦ ?_
    simp only [hi, ↓reduceDIte]
    by_cases hij : i = j.1
    · subst hij
      have hfin : (⟨j.1, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) = j := rfl
      simp [y₀, hfin]
    · have hfin : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) ≠ j := by
        intro h; exact hij (congrArg Fin.val h)
      simp [y₀, Function.update_of_ne hij, hfin]
  rw [partialU_def, hfun, hcomp.deriv]

theorem hasJetOrder_partialU_chainPoly (k m : ℝ) (n l : ℕ) :
    HasJetOrder n (partialU l (chainPoly k m n)) := by
  intro t u v huv
  by_cases hln : l ≤ n
  · rw [partialU_def, partialU_def]
    have h1 : (fun x ↦ chainPoly k m n (t, Function.update u l x)) =
        fun x ↦ chainPoly k m n (t, Function.update v l x) := by
      ext x
      refine hasJetOrder_chainPoly k m n t _ _ fun j hj ↦ ?_
      by_cases hjl : j = l
      · subst hjl; simp
      · simp [Function.update_of_ne hjl, huv j hj]
    rw [h1]
    dsimp only
    rw [huv l hln]
  · rw [partialU_chainPoly_of_gt k m (by omega : n < l),
      partialU_chainPoly_of_gt k m (by omega : n < l)]

private lemma partialU_chainPoly_contDiffOn_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (n l : ℕ) (t : ℝ)
    (hcd_n : ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V}) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        partialU l (chainPoly k m n)
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V} := by
  by_cases hln : l ≤ n
  · let fn : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ chainPoly k m n (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)
    let jl : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hln⟩
    have hopen : IsOpen {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
    have hcd_fderiv : ContDiffOn ℝ ⊤ (fun x ↦ fderiv ℝ fn x (Pi.single jl 1))
        {x : Fin (n + 1) → ℝ | x 0 ∈ V} :=
      (hcd_n.fderiv_of_isOpen hopen le_top).clm_apply (contDiffOn_const (c := Pi.single jl 1))
    refine hcd_fderiv.congr fun x hx ↦ ?_
    have h0 : jetU 0 (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0) ∈ V := hx
    rw [partialU_chainPoly_eq_fderiv hV n t hcd_n jl h0 rfl]
    dsimp only [fn, jl]
    congr 1
    ext i
    simp [Fin.is_le]
  · have h0 :
        (fun x : Fin (n + 1) → ℝ ↦
          partialU l (chainPoly k m n)
            (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)) =
        fun _ ↦ 0 := by
      ext x
      exact partialU_chainPoly_of_gt k m (by omega : n < l) _
    rw [h0]
    exact contDiffOn_const

theorem partialU_chainPoly_contDiffOn (k m : ℝ) (n l : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        partialU l (chainPoly k m n)
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | 0 < x 0} :=
  partialU_chainPoly_contDiffOn_of_isOpen isOpen_Ioi n l t (chainPoly_contDiffOn k m n t)

theorem partialU_chainPoly_int_contDiffOn (k : ℝ) (m : ℤ) (n l : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        partialU l (chainPoly k (m : ℝ) n)
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ≠ 0} :=
  partialU_chainPoly_contDiffOn_of_isOpen isOpen_ne n l t (chainPoly_int_contDiffOn k m n t)

theorem partialU_chainPoly_nat_contDiff (k : ℝ) (m : ℕ) (n l : ℕ) (t : ℝ) :
    ContDiff ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        partialU l (chainPoly k (m : ℝ) n)
          (t, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)) := by
  rw [← contDiffOn_univ]
  have hset : (Set.univ : Set (Fin (n + 1) → ℝ)) = {x | x 0 ∈ (Set.univ : Set ℝ)} := by
    ext x; simp
  rw [hset]
  exact partialU_chainPoly_contDiffOn_of_isOpen isOpen_univ n l t
    (chainPoly_nat_contDiff k m n t).contDiffOn

private lemma partialU_chainPoly_differentiableAt_coords_of_isOpen {k m : ℝ} {V : Set ℝ}
    (hV : IsOpen V) (n l : ℕ) {p : JetPoint}
    (hcd_n : ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (p.1, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V) :
    DifferentiableAt ℝ (fun s ↦ partialU l (chainPoly k m n) (s, p.2)) p.1 ∧
      ∀ r : ℕ,
        DifferentiableAt ℝ
          (fun x ↦ partialU l (chainPoly k m n) (p.1, Function.update p.2 r x)) (p.2 r) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · have hc : (fun s ↦ partialU l (chainPoly k m n) (s, p.2)) =
        fun _ ↦ partialU l (chainPoly k m n) p := by
      ext s
      rw [partialU_def, partialU_def]
      have h1 : (fun x ↦ chainPoly k m n (s, Function.update p.2 l x)) =
          fun x ↦ chainPoly k m n (p.1, Function.update p.2 l x) := by
        ext x; exact chainPoly_indep_t k m n s p.1 _
      rw [h1]
    rw [hc]
    exact differentiableAt_const _
  · by_cases hr : r ≤ n
    · let g : (Fin (n + 1) → ℝ) → ℝ :=
        fun x ↦ partialU l (chainPoly k m n)
          (p.1, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)
      let y₀ : Fin (n + 1) → ℝ := fun i ↦ p.2 i.1
      have hopen : IsOpen {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
      have hy₀ : y₀ ∈ {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hu0
      have hg_diff : DifferentiableAt ℝ g y₀ :=
        ((partialU_chainPoly_contDiffOn_of_isOpen hV n l p.1 hcd_n).contDiffAt
          (hopen.mem_nhds hy₀)).differentiableAt (by simp)
      let jr : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      have hline : HasDerivAt
          (fun x : ℝ ↦ y₀ + (x - p.2 r) • Pi.single jr 1) (Pi.single jr 1) (p.2 r) := by
        simpa using
          (((hasDerivAt_id' (p.2 r)).sub_const (p.2 r)).smul_const (Pi.single jr 1)).const_add y₀
      have hfp : HasFDerivAt g (fderiv ℝ g y₀) (y₀ + (p.2 r - p.2 r) • Pi.single jr 1) := by
        simpa [sub_self] using hg_diff.hasFDerivAt
      have hcomp := (hfp.comp_hasDerivAt (p.2 r) hline).differentiableAt
      have heq : (fun x ↦ partialU l (chainPoly k m n) (p.1, Function.update p.2 r x)) =
          g ∘ fun x : ℝ ↦ y₀ + (x - p.2 r) • Pi.single jr 1 := by
        ext x
        dsimp only [Function.comp_apply, g, jr]
        by_cases hln : l ≤ n
        · rw [partialU_def, partialU_def]
          have h1 : (fun y ↦ chainPoly k m n (p.1, Function.update (Function.update p.2 r x) l y)) =
              fun y ↦ chainPoly k m n
                (p.1, Function.update
                  (fun i ↦ if h : i ≤ n then
                    ((y₀ + (x - p.2 r) • Pi.single jr 1 : Fin (n + 1) → ℝ)
                      ⟨i, Nat.lt_succ_of_le h⟩) else 0) l y) := by
            ext y
            refine hasJetOrder_chainPoly k m n p.1 _ _ fun a ha ↦ ?_
            by_cases hal : a = l
            · subst hal; simp
            · simp only [Function.update_of_ne hal, ha, ↓reduceDIte, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, y₀]
              by_cases har : a = r
              · subst har
                have hfin : (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1)) = jr := rfl
                rw [Function.update_self, hfin, Pi.single_eq_same]
                ring
              · have hfin : (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1)) ≠ jr := by
                  intro h; exact har (congrArg Fin.val h)
                rw [Function.update_of_ne har, Pi.single_eq_of_ne hfin]
                ring
          rw [h1]
          congr 1
          simp only [hln, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
          by_cases hlr : l = r
          · subst hlr
            have hfin : (⟨l, Nat.lt_succ_of_le hln⟩ : Fin (n + 1)) = jr := rfl
            rw [Function.update_self, hfin, Pi.single_eq_same]
            ring
          · have hfin : (⟨l, Nat.lt_succ_of_le hln⟩ : Fin (n + 1)) ≠ jr := by
              intro h; exact hlr (congrArg Fin.val h)
            rw [Function.update_of_ne hlr, Pi.single_eq_of_ne hfin]
            ring
        · rw [partialU_chainPoly_of_gt k m (by omega : n < l),
            partialU_chainPoly_of_gt k m (by omega : n < l)]
      rwa [heq]
    · have hc : (fun x ↦ partialU l (chainPoly k m n) (p.1, Function.update p.2 r x)) =
          fun _ ↦ partialU l (chainPoly k m n) p := by
        ext x
        exact hasJetOrder_partialU_chainPoly k m n l p.1 _ _ fun a ha ↦
          Function.update_of_ne (by omega) _ p.2
      rw [hc]
      exact differentiableAt_const _

private lemma chainPoly_differentiableAt_u_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (n r : ℕ) {p : JetPoint}
    (hcd_n : ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (p.1, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V) :
    DifferentiableAt ℝ (fun x ↦ chainPoly k m n (p.1, Function.update p.2 r x)) (p.2 r) := by
  by_cases hr : r ≤ n
  · let fn : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ chainPoly k m n (p.1, fun i ↦ if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0)
    let y₀ : Fin (n + 1) → ℝ := fun i ↦ p.2 i.1
    have hopen : IsOpen {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
    have hy₀ : y₀ ∈ {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hu0
    have hdiff : DifferentiableAt ℝ fn y₀ :=
      (hcd_n.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
    let jr : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hline : HasDerivAt
        (fun x : ℝ ↦ y₀ + (x - p.2 r) • Pi.single jr 1) (Pi.single jr 1) (p.2 r) := by
      simpa using
        (((hasDerivAt_id' (p.2 r)).sub_const (p.2 r)).smul_const (Pi.single jr 1)).const_add y₀
    have hfp : HasFDerivAt fn (fderiv ℝ fn y₀) (y₀ + (p.2 r - p.2 r) • Pi.single jr 1) := by
      simpa [sub_self] using hdiff.hasFDerivAt
    have hcomp := (hfp.comp_hasDerivAt (p.2 r) hline).differentiableAt
    have heq : (fun x ↦ chainPoly k m n (p.1, Function.update p.2 r x)) =
        fn ∘ fun x : ℝ ↦ y₀ + (x - p.2 r) • Pi.single jr 1 := by
      ext x
      dsimp only [Function.comp_apply, fn, jr]
      refine hasJetOrder_chainPoly k m n p.1 _ _ fun a ha ↦ ?_
      simp only [ha, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
      by_cases har : a = r
      · subst har
        have hfin : (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1)) = jr := rfl
        rw [hfin, Pi.single_eq_same]
        simp
      · have hfin : (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1)) ≠ jr := by
          intro h; exact har (congrArg Fin.val h)
        rw [Function.update_of_ne har, Pi.single_eq_of_ne hfin]
        ring
    rwa [heq]
  · have hc : (fun x ↦ chainPoly k m n (p.1, Function.update p.2 r x)) =
        fun _ ↦ chainPoly k m n p := by
      ext x
      exact hasJetOrder_chainPoly k m n p.1 _ _ fun a ha ↦ Function.update_of_ne (by omega) _ p.2
    rw [hc]
    exact differentiableAt_const _

private lemma partialU_partialU_chainPoly_comm_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (n l i : ℕ) {p : JetPoint}
    (hcd_n : ContDiffOn ℝ ⊤
      (fun x : Fin (n + 1) → ℝ ↦
        chainPoly k m n (p.1, fun a ↦ if h : a ≤ n then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V) :
    partialU l (partialU i (chainPoly k m n)) p =
      partialU i (partialU l (chainPoly k m n)) p := by
  by_cases hln : l ≤ n
  · by_cases hin : i ≤ n
    · let fn : (Fin (n + 1) → ℝ) → ℝ :=
        fun x ↦ chainPoly k m n (p.1, fun a ↦ if h : a ≤ n then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
      let y₀ : Fin (n + 1) → ℝ := fun a ↦ p.2 a.1
      let jl : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hln⟩
      let ji : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hin⟩
      have hopen : IsOpen {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
      have hy₀ : y₀ ∈ {x : Fin (n + 1) → ℝ | x 0 ∈ V} := hu0
      have hcd_fn : ContDiffAt ℝ ⊤ fn y₀ := hcd_n.contDiffAt (hopen.mem_nhds hy₀)
      have hstep : ∀ (a b : Fin (n + 1)),
          partialU a.1 (partialU b.1 (chainPoly k m n)) p =
            fderiv ℝ (fderiv ℝ fn) y₀ (Pi.single a 1) (Pi.single b 1) := by
        intro a b
        have hev : (fun s ↦ partialU b.1 (chainPoly k m n) (p.1, Function.update p.2 a.1 s)) =ᶠ[
            nhds (p.2 a.1)]
            (fun y ↦ fderiv ℝ fn y (Pi.single b 1)) ∘
              fun s : ℝ ↦ y₀ + (s - p.2 a.1) • Pi.single a 1 := by
          have hs_nhds : ∀ᶠ s in nhds (p.2 a.1),
              jetU 0 (p.1, Function.update p.2 a.1 s) ∈ V := by
            by_cases ha0 : a.1 = 0
            · have hp0 : p.2 a.1 ∈ V := by simpa [jetU_def, ha0] using hu0
              filter_upwards [hV.mem_nhds hp0] with s hs
              simpa [jetU_def, ha0] using hs
            · filter_upwards with s
              simpa [jetU_def, Function.update_of_ne (Ne.symm ha0)] using hu0
          filter_upwards [hs_nhds] with s hs0
          dsimp only [Function.comp_apply]
          rw [partialU_chainPoly_eq_fderiv hV n p.1 hcd_n b hs0 rfl]
          dsimp only [fn]
          congr 2
          ext c
          by_cases hca : c = a
          · subst hca; simp [y₀]
          · have hne : c.1 ≠ a.1 := Fin.val_ne_of_ne hca
            simp [y₀, Function.update_of_ne hne, hca]
        have hline : HasDerivAt (fun s : ℝ ↦ y₀ + (s - p.2 a.1) • Pi.single a 1)
            (Pi.single a 1) (p.2 a.1) := by
          simpa using
            (((hasDerivAt_id' (p.2 a.1)).sub_const (p.2 a.1)).smul_const
              (Pi.single a 1)).const_add y₀
        have hf2 : DifferentiableAt ℝ (fderiv ℝ fn) y₀ :=
          (hcd_fn.fderiv_right (m := 1) le_top).differentiableAt one_ne_zero
        have hclm : HasFDerivAt (fun y ↦ fderiv ℝ fn y (Pi.single b 1))
            ((fderiv ℝ (fderiv ℝ fn) y₀).flip (Pi.single b 1)) y₀ := by
          simpa using (hf2.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single b 1) y₀))
        have hfp : HasFDerivAt (fun y ↦ fderiv ℝ fn y (Pi.single b 1))
            ((fderiv ℝ (fderiv ℝ fn) y₀).flip (Pi.single b 1))
            (y₀ + (p.2 a.1 - p.2 a.1) • Pi.single a 1) := by
          simpa [sub_self] using hclm
        have hcomp : HasDerivAt
            ((fun y ↦ fderiv ℝ fn y (Pi.single b 1)) ∘
              fun s : ℝ ↦ y₀ + (s - p.2 a.1) • Pi.single a 1)
            (fderiv ℝ (fderiv ℝ fn) y₀ (Pi.single a 1) (Pi.single b 1)) (p.2 a.1) := by
          simpa using hfp.comp_hasDerivAt (p.2 a.1) hline
        rw [partialU_def, hev.deriv_eq, hcomp.deriv]
      rw [hstep jl ji, hstep ji jl]
      exact (hcd_fn.isSymmSndFDerivAt (by simp)).eq _ _
    · have h0 : partialU i (chainPoly k m n) = fun _ ↦ 0 := by
        ext q; exact partialU_chainPoly_of_gt k m (by omega : n < i) q
      have hc : (fun x ↦ partialU l (chainPoly k m n) (p.1, Function.update p.2 i x)) =
          fun _ ↦ partialU l (chainPoly k m n) p := by
        ext x
        exact hasJetOrder_partialU_chainPoly k m n l p.1 _ _ fun a ha ↦
          Function.update_of_ne (by omega) _ p.2
      rw [h0, partialU_def, deriv_const]
      symm
      rw [partialU_def, hc, deriv_const]
  · have h0 : partialU l (chainPoly k m n) = fun _ ↦ 0 := by
      ext q; exact partialU_chainPoly_of_gt k m (by omega : n < l) q
    have hc : (fun x ↦ partialU i (chainPoly k m n) (p.1, Function.update p.2 l x)) =
        fun _ ↦ partialU i (chainPoly k m n) p := by
      ext x
      exact hasJetOrder_partialU_chainPoly k m n i p.1 _ _ fun a ha ↦
        Function.update_of_ne (by omega) _ p.2
    rw [h0, partialU_def, hc, deriv_const]
    symm
    rw [partialU_def, deriv_const]

theorem partialU_partialU_chainPoly_comm (k m : ℝ) (n l i : ℕ) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) :
    partialU l (partialU i (chainPoly k m n)) p =
      partialU i (partialU l (chainPoly k m n)) p :=
  partialU_partialU_chainPoly_comm_of_isOpen isOpen_Ioi n l i (chainPoly_contDiffOn k m n p.1) hu0

theorem partialU_partialU_chainPoly_int_comm (k : ℝ) (m : ℤ) (n l i : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    partialU l (partialU i (chainPoly k (m : ℝ) n)) p =
      partialU i (partialU l (chainPoly k (m : ℝ) n)) p :=
  partialU_partialU_chainPoly_comm_of_isOpen isOpen_ne n l i
    (chainPoly_int_contDiffOn k m n p.1) hu0

theorem partialU_partialU_chainPoly_nat_comm (k : ℝ) (m : ℕ) (n l i : ℕ) (p : JetPoint) :
    partialU l (partialU i (chainPoly k (m : ℝ) n)) p =
      partialU i (partialU l (chainPoly k (m : ℝ) n)) p :=
  partialU_partialU_chainPoly_comm_of_isOpen isOpen_univ n l i
    (chainPoly_nat_contDiff k m n p.1).contDiffOn (Set.mem_univ _)

/-! ### 3. Recursive Partial Derivatives of `P_{j+1}` -/

private lemma partialU_chainPoly_succ_aux {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (j : ℕ) {p : JetPoint}
    (hcd_j : ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (p.1, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V)
    {dpow : ℝ} (hpow0 : HasDerivAt (fun x : ℝ ↦ x ^ m) dpow (jetU 0 p))
    (i : ℕ) :
    partialU i (chainPoly k m (j + 1)) p =
      totalDeriv j (partialU i (chainPoly k m j)) p +
        (∑ r ∈ range (j + 1),
          partialU i (jetU (r + 1)) p * partialU r (chainPoly k m j) p) +
        (if i = 0 then k * dpow else 0) * chainPoly k m j p +
        k * (jetU 0 p) ^ m * partialU i (chainPoly k m j) p := by
  have hfun : chainPoly k m (j + 1) =
      fun q ↦ (∑ r ∈ range (j + 1), jetU (r + 1) q * partialU r (chainPoly k m j) q) +
        k * (jetU 0 q) ^ m * chainPoly k m j q := by
    ext q
    rw [chainPoly_succ, totalDeriv_def, partialT_chainPoly, zero_add]
    rfl
  have hterm_d : ∀ r ∈ range (j + 1),
      HasDerivAt
        (fun x ↦ jetU (r + 1) (p.1, Function.update p.2 i x) *
          partialU r (chainPoly k m j) (p.1, Function.update p.2 i x))
        (partialU i (jetU (r + 1)) p * partialU r (chainPoly k m j) p +
          jetU (r + 1) p * partialU i (partialU r (chainPoly k m j)) p) (p.2 i) := by
    intro r _
    have hd1 : HasDerivAt (fun x ↦ jetU (r + 1) (p.1, Function.update p.2 i x))
        (partialU i (jetU (r + 1)) p) (p.2 i) := by
      by_cases hir : i = r + 1
      · subst hir; simpa [partialU_def, jetU_def] using hasDerivAt_id' (p.2 (r + 1))
      · simpa [partialU_def, jetU_def, Function.update_of_ne (Ne.symm hir)] using
          hasDerivAt_const (p.2 i) (p.2 (r + 1))
    have hd2 : HasDerivAt (fun x ↦ partialU r (chainPoly k m j) (p.1, Function.update p.2 i x))
        (partialU i (partialU r (chainPoly k m j)) p) (p.2 i) :=
      ((partialU_chainPoly_differentiableAt_coords_of_isOpen hV j r hcd_j hu0).2 i).hasDerivAt
    convert hd1.mul hd2 using 1
    simp [Function.update_eq_self]
  have hsum_d : HasDerivAt
      (fun x ↦ ∑ r ∈ range (j + 1),
        jetU (r + 1) (p.1, Function.update p.2 i x) *
          partialU r (chainPoly k m j) (p.1, Function.update p.2 i x))
      (∑ r ∈ range (j + 1),
        (partialU i (jetU (r + 1)) p * partialU r (chainPoly k m j) p +
          jetU (r + 1) p * partialU i (partialU r (chainPoly k m j)) p)) (p.2 i) := by
    convert HasDerivAt.sum hterm_d using 1
    ext x; simp
  have hpow_d : HasDerivAt (fun x ↦ k * (jetU 0 (p.1, Function.update p.2 i x)) ^ m)
      (if i = 0 then k * dpow else 0) (p.2 i) := by
    by_cases hi0 : i = 0
    · subst hi0
      simpa [jetU_def] using hpow0.const_mul k
    · simp only [hi0, ↓reduceIte]
      have hc : (fun x ↦ k * (jetU 0 (p.1, Function.update p.2 i x)) ^ m) =
          fun _ ↦ k * (p.2 0) ^ m := by
        ext x; simp [jetU_def, Function.update_of_ne (Ne.symm hi0)]
      rw [hc]
      exact hasDerivAt_const (p.2 i) _
  have hP_d : HasDerivAt (fun x ↦ chainPoly k m j (p.1, Function.update p.2 i x))
      (partialU i (chainPoly k m j) p) (p.2 i) :=
    (chainPoly_differentiableAt_u_of_isOpen hV j i hcd_j hu0).hasDerivAt
  have hprod_d : HasDerivAt
      (fun x ↦ k * (jetU 0 (p.1, Function.update p.2 i x)) ^ m *
        chainPoly k m j (p.1, Function.update p.2 i x))
      ((if i = 0 then k * dpow else 0) * chainPoly k m j p +
        k * (jetU 0 p) ^ m * partialU i (chainPoly k m j) p) (p.2 i) := by
    convert hpow_d.mul hP_d using 1
    simp [jetU_def, Function.update_eq_self]
  have hall : HasDerivAt
      (fun x ↦ chainPoly k m (j + 1) (p.1, Function.update p.2 i x))
      ((∑ r ∈ range (j + 1),
          (partialU i (jetU (r + 1)) p * partialU r (chainPoly k m j) p +
            jetU (r + 1) p * partialU i (partialU r (chainPoly k m j)) p)) +
        ((if i = 0 then k * dpow else 0) * chainPoly k m j p +
          k * (jetU 0 p) ^ m * partialU i (chainPoly k m j) p)) (p.2 i) := by
    convert hsum_d.add hprod_d using 1
    ext x
    rw [hfun]
    rfl
  have hpt0 : partialT (partialU i (chainPoly k m j)) p = 0 := by
    have hc : (fun s ↦ partialU i (chainPoly k m j) (s, p.2)) =
        fun _ ↦ partialU i (chainPoly k m j) p := by
      ext s
      rw [partialU_def, partialU_def]
      have h1 : (fun x ↦ chainPoly k m j (s, Function.update p.2 i x)) =
          fun x ↦ chainPoly k m j (p.1, Function.update p.2 i x) := by
        ext x; exact chainPoly_indep_t k m j s p.1 _
      rw [h1]
    rw [partialT_def, hc]; simp
  rw [partialU_def, hall.deriv, sum_add_distrib]
  have hcomm : ∑ r ∈ range (j + 1),
      jetU (r + 1) p * partialU i (partialU r (chainPoly k m j)) p =
      totalDeriv j (partialU i (chainPoly k m j)) p := by
    rw [totalDeriv_def, hpt0, zero_add]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [partialU_partialU_chainPoly_comm_of_isOpen hV j i r hcd_j hu0, jetU_def]
  rw [hcomm]
  ring

private lemma partialU_chainPoly_succ_zero_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (j : ℕ) {p : JetPoint}
    (hcd_j : ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (p.1, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V)
    {dpow : ℝ} (hpow0 : HasDerivAt (fun x : ℝ ↦ x ^ m) dpow (jetU 0 p)) :
    partialU 0 (chainPoly k m (j + 1)) p =
      totalDeriv j (partialU 0 (chainPoly k m j)) p +
        k * dpow * chainPoly k m j p +
        k * (jetU 0 p) ^ m * partialU 0 (chainPoly k m j) p := by
  rw [partialU_chainPoly_succ_aux hV j hcd_j hu0 hpow0 0]
  have hsum0 : ∑ r ∈ range (j + 1),
      partialU 0 (jetU (r + 1)) p * partialU r (chainPoly k m j) p = 0 := by
    refine sum_eq_zero fun r _ ↦ ?_
    rw [partialU_jetU_of_ne (by omega : (0 : ℕ) ≠ r + 1), zero_mul]
  rw [hsum0]
  simp

private lemma partialU_chainPoly_succ_succ_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (j s : ℕ) {p : JetPoint}
    (hcd_j : ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (p.1, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (hu0 : jetU 0 p ∈ V)
    {dpow : ℝ} (hpow0 : HasDerivAt (fun x : ℝ ↦ x ^ m) dpow (jetU 0 p)) :
    partialU (s + 1) (chainPoly k m (j + 1)) p =
      totalDeriv j (partialU (s + 1) (chainPoly k m j)) p +
        partialU s (chainPoly k m j) p +
        k * (jetU 0 p) ^ m * partialU (s + 1) (chainPoly k m j) p := by
  rw [partialU_chainPoly_succ_aux hV j hcd_j hu0 hpow0 (s + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul, add_zero]
  by_cases hsj : s ≤ j
  · have hsum_s : ∑ r ∈ range (j + 1),
        partialU (s + 1) (jetU (r + 1)) p * partialU r (chainPoly k m j) p =
        partialU s (chainPoly k m j) p := by
      rw [sum_eq_single s]
      · simp [partialU_jetU_self]
      · intro r _ hrs
        rw [partialU_jetU_of_ne (by omega : s + 1 ≠ r + 1), zero_mul]
      · intro hnot
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le hsj)) hnot
    rw [hsum_s]
  · have hsum0 : ∑ r ∈ range (j + 1),
        partialU (s + 1) (jetU (r + 1)) p * partialU r (chainPoly k m j) p = 0 := by
      refine sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [partialU_jetU_of_ne (by omega : s + 1 ≠ r + 1), zero_mul]
    rw [hsum0, partialU_chainPoly_of_gt k m (by omega : j < s) p]

private lemma hasDerivAt_rpow_natCast (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (m : ℝ)) ((m : ℝ) * x ^ (m - 1)) x := by
  have hfun : (fun y : ℝ ↦ y ^ (m : ℝ)) = fun y : ℝ ↦ y ^ m := by
    ext y; exact Real.rpow_natCast y m
  rw [hfun]
  exact hasDerivAt_pow m x

theorem partialU_chainPoly_succ_zero (k m : ℝ) (j : ℕ) {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    partialU 0 (chainPoly k m (j + 1)) p =
      totalDeriv j (partialU 0 (chainPoly k m j)) p +
        k * m * (jetU 0 p) ^ (m - 1) * chainPoly k m j p +
        k * (jetU 0 p) ^ m * partialU 0 (chainPoly k m j) p := by
  rw [partialU_chainPoly_succ_zero_of_isOpen isOpen_Ioi j (chainPoly_contDiffOn k m j p.1) hu0
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0)))]
  ring

theorem partialU_chainPoly_int_succ_zero (k : ℝ) (m : ℤ) (j : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    partialU 0 (chainPoly k (m : ℝ) (j + 1)) p =
      totalDeriv j (partialU 0 (chainPoly k (m : ℝ) j)) p +
        k * (m : ℝ) * (jetU 0 p) ^ ((m : ℝ) - 1) * chainPoly k (m : ℝ) j p +
        k * (jetU 0 p) ^ (m : ℝ) * partialU 0 (chainPoly k (m : ℝ) j) p := by
  rw [partialU_chainPoly_succ_zero_of_isOpen isOpen_ne j (chainPoly_int_contDiffOn k m j p.1) hu0
    (Real.hasDerivAt_rpow_const (Or.inl hu0))]
  ring

theorem partialU_chainPoly_nat_succ_zero (k : ℝ) (m : ℕ) (j : ℕ) (p : JetPoint) :
    partialU 0 (chainPoly k (m : ℝ) (j + 1)) p =
      totalDeriv j (partialU 0 (chainPoly k (m : ℝ) j)) p +
        k * (m : ℝ) * (jetU 0 p) ^ (m - 1) * chainPoly k (m : ℝ) j p +
        k * (jetU 0 p) ^ m * partialU 0 (chainPoly k (m : ℝ) j) p := by
  rw [partialU_chainPoly_succ_zero_of_isOpen isOpen_univ j
    (chainPoly_nat_contDiff k m j p.1).contDiffOn (Set.mem_univ _)
    (hasDerivAt_rpow_natCast m (jetU 0 p)),
    Real.rpow_natCast]
  ring

theorem partialU_chainPoly_succ_succ (k m : ℝ) (j s : ℕ) {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    partialU (s + 1) (chainPoly k m (j + 1)) p =
      totalDeriv j (partialU (s + 1) (chainPoly k m j)) p +
        partialU s (chainPoly k m j) p +
        k * (jetU 0 p) ^ m * partialU (s + 1) (chainPoly k m j) p :=
  partialU_chainPoly_succ_succ_of_isOpen isOpen_Ioi j s (chainPoly_contDiffOn k m j p.1) hu0
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0)))

theorem partialU_chainPoly_int_succ_succ (k : ℝ) (m : ℤ) (j s : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    partialU (s + 1) (chainPoly k (m : ℝ) (j + 1)) p =
      totalDeriv j (partialU (s + 1) (chainPoly k (m : ℝ) j)) p +
        partialU s (chainPoly k (m : ℝ) j) p +
        k * (jetU 0 p) ^ (m : ℝ) * partialU (s + 1) (chainPoly k (m : ℝ) j) p :=
  partialU_chainPoly_succ_succ_of_isOpen isOpen_ne j s (chainPoly_int_contDiffOn k m j p.1) hu0
    (Real.hasDerivAt_rpow_const (Or.inl hu0))

theorem partialU_chainPoly_nat_succ_succ (k : ℝ) (m : ℕ) (j s : ℕ) (p : JetPoint) :
    partialU (s + 1) (chainPoly k (m : ℝ) (j + 1)) p =
      totalDeriv j (partialU (s + 1) (chainPoly k (m : ℝ) j)) p +
        partialU s (chainPoly k (m : ℝ) j) p +
        k * (jetU 0 p) ^ m * partialU (s + 1) (chainPoly k (m : ℝ) j) p := by
  rw [partialU_chainPoly_succ_succ_of_isOpen isOpen_univ j s
    (chainPoly_nat_contDiff k m j p.1).contDiffOn (Set.mem_univ _)
    (hasDerivAt_rpow_natCast m (jetU 0 p)),
    Real.rpow_natCast]

/-! ### 4. Trajectory Regularity and Evolutionary Prolongation Invariance -/

private lemma chainPoly_jetOf_contDiffOn_of_isOpen {k m : ℝ} (V : Set ℝ)
    {n j : ℕ} (hjn : j ≤ n) {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ}
    (hu_smooth : ContDiffOn ℝ (2 * n) u s) (huV : ∀ τ ∈ s, u τ ∈ V)
    (hcd_j : ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (0, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V}) :
    ContDiffOn ℝ n (fun τ ↦ chainPoly k m j (jetOf u τ)) s := by
  let fn : (Fin (j + 1) → ℝ) → ℝ :=
    fun x ↦ chainPoly k m j (0, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
  let g : ℝ → (Fin (j + 1) → ℝ) := fun τ a ↦ iteratedDeriv a.1 u τ
  have hfn : ContDiffOn ℝ n fn {x : Fin (j + 1) → ℝ | x 0 ∈ V} := hcd_j.of_le le_top
  have hg : ContDiffOn ℝ n g s := by
    refine contDiffOn_pi.2 fun a : Fin (j + 1) ↦ ?_
    have ha_lt : a.1 < j + 1 := a.2
    have ha : a.1 ≤ n := by omega
    have h1 := contDiffOn_iteratedDeriv_of_isOpen (by omega : a.1 ≤ 2 * n) hs_open hu_smooth
    have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((2 * n - a.1 : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    exact h1.of_le hle
  have hmaps : Set.MapsTo g s {x : Fin (j + 1) → ℝ | x 0 ∈ V} := fun τ hτ ↦ by
    simpa [g] using huV τ hτ
  have heq : (fun τ ↦ chainPoly k m j (jetOf u τ)) = fn ∘ g := by
    ext τ
    dsimp only [Function.comp_apply, fn, g]
    rw [jetOf_def, chainPoly_indep_t k m j τ 0]
    refine hasJetOrder_chainPoly k m j 0 _ _ fun a ha ↦ ?_
    simp [ha]
  rw [heq]
  exact hfn.comp hg hmaps

theorem chainPoly_jetOf_contDiffOn (k m : ℝ) {n j : ℕ} (hjn : j ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n) u s)
    (hu_pos : ∀ τ ∈ s, 0 < u τ) :
    ContDiffOn ℝ n (fun τ ↦ chainPoly k m j (jetOf u τ)) s :=
  chainPoly_jetOf_contDiffOn_of_isOpen (Set.Ioi 0) hjn hs_open hu_smooth hu_pos
    (chainPoly_contDiffOn k m j 0)

theorem chainPoly_int_jetOf_contDiffOn (k : ℝ) (m : ℤ) {n j : ℕ} (hjn : j ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0) :
    ContDiffOn ℝ n (fun τ ↦ chainPoly k (m : ℝ) j (jetOf u τ)) s :=
  chainPoly_jetOf_contDiffOn_of_isOpen {x | x ≠ 0} hjn hs_open hu_smooth hu_ne
    (chainPoly_int_contDiffOn k m j 0)

theorem chainPoly_nat_jetOf_contDiffOn (k : ℝ) (m : ℕ) {n j : ℕ} (hjn : j ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n) u s) :
    ContDiffOn ℝ n (fun τ ↦ chainPoly k (m : ℝ) j (jetOf u τ)) s :=
  chainPoly_jetOf_contDiffOn_of_isOpen Set.univ hjn hs_open hu_smooth (fun _ _ ↦ Set.mem_univ _)
    (chainPoly_nat_contDiff k m j 0).contDiffOn

private lemma hasDerivAt_partialU_chainPoly_jetOf {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    {n j : ℕ} (hjn : j ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    {τ : ℝ} (hτ : τ ∈ s) (hu0 : u τ ∈ V)
    (hcd_j : ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (0, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (l : ℕ) :
    HasDerivAt (fun x ↦ partialU l (chainPoly k m j) (jetOf u x))
      (totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ)) τ := by
  let f : ℝ × (Fin (j + 1) → ℝ) → ℝ :=
    fun q ↦ partialU l (chainPoly k m j)
      (q.1, fun a ↦ if h : a ≤ j then q.2 ⟨a, Nat.lt_succ_of_le h⟩ else 0)
  let g : (Fin (j + 1) → ℝ) → ℝ :=
    fun x ↦ partialU l (chainPoly k m j)
      (0, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
  have hopen : IsOpen {x : Fin (j + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
  have hy₀ : (fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) ∈ {x : Fin (j + 1) → ℝ | x 0 ∈ V} := by
    simpa using hu0
  have hg_diff : DifferentiableAt ℝ g (fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) :=
    ((partialU_chainPoly_contDiffOn_of_isOpen hV j l 0 hcd_j).contDiffAt
      (hopen.mem_nhds hy₀)).differentiableAt (by simp)
  have hfg : f = g ∘ Prod.snd := by
    ext q
    dsimp only [Function.comp_apply, f, g]
    rw [partialU_def, partialU_def]
    have h1 :
        (fun x ↦ chainPoly k m j (q.1,
          Function.update (fun a ↦ if h : a ≤ j then q.2 ⟨a, Nat.lt_succ_of_le h⟩ else 0) l x)) =
        fun x ↦ chainPoly k m j (0,
          Function.update (fun a ↦ if h : a ≤ j then q.2 ⟨a, Nat.lt_succ_of_le h⟩ else 0) l x) := by
      ext x; exact chainPoly_indep_t k m j q.1 0 _
    rw [h1]
  have hf_diff : DifferentiableAt ℝ f (τ, fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) := by
    rw [hfg]
    exact hg_diff.comp _ differentiableAt_snd
  refine hasDerivAt_comp_jetOf (fun p ↦ ?_) hf_diff (fun r hr ↦ ?_)
  · refine hasJetOrder_partialU_chainPoly k m j l p.1 _ _ fun a ha ↦ ?_
    simp [ha]
  · have hrn : r ≤ n := hr.trans hjn
    have hlt : ((r : ℕ) : WithTop ℕ∞) < ((2 * n + 1 : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
    exact differentiableAt_iteratedDeriv_of_contDiffOn hlt hs_open hu_smooth hτ

private noncomputable def iterCoordFn {n : ℕ} (fρ : ℝ × (Fin n → ℝ) → ℝ) :
    (l : ℕ) → ℝ × (Fin (n + l) → ℝ) → ℝ
  | 0, q => fρ (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + 0)))
  | l + 1, q =>
    fderiv ℝ (iterCoordFn fρ l)
        (q.1, fun i : Fin (n + l) ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + (l + 1)))) (1, 0) +
      ∑ r : Fin (n + l),
        q.2 (⟨r.1 + 1, by omega⟩ : Fin (n + (l + 1))) *
          fderiv ℝ (iterCoordFn fρ l)
            (q.1, fun i : Fin (n + l) ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + (l + 1))))
            (0, Pi.single r 1)

private lemma isOpen_liftJetSet {n l : ℕ} {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) :
    IsOpen {q : ℝ × (Fin (n + l) → ℝ) |
      (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l))) ∈ U} := by
  have hcont : Continuous (fun q : ℝ × (Fin (n + l) → ℝ) ↦
      (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l)))) :=
    continuous_fst.prodMk (continuous_pi fun i : Fin n ↦
      (continuous_apply (⟨i.1, by omega⟩ : Fin (n + l))).comp continuous_snd)
  exact hU.preimage hcont

private lemma contDiffOn_iterCoordFn {n : ℕ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U) :
    ∀ {l : ℕ}, l ≤ n →
      ContDiffOn ℝ ((n - l : ℕ)) (iterCoordFn fρ l)
        {q : ℝ × (Fin (n + l) → ℝ) |
          (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l))) ∈ U}
  | 0, _ => by
    let proj : ℝ × (Fin (n + 0) → ℝ) → ℝ × (Fin n → ℝ) :=
      fun q ↦ (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + 0)))
    let U_0 : Set (ℝ × (Fin (n + 0) → ℝ)) := {q | proj q ∈ U}
    have hproj : ContDiff ℝ ⊤ proj :=
      contDiff_fst.prodMk (contDiff_pi.2 fun i : Fin n ↦
        contDiff_pi.mp contDiff_snd (⟨i.1, by omega⟩ : Fin (n + 0)))
    exact hfρ.comp ((hproj.contDiffOn (s := U_0)).of_le le_top) (fun _ hq ↦ hq)
  | l + 1, hln => by
    have hl_le : l ≤ n := Nat.le_of_succ_le hln
    let proj : ℝ × (Fin (n + (l + 1)) → ℝ) → ℝ × (Fin (n + l) → ℝ) :=
      fun q ↦ (q.1, fun i : Fin (n + l) ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + (l + 1))))
    let U_l : Set (ℝ × (Fin (n + l) → ℝ)) :=
      {q | (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l))) ∈ U}
    let U_l1 : Set (ℝ × (Fin (n + (l + 1)) → ℝ)) :=
      {q | (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + (l + 1)))) ∈ U}
    have hproj_cd : ContDiff ℝ ⊤ proj :=
      contDiff_fst.prodMk (contDiff_pi.2 fun i : Fin (n + l) ↦
        contDiff_pi.mp contDiff_snd (⟨i.1, by omega⟩ : Fin (n + (l + 1))))
    have hU_l : IsOpen U_l := isOpen_liftJetSet hU
    have hih : ContDiffOn ℝ ((n - l : ℕ)) (iterCoordFn fρ l) U_l :=
      contDiffOn_iterCoordFn hU hfρ hl_le
    have hle : ((n - (l + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - l : ℕ) : WithTop ℕ∞) := by
      have : n - (l + 1) + 1 = n - l := by omega
      exact_mod_cast this.le
    have hfd : ContDiffOn ℝ ((n - (l + 1) : ℕ)) (fderiv ℝ (iterCoordFn fρ l)) U_l :=
      hih.fderiv_of_isOpen hU_l hle
    have hmaps : Set.MapsTo proj U_l1 U_l := fun q hq ↦ hq
    have hterm0 : ContDiffOn ℝ ((n - (l + 1) : ℕ))
        (fun q ↦ fderiv ℝ (iterCoordFn fρ l) (proj q) (1, 0)) U_l1 :=
      (hfd.comp ((hproj_cd.contDiffOn (s := U_l1)).of_le le_top) hmaps).clm_apply contDiffOn_const
    have hsum : ContDiffOn ℝ ((n - (l + 1) : ℕ))
        (fun q ↦ ∑ r : Fin (n + l),
          q.2 (⟨r.1 + 1, by omega⟩ : Fin (n + (l + 1))) *
            fderiv ℝ (iterCoordFn fρ l) (proj q) (0, Pi.single r 1)) U_l1 := by
      refine ContDiffOn.sum fun r _ ↦ ?_
      have hc : ContDiffOn ℝ ((n - (l + 1) : ℕ)) (fun q : ℝ × (Fin (n + (l + 1)) → ℝ) ↦
          q.2 (⟨r.1 + 1, by omega⟩ : Fin (n + (l + 1)))) U_l1 :=
        (contDiff_pi.mp contDiff_snd (⟨r.1 + 1, by omega⟩ : Fin (n + (l + 1)))).contDiffOn
      have hd : ContDiffOn ℝ ((n - (l + 1) : ℕ))
          (fun q ↦ fderiv ℝ (iterCoordFn fρ l) (proj q) (0, Pi.single r 1)) U_l1 :=
        (hfd.comp ((hproj_cd.contDiffOn (s := U_l1)).of_le le_top) hmaps).clm_apply contDiffOn_const
      exact hc.mul hd
    exact hterm0.add hsum

private lemma iterate_totalDeriv_eq_iterCoordFn {n : ℕ} (hn : 1 ≤ n)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U) :
    ∀ {l R : ℕ}, l ≤ n → n - 1 + l ≤ R →
      ∀ p : JetPoint, (p.1, fun i : Fin n ↦ p.2 i.1) ∈ U →
        Nat.iterate (totalDeriv R) l ρ p =
          iterCoordFn fρ l (p.1, fun i : Fin (n + l) ↦ p.2 i.1)
  | 0, _, _, _, p, _ => hρf p
  | l + 1, R, hln, hlR, p, hpU => by
    have hl_le : l ≤ n := Nat.le_of_succ_le hln
    have hlR' : n - 1 + l ≤ R := Nat.le_of_succ_le hlR
    let U_l : Set (ℝ × (Fin (n + l) → ℝ)) :=
      {q | (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l))) ∈ U}
    have hU_l : IsOpen U_l := isOpen_liftJetSet hU
    have hcd_l : ContDiffOn ℝ ((n - l : ℕ)) (iterCoordFn fρ l) U_l :=
      contDiffOn_iterCoordFn hU hfρ hl_le
    have h1 : (1 : WithTop ℕ∞) ≤ ((n - l : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    let x₀ : ℝ × (Fin (n + l) → ℝ) := (p.1, fun i : Fin (n + l) ↦ p.2 i.1)
    have hx₀ : x₀ ∈ U_l := hpU
    have hdiff_l : DifferentiableAt ℝ (iterCoordFn fρ l) x₀ :=
      ((hcd_l.of_le h1).contDiffAt (hU_l.mem_nhds hx₀)).differentiableAt (by simp)
    have hev_nhds : ∀ᶠ q : JetPoint in nhds p,
        Nat.iterate (totalDeriv R) l ρ q =
          iterCoordFn fρ l (q.1, fun i : Fin (n + l) ↦ q.2 i.1) := by
      have hcont : Continuous (fun q : JetPoint ↦ (q.1, fun i : Fin n ↦ q.2 i.1)) :=
        continuous_fst.prodMk (continuous_pi fun i : Fin n ↦
          (continuous_apply i.1).comp continuous_snd)
      filter_upwards [(hU.preimage hcont).mem_nhds hpU] with q hqU
      exact iterate_totalDeriv_eq_iterCoordFn hn hρf hU hfρ hl_le hlR' q hqU
    have hpt_eq : partialT (Nat.iterate (totalDeriv R) l ρ) p =
        fderiv ℝ (iterCoordFn fρ l) x₀ (1, 0) := by
      have hev_t : (fun s ↦ Nat.iterate (totalDeriv R) l ρ (s, p.2)) =ᶠ[nhds p.1]
          (iterCoordFn fρ l) ∘ fun s : ℝ ↦ (s, x₀.2) := by
        have hcont_t : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 :=
          (continuousAt_id' p.1).prodMk continuousAt_const
        exact hcont_t.eventually hev_nhds
      have hline : HasDerivAt (fun s : ℝ ↦ (s, x₀.2)) (1, (0 : Fin (n + l) → ℝ)) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 x₀.2)
      have hcomp := hdiff_l.hasFDerivAt.comp_hasDerivAt p.1 hline
      rw [partialT_def, hev_t.deriv_eq, hcomp.deriv]
    have hpu_eq : ∀ r : Fin (n + l),
        partialU r.1 (Nat.iterate (totalDeriv R) l ρ) p =
          fderiv ℝ (iterCoordFn fρ l) x₀ (0, Pi.single r 1) := by
      intro r
      have hev_u : (fun y ↦ Nat.iterate (totalDeriv R) l ρ (p.1, Function.update p.2 r.1 y)) =ᶠ[
          nhds (p.2 r.1)]
          (iterCoordFn fρ l) ∘ fun y : ℝ ↦ (p.1, Function.update x₀.2 r y) := by
        have hcont_u : ContinuousAt (fun y : ℝ ↦ (p.1, Function.update p.2 r.1 y)) (p.2 r.1) :=
          continuousAt_const.prodMk (continuousAt_pi.2 fun a ↦ by
            by_cases har : a = r.1
            · have ha_eq : p.2 r.1 = p.2 a := by rw [har]
              rw [ha_eq]
              simpa [har] using (continuousAt_id' (p.2 a))
            · simp [har, continuousAt_const])
        have hev_p : ∀ᶠ q : JetPoint in nhds (p.1, Function.update p.2 r.1 (p.2 r.1)),
            Nat.iterate (totalDeriv R) l ρ q =
              iterCoordFn fρ l (q.1, fun i : Fin (n + l) ↦ q.2 i.1) := by
          simpa [Function.update_eq_self] using hev_nhds
        filter_upwards [hcont_u.eventually hev_p] with y hy
        dsimp only [Function.comp_apply]
        rw [hy]
        congr 1
        apply Prod.ext
        · rfl
        · funext i
          by_cases hir : i = r
          · subst hir; simp [x₀]
          · have hne : i.1 ≠ r.1 := Fin.val_ne_of_ne hir
            simp [x₀, Function.update_of_ne hne, Function.update_of_ne hir]
      have hline : HasDerivAt (fun y : ℝ ↦ (p.1, Function.update x₀.2 r y))
          ((0 : ℝ), Pi.single r 1) (p.2 r.1) := by
        refine (hasDerivAt_const (p.2 r.1) p.1).prodMk (hasDerivAt_pi.2 fun i ↦ ?_)
        by_cases hir : i = r
        · subst hir; simpa using hasDerivAt_id' (p.2 i.1)
        · simp [hir, hasDerivAt_const]
      have hfp : HasFDerivAt (iterCoordFn fρ l) (fderiv ℝ (iterCoordFn fρ l) x₀)
          (p.1, Function.update x₀.2 r (p.2 r.1)) := by
        simpa [x₀] using hdiff_l.hasFDerivAt
      have hcomp := hfp.comp_hasDerivAt (p.2 r.1) hline
      rw [partialU_def, hev_u.deriv_eq, hcomp.deriv]
    rw [Function.iterate_succ_apply']
    have hR_eq : totalDeriv R (Nat.iterate (totalDeriv R) l ρ) p =
        totalDeriv (n - 1 + l) (Nat.iterate (totalDeriv R) l ρ) p := by
      rw [totalDeriv_def, totalDeriv_def]
      congr 1
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ hlR')) fun k hk hnot ↦ ?_
      rw [mem_range, not_lt] at hnot
      have hzero : partialU k (Nat.iterate (totalDeriv R) l ρ) p = 0 := by
        have hev_k : (fun y ↦ Nat.iterate (totalDeriv R) l ρ (p.1, Function.update p.2 k y)) =ᶠ[
            nhds (p.2 k)] fun _ ↦ iterCoordFn fρ l x₀ := by
          have hcont_k : ContinuousAt (fun y : ℝ ↦ (p.1, Function.update p.2 k y)) (p.2 k) :=
            continuousAt_const.prodMk (continuousAt_pi.2 fun a ↦ by
              by_cases hak : a = k
              · have ha_eq : p.2 k = p.2 a := by rw [hak]
                rw [ha_eq]
                simpa [hak] using (continuousAt_id' (p.2 a))
              · simp [hak, continuousAt_const])
          have hev_p : ∀ᶠ q : JetPoint in nhds (p.1, Function.update p.2 k (p.2 k)),
              Nat.iterate (totalDeriv R) l ρ q =
                iterCoordFn fρ l (q.1, fun i : Fin (n + l) ↦ q.2 i.1) := by
            simpa [Function.update_eq_self] using hev_nhds
          filter_upwards [hcont_k.eventually hev_p] with y hy
          rw [hy]
          congr 1
          apply Prod.ext
          · rfl
          · funext i
            have hik : i.1 ≠ k := by omega
            simp [x₀, Function.update_of_ne hik]
        rw [partialU_def, hev_k.deriv_eq]
        simp
      rw [hzero, mul_zero]
    rw [hR_eq, totalDeriv_def, hpt_eq]
    have hnl : n - 1 + l + 1 = n + l := by omega
    rw [hnl, ← Fin.sum_univ_eq_sum_range]
    dsimp only [iterCoordFn]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hpu_eq r]

private lemma iterate_totalDeriv_jetOf_eq {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U)
    (hmaps : ∀ τ ∈ s, (τ, fun i : Fin n ↦ iteratedDeriv i.1 u τ) ∈ U) :
    ∀ {l R : ℕ}, l ≤ n → n - 1 + l ≤ R →
      ∀ τ ∈ s,
        Nat.iterate (totalDeriv R) l ρ (jetOf u τ) =
          iteratedDeriv l (fun x ↦ ρ (jetOf u x)) τ
  | 0, _, _, _, τ, _ => rfl
  | l + 1, R, hln, hlR, τ, hτ => by
    have hl_le : l ≤ n := Nat.le_of_succ_le hln
    have hlR' : n - 1 + l ≤ R := Nat.le_of_succ_le hlR
    have hih : ∀ x ∈ s, Nat.iterate (totalDeriv R) l ρ (jetOf u x) =
        iteratedDeriv l (fun z ↦ ρ (jetOf u z)) x :=
      iterate_totalDeriv_jetOf_eq hn hs_open hu_smooth hρf hU hfρ hmaps hl_le hlR'
    let U_l : Set (ℝ × (Fin (n + l) → ℝ)) :=
      {q | (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n + l))) ∈ U}
    have hU_l : IsOpen U_l := isOpen_liftJetSet hU
    have hcd_l : ContDiffOn ℝ ((n - l : ℕ)) (iterCoordFn fρ l) U_l :=
      contDiffOn_iterCoordFn hU hfρ hl_le
    have h1 : (1 : WithTop ℕ∞) ≤ ((n - l : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    let x₀ : ℝ × (Fin (n + l) → ℝ) := (τ, fun i : Fin (n + l) ↦ iteratedDeriv i.1 u τ)
    have hdiff_l : DifferentiableAt ℝ (iterCoordFn fρ l) x₀ :=
      ((hcd_l.of_le h1).contDiffAt (hU_l.mem_nhds (hmaps τ hτ))).differentiableAt (by simp)
    have hev_traj : (fun x ↦ Nat.iterate (totalDeriv R) l ρ (jetOf u x)) =ᶠ[nhds τ]
        (iterCoordFn fρ l) ∘ fun x : ℝ ↦ (x, fun i : Fin (n + l) ↦ iteratedDeriv i.1 u x) := by
      filter_upwards [hs_open.mem_nhds hτ] with x hx
      exact iterate_totalDeriv_eq_iterCoordFn hn hρf hU hfρ hl_le hlR' (jetOf u x) (hmaps x hx)
    have hline : HasDerivAt
        (fun x : ℝ ↦ (x, fun i : Fin (n + l) ↦ iteratedDeriv i.1 u x))
        (1, fun i : Fin (n + l) ↦ iteratedDeriv (i.1 + 1) u τ) τ := by
      refine (hasDerivAt_id' τ).prodMk (hasDerivAt_pi.2 fun i : Fin (n + l) ↦ ?_)
      have hi_lt : i.1 < n + l := i.2
      have hlt : ((i.1 : ℕ) : WithTop ℕ∞) < ((2 * n + 1 : ℕ) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
      have hd := differentiableAt_iteratedDeriv_of_contDiffOn hlt hs_open hu_smooth hτ
      have hda := hd.hasDerivAt
      rwa [← iteratedDeriv_succ] at hda
    have hcomp := hdiff_l.hasFDerivAt.comp_hasDerivAt τ hline
    have hev_iter : (fun x ↦ Nat.iterate (totalDeriv R) l ρ (jetOf u x)) =ᶠ[nhds τ]
        iteratedDeriv l (fun z ↦ ρ (jetOf u z)) := by
      filter_upwards [hs_open.mem_nhds hτ] with x hx
      exact hih x hx
    rw [iteratedDeriv_succ, ← hev_iter.deriv_eq, hev_traj.deriv_eq, hcomp.deriv]
    rw [iterate_totalDeriv_eq_iterCoordFn hn hρf hU hfρ hln hlR (jetOf u τ) (hmaps τ hτ)]
    dsimp only [iterCoordFn, x₀]
    have hgrad :
        fderiv ℝ (iterCoordFn fρ l) x₀ (1, fun i : Fin (n + l) ↦ iteratedDeriv (i.1 + 1) u τ) =
          fderiv ℝ (iterCoordFn fρ l) x₀ (1, 0) +
            ∑ r : Fin (n + l),
              iteratedDeriv (r.1 + 1) u τ *
                fderiv ℝ (iterCoordFn fρ l) x₀ (0, Pi.single r 1) := by
      have hdecomp : (1, fun i : Fin (n + l) ↦ iteratedDeriv (i.1 + 1) u τ) =
          ((1 : ℝ), (0 : Fin (n + l) → ℝ)) +
            ∑ r : Fin (n + l),
              (iteratedDeriv (r.1 + 1) u τ) • ((0 : ℝ), Pi.single r 1) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_add, map_sum]
      congr 1
      refine sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hgrad]
    rfl

private noncomputable def jetEvol (j : ℕ) (ρ F : JetPoint → ℝ) (u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑ l ∈ range (j + 1), iteratedDeriv l (fun x ↦ ρ (jetOf u x)) τ * partialU l F (jetOf u τ)

private lemma jetEvol_chainPoly_eq {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hV_ne : ∀ x ∈ V, x ≠ 0)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun i ↦ if h : i ≤ d then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (huV : ∀ τ ∈ s, u τ ∈ V)
    {ρ : JetPoint → ℝ} (hrho_smooth : ContDiffOn ℝ n (fun x ↦ ρ (jetOf u x)) s)
    (hrho_deriv : ∀ τ ∈ s,
      deriv (fun x ↦ ρ (jetOf u x)) τ =
        (deriv u τ / u τ - k * m * (u τ) ^ m) * ρ (jetOf u τ)) :
    ∀ {j : ℕ}, j ≤ n → ∀ τ ∈ s,
      jetEvol j ρ (chainPoly k m j) u τ =
        (ρ (jetOf u τ) / u τ) * chainPoly k m j (jetOf u τ)
  | 0, _, τ, hτ => by
    unfold jetEvol
    rw [range_one, sum_singleton, iteratedDeriv_zero, chainPoly_zero, partialU_jetU_self,
      mul_one, jetU_def, jetOf_def]
    simp only [iteratedDeriv_zero]
    have hu_ne : u τ ≠ 0 := hV_ne (u τ) (huV τ hτ)
    field_simp [hu_ne]
  | j + 1, hjn, τ, hτ => by
    have hj_le : j ≤ n := Nat.le_of_succ_le hjn
    have hu_ne : u τ ≠ 0 := hV_ne (u τ) (huV τ hτ)
    have hu0_V : jetU 0 (jetOf u τ) ∈ V := by
      rw [jetU_def, jetOf_def]
      simpa using huV τ hτ
    have hu0_ne : jetU 0 (jetOf u τ) ≠ 0 := hV_ne _ hu0_V
    have hpow0 : HasDerivAt (fun x : ℝ ↦ x ^ m)
        (m * (jetU 0 (jetOf u τ)) ^ (m - 1)) (jetU 0 (jetOf u τ)) :=
      Real.hasDerivAt_rpow_const (Or.inl hu0_ne)
    have hcd_j : ContDiffOn ℝ ⊤
        (fun x : Fin (j + 1) → ℝ ↦
          chainPoly k m j
            ((jetOf u τ).1, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
        {x | x 0 ∈ V} := hcd j (jetOf u τ).1
    have hih : ∀ x ∈ s, jetEvol j ρ (chainPoly k m j) u x =
        (ρ (jetOf u x) / u x) * chainPoly k m j (jetOf u x) :=
      jetEvol_chainPoly_eq hV hV_ne hcd hn hs_open hu_smooth huV hrho_smooth hrho_deriv hj_le
    let hlhs_val : ℝ :=
      ∑ l ∈ range (j + 1),
        (iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
            partialU l (chainPoly k m j) (jetOf u τ) +
          iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
            totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ))
    have hlhs_d : HasDerivAt (fun x ↦ jetEvol j ρ (chainPoly k m j) u x) hlhs_val τ := by
      unfold jetEvol
      have hterm : ∀ l ∈ range (j + 1),
          HasDerivAt
            (fun x ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) x *
              partialU l (chainPoly k m j) (jetOf u x))
            (iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
                partialU l (chainPoly k m j) (jetOf u τ) +
              iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
                totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ)) τ := by
        intro l hl
        have hlj : l ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hl)
        have hd1 : HasDerivAt (iteratedDeriv l (fun z ↦ ρ (jetOf u z)))
            (iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ) τ := by
          have hlt : ((l : ℕ) : WithTop ℕ∞) < ((n : ℕ) : WithTop ℕ∞) :=
            WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
          have hd := differentiableAt_iteratedDeriv_of_contDiffOn hlt hs_open hrho_smooth hτ
          have hda := hd.hasDerivAt
          rwa [← iteratedDeriv_succ] at hda
        have hd2 :=
          hasDerivAt_partialU_chainPoly_jetOf hV hj_le hs_open hu_smooth hτ (huV τ hτ) (hcd j 0) l
        exact hd1.mul hd2
      convert HasDerivAt.sum hterm using 1
      ext x; simp
    have hu_le1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 1 : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    have hu_d : HasDerivAt u (deriv u τ) τ :=
      ((hu_smooth.of_le hu_le1).contDiffAt (hs_open.mem_nhds hτ)).differentiableAt (by simp)
        |>.hasDerivAt
    have hrho_le1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hn)
    have hrho_d : HasDerivAt (fun x ↦ ρ (jetOf u x)) (deriv (fun z ↦ ρ (jetOf u z)) τ) τ :=
      ((hrho_smooth.of_le hrho_le1).contDiffAt (hs_open.mem_nhds hτ)).differentiableAt (by simp)
        |>.hasDerivAt
    have hP_d : HasDerivAt (fun x ↦ chainPoly k m j (jetOf u x))
        (totalDeriv j (chainPoly k m j) (jetOf u τ)) τ := by
      let f : ℝ × (Fin (j + 1) → ℝ) → ℝ :=
        fun q ↦ chainPoly k m j (0, fun a ↦ if h : a ≤ j then q.2 ⟨a, Nat.lt_succ_of_le h⟩ else 0)
      let g : (Fin (j + 1) → ℝ) → ℝ :=
        fun x ↦ chainPoly k m j (0, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
      have hopen : IsOpen {x : Fin (j + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
      have hy₀ : (fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) ∈
          {x : Fin (j + 1) → ℝ | x 0 ∈ V} := by
        simpa using huV τ hτ
      have hg_diff : DifferentiableAt ℝ g (fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) :=
        ((hcd j 0).contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
      have hf_diff : DifferentiableAt ℝ f (τ, fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u τ) := by
        change DifferentiableAt ℝ (g ∘ Prod.snd) _
        exact hg_diff.comp _ differentiableAt_snd
      refine hasDerivAt_comp_jetOf (fun p ↦ ?_) hf_diff (fun r hr ↦ ?_)
      · dsimp only [f]
        rw [chainPoly_indep_t k m j p.1 0]
        refine hasJetOrder_chainPoly k m j 0 _ _ fun a ha ↦ ?_
        simp [ha]
      · have hlt : ((r : ℕ) : WithTop ℕ∞) < ((2 * n + 1 : ℕ) : WithTop ℕ∞) :=
          WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
        exact differentiableAt_iteratedDeriv_of_contDiffOn hlt hs_open hu_smooth hτ
    let hrhs_val : ℝ :=
      ((deriv (fun z ↦ ρ (jetOf u z)) τ * u τ - ρ (jetOf u τ) * deriv u τ) / (u τ) ^ 2) *
          chainPoly k m j (jetOf u τ) +
        (ρ (jetOf u τ) / u τ) * totalDeriv j (chainPoly k m j) (jetOf u τ)
    have hrhs_d : HasDerivAt (fun x ↦ (ρ (jetOf u x) / u x) * chainPoly k m j (jetOf u x))
        hrhs_val τ :=
      (hrho_d.div hu_d hu_ne).mul hP_d
    have hev_eq : (fun x ↦ jetEvol j ρ (chainPoly k m j) u x) =ᶠ[nhds τ]
        fun x ↦ (ρ (jetOf u x) / u x) * chainPoly k m j (jetOf u x) := by
      filter_upwards [hs_open.mem_nhds hτ] with x hx
      exact hih x hx
    have hlhs_eq_rhs : hlhs_val = hrhs_val := by
      rw [← hlhs_d.deriv, hev_eq.deriv_eq, hrhs_d.deriv]
    have hgt0 : partialU (j + 1) (chainPoly k m j) = fun _ ↦ 0 := by
      ext q; exact partialU_chainPoly_of_gt k m (Nat.lt_succ_self j) q
    have hgt_tot : totalDeriv j (partialU (j + 1) (chainPoly k m j)) (jetOf u τ) = 0 := by
      rw [hgt0, totalDeriv_const]
    have hsplit : jetEvol (j + 1) ρ (chainPoly k m (j + 1)) u τ =
        hlhs_val + k * (u τ) ^ m * jetEvol j ρ (chainPoly k m j) u τ +
          ρ (jetOf u τ) * k * m * (u τ) ^ (m - 1) * chainPoly k m j (jetOf u τ) := by
      unfold jetEvol
      rw [sum_range_succ' (fun l ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
        partialU l (chainPoly k m (j + 1)) (jetOf u τ)) (j + 1)]
      simp_rw [partialU_chainPoly_succ_succ_of_isOpen hV j _ hcd_j hu0_V hpow0,
        partialU_chainPoly_succ_zero_of_isOpen hV j hcd_j hu0_V hpow0]
      have hsum_expand :
          ∑ l ∈ range (j + 1),
            iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
              (totalDeriv j (partialU (l + 1) (chainPoly k m j)) (jetOf u τ) +
                partialU l (chainPoly k m j) (jetOf u τ) +
                k * (jetU 0 (jetOf u τ)) ^ m * partialU (l + 1) (chainPoly k m j) (jetOf u τ)) =
          (∑ l ∈ range (j + 1),
            iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
              totalDeriv j (partialU (l + 1) (chainPoly k m j)) (jetOf u τ)) +
          (∑ l ∈ range (j + 1),
            iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
              partialU l (chainPoly k m j) (jetOf u τ)) +
          k * (u τ) ^ m *
            ∑ l ∈ range (j + 1),
              iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
                partialU (l + 1) (chainPoly k m j) (jetOf u τ) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [jetU_def, jetOf_def]
        simp only [iteratedDeriv_zero]
        ring
      rw [hsum_expand]
      have htot_shift :
          (∑ l ∈ range (j + 1),
            iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
              totalDeriv j (partialU (l + 1) (chainPoly k m j)) (jetOf u τ)) +
          iteratedDeriv 0 (fun z ↦ ρ (jetOf u z)) τ *
            totalDeriv j (partialU 0 (chainPoly k m j)) (jetOf u τ) =
          ∑ l ∈ range (j + 1),
            iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
              totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ) := by
        have h1 := sum_range_succ' (fun l ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
          totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ)) (j + 1)
        have h2 := sum_range_succ (fun l ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
          totalDeriv j (partialU l (chainPoly k m j)) (jetOf u τ)) (j + 1)
        rw [← h1, h2, hgt_tot, mul_zero, add_zero]
      have hpart_shift :
          (∑ l ∈ range (j + 1),
            iteratedDeriv (l + 1) (fun z ↦ ρ (jetOf u z)) τ *
              partialU (l + 1) (chainPoly k m j) (jetOf u τ)) +
          iteratedDeriv 0 (fun z ↦ ρ (jetOf u z)) τ *
            partialU 0 (chainPoly k m j) (jetOf u τ) =
          ∑ l ∈ range (j + 1),
            iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
              partialU l (chainPoly k m j) (jetOf u τ) := by
        have h1 := sum_range_succ' (fun l ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
          partialU l (chainPoly k m j) (jetOf u τ)) (j + 1)
        have h2 := sum_range_succ (fun l ↦ iteratedDeriv l (fun z ↦ ρ (jetOf u z)) τ *
          partialU l (chainPoly k m j) (jetOf u τ)) (j + 1)
        rw [← h1, h2, hgt0]
        simp
      have hu0_eq : jetU 0 (jetOf u τ) = u τ := by
        rw [jetU_def, jetOf_def]
        simp
      have hiter0 : iteratedDeriv 0 (fun z ↦ ρ (jetOf u z)) τ = ρ (jetOf u τ) := rfl
      rw [hiter0] at htot_shift hpart_shift
      dsimp only [hlhs_val]
      rw [sum_add_distrib, hu0_eq, hiter0]
      linear_combination
        htot_shift + (k * (u τ) ^ m) * hpart_shift
    rw [hsplit, hlhs_eq_rhs, hih τ hτ]
    dsimp only [hrhs_val]
    rw [hrho_deriv τ hτ, chainPoly_succ]
    have hu0_eq : jetU 0 (jetOf u τ) = u τ := by
      rw [jetU_def, jetOf_def]
      simp
    rw [hu0_eq]
    have hrpow : u τ * (u τ) ^ (m - 1) = (u τ) ^ m := by
      rw [mul_comm, ← Real.rpow_add_one hu_ne (m - 1), sub_add_cancel]
    field_simp [hu_ne]
    linear_combination
      (ρ (jetOf u τ) * k * m * chainPoly k m j (jetOf u τ) * u τ) * hrpow

private lemma evolProlong_chainPoly_eq_zero_of_isOpen {k m : ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hV_ne : ∀ x ∈ V, x ≠ 0)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun i ↦ if h : i ≤ d then x ⟨i, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (huV : ∀ τ ∈ s, u τ ∈ V)
    (hsol : ∀ τ ∈ s, chainPoly k m n (jetOf u τ) = 0)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U)
    (hmaps : ∀ τ ∈ s, (τ, fun i : Fin n ↦ iteratedDeriv i.1 u τ) ∈ U)
    (hA : ∀ τ ∈ s,
      restrictedTotalDeriv k m n ρ (jetOf u τ) =
        (jetU 1 (jetOf u τ) / jetU 0 (jetOf u τ) - k * m * (jetU 0 (jetOf u τ)) ^ m) *
          ρ (jetOf u τ)) :
    evolProlong n ρ (chainPoly k m n) (jetOf u t) = 0 := by
  have hrho_smooth : ContDiffOn ℝ n (fun x ↦ ρ (jetOf u x)) s := by
    let curve : ℝ → ℝ × (Fin n → ℝ) := fun x ↦ (x, fun i : Fin n ↦ iteratedDeriv i.1 u x)
    have hcurve : ContDiffOn ℝ n curve s := by
      refine contDiffOn_id.prodMk (contDiffOn_pi.2 fun i : Fin n ↦ ?_)
      have hi : i.1 < n := i.2
      have h1 := contDiffOn_iteratedDeriv_of_isOpen (by omega : i.1 ≤ 2 * n + 1) hs_open hu_smooth
      have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 1 - i.1 : ℕ) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
      exact h1.of_le hle
    have heq : (fun x ↦ ρ (jetOf u x)) = fρ ∘ curve := by
      ext x; exact hρf (jetOf u x)
    rw [heq]
    exact hfρ.comp hcurve hmaps
  have hrho_deriv : ∀ τ ∈ s,
      deriv (fun x ↦ ρ (jetOf u x)) τ =
        (deriv u τ / u τ - k * m * (u τ) ^ m) * ρ (jetOf u τ) := by
    intro τ hτ
    let f' : ℝ × (Fin (n - 1 + 1) → ℝ) → ℝ :=
      fun q ↦ fρ (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n - 1 + 1)))
    let proj : ℝ × (Fin (n - 1 + 1) → ℝ) → ℝ × (Fin n → ℝ) :=
      fun q ↦ (q.1, fun i : Fin n ↦ q.2 (⟨i.1, by omega⟩ : Fin (n - 1 + 1)))
    let U' : Set (ℝ × (Fin (n - 1 + 1) → ℝ)) := {q | proj q ∈ U}
    have hproj_cd : ContDiff ℝ ⊤ proj :=
      contDiff_fst.prodMk (contDiff_pi.2 fun i : Fin n ↦
        contDiff_pi.mp contDiff_snd (⟨i.1, by omega⟩ : Fin (n - 1 + 1)))
    have hU' : IsOpen U' := by
      dsimp only [U']
      exact hU.preimage hproj_cd.continuous
    have hf'_cd : ContDiffOn ℝ n f' U' :=
      hfρ.comp ((hproj_cd.contDiffOn (s := U')).of_le le_top) (fun _ hq ↦ hq)
    have hle1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hn)
    have hf'_diff : DifferentiableAt ℝ f'
        (τ, fun i : Fin (n - 1 + 1) ↦ iteratedDeriv i.1 u τ) :=
      ((hf'_cd.of_le hle1).contDiffAt (hU'.mem_nhds (hmaps τ hτ))).differentiableAt (by simp)
    have hd := hasDerivAt_comp_jetOf
      (fun p ↦ hρf p)
      hf'_diff
      (fun r hr ↦ by
        have hlt : ((r : ℕ) : WithTop ℕ∞) < ((2 * n + 1 : ℕ) : WithTop ℕ∞) :=
          WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
        exact differentiableAt_iteratedDeriv_of_contDiffOn hlt hs_open hu_smooth hτ)
    have hq_self : restrictJet k m n (jetOf u τ) = jetOf u τ :=
      restrictJet_eq_self_of_chainPoly_eq_zero (hsol τ hτ)
    have hA_eq : totalDeriv (n - 1) ρ (jetOf u τ) = restrictedTotalDeriv k m n ρ (jetOf u τ) := by
      rw [restrictedTotalDeriv_def, hq_self]
    rw [hd.deriv, hA_eq, hA τ hτ, jetU_def, jetU_def, jetOf_def]
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
  have hevol_eq : evolProlong n ρ (chainPoly k m n) (jetOf u t) =
      jetEvol n ρ (chainPoly k m n) u t := by
    rw [evolProlong_def]
    unfold jetEvol
    refine sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [iterate_totalDeriv_jetOf_eq hn hs_open hu_smooth hρf hU hfρ hmaps hln (by omega) t ht]
  rw [hevol_eq,
    jetEvol_chainPoly_eq hV hV_ne hcd hn hs_open hu_smooth huV hrho_smooth hrho_deriv le_rfl t ht,
    hsol t ht, mul_zero]

/-- **Evolutionary generalized symmetry invariance along solutions of `P_n = 0`** (real exponents
`m : ℝ` on `{u₀ > 0}`): if `ρ` is a `C^n` jet function of order `≤ n - 1` satisfying
`A_n(ρ) = (u_1 / u_0 - k m u_0^m) * ρ` along a `C^{2n+1}` positive solution `u` of `P_n = 0` on
an open interval `s`, then `v_ρ^{(n)}(P_n)(jetOf u t) = 0`. -/
theorem evolProlong_chainPoly_eq_zero (k m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_pos : ∀ τ ∈ s, 0 < u τ)
    (hsol : ∀ τ ∈ s, chainPoly k m n (jetOf u τ) = 0)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U)
    (hmaps : ∀ τ ∈ s, (τ, fun i : Fin n ↦ iteratedDeriv i.1 u τ) ∈ U)
    (hA : ∀ τ ∈ s,
      restrictedTotalDeriv k m n ρ (jetOf u τ) =
        (jetU 1 (jetOf u τ) / jetU 0 (jetOf u τ) - k * m * (jetU 0 (jetOf u τ)) ^ m) *
          ρ (jetOf u τ)) :
    evolProlong n ρ (chainPoly k m n) (jetOf u t) = 0 :=
  evolProlong_chainPoly_eq_zero_of_isOpen isOpen_Ioi (fun _ hx ↦ ne_of_gt hx)
    (chainPoly_contDiffOn k m) hn hs_open ht hu_smooth hu_pos hsol hρf hU hfρ hmaps hA

/-- **Evolutionary generalized symmetry invariance along solutions of `P_n = 0`** (integer
exponents `m : ℤ` on `{u₀ ≠ 0}`): if `ρ` is a `C^n` jet function of order `≤ n - 1` satisfying
`A_n(ρ) = (u_1 / u_0 - k m u_0^m) * ρ` along a `C^{2n+1}` nonvanishing solution `u` of `P_n = 0`
on an open interval `s`, then `v_ρ^{(n)}(P_n)(jetOf u t) = 0`. -/
theorem evolProlong_chainPoly_int_eq_zero (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0)
    (hsol : ∀ τ ∈ s, chainPoly k (m : ℝ) n (jetOf u τ) = 0)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U)
    (hmaps : ∀ τ ∈ s, (τ, fun i : Fin n ↦ iteratedDeriv i.1 u τ) ∈ U)
    (hA : ∀ τ ∈ s,
      restrictedTotalDeriv k (m : ℝ) n ρ (jetOf u τ) =
        (jetU 1 (jetOf u τ) / jetU 0 (jetOf u τ) -
          k * (m : ℝ) * (jetU 0 (jetOf u τ)) ^ (m : ℝ)) * ρ (jetOf u τ)) :
    evolProlong n ρ (chainPoly k (m : ℝ) n) (jetOf u t) = 0 :=
  evolProlong_chainPoly_eq_zero_of_isOpen isOpen_ne (fun _ hx ↦ hx)
    (chainPoly_int_contDiffOn k m) hn hs_open ht hu_smooth hu_ne hsol hρf hU hfρ hmaps hA

/-- **Evolutionary generalized symmetry invariance along solutions of `P_n = 0`** (natural
exponents `m : ℕ` on `{u₀ ≠ 0}`): corollary of `evolProlong_chainPoly_int_eq_zero`. -/
theorem evolProlong_chainPoly_nat_eq_zero (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0)
    (hsol : ∀ τ ∈ s, chainPoly k (m : ℝ) n (jetOf u τ) = 0)
    {ρ : JetPoint → ℝ} {fρ : ℝ × (Fin n → ℝ) → ℝ}
    (hρf : ∀ p : JetPoint, ρ p = fρ (p.1, fun i : Fin n ↦ p.2 i.1))
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hfρ : ContDiffOn ℝ n fρ U)
    (hmaps : ∀ τ ∈ s, (τ, fun i : Fin n ↦ iteratedDeriv i.1 u τ) ∈ U)
    (hA : ∀ τ ∈ s,
      restrictedTotalDeriv k (m : ℝ) n ρ (jetOf u τ) =
        (jetU 1 (jetOf u τ) / jetU 0 (jetOf u τ) -
          k * (m : ℝ) * (jetU 0 (jetOf u τ)) ^ (m : ℝ)) * ρ (jetOf u τ)) :
    evolProlong n ρ (chainPoly k (m : ℝ) n) (jetOf u t) = 0 := by
  have hsol' : ∀ τ ∈ s, chainPoly k ((m : ℤ) : ℝ) n (jetOf u τ) = 0 := by
    simpa only [Int.cast_natCast] using hsol
  have hA' : ∀ τ ∈ s,
      restrictedTotalDeriv k ((m : ℤ) : ℝ) n ρ (jetOf u τ) =
        (jetU 1 (jetOf u τ) / jetU 0 (jetOf u τ) -
          k * ((m : ℤ) : ℝ) * (jetU 0 (jetOf u τ)) ^ ((m : ℤ) : ℝ)) * ρ (jetOf u τ) := by
    simpa only [Int.cast_natCast] using hA
  simpa only [Int.cast_natCast] using
    evolProlong_chainPoly_int_eq_zero k (m : ℤ) hn hs_open ht hu_smooth hu_ne hsol'
      hρf hU hfρ hmaps hA'

end Papers.arxiv_2104_04800
