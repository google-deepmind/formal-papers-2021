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

public import Papers.arxiv_2104_04800.EvolutionaryProlongation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Symmetries of Differential Chains (Section 2)

Formalizes Section 2 (Eq. (14)–(17), Theorem 1, and Remark 1) of C. Muriel and M. C. Nucci,
*Generalized symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`):

1. **Polynomial factors $H_{n,i}$ and symmetry characteristics $\rho_{n,i}$** (Eq. (14)–(15)):
   `symPolyH k m n i` ($H_{n,i}$) and `symCharacteristic k m n i` ($\rho_{n,i}$), jet-order
   bounds, and smoothness/coordinate differentiability across real ($m \in \mathbb{R}$, $u_0 > 0$),
   integer ($m \in \mathbb{Z}$, $u_0 \neq 0$), and natural ($m \in \mathbb{N}$, global)
   exponent domains.
2. **Remark 1**:
   `partialT_symPolyH`, `partialT_symCharacteristic`, and their iterated forms
   `iterPartialT_symPolyH` and `iterPartialT_symCharacteristic`
   ($\partial_t^j \rho_{n,i} = \rho_{n,i-j}$).
3. **Eq. (17) and Theorem 1**:
   $\mathbf{A}_n(\rho_{n,i})/\rho_{n,i} = u_1/u_0 - k m u_0^m$ and evolutionary prolongation
   invariance $v_{\rho_{n,i}}^{(n)}(P_n) = 0$ along solutions of $P_n = 0$ across all three
   exponent domains, plus the explicit non-vacuity witness `theorem1_witness`.

Section 3 (ratio first integrals and functional independence, Theorem 2) lives in
`Papers.arxiv_2104_04800.FirstIntegrals`.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset

/-! ### 1. Auxiliary Polynomials `H_{n,i}` and Characteristics `ρ_{n,i}` -/

/-- Auxiliary jet function `H_{n,i} = ∑_{j=1}^i (-1)^{j+1} / (i - j)! * t^{i - j} * P_{n - j}`
appearing in Eq. (14)–(15) of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symPolyH (k m : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  ∑ j ∈ Icc 1 i,
    ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
      chainPoly k m (n - j) p

theorem symPolyH_def (k m : ℝ) (n i : ℕ) (p : JetPoint) :
    symPolyH k m n i p =
      ∑ j ∈ Icc 1 i,
        ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
          chainPoly k m (n - j) p := rfl

/-- Symmetry characteristic `ρ_{n,i} = u_0 * (P_{n-1})^{m-1} * H_{n,i}` (Eq. (15))
of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symCharacteristic (k m : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  jetU 0 p * (chainPoly k m (n - 1) p) ^ (m - 1) * symPolyH k m n i p

theorem symCharacteristic_def (k m : ℝ) (n i : ℕ) (p : JetPoint) :
    symCharacteristic k m n i p =
      jetU 0 p * (chainPoly k m (n - 1) p) ^ (m - 1) * symPolyH k m n i p := rfl

@[simp] theorem symPolyH_zero (k m : ℝ) (n : ℕ) (p : JetPoint) :
    symPolyH k m n 0 p = 0 := by
  simp [symPolyH]

theorem symPolyH_one (k m : ℝ) (n : ℕ) (p : JetPoint) :
    symPolyH k m n 1 p = chainPoly k m (n - 1) p := by
  simp [symPolyH]

theorem symCharacteristic_one (k m : ℝ) (n : ℕ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    symCharacteristic k m n 1 p = jetU 0 p * (chainPoly k m (n - 1) p) ^ m := by
  rw [symCharacteristic, symPolyH_one k m n p, mul_assoc, ← Real.rpow_add_one hPn1 (m - 1)]
  ring_nf

theorem hasJetOrder_symPolyH (k m : ℝ) (n i : ℕ) :
    HasJetOrder (n - 1) (symPolyH k m n i) := by
  intro t u v huv
  unfold symPolyH
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hP := (hasJetOrder_chainPoly k m (n - j)).mono (Nat.sub_le_sub_left hj1 n) t u v huv
  simp only [jetT_def]
  rw [hP]

theorem hasJetOrder_symCharacteristic (k m : ℝ) (n i : ℕ) :
    HasJetOrder (n - 1) (symCharacteristic k m n i) := by
  have hu0 : HasJetOrder (n - 1) (jetU 0) := hasJetOrder_jetU (Nat.zero_le _)
  have hPn1 : HasJetOrder (n - 1) (chainPoly k m (n - 1)) := hasJetOrder_chainPoly k m (n - 1)
  have hH : HasJetOrder (n - 1) (symPolyH k m n i) := hasJetOrder_symPolyH k m n i
  intro t u v huv
  unfold symCharacteristic
  rw [hu0 t u v huv, hPn1 t u v huv, hH t u v huv]

/-! ### 2. Smoothness and Coordinate Differentiability Across Exponent Domains -/

private lemma chainPoly_embed_contDiffOn {k m : ℝ} (V : Set ℝ)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (hdn : d < n) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        chainPoly k m d (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V} := by
  let U : Set (ℝ × (Fin n → ℝ)) := {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V}
  let proj : ℝ × (Fin n → ℝ) → Fin (d + 1) → ℝ := fun q a ↦ q.2 ⟨a.1, by omega⟩
  have hproj_cd : ContDiff ℝ ⊤ proj :=
    contDiff_pi.2 fun a ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
        ⟨a.1, by omega⟩).contDiff.comp contDiff_snd
  have h1 : ContDiffOn ℝ ⊤
      (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
        chainPoly k m d
          (p.1, fun r ↦ if h : r ≤ d then p.2 ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      (Set.univ ×ˢ {x : Fin (d + 1) → ℝ | x 0 ∈ V}) := by
    have h_indep :
        (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
          chainPoly k m d (p.1, fun r ↦ if h : r ≤ d then p.2 ⟨r, Nat.lt_succ_of_le h⟩ else 0)) =
        (fun x : Fin (d + 1) → ℝ ↦
          chainPoly k m d (0, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0)) ∘
          Prod.snd := by
      ext p; exact chainPoly_indep_t k m d p.1 0 _
    rw [h_indep]
    exact (hcd d 0).comp contDiffOn_snd fun _ h ↦ h.2
  have hP_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        chainPoly k m d
          (q.1, fun r ↦ if h : r ≤ d then proj q ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      U :=
    h1.comp (contDiffOn_fst.prodMk hproj_cd.contDiffOn) fun _ hq ↦ ⟨trivial, hq⟩
  refine hP_cd.congr fun q _ ↦ ?_
  refine hasJetOrder_chainPoly k m d q.1 _ _ fun r hr ↦ ?_
  simp [hr, hr.trans_lt hdn, proj]

private lemma symPolyH_contDiffOn_of_isOpen {k m : ℝ} (V : Set ℝ)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V} := by
  let U : Set (ℝ × (Fin n → ℝ)) := {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V}
  have hcd_term : ∀ j ∈ Icc 1 i,
      ContDiffOn ℝ ⊤
        (fun q : ℝ × (Fin n → ℝ) ↦
          ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (q.1) ^ (i - j) *
            chainPoly k m (n - j) (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
        U := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hcoeff : ContDiffOn ℝ ⊤
        (fun q : ℝ × (Fin n → ℝ) ↦
          ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (q.1) ^ (i - j)) U :=
      contDiffOn_const.mul ((contDiff_fst.pow (i - j)).contDiffOn)
    exact hcoeff.mul (chainPoly_embed_contDiffOn V hcd hn (by omega : n - j < n))
  refine (ContDiffOn.sum hcd_term).congr fun q _ ↦ ?_
  rw [symPolyH, jetT_def]

private lemma symPolyH_differentiableAt_coords_of_isOpen {k m : ℝ} (V : Set ℝ) (hV : IsOpen V)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) {p : JetPoint} (hu0 : jetU 0 p ∈ V) :
    DifferentiableAt ℝ (fun s ↦ symPolyH k m n i (s, p.2)) p.1 ∧
      ∀ r < n, DifferentiableAt ℝ (fun x ↦ symPolyH k m n i (p.1, Function.update p.2 r x))
        (p.2 r) := by
  let f : ℝ × (Fin n → ℝ) → ℝ :=
    fun q ↦ symPolyH k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0)
  let q₀ : ℝ × (Fin n → ℝ) := (p.1, fun a : Fin n ↦ p.2 a.1)
  have hopen : IsOpen {q : ℝ × (Fin n → ℝ) | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V} :=
    hV.preimage ((continuous_apply _).comp continuous_snd)
  have hdiff : DifferentiableAt ℝ f q₀ :=
    ((symPolyH_contDiffOn_of_isOpen V hcd hn i).contDiffAt (hopen.mem_nhds hu0)).differentiableAt
      (by simp)
  constructor
  · have hline : DifferentiableAt ℝ (fun s : ℝ ↦ (s, q₀.2)) p.1 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    convert hdiff.comp p.1 hline using 1
    ext s; exact hasJetOrder_symPolyH k m n i s _ _ fun r hr ↦ by simp [show r < n by omega, q₀]
  · intro r hrn
    let idx : Fin n := ⟨r, hrn⟩
    have hline : DifferentiableAt ℝ (fun x : ℝ ↦ (q₀.1, Function.update q₀.2 idx x)) (p.2 r) :=
      (differentiableAt_const _).prodMk (differentiableAt_pi.2 fun a ↦ by
        by_cases hai : a = idx
        · subst hai; simp
        · simp [hai, differentiableAt_const])
    have hdiff' : DifferentiableAt ℝ f (q₀.1, Function.update q₀.2 idx (p.2 r)) := by
      simpa [idx, q₀] using hdiff
    convert hdiff'.comp (p.2 r) hline using 1
    ext x
    refine hasJetOrder_symPolyH k m n i p.1 _ _ fun j hj ↦ ?_
    have hjn : j < n := by omega
    simp only [hjn, ↓reduceDIte, q₀]
    by_cases hjr : j = r
    · subst hjr; simp [idx]
    · simp [Function.update_of_ne hjr,
        Function.update_of_ne (show (⟨j, hjn⟩ : Fin n) ≠ idx from fun h ↦ hjr (congrArg Fin.val h))]

private lemma chainPoly_differentiableAt_coords_of_isOpen {k m : ℝ} (V : Set ℝ) (hV : IsOpen V)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    (q : ℕ) {p : JetPoint} (hu0 : jetU 0 p ∈ V) :
    DifferentiableAt ℝ (fun s ↦ chainPoly k m q (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ (fun x ↦ chainPoly k m q (p.1, Function.update p.2 r x))
        (p.2 r) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · have hconst : (fun s ↦ chainPoly k m q (s, p.2)) = fun _ ↦ chainPoly k m q p := by
      ext s; exact chainPoly_indep_t k m q s p.1 p.2
    rw [hconst]; exact differentiableAt_const _
  · by_cases hr : r ≤ q
    · let f : (Fin (q + 1) → ℝ) → ℝ :=
        fun x ↦ chainPoly k m q (p.1, fun a ↦ if h : a ≤ q then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
      let v₀ : Fin (q + 1) → ℝ := fun a ↦ p.2 a.1
      have hopen : IsOpen {x : Fin (q + 1) → ℝ | x 0 ∈ V} := hV.preimage (continuous_apply 0)
      have hv_diff : DifferentiableAt ℝ f v₀ :=
        ((hcd q p.1).contDiffAt (hopen.mem_nhds hu0)).differentiableAt (by simp)
      let idx : Fin (q + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      have hline : DifferentiableAt ℝ (fun x ↦ Function.update v₀ idx x) (p.2 r) :=
        differentiableAt_pi.2 fun a ↦ by
          by_cases hai : a = idx
          · subst hai; simp
          · simp [hai, differentiableAt_const]
      have hv_diff' : DifferentiableAt ℝ f (Function.update v₀ idx (p.2 r)) := by
        simpa [idx, v₀] using hv_diff
      convert hv_diff'.comp (p.2 r) hline using 1
      ext x
      refine hasJetOrder_chainPoly k m q p.1 _ _ fun a ha ↦ ?_
      simp only [ha, ↓reduceDIte, v₀]
      by_cases har : a = r
      · subst har; simp [idx]
      · simp [Function.update_of_ne har,
          Function.update_of_ne (show (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (q + 1)) ≠ idx from
            fun h ↦ har (congrArg Fin.val h))]
    · have hconst : (fun x ↦ chainPoly k m q (p.1, Function.update p.2 r x)) =
          fun _ ↦ chainPoly k m q p := by
        ext x
        exact hasJetOrder_chainPoly k m q p.1 _ _ fun a ha ↦ Function.update_of_ne (by omega) _ p.2
      rw [hconst]; exact differentiableAt_const _

/-- `H_{n,i}` depends smoothly (`C^∞`) on `(t, u_0, ..., u_{n-1})` on `{u_0 > 0}` for `1 ≤ n`
and real `m : ℝ`. -/
theorem symPolyH_contDiffOn (k m : ℝ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | 0 < q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩} :=
  symPolyH_contDiffOn_of_isOpen (Set.Ioi 0) (chainPoly_contDiffOn k m) hn i

/-- Differentiability of `symPolyH` along `t` and each `u_r` (`r < n`) on `{u_0 > 0}`. -/
lemma symPolyH_differentiableAt_coords (k m : ℝ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    DifferentiableAt ℝ (fun s ↦ symPolyH k m n i (s, p.2)) p.1 ∧
      ∀ r < n, DifferentiableAt ℝ (fun x ↦ symPolyH k m n i (p.1, Function.update p.2 r x))
        (p.2 r) :=
  symPolyH_differentiableAt_coords_of_isOpen (Set.Ioi 0) isOpen_Ioi (chainPoly_contDiffOn k m)
    hn i hu0

/-- Differentiability of `chainPoly k m q` along `t` and `u_r` on `{u_0 > 0}`. -/
lemma chainPoly_differentiableAt_coords (k m : ℝ) (q : ℕ) {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    DifferentiableAt ℝ (fun s ↦ chainPoly k m q (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ (fun x ↦ chainPoly k m q (p.1, Function.update p.2 r x))
        (p.2 r) :=
  chainPoly_differentiableAt_coords_of_isOpen (Set.Ioi 0) isOpen_Ioi (chainPoly_contDiffOn k m)
    q hu0

/-- `H_{n,i}` depends smoothly (`C^∞`) on `(t, u_0, ..., u_{n-1})` on `{u_0 ≠ 0}` for `1 ≤ n`
and integer `m : ℤ`. -/
theorem symPolyH_int_contDiffOn (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k (m : ℝ) n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ≠ 0} :=
  symPolyH_contDiffOn_of_isOpen {x : ℝ | x ≠ 0} (chainPoly_int_contDiffOn k m) hn i

/-- Differentiability of `symPolyH` along `t` and each `u_r` (`r < n`) on `{u_0 ≠ 0}` for
integer `m : ℤ`. -/
lemma symPolyH_int_differentiableAt_coords (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ symPolyH k (m : ℝ) n i (s, p.2)) p.1 ∧
      ∀ r < n, DifferentiableAt ℝ
        (fun x ↦ symPolyH k (m : ℝ) n i (p.1, Function.update p.2 r x)) (p.2 r) :=
  symPolyH_differentiableAt_coords_of_isOpen {x : ℝ | x ≠ 0} isOpen_ne
    (chainPoly_int_contDiffOn k m) hn i hu0

/-- Differentiability of `chainPoly k (m : ℝ) q` along `t` and `u_r` on `{u_0 ≠ 0}` for
integer `m : ℤ`. -/
lemma chainPoly_int_differentiableAt_coords (k : ℝ) (m : ℤ) (q : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ chainPoly k (m : ℝ) q (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ chainPoly k (m : ℝ) q (p.1, Function.update p.2 r x)) (p.2 r) :=
  chainPoly_differentiableAt_coords_of_isOpen {x : ℝ | x ≠ 0} isOpen_ne
    (chainPoly_int_contDiffOn k m) q hu0

private lemma chainPoly_nat_contDiffOn_univ (k : ℝ) (m : ℕ) (d : ℕ) (t : ℝ) :
    ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k (m : ℝ) d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ (Set.univ : Set ℝ)} := by
  have hset : {x : Fin (d + 1) → ℝ | x 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by
    ext x; simp
  rw [hset]
  exact (chainPoly_nat_contDiff k m d t).contDiffOn

/-- Global smoothness (`C^∞`) of `H_{n,i}` on all of `ℝ × (Fin n → ℝ)` for `1 ≤ n` and natural
exponents `m : ℕ`. -/
theorem symPolyH_nat_contDiff (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ContDiff ℝ ⊤
      (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k (m : ℝ) n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0)) := by
  rw [← contDiffOn_univ]
  have hset : (Set.univ : Set (ℝ × (Fin n → ℝ))) =
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ (Set.univ : Set ℝ)} := by
    ext q; simp
  rw [hset]
  exact symPolyH_contDiffOn_of_isOpen Set.univ (chainPoly_nat_contDiffOn_univ k m) hn i

/-- Global coordinate differentiability of `symPolyH` along `t` and each `u_r` (`r < n`) for
natural exponents `m : ℕ`. -/
lemma symPolyH_nat_differentiableAt_coords (k : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    (p : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ symPolyH k (m : ℝ) n i (s, p.2)) p.1 ∧
      ∀ r < n, DifferentiableAt ℝ
        (fun x ↦ symPolyH k (m : ℝ) n i (p.1, Function.update p.2 r x)) (p.2 r) :=
  symPolyH_differentiableAt_coords_of_isOpen Set.univ isOpen_univ
    (chainPoly_nat_contDiffOn_univ k m) hn i (Set.mem_univ _)

/-- Global coordinate differentiability of `chainPoly k (m : ℝ) q` along `t` and `u_r` for
natural exponents `m : ℕ`. -/
lemma chainPoly_nat_differentiableAt_coords (k : ℝ) (m : ℕ) (q : ℕ) (p : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ chainPoly k (m : ℝ) q (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ chainPoly k (m : ℝ) q (p.1, Function.update p.2 r x)) (p.2 r) :=
  chainPoly_differentiableAt_coords_of_isOpen Set.univ isOpen_univ
    (chainPoly_nat_contDiffOn_univ k m) q (Set.mem_univ _)

/-! ### 3. `∂_t` Recursion (Remark 1) and Restricted Total Derivative `A_n(ρ_{n,i})` (Eq. (17)) -/

/-- `∂_t(H_{n,i}) = H_{n,i-1}` for `1 < i` (Remark 1). -/
theorem partialT_symPolyH (k m : ℝ) (n : ℕ) {i : ℕ} (hi : 1 < i) (p : JetPoint) :
    partialT (symPolyH k m n i) p = symPolyH k m n (i - 1) p := by
  have hfun : (fun s ↦ symPolyH k m n i (s, p.2)) =
      fun s ↦ ∑ j ∈ Icc 1 i,
        (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * chainPoly k m (n - j) (p.1, p.2)) *
          s ^ (i - j) := by
    ext s
    rw [symPolyH, jetT_def]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [chainPoly_indep_t k m (n - j) s p.1 p.2]
    ring
  rw [partialT_def, hfun]
  have hj_d : ∀ j ∈ Icc 1 i,
      HasDerivAt
        (fun s ↦ (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) *
          chainPoly k m (n - j) (p.1, p.2)) * s ^ (i - j))
        ((((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) *
          chainPoly k m (n - j) (p.1, p.2)) * (((i - j : ℕ) : ℝ) * p.1 ^ (i - j - 1))) p.1 :=
    fun j _ ↦ (hasDerivAt_pow (i - j) p.1).const_mul _
  rw [(HasDerivAt.fun_sum hj_d).deriv]
  have hsplit : Icc 1 i = insert i (Icc 1 (i - 1)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [symPolyH, jetT_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ i - 1 := (mem_Icc.mp hj).2
  have hij_eq : i - j = (i - 1 - j) + 1 := by omega
  have hfac_ne : (((i - 1 - j).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstep_ne : ((i - 1 - j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hij_eq, Nat.factorial_succ, Nat.cast_mul, show i - 1 - j + 1 - 1 = i - 1 - j by omega,
    Nat.cast_add, Nat.cast_one]
  field_simp [hfac_ne, hstep_ne]

/-- Remark 1: `∂_t(ρ_{n,i}) = ρ_{n,i-1}` for `1 < i`. -/
theorem partialT_symCharacteristic (k m : ℝ) (n : ℕ) {i : ℕ} (hi : 1 < i) (p : JetPoint) :
    partialT (symCharacteristic k m n i) p = symCharacteristic k m n (i - 1) p := by
  have hfun : (fun s ↦ symCharacteristic k m n i (s, p.2)) =
      fun s ↦ (jetU 0 p * (chainPoly k m (n - 1) p) ^ (m - 1)) * symPolyH k m n i (s, p.2) := by
    ext s
    simp only [symCharacteristic, jetU_def]
    rw [chainPoly_indep_t k m (n - 1) s p.1 p.2]
  rw [partialT_def, hfun, deriv_const_mul_field]
  have hH := partialT_symPolyH k m n hi p
  rw [partialT_def] at hH
  rw [hH]
  rfl

/-- Iterated `∂_t` recursion for `H_{n,i}`: `∂_t^j(H_{n,i}) = H_{n,i-j}` for `j < i`. -/
theorem iterPartialT_symPolyH (k m : ℝ) (n : ℕ) {i j : ℕ} (hji : j < i) (p : JetPoint) :
    (Nat.iterate partialT j (symPolyH k m n i)) p = symPolyH k m n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (symPolyH k m n i) = symPolyH k m n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn, partialT_symPolyH k m n (by omega : 1 < i - j) p]
    rfl

/-- Iterated Remark 1: `∂_t^j(ρ_{n,i}) = ρ_{n,i-j}` for `j < i`.
In particular, taking `i = n` gives `∂_t^j(ρ_{n,n}) = ρ_{n,n-j}` for `j < n`. -/
theorem iterPartialT_symCharacteristic (k m : ℝ) (n : ℕ) {i j : ℕ} (hji : j < i) (p : JetPoint) :
    (Nat.iterate partialT j (symCharacteristic k m n i)) p = symCharacteristic k m n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (symCharacteristic k m n i) =
      symCharacteristic k m n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn,
      partialT_symCharacteristic k m n (by omega : 1 < i - j) p]
    rfl

private lemma totalDeriv_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → JetPoint → ℝ)
    {q : JetPoint}
    (hft : ∀ j ∈ s, DifferentiableAt ℝ (fun t ↦ f j (t, q.2)) q.1)
    (hfu : ∀ j ∈ s, ∀ k ≤ r,
      DifferentiableAt ℝ (fun x ↦ f j (q.1, Function.update q.2 k x)) (q.2 k)) :
    totalDeriv r (fun p ↦ ∑ j ∈ s, f j p) q = ∑ j ∈ s, totalDeriv r (f j) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalDeriv_const]
  | insert a s' ha ih =>
    have heq : (fun p ↦ ∑ j ∈ insert a s', f j p) = fun p ↦ f a p + ∑ j ∈ s', f j p := by
      ext p; exact sum_insert ha
    have hft_s : DifferentiableAt ℝ (fun t ↦ ∑ j ∈ s', f j (t, q.2)) q.1 :=
      DifferentiableAt.fun_sum fun j hj ↦ hft j (mem_insert_of_mem hj)
    have hfu_s : ∀ k ≤ r,
        DifferentiableAt ℝ (fun x ↦ ∑ j ∈ s', f j (q.1, Function.update q.2 k x)) (q.2 k) :=
      fun k hk ↦ DifferentiableAt.fun_sum fun j hj ↦ hfu j (mem_insert_of_mem hj) k hk
    rw [heq, totalDeriv_add r (hft a (mem_insert_self a s')) hft_s
      (hfu a (mem_insert_self a s')) hfu_s,
      ih (fun j hj ↦ hft j (mem_insert_of_mem hj))
        (fun j hj ↦ hfu j (mem_insert_of_mem hj)),
      sum_insert ha]

private lemma restrictedTotalDeriv_symPolyH_aux (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint}
    (hdiff : ∀ d,
      DifferentiableAt ℝ (fun s ↦ chainPoly k m d (s, (restrictJet k m n p).2))
        (restrictJet k m n p).1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ chainPoly k m d ((restrictJet k m n p).1,
          Function.update (restrictJet k m n p).2 r x)) ((restrictJet k m n p).2 r))
    (hpred : restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p) :
    restrictedTotalDeriv k m n (symPolyH k m n i) p =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p := by
  have hn : 1 ≤ n := hi1.trans hin
  let q := restrictJet k m n p
  have hq_agree : ∀ j ≤ n - 1, q.2 j = p.2 j := fun j hj ↦
    Function.update_of_ne (by omega) _ p.2
  have htq : jetT q = jetT p := rfl
  rw [restrictedTotalDeriv_def]
  change totalDeriv (n - 1)
    (fun r ↦ ∑ j ∈ Icc 1 i, (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT r) ^ (i - j)) *
      chainPoly k m (n - j) r) q = _
  rw [totalDeriv_sum (Icc 1 i) (n - 1) _
    (fun j _ ↦ (((hasDerivAt_pow (i - j) q.1).differentiableAt).const_mul _).mul
      (hdiff (n - j)).1)
    (fun j _ r _ ↦ by simpa [jetT_mk] using ((hdiff (n - j)).2 r).const_mul _)]
  have hterm_eval : ∀ j ∈ Icc 1 i,
      totalDeriv (n - 1)
        (fun r ↦ (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT r) ^ (i - j)) *
          chainPoly k m (n - j) r) q =
      (if j < i then
        ((-1 : ℝ) ^ (j + 1) / ((i - 1 - j).factorial : ℝ)) * (jetT q) ^ (i - 1 - j) *
          chainPoly k m (n - j) q
       else 0) +
      (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT q) ^ (i - j)) *
        restrictedTotalDeriv k m n (chainPoly k m (n - j)) p := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hji : j ≤ i := (mem_Icc.mp hj).2
    let c := (-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)
    have hFt : DifferentiableAt ℝ (fun s ↦ c * (jetT (s, q.2)) ^ (i - j)) q.1 :=
      ((hasDerivAt_pow (i - j) q.1).differentiableAt).const_mul c
    have hFu : ∀ r ≤ n - 1,
        DifferentiableAt ℝ (fun x ↦ c * (jetT (q.1, Function.update q.2 r x)) ^ (i - j)) (q.2 r) :=
      fun _ _ ↦ differentiableAt_const (c * q.1 ^ (i - j))
    rw [totalDeriv_mul (n - 1) hFt (hdiff (n - j)).1 hFu (fun r _ ↦ (hdiff (n - j)).2 r)]
    have hF_tot : totalDeriv (n - 1) (fun r ↦ c * (jetT r) ^ (i - j)) q =
        if j < i then
          ((-1 : ℝ) ^ (j + 1) / ((i - 1 - j).factorial : ℝ)) * (jetT q) ^ (i - 1 - j)
        else 0 := by
      simp only [totalDeriv_def, partialT_def, partialU_def, jetT_def, deriv_const, mul_zero,
        sum_const_zero, add_zero]
      by_cases hjlt : j < i
      · simp only [hjlt, ↓reduceIte]
        have hij_eq : i - j = (i - 1 - j) + 1 := by omega
        rw [deriv_const_mul_field,
          show deriv (fun s : ℝ ↦ s ^ (i - j)) q.1 = ((i - j : ℕ) : ℝ) * q.1 ^ (i - 1 - j) by
            rw [hij_eq]; simp [Nat.cast_add]]
        dsimp only [c]
        rw [hij_eq, Nat.factorial_succ, Nat.cast_mul]
        have hfac_ne : (((i - 1 - j).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hstep_ne : ((i - 1 - j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hfac_ne, hstep_ne]
      · simp [hjlt, show i - j = 0 by omega]
    rw [hF_tot, show totalDeriv (n - 1) (chainPoly k m (n - j)) q =
      restrictedTotalDeriv k m n (chainPoly k m (n - j)) p from rfl]
    split_ifs <;> ring
  rw [sum_congr rfl hterm_eval, sum_add_distrib]
  have hsplit1 : Icc 1 i = insert 1 (Icc 2 i) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have h1_not_mem : (1 : ℕ) ∉ Icc 2 i := by simp
  have hfirst_sum :
      ∑ j ∈ Icc 1 i,
        (if j < i then
          ((-1 : ℝ) ^ (j + 1) / ((i - 1 - j).factorial : ℝ)) * (jetT q) ^ (i - 1 - j) *
            chainPoly k m (n - j) q
         else 0) =
      ∑ j ∈ Icc 1 (i - 1),
        ((-1 : ℝ) ^ (j + 1) / ((i - 1 - j).factorial : ℝ)) * (jetT p) ^ (i - 1 - j) *
          chainPoly k m (n - j) p := by
    rw [← sum_subset (Icc_subset_Icc_right (Nat.sub_le i 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < i := by have := (mem_Icc.mp hj).2; omega
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hPq : chainPoly k m (n - j) q = chainPoly k m (n - j) p :=
        hasJetOrder_chainPoly k m (n - j) p.1 _ _ fun r hr ↦ hq_agree r (by omega)
      simp only [hjlt, ↓reduceIte, htq, hPq]
    · intro j hj hj_not
      simp [show ¬ j < i by simp only [mem_Icc] at hj hj_not; omega]
  rw [hfirst_sum, hsplit1, sum_insert h1_not_mem]
  have h1_term :
      ((-1 : ℝ) ^ (1 + 1) / ((i - 1).factorial : ℝ)) * (jetT q) ^ (i - 1) *
        restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m *
        (((-1 : ℝ) ^ (1 + 1) / ((i - 1).factorial : ℝ)) * (jetT p) ^ (i - 1) *
          chainPoly k m (n - 1) p) := by
    rw [hpred, htq]; ring
  have hrest_sum :
      ∑ j ∈ Icc 2 i,
        ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT q) ^ (i - j) *
          restrictedTotalDeriv k m n (chainPoly k m (n - j)) p =
      ∑ j ∈ Icc 2 i,
        (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
            chainPoly k m (n - j + 1) p +
          (-k * (jetU 0 p) ^ m) *
            (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
              chainPoly k m (n - j) p)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hjn : j ≤ n := (mem_Icc.mp hj).2.trans hin
    let l := n - j + 1
    have hrec := restrictedTotalDeriv_chainPoly_lt k m (by omega : 1 ≤ l) (by omega : l ≤ n - 1) p
    rw [show l - 1 = n - j by omega] at hrec
    rw [hrec, htq]; dsimp only [l]; ring
  rw [h1_term, hrest_sum, sum_add_distrib]
  have hcancel :
      ∑ j ∈ Icc 2 i,
        ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
          chainPoly k m (n - j + 1) p =
      -(∑ r ∈ Icc 1 (i - 1),
        ((-1 : ℝ) ^ (r + 1) / ((i - 1 - r).factorial : ℝ)) * (jetT p) ^ (i - 1 - r) *
          chainPoly k m (n - r) p) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [mem_Icc] at hj₁ hj₂; omega)
      (fun r hr ↦ ⟨r + 1, by simp only [mem_Icc] at hr ⊢; omega, by omega⟩)
      fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hji : j ≤ i := (mem_Icc.mp hj).2
    have h_exp : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ ((j - 1) + 1)) := by
      rw [show j + 1 = ((j - 1) + 1) + 1 by omega, pow_succ]; ring
    rw [h_exp, show i - 1 - (j - 1) = i - j by omega, show n - (j - 1) = n - j + 1 by omega]
    ring
  rw [hcancel]
  have hrecombine :
      -k * (jetU 0 p) ^ m *
          (((-1 : ℝ) ^ (1 + 1) / ((i - 1).factorial : ℝ)) * (jetT p) ^ (i - 1) *
            chainPoly k m (n - 1) p) +
        ∑ j ∈ Icc 2 i,
          -k * (jetU 0 p) ^ m *
            (((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
              chainPoly k m (n - j) p) =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p := by
    rw [← mul_sum, ← mul_add]; congr 1; unfold symPolyH; rw [hsplit1, sum_insert h1_not_mem]
  linarith [hrecombine]

/-- Key restricted-derivative identity for `H_{n,i}`: `A_n(H_{n,i}) = -k * u_0^m * H_{n,i}` for
`1 ≤ i ≤ n` and `0 < u_0`. -/
theorem restrictedTotalDeriv_symPolyH (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    restrictedTotalDeriv k m n (symPolyH k m n i) p =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p := by
  have hq0 : 0 < jetU 0 (restrictJet k m n p) := by
    simp only [restrictJet_def, jetU_mk, Function.update_of_ne (by omega : (0 : ℕ) ≠ n)]
    exact hu0
  exact restrictedTotalDeriv_symPolyH_aux k m hi1 hin
    (fun d ↦ chainPoly_differentiableAt_coords k m d hq0)
    (restrictedTotalDeriv_chainPoly_pred k m (hi1.trans hin) hu0)

/-- Restricted-derivative identity for `H_{n,i}` with integer `m : ℤ` on `{u_0 ≠ 0}`. -/
theorem restrictedTotalDeriv_symPolyH_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (symPolyH k (m : ℝ) n i) p =
      -k * (jetU 0 p) ^ (m : ℝ) * symPolyH k (m : ℝ) n i p := by
  have hq0 : jetU 0 (restrictJet k (m : ℝ) n p) ≠ 0 := by
    simp only [restrictJet_def, jetU_mk, Function.update_of_ne (by omega : (0 : ℕ) ≠ n)]
    exact hu0
  exact restrictedTotalDeriv_symPolyH_aux k (m : ℝ) hi1 hin
    (fun d ↦ chainPoly_int_differentiableAt_coords k m d hq0)
    (restrictedTotalDeriv_chainPoly_int_pred k m (hi1.trans hin) hu0)

/-- Global restricted-derivative identity for `H_{n,i}` with natural `m : ℕ` (valid at every
jet point `p`, including `u_0 = 0`). -/
theorem restrictedTotalDeriv_symPolyH_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (p : JetPoint) :
    restrictedTotalDeriv k (m : ℝ) n (symPolyH k (m : ℝ) n i) p =
      -k * (jetU 0 p) ^ (m : ℝ) * symPolyH k (m : ℝ) n i p :=
  restrictedTotalDeriv_symPolyH_aux k (m : ℝ) hi1 hin
    (fun d ↦ chainPoly_nat_differentiableAt_coords k m d _)
    (restrictedTotalDeriv_chainPoly_nat_pred k m (hi1.trans hin) p)

private lemma restrictedTotalDeriv_symCharacteristic_aux (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0_ne : jetU 0 p ≠ 0)
    (hPn1 : chainPoly k m (n - 1) p ≠ 0) (hPn : chainPoly k m n p = 0)
    (hPn1_diff : DifferentiableAt ℝ (fun s ↦ chainPoly k m (n - 1) (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ chainPoly k m (n - 1) (p.1, Function.update p.2 r x)) (p.2 r))
    (hH_diff : DifferentiableAt ℝ (fun s ↦ symPolyH k m n i (s, p.2)) p.1 ∧
      ∀ r < n, DifferentiableAt ℝ
        (fun x ↦ symPolyH k m n i (p.1, Function.update p.2 r x)) (p.2 r))
    (hpred : restrictedTotalDeriv k m n (chainPoly k m (n - 1)) p =
      -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p)
    (hH_tot : restrictedTotalDeriv k m n (symPolyH k m n i) p =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p) :
    restrictedTotalDeriv k m n (symCharacteristic k m n i) p =
      (jetU 1 p / jetU 0 p - k * m * (jetU 0 p) ^ m) * symCharacteristic k m n i p := by
  let q := restrictJet k m n p
  have hq_eq_p : q = p := restrictJet_eq_self_of_chainPoly_eq_zero hPn
  rw [← hq_eq_p] at hPn1_diff hH_diff
  have hPn1q : chainPoly k m (n - 1) q = chainPoly k m (n - 1) p := by rw [hq_eq_p]
  have hPow_diff :
      DifferentiableAt ℝ (fun s ↦ (chainPoly k m (n - 1) (s, q.2)) ^ (m - 1)) q.1 ∧
      ∀ r ≤ n - 1,
        DifferentiableAt ℝ
          (fun x ↦ (chainPoly k m (n - 1) (q.1, Function.update q.2 r x)) ^ (m - 1)) (q.2 r) :=
    ⟨hPn1_diff.1.rpow_const (Or.inl (hPn1q.symm ▸ hPn1)), fun r _ ↦
      (hPn1_diff.2 r).rpow_const (Or.inl (by simpa [Function.update_eq_self, hPn1q] using hPn1))⟩
  have hu0_diff : DifferentiableAt ℝ (fun s ↦ jetU 0 (s, q.2)) q.1 ∧
      ∀ r ≤ n - 1, DifferentiableAt ℝ (fun x ↦ jetU 0 (q.1, Function.update q.2 r x)) (q.2 r) := by
    refine ⟨differentiableAt_const _, fun r _ ↦ ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; simp [jetU_def]
    · simp [jetU_def, Function.update_of_ne (Ne.symm hr0), differentiableAt_const]
  have hpre_diff :
      DifferentiableAt ℝ
        (fun s ↦ jetU 0 (s, q.2) * (chainPoly k m (n - 1) (s, q.2)) ^ (m - 1)) q.1 ∧
      ∀ r ≤ n - 1,
        DifferentiableAt ℝ
          (fun x ↦ jetU 0 (q.1, Function.update q.2 r x) *
            (chainPoly k m (n - 1) (q.1, Function.update q.2 r x)) ^ (m - 1)) (q.2 r) :=
    ⟨hu0_diff.1.mul hPow_diff.1, fun r hr ↦ (hu0_diff.2 r hr).mul (hPow_diff.2 r hr)⟩
  rw [restrictedTotalDeriv_def, symCharacteristic]
  change totalDeriv (n - 1)
    (fun r ↦ (jetU 0 r * (chainPoly k m (n - 1) r) ^ (m - 1)) * symPolyH k m n i r) q = _
  rw [totalDeriv_mul (n - 1) hpre_diff.1 hH_diff.1 hpre_diff.2 (fun r hr ↦ hH_diff.2 r (by omega)),
    totalDeriv_mul (n - 1) hu0_diff.1 hPow_diff.1 hu0_diff.2 hPow_diff.2]
  have htot_pow :
      totalDeriv (n - 1) (fun r ↦ (chainPoly k m (n - 1) r) ^ (m - 1)) q =
        -k * (m - 1) * (jetU 0 p) ^ m * (chainPoly k m (n - 1) p) ^ (m - 1) := by
    have hne : chainPoly k m (n - 1) q ≠ 0 := by rwa [hPn1q]
    simp only [totalDeriv_def, partialT_def, partialU_def]
    rw [(HasDerivAt.rpow_const (p := m - 1) hPn1_diff.1.hasDerivAt (Or.inl hne)).deriv]
    have hpu : ∀ r ∈ range (n - 1 + 1),
        q.2 (r + 1) *
          deriv (fun x ↦ (chainPoly k m (n - 1) (q.1, Function.update q.2 r x)) ^ (m - 1)) (q.2 r) =
        (m - 1) * (chainPoly k m (n - 1) q) ^ (m - 1 - 1) *
          (q.2 (r + 1) *
            deriv (fun x ↦ chainPoly k m (n - 1) (q.1, Function.update q.2 r x)) (q.2 r)) := by
      intro r _
      have h0 : chainPoly k m (n - 1) (q.1, Function.update q.2 r (q.2 r)) ≠ 0 := by
        simpa [Function.update_eq_self] using hne
      have h := (HasDerivAt.rpow_const (p := m - 1) (hPn1_diff.2 r).hasDerivAt (Or.inl h0)).deriv
      simp only [Function.update_eq_self] at h
      rw [h]; ring
    have hpt_eq :
        deriv (fun s ↦ chainPoly k m (n - 1) (s, q.2)) q.1 * (m - 1) *
            chainPoly k m (n - 1) (q.1, q.2) ^ (m - 1 - 1) =
          (m - 1) * chainPoly k m (n - 1) q ^ (m - 1 - 1) *
            deriv (fun s ↦ chainPoly k m (n - 1) (s, q.2)) q.1 := by
      change deriv (fun s ↦ chainPoly k m (n - 1) (s, q.2)) q.1 * (m - 1) *
          chainPoly k m (n - 1) q ^ (m - 1 - 1) = _
      ring
    rw [sum_congr rfl hpu, hpt_eq, ← mul_sum, ← mul_add]
    have hAn_Pn1 :
        deriv (fun s ↦ chainPoly k m (n - 1) (s, q.2)) q.1 +
          ∑ r ∈ range (n - 1 + 1),
            q.2 (r + 1) *
              deriv (fun x ↦ chainPoly k m (n - 1) (q.1, Function.update q.2 r x)) (q.2 r) =
        -k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p := hpred
    rw [hAn_Pn1, hPn1q]
    have hrpow_id : (chainPoly k m (n - 1) p) ^ (m - 1 - 1) * chainPoly k m (n - 1) p =
        (chainPoly k m (n - 1) p) ^ (m - 1) := by
      have h := (Real.rpow_add_one hPn1 (m - 1 - 1)).symm
      ring_nf at h ⊢; exact h
    calc
      (m - 1) * (chainPoly k m (n - 1) p) ^ (m - 1 - 1) *
          (-k * (jetU 0 p) ^ m * chainPoly k m (n - 1) p)
        = -k * (m - 1) * (jetU 0 p) ^ m *
            ((chainPoly k m (n - 1) p) ^ (m - 1 - 1) * chainPoly k m (n - 1) p) := by ring
      _ = -k * (m - 1) * (jetU 0 p) ^ m * (chainPoly k m (n - 1) p) ^ (m - 1) := by
            rw [hrpow_id]
  have htot_H : totalDeriv (n - 1) (symPolyH k m n i) q =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p := hH_tot
  rw [totalDeriv_jetU (Nat.zero_le _) q, htot_pow, htot_H, hq_eq_p]
  field_simp [hu0_ne]
  ring

/-- **Eq. (17) and Theorem 1**:
For all `k, m ∈ ℝ`, `1 ≤ i ≤ n`, `0 < u_0`, and `P_{n-1}(p) ≠ 0`, on `{P_n = 0}` the
characteristic `ρ_{n,i}` satisfies
`A_n(ρ_{n,i})(p) = (u_1 / u_0 - k * m * u_0^m) * ρ_{n,i}(p)`. -/
theorem restrictedTotalDeriv_symCharacteristic (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hPn : chainPoly k m n p = 0) :
    restrictedTotalDeriv k m n (symCharacteristic k m n i) p =
      (jetU 1 p / jetU 0 p - k * m * (jetU 0 p) ^ m) * symCharacteristic k m n i p :=
  restrictedTotalDeriv_symCharacteristic_aux k m hi1 hin (ne_of_gt hu0) hPn1 hPn
    (chainPoly_differentiableAt_coords k m (n - 1) hu0)
    (symPolyH_differentiableAt_coords k m (hi1.trans hin) i hu0)
    (restrictedTotalDeriv_chainPoly_pred k m (hi1.trans hin) hu0)
    (restrictedTotalDeriv_symPolyH k m hi1 hin hu0)

/-- **Eq. (17)** for integer exponents `m : ℤ` on `{u_0 ≠ 0, P_{n-1} ≠ 0,
P_n = 0}`. -/
theorem restrictedTotalDeriv_symCharacteristic_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hPn : chainPoly k (m : ℝ) n p = 0) :
    restrictedTotalDeriv k (m : ℝ) n (symCharacteristic k (m : ℝ) n i) p =
      (jetU 1 p / jetU 0 p - k * (m : ℝ) * (jetU 0 p) ^ (m : ℝ)) *
        symCharacteristic k (m : ℝ) n i p :=
  restrictedTotalDeriv_symCharacteristic_aux k (m : ℝ) hi1 hin hu0 hPn1 hPn
    (chainPoly_int_differentiableAt_coords k m (n - 1) hu0)
    (symPolyH_int_differentiableAt_coords k m (hi1.trans hin) i hu0)
    (restrictedTotalDeriv_chainPoly_int_pred k m (hi1.trans hin) hu0)
    (restrictedTotalDeriv_symPolyH_int k m hi1 hin hu0)

/-- **Eq. (17)** for natural exponents `m : ℕ` on `{u_0 ≠ 0, P_{n-1} ≠ 0,
P_n = 0}`. -/
theorem restrictedTotalDeriv_symCharacteristic_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hPn : chainPoly k (m : ℝ) n p = 0) :
    restrictedTotalDeriv k (m : ℝ) n (symCharacteristic k (m : ℝ) n i) p =
      (jetU 1 p / jetU 0 p - k * (m : ℝ) * (jetU 0 p) ^ (m : ℝ)) *
        symCharacteristic k (m : ℝ) n i p :=
  restrictedTotalDeriv_symCharacteristic_aux k (m : ℝ) hi1 hin hu0 hPn1 hPn
    (chainPoly_nat_differentiableAt_coords k m (n - 1) p)
    (symPolyH_nat_differentiableAt_coords k m (hi1.trans hin) i p)
    (restrictedTotalDeriv_chainPoly_nat_pred k m (hi1.trans hin) p)
    (restrictedTotalDeriv_symPolyH_nat k m hi1 hin p)

/-- **Eq. (17)**:
`A_n(ρ_{n,i}) / ρ_{n,i} = u_1 / u_0 - k * m * u_0^m` for all `k, m ∈ ℝ` on `{P_n = 0, u_0 > 0,
P_{n-1} > 0, H_{n,i} ≠ 0}`. -/
theorem restrictedTotalDeriv_symCharacteristic_div (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : 0 < chainPoly k m (n - 1) p)
    (hPn : chainPoly k m n p = 0) (hHi : symPolyH k m n i p ≠ 0) :
    restrictedTotalDeriv k m n (symCharacteristic k m n i) p / symCharacteristic k m n i p =
      jetU 1 p / jetU 0 p - k * m * (jetU 0 p) ^ m := by
  have hrho_ne : symCharacteristic k m n i p ≠ 0 := by
    unfold symCharacteristic
    exact mul_ne_zero
      (mul_ne_zero (ne_of_gt hu0) (ne_of_gt (Real.rpow_pos_of_pos hPn1 (m - 1)))) hHi
  rw [restrictedTotalDeriv_symCharacteristic k m hi1 hin hu0 (ne_of_gt hPn1) hPn,
    mul_div_cancel_right₀ _ hrho_ne]

/-- **Eq. (17)** for integer `m : ℤ` on `{P_n = 0, u_0 ≠ 0, P_{n-1} ≠ 0,
H_{n,i} ≠ 0}`. -/
theorem restrictedTotalDeriv_symCharacteristic_div_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hPn : chainPoly k (m : ℝ) n p = 0) (hHi : symPolyH k (m : ℝ) n i p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (symCharacteristic k (m : ℝ) n i) p /
        symCharacteristic k (m : ℝ) n i p =
      jetU 1 p / jetU 0 p - k * (m : ℝ) * (jetU 0 p) ^ (m : ℝ) := by
  have hpow_ne : (chainPoly k (m : ℝ) (n - 1) p) ^ ((m : ℝ) - 1) ≠ 0 := by
    rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact zpow_ne_zero _ hPn1
  have hrho_ne : symCharacteristic k (m : ℝ) n i p ≠ 0 := by
    unfold symCharacteristic
    exact mul_ne_zero (mul_ne_zero hu0 hpow_ne) hHi
  rw [restrictedTotalDeriv_symCharacteristic_int k m hi1 hin hu0 hPn1 hPn,
    mul_div_cancel_right₀ _ hrho_ne]

/-- **Eq. (17)** for natural `m : ℕ` on `{P_n = 0, u_0 ≠ 0, P_{n-1} ≠ 0,
H_{n,i} ≠ 0}`. -/
theorem restrictedTotalDeriv_symCharacteristic_div_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hPn : chainPoly k (m : ℝ) n p = 0) (hHi : symPolyH k (m : ℝ) n i p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (symCharacteristic k (m : ℝ) n i) p /
        symCharacteristic k (m : ℝ) n i p =
      jetU 1 p / jetU 0 p - k * (m : ℝ) * (jetU 0 p) ^ (m : ℝ) := by
  simpa only [Int.cast_natCast] using
    restrictedTotalDeriv_symCharacteristic_div_int k (m : ℤ) hi1 hin hu0 hPn1 hPn hHi

private lemma symCharacteristic_evol_data_of_isOpen {k m : ℝ} (V : Set ℝ) (hV : IsOpen V)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n i : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} {u : ℝ → ℝ} (huV : ∀ τ ∈ s, u τ ∈ V)
    (hPn1 : ∀ τ ∈ s, chainPoly k m (n - 1) (jetOf u τ) ≠ 0) :
    ∃ U : Set (ℝ × (Fin n → ℝ)),
      IsOpen U ∧
      ContDiffOn ℝ n
        (fun q : ℝ × (Fin n → ℝ) ↦
          symCharacteristic k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0)) U ∧
      (∀ τ ∈ s, (τ, fun r : Fin n ↦ iteratedDeriv r.1 u τ) ∈ U) := by
  let idx0 : Fin n := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let embed : ℝ × (Fin n → ℝ) → JetPoint :=
    fun q ↦ (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0)
  let U₀ : Set (ℝ × (Fin n → ℝ)) := {q | q.2 idx0 ∈ V}
  let gPn1 : ℝ × (Fin n → ℝ) → ℝ := fun q ↦ chainPoly k m (n - 1) (embed q)
  let U : Set (ℝ × (Fin n → ℝ)) := {q | q.2 idx0 ∈ V ∧ gPn1 q ≠ 0}
  have hU₀_open : IsOpen U₀ := hV.preimage ((continuous_apply idx0).comp continuous_snd)
  have hgPn1_cd : ContDiffOn ℝ ⊤ gPn1 U₀ :=
    chainPoly_embed_contDiffOn V hcd hn (by omega : n - 1 < n)
  have hU_open : IsOpen U := hgPn1_cd.continuousOn.isOpen_inter_preimage hU₀_open isOpen_ne
  have hU_sub : U ⊆ U₀ := fun _ hq ↦ hq.1
  have hfρ_cd : ContDiffOn ℝ n (fun q ↦ symCharacteristic k m n i (embed q)) U := by
    have hu0_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ q.2 idx0) U :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
        idx0).contDiff.comp contDiff_snd).contDiffOn
    have hpow_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ (gPn1 q) ^ (m - 1)) U :=
      (hgPn1_cd.mono hU_sub).rpow_const_of_ne fun _ hq ↦ hq.2
    have hH_cd := (symPolyH_contDiffOn_of_isOpen V hcd hn i).mono hU_sub
    refine (((hu0_cd.mul hpow_cd).mul hH_cd).of_le le_top).congr fun q _ ↦ ?_
    simp [symCharacteristic, embed, gPn1, jetU_def, idx0, show 0 < n by omega]
  refine ⟨U, hU_open, hfρ_cd, fun τ hτ ↦ ⟨by simpa [idx0] using huV τ hτ, ?_⟩⟩
  have hPn1_eq : chainPoly k m (n - 1) (embed (τ, fun r : Fin n ↦ iteratedDeriv r.1 u τ)) =
      chainPoly k m (n - 1) (jetOf u τ) :=
    hasJetOrder_chainPoly k m (n - 1) τ _ _ fun r hr ↦ by simp [show r < n by omega]
  dsimp only [gPn1]; rw [hPn1_eq]; exact hPn1 τ hτ

/-- **Theorem 1 — Evolutionary generalized symmetry invariance** (real
exponents `m : ℝ` on `{u_0 > 0}`): for `1 ≤ i ≤ n`, `v_{ρ_{n,i}}^{(n)}(P_n)(jetOf u t) = 0`
along any `C^{2n+1}` positive solution `u` of `P_n = 0` on an open set `s` with `P_{n-1} ≠ 0`. -/
theorem theorem1_generalized_symmetry (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_pos : ∀ τ ∈ s, 0 < u τ)
    (hPn1 : ∀ τ ∈ s, chainPoly k m (n - 1) (jetOf u τ) ≠ 0)
    (hsol : ∀ τ ∈ s, chainPoly k m n (jetOf u τ) = 0) :
    evolProlong n (symCharacteristic k m n i) (chainPoly k m n) (jetOf u t) = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  obtain ⟨U, hU_open, hfρ_cd, hmaps⟩ := symCharacteristic_evol_data_of_isOpen (Set.Ioi 0) isOpen_Ioi
    (chainPoly_contDiffOn k m) (i := i) hn hu_pos hPn1
  refine evolProlong_chainPoly_eq_zero k m hn hs_open ht hu_smooth hu_pos hsol
    (fun p ↦ hasJetOrder_symCharacteristic k m n i p.1 _ _ fun r hr ↦ by simp [show r < n by omega])
    hU_open hfρ_cd hmaps fun τ hτ ↦ ?_
  have hu0_τ : 0 < jetU 0 (jetOf u τ) := by rw [jetU_def, jetOf_def]; simpa using hu_pos τ hτ
  exact restrictedTotalDeriv_symCharacteristic k m hi1 hin hu0_τ (hPn1 τ hτ) (hsol τ hτ)

/-- **Theorem 1** for integer exponents `m : ℤ` along any `C^{2n+1}`
nonvanishing solution `u` of `P_n = 0` on an open set `s` with `P_{n-1} ≠ 0`. -/
theorem theorem1_generalized_symmetry_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0)
    (hPn1 : ∀ τ ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf u τ) ≠ 0)
    (hsol : ∀ τ ∈ s, chainPoly k (m : ℝ) n (jetOf u τ) = 0) :
    evolProlong n (symCharacteristic k (m : ℝ) n i) (chainPoly k (m : ℝ) n) (jetOf u t) = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  obtain ⟨U, hU_open, hfρ_cd, hmaps⟩ := symCharacteristic_evol_data_of_isOpen {x : ℝ | x ≠ 0}
    isOpen_ne (chainPoly_int_contDiffOn k m) (i := i) hn hu_ne hPn1
  refine evolProlong_chainPoly_int_eq_zero k m hn hs_open ht hu_smooth hu_ne hsol
    (fun p ↦ hasJetOrder_symCharacteristic k (m : ℝ) n i p.1 _ _ fun r hr ↦ by
      simp [show r < n by omega])
    hU_open hfρ_cd hmaps fun τ hτ ↦ ?_
  have hu0_τ : jetU 0 (jetOf u τ) ≠ 0 := by rw [jetU_def, jetOf_def]; simpa using hu_ne τ hτ
  exact restrictedTotalDeriv_symCharacteristic_int k m hi1 hin hu0_τ (hPn1 τ hτ) (hsol τ hτ)

/-- **Theorem 1** for natural exponents `m : ℕ` along any `C^{2n+1}`
nonvanishing solution `u` of `P_n = 0` on an open set `s` with `P_{n-1} ≠ 0`. -/
theorem theorem1_generalized_symmetry_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0)
    (hPn1 : ∀ τ ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf u τ) ≠ 0)
    (hsol : ∀ τ ∈ s, chainPoly k (m : ℝ) n (jetOf u τ) = 0) :
    evolProlong n (symCharacteristic k (m : ℝ) n i) (chainPoly k (m : ℝ) n) (jetOf u t) = 0 := by
  simpa only [Int.cast_natCast] using
    theorem1_generalized_symmetry_int k (m : ℤ) hi1 hin hs_open ht hu_smooth hu_ne hPn1 hsol

/-! ### 4. Theorem 1 Non-Vacuity Witness -/

private lemma chainPoly_riccati12_eq (q : JetPoint) :
    chainPoly 1 1 1 q = jetU 1 q + (jetU 0 q) ^ 2 ∧
      chainPoly 1 1 2 q = jetU 2 q + 3 * jetU 0 q * jetU 1 q + (jetU 0 q) ^ 3 := by
  have h1 : ∀ z : JetPoint, chainPoly 1 1 1 z = jetU 1 z + (jetU 0 z) ^ 2 := by
    intro z
    rw [chainPoly_succ, chainPoly_zero, totalDeriv_jetU le_rfl, Real.rpow_one, one_mul]
    ring
  refine ⟨h1 q, ?_⟩
  rw [chainPoly_succ, Real.rpow_one, one_mul, totalDeriv_def, partialT_def]
  simp_rw [partialU_def]
  have hpt : (fun s ↦ chainPoly 1 1 1 (s, q.2)) = fun _ ↦ chainPoly 1 1 1 q := by
    ext s; exact chainPoly_indep_t 1 1 1 s q.1 q.2
  rw [hpt, deriv_const, zero_add, sum_range_succ, sum_range_one]
  have hp0 : deriv (fun x ↦ chainPoly 1 1 1 (q.1, Function.update q.2 0 x)) (q.2 0) =
      2 * jetU 0 q := by
    have hfun : (fun x ↦ chainPoly 1 1 1 (q.1, Function.update q.2 0 x)) =
        fun x ↦ q.2 1 + x ^ 2 := by
      ext x; rw [h1]; simp [jetU_def]
    have hd : HasDerivAt (fun x : ℝ ↦ q.2 1 + x ^ 2) (0 + (2 : ℕ) * (q.2 0) ^ (2 - 1)) (q.2 0) :=
      (hasDerivAt_const (q.2 0) (q.2 1)).add (hasDerivAt_pow 2 (q.2 0))
    rw [hfun, hd.deriv, jetU_def]
    simp
  have hp1 : deriv (fun x ↦ chainPoly 1 1 1 (q.1, Function.update q.2 1 x)) (q.2 1) = 1 := by
    have hfun : (fun x ↦ chainPoly 1 1 1 (q.1, Function.update q.2 1 x)) =
        fun x ↦ x + (q.2 0) ^ 2 := by
      ext x; rw [h1]; simp [jetU_def]
    have hd : HasDerivAt (fun x : ℝ ↦ x + (q.2 0) ^ 2) (1 + 0) (q.2 1) :=
      (hasDerivAt_id (q.2 1)).add (hasDerivAt_const (q.2 1) ((q.2 0) ^ 2))
    rw [hfun, hd.deriv, add_zero]
  rw [hp0, hp1, h1, ← jetU_def 1 q, ← jetU_def 2 q]
  ring

/-- Non-vacuity witness for `theorem1_generalized_symmetry`: for `n = 2`, `k = 1`, `m = 1`,
`u(t) = 2 * (t + 1) / ((t + 1)^2 + 1)` is a smooth positive solution of `P_2 = 0` on `Ioi 0`
with `P_1(jetOf u t) ≠ 0`, nonzero characteristic `ρ_{2,2}(jetOf u 1) ≠ 0`, and
`v_{ρ_{2,2}}^{(2)}(P_2)(jetOf u 1) = 0`. -/
theorem theorem1_witness :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ (2 * 2 + 1) u (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi 0, 0 < u t) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 1 (jetOf u t) ≠ 0) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 2 (jetOf u t) = 0) ∧
      symCharacteristic 1 1 2 2 (jetOf u 1) ≠ 0 ∧
      evolProlong 2 (symCharacteristic 1 1 2 2) (chainPoly 1 1 2) (jetOf u 1) = 0 := by
  let w : ℝ → ℝ := fun t ↦ (t + 1) ^ 2 + 1
  let u : ℝ → ℝ := fun t ↦ 2 * (t + 1) / w t
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by positivity
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_const.mul (contDiff_id.add contDiff_const)).div
      (((contDiff_id.add contDiff_const).pow 2).add contDiff_const) fun t ↦ (hw_pos t).ne'
  have hu_cd5 : ContDiffOn ℝ (2 * 2 + 1) u (Set.Ioi 0) := (hu_cd.of_le le_top).contDiffOn
  have hw_d : ∀ t : ℝ, HasDerivAt w (2 * (t + 1)) t := fun t ↦ by
    change HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2 + 1) (2 * (t + 1)) t
    simpa using (((hasDerivAt_id' t).add_const 1).pow 2).add_const 1
  have hu_d : ∀ t : ℝ, HasDerivAt u (2 / w t - (u t) ^ 2) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 t := by
      simpa using ((hasDerivAt_id' t).add_const 1).const_mul 2
    convert hnum.div (hw_d t) (hw_pos t).ne' using 1
    have hwt : w t ≠ 0 := (hw_pos t).ne'
    dsimp only [u, w] at hwt ⊢
    field_simp [hwt]
  have hiter1 : ∀ t : ℝ, iteratedDeriv 1 u t = 2 / w t - (u t) ^ 2 := fun t ↦ by
    rw [iteratedDeriv_one]; exact (hu_d t).deriv
  have hiter2 : ∀ t : ℝ,
      iteratedDeriv 2 u t = -2 * (2 * (t + 1)) / (w t) ^ 2 - 2 * u t * (2 / w t - (u t) ^ 2) := by
    intro t
    have heq : iteratedDeriv 1 u = fun s ↦ 2 / w s - (u s) ^ 2 := funext hiter1
    rw [iteratedDeriv_succ, heq]
    have hd_inv : HasDerivAt (fun s : ℝ ↦ 2 / w s) (-2 * (2 * (t + 1)) / (w t) ^ 2) t := by
      convert ((hw_d t).inv (hw_pos t).ne').const_mul 2 using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have hd_sq : HasDerivAt (fun s : ℝ ↦ (u s) ^ 2) (2 * u t * (2 / w t - (u t) ^ 2)) t := by
      convert (hu_d t).pow 2 using 1; ring
    exact (hd_inv.sub hd_sq).deriv
  have hu_pos : ∀ t ∈ Set.Ioi 0, 0 < u t := fun t (ht : 0 < t) ↦
    div_pos (by linarith) (hw_pos t)
  have hP1 : ∀ t ∈ Set.Ioi 0, chainPoly 1 1 1 (jetOf u t) ≠ 0 := by
    intro t _
    rw [(chainPoly_riccati12_eq (jetOf u t)).1, jetU_jetOf, jetU_jetOf,
      iteratedDeriv_zero, hiter1, show 2 / w t - (u t) ^ 2 + (u t) ^ 2 = 2 / w t by ring]
    exact div_ne_zero two_ne_zero (hw_pos t).ne'
  have hP2 : ∀ t ∈ Set.Ioi 0, chainPoly 1 1 2 (jetOf u t) = 0 := by
    intro t _
    rw [(chainPoly_riccati12_eq (jetOf u t)).2, jetU_jetOf, jetU_jetOf, jetU_jetOf,
      iteratedDeriv_zero, hiter1, hiter2]
    have hwt : w t ≠ 0 := (hw_pos t).ne'
    dsimp only [u]; field_simp [hwt]; ring
  have hrho_ne : symCharacteristic 1 1 2 2 (jetOf u 1) ≠ 0 := by
    rw [symCharacteristic_def]
    have hH22 : symPolyH 1 1 2 2 (jetOf u 1) =
        1 * chainPoly 1 1 1 (jetOf u 1) - chainPoly 1 1 0 (jetOf u 1) := by
      rw [symPolyH_def, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]
      simp [jetT_jetOf]; ring
    rw [hH22, (chainPoly_riccati12_eq (jetOf u 1)).1, chainPoly_zero]
    simp only [jetU_jetOf, iteratedDeriv_zero]
    rw [hiter1, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one]
    norm_num [u, w]
  refine ⟨u, hu_cd5, hu_pos, hP1, hP2, hrho_ne, ?_⟩
  exact theorem1_generalized_symmetry 1 1 (by omega) (by omega) isOpen_Ioi
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hu_cd5 hu_pos hP1 hP2

end Papers.arxiv_2104_04800
