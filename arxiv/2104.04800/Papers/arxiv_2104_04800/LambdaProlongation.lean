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

public import Papers.arxiv_2104_04800.JetOperators

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `C^∞`-Symmetry Invariance and Gauge Transformation of `λ`-Prolongations

Formalizes the `C^∞`-symmetry invariance of differential chains $\mathbb{D}_g^n u = 0$ and the
`λ`-prolongation gauge transformation from Section 1 and Section 2 of C. Muriel and M. C. Nucci,
*Generalized symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`), verified under standard Lean axioms:

1. **Common `C^∞`-symmetry of general chains $\mathbb{D}_g^n u = 0$** (Eq. (4) and Eq. (11)):
   `lambdaProlong_iterDiffOp` proves
   $\mathbf{v}^{[\lambda,(n)]}(\mathbb{D}_g^n u) = (\mathbb{D}_g^n u) / u_0$ for
   $\mathbf{v} = \partial_u$ and $\lambda = u_1 / u_0 - u_0 g'(u_0)$ on any open domain $U$ with
   $u_0 \neq 0$, hence vanishing on $\{\mathbb{D}_g^n u = 0\}$.
2. **Specialization to real, integer, and natural power chains $P_n = 0$**:
   `lambdaProlong_chainPoly_eq_zero`, `lambdaProlong_chainPoly_int_eq_zero`, and
   `lambdaProlong_chainPoly_nat_eq_zero`.
3. **Gauge transformation of `λ`-prolongations** (`main.tex` lines 288–293):
   `generalLambdaCoeff_gauge` and `generalLambdaProlong_gauge` establish
   $(\rho \partial_u)^{[\bar{\lambda},(n)]}(F) = \rho \, \partial_u^{[\lambda,(n)]}(F)$ for
   $\bar{\lambda} = \lambda - \mathbf{D}_t \rho / \rho$, together with the arbitrary-order
   generalization `generalLambdaCoeffOrder_gauge` / `generalLambdaProlongOrder_gauge` and
   invariance on $\{P_n = 0\}$.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset

/-! ### 1. Finite-Jet Slice Smoothness and Partial Derivative Calculus -/

private def jetSlice (n : ℕ) (F : JetPoint → ℝ) (q : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  F (q.1, fun i ↦ if h : i ≤ n then q.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)

private def jetProj (n : ℕ) (u : ℕ → ℝ) : Fin (n + 1) → ℝ := fun i ↦ u i.1

private def jetTrunc (n : ℕ) (q : ℝ × (Fin (n + 2) → ℝ)) : ℝ × (Fin (n + 1) → ℝ) :=
  (q.1, fun i ↦ q.2 i.castSucc)

private lemma contDiff_jetTrunc (n : ℕ) : ContDiff ℝ ⊤ (jetTrunc n) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i ↦
    (contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) i.castSucc).comp contDiff_snd)

private lemma jetSlice_eq {n : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder n F) (q : JetPoint) :
    F q = jetSlice n F (q.1, jetProj n q.2) :=
  hF q.1 q.2 _ fun i hi ↦ by simp [jetProj, hi]

private lemma jetSlice_arg_eq (n : ℕ) (q : ℝ × (Fin (n + 1) → ℝ)) :
    (q.1, jetProj n (fun i ↦ if h : i ≤ n then q.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) = q :=
  Prod.ext rfl (funext fun i ↦ by simp [jetProj, Nat.lt_succ_iff.mp i.2])

private lemma hasJetOrder_partialU {r k : ℕ} {F : JetPoint → ℝ} (hF : HasJetOrder r F) :
    HasJetOrder r (partialU k F) := by
  intro t u v huv
  by_cases hkr : k ≤ r
  · rw [partialU_def, partialU_def]
    have hfun : (fun x ↦ F (t, Function.update u k x)) =
        fun x ↦ F (t, Function.update v k x) := by
      ext x
      refine hF t _ _ fun j hj ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Function.update_of_ne hjk, huv j hj]
    dsimp only
    rw [hfun, huv k hkr]
  · rw [not_le] at hkr
    rw [partialU_eq_zero_of_hasJetOrder hF hkr, partialU_eq_zero_of_hasJetOrder hF hkr]

private lemma partialU_sum {ι : Type*} (s : Finset ι) (f : ι → JetPoint → ℝ) (k : ℕ)
    (p : JetPoint)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun x ↦ f i (p.1, Function.update p.2 k x)) (p.2 k)) :
    partialU k (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, partialU k (f i) p := by
  simp only [partialU_def]
  rw [show (fun x ↦ ∑ i ∈ s, f i (p.1, Function.update p.2 k x)) =
      ∑ i ∈ s, fun x ↦ f i (p.1, Function.update p.2 k x) from
    funext fun x ↦ (Finset.sum_apply x s fun i y ↦ f i (p.1, Function.update p.2 k y)).symm]
  exact deriv_sum hf

private lemma contDiffOn_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} (hS : IsOpen S) (hf : ContDiffOn ℝ ⊤ f S) (v : E) :
    ContDiffOn ℝ ⊤ (fun y ↦ fderiv ℝ f y v) S := by
  have hj : ContDiffOn ℝ ⊤ (fun q : Unit × E ↦ fderiv ℝ f q.2) (Set.univ ×ˢ S) :=
    ContDiffOn.fderiv_right (f := fun (_ : Unit) (y : E) ↦ f y) hS
      (hf.comp contDiffOn_snd fun _ (h : _ ∈ Set.univ ×ˢ S) ↦ h.2)
  exact (ContinuousLinearMap.contDiff
      (ContinuousLinearMap.apply ℝ ℝ v : (E →L[ℝ] ℝ) →L[ℝ] ℝ)).comp_contDiffOn
    (hj.comp ((contDiffOn_const (c := ())).prodMk contDiffOn_id) fun _ hy ↦ ⟨trivial, hy⟩)

private lemma hasDerivAt_jetUpdate_t {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint} (hq : (q.1, jetProj n q.2) ∈ S) :
    HasDerivAt (fun s ↦ F (s, q.2))
      (fderiv ℝ (jetSlice n F) (q.1, jetProj n q.2) (1, 0)) q.1 := by
  let x₀ : ℝ × (Fin (n + 1) → ℝ) := (q.1, jetProj n q.2)
  have hdiff := (hf.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x₀.2)) (1, (0 : Fin (n + 1) → ℝ)) q.1 :=
    (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 x₀.2)
  rw [show (fun s ↦ F (s, q.2)) = (jetSlice n F) ∘ fun s : ℝ ↦ (s, x₀.2) from
    funext fun s ↦ jetSlice_eq hF (s, q.2)]
  exact hdiff.hasFDerivAt.comp_hasDerivAt q.1 hline

private lemma hasDerivAt_jetUpdate_u {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint}
    (hq : (q.1, jetProj n q.2) ∈ S) (j : Fin (n + 1)) :
    HasDerivAt (fun x ↦ F (q.1, Function.update q.2 j.1 x))
      (fderiv ℝ (jetSlice n F) (q.1, jetProj n q.2) (0, Pi.single j 1)) (q.2 j.1) := by
  let x₀ : ℝ × (Fin (n + 1) → ℝ) := (q.1, jetProj n q.2)
  have hdiff := (hf.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun x : ℝ ↦ (q.1, Function.update x₀.2 j x))
      ((0 : ℝ), Pi.single j 1) (q.2 j.1) := by
    refine (hasDerivAt_const (q.2 j.1) q.1).prodMk (hasDerivAt_pi.2 fun i ↦ ?_)
    by_cases hij : i = j
    · subst hij; simpa [x₀, jetProj] using hasDerivAt_id' (q.2 i.1)
    · simp [hij, hasDerivAt_const]
  have hfp : HasFDerivAt (jetSlice n F) (fderiv ℝ (jetSlice n F) x₀)
      (q.1, Function.update x₀.2 j (q.2 j.1)) := by
    have hupd : Function.update x₀.2 j (q.2 j.1) = x₀.2 := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [x₀, jetProj]
      · simp [Function.update_of_ne hij]
    simpa [hupd] using hdiff.hasFDerivAt
  have hfun : (fun x ↦ F (q.1, Function.update q.2 j.1 x)) =
      (jetSlice n F) ∘ fun x : ℝ ↦ (q.1, Function.update x₀.2 j x) := by
    ext x
    dsimp only [Function.comp_apply]
    rw [jetSlice_eq hF]
    congr 2
    ext i
    by_cases hij : i = j
    · subst hij; simp [jetProj]
    · simp [x₀, jetProj, Function.update_of_ne (Fin.val_ne_of_ne hij), hij]
  rw [hfun]
  exact hfp.comp_hasDerivAt (q.2 j.1) hline

private lemma partialT_eq_fderiv_jetSlice {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint} (hq : (q.1, jetProj n q.2) ∈ S) :
    partialT F q = fderiv ℝ (jetSlice n F) (q.1, jetProj n q.2) (1, 0) :=
  (hasDerivAt_jetUpdate_t hF hS hf hq).deriv

private lemma partialU_eq_fderiv_jetSlice {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint}
    (hq : (q.1, jetProj n q.2) ∈ S) (j : Fin (n + 1)) :
    partialU j.1 F q = fderiv ℝ (jetSlice n F) (q.1, jetProj n q.2) (0, Pi.single j 1) :=
  (hasDerivAt_jetUpdate_u hF hS hf hq j).deriv

private lemma differentiableAt_coords_of_jetSlice {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint} (hq : (q.1, jetProj n q.2) ∈ S) :
    DifferentiableAt ℝ (fun s ↦ F (s, q.2)) q.1 ∧
      ∀ k : ℕ, DifferentiableAt ℝ (fun x ↦ F (q.1, Function.update q.2 k x)) (q.2 k) := by
  refine ⟨(hasDerivAt_jetUpdate_t hF hS hf hq).differentiableAt, fun k ↦ ?_⟩
  by_cases hkn : k ≤ n
  · exact (hasDerivAt_jetUpdate_u hF hS hf hq ⟨k, Nat.lt_succ_of_le hkn⟩).differentiableAt
  · rw [not_le] at hkn
    rw [show (fun x ↦ F (q.1, Function.update q.2 k x)) = fun _ ↦ F q from
      funext fun x ↦ hF q.1 _ q.2 fun i hi ↦ Function.update_of_ne (by omega) x q.2]
    exact differentiableAt_const _

private lemma jetSlice_partialU_contDiffOn {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) (a : Fin (n + 1)) :
    ContDiffOn ℝ ⊤ (jetSlice n (partialU a.1 F)) S := by
  refine (contDiffOn_fderiv_apply hS hf (0, Pi.single a 1)).congr fun y hy ↦ ?_
  have hy' : (y.1, jetProj n (fun i ↦ if h : i ≤ n then y.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) ∈
      S := by rwa [jetSlice_arg_eq]
  change partialU a.1 F (y.1, _) = _
  rw [partialU_eq_fderiv_jetSlice hF hS hf hy' a, jetSlice_arg_eq]

private lemma partialU_symm {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {q : JetPoint}
    (hq : (q.1, jetProj n q.2) ∈ S) (j k : Fin (n + 1)) :
    partialU k.1 (partialU j.1 F) q = partialU j.1 (partialU k.1 F) q := by
  let x₀ : ℝ × (Fin (n + 1) → ℝ) := (q.1, jetProj n q.2)
  have hslice_eq : ∀ a : Fin (n + 1),
      fderiv ℝ (jetSlice n (partialU a.1 F)) x₀ =
        fderiv ℝ (fun y ↦ fderiv ℝ (jetSlice n F) y (0, Pi.single a 1)) x₀ := by
    intro a
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hS.mem_nhds hq] with y hy
    have hy' : (y.1, jetProj n (fun i ↦ if h : i ≤ n then y.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) ∈
        S := by rwa [jetSlice_arg_eq]
    change partialU a.1 F (y.1, _) = _
    rw [partialU_eq_fderiv_jetSlice hF hS hf hy' a, jetSlice_arg_eq]
  have h1 : ∀ w : ℝ × (Fin (n + 1) → ℝ),
      fderiv ℝ (fun y ↦ fderiv ℝ (jetSlice n F) y w) x₀ =
        (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (jetSlice n F)) x₀) :=
    fun w ↦ ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x₀
      (((hf.contDiffAt (hS.mem_nhds hq)).fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
  rw [partialU_eq_fderiv_jetSlice (hasJetOrder_partialU hF) hS
      (jetSlice_partialU_contDiffOn hF hS hf j) hq k,
    partialU_eq_fderiv_jetSlice (hasJetOrder_partialU hF) hS
      (jetSlice_partialU_contDiffOn hF hS hf k) hq j,
    hslice_eq j, hslice_eq k, h1, h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact ((hf.contDiffAt (hS.mem_nhds hq)).isSymmSndFDerivAt (by simp)).eq _ _

private lemma jetSlice_totalDeriv_contDiffOn {n : ℕ} {F : JetPoint → ℝ}
    {S₀ : Set (ℝ × (Fin (n + 1) → ℝ))} {S₁ : Set (ℝ × (Fin (n + 2) → ℝ))}
    (hF : HasJetOrder n F) (hS₀ : IsOpen S₀) (hmaps : Set.MapsTo (jetTrunc n) S₁ S₀)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S₀) :
    ContDiffOn ℝ ⊤ (jetSlice (n + 1) (totalDeriv n F)) S₁ := by
  have hpt : ContDiffOn ℝ ⊤
      (fun x : ℝ × (Fin (n + 2) → ℝ) ↦ fderiv ℝ (jetSlice n F) (jetTrunc n x) (1, 0)) S₁ :=
    (contDiffOn_fderiv_apply hS₀ hf (1, 0)).comp (contDiff_jetTrunc n).contDiffOn hmaps
  have hsum : ContDiffOn ℝ ⊤
      (fun x : ℝ × (Fin (n + 2) → ℝ) ↦ ∑ j : Fin (n + 1),
        x.2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ *
          fderiv ℝ (jetSlice n F) (jetTrunc n x) (0, Pi.single j 1)) S₁ :=
    ContDiffOn.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).comp
        contDiff_snd).contDiffOn.mul
        ((contDiffOn_fderiv_apply hS₀ hf (0, Pi.single j 1)).comp
          (contDiff_jetTrunc n).contDiffOn hmaps)
  refine (hpt.add hsum).congr fun x hx ↦ ?_
  let u : ℕ → ℝ := fun i ↦ if h : i ≤ n + 1 then x.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0
  have htr : (x.1, jetProj n u) = jetTrunc n x := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hi : i.1 ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2)
    simp only [jetProj, u, hi, ↓reduceDIte]
    rfl
  have hx₀ : (x.1, jetProj n u) ∈ S₀ := htr ▸ hmaps hx
  change totalDeriv n F (x.1, u) = _
  rw [totalDeriv_def, partialT_eq_fderiv_jetSlice hF hS₀ hf hx₀, htr, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp j.2)
  rw [partialU_eq_fderiv_jetSlice hF hS₀ hf hx₀ j, htr]
  simp [u, hj]

/-! ### 2. `C^∞`-Symmetry Invariance of `lambdaProlong` (Eq. (4) and Eq. (11)) -/

private lemma partialT_partialU_eq_zero {F : JetPoint → ℝ}
    (hFt : ∀ t s u, F (t, u) = F (s, u)) (k : ℕ) (p : JetPoint) :
    partialT (partialU k F) p = 0 := by
  have hc : (fun s ↦ partialU k F (s, p.2)) = fun _ ↦ partialU k F p := by
    ext s
    rw [partialU_def, partialU_def,
      show (fun x ↦ F (s, Function.update p.2 k x)) =
        fun x ↦ F (p.1, Function.update p.2 k x) from funext fun x ↦ hFt s p.1 _]
  rw [partialT_def, hc, deriv_const]

private lemma partialU_totalDeriv_eq {n : ℕ} {F : JetPoint → ℝ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hF : HasJetOrder n F)
    (hFt : ∀ t s u, F (t, u) = F (s, u)) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {p : JetPoint}
    (hp : (p.1, jetProj n p.2) ∈ S) (k : ℕ) :
    partialU k (totalDeriv n F) p =
      (∑ j ∈ range (n + 1), partialU k (jetU (j + 1)) p * partialU j F p) +
        totalDeriv n (partialU k F) p := by
  have htd_eq : totalDeriv n F =
      fun q ↦ ∑ j ∈ range (n + 1), jetU (j + 1) q * partialU j F q := by
    ext q
    have hpt : partialT F q = 0 := by
      rw [partialT_def, show (fun s ↦ F (s, q.2)) = fun _ ↦ F q from funext fun s ↦ hFt s q.1 q.2,
        deriv_const]
    rw [totalDeriv_def, hpt, zero_add]
    simp only [jetU_def]
  have hdiff_u : ∀ j ∈ range (n + 1),
      DifferentiableAt ℝ (fun x ↦ jetU (j + 1) (p.1, Function.update p.2 k x)) (p.2 k) := by
    intro j _
    simp only [jetU_def]
    by_cases hjk : j + 1 = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, differentiableAt_const]
  have hdiff_pj : ∀ j ∈ range (n + 1),
      DifferentiableAt ℝ (fun x ↦ partialU j F (p.1, Function.update p.2 k x)) (p.2 k) :=
    fun j hj ↦ (differentiableAt_coords_of_jetSlice (hasJetOrder_partialU hF) hS
      (jetSlice_partialU_contDiffOn hF hS hf ⟨j, mem_range.mp hj⟩) hp).2 k
  rw [htd_eq, partialU_sum (range (n + 1)) _ k p fun j hj ↦ (hdiff_u j hj).mul (hdiff_pj j hj),
    totalDeriv_def, partialT_partialU_eq_zero hFt k p, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [partialU_mul k (hdiff_u j hj) (hdiff_pj j hj)]
  congr 1
  by_cases hkn : k ≤ n
  · change p.2 (j + 1) * partialU k (partialU j F) (p.1, p.2) =
      p.2 (j + 1) * partialU j (partialU k F) (p.1, p.2)
    rw [partialU_symm hF hS hf hp ⟨j, mem_range.mp hj⟩ ⟨k, Nat.lt_succ_of_le hkn⟩]
  · rw [not_le] at hkn
    rw [partialU_eq_zero_of_hasJetOrder (hasJetOrder_partialU hF) hkn p,
      show partialU k F = fun _ ↦ 0 from funext fun q ↦ partialU_eq_zero_of_hasJetOrder hF hkn q,
      partialU_const, mul_zero, mul_zero]

private lemma totalDeriv_sum_finset {n : ℕ} (s : Finset ℕ) (f : ℕ → JetPoint → ℝ) (p : JetPoint)
    (hft : ∀ k ∈ s, DifferentiableAt ℝ (fun z ↦ f k (z, p.2)) p.1)
    (hfu : ∀ k ∈ s, ∀ j ≤ n,
      DifferentiableAt ℝ (fun x ↦ f k (p.1, Function.update p.2 j x)) (p.2 j)) :
    totalDeriv n (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, totalDeriv n (f k) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hft_s : ∀ k ∈ s, DifferentiableAt ℝ (fun z ↦ f k (z, p.2)) p.1 :=
      fun k hk ↦ hft k (Finset.mem_insert_of_mem hk)
    have hfu_s : ∀ k ∈ s, ∀ j ≤ n,
        DifferentiableAt ℝ (fun x ↦ f k (p.1, Function.update p.2 j x)) (p.2 j) :=
      fun k hk ↦ hfu k (Finset.mem_insert_of_mem hk)
    rw [totalDeriv_add n (hft a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hft_s)
        (hfu a (Finset.mem_insert_self a s))
        (fun j hj ↦ DifferentiableAt.fun_sum fun k hk ↦ hfu_s k hk j hj),
      ih hft_s hfu_s]

private lemma lambdaProlong_totalDeriv {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam)
    {n : ℕ} {F : JetPoint → ℝ} {S : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hF : HasJetOrder n F) (hFt : ∀ t s u, F (t, u) = F (s, u)) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ (jetSlice n F) S) {p : JetPoint} (hp : (p.1, jetProj n p.2) ∈ S)
    (hlam_t : ∀ k ≤ n, DifferentiableAt ℝ (fun s ↦ lambdaCoeff lam k (s, p.2)) p.1)
    (hlam_u : ∀ k ≤ n, ∀ j ≤ n,
      DifferentiableAt ℝ (fun x ↦ lambdaCoeff lam k (p.1, Function.update p.2 j x)) (p.2 j)) :
    lambdaProlong lam (n + 1) (totalDeriv n F) p =
      totalDeriv n (lambdaProlong lam n F) p + lam p * lambdaProlong lam n F p := by
  rw [lambdaProlong_def, sum_range_succ', partialU_totalDeriv_eq hF hFt hS hf hp 0]
  simp only [partialU_jetU_of_ne (Nat.succ_ne_zero _).symm, zero_mul, sum_const_zero, zero_add]
  have hsucc : ∀ m ∈ range (n + 1),
      partialU (m + 1) (totalDeriv n F) p =
        partialU m F p + totalDeriv n (partialU (m + 1) F) p := by
    intro m hm
    rw [partialU_totalDeriv_eq hF hFt hS hf hp (m + 1)]
    congr 1
    rw [sum_eq_single m]
    · simp
    · intro j _ hjm; rw [partialU_jetU_of_ne (by omega : m + 1 ≠ j + 1), zero_mul]
    · intro hm'; exact absurd hm hm'
  have hrew :
      (∑ m ∈ range (n + 1), lambdaCoeff lam (m + 1) p * partialU (m + 1) (totalDeriv n F) p) +
        lambdaCoeff lam 0 p * totalDeriv n (partialU 0 F) p =
      (∑ m ∈ range (n + 1), lambdaCoeff lam (m + 1) p * partialU m F p) +
        ((∑ m ∈ range (n + 1), lambdaCoeff lam (m + 1) p * totalDeriv n (partialU (m + 1) F) p) +
          lambdaCoeff lam 0 p * totalDeriv n (partialU 0 F) p) := by
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun m hm ↦ ?_
    rw [hsucc m hm, mul_add]
  have htop : partialU (n + 1) F = fun _ ↦ 0 :=
    funext fun q ↦ partialU_eq_zero_of_hasJetOrder hF (Nat.lt_succ_self n) q
  rw [hrew, ← sum_range_succ' (fun k ↦ lambdaCoeff lam k p * totalDeriv n (partialU k F) p),
    sum_range_succ (fun k ↦ lambdaCoeff lam k p * totalDeriv n (partialU k F) p),
    htop, totalDeriv_const, mul_zero, add_zero]
  have hdiff_prod : ∀ k ∈ range (n + 1),
      DifferentiableAt ℝ (fun s ↦ lambdaCoeff lam k (s, p.2) * partialU k F (s, p.2)) p.1 ∧
        ∀ j ≤ n, DifferentiableAt ℝ
          (fun x ↦ lambdaCoeff lam k (p.1, Function.update p.2 j x) *
            partialU k F (p.1, Function.update p.2 j x)) (p.2 j) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpk := differentiableAt_coords_of_jetSlice (hasJetOrder_partialU hF) hS
      (jetSlice_partialU_contDiffOn hF hS hf ⟨k, mem_range.mp hk⟩) hp
    exact ⟨(hlam_t k hk_le).mul hpk.1, fun j hj ↦ (hlam_u k hk_le j hj).mul (hpk.2 j)⟩
  have htd_lp :
      totalDeriv n (lambdaProlong lam n F) p =
        ∑ k ∈ range (n + 1),
          (totalDeriv n (lambdaCoeff lam k) p * partialU k F p +
            lambdaCoeff lam k p * totalDeriv n (partialU k F) p) := by
    rw [show lambdaProlong lam n F =
      fun q ↦ ∑ k ∈ range (n + 1), lambdaCoeff lam k q * partialU k F q
        from funext fun q ↦ lambdaProlong_def lam n F q,
      totalDeriv_sum_finset (range (n + 1)) (fun k q ↦ lambdaCoeff lam k q * partialU k F q) p
        (fun k hk ↦ (hdiff_prod k hk).1) (fun k hk ↦ (hdiff_prod k hk).2)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpk := differentiableAt_coords_of_jetSlice (hasJetOrder_partialU hF) hS
      (jetSlice_partialU_contDiffOn hF hS hf ⟨k, mem_range.mp hk⟩) hp
    exact totalDeriv_mul n (hlam_t k hk_le) hpk.1 (hlam_u k hk_le) (fun j _ ↦ hpk.2 j)
  rw [htd_lp, lambdaProlong_def, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [(lambdaCoeff_def lam).2 k p, totalDeriv_mono (hasJetOrder_lambdaCoeff hlam k) hk_le p]
  ring

private def liftJetOpen (S : Set (ℝ × (Fin 2 → ℝ))) (k : ℕ) :
    Set (ℝ × (Fin (k + 1) → ℝ)) :=
  if hk : 1 ≤ k then
    {x | (x.1, fun i : Fin 2 ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩) ∈ S}
  else
    Set.univ

private lemma isOpen_liftJetOpen {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S) (k : ℕ) :
    IsOpen (liftJetOpen S k) := by
  unfold liftJetOpen
  split_ifs with hk
  · exact hS.preimage (Continuous.prodMk continuous_fst (continuous_pi fun i : Fin 2 ↦
      (continuous_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩ : Fin (k + 1))).comp
        (continuous_snd : Continuous (fun x : ℝ × (Fin (k + 1) → ℝ) ↦ x.2))))
  · exact isOpen_univ

private lemma mapsTo_jetTrunc_liftJetOpen (S : Set (ℝ × (Fin 2 → ℝ))) (k : ℕ) :
    Set.MapsTo (jetTrunc k) (liftJetOpen S (k + 1)) (liftJetOpen S k) := by
  intro x hx
  by_cases hk : 1 ≤ k
  · simpa [liftJetOpen, hk, jetTrunc] using hx
  · simp [liftJetOpen, hk]

private lemma lambdaCoeff_jetSlice_contDiffOn {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤ (jetSlice 1 lam) S) :
    ∀ k : ℕ, ContDiffOn ℝ ⊤ (jetSlice k (lambdaCoeff lam k)) (liftJetOpen S k)
  | 0 => by
    have heq : jetSlice 0 (lambdaCoeff lam 0) = fun _ : ℝ × (Fin 1 → ℝ) ↦ 1 := by
      ext _; dsimp only [jetSlice]; rw [(lambdaCoeff_def lam).1]
    rw [heq]
    exact contDiffOn_const
  | k + 1 => by
    let proj1 : ℝ × (Fin (k + 2) → ℝ) → ℝ × (Fin 2 → ℝ) :=
      fun x ↦ (x.1, fun i : Fin 2 ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩)
    have hproj1_cd : ContDiff ℝ ⊤ proj1 :=
      contDiff_fst.prodMk (contDiff_pi.mpr fun i : Fin 2 ↦
        (contDiff_apply ℝ (fun _ : Fin (k + 2) ↦ ℝ) ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).comp
          contDiff_snd)
    have hmaps1 : Set.MapsTo proj1 (liftJetOpen S (k + 1)) S := by
      intro x hx; simpa [liftJetOpen, proj1] using hx
    have htd_cd : ContDiffOn ℝ ⊤
        (jetSlice (k + 1) (totalDeriv k (lambdaCoeff lam k))) (liftJetOpen S (k + 1)) :=
      jetSlice_totalDeriv_contDiffOn (hasJetOrder_lambdaCoeff hlam k) (isOpen_liftJetOpen hS k)
        (mapsTo_jetTrunc_liftJetOpen S k) (lambdaCoeff_jetSlice_contDiffOn hlam hS hlam_cd k)
    have hmul_cd : ContDiffOn ℝ ⊤
        (jetSlice (k + 1) (fun q ↦ lam q * lambdaCoeff lam k q)) (liftJetOpen S (k + 1)) := by
      refine ((hlam_cd.comp hproj1_cd.contDiffOn hmaps1).mul
        ((lambdaCoeff_jetSlice_contDiffOn hlam hS hlam_cd k).comp
          (contDiff_jetTrunc k).contDiffOn (mapsTo_jetTrunc_liftJetOpen S k))).congr
        fun x _ ↦ ?_
      dsimp only [jetSlice]
      rw [jetSlice_eq hlam, jetSlice_eq (hasJetOrder_lambdaCoeff hlam k)]
      have hp1 :
          (x.1, jetProj 1 (fun i ↦ if h : i ≤ k + 1 then x.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) =
            proj1 x := by
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hi : i.1 ≤ k + 1 := Nat.le_trans (Nat.le_of_lt_succ i.2) (Nat.le_add_left 1 k)
        simp only [jetProj, proj1, hi, ↓reduceDIte]
      have htr :
          (x.1, jetProj k (fun i ↦ if h : i ≤ k + 1 then x.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) =
            jetTrunc k x := by
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hi : i.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2)
        simp only [jetProj, jetTrunc, hi, ↓reduceDIte]
        rfl
      rw [hp1, htr]
      rfl
    exact (htd_cd.add hmul_cd).congr fun x _ ↦ by
      dsimp only [jetSlice]; rw [(lambdaCoeff_def lam).2 k]

private lemma lambdaCoeff_differentiableAt_coords {lam : JetPoint → ℝ} (hlam : HasJetOrder 1 lam)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S) (hlam_cd : ContDiffOn ℝ ⊤ (jetSlice 1 lam) S)
    {p : JetPoint} (hp : (p.1, jetProj 1 p.2) ∈ S) (k : ℕ) :
    DifferentiableAt ℝ (fun s ↦ lambdaCoeff lam k (s, p.2)) p.1 ∧
      ∀ j : ℕ,
        DifferentiableAt ℝ (fun x ↦ lambdaCoeff lam k (p.1, Function.update p.2 j x)) (p.2 j) := by
  have hpk : (p.1, jetProj k p.2) ∈ liftJetOpen S k := by
    dsimp only [liftJetOpen]
    split_ifs with hk
    · exact hp
    · trivial
  exact differentiableAt_coords_of_jetSlice (hasJetOrder_lambdaCoeff hlam k)
    (isOpen_liftJetOpen hS k) (lambdaCoeff_jetSlice_contDiffOn hlam hS hlam_cd k) hpk

private lemma iterDiffOp_indep_t (g : ℝ → ℝ) :
    ∀ (n : ℕ) (t s : ℝ) (u : ℕ → ℝ), iterDiffOp g n (t, u) = iterDiffOp g n (s, u)
  | 0, _, _, _ => rfl
  | n + 1, t, s, u => by
    have hind := iterDiffOp_indep_t g n
    rw [(iterDiffOp_def g).2, diffOp_def, diffOp_def]
    simp only [jetU_mk]
    have htd : totalDeriv n (iterDiffOp g n) (t, u) = totalDeriv n (iterDiffOp g n) (s, u) := by
      rw [totalDeriv_def, totalDeriv_def, partialT_def, partialT_def,
        show (fun s' ↦ iterDiffOp g n (s', u)) = fun _ ↦ iterDiffOp g n (s, u) from
          funext fun s' ↦ hind s' s u,
        deriv_const, deriv_const, zero_add, zero_add]
      congr 1
      ext j
      congr 1
      rw [partialU_def, partialU_def,
        show (fun x ↦ iterDiffOp g n (t, Function.update u j x)) =
          fun x ↦ iterDiffOp g n (s, Function.update u j x) from funext fun x ↦ hind t s _]
    rw [htd, hind t s u]

private lemma iterDiffOp_jetSlice_contDiffOn {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g U) :
    ∀ n : ℕ, ContDiffOn ℝ ⊤ (jetSlice n (iterDiffOp g n))
      {x : ℝ × (Fin (n + 1) → ℝ) | x.2 0 ∈ U}
  | 0 => by
    have heq : jetSlice 0 (iterDiffOp g 0) = fun x : ℝ × (Fin 1 → ℝ) ↦ x.2 0 := by
      ext x; dsimp only [jetSlice]; rw [(iterDiffOp_def g).1, jetU_mk]; simp
    rw [heq]
    exact ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp contDiff_snd).contDiffOn
  | n + 1 => by
    let S_n : Set (ℝ × (Fin (n + 1) → ℝ)) := {x | x.2 0 ∈ U}
    let S_n1 : Set (ℝ × (Fin (n + 2) → ℝ)) := {x | x.2 0 ∈ U}
    have hS_n : IsOpen S_n := hU.preimage ((continuous_apply 0).comp continuous_snd)
    have hmaps : Set.MapsTo (jetTrunc n) S_n1 S_n := fun x hx ↦ hx
    have htd : ContDiffOn ℝ ⊤ (jetSlice (n + 1) (totalDeriv n (iterDiffOp g n))) S_n1 :=
      jetSlice_totalDeriv_contDiffOn (hasJetOrder_iterDiffOp g n) hS_n hmaps
        (iterDiffOp_jetSlice_contDiffOn hU hg n)
    have hg0 : ContDiffOn ℝ ⊤ (jetSlice (n + 1) (fun q ↦ g (jetU 0 q))) S_n1 :=
      (hg.comp ((contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) (0 : Fin (n + 2))).comp
        contDiff_snd).contDiffOn fun _ hx ↦ hx).congr fun x _ ↦ by
        dsimp only [jetSlice]; rw [jetU_mk]; rfl
    have hlift : ContDiffOn ℝ ⊤ (jetSlice (n + 1) (iterDiffOp g n)) S_n1 := by
      refine ((iterDiffOp_jetSlice_contDiffOn hU hg n).comp (contDiff_jetTrunc n).contDiffOn
        hmaps).congr fun x _ ↦ ?_
      dsimp only [jetSlice]
      rw [jetSlice_eq (hasJetOrder_iterDiffOp g n)]
      have htr :
          (x.1, jetProj n (fun i ↦ if h : i ≤ n + 1 then x.2 ⟨i, Nat.lt_succ_of_le h⟩ else 0)) =
            jetTrunc n x := by
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hi : i.1 ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2)
        simp only [jetProj, jetTrunc, hi, ↓reduceDIte]
        rfl
      rw [htr]
      rfl
    exact (htd.add (hg0.mul hlift)).congr fun x _ ↦ by
      dsimp only [jetSlice]; rw [iterDiffOp_succ, diffOp_def]

private lemma lambdaCoeff_congr_on {lam₁ lam₂ : JetPoint → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hlam : ∀ q, jetU 0 q ∈ U → lam₁ q = lam₂ q) :
    ∀ (k : ℕ) (q : JetPoint), jetU 0 q ∈ U → lambdaCoeff lam₁ k q = lambdaCoeff lam₂ k q
  | 0, _, _ => rfl
  | k + 1, q, hq => by
    have hind := lambdaCoeff_congr_on hU hlam k
    rw [(lambdaCoeff_def lam₁).2 k q, (lambdaCoeff_def lam₂).2 k q, totalDeriv_def, totalDeriv_def]
    have hpt : partialT (lambdaCoeff lam₁ k) q = partialT (lambdaCoeff lam₂ k) q := by
      rw [partialT_def, partialT_def,
        show (fun s ↦ lambdaCoeff lam₁ k (s, q.2)) = fun s ↦ lambdaCoeff lam₂ k (s, q.2) from
          funext fun s ↦ hind (s, q.2) hq]
    rw [hpt, hlam q hq, hind q hq]
    congr 3
    ext j
    congr 1
    rw [partialU_def, partialU_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    by_cases hj0 : j = 0
    · subst hj0
      filter_upwards [hU.mem_nhds hq] with x hx
      exact hind (q.1, Function.update q.2 0 x) (by rw [jetU_mk]; exact hx)
    · filter_upwards with x
      refine hind (q.1, Function.update q.2 j x) ?_
      rw [jetU_mk, Function.update_of_ne (Ne.symm hj0)]
      exact hq

private lemma lambdaProlong_congr_on {lam₁ lam₂ : JetPoint → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hlam : ∀ q, jetU 0 q ∈ U → lam₁ q = lam₂ q) (n : ℕ) (F : JetPoint → ℝ) {p : JetPoint}
    (hp : jetU 0 p ∈ U) :
    lambdaProlong lam₁ n F p = lambdaProlong lam₂ n F p := by
  rw [lambdaProlong_def, lambdaProlong_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [lambdaCoeff_congr_on hU hlam k p hp]

private lemma deriv_contDiffOn_of_isOpen {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g U) : ContDiffOn ℝ ⊤ (deriv g) U := by
  have hj : ContDiffOn ℝ ⊤ (fun q : Unit × ℝ ↦ fderiv ℝ g q.2) (Set.univ ×ˢ U) :=
    ContDiffOn.fderiv_right (f := fun (_ : Unit) (u : ℝ) ↦ g u) hU
      (hg.comp contDiffOn_snd fun _ (h : _ ∈ Set.univ ×ˢ U) ↦ h.2)
  refine ((ContinuousLinearMap.contDiff
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ)).comp_contDiffOn
    (hj.comp ((contDiffOn_const (c := ())).prodMk contDiffOn_id)
      fun _ hy ↦ ⟨trivial, hy⟩)).congr fun u _ ↦ ?_
  simp

private lemma totalDeriv_div_jetU_zero {F : JetPoint → ℝ} {m : ℕ} {q : JetPoint}
    (hq0 : jetU 0 q ≠ 0) (hFt : ∀ t s u, F (t, u) = F (s, u))
    (hFu : ∀ j ≤ m, DifferentiableAt ℝ (fun x ↦ F (q.1, Function.update q.2 j x)) (q.2 j)) :
    totalDeriv m (fun r ↦ F r / jetU 0 r) q =
      (totalDeriv m F q * jetU 0 q - F q * jetU 1 q) / (jetU 0 q) ^ 2 := by
  rw [totalDeriv_def, totalDeriv_def, partialT_def, partialT_def,
    show (fun s ↦ F (s, q.2)) = fun _ ↦ F q from funext fun s ↦ hFt s q.1 q.2,
    show (fun s ↦ F (s, q.2) / jetU 0 (s, q.2)) = fun _ ↦ F q / jetU 0 q from
      funext fun s ↦ by rw [hFt s q.1 q.2, jetU_mk, jetU_def],
    deriv_const, deriv_const, zero_add, zero_add]
  have hsum_q :
      (∑ j ∈ range (m + 1), q.2 (j + 1) * partialU j (fun r ↦ F r / jetU 0 r) q) =
      ∑ j ∈ range (m + 1),
        (q.2 (j + 1) * partialU j F q * jetU 0 q -
          F q * (q.2 (j + 1) * partialU j (jetU 0) q)) / (jetU 0 q) ^ 2 := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hdf := hFu j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have hdu : DifferentiableAt ℝ (fun x ↦ jetU 0 (q.1, Function.update q.2 j x)) (q.2 j) := by
      simp only [jetU_def]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [Function.update_of_ne (Ne.symm hj0), differentiableAt_const]
    rw [partialU_def, partialU_def, partialU_def,
      deriv_fun_div hdf hdu (by simpa [Function.update_eq_self, jetU_def] using hq0)]
    simp only [Function.update_eq_self]
    ring
  rw [hsum_q]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum]
  rw [show (∑ j ∈ range (m + 1), q.2 (j + 1) * partialU j (jetU 0) q) = jetU 1 q by
    have htd0 := totalDeriv_jetU (Nat.zero_le m) q
    rw [totalDeriv_def, partialT_jetU, zero_add] at htd0
    exact htd0]

private lemma lambdaProlong_mul_jetU_zero {lam g : JetPoint → ℝ} {g0 : ℝ → ℝ}
    (hg_eq : ∀ r, g r = g0 (jetU 0 r)) {U : Set ℝ} (hU : IsOpen U) (hg0 : ContDiffOn ℝ ⊤ g0 U)
    {m : ℕ} {F : JetPoint → ℝ} {q : JetPoint} (hqU : jetU 0 q ∈ U)
    (hFu : ∀ j, DifferentiableAt ℝ (fun x ↦ F (q.1, Function.update q.2 j x)) (q.2 j))
    (hFtop : partialU (m + 1) F q = 0) :
    lambdaProlong lam (m + 1) (fun r ↦ g r * F r) q =
      deriv g0 (jetU 0 q) * F q + g0 (jetU 0 q) * lambdaProlong lam m F q := by
  have hdg_at := (hg0.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
  rw [lambdaProlong_def, sum_range_succ']
  have h0_term :
      partialU 0 (fun r ↦ g r * F r) q =
        deriv g0 (jetU 0 q) * F q + g0 (jetU 0 q) * partialU 0 F q := by
    have hdg0 : DifferentiableAt ℝ
        (fun x ↦ g (q.1, Function.update q.2 0 x)) (q.2 0) := by
      simp_rw [hg_eq, jetU_mk, Function.update_self]
      rw [jetU_def] at hdg_at
      exact hdg_at
    rw [partialU_mul 0 hdg0 (hFu 0), partialU_def]
    simp_rw [hg_eq, jetU_mk, Function.update_self]
    rw [jetU_def]
  have hsucc_term : ∀ j ∈ range (m + 1),
      partialU (j + 1) (fun r ↦ g r * F r) q = g0 (jetU 0 q) * partialU (j + 1) F q := by
    intro j _
    rw [partialU_def, partialU_def,
      show (fun x ↦ g (q.1, Function.update q.2 (j + 1) x) *
          F (q.1, Function.update q.2 (j + 1) x)) =
        fun x ↦ g0 (jetU 0 q) * F (q.1, Function.update q.2 (j + 1) x) from
      funext fun x ↦ by rw [hg_eq, jetU_mk, Function.update_of_ne (Nat.succ_ne_zero j).symm,
        jetU_def],
      deriv_const_mul_field]
  rw [h0_term, sum_congr rfl fun j hj ↦ by rw [hsucc_term j hj]]
  have h0_lc : lambdaCoeff lam 0 q = 1 := by rw [(lambdaCoeff_def lam).1]
  have hsum_shift :
      (∑ j ∈ range (m + 1),
        lambdaCoeff lam (j + 1) q * (g0 (jetU 0 q) * partialU (j + 1) F q)) +
        g0 (jetU 0 q) * partialU 0 F q =
      g0 (jetU 0 q) * ∑ k ∈ range (m + 2), lambdaCoeff lam k q * partialU k F q := by
    rw [sum_range_succ' (fun k ↦ lambdaCoeff lam k q * partialU k F q),
      h0_lc, one_mul, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ by ring
  rw [h0_lc, one_mul, ← add_assoc, add_comm _ (deriv g0 (jetU 0 q) * F q),
    add_assoc, hsum_shift, sum_range_succ, hFtop, mul_zero, add_zero, lambdaProlong_def]

/-- **`C^∞`-symmetry invariance of general differential chains** (Eq. (4) and Eq. (11)
of `arXiv:2104.04800v2`): for `λ = u₁ / u₀ - u₀ g'(u₀)` on an open domain `U` with `u₀ ≠ 0`,
`v^{[λ,(n)]}(D_g^n u) = (D_g^n u) / u₀`. -/
theorem lambdaProlong_iterDiffOp {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g U) (n : ℕ) {p : JetPoint} (hpU : jetU 0 p ∈ U)
    (hu0 : jetU 0 p ≠ 0) :
    lambdaProlong
      (fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q))
      n (iterDiffOp g n) p =
      iterDiffOp g n p / jetU 0 p := by
  let V : Set ℝ := {x : ℝ | x ∈ U ∧ x ≠ 0}
  have hV : IsOpen V := hU.inter isOpen_ne
  let lam : JetPoint → ℝ := fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)
  have hlam_ord : HasJetOrder 1 lam :=
    ((hasJetOrder_jetU (by omega : 1 ≤ 1)).div (hasJetOrder_jetU (by omega : 0 ≤ 1))).sub
      ((hasJetOrder_jetU (by omega : 0 ≤ 1)).mul fun _ _ v huv ↦ by
        rw [jetU_mk, jetU_mk, huv 0 (by omega)])
  have hdg_cd : ContDiffOn ℝ ⊤ (deriv g) U := deriv_contDiffOn_of_isOpen hU hg
  let S_lam : Set (ℝ × (Fin 2 → ℝ)) := {y | y.2 0 ∈ V}
  have hS_lam : IsOpen S_lam := hV.preimage ((continuous_apply 0).comp continuous_snd)
  have hlam_cd : ContDiffOn ℝ ⊤ (jetSlice 1 lam) S_lam := by
    have heq : jetSlice 1 lam =
        fun y : ℝ × (Fin 2 → ℝ) ↦ y.2 1 / y.2 0 - y.2 0 * deriv g (y.2 0) := by
      ext y; dsimp only [jetSlice, lam]; rw [jetU_mk, jetU_mk]; rfl
    rw [heq]
    have hy0_cd : ContDiff ℝ ⊤ (fun y : ℝ × (Fin 2 → ℝ) ↦ y.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
    have hy1_cd : ContDiff ℝ ⊤ (fun y : ℝ × (Fin 2 → ℝ) ↦ y.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
    refine (hy1_cd.contDiffOn.div hy0_cd.contDiffOn fun _ (hy : _ ∈ V) ↦ hy.2).sub
      (hy0_cd.contDiffOn.mul (hdg_cd.comp hy0_cd.contDiffOn fun _ (hy : _ ∈ V) ↦ hy.1))
  have hmain : ∀ (m : ℕ) (q : JetPoint), jetU 0 q ∈ V →
      lambdaProlong lam m (iterDiffOp g m) q = iterDiffOp g m q / jetU 0 q := by
    intro m
    induction m with
    | zero =>
      intro q hq
      rw [lambdaProlong_def, range_one, sum_singleton, (lambdaCoeff_def lam).1, one_mul,
        iterDiffOp_zero, partialU_jetU_self, div_self hq.2]
    | succ m ih =>
      intro q hq
      have hqU : jetU 0 q ∈ U := hq.1
      have hq0 : jetU 0 q ≠ 0 := hq.2
      let S_m : Set (ℝ × (Fin (m + 1) → ℝ)) := {y | y.2 0 ∈ U}
      have hS_m : IsOpen S_m := hU.preimage ((continuous_apply 0).comp continuous_snd)
      have hcd_m := iterDiffOp_jetSlice_contDiffOn hU hg m
      have hlam_coords := fun k ↦
        lambdaCoeff_differentiableAt_coords hlam_ord hS_lam hlam_cd hq k
      have hcomm := lambdaProlong_totalDeriv hlam_ord (hasJetOrder_iterDiffOp g m)
        (iterDiffOp_indep_t g m) hS_m hcd_m hqU
        (fun k _ ↦ (hlam_coords k).1) (fun k _ j _ ↦ (hlam_coords k).2 j)
      have htd_div :
          totalDeriv m (lambdaProlong lam m (iterDiffOp g m)) q =
            totalDeriv m (fun r ↦ iterDiffOp g m r / jetU 0 r) q := by
        rw [totalDeriv_def, totalDeriv_def, partialT_def, partialT_def,
          Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun s ↦ ih (s, q.2) hq)]
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [partialU_def, partialU_def]
        refine Filter.EventuallyEq.deriv_eq ?_
        by_cases hj0 : j = 0
        · subst hj0
          filter_upwards [hV.mem_nhds hq] with x hx
          exact ih (q.1, Function.update q.2 0 x) (by rw [jetU_mk]; exact hx)
        · filter_upwards with x
          refine ih (q.1, Function.update q.2 j x) ?_
          rw [jetU_mk, Function.update_of_ne (Ne.symm hj0)]
          exact hq
      have hquot := totalDeriv_div_jetU_zero (m := m) hq0 (iterDiffOp_indep_t g m)
        (fun j _ ↦ (differentiableAt_coords_of_jetSlice (hasJetOrder_iterDiffOp g m) hS_m
          hcd_m hqU).2 j)
      have hmul_term := lambdaProlong_mul_jetU_zero (lam := lam) (g := fun r ↦ g (jetU 0 r))
        (fun _ ↦ rfl) hU hg hqU
        (differentiableAt_coords_of_jetSlice (hasJetOrder_iterDiffOp g m) hS_m hcd_m hqU).2
        (partialU_eq_zero_of_hasJetOrder (hasJetOrder_iterDiffOp g m) (Nat.lt_succ_self m) q)
      have hlin :
          lambdaProlong lam (m + 1) (iterDiffOp g (m + 1)) q =
            lambdaProlong lam (m + 1) (totalDeriv m (iterDiffOp g m)) q +
              lambdaProlong lam (m + 1) (fun r ↦ g (jetU 0 r) * iterDiffOp g m r) q := by
        rw [lambdaProlong_def, lambdaProlong_def, lambdaProlong_def, ← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        have hS_m1 : IsOpen {x : ℝ × (Fin (m + 2) → ℝ) | x.2 0 ∈ U} :=
          hU.preimage ((continuous_apply 0).comp continuous_snd)
        have htd_m1 : ContDiffOn ℝ ⊤ (jetSlice (m + 1) (totalDeriv m (iterDiffOp g m)))
            {x : ℝ × (Fin (m + 2) → ℝ) | x.2 0 ∈ U} :=
          jetSlice_totalDeriv_contDiffOn (hasJetOrder_iterDiffOp g m) hS_m (fun _ hx ↦ hx) hcd_m
        have hdk1 := (differentiableAt_coords_of_jetSlice
          (hasJetOrder_totalDeriv (hasJetOrder_iterDiffOp g m)) hS_m1 htd_m1 hqU).2 k
        have hdk2 : DifferentiableAt ℝ
            (fun x ↦ g (jetU 0 (q.1, Function.update q.2 k x)) *
              iterDiffOp g m (q.1, Function.update q.2 k x)) (q.2 k) := by
          have hfm := (differentiableAt_coords_of_jetSlice (hasJetOrder_iterDiffOp g m) hS_m
            hcd_m hqU).2 k
          by_cases hk0 : k = 0
          · subst hk0
            have hdg_at := (hg.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
            simp_rw [jetU_mk, Function.update_self]
            rw [jetU_def] at hdg_at
            exact hdg_at.mul hfm
          · rw [show (fun x ↦ g (jetU 0 (q.1, Function.update q.2 k x)) *
                  iterDiffOp g m (q.1, Function.update q.2 k x)) =
                fun x ↦ g (jetU 0 q) * iterDiffOp g m (q.1, Function.update q.2 k x) from
              funext fun x ↦ by rw [jetU_mk, Function.update_of_ne (Ne.symm hk0), jetU_def]]
            exact hfm.const_mul _
        change lambdaCoeff lam k q *
            partialU k (fun r ↦ totalDeriv m (iterDiffOp g m) r +
              g (jetU 0 r) * iterDiffOp g m r) q = _
        rw [partialU_add k hdk1 hdk2, mul_add]
      rw [hlin, hcomm, htd_div, hquot, hmul_term, ih q hq, iterDiffOp_succ, diffOp_def]
      dsimp only [lam]
      field_simp [hq0]
      ring
  exact hmain n p ⟨hpU, hu0⟩

/-! ### 3. Specialization to Real, Integer, and Natural Power Chains on `{P_n = 0}` -/

/-- `C^∞`-symmetry invariance of real-power chains on `{P_n = 0}` for `0 < u₀`
(Eq. (4) and Eq. (11) of `arXiv:2104.04800v2`). -/
theorem lambdaProlong_chainPoly_eq_zero (k m : ℝ) (n : ℕ) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn : chainPoly k m n p = 0) :
    lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m) n
      (chainPoly k m n) p = 0 := by
  let g : ℝ → ℝ := fun u ↦ k * u ^ m
  have hg : ContDiffOn ℝ ⊤ g (Set.Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hu ↦ ne_of_gt hu)
  have hcongr : ∀ q, jetU 0 q ∈ Set.Ioi (0 : ℝ) →
      jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m =
        jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q) := by
    intro q hq
    rw [(((hasDerivAt_id' (jetU 0 q)).rpow_const (Or.inl (ne_of_gt hq))).const_mul k).deriv]
    have hrpow : (jetU 0 q) ^ m = (jetU 0 q) ^ (m - 1) * jetU 0 q := by
      simpa [sub_add_cancel, Real.rpow_one] using Real.rpow_add hq (m - 1) 1
    rw [hrpow]
    ring
  rw [lambdaProlong_congr_on isOpen_Ioi hcongr n (chainPoly k m n) hu0]
  change lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)) n
    (iterDiffOp g n) p = 0
  rw [lambdaProlong_iterDiffOp isOpen_Ioi hg n hu0 (ne_of_gt hu0)]
  change chainPoly k m n p / jetU 0 p = 0
  rw [hPn, zero_div]

private lemma contDiffOn_zpow_ne (m : ℤ) :
    ContDiffOn ℝ ⊤ (fun u : ℝ ↦ u ^ m) {u : ℝ | u ≠ 0} := by
  cases m with
  | ofNat k => simpa using (contDiff_id.pow k).contDiffOn
  | negSucc k =>
    exact ((contDiff_id.pow (k + 1)).contDiffOn.inv fun u (hu : u ≠ 0) ↦
      pow_ne_zero (k + 1) hu).congr fun u _ ↦ (zpow_negSucc u k).symm

/-- `C^∞`-symmetry invariance of integer-exponent power chains on `{P_n = 0}` for `u₀ ≠ 0`. -/
theorem lambdaProlong_chainPoly_int_eq_zero (k : ℝ) (m : ℤ) (n : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn : chainPoly k (m : ℝ) n p = 0) :
    lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - k * (m : ℝ) * (jetU 0 q) ^ (m : ℝ)) n
      (chainPoly k (m : ℝ) n) p = 0 := by
  let g : ℝ → ℝ := fun u ↦ k * u ^ (m : ℝ)
  have hg_eq : g = fun u ↦ k * u ^ m := funext fun u ↦ by simp [g, Real.rpow_intCast]
  have hg : ContDiffOn ℝ ⊤ g {u : ℝ | u ≠ 0} := by
    rw [hg_eq]
    exact contDiffOn_const.mul (contDiffOn_zpow_ne m)
  have hcongr : ∀ q, jetU 0 q ∈ {u : ℝ | u ≠ 0} →
      jetU 1 q / jetU 0 q - k * (m : ℝ) * (jetU 0 q) ^ (m : ℝ) =
        jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q) := by
    intro q hq
    rw [show deriv g (jetU 0 q) = k * ((m : ℝ) * (jetU 0 q) ^ (m - 1)) by
      rw [hg_eq]; exact ((hasDerivAt_zpow m (jetU 0 q) (Or.inl hq)).const_mul k).deriv,
      Real.rpow_intCast]
    have hz : jetU 0 q * (jetU 0 q) ^ (m - 1) = (jetU 0 q) ^ m := by
      have h1 := (zpow_add₀ hq (1 : ℤ) (m - 1)).symm
      simpa using h1
    rw [show jetU 0 q * (k * ((m : ℝ) * (jetU 0 q) ^ (m - 1))) =
      k * (m : ℝ) * (jetU 0 q * (jetU 0 q) ^ (m - 1)) by ring, hz]
  rw [lambdaProlong_congr_on isOpen_ne hcongr n (chainPoly k (m : ℝ) n) hu0]
  change lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)) n
    (iterDiffOp g n) p = 0
  rw [lambdaProlong_iterDiffOp isOpen_ne hg n hu0 hu0]
  change chainPoly k (m : ℝ) n p / jetU 0 p = 0
  rw [hPn, zero_div]

/-- `C^∞`-symmetry invariance of natural-exponent power chains on `{P_n = 0}` for `u₀ ≠ 0`. -/
theorem lambdaProlong_chainPoly_nat_eq_zero (k : ℝ) (m n : ℕ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn : chainPoly k (m : ℝ) n p = 0) :
    lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - k * (m : ℝ) * (jetU 0 q) ^ (m : ℝ)) n
      (chainPoly k (m : ℝ) n) p = 0 := by
  let g : ℝ → ℝ := fun u ↦ k * u ^ (m : ℝ)
  have hg_eq : g = fun u ↦ k * u ^ m := funext fun u ↦ by simp [g, Real.rpow_natCast]
  have hg : ContDiffOn ℝ ⊤ g Set.univ := by
    rw [hg_eq]
    exact (contDiff_const.mul (contDiff_id.pow m)).contDiffOn
  have hcongr : ∀ q, jetU 0 q ∈ (Set.univ : Set ℝ) →
      jetU 1 q / jetU 0 q - k * (m : ℝ) * (jetU 0 q) ^ (m : ℝ) =
        jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q) := by
    intro q _
    rw [show deriv g (jetU 0 q) = k * ((m : ℝ) * (jetU 0 q) ^ (m - 1)) by
      rw [hg_eq]; exact ((hasDerivAt_pow m (jetU 0 q)).const_mul k).deriv, Real.rpow_natCast]
    cases m with
    | zero => simp
    | succ m' => simp only [Nat.add_sub_cancel, pow_succ]; ring
  rw [lambdaProlong_congr_on isOpen_univ hcongr n (chainPoly k (m : ℝ) n) (Set.mem_univ _)]
  change lambdaProlong (fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)) n
    (iterDiffOp g n) p = 0
  rw [lambdaProlong_iterDiffOp isOpen_univ hg n (Set.mem_univ _) hu0]
  change chainPoly k (m : ℝ) n p / jetU 0 p = 0
  rw [hPn, zero_div]

/-! ### 4. `λ`-Prolongation Gauge Transformation (`main.tex` lines 288–293) -/

private lemma totalDeriv_congr_open {R : ℕ} {F G : JetPoint → ℝ} {W : Set JetPoint}
    (hW : IsOpen W) (hFG : ∀ q ∈ W, F q = G q) {p : JetPoint} (hp : p ∈ W) :
    totalDeriv R F p = totalDeriv R G p := by
  rw [totalDeriv_def, totalDeriv_def]
  have hpt : partialT F p = partialT G p := by
    rw [partialT_def, partialT_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : ContinuousAt (fun s ↦ (s, p.2)) p.1 :=
      (continuousAt_id' p.1).prodMk continuousAt_const
    filter_upwards [hcont.eventually (hW.mem_nhds hp)] with s hs
    exact hFG (s, p.2) hs
  rw [hpt]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [partialU_def, partialU_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun x ↦ (p.1, Function.update p.2 j x)) (p.2 j) :=
    continuousAt_const.prodMk (continuousAt_pi.2 fun a ↦ by
      by_cases haj : a = j
      · have ha_eq : p.2 j = p.2 a := by rw [haj]
        rw [ha_eq]
        simpa [haj] using continuousAt_id' (p.2 a)
      · simp [haj, continuousAt_const])
  have hp_upd : (p.1, Function.update p.2 j (p.2 j)) ∈ W := by
    simpa [Function.update_eq_self] using hp
  filter_upwards [hcont.eventually (hW.mem_nhds hp_upd)] with x hx
  exact hFG (p.1, Function.update p.2 j x) hx

private lemma differentiableAt_u_of_hasJetOrder {r : ℕ} {ρ : JetPoint → ℝ}
    (hρ : HasJetOrder r ρ) {q : JetPoint}
    (hρ_u : ∀ j ≤ r, DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (j : ℕ) :
    DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j) := by
  by_cases hjr : j ≤ r
  · exact hρ_u j hjr
  · rw [not_le] at hjr
    rw [show (fun x ↦ ρ (q.1, Function.update q.2 j x)) = fun _ ↦ ρ q from
      funext fun x ↦ hρ q.1 _ q.2 fun a ha ↦ Function.update_of_ne (by omega) x q.2]
    exact differentiableAt_const _

private noncomputable def lambdaCoeffWith (stepOrd : ℕ → ℕ) (lam eta : JetPoint → ℝ) :
    ℕ → JetPoint → ℝ
  | 0 => eta
  | i + 1 => fun p ↦
      totalDeriv (stepOrd i) (lambdaCoeffWith stepOrd lam eta i) p +
        lam p * lambdaCoeffWith stepOrd lam eta i p

private lemma lambdaCoeffWith_eq_generalLambdaCoeff (lam eta : JetPoint → ℝ) :
    ∀ k : ℕ, lambdaCoeffWith (fun i ↦ i + 1) lam eta k =
      generalLambdaCoeff lam (fun _ ↦ 0) eta k
  | 0 => rfl
  | k + 1 => by
    ext p
    have hind := lambdaCoeffWith_eq_generalLambdaCoeff lam eta k
    dsimp only [lambdaCoeffWith]
    rw [(generalLambdaCoeff_def lam (fun _ ↦ 0) eta).2 k p, hind]
    simp

private lemma lambdaCoeffWith_gauge (r : ℕ) (stepOrd : ℕ → ℕ)
    (hord : ∀ k, r ≤ stepOrd k) (hstep : ∀ k, k ≤ stepOrd k)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤ (jetSlice 1 lam) S)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWS : ∀ q ∈ W, (q.1, jetProj 1 q.2) ∈ S)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (i : ℕ)
    (hlamBar : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + i) ρ q / ρ q) :
    ∀ k : ℕ, ∀ q ∈ W, lambdaCoeffWith stepOrd lamBar ρ k q = ρ q * lambdaCoeff lam k q
  | 0, q, _ => by
    dsimp only [lambdaCoeffWith]
    rw [(lambdaCoeff_def lam).1, mul_one]
  | k + 1, q, hq => by
    have ih := lambdaCoeffWith_gauge r stepOrd hord hstep hlam hρ hS hlam_cd hW hWS hρ_ne hρ_t
      hρ_u i hlamBar k
    have hlam_c := lambdaCoeff_differentiableAt_coords hlam hS hlam_cd (hWS q hq) k
    have htd_congr :
        totalDeriv (stepOrd k) (lambdaCoeffWith stepOrd lamBar ρ k) q =
          totalDeriv (stepOrd k) (fun z ↦ ρ z * lambdaCoeff lam k z) q :=
      totalDeriv_congr_open hW ih hq
    have htd_mul :
        totalDeriv (stepOrd k) (fun z ↦ ρ z * lambdaCoeff lam k z) q =
          totalDeriv (stepOrd k) ρ q * lambdaCoeff lam k q +
            ρ q * totalDeriv (stepOrd k) (lambdaCoeff lam k) q :=
      totalDeriv_mul (stepOrd k) (hρ_t q hq) hlam_c.1
        (fun j _ ↦ differentiableAt_u_of_hasJetOrder hρ (hρ_u q hq) j)
        (fun j _ ↦ hlam_c.2 j)
    have htd_rho : totalDeriv (stepOrd k) ρ q = totalDeriv (r + i) ρ q := by
      rw [totalDeriv_mono hρ (hord k) q, totalDeriv_mono hρ (Nat.le_add_right r i) q]
    have htd_lam :
        totalDeriv (stepOrd k) (lambdaCoeff lam k) q = totalDeriv k (lambdaCoeff lam k) q :=
      totalDeriv_mono (hasJetOrder_lambdaCoeff hlam k) (hstep k) q
    dsimp only [lambdaCoeffWith]
    rw [htd_congr, htd_mul, htd_rho, htd_lam, ih q hq, hlamBar q hq, (lambdaCoeff_def lam).2 k q]
    have hne : ρ q ≠ 0 := hρ_ne q hq
    field_simp [hne]
    ring

/-- **Gauge transformation of `λ`-prolongation coefficients** (`main.tex` lines 288–293): for
`r ≤ 1`, `HasJetOrder r ρ`, and `λ̄ = λ - D_t ρ / ρ` on an open set `W`, the general prolongation
coefficients of `ρ ∂_u` satisfy `η^{[λ̄,(i)]} = ρ * η^{[λ,(i)]}`. -/
theorem generalLambdaCoeff_gauge (r : ℕ) (hr : r ≤ 1)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) S)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWS : ∀ q ∈ W, (q.1, fun j : Fin 2 ↦ q.2 j.1) ∈ S)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (i : ℕ)
    (hlamBar : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + i) ρ q / ρ q)
    {p : JetPoint} (hp : p ∈ W) :
    generalLambdaCoeff lamBar (fun _ ↦ 0) ρ i p = ρ p * lambdaCoeff lam i p := by
  rw [← lambdaCoeffWith_eq_generalLambdaCoeff]
  exact lambdaCoeffWith_gauge r (fun k ↦ k + 1) (fun k ↦ by omega) (fun k ↦ Nat.le_succ k)
    hlam hρ hS hlam_cd hW hWS hρ_ne hρ_t hρ_u i hlamBar i p hp

/-- **Gauge transformation of `n`-th order `λ`-prolongations** (`main.tex` lines 288–293):
`(ρ ∂_u)^{[λ̄,(n)]}(F) = ρ * ∂_u^{[λ,(n)]}(F)` whenever `λ̄ = λ - D_t ρ / ρ`. -/
theorem generalLambdaProlong_gauge (r : ℕ) (hr : r ≤ 1)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) S)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWS : ∀ q ∈ W, (q.1, fun j : Fin 2 ↦ q.2 j.1) ∈ S)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (n : ℕ)
    (hlamBar : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + n) ρ q / ρ q)
    (F : JetPoint → ℝ) {p : JetPoint} (hp : p ∈ W) :
    generalLambdaProlong lamBar (fun _ ↦ 0) ρ n F p = ρ p * lambdaProlong lam n F p := by
  rw [generalLambdaProlong_def, lambdaProlong_def, zero_mul, zero_add, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hlamBar_k : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + k) ρ q / ρ q := by
    intro q hq
    rw [hlamBar q hq, totalDeriv_mono hρ (Nat.le_add_right r k) q,
      totalDeriv_mono hρ (Nat.le_add_right r n) q]
  rw [generalLambdaCoeff_gauge r hr hlam hρ hS hlam_cd hW hWS hρ_ne hρ_t hρ_u k hlamBar_k hp,
    mul_assoc]

private lemma chainPoly_lam_order_and_contDiffOn (k m : ℝ) :
    HasJetOrder 1 (fun q ↦ jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m) ∧
      ContDiffOn ℝ ⊤
        (jetSlice 1 (fun q ↦ jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m))
        {y : ℝ × (Fin 2 → ℝ) | 0 < y.2 0} := by
  refine ⟨((hasJetOrder_jetU (by omega : 1 ≤ 1)).div (hasJetOrder_jetU (by omega : 0 ≤ 1))).sub
      ((hasJetOrder_const 1 (k * m)).mul fun _ _ v huv ↦ by
        rw [jetU_mk, jetU_mk, huv 0 (by omega)]), ?_⟩
  have heq :
      jetSlice 1 (fun q ↦ jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m) =
        fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 1 / q.2 0 - k * m * (q.2 0) ^ m := by
    ext q; dsimp only [jetSlice]; rw [jetU_mk, jetU_mk]; rfl
  rw [heq]
  have hq0 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
  have hq1 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
  exact (hq1.contDiffOn.div hq0.contDiffOn fun _ (hq : 0 < _) ↦ ne_of_gt hq).sub
    (contDiffOn_const.mul (hq0.contDiffOn.rpow_const_of_ne fun _ (hq : 0 < _) ↦ ne_of_gt hq))

/-- Direct link between `C^∞`-symmetries `(∂_u, λ)` of `P_n = 0` and generalized
`C^∞`-symmetries `(ρ ∂_u, λ - D_t ρ / ρ)` (`main.tex` lines 288–293). -/
theorem generalLambdaProlong_chainPoly_gauge_eq_zero (k m : ℝ) (n r : ℕ) (hr : r ≤ 1)
    {lamBar ρ : JetPoint → ℝ} (hρ : HasJetOrder r ρ)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWu : ∀ q ∈ W, 0 < jetU 0 q)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (hlamBar : ∀ q ∈ W,
      lamBar q = (jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m) -
        totalDeriv (r + n) ρ q / ρ q)
    {p : JetPoint} (hp : p ∈ W) (hPn : chainPoly k m n p = 0) :
    generalLambdaProlong lamBar (fun _ ↦ 0) ρ n (chainPoly k m n) p = 0 := by
  obtain ⟨hlam_ord, hlam_cd⟩ := chainPoly_lam_order_and_contDiffOn k m
  have hS : IsOpen {y : ℝ × (Fin 2 → ℝ) | 0 < y.2 0} :=
    isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  rw [generalLambdaProlong_gauge r hr hlam_ord hρ hS hlam_cd hW
    (fun q hq ↦ hWu q hq) hρ_ne hρ_t hρ_u n hlamBar (chainPoly k m n) hp,
    lambdaProlong_chainPoly_eq_zero k m n (hWu p hp) hPn, mul_zero]

/-- Global specialization of `generalLambdaCoeff_gauge` when `λ` and `ρ` are globally smooth and
nonvanishing on `JetPoint`. -/
theorem generalLambdaCoeff_gauge_univ (r : ℕ) (hr : r ≤ 1)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    (hlam_cd : ContDiff ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)))
    (hρ_ne : ∀ q, ρ q ≠ 0)
    (hρ_t : ∀ q : JetPoint, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q : JetPoint, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (i : ℕ)
    (hlamBar : ∀ q, lamBar q = lam q - totalDeriv (r + i) ρ q / ρ q)
    (p : JetPoint) :
    generalLambdaCoeff lamBar (fun _ ↦ 0) ρ i p = ρ p * lambdaCoeff lam i p :=
  generalLambdaCoeff_gauge r hr hlam hρ isOpen_univ hlam_cd.contDiffOn isOpen_univ
    (fun _ _ ↦ Set.mem_univ _) (fun q _ ↦ hρ_ne q) (fun q _ ↦ hρ_t q) (fun q _ ↦ hρ_u q)
    i (fun q _ ↦ hlamBar q) (Set.mem_univ p)

/-- Global specialization of `generalLambdaProlong_gauge` when `λ` and `ρ` are globally smooth
and nonvanishing on `JetPoint`. -/
theorem generalLambdaProlong_gauge_univ (r : ℕ) (hr : r ≤ 1)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    (hlam_cd : ContDiff ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)))
    (hρ_ne : ∀ q, ρ q ≠ 0)
    (hρ_t : ∀ q : JetPoint, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q : JetPoint, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (n : ℕ)
    (hlamBar : ∀ q, lamBar q = lam q - totalDeriv (r + n) ρ q / ρ q)
    (F : JetPoint → ℝ) (p : JetPoint) :
    generalLambdaProlong lamBar (fun _ ↦ 0) ρ n F p = ρ p * lambdaProlong lam n F p :=
  generalLambdaProlong_gauge r hr hlam hρ isOpen_univ hlam_cd.contDiffOn isOpen_univ
    (fun _ _ ↦ Set.mem_univ _) (fun q _ ↦ hρ_ne q) (fun q _ ↦ hρ_t q) (fun q _ ↦ hρ_u q)
    n (fun q _ ↦ hlamBar q) F (Set.mem_univ p)

/-- Gauge transformation linking the common `C^∞`-symmetry `(∂_u, λ)` of `D_g^n u = 0` to
`(ρ ∂_u, λ - D_t ρ / ρ)`. -/
theorem generalLambdaProlong_iterDiffOp_gauge {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g U) (n r : ℕ) (hr : r ≤ 1)
    {lamBar ρ : JetPoint → ℝ} (hρ : HasJetOrder r ρ)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWU : ∀ q ∈ W, jetU 0 q ∈ U ∧ jetU 0 q ≠ 0)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (hlamBar : ∀ q ∈ W,
      lamBar q = (jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)) -
        totalDeriv (r + n) ρ q / ρ q)
    {p : JetPoint} (hp : p ∈ W) :
    generalLambdaProlong lamBar (fun _ ↦ 0) ρ n (iterDiffOp g n) p =
      ρ p * (iterDiffOp g n p / jetU 0 p) := by
  let lam : JetPoint → ℝ := fun q ↦ jetU 1 q / jetU 0 q - jetU 0 q * deriv g (jetU 0 q)
  have hlam_ord : HasJetOrder 1 lam :=
    ((hasJetOrder_jetU (by omega : 1 ≤ 1)).div (hasJetOrder_jetU (by omega : 0 ≤ 1))).sub
      ((hasJetOrder_jetU (by omega : 0 ≤ 1)).mul fun _ _ v huv ↦ by
        rw [jetU_mk, jetU_mk, huv 0 (by omega)])
  let V : Set ℝ := {x : ℝ | x ∈ U ∧ x ≠ 0}
  have hV : IsOpen V := hU.inter isOpen_ne
  let S : Set (ℝ × (Fin 2 → ℝ)) := {y | y.2 0 ∈ V}
  have hS : IsOpen S := hV.preimage ((continuous_apply 0).comp continuous_snd)
  have hdg_cd : ContDiffOn ℝ ⊤ (deriv g) U := deriv_contDiffOn_of_isOpen hU hg
  have hlam_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) S := by
    have heq :
        (fun q : ℝ × (Fin 2 → ℝ) ↦
          lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) =
        fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 1 / q.2 0 - q.2 0 * deriv g (q.2 0) := by
      ext q; dsimp only [lam]; rw [jetU_mk, jetU_mk]; rfl
    rw [heq]
    have hq0 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
    have hq1 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
    refine (hq1.contDiffOn.div hq0.contDiffOn fun _ (hq : _ ∈ V) ↦ hq.2).sub
      (hq0.contDiffOn.mul (hdg_cd.comp hq0.contDiffOn fun _ (hq : _ ∈ V) ↦ hq.1))
  rw [generalLambdaProlong_gauge r hr hlam_ord hρ hS hlam_cd hW
    (fun q hq ↦ hWU q hq) hρ_ne hρ_t hρ_u n hlamBar (iterDiffOp g n) hp,
    lambdaProlong_iterDiffOp hU hg n (hWU p hp).1 (hWU p hp).2]

/-- Arbitrary-order recursive `λ`-prolongation coefficients `η^{[λ,(i)]}` for a general vector
field `v = ξ ∂_t + η ∂_u` of differential order `≤ r`, truncating total derivatives at order
`r + i` (Eq. (10) of `arXiv:2104.04800v2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalLambdaCoeffOrder (r : ℕ) (lam xi eta : JetPoint → ℝ) :
    ℕ → JetPoint → ℝ
  | 0 => eta
  | i + 1 => fun p ↦
      totalDeriv (r + i) (generalLambdaCoeffOrder r lam xi eta i) p +
        lam p * generalLambdaCoeffOrder r lam xi eta i p -
        jetU (i + 1) p * (totalDeriv r xi p + lam p * xi p)

theorem generalLambdaCoeffOrder_def (r : ℕ) (lam xi eta : JetPoint → ℝ) :
    generalLambdaCoeffOrder r lam xi eta 0 = eta ∧
      ∀ i p, generalLambdaCoeffOrder r lam xi eta (i + 1) p =
        totalDeriv (r + i) (generalLambdaCoeffOrder r lam xi eta i) p +
          lam p * generalLambdaCoeffOrder r lam xi eta i p -
          jetU (i + 1) p * (totalDeriv r xi p + lam p * xi p) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Arbitrary-order `n`-th `λ`-prolongation `v^{[λ,(n)]}(F)` for a vector field of differential
order `≤ r` (Eq. (9)–(10) and `main.tex` lines 288–293). -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalLambdaProlongOrder (r : ℕ) (lam xi eta : JetPoint → ℝ) (n : ℕ)
    (F : JetPoint → ℝ) (p : JetPoint) : ℝ :=
  xi p * partialT F p +
    ∑ k ∈ range (n + 1), generalLambdaCoeffOrder r lam xi eta k p * partialU k F p

theorem generalLambdaProlongOrder_def (r : ℕ) (lam xi eta : JetPoint → ℝ) (n : ℕ)
    (F : JetPoint → ℝ) (p : JetPoint) :
    generalLambdaProlongOrder r lam xi eta n F p =
      xi p * partialT F p +
        ∑ k ∈ range (n + 1), generalLambdaCoeffOrder r lam xi eta k p * partialU k F p :=
  rfl

private lemma lambdaCoeffWith_eq_generalLambdaCoeffOrder (r : ℕ) (lam eta : JetPoint → ℝ) :
    ∀ k : ℕ, lambdaCoeffWith (fun i ↦ r + i) lam eta k =
      generalLambdaCoeffOrder r lam (fun _ ↦ 0) eta k
  | 0 => rfl
  | k + 1 => by
    ext p
    have hind := lambdaCoeffWith_eq_generalLambdaCoeffOrder r lam eta k
    dsimp only [lambdaCoeffWith]
    rw [(generalLambdaCoeffOrder_def r lam (fun _ ↦ 0) eta).2 k p, hind]
    simp

/-- Arbitrary-order gauge transformation of `λ`-prolongation coefficients (`main.tex` lines
288–293), valid for any differential order `r : ℕ` (including `r = n - 1`). -/
theorem generalLambdaCoeffOrder_gauge (r : ℕ)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) S)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWS : ∀ q ∈ W, (q.1, fun j : Fin 2 ↦ q.2 j.1) ∈ S)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (i : ℕ)
    (hlamBar : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + i) ρ q / ρ q)
    {p : JetPoint} (hp : p ∈ W) :
    generalLambdaCoeffOrder r lamBar (fun _ ↦ 0) ρ i p = ρ p * lambdaCoeff lam i p := by
  rw [← lambdaCoeffWith_eq_generalLambdaCoeffOrder]
  exact lambdaCoeffWith_gauge r (fun k ↦ r + k) (fun k ↦ Nat.le_add_right r k)
    (fun k ↦ Nat.le_add_left k r) hlam hρ hS hlam_cd hW hWS hρ_ne hρ_t hρ_u i hlamBar i p hp

/-- Arbitrary-order gauge transformation of `n`-th `λ`-prolongations (`main.tex` lines 288–293),
valid for any differential order `r : ℕ`. -/
theorem generalLambdaProlongOrder_gauge (r : ℕ)
    {lam lamBar ρ : JetPoint → ℝ} (hlam : HasJetOrder 1 lam) (hρ : HasJetOrder r ρ)
    {S : Set (ℝ × (Fin 2 → ℝ))} (hS : IsOpen S)
    (hlam_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        lam (q.1, fun j ↦ if h : j ≤ 1 then q.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0)) S)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWS : ∀ q ∈ W, (q.1, fun j : Fin 2 ↦ q.2 j.1) ∈ S)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (n : ℕ)
    (hlamBar : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + n) ρ q / ρ q)
    (F : JetPoint → ℝ) {p : JetPoint} (hp : p ∈ W) :
    generalLambdaProlongOrder r lamBar (fun _ ↦ 0) ρ n F p = ρ p * lambdaProlong lam n F p := by
  rw [generalLambdaProlongOrder_def, lambdaProlong_def, zero_mul, zero_add, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hlamBar_k : ∀ q ∈ W, lamBar q = lam q - totalDeriv (r + k) ρ q / ρ q := by
    intro q hq
    rw [hlamBar q hq, totalDeriv_mono hρ (Nat.le_add_right r k) q,
      totalDeriv_mono hρ (Nat.le_add_right r n) q]
  rw [generalLambdaCoeffOrder_gauge r hlam hρ hS hlam_cd hW hWS hρ_ne hρ_t hρ_u k hlamBar_k hp,
    mul_assoc]

/-- Arbitrary-order invariance of `(ρ ∂_u, λ - D_t ρ / ρ)` on `{P_n = 0}` (`main.tex` lines
288–293), valid for any differential order `r : ℕ`. -/
theorem generalLambdaProlongOrder_chainPoly_gauge_eq_zero (k m : ℝ) (n r : ℕ)
    {lamBar ρ : JetPoint → ℝ} (hρ : HasJetOrder r ρ)
    {W : Set JetPoint} (hW : IsOpen W)
    (hWu : ∀ q ∈ W, 0 < jetU 0 q)
    (hρ_ne : ∀ q ∈ W, ρ q ≠ 0)
    (hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1)
    (hρ_u : ∀ q ∈ W, ∀ j ≤ r,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j))
    (hlamBar : ∀ q ∈ W,
      lamBar q = (jetU 1 q / jetU 0 q - k * m * (jetU 0 q) ^ m) -
        totalDeriv (r + n) ρ q / ρ q)
    {p : JetPoint} (hp : p ∈ W) (hPn : chainPoly k m n p = 0) :
    generalLambdaProlongOrder r lamBar (fun _ ↦ 0) ρ n (chainPoly k m n) p = 0 := by
  obtain ⟨hlam_ord, hlam_cd⟩ := chainPoly_lam_order_and_contDiffOn k m
  have hS : IsOpen {y : ℝ × (Fin 2 → ℝ) | 0 < y.2 0} :=
    isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  rw [generalLambdaProlongOrder_gauge r hlam_ord hρ hS hlam_cd hW
    (fun q hq ↦ hWu q hq) hρ_ne hρ_t hρ_u n hlamBar (chainPoly k m n) hp,
    lambdaProlong_chainPoly_eq_zero k m n (hWu p hp) hPn, mul_zero]

private lemma chainPoly_abel_two_eq (q : JetPoint) :
    chainPoly 1 2 2 q = jetU 2 q + 4 * (jetU 0 q) ^ (2 : ℝ) * jetU 1 q + (jetU 0 q) ^ (5 : ℝ) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  have h1 : ∀ z : JetPoint, chainPoly 1 2 1 z = jetU 1 z + (jetU 0 z) ^ (3 : ℝ) := by
    intro z
    rw [chainPoly_succ, chainPoly_zero, totalDeriv_jetU le_rfl]
    have hpow : (jetU 0 z) ^ (2 : ℝ) * jetU 0 z = (jetU 0 z) ^ (3 : ℝ) := by
      rw [h2, h3, Real.rpow_natCast, Real.rpow_natCast]
      ring
    rw [one_mul, hpow]
  rw [chainPoly_succ, totalDeriv_def, partialT_chainPoly, zero_add]
  have hsum : ∑ k ∈ range 2, q.2 (k + 1) * partialU k (chainPoly 1 2 1) q =
      q.2 1 * (3 * (jetU 0 q) ^ (2 : ℝ)) + q.2 2 * 1 := by
    rw [sum_range_succ, sum_range_one]
    have hp0 : partialU 0 (chainPoly 1 2 1) q = 3 * (jetU 0 q) ^ (2 : ℝ) := by
      rw [partialU_def]
      simp_rw [h1, jetU_mk, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        h3, Real.rpow_natCast]
      have hd : HasDerivAt (fun x : ℝ ↦ q.2 1 + x ^ 3) (0 + ((3 : ℕ) : ℝ) * (q.2 0) ^ (3 - 1))
          (q.2 0) :=
        (hasDerivAt_const (q.2 0) (q.2 1)).add (hasDerivAt_pow 3 (q.2 0))
      rw [hd.deriv, h2, Real.rpow_natCast, jetU_def]
      ring
    have hp1 : partialU 1 (chainPoly 1 2 1) q = 1 := by
      rw [partialU_def]
      simp_rw [h1, jetU_mk, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      simp
    rw [hp0, hp1]
  rw [hsum, h1]
  have hpow5 : (jetU 0 q) ^ (2 : ℝ) * (jetU 0 q) ^ (3 : ℝ) = (jetU 0 q) ^ (5 : ℝ) := by
    rw [h2, h3, h5, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [← jetU_def 1 q, ← jetU_def 2 q]
  linear_combination hpow5

/-- Non-vacuity witness for `generalLambdaProlong_chainPoly_gauge_eq_zero` on the second-order
Abel chain `P_2 = 0` (`k = 1`, `m = 2`, `n = 2`) with `ρ = u₀` and `λ̄ = λ - u₁ / u₀ = -2 u₀^2`. -/
theorem lambdaProlong_gauge_witness :
    ∃ (p : JetPoint) (ρ lamBar : JetPoint → ℝ),
      0 < jetU 0 p ∧ ρ p ≠ 0 ∧ chainPoly 1 2 2 p = 0 ∧
        generalLambdaProlong lamBar (fun _ ↦ 0) ρ 2 (chainPoly 1 2 2) p = 0 := by
  let p : JetPoint := (0, fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 3)
  let ρ : JetPoint → ℝ := jetU 0
  let lamBar : JetPoint → ℝ := fun q ↦ -2 * (jetU 0 q) ^ (2 : ℝ)
  have hPn : chainPoly 1 2 2 p = 0 := by
    rw [chainPoly_abel_two_eq]
    simp [p, jetU_mk]
    norm_num
  refine ⟨p, ρ, lamBar, by simp [p, jetU_mk], by simp [p, ρ, jetU_mk], hPn, ?_⟩
  let W : Set JetPoint := {q | 0 < jetU 0 q}
  have hW : IsOpen W := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  have hρ_ord : HasJetOrder 0 ρ := hasJetOrder_jetU le_rfl
  have hρ_ne : ∀ q ∈ W, ρ q ≠ 0 := fun q (hq : 0 < jetU 0 q) ↦ ne_of_gt hq
  have hρ_t : ∀ q ∈ W, DifferentiableAt ℝ (fun s ↦ ρ (s, q.2)) q.1 := fun _ _ ↦
    differentiableAt_const _
  have hρ_u : ∀ q ∈ W, ∀ j ≤ 0,
      DifferentiableAt ℝ (fun x ↦ ρ (q.1, Function.update q.2 j x)) (q.2 j) := by
    intro q _ j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp [ρ, jetU_mk]
  have hlamBar : ∀ q ∈ W,
      lamBar q = (jetU 1 q / jetU 0 q - 1 * 2 * (jetU 0 q) ^ (2 : ℝ)) -
        totalDeriv (0 + 2) ρ q / ρ q := by
    intro q _
    rw [totalDeriv_jetU (by omega : 0 ≤ 2) q]
    change -2 * (jetU 0 q) ^ (2 : ℝ) =
      (jetU 1 q / jetU 0 q - 1 * 2 * (jetU 0 q) ^ (2 : ℝ)) - jetU 1 q / jetU 0 q
    ring
  exact generalLambdaProlong_chainPoly_gauge_eq_zero 1 2 2 0 (by omega) hρ_ord hW
    (fun _ hq ↦ hq) hρ_ne hρ_t hρ_u hlamBar (by simp [W, p, jetU_mk]) hPn

end Papers.arxiv_2104_04800
