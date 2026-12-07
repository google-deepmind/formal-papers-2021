module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Paulusch, Sebastian Schlütter,
   "Taylor Expansion of homogeneous functions", arXiv:2107.06526 (v4),
   https://arxiv.org/abs/2107.06526. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06526.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetry of Higher Derivatives and Euler's Homogeneous Function Theorem

This module establishes the two analytic ingredients of the proof in Joachim Paulusch and
Sebastian Schlütter, "Taylor Expansion of homogeneous functions" (`arXiv:2107.06526v4`):

1. **Permutation symmetry of iterated Fréchet derivatives** (`iteratedFDeriv_comp_perm`,
   corresponding to display (5) in `main.tex`): for a function `f : E → ℝ` of class `C^m` at `a`,
   `iteratedFDeriv ℝ k f a (v ∘ σ) = iteratedFDeriv ℝ k f a v` for all `k ≤ m` and all
   permutations `σ : Equiv.Perm (Fin k)`.
2. **Euler's homogeneous function theorem for higher-order derivatives**
   (`euler_iteratedFDeriv_cons`, `euler_iteratedFDeriv_snoc`, and `euler_iteratedFDeriv_padRight`,
   corresponding to displays (4) and (7) in `main.tex`): for `f : E → ℝ` of class `C^m` and
   positively homogeneous of degree `m` on an open set `U`, differentiating `f(r • a) = r^m f(a)`
   at `r = 1` yields
   `D^{j+1} f(a)(v_1, ..., v_j, a) = (m - j) D^j f(a)(v_1, ..., v_j)`
   for `j < m`, and iterating from `k` to `m` yields
   `D^k f(a)(v_1, ..., v_k) = (1 / (m - k)!) D^m f(a)(v_1, ..., v_k, a, ..., a)`.

## Main declarations

* `Papers.arxiv_2107_06526.iteratedFDeriv_comp_perm`
* `Papers.arxiv_2107_06526.iteratedFDeriv_smul_of_posHomogeneousOn`
* `Papers.arxiv_2107_06526.euler_iteratedFDeriv_cons`
* `Papers.arxiv_2107_06526.euler_iteratedFDeriv_snoc`
* `Papers.arxiv_2107_06526.padRight`
* `Papers.arxiv_2107_06526.euler_iteratedFDeriv_padRight`

## Source correspondence

* `main.tex` (arXiv:2107.06526v4), displays (4), (5), and (7).
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2107_06526

section PadRight

variable {E : Type*}

/-- Pad a tuple `v : Fin n → E` on the right up to length `m` with copies of `a`. -/
@[expose] def padRight (n m : ℕ) (v : Fin n → E) (a : E) : Fin m → E :=
  fun i ↦ if h : (i : ℕ) < n then v ⟨i, h⟩ else a

@[simp]
theorem padRight_apply (n m : ℕ) (v : Fin n → E) (a : E) (i : Fin m) :
    padRight n m v a i = if h : (i : ℕ) < n then v ⟨i, h⟩ else a :=
  rfl

@[simp]
theorem padRight_self (m : ℕ) (v : Fin m → E) (a : E) :
    padRight m m v a = v := by
  ext i
  simp [padRight, i.isLt]

theorem padRight_snoc {k m : ℕ} (v : Fin k → E) (a : E) :
    padRight (k + 1) m (Fin.snoc v a) a = padRight k m v a := by
  ext i
  rcases i with ⟨i, hi⟩
  dsimp only [padRight]
  split_ifs with h1 h2 h2
  · have hidx : (⟨i, h1⟩ : Fin (k + 1)) = (⟨i, h2⟩ : Fin k).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
  · have hidx : (⟨i, h1⟩ : Fin (k + 1)) = Fin.last k := by
      ext
      dsimp
      omega
    rw [hidx, Fin.snoc_last]
  · exfalso
    omega
  · rfl

end PadRight

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedFDeriv_swap_zero_one {k : ℕ} {f : E → ℝ} {a : E}
    (hf : ContDiffAt ℝ (k + 2) f a) (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) f a (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (k + 2) f a v := by
  let w : Fin k → E := Fin.tail (Fin.tail v)
  let g : E → ℝ := fun z ↦ iteratedFDeriv ℝ k f z w
  have hfk : ContDiffAt ℝ (2 : ℕ) (iteratedFDeriv ℝ k f) a :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  let evalW : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ w
  have hg : ContDiffAt ℝ 2 g a := evalW.contDiff.contDiffAt.comp a hfk
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) a :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ g) a (v 1) (v 0) = fderiv ℝ (fderiv ℝ g) a (v 0) (v 1) :=
    (hg.isSymmSndFDerivAt (by simp)) (v 1) (v 0)
  have hformula (u : Fin (k + 2) → E) (hw : Fin.tail (Fin.tail u) = w) :
      iteratedFDeriv ℝ (k + 2) f a u = fderiv ℝ (fderiv ℝ g) a (u 0) (u 1) := by
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) a :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (k + 1))
    rw [hd1.iteratedFDeriv_succ_apply_left']
    have hev : (fun y : E ↦ iteratedFDeriv ℝ (k + 1) f y (Fin.tail u)) =ᶠ[𝓝 a]
        fun y : E ↦ fderiv ℝ g y (u 1) := by
      filter_upwards [(hf.of_le (m := ↑(k + 1))
        (by exact_mod_cast Nat.le_succ (k + 1))).eventually (by simp)] with y hy
      have hdy : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y :=
        hy.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      rw [hdy.iteratedFDeriv_succ_apply_left']
      have hu1 : Fin.tail u 0 = u 1 := rfl
      have hutail : Fin.tail (Fin.tail u) = w := hw
      simp [g, hu1, hutail]
    rw [hev.fderiv_eq]
    have hclm : HasFDerivAt (fun y : E ↦ fderiv ℝ g y (u 1))
        ((fderiv ℝ (fderiv ℝ g) a).flip (u 1)) a := by
      simpa using hdg.hasFDerivAt.clm_apply (hasFDerivAt_const (u 1) a)
    rw [hclm.fderiv]
    rfl
  have htail_swap : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (k + 2)) 1)) = w := by
    ext i
    have hne0 : i.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
    have hne1 : i.succ.succ ≠ (1 : Fin (k + 2)) :=
      (Fin.succ_injective _).ne (Fin.succ_ne_zero i)
    simp [w, Fin.tail, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  rw [hformula (v ∘ Equiv.swap 0 1) htail_swap, hformula v rfl]
  exact hsymm

private lemma swap_zero_eq_conj {n : ℕ} (p : Fin (n + 2)) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    Equiv.swap (0 : Fin (n + 2)) p =
      Equiv.swap 1 p * Equiv.swap 0 1 * Equiv.swap 1 p := by
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  dsimp [Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma iteratedFDeriv_perm_aux :
    ∀ (k : ℕ) {f : E → ℝ} {a : E}, ContDiffAt ℝ k f a →
      ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
        iteratedFDeriv ℝ k f a (v ∘ σ) = iteratedFDeriv ℝ k f a v
  | 0, f, a, _, σ, v => by
    congr 1
    ext i
    exact Fin.elim0 i
  | 1, f, a, _, σ, v => by
    congr 1
    ext i
    exact congrArg v (Subsingleton.elim _ _)
  | k + 2, f, a, hf, σ, v => by
    have hfix0 : ∀ (τ : Equiv.Perm (Fin (k + 2))), τ 0 = 0 →
        ∀ w : Fin (k + 2) → E,
          iteratedFDeriv ℝ (k + 2) f a (w ∘ τ) = iteratedFDeriv ℝ (k + 2) f a w := by
      intro τ hτ0 w
      let pe := Equiv.Perm.decomposeFin τ
      have hdecomp : Equiv.Perm.decomposeFin.symm (pe.1, pe.2) = τ :=
        Equiv.Perm.decomposeFin.symm_apply_apply τ
      have hp : pe.1 = 0 := by
        have h0 := congrArg (fun ρ : Equiv.Perm (Fin (k + 2)) ↦ ρ 0) hdecomp
        rw [Equiv.Perm.decomposeFin_symm_apply_zero, hτ0] at h0
        exact h0
      have hdecomp0 : Equiv.Perm.decomposeFin.symm (0, pe.2) = τ := hp ▸ hdecomp
      have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) a :=
        hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (k + 1))
      rw [hd1.iteratedFDeriv_succ_apply_left', hd1.iteratedFDeriv_succ_apply_left']
      have hw0 : (w ∘ τ) 0 = w 0 := by simp [hτ0]
      have htail : Fin.tail (w ∘ τ) = (Fin.tail w) ∘ pe.2 := by
        ext i
        rw [← hdecomp0]
        simp [Fin.tail]
      have hev : (fun y : E ↦ iteratedFDeriv ℝ (k + 1) f y (Fin.tail (w ∘ τ))) =ᶠ[𝓝 a]
          fun y : E ↦ iteratedFDeriv ℝ (k + 1) f y (Fin.tail w) := by
        filter_upwards [(hf.of_le (m := ↑(k + 1))
          (by exact_mod_cast Nat.le_succ (k + 1))).eventually (by simp)] with y hy
        rw [htail]
        exact iteratedFDeriv_perm_aux (k + 1) hy pe.2 (Fin.tail w)
      rw [hw0, hev.fderiv_eq]
    have hswap0 : ∀ (p : Fin (k + 2)) (w : Fin (k + 2) → E),
        iteratedFDeriv ℝ (k + 2) f a (w ∘ Equiv.swap 0 p) = iteratedFDeriv ℝ (k + 2) f a w := by
      intro p w
      by_cases hp0 : p = 0
      · subst hp0
        simp
      by_cases hp1 : p = 1
      · subst hp1
        exact iteratedFDeriv_swap_zero_one hf w
      have h1p0 : (Equiv.swap (1 : Fin (k + 2)) p) 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one (n := k)) (Ne.symm hp0)
      have hcomp : w ∘ Equiv.swap 0 p =
          ((w ∘ Equiv.swap 1 p) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 p := by
        rw [swap_zero_eq_conj p hp0 hp1]
        rfl
      rw [hcomp, hfix0 _ h1p0, iteratedFDeriv_swap_zero_one hf, hfix0 _ h1p0]
    let p : Fin (k + 2) := σ 0
    let τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 p * σ
    have hτ0 : τ 0 = 0 := by simp [τ, p]
    have hσ : σ = Equiv.swap 0 p * τ := by
      simp [τ, ← mul_assoc]
    have hcomp : v ∘ σ = (v ∘ Equiv.swap 0 p) ∘ τ := by
      rw [hσ]
      rfl
    rw [hcomp, hfix0 τ hτ0, hswap0 p]

/-- Full permutation symmetry of the `k`-th Fréchet derivative of a `C^m` function (`k ≤ m`). -/
theorem iteratedFDeriv_comp_perm {m k : ℕ} (hk : k ≤ m) {f : E → ℝ} {a : E}
    (hf : ContDiffAt ℝ m f a) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDeriv ℝ k f a (v ∘ σ) = iteratedFDeriv ℝ k f a v :=
  iteratedFDeriv_perm_aux k (hf.of_le (by exact_mod_cast hk)) σ v

end Symmetry

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling of the `j`-th Fréchet derivative along rays near `a ∈ U` for a `C^m` function
positively homogeneous of degree `m` on an open set `U` (`j ≤ m`). -/
theorem iteratedFDeriv_smul_of_posHomogeneousOn {U : Set E} (hU : IsOpen U) {m j : ℕ}
    (hjm : j ≤ m) {f : E → ℝ} (hf : ContDiffOn ℝ m f U)
    (hhom : PosHomogeneousOn m f U) {a : E} (ha : a ∈ U) :
    ∀ᶠ r : ℝ in 𝓝 1, r • a ∈ U ∧
      ∀ v : Fin j → E, iteratedFDeriv ℝ j f (r • a) v = r ^ (m - j) * iteratedFDeriv ℝ j f a v := by
  have hcont_smul : Continuous (fun p : ℝ × E ↦ p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  have h1a : ((1 : ℝ), a) ∈ (fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' U := by
    simpa using ha
  have hprod : ((fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' U) ∈ 𝓝 (1 : ℝ) ×ˢ 𝓝 a := by
    rw [← nhds_prod_eq]
    exact (hU.preimage hcont_smul).mem_nhds h1a
  rcases Filter.mem_prod_iff.mp hprod with ⟨I, hI_nhds, V, hV_nhds, hIV⟩
  obtain ⟨V₀, hV₀V, hV₀_open, haV₀⟩ := mem_nhds_iff.mp hV_nhds
  filter_upwards [hI_nhds, Ioi_mem_nhds zero_lt_one] with r hrI hr_pos
  have hra : r • a ∈ U := hIV (Set.mk_mem_prod hrI (hV₀V haV₀))
  refine ⟨hra, fun v ↦ ?_⟩
  let S : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr_pos.ne')
  have hS_apply (x : E) : S x = r • x := by
    simp [S, Units.smul_def]
  have hev : f ∘ S =ᶠ[𝓝 a] fun x : E ↦ r ^ m * f x := by
    filter_upwards [(hU.inter hV₀_open).mem_nhds ⟨ha, haV₀⟩] with x hx
    have hSxU : r • x ∈ U := hIV (Set.mk_mem_prod hrI (hV₀V hx.2))
    simp only [Function.comp_apply, hS_apply]
    exact (posHomogeneousOn_iff m f U).mp hhom x hx.1 r hr_pos hSxU
  have h1 : iteratedFDeriv ℝ j (f ∘ S) a = iteratedFDeriv ℝ j (fun x : E ↦ r ^ m * f x) a :=
    (hev.iteratedFDeriv ℝ j).eq_of_nhds
  have hfa : ContDiffAt ℝ j f a := (hf.contDiffAt (hU.mem_nhds ha)).of_le (by exact_mod_cast hjm)
  have h2 : iteratedFDeriv ℝ j (fun x : E ↦ r ^ m * f x) a = r ^ m • iteratedFDeriv ℝ j f a := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := r ^ m) hfa
  have hcompR : iteratedFDeriv ℝ j (f ∘ S) a =
      (iteratedFDeriv ℝ j f (r • a)).compContinuousLinearMap fun _ ↦ S := by
    simpa only [iteratedFDerivWithin_univ, Set.preimage_univ, hS_apply] using
      S.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ a) j
  rw [hcompR, h2] at h1
  have hS_coe (x : E) : (S : E →L[ℝ] E) x = r • x := hS_apply x
  have h3 := congrArg (fun M : E [×j]→L[ℝ] ℝ ↦ M v) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hS_coe,
    ContinuousMultilinearMap.map_smul_univ, smul_apply, smul_eq_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have hrj : (r ^ j : ℝ) ≠ 0 := pow_ne_zero j hr_pos.ne'
  calc
    iteratedFDeriv ℝ j f (r • a) v
        = (r ^ j)⁻¹ * (r ^ j * iteratedFDeriv ℝ j f (r • a) v) := by
          rw [← mul_assoc, inv_mul_cancel₀ hrj, one_mul]
    _ = (r ^ j)⁻¹ * (r ^ m * iteratedFDeriv ℝ j f a v) := by rw [h3]
    _ = r ^ (m - j) * iteratedFDeriv ℝ j f a v := by
          rw [← mul_assoc, mul_comm (r ^ j)⁻¹, pow_sub₀ r hr_pos.ne' hjm]

/-- Euler's homogeneous function identity at order `j + 1` (`j < m`), contracting the first
slot with `a`: `D^{j+1} f(a)(a, v_1, ..., v_j) = (m - j) D^j f(a)(v_1, ..., v_j)`. -/
theorem euler_iteratedFDeriv_cons {U : Set E} (hU : IsOpen U) {m j : ℕ} (hjm : j < m)
    {f : E → ℝ} (hf : ContDiffOn ℝ m f U) (hhom : PosHomogeneousOn m f U)
    {a : E} (ha : a ∈ U) (v : Fin j → E) :
    iteratedFDeriv ℝ (j + 1) f a (Fin.cons a v) =
      ((m - j : ℕ) : ℝ) * iteratedFDeriv ℝ j f a v := by
  set c : ℝ := iteratedFDeriv ℝ j f a v
  have hev : (fun r : ℝ ↦ iteratedFDeriv ℝ j f (r • a) v) =ᶠ[𝓝 1]
      fun r : ℝ ↦ r ^ (m - j) * c :=
    (iteratedFDeriv_smul_of_posHomogeneousOn hU hjm.le hf hhom ha).mono fun _ hr ↦ hr.2 v
  have hfa : ContDiffAt ℝ m f a := hf.contDiffAt (hU.mem_nhds ha)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) a :=
    hfa.differentiableAt_iteratedFDeriv (by exact_mod_cast hjm)
  have hd1 : HasFDerivAt (iteratedFDeriv ℝ j f)
      (fderiv ℝ (iteratedFDeriv ℝ j f) a) ((1 : ℝ) • a) := by
    simpa only [one_smul] using hd.hasFDerivAt
  have hray : HasDerivAt (fun r : ℝ ↦ r • a) a 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const a
    rwa [one_smul] at h
  let evalV : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ v
  have hlhs : HasDerivAt (fun r : ℝ ↦ iteratedFDeriv ℝ j f (r • a) v)
      (iteratedFDeriv ℝ (j + 1) f a (Fin.cons a v)) 1 := by
    have hcomp := evalV.hasFDerivAt.comp_hasDerivAt 1 (hd1.comp_hasDerivAt 1 hray)
    have hval : evalV ((fderiv ℝ (iteratedFDeriv ℝ j f) a) a) =
        iteratedFDeriv ℝ (j + 1) f a (Fin.cons a v) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    exact hcomp.congr_deriv hval
  have hrhs : HasDerivAt (fun r : ℝ ↦ r ^ (m - j) * c) (((m - j : ℕ) : ℝ) * c) 1 := by
    have hpow := (hasDerivAt_pow (m - j) (1 : ℝ)).mul_const c
    have hval : (((m - j : ℕ) : ℝ) * (1 : ℝ) ^ (m - j - 1)) * c = ((m - j : ℕ) : ℝ) * c := by
      simp
    exact hpow.congr_deriv hval
  exact (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs

private def snocToConsPerm (j : ℕ) : Equiv.Perm (Fin (j + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last j) Fin.castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp
    · simp

/-- Euler's homogeneous function identity at order `j + 1` (`j < m`), contracting the last
slot with `a`: `D^{j+1} f(a)(v_1, ..., v_j, a) = (m - j) D^j f(a)(v_1, ..., v_j)`. -/
theorem euler_iteratedFDeriv_snoc {U : Set E} (hU : IsOpen U) {m j : ℕ} (hjm : j < m)
    {f : E → ℝ} (hf : ContDiffOn ℝ m f U) (hhom : PosHomogeneousOn m f U)
    {a : E} (ha : a ∈ U) (v : Fin j → E) :
    iteratedFDeriv ℝ (j + 1) f a (Fin.snoc v a) =
      ((m - j : ℕ) : ℝ) * iteratedFDeriv ℝ j f a v := by
  have hperm : Fin.snoc v a = (Fin.cons a v) ∘ snocToConsPerm j := by
    ext i
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp [snocToConsPerm]
    · simp [snocToConsPerm]
  rw [hperm, iteratedFDeriv_comp_perm (Nat.succ_le_of_lt hjm) (hf.contDiffAt (hU.mem_nhds ha))]
  exact euler_iteratedFDeriv_cons hU hjm hf hhom ha v

private lemma euler_iteratedFDeriv_padRight_aux {U : Set E} (hU : IsOpen U) {m : ℕ}
    {f : E → ℝ} (hf : ContDiffOn ℝ m f U) (hhom : PosHomogeneousOn m f U)
    {a : E} (ha : a ∈ U) :
    ∀ (r k : ℕ), k + r = m → ∀ (v : Fin k → E),
      iteratedFDeriv ℝ m f a (padRight k m v a) =
        (r ! : ℝ) * iteratedFDeriv ℝ k f a v
  | 0, k, hkr, v => by
    subst hkr
    simp
  | r + 1, k, hkr, v => by
    have hk_lt : k < m := by omega
    have hkr' : (k + 1) + r = m := by omega
    rw [← padRight_snoc v a,
      euler_iteratedFDeriv_padRight_aux hU hf hhom ha r (k + 1) hkr' (Fin.snoc v a),
      euler_iteratedFDeriv_snoc hU hk_lt hf hhom ha v]
    have hsub : m - k = r + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Iterated Euler identity for `k ≤ m`:
`D^k f(a)(v_1, ..., v_k) = (1 / (m - k)!) D^m f(a)(v_1, ..., v_k, a, ..., a)`. -/
theorem euler_iteratedFDeriv_padRight {U : Set E} (hU : IsOpen U) {m k : ℕ} (hkm : k ≤ m)
    {f : E → ℝ} (hf : ContDiffOn ℝ m f U) (hhom : PosHomogeneousOn m f U)
    {a : E} (ha : a ∈ U) (v : Fin k → E) :
    iteratedFDeriv ℝ k f a v =
      ((m - k)! : ℝ)⁻¹ * iteratedFDeriv ℝ m f a (padRight k m v a) := by
  rw [euler_iteratedFDeriv_padRight_aux hU hf hhom ha (m - k) k (Nat.add_sub_of_le hkm) v,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

end Euler

end Papers.arxiv_2107_06526
