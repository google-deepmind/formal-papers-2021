module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2106_02517.Discretization

/-!
# Greedy Angular Synchronization and Reconstruction Error Guarantees

Formalization of Section 4, Algorithm 3, and Appendix C of
*Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical
Inversion of Spectrogram Measurements* (`arXiv:2106.02517`): diagonal amplitude recovery,
greedy frequency-path selection, phase accumulation `α_n` and `τ_n`, trigonometric polynomial
reconstruction `f_e`, and `L²([-π, π])` convergence guarantees.

## Main declarations

* `Papers.arxiv_2106_02517.estAmp`,
  `Papers.arxiv_2106_02517.estAmp_sub_norm_fourierCoeffPi_sq_le`: amplitude estimator
  `a_n = √|A_{n,n}|` and squared magnitude error bound (Eq. (38)).
* `Papers.arxiv_2106_02517.greedyEntrySelection`,
  `Papers.arxiv_2106_02517.greedyEntrySelection_length_le`,
  `Papers.arxiv_2106_02517.greedyEntrySelection_internal_max`: greedy frequency path
  selection (Algorithm 3).
* `Papers.arxiv_2106_02517.alphaEst`, `Papers.arxiv_2106_02517.tauTrue`,
  `Papers.arxiv_2106_02517.cexp_tauTrue_mul_norm_eq`,
  `Papers.arxiv_2106_02517.trigPolyEstimate`: phase synchronization sums
  Eq. (39), Eq. (40), and reconstructed polynomial Eq. (41).
* `Papers.arxiv_2106_02517.largeCoeffSet`,
  `Papers.arxiv_2106_02517.norm_fourierCoeffPi_greedy_ge`,
  `Papers.arxiv_2106_02517.norm_cexp_tauTrue_sub_cexp_alphaEst_le`,
  `Papers.arxiv_2106_02517.intervalL2Sq_fourierProj_sub_trigPolyEstimate_le`,
  `Papers.arxiv_2106_02517.intervalL2Sq_sub_trigPolyEstimate_le`: large-coefficient path
  lower bound, phase error bound, truncated
  Fourier error, and main angular synchronization
  theorem.

## Source correspondence

* `arXiv_main.tex`: Sec 4 (Eqs. (38), (39), (40), (41)); Algorithm 3; App C.

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2106_02517

/-! ### 1. Diagonal Amplitude Estimates and Magnitude Error (Eq. (38)) -/

section AmplitudeError

/-- Estimated Fourier amplitude `a_n = √‖A_{n,n}‖` for `n ∈ [d]_c` (extended by `0`). -/
@[expose] noncomputable def estAmp {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (n : ℤ) : ℝ :=
  if hn : n ∈ centeredRange d then Real.sqrt ‖A ⟨n, hn⟩ ⟨n, hn⟩‖ else 0

/-- Definitional formula for `estAmp`. -/
theorem estAmp_def {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ) (n : ℤ) :
    estAmp A n = if hn : n ∈ centeredRange d then Real.sqrt ‖A ⟨n, hn⟩ ⟨n, hn⟩‖ else 0 := rfl

/-- Evaluation of `estAmp` at `n ∈ centeredRange d`. -/
@[simp]
theorem estAmp_of_mem {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ) {n : ℤ}
    (hn : n ∈ centeredRange d) : estAmp A n = Real.sqrt ‖A ⟨n, hn⟩ ⟨n, hn⟩‖ := by
  simp [estAmp_def, hn]

/-- Evaluation of `estAmp` off `centeredRange d`. -/
@[simp]
theorem estAmp_of_notMem {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ) {n : ℤ}
    (hn : n ∉ centeredRange d) : estAmp A n = 0 := by simp [estAmp_def, hn]

/-- Nonnegativity of `estAmp`. -/
theorem estAmp_nonneg {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ) (n : ℤ) :
    0 ≤ estAmp A n := by rw [estAmp_def]; split_ifs <;> positivity

private lemma abs_estAmp_sq_sub_norm_sq_le {d s γ : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ centeredRange s) :
    |estAmp A n ^ 2 - ‖fourierCoeffPi f n‖ ^ 2| ≤ entrySupNorm N := by
  have hn_d : n ∈ centeredRange d := centeredRange_mono hsd hn
  have hentry := congrFun (congrFun hsetup ⟨n, hn_d⟩) ⟨n, hn_d⟩
  have hband0 : |n - n| ≤ (γ : ℤ) - 1 := by rw [sub_self, abs_zero]; omega
  simp only [bandRestrict_apply, Matrix.of_apply, Matrix.add_apply, hband0, ↓reduceIte,
    dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hn_d, hn] at hentry
  have hnorm_prod : ‖fourierCoeffPi f n * star (fourierCoeffPi f n)‖ =
      ‖fourierCoeffPi f n‖ ^ 2 := by rw [norm_mul, norm_star, sq]
  have hN_le : ‖N ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ ≤ entrySupNorm N := norm_apply_le_entrySupNorm N _ _
  have habs_diff : |‖A ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ - ‖fourierCoeffPi f n‖ ^ 2| ≤ entrySupNorm N := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have h1 : ‖fourierCoeffPi f n‖ ^ 2 ≤ ‖A ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ + ‖N ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ := by
        rw [← hnorm_prod, hentry]; exact norm_add_le _ _
      linarith
    · have hsub : A ⟨n, hn_d⟩ ⟨n, hn_d⟩ =
          fourierCoeffPi f n * star (fourierCoeffPi f n) - N ⟨n, hn_d⟩ ⟨n, hn_d⟩ :=
        eq_sub_of_add_eq hentry.symm
      have h2 : ‖A ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ ≤ ‖fourierCoeffPi f n‖ ^ 2 + ‖N ⟨n, hn_d⟩ ⟨n, hn_d⟩‖ := by
        rw [hsub, ← hnorm_prod]; exact norm_sub_le _ _
      linarith
  rw [estAmp_of_mem A hn_d, Real.sq_sqrt (norm_nonneg _)]
  exact habs_diff

/-- Diagonal magnitude error bound (Eq. (38)): when `T_γ(x̂ x̂^*) = A + N` with `1 ≤ γ`
and `n ∈ [s]_c`, `(a_n - |f̂(n)|)² ≤ 3 ‖N‖_∞`. -/
theorem estAmp_sub_norm_fourierCoeffPi_sq_le {d s γ : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ centeredRange s) :
    (estAmp A n - ‖fourierCoeffPi f n‖) ^ 2 ≤ 3 * entrySupNorm N := by
  have habs_diff := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hn
  set a : ℝ := estAmp A n; set b : ℝ := ‖fourierCoeffPi f n‖
  have ha_nonneg : 0 ≤ a := estAmp_nonneg A n; have hb_nonneg : 0 ≤ b := norm_nonneg _
  have hsq_le : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), show (a - b) ^ 2 = |a - b| * |a - b| by
      rw [← sq, sq_abs]]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  linarith [entrySupNorm_nonneg N]

/-- Absolute amplitude error bound `|a_n - |f̂(n)|| ≤ √(3 ‖N‖_∞)`. -/
theorem abs_estAmp_sub_norm_fourierCoeffPi_le {d s γ : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ centeredRange s) :
    |estAmp A n - ‖fourierCoeffPi f n‖| ≤ Real.sqrt (3 * entrySupNorm N) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (estAmp_sub_norm_fourierCoeffPi_sq_le hd hs hsd hγ1 hsetup hn)

end AmplitudeError

/-! ### 2. Greedy Entry Selection (Algorithm 3) -/

section GreedySelection

private noncomputable def argmaxOnFinset (a : ℤ → ℝ) (S : Finset ℤ) (hS : S.Nonempty) : ℤ :=
  Classical.choose (Finset.exists_mem_eq_sup' hS a)

private lemma argmaxOnFinset_mem (a : ℤ → ℝ) (S : Finset ℤ) (hS : S.Nonempty) :
    argmaxOnFinset a S hS ∈ S := (Classical.choose_spec (Finset.exists_mem_eq_sup' hS a)).1

private lemma le_argmaxOnFinset (a : ℤ → ℝ) {S : Finset ℤ} (hS : S.Nonempty) {m : ℤ}
    (hm : m ∈ S) : a m ≤ a (argmaxOnFinset a S hS) :=
  (Finset.le_sup' a hm).trans_eq (Classical.choose_spec (Finset.exists_mem_eq_sup' hS a)).2

private noncomputable def greedyStep (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ) (hβ : 1 ≤ β) : ℤ :=
  if curr < n then
    argmaxOnFinset a (Finset.Icc (curr + (γ : ℤ) - (β : ℤ)) (curr + (γ : ℤ) - 1))
      (Finset.nonempty_Icc.mpr (by omega))
  else
    argmaxOnFinset a (Finset.Icc (curr - (γ : ℤ) + 1) (curr - (γ : ℤ) + (β : ℤ)))
      (Finset.nonempty_Icc.mpr (by omega))

private lemma greedyStep_mem_of_lt (a : ℤ → ℝ) (γ β : ℕ) {n curr : ℤ} (hβ : 1 ≤ β)
    (hlt : curr < n) :
    greedyStep a γ β n curr hβ ∈ Finset.Icc (curr + (γ : ℤ) - (β : ℤ)) (curr + (γ : ℤ) - 1) := by
  simp only [greedyStep, hlt, ↓reduceIte]; exact argmaxOnFinset_mem a _ _

private lemma greedyStep_mem_of_ge (a : ℤ → ℝ) (γ β : ℕ) {n curr : ℤ} (hβ : 1 ≤ β)
    (hle : ¬ curr < n) :
    greedyStep a γ β n curr hβ ∈ Finset.Icc (curr - (γ : ℤ) + 1) (curr - (γ : ℤ) + (β : ℤ)) := by
  simp only [greedyStep, hle, ↓reduceIte]; exact argmaxOnFinset_mem a _ _

private lemma abs_le_max_abs_of_between {x y c : ℤ} (h1 : x ≤ c ∧ c ≤ y ∨ y ≤ c ∧ c ≤ x) :
    |c| ≤ max |x| |y| := by
  rcases h1 with ⟨hxc, hcy⟩ | ⟨hyc, hcx⟩
  · by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]; exact (hcy.trans (le_abs_self y)).trans (le_max_right _ _)
    · rw [abs_of_neg (by omega)]
      exact ((neg_le_neg hxc).trans (neg_le_abs x)).trans (le_max_left _ _)
  · by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]; exact (hcx.trans (le_abs_self x)).trans (le_max_left _ _)
    · rw [abs_of_neg (by omega)]
      exact ((neg_le_neg hyc).trans (neg_le_abs y)).trans (le_max_right _ _)

private lemma greedyStep_props (a : ℤ → ℝ) {γ β : ℕ} {n curr : ℤ}
    (h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - curr|) :
    let nxt := greedyStep a γ β n curr h.1
    (n - nxt).natAbs + (γ - β) ≤ (n - curr).natAbs ∧ |nxt - curr| ≤ (γ : ℤ) - 1 ∧
      |nxt| ≤ max |curr| |n| := by
  dsimp only; have hγ := h.2.2; rw [le_abs] at hγ
  by_cases hlt : curr < n
  · have hmem := greedyStep_mem_of_lt a γ β h.1 hlt; rw [Finset.mem_Icc] at hmem
    refine ⟨by omega, ?_, abs_le_max_abs_of_between (.inl ⟨by omega, by omega⟩)⟩; rw [abs_le]; omega
  · have hmem := greedyStep_mem_of_ge a γ β h.1 hlt; rw [Finset.mem_Icc] at hmem
    refine ⟨by omega, ?_, abs_le_max_abs_of_between (.inr ⟨by omega, by omega⟩)⟩; rw [abs_le]; omega

private noncomputable def greedyLoop (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ) : List ℤ :=
  if h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - curr| then
    curr :: greedyLoop a γ β n (greedyStep a γ β n curr h.1)
  else [curr, n]
termination_by (n - curr).natAbs
decreasing_by have hp := (greedyStep_props a h).1; omega

private lemma greedyLoop_eq_cons (a : ℤ → ℝ) {γ β : ℕ} {n curr : ℤ}
    (h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - curr|) :
    greedyLoop a γ β n curr = curr :: greedyLoop a γ β n (greedyStep a γ β n curr h.1) := by
  rw [greedyLoop]; simp [h]

private lemma greedyLoop_eq_pair (a : ℤ → ℝ) {γ β : ℕ} {n curr : ℤ}
    (h : ¬ (1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - curr|)) :
    greedyLoop a γ β n curr = [curr, n] := by rw [greedyLoop]; simp [h]

/-- Greedy entry selection path `{n_ℓ}_{ℓ=0}^b` from `n₀ = argmax_{m ∈ [s]_c} a_m` to `n_b = n`
(Algorithm 3). -/
noncomputable def greedyEntrySelection (a : ℤ → ℝ) (s γ β : ℕ) (n : ℤ) : List ℤ :=
  greedyLoop a γ β n (argmaxOnFinset a (centeredRange s) (centeredRange_nonempty s))

private lemma greedyLoop_head? (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ) :
    (greedyLoop a γ β n curr).head? = some curr := by
  by_cases h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - curr|
  · rw [greedyLoop_eq_cons a h]; rfl
  · rw [greedyLoop_eq_pair a h]; rfl

private lemma greedyLoop_getElem_zero (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ)
    (h0 : 0 < (greedyLoop a γ β n curr).length) :
    (greedyLoop a γ β n curr)[0]'h0 = curr := by
  obtain ⟨xs, hxs⟩ := List.head?_eq_some_iff.mp (greedyLoop_head? a γ β n curr); simp [hxs]

private lemma greedyLoop_rec (a : ℤ → ℝ) (γ β : ℕ) (n : ℤ) (P : ℤ → List ℤ → Prop)
    (hbase : ∀ c, ¬ (1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - c|) → P c [c, n])
    (hstep : ∀ c (h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - c|),
      P (greedyStep a γ β n c h.1) (greedyLoop a γ β n (greedyStep a γ β n c h.1)) →
      P c (c :: greedyLoop a γ β n (greedyStep a γ β n c h.1)))
    (curr : ℤ) : P curr (greedyLoop a γ β n curr) := by
  suffices h : ∀ k : ℕ, ∀ c : ℤ, (n - c).natAbs ≤ k → P c (greedyLoop a γ β n c) from
    h _ curr le_rfl
  intro k; induction k with
  | zero => intro c hc; by_cases h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - c|
            · have := le_abs.mp h.2.2; exfalso; omega
            · rw [greedyLoop_eq_pair a h]; exact hbase c h
  | succ k ih => intro c hc; by_cases h : 1 ≤ β ∧ 2 * β ≤ γ ∧ (γ : ℤ) ≤ |n - c|
                 · rw [greedyLoop_eq_cons a h]; have hp := (greedyStep_props a h).1
                   exact hstep c h (ih _ (by omega))
                 · rw [greedyLoop_eq_pair a h]; exact hbase c h

private lemma greedyLoop_getLast? (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ) :
    (greedyLoop a γ β n curr).getLast? = some n :=
  greedyLoop_rec a γ β n (fun _ xs ↦ xs.getLast? = some n) (fun _ _ ↦ rfl)
    (fun c h ih ↦ by
      have hne : greedyLoop a γ β n (greedyStep a γ β n c h.1) ≠ [] := by
        intro hemp; have := greedyLoop_head? a γ β n (greedyStep a γ β n c h.1); simp [hemp] at this
      rwa [List.getLast?_cons_of_ne_nil hne]) curr

private lemma greedyLoop_mem_centeredRange {s : ℕ} (a : ℤ → ℝ) (γ β : ℕ) {n curr : ℤ}
    (hn : n ∈ centeredRange s) (hcurr : curr ∈ centeredRange s) {u : ℤ}
    (hu : u ∈ greedyLoop a γ β n curr) : u ∈ centeredRange s :=
  greedyLoop_rec a γ β n (fun c xs ↦ c ∈ centeredRange s → u ∈ xs → u ∈ centeredRange s)
    (fun _ _ hcs hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption)
    (fun c h ih hcs hm ↦ by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hcs
      · obtain ⟨_, _, habs⟩ := greedyStep_props a h; rw [mem_centeredRange_iff] at hn hcs
        exact ih (mem_centeredRange_iff.mpr
          (abs_le.mp (habs.trans (max_le (abs_le.mpr hcs) (abs_le.mpr hn))))) hm) curr hcurr hu

private lemma greedyLoop_length_le (a : ℤ → ℝ) (γ β : ℕ) (n curr : ℤ) :
    (greedyLoop a γ β n curr).length ≤ (n - curr).natAbs / (γ - β) + 2 :=
  greedyLoop_rec a γ β n (fun c xs ↦ xs.length ≤ (n - c).natAbs / (γ - β) + 2) (fun _ _ ↦ by simp)
    (fun c h ih ↦ by
      rw [List.length_cons]
      have hdiv : (n - greedyStep a γ β n c h.1).natAbs / (γ - β) + 1 ≤
          (n - c).natAbs / (γ - β) := by
        rw [← Nat.add_div_right _ (by omega : 0 < γ - β)]
        exact Nat.div_le_div_right (greedyStep_props a h).1
      omega) curr

private lemma greedyLoop_length_sub_one_mul_le (a : ℤ → ℝ) {γ β : ℕ} (hβ : 1 ≤ β)
    (hβγ : 2 * β ≤ γ) (n curr : ℤ) :
    ((greedyLoop a γ β n curr).length - 1) * γ ≤ max γ (2 * (n - curr).natAbs) :=
  greedyLoop_rec a γ β n
    (fun c xs ↦ (xs.length - 1) * γ ≤ max γ (2 * (n - c).natAbs))
    (fun _ _ ↦ by simp)
    (fun c h ih ↦ by
      have hne : greedyLoop a γ β n (greedyStep a γ β n c h.1) ≠ [] := by
        intro hemp
        have := greedyLoop_head? a γ β n (greedyStep a γ β n c h.1)
        simp [hemp] at this
      have hpos : 1 ≤ (greedyLoop a γ β n (greedyStep a γ β n c h.1)).length :=
        List.length_pos_of_ne_nil hne
      have hlen_eq :
          (c :: greedyLoop a γ β n (greedyStep a γ β n c h.1)).length - 1 =
            ((greedyLoop a γ β n (greedyStep a γ β n c h.1)).length - 1) + 1 := by
        rw [List.length_cons]; omega
      rw [hlen_eq, Nat.add_mul, one_mul]
      have hp := (greedyStep_props a h).1
      have hγ_le : γ ≤ (n - c).natAbs := by
        have := le_abs.mp h.2.2; omega
      omega) curr

private lemma greedyLoop_adj_diff_le (a : ℤ → ℝ) {γ β : ℕ} (hβ : 1 ≤ β) (hβγ : 2 * β ≤ γ)
    (n curr : ℤ) {ℓ : ℕ} (hℓ : ℓ + 1 < (greedyLoop a γ β n curr).length) :
    |(greedyLoop a γ β n curr)[ℓ + 1] - (greedyLoop a γ β n curr)[ℓ]| ≤ (γ : ℤ) - 1 :=
  greedyLoop_rec a γ β n
    (fun _ xs ↦ ∀ {ℓ : ℕ} (hℓ : ℓ + 1 < xs.length),
      |(xs[ℓ + 1]'hℓ) - (xs[ℓ]'(by omega))| ≤ (γ : ℤ) - 1)
    (fun c h {ℓ} hℓ' ↦ by
      simp only [List.length_cons, List.length_nil] at hℓ'; obtain rfl : ℓ = 0 := by omega
      have hγ : ¬ ((γ : ℤ) ≤ |n - c|) := fun hγ ↦ h ⟨hβ, hβγ, hγ⟩; rw [not_le, abs_lt] at hγ
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [abs_le]; omega)
    (fun c h ih {ℓ} hℓ' ↦ by
      cases ℓ with
      | zero => simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [greedyLoop_getElem_zero]; exact (greedyStep_props a h).2.1
      | succ ℓ' => simp only [List.length_cons, Nat.add_lt_add_iff_right] at hℓ'
                   simpa only [List.getElem_cons_succ] using ih hℓ') curr hℓ

private lemma fourierWindow_subset_Icc_of_shift (L : ℤ) (β : ℕ) :
    fourierWindow β (L + ((β / 2 : ℕ) : ℤ)) ⊆ Finset.Icc L (L + (β : ℤ) - 1) := by
  intro m hm; rw [mem_fourierWindow_iff] at hm
  have h1 := le_abs_self (m - (L + ((β / 2 : ℕ) : ℤ)))
  have h2 := neg_le_abs (m - (L + ((β / 2 : ℕ) : ℤ)))
  rw [Finset.mem_Icc]; omega

private lemma greedyLoop_internal_max {s : ℕ} (a : ℤ → ℝ) (γ β : ℕ) {n curr : ℤ}
    (hn : n ∈ centeredRange s) (hcurr : curr ∈ centeredRange s) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 < (greedyLoop a γ β n curr).length) :
    ∃ c : ℤ, c ∈ centeredRange s ∧ |c| ≤ max |curr| |n| ∧
      ∀ m ∈ fourierWindow β c, m ∈ centeredRange s ∧ a m ≤ a ((greedyLoop a γ β n curr)[ℓ]) :=
  greedyLoop_rec a γ β n
    (fun cur xs ↦ cur ∈ centeredRange s → ∀ {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ + 1 < xs.length),
      ∃ c : ℤ, c ∈ centeredRange s ∧ |c| ≤ max |cur| |n| ∧
        ∀ m ∈ fourierWindow β c, m ∈ centeredRange s ∧ a m ≤ a (xs[ℓ]'(by omega)))
    (fun _ _ _ {ℓ} _ hℓ2' ↦ by simp at hℓ2'; omega)
    (fun cur h ih hcs {ℓ} hℓ1' hℓ2' ↦ by
      obtain ⟨_, _, habs⟩ := greedyStep_props a h; rw [mem_centeredRange_iff] at hn hcs
      have hnxt_mem : greedyStep a γ β n cur h.1 ∈ centeredRange s :=
        mem_centeredRange_iff.mpr
          (abs_le.mp (habs.trans (max_le (abs_le.mpr hcs) (abs_le.mpr hn))))
      have hγ' := le_abs.mp h.2.2
      rcases Nat.eq_or_lt_of_le hℓ1' with rfl | hℓgt
      · simp only [List.getElem_cons_succ]; rw [greedyLoop_getElem_zero]
        by_cases hlt : cur < n
        · have hmem := greedyStep_mem_of_lt a γ β h.1 hlt; rw [Finset.mem_Icc] at hmem
          refine ⟨cur + (γ : ℤ) - (β : ℤ) + ((β / 2 : ℕ) : ℤ),
            mem_centeredRange_iff.mpr ⟨by omega, by omega⟩,
            abs_le_max_abs_of_between (.inl ⟨by omega, by omega⟩), fun m hm ↦ ?_⟩
          have hmIcc := fourierWindow_subset_Icc_of_shift (cur + (γ : ℤ) - (β : ℤ)) β hm
          rw [Finset.mem_Icc] at hmIcc; simp only [greedyStep, hlt, ite_true]
          exact ⟨mem_centeredRange_iff.mpr ⟨by omega, by omega⟩,
            le_argmaxOnFinset a _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
        · have hmem := greedyStep_mem_of_ge a γ β h.1 hlt; rw [Finset.mem_Icc] at hmem
          refine ⟨cur - (γ : ℤ) + 1 + ((β / 2 : ℕ) : ℤ),
            mem_centeredRange_iff.mpr ⟨by omega, by omega⟩,
            abs_le_max_abs_of_between (.inr ⟨by omega, by omega⟩), fun m hm ↦ ?_⟩
          have hmIcc := fourierWindow_subset_Icc_of_shift (cur - (γ : ℤ) + 1) β hm
          rw [Finset.mem_Icc] at hmIcc; simp only [greedyStep, hlt, ite_false]
          exact ⟨mem_centeredRange_iff.mpr ⟨by omega, by omega⟩,
            le_argmaxOnFinset a _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
      · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hℓ2'
        obtain ⟨c, hc_mem, hc_abs, hc_max⟩ := ih hnxt_mem (by omega) hℓ2'
        refine ⟨c, hc_mem, hc_abs.trans (max_le habs (le_max_right _ _)), fun m hm ↦ ?_⟩
        simpa only [List.getElem_cons_succ] using hc_max m hm) curr hcurr hℓ1 hℓ2

/-- Head of `greedyEntrySelection` is a global maximizer `n₀ ∈ [s]_c` of `a` on `[s]_c`. -/
theorem greedyEntrySelection_head? (a : ℤ → ℝ) (s γ β : ℕ) (n : ℤ) :
    ∃ n₀ ∈ centeredRange s, (∀ m ∈ centeredRange s, a m ≤ a n₀) ∧
      (greedyEntrySelection a s γ β n).head? = some n₀ :=
  ⟨argmaxOnFinset a (centeredRange s) (centeredRange_nonempty s),
    argmaxOnFinset_mem a (centeredRange s) (centeredRange_nonempty s),
    fun _ hm ↦ le_argmaxOnFinset a (centeredRange_nonempty s) hm, greedyLoop_head? a γ β n _⟩

/-- Last element of `greedyEntrySelection` is the target frequency `n`. -/
theorem greedyEntrySelection_getLast? (a : ℤ → ℝ) (s γ β : ℕ) (n : ℤ) :
    (greedyEntrySelection a s γ β n).getLast? = some n := greedyLoop_getLast? a γ β n _

/-- Every node in `greedyEntrySelection` remains in `[s]_c`. -/
theorem greedyEntrySelection_mem_centeredRange (a : ℤ → ℝ) {s γ β : ℕ} {n : ℤ}
    (hn : n ∈ centeredRange s) {u : ℤ} (hu : u ∈ greedyEntrySelection a s γ β n) :
    u ∈ centeredRange s :=
  greedyLoop_mem_centeredRange a γ β hn
    (argmaxOnFinset_mem a (centeredRange s) (centeredRange_nonempty s)) hu

/-- Path length bound `seq.length ≤ d / (γ - β) + 2` for `s ≤ d`
(Algorithm 3). -/
theorem greedyEntrySelection_length_le (a : ℤ → ℝ) {d s γ β : ℕ} (hsd : s ≤ d) {n : ℤ}
    (hn : n ∈ centeredRange s) :
    (greedyEntrySelection a s γ β n).length ≤ d / (γ - β) + 2 := by
  have hn0 := centeredRange_mono hsd (argmaxOnFinset_mem a _ (centeredRange_nonempty s))
  have hnd := centeredRange_mono hsd hn; rw [mem_centeredRange_iff] at hn0 hnd
  have hdist : (n - argmaxOnFinset a (centeredRange s) (centeredRange_nonempty s)).natAbs ≤ d := by
    omega
  exact (greedyLoop_length_le a γ β n _).trans (Nat.add_le_add_right (Nat.div_le_div_right hdist) 2)

/-- Every consecutive pair in `greedyEntrySelection` has separation `|n_{ℓ+1} - n_ℓ| ≤ γ - 1`. -/
theorem greedyEntrySelection_adj_diff_le (a : ℤ → ℝ) {s γ β : ℕ} (hβ : 1 ≤ β) (hβγ : 2 * β ≤ γ)
    (n : ℤ) {ℓ : ℕ} (hℓ : ℓ + 1 < (greedyEntrySelection a s γ β n).length) :
    |(greedyEntrySelection a s γ β n)[ℓ + 1] - (greedyEntrySelection a s γ β n)[ℓ]| ≤ (γ : ℤ) - 1 :=
  greedyLoop_adj_diff_le a hβ hβγ n _ hℓ

/-- Every internal greedy node `n_ℓ` (`1 ≤ ℓ`, `ℓ + 1 < length`) maximizes `a` over a window
`fourierWindow β c` with `c ∈ [s]_c` and `|c| ≤ max |n₀| |n|`. -/
theorem greedyEntrySelection_internal_max (a : ℤ → ℝ) {s γ β : ℕ} {n : ℤ}
    (hn : n ∈ centeredRange s) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ2 : ℓ + 1 < (greedyEntrySelection a s γ β n).length) :
    ∃ n₀ ∈ centeredRange s, (∀ m ∈ centeredRange s, a m ≤ a n₀) ∧
      (greedyEntrySelection a s γ β n).head? = some n₀ ∧
      ∃ c : ℤ, c ∈ centeredRange s ∧ |c| ≤ max |n₀| |n| ∧
        ∀ m ∈ fourierWindow β c, m ∈ centeredRange s ∧
          a m ≤ a ((greedyEntrySelection a s γ β n)[ℓ]) := by
  let n₀ := argmaxOnFinset a (centeredRange s) (centeredRange_nonempty s)
  have hn₀ := argmaxOnFinset_mem a (centeredRange s) (centeredRange_nonempty s)
  obtain ⟨c, hc_mem, hc_abs, hc_max⟩ := greedyLoop_internal_max a γ β hn hn₀ hℓ1 hℓ2
  exact ⟨n₀, hn₀, fun _ hm ↦ le_argmaxOnFinset a (centeredRange_nonempty s) hm,
    greedyLoop_head? a γ β n n₀, c, hc_mem, hc_abs, hc_max⟩

/-- The head element `(greedyEntrySelection a s γ β n).head?` is independent of `n`. -/
theorem greedyEntrySelection_head?_indep (a : ℤ → ℝ) (s γ β : ℕ) (n₁ n₂ : ℤ) :
    (greedyEntrySelection a s γ β n₁).head? = (greedyEntrySelection a s γ β n₂).head? := by
  simp only [greedyEntrySelection, greedyLoop_head?]

/-- When `¬ (1 ≤ β ∧ 2 * β ≤ γ)`, `greedyEntrySelection` terminates immediately in `[n₀, n]`,
where `n₀` is the head element of `greedyEntrySelection`. -/
theorem greedyEntrySelection_eq_pair_of_not_le (a : ℤ → ℝ) (s γ β : ℕ)
    (h : ¬ (1 ≤ β ∧ 2 * β ≤ γ)) (n n₀ : ℤ)
    (hhead : (greedyEntrySelection a s γ β n).head? = some n₀) :
    greedyEntrySelection a s γ β n = [n₀, n] := by
  rw [greedyEntrySelection, greedyLoop_eq_pair a (fun h' ↦ h ⟨h'.1, h'.2.1⟩)] at hhead ⊢
  simp only [List.head?_cons, Option.some.injEq] at hhead
  rw [hhead]

end GreedySelection

/-! ### 3. Phase Estimates (Eq. (39), Eq. (40), Eq. (41)) -/

section PhaseEstimates

/-- Accumulated empirical phase `α_n = ∑_{ℓ=0}^{b-1} arg(A_{n_{ℓ+1}, n_ℓ})` (Eq. (39)). -/
@[expose] noncomputable def alphaEst {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) : List ℤ → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest =>
    (if h : u ∈ centeredRange d ∧ v ∈ centeredRange d then
      Complex.arg (A ⟨v, h.2⟩ ⟨u, h.1⟩) else 0) + alphaEst A (v :: rest)

@[simp] theorem alphaEst_nil {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ) :
    alphaEst A [] = 0 := rfl

@[simp] theorem alphaEst_singleton {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ)
    (u : ℤ) : alphaEst A [u] = 0 := rfl

@[simp] theorem alphaEst_cons_cons {d : ℕ} (A : Matrix (centeredRange d) (centeredRange d) ℂ)
    (u v : ℤ) (rest : List ℤ) :
    alphaEst A (u :: v :: rest) =
      (if h : u ∈ centeredRange d ∧ v ∈ centeredRange d then
        Complex.arg (A ⟨v, h.2⟩ ⟨u, h.1⟩) else 0) + alphaEst A (v :: rest) := rfl

/-- Accumulated true relative phase `τ_n = ∑_{ℓ=0}^{b-1} arg(f̂(n_{ℓ+1}) * star(f̂(n_ℓ)))`
(Eq. (40)). -/
@[expose] noncomputable def tauTrue (f : ℝ → ℂ) : List ℤ → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest =>
    Complex.arg (fourierCoeffPi f v * star (fourierCoeffPi f u)) + tauTrue f (v :: rest)

@[simp] theorem tauTrue_nil (f : ℝ → ℂ) : tauTrue f [] = 0 := rfl

@[simp] theorem tauTrue_singleton (f : ℝ → ℂ) (u : ℤ) : tauTrue f [u] = 0 := rfl

@[simp] theorem tauTrue_cons_cons (f : ℝ → ℂ) (u v : ℤ) (rest : List ℤ) :
    tauTrue f (u :: v :: rest) =
      Complex.arg (fourierCoeffPi f v * star (fourierCoeffPi f u)) + tauTrue f (v :: rest) := rfl

private lemma cexp_I_arg_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * Complex.arg z) = z / (‖z‖ : ℂ) := by
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact eq_div_of_mul_eq hnorm_ne (by simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I z)

private lemma cexp_neg_I_arg_eq_star_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (-Complex.I * Complex.arg z) = star z / (‖z‖ : ℂ) := by
  have hconj := congrArg (starRingEnd ℂ) (cexp_I_arg_eq_div_norm hz)
  rw [← Complex.exp_conj, map_div₀] at hconj; simpa using hconj

private lemma cexp_I_arg_mul_star_eq {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    Complex.exp (Complex.I * Complex.arg (w * star z)) =
      Complex.exp (Complex.I * (Complex.arg w - Complex.arg z)) := by
  have hwz : w * star z ≠ 0 := mul_ne_zero hw (star_ne_zero.mpr hz)
  have harg : Complex.I * (Complex.arg w - Complex.arg z) =
      Complex.I * Complex.arg w + (-Complex.I * Complex.arg z) := by ring
  rw [cexp_I_arg_eq_div_norm hwz, harg, Complex.exp_add, cexp_I_arg_eq_div_norm hw,
    cexp_neg_I_arg_eq_star_div_norm hz, div_mul_div_comm, norm_mul, norm_star, Complex.ofReal_mul]

private lemma cexp_I_tauTrue_eq (f : ℝ → ℂ) :
    ∀ (seq : List ℤ) {n₀ n : ℤ},
      seq.head? = some n₀ → seq.getLast? = some n → (∀ u ∈ seq, fourierCoeffPi f u ≠ 0) →
      Complex.exp (Complex.I * tauTrue f seq) =
        Complex.exp (Complex.I * (Complex.arg (fourierCoeffPi f n) -
          Complex.arg (fourierCoeffPi f n₀)))
  | [], _, _, hhead, _, _ => by simp at hhead
  | [u], n₀, n, hhead, hlast, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead; subst hlast; simp
  | u :: v :: rest, n₀, n, hhead, hlast, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil v rest)] at hlast
    rw [tauTrue_cons_cons, Complex.ofReal_add, mul_add, Complex.exp_add,
      cexp_I_arg_mul_star_eq (hne v (by simp)) (hne u (by simp)),
      cexp_I_tauTrue_eq f (v :: rest) rfl hlast fun w hw ↦ hne w (List.mem_cons_of_mem _ hw),
      ← Complex.exp_add]
    congr 1; ring

/-- Telescoping phase identity `exp(-i θ₀) f̂(n) = |f̂(n)| exp(i τ_n)` when every coefficient along
`seq` is nonzero. -/
theorem cexp_tauTrue_mul_norm_eq (f : ℝ → ℂ) {seq : List ℤ} {n₀ n : ℤ}
    (hhead : seq.head? = some n₀) (hlast : seq.getLast? = some n)
    (hne : ∀ u ∈ seq, fourierCoeffPi f u ≠ 0) :
    Complex.exp (-Complex.I * Complex.arg (fourierCoeffPi f n₀)) * fourierCoeffPi f n =
      (‖fourierCoeffPi f n‖ : ℂ) * Complex.exp (Complex.I * tauTrue f seq) := by
  rw [cexp_I_tauTrue_eq f seq hhead hlast hne]
  have hpolar : (‖fourierCoeffPi f n‖ : ℂ) *
      Complex.exp (Complex.I * Complex.arg (fourierCoeffPi f n)) = fourierCoeffPi f n := by
    simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I (fourierCoeffPi f n)
  calc Complex.exp (-Complex.I * Complex.arg (fourierCoeffPi f n₀)) * fourierCoeffPi f n
      = Complex.exp (-Complex.I * Complex.arg (fourierCoeffPi f n₀)) *
          ((‖fourierCoeffPi f n‖ : ℂ) *
            Complex.exp (Complex.I * Complex.arg (fourierCoeffPi f n))) := by rw [hpolar]
    _ = (‖fourierCoeffPi f n‖ : ℂ) *
          (Complex.exp (Complex.I * Complex.arg (fourierCoeffPi f n)) *
            Complex.exp (-Complex.I * Complex.arg (fourierCoeffPi f n₀))) := by ring
    _ = (‖fourierCoeffPi f n‖ : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (fourierCoeffPi f n) -
            Complex.arg (fourierCoeffPi f n₀))) := by rw [← Complex.exp_add]; congr 2; ring

/-- Reconstructed trigonometric polynomial `f_e(x) = ∑_{n ∈ [s]_c} a_n exp(i α_n) exp(i n x)`
(Eq. (41)). -/
@[expose] noncomputable def trigPolyEstimate {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (s γ β : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ centeredRange s, (estAmp A n : ℂ) *
    Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n)) *
    Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Definitional formula for `trigPolyEstimate`. -/
theorem trigPolyEstimate_def {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (s γ β : ℕ) :
    trigPolyEstimate A s γ β = fun (x : ℝ) ↦ ∑ n ∈ centeredRange s, (estAmp A n : ℂ) *
      Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n)) *
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := rfl

/-- Pointwise evaluation of `trigPolyEstimate`. -/
@[simp] theorem trigPolyEstimate_apply {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (s γ β : ℕ) (x : ℝ) :
    trigPolyEstimate A s γ β x = ∑ n ∈ centeredRange s, (estAmp A n : ℂ) *
      Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n)) *
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := rfl

/-- Continuity of `trigPolyEstimate`. -/
theorem trigPolyEstimate_continuous {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (s γ β : ℕ) :
    Continuous (trigPolyEstimate A s γ β) := by rw [trigPolyEstimate_def]; fun_prop

end PhaseEstimates

/-! ### 4. Large Coefficients, Phase Error, and Convergence Theorems -/

section ConvergenceTheorems

/-- Set `L_f` of frequencies in `[s]_c` with large Fourier coefficients
`48 ‖N‖_∞ ≤ |f̂(n)|²` (Eq. (42)). -/
@[expose] noncomputable def largeCoeffSet {d : ℕ} (f : ℝ → ℂ) (s : ℕ)
    (N : Matrix (centeredRange d) (centeredRange d) ℂ) : Finset ℤ :=
  (centeredRange s).filter fun n ↦ 48 * entrySupNorm N ≤ ‖fourierCoeffPi f n‖ ^ 2

/-- Membership characterization for `largeCoeffSet`. -/
@[simp] theorem mem_largeCoeffSet_iff {d : ℕ} {f : ℝ → ℂ} {s : ℕ}
    {N : Matrix (centeredRange d) (centeredRange d) ℂ} {n : ℤ} :
    n ∈ largeCoeffSet f s N ↔
      n ∈ centeredRange s ∧ 48 * entrySupNorm N ≤ ‖fourierCoeffPi f n‖ ^ 2 := by
  simp [largeCoeffSet]

private lemma norm_sq_fourierCoeffPi_greedy_ge {d s γ β : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} (hf_decay : hasFourierDecay β f)
    {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ largeCoeffSet f s N)
    {u : ℤ} (hu : u ∈ greedyEntrySelection (estAmp A) s γ β n) :
    ‖fourierCoeffPi f n‖ ^ 2 / 2 ≤ ‖fourierCoeffPi f u‖ ^ 2 := by
  obtain ⟨hn_s, h48⟩ := mem_largeCoeffSet_iff.mp hn
  have hM := entrySupNorm_nonneg N
  have herr_fn := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hn_s
  obtain ⟨n₀, hn₀_s, hn₀_max, hhead⟩ := greedyEntrySelection_head? (estAmp A) s γ β n
  have herr_n₀ := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hn₀_s
  have han₀_sq : estAmp A n ^ 2 ≤ estAmp A n₀ ^ 2 :=
    pow_le_pow_left₀ (estAmp_nonneg A n) (hn₀_max n hn_s) 2
  have hfn₀_sq : ‖fourierCoeffPi f n‖ ^ 2 - 2 * entrySupNorm N ≤ ‖fourierCoeffPi f n₀‖ ^ 2 := by
    rw [abs_le] at herr_fn herr_n₀; linarith
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_iff_getElem.mp hu
  set seq := greedyEntrySelection (estAmp A) s γ β n
  rcases Nat.eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ1
  · obtain ⟨xs, hxs⟩ := List.head?_eq_some_iff.mp hhead
    have h0 : seq[0] = n₀ := by simp [seq, hxs]
    rw [h0]; linarith
  · rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hℓ) with hℓ2 | hℓ_last
    · obtain ⟨n₀', _, _, hhead', c, _, hc_abs, hc_max⟩ :=
        greedyEntrySelection_internal_max (estAmp A) hn_s hℓ1 hℓ2
      have hn₀'_eq : n₀' = n₀ := Option.some.inj (hhead'.symm.trans hhead)
      rw [hn₀'_eq] at hc_abs
      have hu_s := greedyEntrySelection_mem_centeredRange (estAmp A) hn_s (List.getElem_mem hℓ)
      have herr_u := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hu_s
      have hcase : ‖fourierCoeffPi f n‖ ^ 2 - 4 * entrySupNorm N ≤
          ‖fourierCoeffPi f seq[ℓ]‖ ^ 2 := by
        rcases le_max_iff.mp hc_abs with hle | hle
        · obtain ⟨m, hm_win, hm_ge⟩ := exists_mem_fourierWindow_ge_of_hasFourierDecay hf_decay hle
          obtain ⟨hm_s, hm_le⟩ := hc_max m hm_win
          change estAmp A m ≤ estAmp A seq[ℓ] at hm_le
          have hm_sq_le : estAmp A m ^ 2 ≤ estAmp A seq[ℓ] ^ 2 :=
            pow_le_pow_left₀ (estAmp_nonneg A m) hm_le 2
          have herr_m := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hm_s
          have hfn₀_m : ‖fourierCoeffPi f n₀‖ ^ 2 ≤ ‖fourierCoeffPi f m‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hm_ge 2
          rw [abs_le] at herr_u herr_m; linarith
        · obtain ⟨m, hm_win, hm_ge⟩ := exists_mem_fourierWindow_ge_of_hasFourierDecay hf_decay hle
          obtain ⟨hm_s, hm_le⟩ := hc_max m hm_win
          change estAmp A m ≤ estAmp A seq[ℓ] at hm_le
          have hm_sq_le : estAmp A m ^ 2 ≤ estAmp A seq[ℓ] ^ 2 :=
            pow_le_pow_left₀ (estAmp_nonneg A m) hm_le 2
          have herr_m := abs_estAmp_sq_sub_norm_sq_le hd hs hsd hγ1 hsetup hm_s
          have hfn_m : ‖fourierCoeffPi f n‖ ^ 2 ≤ ‖fourierCoeffPi f m‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hm_ge 2
          rw [abs_le] at herr_u herr_m; linarith
      linarith
    · have hlast := greedyEntrySelection_getLast? (estAmp A) s γ β n
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
        Option.some.injEq, List.getLast_eq_getElem] at hlast
      have hlast_eq : seq[ℓ] = n :=
        (by congr 1; omega : seq[seq.length - 1] = seq[ℓ]).symm.trans hlast
      rw [hlast_eq]; linarith

/-- Lower bound `|f̂(u)| ≥ |f̂(n)| / 2` along the entire greedy path when `n ∈ L_f`. -/
theorem norm_fourierCoeffPi_greedy_ge {d s γ β : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} (hf_decay : hasFourierDecay β f)
    {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ largeCoeffSet f s N)
    {u : ℤ} (hu : u ∈ greedyEntrySelection (estAmp A) s γ β n) :
    ‖fourierCoeffPi f n‖ / 2 ≤ ‖fourierCoeffPi f u‖ := by
  have hsq := norm_sq_fourierCoeffPi_greedy_ge hd hs hsd hγ1 hf_decay hsetup hn hu
  have hquarter : (‖fourierCoeffPi f n‖ / 2) ^ 2 ≤ ‖fourierCoeffPi f u‖ ^ 2 := by
    have hnn := sq_nonneg ‖fourierCoeffPi f n‖; linarith
  nlinarith [norm_nonneg (fourierCoeffPi f n), norm_nonneg (fourierCoeffPi f u)]

private lemma norm_unit_vec_sub_le {t a' : ℂ} {η : ℝ} (ht : t ≠ 0) (hdiff : ‖a' - t‖ ≤ η)
    (hη : η ≤ ‖t‖ / 2) : ‖a' / (‖a'‖ : ℂ) - t / (‖t‖ : ℂ)‖ ≤ 2 * η / ‖t‖ := by
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have ha'_lower : ‖t‖ / 2 ≤ ‖a'‖ := by
    linarith [show ‖t‖ ≤ ‖a'‖ + ‖a' - t‖ by simpa [sub_sub_cancel] using norm_sub_le a' (a' - t)]
  have ha'_pos : 0 < ‖a'‖ := by linarith
  have hdecomp : a' / (‖a'‖ : ℂ) - t / (‖t‖ : ℂ) =
      (a' - t) / (‖t‖ : ℂ) + (a' / (‖a'‖ : ℂ)) * (((‖t‖ - ‖a'‖ : ℝ) : ℂ) / (‖t‖ : ℂ)) := by
    rw [Complex.ofReal_sub]
    field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne', Complex.ofReal_ne_zero.mpr ha'_pos.ne']; ring
  have hnorm_diff : |‖t‖ - ‖a'‖| ≤ η := (abs_norm_sub_norm_le t a').trans (by rwa [norm_sub_rev])
  calc ‖a' / (‖a'‖ : ℂ) - t / (‖t‖ : ℂ)‖
      ≤ ‖(a' - t) / (‖t‖ : ℂ)‖ +
          ‖(a' / (‖a'‖ : ℂ)) * (((‖t‖ - ‖a'‖ : ℝ) : ℂ) / (‖t‖ : ℂ))‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = ‖a' - t‖ / ‖t‖ + 1 * (|‖t‖ - ‖a'‖| / ‖t‖) := by
        rw [norm_div, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ha'_pos, abs_of_pos ht_pos, div_self ha'_pos.ne']
    _ ≤ η / ‖t‖ + 1 * (η / ‖t‖) := by gcongr
    _ = 2 * η / ‖t‖ := by ring

private lemma norm_cexp_tauTrue_sub_cexp_alphaEst_aux {d s γ : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {r : ℝ} (hr_pos : 0 < r) (h48 : 48 * entrySupNorm N ≤ r ^ 2) :
    ∀ (seq : List ℤ), (∀ u ∈ seq, u ∈ centeredRange s) →
      (∀ u ∈ seq, r ^ 2 / 2 ≤ ‖fourierCoeffPi f u‖ ^ 2) →
      (∀ {ℓ : ℕ} (hℓ : ℓ + 1 < seq.length),
        |(seq[ℓ + 1]'hℓ) - (seq[ℓ]'(by omega))| ≤ (γ : ℤ) - 1) →
      ‖Complex.exp (Complex.I * tauTrue f seq) - Complex.exp (Complex.I * alphaEst A seq)‖ ≤
        ((seq.length - 1 : ℕ) : ℝ) * (4 * entrySupNorm N / r ^ 2)
  | [], _, _, _ => by simp
  | [u], _, _, _ => by simp
  | u :: v :: rest, hmem_s, hbig, hadj => by
    have hu_s := hmem_s u (by simp); have hv_s := hmem_s v (by simp)
    have hu_d := centeredRange_mono hsd hu_s; have hv_d := centeredRange_mono hsd hv_s
    have hu_big := hbig u (by simp); have hv_big := hbig v (by simp)
    have hvu_band : |v - u| ≤ (γ : ℤ) - 1 := by simpa using hadj (ℓ := 0) (by simp)
    have hentry := congrFun (congrFun hsetup ⟨v, hv_d⟩) ⟨u, hu_d⟩
    simp only [bandRestrict_apply, Matrix.of_apply, Matrix.add_apply, hvu_band, ↓reduceIte,
      dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hv_d,
      dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hu_d, hv_s, hu_s] at hentry
    set t : ℂ := fourierCoeffPi f v * star (fourierCoeffPi f u)
    set N' : ℂ := N ⟨v, hv_d⟩ ⟨u, hu_d⟩; set a' : ℂ := A ⟨v, hv_d⟩ ⟨u, hu_d⟩
    have hdiff_le : ‖a' - t‖ ≤ entrySupNorm N := by
      rw [show a' - t = -N' by rw [eq_sub_of_add_eq hentry.symm]; ring, norm_neg]
      exact norm_apply_le_entrySupNorm N _ _
    have ht_norm_sq : (r ^ 2 / 2) ^ 2 ≤ ‖t‖ ^ 2 := by
      dsimp [t]; rw [norm_mul, Complex.norm_conj, mul_pow, sq (r ^ 2 / 2)]
      exact mul_le_mul hv_big hu_big (by positivity) (by positivity)
    have ht_norm : r ^ 2 / 2 ≤ ‖t‖ :=
      (sq_le_sq₀ (by positivity) (norm_nonneg t)).mp ht_norm_sq
    have ht_ne : t ≠ 0 := norm_pos_iff.mp (by linarith [show 0 < r ^ 2 / 2 by positivity])
    have hN_nonneg := entrySupNorm_nonneg N
    have hN_half : entrySupNorm N ≤ ‖t‖ / 2 := by linarith
    have ha'_ne : a' ≠ 0 := by
      intro ha0; rw [ha0, zero_sub, norm_neg] at hdiff_le; linarith [sq_pos_of_pos hr_pos]
    have hstep_norm :
        ‖Complex.exp (Complex.I * Complex.arg t) - Complex.exp (Complex.I * Complex.arg a')‖ ≤
          4 * entrySupNorm N / r ^ 2 := by
      rw [norm_sub_rev, cexp_I_arg_eq_div_norm ha'_ne, cexp_I_arg_eq_div_norm ht_ne]
      calc ‖a' / (‖a'‖ : ℂ) - t / (‖t‖ : ℂ)‖ ≤ 2 * entrySupNorm N / (r ^ 2 / 2) :=
            (norm_unit_vec_sub_le ht_ne hdiff_le hN_half).trans (by gcongr)
        _ = 4 * entrySupNorm N / r ^ 2 := by ring
    have hIH := norm_cexp_tauTrue_sub_cexp_alphaEst_aux hd hs hsd hγ1 hsetup hr_pos h48
      (v :: rest) (fun w hw ↦ hmem_s w (List.mem_cons_of_mem _ hw))
      (fun w hw ↦ hbig w (List.mem_cons_of_mem _ hw))
      (fun {ℓ} hℓ ↦ hadj (ℓ := ℓ + 1) (by simp at hℓ ⊢; omega))
    rw [tauTrue_cons_cons, alphaEst_cons_cons]; simp only [hu_d, hv_d, and_self, ↓reduceDIte]
    rw [Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
    set z1 := Complex.exp (Complex.I * Complex.arg t)
    set z2 := Complex.exp (Complex.I * tauTrue f (v :: rest))
    set w1 := Complex.exp (Complex.I * Complex.arg a')
    set w2 := Complex.exp (Complex.I * alphaEst A (v :: rest))
    have hlen_cast : (((u :: v :: rest).length - 1 : ℕ) : ℝ) =
        (((v :: rest).length - 1 : ℕ) : ℝ) + 1 := by simp
    calc ‖z1 * z2 - w1 * w2‖ ≤ ‖z2 - w2‖ + ‖z1 - w1‖ := by
          rw [show z1 * z2 - w1 * w2 = z1 * (z2 - w2) + (z1 - w1) * w2 by ring]
          refine (norm_add_le _ _).trans_eq ?_
          dsimp [z1, w2]; rw [norm_mul, norm_mul, mul_comm Complex.I _, mul_comm Complex.I _,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
      _ ≤ (((u :: v :: rest).length - 1 : ℕ) : ℝ) * (4 * entrySupNorm N / r ^ 2) := by
          rw [hlen_cast]; linarith

private lemma alphaEst_eq_tauTrue_of_entrySupNorm_eq_zero {d s γ : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ)
    {f : ℝ → ℂ} {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    (hN0 : entrySupNorm N = 0) :
    ∀ (seq : List ℤ), (∀ u ∈ seq, u ∈ centeredRange s) →
      (∀ {ℓ : ℕ} (hℓ : ℓ + 1 < seq.length),
        |(seq[ℓ + 1]'hℓ) - (seq[ℓ]'(by omega))| ≤ (γ : ℤ) - 1) →
      alphaEst A seq = tauTrue f seq
  | [], _, _ => rfl
  | [u], _, _ => rfl
  | u :: v :: rest, hmem_s, hadj => by
    have hu_s := hmem_s u (by simp); have hv_s := hmem_s v (by simp)
    have hu_d := centeredRange_mono hsd hu_s; have hv_d := centeredRange_mono hsd hv_s
    have hvu_band : |v - u| ≤ (γ : ℤ) - 1 := by simpa using hadj (ℓ := 0) (by simp)
    have hentry := congrFun (congrFun hsetup ⟨v, hv_d⟩) ⟨u, hu_d⟩
    simp only [bandRestrict_apply, Matrix.of_apply, Matrix.add_apply, hvu_band, ↓reduceIte,
      dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hv_d,
      dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hu_d, hv_s, hu_s] at hentry
    have hNvu : N ⟨v, hv_d⟩ ⟨u, hu_d⟩ = 0 := by
      rw [← norm_le_zero_iff, ← hN0]; exact norm_apply_le_entrySupNorm N _ _
    rw [hNvu, add_zero] at hentry
    have hIH := alphaEst_eq_tauTrue_of_entrySupNorm_eq_zero hd hs hsd hγ1 hsetup hN0
      (v :: rest) (fun w hw ↦ hmem_s w (List.mem_cons_of_mem _ hw))
      (fun {ℓ} hℓ ↦ hadj (ℓ := ℓ + 1) (by simp at hℓ ⊢; omega))
    rw [alphaEst_cons_cons, tauTrue_cons_cons]; simp only [hu_d, hv_d, and_self, ↓reduceDIte]
    rw [← hentry, hIH]

/-- Phase synchronization error bound (Lemma 7, using triangle geometry from Figure 5):
for `n ∈ L_f`,
`‖exp(i τ_n) - exp(i α_n)‖ ≤ (4π d / γ) (‖N‖_∞ / |f̂(n)|²)`. -/
theorem norm_cexp_tauTrue_sub_cexp_alphaEst_le {d s γ β : ℕ} (hd : Odd d) (hs : Odd s)
    (hsd : s ≤ d) (hγ1 : 1 ≤ γ) (hγd : γ ≤ d) (hβ : 1 ≤ β) (hβγ : 2 * β ≤ γ)
    {f : ℝ → ℂ} (hf_decay : hasFourierDecay β f)
    {A N : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsetup : bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
      dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N)
    {n : ℤ} (hn : n ∈ largeCoeffSet f s N) :
    ‖Complex.exp (Complex.I * tauTrue f (greedyEntrySelection (estAmp A) s γ β n)) -
      Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n))‖ ≤
      (4 * Real.pi * (d : ℝ) / (γ : ℝ)) * (entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2) := by
  obtain ⟨hn_s, h48⟩ := mem_largeCoeffSet_iff.mp hn
  set seq := greedyEntrySelection (estAmp A) s γ β n
  rcases eq_or_lt_of_le (norm_nonneg (fourierCoeffPi f n)) with hfn0 | hpos
  · have hN0 : entrySupNorm N = 0 := by
      have h0 : 48 * entrySupNorm N ≤ 0 := by simpa [← hfn0] using h48
      linarith [entrySupNorm_nonneg N]
    have heq := alphaEst_eq_tauTrue_of_entrySupNorm_eq_zero hd hs hsd hγ1 hsetup hN0 seq
      (fun _ hu ↦ greedyEntrySelection_mem_centeredRange (estAmp A) hn_s hu)
      (fun hℓ ↦ greedyEntrySelection_adj_diff_le (estAmp A) hβ hβγ n hℓ)
    rw [heq, sub_self, norm_zero, hN0, zero_div, mul_zero]
  · let n₀ := argmaxOnFinset (estAmp A) (centeredRange s) (centeredRange_nonempty s)
    have hn₀_d :=
      centeredRange_mono hsd (argmaxOnFinset_mem (estAmp A) _ (centeredRange_nonempty s))
    have hn_d := centeredRange_mono hsd hn_s
    rw [mem_centeredRange_iff] at hn₀_d hn_d
    have hdist : (n - n₀).natAbs ≤ d := by omega
    have hmul_γ := greedyLoop_length_sub_one_mul_le (estAmp A) hβ hβγ n n₀
    have hmax_le : ((seq.length - 1) * γ) ≤ 2 * d :=
      hmul_γ.trans (max_le (by omega) (by omega))
    have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr (by omega)
    have hb_real : ((seq.length - 1 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) / (γ : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hγ_pos]
      have hcast : ((seq.length - 1 : ℕ) : ℝ) * (γ : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast hmax_le
      linarith
    have haux := norm_cexp_tauTrue_sub_cexp_alphaEst_aux hd hs hsd hγ1 hsetup hpos h48 seq
      (fun _ hu ↦ greedyEntrySelection_mem_centeredRange (estAmp A) hn_s hu)
      (fun _ hu ↦ norm_sq_fourierCoeffPi_greedy_ge hd hs hsd hγ1 hf_decay hsetup hn hu)
      (fun hℓ ↦ greedyEntrySelection_adj_diff_le (estAmp A) hβ hβγ n hℓ)
    have hfactor : ((seq.length - 1 : ℕ) : ℝ) * 4 ≤ 4 * Real.pi * (d : ℝ) / (γ : ℝ) := by
      have : 0 ≤ (d : ℝ) / (γ : ℝ) := by positivity
      rw [mul_div_assoc]; nlinarith [Real.two_le_pi]
    linarith [show ((seq.length - 1 : ℕ) : ℝ) * (4 * entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2)
        = (((seq.length - 1 : ℕ) : ℝ) * 4) * (entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2) by ring,
      mul_le_mul_of_nonneg_right hfactor
        (div_nonneg (entrySupNorm_nonneg N) (sq_nonneg ‖fourierCoeffPi f n‖))]

/-- Truncated Fourier projection error bound:
`‖exp(-i θ₀) P_S f - f_e‖_{L²([-π, π])}² ≤ C s (d / γ)² ‖N‖_∞`. -/
theorem intervalL2Sq_fourierProj_sub_trigPolyEstimate_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d s γ β : ℕ} {f : ℝ → ℂ}
      {A N : Matrix (centeredRange d) (centeredRange d) ℂ},
      Odd d → Odd s → s ≤ d → 1 ≤ γ → γ ≤ d → 1 ≤ β → 2 * β ≤ γ →
      hasFourierDecay β f →
      bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
        dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N →
      let n₀ := (greedyEntrySelection (estAmp A) s γ β 0).headD 0
      let θ₀ := Complex.arg (fourierCoeffPi f n₀)
      intervalL2Sq (fun x ↦
        Complex.exp (-Complex.I * θ₀) * fourierProj (centeredRange s) f x -
          trigPolyEstimate A s γ β x) ≤
        C * (s : ℝ) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N := by
  let K : ℝ := 2 * max 192 ((4 * Real.pi) ^ 2) + 6
  refine ⟨2 * Real.pi * K, by positivity,
    fun {d s γ β f A N} hd hs hsd hγ1 hγd hβ hβγ hf_decay hsetup ↦ ?_⟩
  dsimp only; set n₀ := (greedyEntrySelection (estAmp A) s γ β 0).headD 0
  set θ₀ := Complex.arg (fourierCoeffPi f n₀)
  have hdiff_eq : (fun x : ℝ ↦ Complex.exp (-Complex.I * θ₀) * fourierProj (centeredRange s) f x -
        trigPolyEstimate A s γ β x) =
      fun x : ℝ ↦ ∑ n ∈ centeredRange s, (Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n -
          (estAmp A n : ℂ) *
            Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n))) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
    ext x; rw [fourierProj_apply, trigPolyEstimate_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdiff_eq, intervalL2Sq_trigPoly_eq]
  have h1_le_sq : 1 ≤ ((d : ℝ) / (γ : ℝ)) ^ 2 := one_le_pow₀ ((one_le_div
    (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < γ)).mpr (by exact_mod_cast hγd))
  have hN_nonneg := entrySupNorm_nonneg N
  have hterm : ∀ n ∈ centeredRange s,
      ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - (estAmp A n : ℂ) *
          Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n))‖ ^ 2 ≤
        K * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N := by
    intro n hn; set seq := greedyEntrySelection (estAmp A) s γ β n
    set v : ℂ := (‖fourierCoeffPi f n‖ : ℂ) * Complex.exp (Complex.I * alphaEst A seq)
    set u : ℂ := (estAmp A n : ℂ) * Complex.exp (Complex.I * alphaEst A seq)
    have hsplit_norm : ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - u‖ ^ 2 ≤
        2 * ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ ^ 2 + 2 * ‖v - u‖ ^ 2 := by
      nlinarith [show ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - u‖ ≤
          ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ + ‖v - u‖ by
            simpa [sub_add_sub_cancel] using
              norm_add_le (Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v) (v - u),
        norm_nonneg (Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - u),
        norm_nonneg (Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v), norm_nonneg (v - u),
        sq_nonneg (‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ - ‖v - u‖)]
    have hvu_sq : ‖v - u‖ ^ 2 ≤ 3 * entrySupNorm N := by
      rw [show v - u = ((‖fourierCoeffPi f n‖ - estAmp A n : ℝ) : ℂ) *
          Complex.exp (Complex.I * alphaEst A seq) by dsimp [v, u]; rw [Complex.ofReal_sub]; ring,
        norm_mul, show Complex.I * (alphaEst A seq : ℂ) = (alphaEst A seq : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show (‖fourierCoeffPi f n‖ - estAmp A n) ^ 2 = (estAmp A n - ‖fourierCoeffPi f n‖) ^ 2 by
          ring]
      exact estAmp_sub_norm_fourierCoeffPi_sq_le hd hs hsd hγ1 hsetup hn
    have hphase_sq : ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ ^ 2 ≤
        max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N := by
      by_cases hnL : n ∈ largeCoeffSet f s N
      · obtain ⟨_, h48⟩ := mem_largeCoeffSet_iff.mp hnL
        rcases eq_or_lt_of_le (norm_nonneg (fourierCoeffPi f n)) with hfn0 | hpos
        · have hfn_zero : fourierCoeffPi f n = 0 := norm_eq_zero.mp hfn0.symm
          have hv_zero : v = 0 := by simp [v, hfn_zero]
          rw [hfn_zero, hv_zero, mul_zero, sub_zero, norm_zero, zero_pow (by decide)]
          positivity
        · let n₀' := argmaxOnFinset (estAmp A) (centeredRange s) (centeredRange_nonempty s)
          have hn₀_eq : n₀ = n₀' := by
            obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (greedyLoop_head? (estAmp A) γ β 0 n₀')
            change (greedyLoop (estAmp A) γ β 0 n₀').headD 0 = n₀'; rw [htl]; rfl
          have hhead_seq : seq.head? = some n₀ := hn₀_eq ▸ greedyLoop_head? (estAmp A) γ β n n₀'
          have hne_seq : ∀ w ∈ seq, fourierCoeffPi f w ≠ 0 := fun w hw ↦ norm_pos_iff.mp (by
            linarith [norm_fourierCoeffPi_greedy_ge hd hs hsd hγ1 hf_decay hsetup hnL hw])
          dsimp [θ₀]
          rw [cexp_tauTrue_mul_norm_eq f hhead_seq
            (greedyEntrySelection_getLast? (estAmp A) s γ β n) hne_seq]
          rw [show (‖fourierCoeffPi f n‖ : ℂ) * Complex.exp (Complex.I * tauTrue f seq) - v =
            (‖fourierCoeffPi f n‖ : ℂ) * (Complex.exp (Complex.I * tauTrue f seq) -
              Complex.exp (Complex.I * alphaEst A seq)) by dsimp [v]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
          have hfn_sq_pos : 0 < ‖fourierCoeffPi f n‖ ^ 2 := sq_pos_of_pos hpos
          have hph_sq := pow_le_pow_left₀ (norm_nonneg _)
            (norm_cexp_tauTrue_sub_cexp_alphaEst_le hd hs hsd hγ1 hγd hβ hβγ hf_decay hsetup hnL)
            2
          have hratio_le : entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2 ≤ 1 :=
            (div_le_one hfn_sq_pos).mpr (by linarith)
          have hmax_r : (4 * Real.pi) ^ 2 ≤ max 192 ((4 * Real.pi) ^ 2) := le_max_right _ _
          calc ‖fourierCoeffPi f n‖ ^ 2 * ‖Complex.exp (Complex.I * tauTrue f seq) -
                Complex.exp (Complex.I * alphaEst A seq)‖ ^ 2
              ≤ ‖fourierCoeffPi f n‖ ^ 2 * ((4 * Real.pi * (d : ℝ) / (γ : ℝ)) *
                  (entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2)) ^ 2 := by gcongr
            _ = (4 * Real.pi) ^ 2 * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N *
                  (entrySupNorm N / ‖fourierCoeffPi f n‖ ^ 2) := by field_simp [hfn_sq_pos.ne']
            _ ≤ max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N * 1 := by
                gcongr
            _ = max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N :=
                mul_one _
      · rw [mem_largeCoeffSet_iff] at hnL
        have hsmall : ‖fourierCoeffPi f n‖ ^ 2 ≤ 48 * entrySupNorm N := by
          by_contra hgt; exact hnL ⟨hn, le_of_not_ge hgt⟩
        have htri_small : ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ ≤
            2 * ‖fourierCoeffPi f n‖ := by
          have h1 : ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n‖ =
              ‖fourierCoeffPi f n‖ := by
            rw [norm_mul, show -Complex.I * (θ₀ : ℂ) = (-θ₀ : ℝ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          have h2 : ‖v‖ = ‖fourierCoeffPi f n‖ := by
            dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _),
              show Complex.I * (alphaEst A seq : ℂ) = (alphaEst A seq : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith [norm_sub_le (Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n) v]
        have hmax_l : (192 : ℝ) ≤ max 192 ((4 * Real.pi) ^ 2) := le_max_left _ _
        have h4 : (2 * ‖fourierCoeffPi f n‖) ^ 2 = 4 * ‖fourierCoeffPi f n‖ ^ 2 := by ring
        calc ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - v‖ ^ 2
            ≤ (2 * ‖fourierCoeffPi f n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri_small 2
          _ ≤ 192 * 1 * entrySupNorm N := by linarith
          _ ≤ max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N := by gcongr
    calc ‖Complex.exp (-Complex.I * θ₀) * fourierCoeffPi f n - u‖ ^ 2
        ≤ 2 * (max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N) +
            2 * (3 * (1 * entrySupNorm N)) := by rw [one_mul]; linarith
      _ ≤ 2 * (max 192 ((4 * Real.pi) ^ 2) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N) +
            2 * (3 * (((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N)) := by gcongr
      _ = K * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N := by dsimp [K]; ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq ?_
  simp [card_centeredRange_of_odd hs, nsmul_eq_mul]; ring

/-- Main angular synchronization convergence theorem:
`min_θ ‖exp(i θ) f - f_e‖_{L²([-π, π])}² ≤ C s (d / γ)² ‖N‖_∞ + C_f (1 / s)^{2k - 2}`. -/
theorem intervalL2Sq_sub_trigPolyEstimate_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ}, 2 ≤ k → ∀ {f : ℝ → ℂ}, ContDiff ℝ k f →
      (Function.Periodic f (2 * Real.pi) ∨
        Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) →
      ∃ C_f : ℝ, 0 < C_f ∧ ∀ {d s γ β : ℕ}
        {A N : Matrix (centeredRange d) (centeredRange d) ℂ},
        Odd d → Odd s → 2 ≤ s → s ≤ d → 1 ≤ γ → γ ≤ d → 1 ≤ β → 2 * β ≤ γ →
        hasFourierDecay β f →
        bandRestrict γ d (Matrix.of fun i j : centeredRange d ↦
          dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) = A + N →
        ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x - trigPolyEstimate A s γ β x) ≤
            C * (s : ℝ) * ((d : ℝ) / (γ : ℝ)) ^ 2 * entrySupNorm N +
              C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by
  obtain ⟨C₀, hC₀_pos, htrunc⟩ := intervalL2Sq_fourierProj_sub_trigPolyEstimate_le
  refine ⟨2 * C₀, by positivity, fun {k} hk {f} hf hper_or_supp ↦ ?_⟩
  obtain ⟨Cf₀, hCf₀_pos, htail⟩ := intervalL2Sq_sub_fourierProj_le hk hf hper_or_supp
  refine ⟨2 * Cf₀, by positivity,
    fun {d s γ β A N} hd hs hs2 hsd hγ1 hγd hβ hβγ hf_decay hsetup ↦ ?_⟩
  let n₀ := (greedyEntrySelection (estAmp A) s γ β 0).headD 0
  let θ₀ := Complex.arg (fourierCoeffPi f n₀)
  let q : ℤ := Int.floor (-θ₀ / (2 * Real.pi)); let θ : ℝ := -θ₀ - (q : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_le : (q : ℝ) * (2 * Real.pi) ≤ -θ₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hlt_q : -θ₀ < ((q : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hcexp_eq : Complex.exp (Complex.I * θ) = Complex.exp (-Complex.I * θ₀) := by
    rw [show Complex.I * (θ : ℂ) = -Complex.I * (θ₀ : ℂ) +
      ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩, ?_⟩
  have hsplit : (fun x : ℝ ↦ Complex.exp (Complex.I * θ) * f x - trigPolyEstimate A s γ β x) =
      fun x : ℝ ↦ Complex.exp (Complex.I * θ) * (f x - fourierProj (centeredRange s) f x) +
        (Complex.exp (-Complex.I * θ₀) * fourierProj (centeredRange s) f x -
          trigPolyEstimate A s γ β x) := by ext x; rw [← hcexp_eq]; ring
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ ‖Complex.exp (Complex.I * θ) * (f x - fourierProj (centeredRange s) f x)‖ ^ 2)
      MeasureTheory.volume (-Real.pi) Real.pi := Continuous.intervalIntegrable
        (((continuous_const.mul (hf.continuous.sub (fourierProj_continuous _ _))).norm).pow 2) _ _
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ ‖Complex.exp (-Complex.I * θ₀) * fourierProj (centeredRange s) f x -
        trigPolyEstimate A s γ β x‖ ^ 2) MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable ((((continuous_const.mul (fourierProj_continuous _ _)).sub
      (trigPolyEstimate_continuous A s γ β)).norm).pow 2) _ _
  have hint12 : IntervalIntegrable
      (fun x : ℝ ↦ ‖Complex.exp (Complex.I * θ) * (f x - fourierProj (centeredRange s) f x) +
        (Complex.exp (-Complex.I * θ₀) * fourierProj (centeredRange s) f x -
          trigPolyEstimate A s γ β x)‖ ^ 2) MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (((((continuous_const.mul
      (hf.continuous.sub (fourierProj_continuous _ _))).add ((continuous_const.mul
      (fourierProj_continuous _ _)).sub (trigPolyEstimate_continuous A s γ β))).norm).pow 2)) _ _
  rw [hsplit]; refine (intervalL2Sq_add_le hint1 hint2 hint12).trans ?_
  rw [intervalL2Sq_const_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  linarith [htrunc hd hs hsd hγ1 hγd hβ hβγ hf_decay hsetup, htail hs2]

end ConvergenceTheorems

end Papers.arxiv_2106_02517
