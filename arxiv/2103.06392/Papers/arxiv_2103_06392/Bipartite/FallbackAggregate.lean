/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.Thm51Counterexample

/-
Prop 5.2 with the printed fallback, in aggregate.

Prop 5.2 replaces a degenerate diagonal weight by `Qᵢᵢ` and a degenerate off-diagonal weight by
`R'ᵢⱼ = ½(R'ᵢᵢ + R'ⱼⱼ)`, and, like every other term, multiplies it by `yᵢ yⱼ`. The text claims
this gives an unbiased estimate of `½(Var τ̂ᵢ + Var τ̂ⱼ)`. That is false term by term
(`paper_fallback_anticonservative`). Here we show that the printed estimator is nevertheless
conservative in aggregate under the paper's own Assumption 2 (an independent cluster design).

- `detSigma_of_eq`: identical exposures make `det Σᵢⱼ = 0`.
- `eq_of_detSigma_eq_zero` (**cluster designs, 0 < p < 1**): conversely, `det Σᵢⱼ = 0` forces
  `xᵢ = xⱼ`. So the degenerate off-diagonal pairs are exactly the pairs of identical exposures.
- `E_YY_RD`: if `xⱼ = xᵢ`, then `E[yᵢ yⱼ R'ᵢᵢ] = Cov(τ̂ᵢ, τ̂ⱼ)` when `det Σᵢᵢ ≠ 0`, and
  `Cov(τ̂ᵢ, τ̂ⱼ) + βᵢ βⱼ` when `det Σᵢᵢ = 0`.
- `E_varHatLit_sub` (any design in which degenerate pairs have identical exposures):
  `E[V̂'] − Var τ̂ = (1/n²) ∑ᵢ ∑ⱼ 1[det Σᵢᵢ = 0, xᵢ = xⱼ] βᵢ βⱼ`, which is
  `(1/n²) ∑_groups (∑_{i ∈ group} βᵢ)² ≥ 0`, grouping the units with a common degenerate exposure
  (`sum_group_nonneg`).
- `fallback_conservative_cluster`: **Prop 5.2's conclusion `E[V̂'] ≥ Var τ̂` holds for the printed
  estimator** under any independent cluster design with `0 < p < 1`, with the exact excess above.
  It is unbiased unless some outcome unit has `det Σᵢᵢ = 0`, and its excess is never larger than
  that of the corrected fallback in `Conservative.lean`.
- `fallback_excess_le_cluster`: **the printed rate holds**, with `𝓔 = degPairs` and `|y| ≤ M`:
  `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n`. No degree factor is needed.
- `fallback_needs_cluster`: the cluster assumption is needed. Under complete randomization of 1 of
  3 diversion units, with `x₀ = z₂`, `x₁ = z₁` (a degenerate pair whose exposures differ),
  `α = (−1, 0)` and `β = (−1, 1)`, the printed estimator has `E[V̂'] = 51/16 < 39/8 = Var τ̂`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

section Single

variable (P : FiniteDesign Ω)

/-- The [2×2 determinant](goal) `Var x Var x² − Cov(x, x²)²` of one exposure. -/
@[expose] noncomputable def detD (x : Ω → ℝ) : ℝ :=
  P.Var x * P.Var (fun z => x z * x z) - P.Cov x (fun z => x z * x z) ^ 2

/-- The [weight `Qᵢᵢ`](goal) of one exposure. -/
noncomputable def qD (x : Ω → ℝ) (z : Ω) : ℝ :=
  (x z - P.E x) / P.Var x * ((x z - P.E x) / P.Var x)

/-- The [weight `Sᵢᵢ`](goal) of one exposure, with the corrected diagonal coefficients
`a = Var x / det`, `b = −Cov(x, x²)/det`. -/
noncomputable def sD (x : Ω → ℝ) (z : Ω) : ℝ :=
  P.Var x / detD P x * (x z * x z - P.E (fun z => x z * x z))
    + -P.Cov x (fun z => x z * x z) / detD P x * (x z - P.E x)

/-- The [diagonal weight `R'ᵢᵢ` of Prop 5.2](goal): `Qᵢᵢ − Sᵢᵢ` if `det Σᵢᵢ ≠ 0`, else `Qᵢᵢ`. -/
noncomputable def RD (x : Ω → ℝ) (z : Ω) : ℝ :=
  if detD P x = 0 then qD P x z else qD P x z - sD P x z

end Single

section Pair

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ)

omit [Fintype O] in
/-- Identical exposures make the pair's covariance matrix singular. -/
theorem detSigma_of_eq (i j : O) (hX : X j = X i) : detSigma P X i j = 0 := by
  have e : prod X i j = prod X i i := by funext z; simp [prod, hX]
  unfold detSigma
  rw [e, hX, P.Cov_self]
  ring

omit [Fintype O] in
lemma solves_of_eq (i j : O) (hX : X j = X i) (a b c : ℝ) (h : Solves P X i i a b c) :
    Solves P X i j a b c := by
  have e : prod X i j = prod X i i := by funext z; simp [prod, hX]
  obtain ⟨r1, r2, r3⟩ := h
  exact ⟨by rw [e, hX]; exact r1, by rw [e, hX]; exact r2, by rw [e, hX]; exact r3⟩

variable (α β : O → ℝ)

omit [Fintype O] in
/-- **The printed fallback on identical exposures.** If `xⱼ = xᵢ`, then
`E[yᵢ yⱼ R'ᵢᵢ] = Cov(τ̂ᵢ, τ̂ⱼ) + 1[det Σᵢᵢ = 0] βᵢ βⱼ`. -/
theorem E_YY_RD (i j : O) (hX : X j = X i) (hV : P.Var (X i) ≠ 0) :
    P.E (fun z => linY X α β i z * linY X α β j z * RD P (X i) z) =
      P.Cov (tauI P X (linY X α β) i) (tauI P X (linY X α β) j)
        + if detD P (X i) = 0 then β i * β j else 0 := by
  have hVj : P.Var (X j) ≠ 0 := by rw [hX]; exact hV
  by_cases hd : detD P (X i) = 0
  · rw [ite_eq_left hd]
    have hpt : (fun z => linY X α β i z * linY X α β j z * RD P (X i) z) =
        fun z => tauI P X (linY X α β) i z * tauI P X (linY X α β) j z := by
      funext z
      simp only [RD, ite_eq_left hd, qD, tauI, linY, hX]
      ring
    have hi : P.E (tauI P X (linY X α β) i) = β i := E_tauI_linear P X α β i hV
    have hj : P.E (tauI P X (linY X α β) j) = β j := E_tauI_linear P X α β j hVj
    rw [hpt, P.Cov_eq, hi, hj]
    ring
  · rw [ite_eq_right hd, add_zero]
    have hsol : Solves P X i j (P.Var (X i) / detD P (X i))
        (-P.Cov (X i) (fun z => X i z * X i z) / detD P (X i)) 0 :=
      solves_of_eq P X i j hX _ _ _ (solves_diag_of_det P X i hd)
    rw [← E_covHat P X α β i j _ _ _ hsol hV hVj]
    have e : prod X i j = fun z => X i z * X i z := by funext z; simp [prod, hX]
    refine P.E_congr fun z => ?_
    simp only [RD, ite_eq_right hd, covHat, Q, S, qD, sD, e, hX]
    ring

variable (a b c : O → O → ℝ)

/-- The [pairwise term of Prop 5.2's estimator as printed](goal): `yᵢ² R'ᵢᵢ` on the diagonal,
`yᵢ yⱼ Rᵢⱼ` on a non-degenerate pair, and `yᵢ yⱼ · ½(R'ᵢᵢ + R'ⱼⱼ)` on a degenerate pair. -/
noncomputable def cLit (Y : O → Ω → ℝ) (i j : O) (z : Ω) : ℝ :=
  open Classical in
  if i = j then Y i z * Y i z * RD P (X i) z
  else if detSigma P X i j = 0 then Y i z * Y j z * ((RD P (X i) z + RD P (X j) z) / 2)
  else covHat P X Y i j (a i j) (b i j) (c i j) z

/-- [Prop 5.2's variance estimator as printed](goal), `V̂' = (1/n²) ∑ᵢ ∑ⱼ yᵢ yⱼ R'ᵢⱼ`. -/
noncomputable def varHatLit (Y : O → Ω → ℝ) (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j, cLit P X a b c Y i j z

omit [Fintype O] in
open Classical in
lemma E_cLit [Finite O]
    (hsol : ∀ i j, i ≠ j → detSigma P X i j ≠ 0 → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) (hbad : ∀ i j, i ≠ j → detSigma P X i j = 0 → X j = X i)
    (i j : O) :
    P.E (cLit P X a b c (linY X α β) i j) =
      P.Cov (tauI P X (linY X α β) i) (tauI P X (linY X α β) j)
        + if detD P (X i) = 0 ∧ X j = X i then β i * β j else 0 := by
  have := Fintype.ofFinite O
  by_cases hij : i = j
  · subst hij
    have e : cLit P X a b c (linY X α β) i i =
        fun z => linY X α β i z * linY X α β i z * RD P (X i) z := by
      funext z; simp [cLit]
    rw [e, E_YY_RD P X α β i i rfl (hV i)]
    simp
  · by_cases hd : detSigma P X i j = 0
    · have hX := hbad i j hij hd
      have hR : RD P (X j) = RD P (X i) := by rw [hX]
      have e : cLit P X a b c (linY X α β) i j =
          fun z => linY X α β i z * linY X α β j z * RD P (X i) z := by
        funext z; simp only [cLit, ite_eq_right hij, ite_eq_left hd, hR]; ring
      rw [e, E_YY_RD P X α β i j hX (hV i)]
      simp [hX]
    · have e : cLit P X a b c (linY X α β) i j = covHat P X (linY X α β) i j (a i j) (b i j)
          (c i j) := by
        funext z; simp only [cLit, ite_eq_right hij, ite_eq_right hd]
      rw [e, E_covHat P X α β i j _ _ _ (hsol i j hij hd) (hV i) (hV j)]
      have hne : ¬ X j = X i := fun h => hd (detSigma_of_eq P X i j h)
      simp [hne]

open Classical in
/-- **Exact excess of the printed estimator.** In any design where degenerate off-diagonal pairs
have identical exposures, `E[V̂'] − Var τ̂ = (1/n²) ∑ᵢ ∑ⱼ 1[det Σᵢᵢ = 0, xⱼ = xᵢ] βᵢ βⱼ`. -/
theorem E_varHatLit_sub
    (hsol : ∀ i j, i ≠ j → detSigma P X i j ≠ 0 → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) (hbad : ∀ i j, i ≠ j → detSigma P X i j = 0 → X j = X i) :
    P.E (varHatLit P X a b c (linY X α β)) - P.Var (erl P X (linY X α β)) =
      (1 / (Fintype.card O : ℝ)) ^ 2 *
        ∑ i, ∑ j, if detD P (X i) = 0 ∧ X j = X i then β i * β j else 0 := by
  unfold varHatLit
  rw [Var_erl, P.E_const_mul, P.E_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.E_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E_cLit P X α β a b c hsol hV hbad i j]
  ring

open Classical in
/-- The [set `𝓔` of degenerate pairs](goal) of Prop 5.2, on which Assumption 4 fails: `(i, i)` with
`det Σᵢᵢ = 0`, and `(i, j)`, `i ≠ j`, with `det Σᵢⱼ = 0`. -/
noncomputable def degPairs : Finset (O × O) :=
  univ.filter fun e => (e.1 = e.2 ∧ detD P (X e.1) = 0) ∨ (e.1 ≠ e.2 ∧ detSigma P X e.1 e.2 = 0)

lemma mem_degPairs (i j : O) : (i, j) ∈ degPairs P X ↔
    (i = j ∧ detD P (X i) = 0) ∨ (i ≠ j ∧ detSigma P X i j = 0) := by
  simp [degPairs]

end Pair

/-- **Grouped sums of products are nonnegative.** If `B` is constant on the fibers of `f`, then
`∑ᵢ ∑ⱼ 1[B i, f j = f i] βᵢ βⱼ = ∑_k (∑_{f i = k, B i} βᵢ)² ≥ 0`. -/
theorem sum_group_nonneg {κ : Type*} [DecidableEq κ] (f : O → κ) (B : O → Prop)
    [DecidablePred B] (hB : ∀ i j, f j = f i → (B i ↔ B j)) (β : O → ℝ) :
    0 ≤ ∑ i, ∑ j, if B i ∧ f j = f i then β i * β j else 0 := by
  set a : O → ℝ := fun i => if B i then β i else 0
  set g : O → κ → ℝ := fun i k => if f i = k then a i else 0
  have key : ∀ i j, (if B i ∧ f j = f i then β i * β j else 0) =
      ∑ k ∈ univ.image f, g i k * g j k := by
    intro i j
    rw [Finset.sum_eq_single (f i)]
    · by_cases h : f j = f i
      · have hb := hB i j h
        by_cases hBi : B i
        · simp [g, a, h, hBi, hb.1 hBi]
        · simp [g, a, h, hBi]
      · simp [g, h]
    · intro k _ hk; simp [g, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ i)) h
  calc (0 : ℝ) ≤ ∑ k ∈ univ.image f, (∑ i, g i k) * (∑ j, g j k) :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
    _ = ∑ i, ∑ j, ∑ k ∈ univ.image f, g i k * g j k := by
        simp_rw [Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp_rw [key]

section Cluster

variable {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Every cluster assignment has positive probability when `0 < p < 1`. -/
lemma cdesign_p_pos (hp0' : 0 < p) (hp1' : p < 1) (zc : C → Bool) :
    0 < (cdesign p hp0 hp1).p zc := by
  simp only [cdesign, clusterDesign, bernoulliDesign, prodDesign_p]
  refine Finset.prod_pos fun c _ => ?_
  cases zc c
  · simp [coinDesign]; linarith
  · simpa [coinDesign] using hp0'

/-- A statistic with zero variance under a design with full support is constant. -/
lemma eq_E_of_Var_eq_zero (P : FiniteDesign Ω) (hp : ∀ z, 0 < P.p z) (Y : Ω → ℝ)
    (h : P.Var Y = 0) (z : Ω) : Y z = P.E Y := by
  have h' : ∑ z, P.p z * (Y z - P.E Y) ^ 2 = 0 := h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (P.p_nonneg z) (sq_nonneg (Y z - P.E Y))).1 h' z (Finset.mem_univ z)
  have := (mul_eq_zero.1 h0).resolve_left (hp z).ne'
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

omit [DecidableEq D] [Fintype C] in
/-- The exposure at the assignment treating exactly the clusters in `T`. -/
lemma xc_indicator [Finite C] (G : BGraph O D) (clus : D → C) (i : O) (T : Finset C) :
    G.xc clus i (fun c => decide (c ∈ T)) = ∑ c ∈ T, G.s clus i c := by
  have := Fintype.ofFinite C
  classical
  rw [G.xc_eq]
  simp [treatInd]

omit [DecidableEq D] in
/-- **Degenerate pairs have identical exposures under cluster designs.** With `0 < p < 1`, if
the covariance matrix of `(xᵢxⱼ, xᵢ, xⱼ)` is singular, then `xᵢ = xⱼ`. -/
theorem eq_of_detSigma_eq_zero (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (i j : O) (hd : detSigma (cdesign p hp0 hp1) (G.xc clus) i j = 0) :
    G.xc clus j = G.xc clus i := by
  classical
  set P := cdesign (C := C) p hp0 hp1 with hPdef
  set X := G.xc clus
  let F : Fin 3 → (C → Bool) → ℝ := ![prod X i j, X i, X j]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l => P.Cov (F k) (F l)
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three, ← hd]
    simp only [M, F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    unfold detSigma
    simp only [← P.Cov_self, P.Cov_comm (X i) (prod X i j), P.Cov_comm (X j) (prod X i j),
      P.Cov_comm (X j) (X i)]
    ring
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  -- `Var(∑ₖ vₖ Fₖ) = vᵀ M v = 0`.
  have hvar : P.Var (fun z => ∑ k, v k * F k z) = 0 := by
    rw [P.Var_linear_comb]
    have : ∀ k, ∑ l, v k * v l * P.Cov (F k) (F l) = v k * (M.mulVec v) k := by
      intro k
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [this, hMv]
    simp
  have hconst := eq_E_of_Var_eq_zero P (cdesign_p_pos p hp0 hp1 hp0' hp1') _ hvar
  -- Evaluate the constant at the assignment treating exactly `T`.
  have hT : ∀ T : Finset C,
      v 0 * ((∑ c ∈ T, G.s clus i c) * ∑ c ∈ T, G.s clus j c) + v 1 * ∑ c ∈ T, G.s clus i c
        + v 2 * ∑ c ∈ T, G.s clus j c = P.E (fun z => ∑ k, v k * F k z) := by
    intro T
    rw [← hconst (fun c => decide (c ∈ T))]
    simp only [Fin.sum_univ_three, F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, prod, X, xc_indicator]
  have h0 := hT ∅
  simp only [Finset.sum_empty, mul_zero, add_zero] at h0
  -- Single clusters and pairs of clusters.
  have h1 : ∀ c, v 0 * (G.s clus i c * G.s clus j c) + v 1 * G.s clus i c
      + v 2 * G.s clus j c = 0 := by
    intro c; have := hT {c}; simp only [Finset.sum_singleton] at this; linarith
  have h2 : ∀ c c', c ≠ c' → v 0 * (G.s clus i c * G.s clus j c'
      + G.s clus i c' * G.s clus j c) = 0 := by
    intro c c' hcc
    have := hT {c, c'}
    rw [Finset.sum_pair hcc, Finset.sum_pair hcc] at this
    have := h1 c; have := h1 c'
    nlinarith
  have hU := hT univ
  rw [G.sum_s, G.sum_s] at hU
  have h3 : v 0 + v 1 + v 2 = 0 := by linarith
  have hs : ∀ c, G.s clus j c = G.s clus i c := by
    by_cases hv : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv0
        funext k; fin_cases k
        · exact hv
        · exact hv1
        · simp; linarith
      intro c
      have := h1 c
      rw [hv, show v 2 = -v 1 by linarith] at this
      have : v 1 * (G.s clus i c - G.s clus j c) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hv1]
    · -- Every cross product `sᵢ_c sⱼ_c'` with `c ≠ c'` vanishes.
      have hx : ∀ c c', c ≠ c' → G.s clus i c * G.s clus j c' = 0 := by
        intro c c' hcc
        have h := (mul_eq_zero.1 (h2 c c' hcc)).resolve_left hv
        have := mul_nonneg (G.s_nonneg clus i c) (G.s_nonneg clus j c')
        have := mul_nonneg (G.s_nonneg clus i c') (G.s_nonneg clus j c)
        linarith
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, G.s clus i c₀ ≠ 0 := by
        by_contra h
        have h' : ∀ c, G.s clus i c = 0 := fun c => by
          by_contra hc; exact h ⟨c, hc⟩
        have := G.sum_s clus i
        simp [h'] at this
      have hj0 : ∀ c, c ≠ c₀ → G.s clus j c = 0 := fun c hc =>
        (mul_eq_zero.1 (hx c₀ c (Ne.symm hc))).resolve_left hc₀
      have hj1 : G.s clus j c₀ = 1 := by
        rw [← G.sum_s clus j, Finset.sum_eq_single c₀ (fun c _ hc => hj0 c hc) (by simp)]
      have hi0 : ∀ c, c ≠ c₀ → G.s clus i c = 0 := fun c hc => by
        have := hx c c₀ hc
        rw [hj1, mul_one] at this; exact this
      have hi1 : G.s clus i c₀ = 1 := by
        rw [← G.sum_s clus i, Finset.sum_eq_single c₀ (fun c _ hc => hi0 c hc) (by simp)]
      intro c
      by_cases hc : c = c₀
      · rw [hc, hi1, hj1]
      · rw [hi0 c hc, hj0 c hc]
  funext zc
  change G.xc clus j zc = G.xc clus i zc
  rw [G.xc_eq, G.xc_eq]
  exact Finset.sum_congr rfl fun c _ => by rw [hs c]

omit [DecidableEq D] in
/-- **Prop 5.2 holds for the printed estimator under Assumption 2.** Under an independent cluster
design with `0 < p < 1` and linear responses, with coefficients that solve the normal equations
on every non-degenerate pair, the printed fallback estimator has exact excess
`E[V̂'] − Var τ̂ = (1/n²) ∑ᵢ ∑ⱼ 1[det Σᵢᵢ = 0, xⱼ = xᵢ] βᵢ βⱼ ≥ 0`. -/
theorem fallback_conservative_cluster (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (a b c : O → O → ℝ)
    (hsol : ∀ i j, i ≠ j → detSigma (cdesign p hp0 hp1) (G.xc clus) i j ≠ 0 →
      Solves (cdesign p hp0 hp1) (G.xc clus) i j (a i j) (b i j) (c i j)) :
    (cdesign p hp0 hp1).E (varHatLit (cdesign p hp0 hp1) (G.xc clus) a b c
        (linY (G.xc clus) α β))
      - (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β)) =
      (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j,
        (if detD (cdesign p hp0 hp1) (G.xc clus i) = 0 ∧ G.xc clus j = G.xc clus i
          then β i * β j else 0) ∧
    (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β)) ≤
      (cdesign p hp0 hp1).E (varHatLit (cdesign p hp0 hp1) (G.xc clus) a b c
        (linY (G.xc clus) α β)) := by
  classical
  have hex := E_varHatLit_sub (cdesign p hp0 hp1) (G.xc clus) α β a b c hsol
    (fun k => (Var_xc_pos p hp0 hp1 hp0' hp1' G clus k).ne')
    (fun i j _ hd => eq_of_detSigma_eq_zero p hp0 hp1 hp0' hp1' G clus i j hd)
  refine ⟨hex, ?_⟩
  have hnn := sum_group_nonneg (G.xc clus)
    (fun i => detD (cdesign p hp0 hp1) (G.xc clus i) = 0)
    (fun i j h => by simp only [h]) β
  exact sub_nonneg.1 (by rw [hex]; exact mul_nonneg (by positivity) hnn)

omit [DecidableEq D] [DecidableEq C] [Fintype C] in
/-- Under linear responses with `|y| ≤ M`, the slope satisfies `|βᵢ| ≤ 2M`
(`βᵢ = yᵢ(all treated) − yᵢ(none treated)`). -/
lemma abs_beta_le [Finite C] (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (M : ℝ)
    (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M) (i : O) : |β i| ≤ 2 * M := by
  have := Fintype.ofFinite C
  classical
  have h1 := hM i (fun _ => true)
  have h0 := hM i (fun _ => false)
  have hx1 : G.xc clus i (fun _ => true) = 1 := G.x_allTrue i
  have hx0 : G.xc clus i (fun _ => false) = 0 := G.x_allFalse i
  simp only [linY, hx1, hx0, mul_one, mul_zero, add_zero] at h1 h0
  calc |β i| = |(α i + β i) - α i| := by ring_nf
    _ ≤ |α i + β i| + |α i| := abs_sub _ _
    _ ≤ 2 * M := by linarith

omit [DecidableEq D] in
/-- **Prop 5.2 (printed estimator), aggregate bound.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1') (Assumption 2), linear responses with [`|y| ≤ M`](hyp:hM)
(Assumption 1), [coefficients that solve the normal equations on every non-degenerate
pair](hyp:hsol) and [at least one outcome unit](hyp:hn), [the normalized printed estimator is
conservative with bounded bias, `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n`](goal), where `𝓔` is the set
of degenerate pairs (`degPairs`). This is the printed rate `O(|𝓔|/n)`, with no degree factor. -/
theorem fallback_excess_le_cluster (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (M : ℝ)
    (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M) (a b c : O → O → ℝ)
    (hsol : ∀ i j, i ≠ j → detSigma (cdesign p hp0 hp1) (G.xc clus) i j ≠ 0 →
      Solves (cdesign p hp0 hp1) (G.xc clus) i j (a i j) (b i j) (c i j))
    (hn : 0 < Fintype.card O) :
    0 ≤ (Fintype.card O : ℝ) * ((cdesign p hp0 hp1).E (varHatLit (cdesign p hp0 hp1)
        (G.xc clus) a b c (linY (G.xc clus) α β))
      - (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) ∧
    (Fintype.card O : ℝ) * ((cdesign p hp0 hp1).E (varHatLit (cdesign p hp0 hp1)
        (G.xc clus) a b c (linY (G.xc clus) α β))
      - (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) ≤
      4 * M ^ 2 * ((degPairs (cdesign p hp0 hp1) (G.xc clus)).card / Fintype.card O) := by
  classical
  obtain ⟨hex, hle⟩ := fallback_conservative_cluster p hp0 hp1 hp0' hp1' G clus α β a b c hsol
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hle), ?_⟩
  have hn' : (0 : ℝ) < Fintype.card O := by exact_mod_cast hn
  have hterm : ∀ i j, (if detD (cdesign p hp0 hp1) (G.xc clus i) = 0 ∧
      G.xc clus j = G.xc clus i then β i * β j else 0) ≤
      if (i, j) ∈ degPairs (cdesign p hp0 hp1) (G.xc clus) then 4 * M ^ 2 else 0 := by
    intro i j
    by_cases h : detD (cdesign p hp0 hp1) (G.xc clus i) = 0 ∧ G.xc clus j = G.xc clus i
    · have hmem : (i, j) ∈ degPairs (cdesign p hp0 hp1) (G.xc clus) := by
        rw [mem_degPairs]
        by_cases hij : i = j
        · exact Or.inl ⟨hij, h.1⟩
        · exact Or.inr ⟨hij, detSigma_of_eq _ _ i j h.2⟩
      rw [ite_eq_left h, ite_eq_left hmem]
      have hi := abs_beta_le G clus α β M hM i
      have hj := abs_beta_le G clus α β M hM j
      calc β i * β j ≤ |β i| * |β j| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ (2 * M) * (2 * M) := mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)
        _ = 4 * M ^ 2 := by ring
    · rw [ite_eq_right h]
      split_ifs <;> positivity
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset O)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset O)) => hterm i j
  rw [sum_sum_ite_mem] at hsum
  rw [hex]
  calc _ ≤ (Fintype.card O : ℝ) * ((1 / (Fintype.card O : ℝ)) ^ 2 *
        ((degPairs (cdesign p hp0 hp1) (G.xc clus)).card * (4 * M ^ 2))) := by gcongr
    _ = _ := by field_simp

end Cluster

namespace FallbackCR

/-- The three assignments of complete randomization of 1 of 3 units. -/
def assign : Fin 3 → Fin 3 → Bool := fun k j => decide (j = k)

/-- The uniform design on `Fin 3`. -/
noncomputable def unif3 : FiniteDesign (Fin 3) where
  p := fun _ => 1 / 3
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- **Complete randomization of 1 of 3 diversion units.** -/
noncomputable def cr : FiniteDesign (Fin 3 → Bool) := unif3.map assign

lemma E_cr (f : (Fin 3 → Bool) → ℝ) :
    cr.E f = (f (assign 0) + f (assign 1) + f (assign 2)) / 3 := by
  unfold cr
  rw [FiniteDesign.E_map]
  simp [FiniteDesign.E, unif3, Fin.sum_univ_succ]
  ring

/-- Outcome unit 0 sees diversion unit 2 only; outcome unit 1 sees diversion unit 1 only. -/
noncomputable def G : BGraph (Fin 2) (Fin 3) where
  w := ![![0, 0, 1], ![0, 1, 0]]
  w_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  row_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_three]

section Values

lemma x00 : G.x 0 (assign 0) = 0 := by
  simp [BGraph.x, G, assign, ind]

lemma x01 : G.x 0 (assign 1) = 0 := by
  simp [BGraph.x, G, assign, ind]

lemma x02 : G.x 0 (assign 2) = 1 := by
  simp [BGraph.x, G, assign, ind]

lemma x10 : G.x 1 (assign 0) = 0 := by
  simp [BGraph.x, G, assign, ind]

lemma x11 : G.x 1 (assign 1) = 1 := by
  simp [BGraph.x, G, assign, ind]

lemma x12 : G.x 1 (assign 2) = 0 := by
  simp [BGraph.x, G, assign, ind]

end Values

lemma E0 : cr.E (G.x 0) = 1 / 3 := by
  simp only [E_cr, x00, x01, x02]
  norm_num

lemma E1 : cr.E (G.x 1) = 1 / 3 := by
  simp only [E_cr, x10, x11, x12]
  norm_num

lemma V0 : cr.Var (G.x 0) = 2 / 9 := by
  simp only [FiniteDesign.Var_eq, E_cr, x00, x01, x02]
  norm_num

lemma V1 : cr.Var (G.x 1) = 2 / 9 := by
  simp only [FiniteDesign.Var_eq, E_cr, x10, x11, x12]
  norm_num

lemma detD0 : detD cr (G.x 0) = 0 := by
  simp only [detD, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01, x02]
  norm_num

lemma detD1 : detD cr (G.x 1) = 0 := by
  simp only [detD, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x10, x11, x12]
  norm_num

lemma detSigma01 : detSigma cr G.x 0 1 = 0 := by
  simp only [detSigma, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01, x02,
    x10, x11, x12]
  norm_num

lemma detSigma10 : detSigma cr G.x 1 0 = 0 := by
  simp only [detSigma, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01, x02,
    x10, x11, x12]
  norm_num

/-- The responses `y₀ = −1 − x₀`, `y₁ = x₁`. -/
noncomputable abbrev Y : Fin 2 → (Fin 3 → Bool) → ℝ := linY G.x ![-1, 0] ![-1, 1]

/-- **Prop 5.2 needs the cluster design.** Under complete randomization of 1 of 3 diversion units,
the printed fallback estimator (every term degenerate here, so the coefficients play no role)
has `E[V̂'] = 51/16` while `Var τ̂ = 39/8`. -/
theorem fallback_needs_cluster :
    cr.E (varHatLit cr G.x 0 0 0 Y) = 51 / 16 ∧ cr.Var (erl cr G.x Y) = 39 / 8 := by
  have hR0 : RD cr (G.x 0) = qD cr (G.x 0) := by funext z; simp [RD, detD0]
  have hR1 : RD cr (G.x 1) = qD cr (G.x 1) := by funext z; simp [RD, detD1]
  constructor
  · have e : varHatLit cr G.x 0 0 0 Y = fun z => (1 / 2 : ℝ) ^ 2 *
        (Y 0 z * Y 0 z * qD cr (G.x 0) z + Y 1 z * Y 1 z * qD cr (G.x 1) z
          + 2 * (Y 0 z * Y 1 z * ((qD cr (G.x 0) z + qD cr (G.x 1) z) / 2))) := by
      funext z
      simp only [varHatLit, cLit, Fin.sum_univ_two, Fintype.card_fin, hR0, hR1, detSigma01,
        detSigma10, ite_true, ite_false, Fin.isValue, zero_ne_one, one_ne_zero]
      norm_num
      ring
    rw [e, E_cr]
    simp only [Y, linY, qD, E0, E1, V0, V1, x00, x01, x02, x10, x11, x12, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · rw [FiniteDesign.Var_eq, E_cr, E_cr]
    simp only [erl, tauI, Y, linY, Fin.sum_univ_two, Fintype.card_fin, E0, E1, V0, V1, x00, x01,
      x02, x10, x11, x12, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end FallbackCR

end Bipartite

end Papers.arxiv_2103_06392
