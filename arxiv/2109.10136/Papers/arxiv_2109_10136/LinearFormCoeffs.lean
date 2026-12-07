module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.PolylogExpansion
public import Papers.arxiv_2109_10136.PropGene
public import TauCeti.NumberTheory.Height.House

/-!
# Linear Form Coefficients, Algebraic Integrality, and House Bounds

This module formalizes the shifted initial coefficients and rational-function evaluations
`Q^{[p]}_{k, i}(z)`, high-order derivative identities expressing derivatives of `S_{n, p}` and
`S_{n, p}^{[∞]}` as linear forms in polylogarithms, the denominator-cleared linear-form
coefficients `ℓ^{(n)}_{p, k, i}(z_0)`, and their algebraic integrality and asymptotic house bounds
under standard Lean axioms (`arXiv:2109.10136v3`, Sections 4.1, 4.3, 4.5 truncation, and 4.7).

## Main declarations

- `Papers.arxiv_2109_10136.shiftedIntCoeff`, `Papers.arxiv_2109_10136.shiftedCoeff`,
  `Papers.arxiv_2109_10136.polyQ`.
- `Papers.arxiv_2109_10136.iteratedDeriv_seriesSymClosed_eq_polyQ`,
  `Papers.arxiv_2109_10136.iteratedDeriv_seriesInfClosed_eq_polyQ`.
- `Papers.arxiv_2109_10136.ellCoeff`, `Papers.arxiv_2109_10136.clearedIntCoeff`,
  `Papers.arxiv_2109_10136.ellIntCoeff`, `Papers.arxiv_2109_10136.ellAlgCoeff`.
- `Papers.arxiv_2109_10136.betaConst`, `Papers.arxiv_2109_10136.isIntegral_ellAlgCoeff`,
  `Papers.arxiv_2109_10136.house_ellCoeff_eventually_le`,
  `Papers.arxiv_2109_10136.lemma_five_ellCoeff_bounds`,
  `Papers.arxiv_2109_10136.abs_ellIntCoeff_eventually_le`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Sections 4.1, 4.3 (Lemma 5), 4.5, and 4.7,
  lines 1187–1235, 1295–1350, 1462, and 1807).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Topology IntermediateField Polynomial

/-! ### Part 1: Shifted Polynomials `Q^{[p]}_i`, `polyQ`, and Derivative Identities -/

section ShiftedPolynomials

/-- Integer coefficient table of the shifted polynomials
$Q^{[p]}_{i'}(z) = z^{rn} P_{i' - p}(z) (-1)^p (i' - p)_p$. -/
def shiftedIntCoeff (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) : ℤ :=
  if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
    c (i' - p) (j' - rn) * (-1 : ℤ) ^ p * ((i' - p).ascFactorial p : ℤ)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2109_10136.shiftedIntCoeff`. -/
theorem shiftedIntCoeff_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) :
    shiftedIntCoeff a n rn p c i' j' =
      if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
        c (i' - p) (j' - rn) * (-1 : ℤ) ^ p * ((i' - p).ascFactorial p : ℤ)
      else 0 := by rfl

/-- Rational coefficient table of the shifted polynomials $Q^{[p]}_{i'}(z)$. -/
def shiftedCoeff (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) : ℚ :=
  if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
    (c (i' - p) (j' - rn) : ℚ) * (-1 : ℚ) ^ p * ((i' - p).ascFactorial p : ℚ)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2109_10136.shiftedCoeff`. -/
theorem shiftedCoeff_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) :
    shiftedCoeff a n rn p c i' j' =
      if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
        (c (i' - p) (j' - rn) : ℚ) * (-1 : ℚ) ^ p * ((i' - p).ascFactorial p : ℚ)
      else 0 := by rfl

/-- Casting `shiftedIntCoeff` to `ℚ` recovers `shiftedCoeff`. -/
@[simp]
theorem cast_shiftedIntCoeff (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) :
    ((shiftedIntCoeff a n rn p c i' j' : ℤ) : ℚ) = shiftedCoeff a n rn p c i' j' := by
  rw [shiftedIntCoeff_def, shiftedCoeff_def]; split_ifs <;> push_cast <;> rfl

/-- Every entry of `shiftedCoeff` is an integer cast. -/
theorem shiftedCoeff_isInt (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) :
    ∃ m : ℤ, shiftedCoeff a n rn p c i' j' = (m : ℚ) :=
  ⟨shiftedIntCoeff a n rn p c i' j', (cast_shiftedIntCoeff a n rn p c i' j').symm⟩

/-- Outside `p + 1 ≤ i' ≤ a + p`, `initPoly` on `shiftedCoeff` vanishes. -/
theorem initPoly_shiftedCoeff_eq_zero_of_out (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) {i' : ℕ}
    (hout : i' ≤ p ∨ a + p < i') :
    initPoly (rn + n) (shiftedCoeff a n rn p c) i' = 0 := by
  rw [initPoly_def]; refine Finset.sum_eq_zero fun j' _ ↦ ?_
  rw [show shiftedCoeff a n rn p c i' j' = 0 by
    rw [shiftedCoeff_def, ite_eq_right_iff]; omega, Polynomial.monomial_zero_right]

/-- Complex evaluation of `initPoly (rn + n) (shiftedCoeff a n rn p c) (i + p)` (`1 ≤ i ≤ a`). -/
theorem eval_initPoly_shiftedCoeff_add (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) {i : ℕ}
    (hi1 : 1 ≤ i) (hia : i ≤ a) (z : ℂ) :
    ((initPoly (rn + n) (shiftedCoeff a n rn p c) (i + p)).map (Rat.castHom ℂ)).eval z =
      z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
        (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℂ)
    (Nat.lt_succ_of_le (natDegree_initPoly_le (rn + n) _ (i + p))), eval_map_polyP]
  simp only [coeff_initPoly, Rat.coe_castHom]
  rw [show Finset.range (rn + n + 1) = Finset.range rn ∪ Finset.Icc rn (rn + n) by
      ext j'; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j' h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega),
    Finset.sum_eq_zero (fun j' hj' ↦ by
      have := Finset.mem_range.mp hj'
      simp [show shiftedCoeff a n rn p c (i + p) j' = 0 by
        rw [shiftedCoeff_def, ite_eq_right_iff]; omega]), zero_add]
  have hbij : ∑ j' ∈ Finset.Icc rn (rn + n),
      ((if j' ≤ rn + n then shiftedCoeff a n rn p c (i + p) j' else 0 : ℚ) : ℂ) * z ^ j' =
      ∑ j ∈ Finset.range (n + 1),
        z ^ rn * ((c i j : ℂ) * z ^ j) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) := by
    refine Finset.sum_bij (fun j' _ ↦ j' - rn)
      (fun j' hj' ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj').2; omega))
      (fun j₁ h₁ j₂ h₂ h ↦ by
        have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega)
      (fun j hj ↦ ⟨rn + j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
        by omega⟩) (fun j' hj' ↦ ?_)
    obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hj'
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), shiftedCoeff_def,
      ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, by omega, hge, hle⟩).elim), Nat.add_sub_cancel,
      show z ^ j' = z ^ rn * z ^ (j' - rn) by rw [← pow_add]; congr 1; omega]
    push_cast; ring
  rw [hbij, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Reindexing $\sum_{i=1}^a z^{rn} P_i(z) (-1)^p (i)_p g(i + p, z)$ in terms of $Q^{[p]}_{i'}(z)$
for $p \le h$. -/
theorem sum_shiftedCoeff_initPoly_eval (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ) (hp : p ≤ h)
    (g : ℕ → ℂ → ℂ) (z : ℂ) :
    (∑ i ∈ Finset.Icc 1 a,
        z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
          (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * g (i + p) z) =
      ∑ i' ∈ Finset.Icc 1 (a + h),
        ((initPoly (rn + n) (shiftedCoeff a n rn p c) i').map (Rat.castHom ℂ)).eval z *
          g i' z := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
      Finset.Icc (p + 1) (a + p) ⊆ Finset.Icc 1 (a + h)) (fun i' hi' hnot ↦ by
    rw [Finset.mem_Icc] at hi' hnot
    rw [initPoly_shiftedCoeff_eq_zero_of_out a n rn p c (by omega)]; simp)]
  refine Finset.sum_bij (fun i _ ↦ i + p)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun i' hi' ↦ ⟨i' - p, by rw [Finset.mem_Icc] at hi' ⊢; omega,
      by have := (Finset.mem_Icc.mp hi').1; omega⟩)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [eval_initPoly_shiftedCoeff_add a n rn p c hi.1 hi.2])

/-- Evaluation of the rational functions $Q^{[p]}_{k, i}(z)$ at $z \in \mathbb{C}$ over
$(\alpha_0, \alpha_1) \in \mathbb{Z}^2$. -/
noncomputable def polyQ (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) (z : ℂ) : ℂ :=
  if i = 0 then evalDiffZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k z
  else evalDiffPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i z

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polyQ`. -/
theorem polyQ_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) (z : ℂ) :
    polyQ a h n rn p α₀ α₁ c k i z =
      if i = 0 then evalDiffZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k z
      else evalDiffPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i z := by rfl

/-- Evaluation of `polyQ` at `i = 0`. -/
@[simp]
theorem polyQ_zero (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k : ℕ) (z : ℂ) :
    polyQ a h n rn p α₀ α₁ c k 0 z =
      evalDiffZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k z := by simp [polyQ_def]

/-- Evaluation of `polyQ` at `i ≥ 1`. -/
theorem polyQ_pos (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (z : ℂ) :
    polyQ a h n rn p α₀ α₁ c k i z =
      evalDiffPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i z := by
  rw [polyQ_def, ite_eq_right_iff.mpr (by omega)]

/-- Vanishing of `clearedPolyPos` on `shiftedCoeff` for `i > b + p` when `c` vanishes above `b`.
-/
theorem clearedPolyPos_shiftedCoeff_eq_zero_of_gt (a h b n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (k : ℕ) {i : ℕ} (hi : b + p < i) :
    clearedPolyPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact clearedPolyPos_zero_left _ _ _ _
  by_cases hia : i ≤ a + h
  · ext j; rw [Polynomial.coeff_zero,
      clearedPolyPos_coeff_eq_sum_thetaCoeff (a + h) (rn + n) 0 0 _ k (by omega : 1 ≤ i) j]
    refine Finset.sum_eq_zero fun I hI ↦ Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.mem_Icc] at hI
    have hTn : T ≤ rn + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
    by_cases hIi : I < i
    · rw [thetaCoeff_pos_eq_zero_of_out (a + h) (rn + n) 0 0 hk (by omega : 1 ≤ i)
        hI.1 hI.2 hTn j (Or.inr (Or.inl hIi)), zero_mul]
    · rw [show shiftedCoeff a n rn p c I T = 0 by
        rw [shiftedCoeff_def, ite_eq_right_iff]
        rintro ⟨hp1, hap, hrn1, hrn2⟩; rw [hc (I - p) (by omega) (by omega) (T - rn) (by omega)]
        simp, mul_zero]
  · exact clearedPolyPos_eq_zero_of_gt _ _ _ k (not_le.mp hia)

/-- Vanishing of `polyQ` above `b + p` when `c i₀ j₀ = 0` for `b < i₀ ≤ a` and `j₀ ≤ n`. -/
theorem polyQ_eq_zero_of_gt_add (a h b n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (k : ℕ) {i : ℕ} (hi : b + p < i)
    (z : ℂ) : polyQ a h n rn p α₀ α₁ c k i z = 0 := by
  rw [polyQ_pos a h n rn p α₀ α₁ c k (by omega : 1 ≤ i) z, evalDiffPos_def,
    clearedPolyPos_shiftedCoeff_eq_zero_of_gt a h b n rn p c hc k hi]; simp

private lemma contDiff_polynomial_eval {s : WithTop ℕ∞} (P : ℂ[X]) :
    ContDiff ℂ s (fun w : ℂ ↦ P.eval w) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial m r =>
    have hc : ContDiff ℂ s (fun _ : ℂ ↦ r) := contDiff_const
    have hid : ContDiff ℂ s (fun w : ℂ ↦ w) := contDiff_id
    simpa only [Polynomial.eval_monomial] using hc.mul (hid.pow m)

private lemma iteratedDeriv_eval_eq_zero_of_natDegree_lt (P : ℂ[X]) {d : ℕ}
    (hd : P.natDegree < d) (z : ℂ) : iteratedDeriv d (fun w : ℂ ↦ P.eval w) z = 0 := by
  induction d generalizing P z with
  | zero => omega
  | succ d ih =>
    rw [iteratedDeriv_succ', show (deriv fun u : ℂ ↦ P.eval u) = fun w ↦ P.derivative.eval w from
      funext fun w ↦ (P.hasDerivAt w).deriv]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.derivative_of_natDegree_zero h0]; simp
    · exact ih P.derivative (by have := Polynomial.natDegree_derivative_lt h0; omega) z

private lemma polyVInf_eq_zero_of_add_eq_zero (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h0 : rn + n = 0) : polyVInf a n rn p c = 0 := by
  rw [polyVInf_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have : j = 0 := by have := Finset.mem_range.mp hj; omega
  subst this; rw [show rn + 0 = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero]

private lemma isOpen_symDomain :
    IsOpen {w : ℂ | w ≠ 0 ∧ w ∈ polylogDomain ∧ w⁻¹ ∈ polylogDomain} :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨hw0, hw, hwinv⟩ ↦
    Filter.inter_mem (isOpen_ne.mem_nhds hw0) (Filter.inter_mem (isOpen_polylogDomain.mem_nhds hw)
      ((continuousAt_inv₀ hw0).preimage_mem_nhds (isOpen_polylogDomain.mem_nhds hwinv)))

private lemma isOpen_infDomain : IsOpen {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ polylogDomain} :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨hw0, hwinv⟩ ↦
    Filter.inter_mem (isOpen_ne.mem_nhds hw0)
      ((continuousAt_inv₀ hw0).preimage_mem_nhds (isOpen_polylogDomain.mem_nhds hwinv))

/-- General `(k - 1)`-th derivative identity for `seriesSymClosed` for all `1 ≤ k`. -/
theorem iteratedDeriv_seriesSymClosed_eq_polyQ_add_polyV (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (hp : p ≤ h) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ polylogDomain)
    (hzinv : z⁻¹ ∈ polylogDomain) :
    iteratedDeriv (k - 1) (seriesSymClosed a n rn p c) z =
      iteratedDeriv (k - 1) (fun w ↦ ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval w) z +
        polyQ a h n rn p 1 1 c k 0 z +
        ∑ i ∈ Finset.Icc 1 (a + h), polyQ a h n rn p 1 1 c k i z * polylogSym i z := by
  let g : ℕ → ℂ → ℂ := fun i w ↦ if i = 0 then 1 else polylogSym i w
  let Fsum : ℂ → ℂ := fun w ↦ ∑ i ∈ Finset.Icc 1 (a + h),
    ((initPoly (rn + n) (shiftedCoeff a n rn p c) i).map (Rat.castHom ℂ)).eval w * g i w
  have hfun_eq : seriesSymClosed a n rn p c =
      fun w ↦ ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval w + Fsum w := by
    ext w; rw [seriesSymClosed_def, sum_shiftedCoeff_initPoly_eval a h n rn p c hp polylogSym w]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      have : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simp [g, this]
  have hPV : ContDiffAt ℂ (k - 1)
      (fun w ↦ ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval w) z :=
    (contDiff_polynomial_eval _).contDiffAt
  have hFS : ContDiffAt ℂ (k - 1) Fsum z := by
    rw [show Fsum = fun w ↦ seriesSymClosed a n rn p c w -
        ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval w by ext w; rw [hfun_eq]; ring]
    exact (analyticAt_seriesSymClosed a n rn p c hz0 hz hzinv).contDiffAt.sub hPV
  rw [hfun_eq, iteratedDeriv_fun_add hPV hFS,
    iteratedDeriv_sum_evalDiff (a + h) (rn + n) 1 1 (shiftedCoeff a n rn p c) g isOpen_symDomain
      (fun _ hw ↦ hw.1) (fun _ hw ↦ ne_one_of_mem_polylogDomain hw.2.1)
      (fun w _ ↦ by simpa [g] using hasDerivAt_const w (1 : ℂ))
      (fun w hw ↦ (hasDerivAt_polylogSym_one hw.1 hw.2.1 hw.2.2).congr_deriv (by simp [g]))
      (fun i hi2 _ w hw ↦ by
        have hd := hasDerivAt_polylogSym_succ (m := i - 1) (by omega) hw.1 hw.2.1 hw.2.2
        rw [show i - 1 + 1 = i by omega] at hd
        simpa [g, show i ≠ 0 by omega, show i - 1 ≠ 0 by omega] using hd)
      hk ⟨hz0, hz, hzinv⟩]
  simp only [g, ↓reduceIte, mul_one, ← polyQ_zero]; rw [← add_assoc]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [ite_eq_right_iff.mpr (by have := (Finset.mem_Icc.mp hi).1; omega),
      polyQ_pos a h n rn p 1 1 c k (Finset.mem_Icc.mp hi).1 z]

/-- High-order derivative identity for `seriesSymClosed` (`n ≤ rn`, `p ≤ h`, `2 * rn + 2 ≤ k`). -/
theorem iteratedDeriv_seriesSymClosed_eq_polyQ (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (hp : p ≤ h) {k : ℕ} (hk : 2 * rn + 2 ≤ k) {z : ℂ}
    (hz0 : z ≠ 0) (hz : z ∈ polylogDomain) (hzinv : z⁻¹ ∈ polylogDomain) :
    iteratedDeriv (k - 1) (seriesSymClosed a n rn p c) z =
      polyQ a h n rn p 1 1 c k 0 z +
        ∑ i ∈ Finset.Icc 1 (a + h), polyQ a h n rn p 1 1 c k i z * polylogSym i z := by
  rw [iteratedDeriv_seriesSymClosed_eq_polyQ_add_polyV a h n rn p c hp (by omega) hz0 hz hzinv,
    iteratedDeriv_eval_eq_zero_of_natDegree_lt _
      (((Polynomial.natDegree_map_le (f := algebraMap ℚ ℂ) (p := polyV a n rn p c)).trans
        (natDegree_polyV_le a n rn p c h_rn)).trans_lt (by omega)) z, zero_add]

/-- Specialization of `iteratedDeriv_seriesSymClosed_eq_polyQ` to `‖z‖ = 1`, `z ≠ 1`. -/
theorem iteratedDeriv_seriesSymClosed_eq_polyQ_of_norm_eq_one (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (hp : p ≤ h) {k : ℕ} (hk : 2 * rn + 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    iteratedDeriv (k - 1) (seriesSymClosed a n rn p c) z =
      polyQ a h n rn p 1 1 c k 0 z +
        ∑ i ∈ Finset.Icc 1 (a + h), polyQ a h n rn p 1 1 c k i z * polylogSym i z :=
  iteratedDeriv_seriesSymClosed_eq_polyQ a h n rn p c h_rn hp hk
    (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
    (mem_polylogDomain_of_norm_le_one hz.le hz1)
    (inv_mem_polylogDomain_of_one_le_norm hz.ge hz1)

/-- High-order derivative identity for `seriesInfClosed` for `p ≤ h` and `rn + n + 1 ≤ k`. -/
theorem iteratedDeriv_seriesInfClosed_eq_polyQ (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (hp : p ≤ h) {k : ℕ} (hk : rn + n + 1 ≤ k) {z : ℂ} (hz0 : z ≠ 0)
    (hzinv : z⁻¹ ∈ polylogDomain) :
    iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) z =
      polyQ a h n rn p 1 0 c k 0 z +
        ∑ i ∈ Finset.Icc 1 (a + h),
          polyQ a h n rn p 1 0 c k i z * TauCeti.Polylog.polylog (i : ℤ) z⁻¹ := by
  let g : ℕ → ℂ → ℂ := fun i w ↦ if i = 0 then 1 else TauCeti.Polylog.polylog (i : ℤ) w⁻¹
  let Fsum : ℂ → ℂ := fun w ↦ ∑ i ∈ Finset.Icc 1 (a + h),
    ((initPoly (rn + n) (shiftedCoeff a n rn p c) i).map (Rat.castHom ℂ)).eval w * g i w
  have hfun_eq : seriesInfClosed a n rn p c =
      fun w ↦ ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval w + Fsum w := by
    ext w; rw [seriesInfClosed_def, sum_shiftedCoeff_initPoly_eval a h n rn p c hp
      (fun m u ↦ TauCeti.Polylog.polylog (m : ℤ) u⁻¹) w]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      have : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simp [g, this]
  have hPV : ContDiffAt ℂ (k - 1)
      (fun w ↦ ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval w) z :=
    (contDiff_polynomial_eval _).contDiffAt
  have hFS : ContDiffAt ℂ (k - 1) Fsum z := by
    rw [show Fsum = fun w ↦ seriesInfClosed a n rn p c w -
        ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval w by ext w; rw [hfun_eq]; ring]
    exact (analyticAt_seriesInfClosed a n rn p c hz0 hzinv).contDiffAt.sub hPV
  rw [hfun_eq, iteratedDeriv_fun_add hPV hFS]
  have hV0 : iteratedDeriv (k - 1)
      (fun w ↦ ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval w) z = 0 := by
    by_cases hrn0 : rn + n = 0
    · rw [polyVInf_eq_zero_of_add_eq_zero a n rn p c hrn0]; simp
    · exact iteratedDeriv_eval_eq_zero_of_natDegree_lt _
        (((Polynomial.natDegree_map_le (f := algebraMap ℚ ℂ) (p := polyVInf a n rn p c)).trans
          (natDegree_polyVInf_le a n rn p c)).trans_lt (by omega)) z
  rw [hV0, zero_add,
    iteratedDeriv_sum_evalDiff (a + h) (rn + n) 1 0 (shiftedCoeff a n rn p c) g isOpen_infDomain
      (fun _ hw ↦ hw.1) (fun w hw h1 ↦ ne_one_of_mem_polylogDomain (by simpa [h1] using hw.2) rfl)
      (fun w _ ↦ by simpa [g] using hasDerivAt_const w (1 : ℂ))
      (fun w hw ↦ (hasDerivAt_polylog_inv_one hw.1 hw.2).congr_deriv (by simp [g]))
      (fun i hi2 _ w hw ↦ by
        have hd := hasDerivAt_polylog_inv_succ (m := i - 1) (by omega) hw.1 hw.2
        rw [show (i - 1 + 1 : ℕ) = i by omega] at hd
        simpa [g, show i ≠ 0 by omega, show i - 1 ≠ 0 by omega] using hd)
      (by omega : 1 ≤ k) ⟨hz0, hzinv⟩]
  simp only [g, ↓reduceIte, mul_one, ← polyQ_zero]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [ite_eq_right_iff.mpr (by have := (Finset.mem_Icc.mp hi).1; omega),
      polyQ_pos a h n rn p 1 0 c k (Finset.mem_Icc.mp hi).1 z]

/-- Specialization of `iteratedDeriv_seriesInfClosed_eq_polyQ` to `1 ≤ ‖z‖` with `z ≠ 1`. -/
theorem iteratedDeriv_seriesInfClosed_eq_polyQ_of_one_le_norm (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (hp : p ≤ h) {k : ℕ} (hk : rn + n + 1 ≤ k) {z : ℂ} (hz : 1 ≤ ‖z‖) (hz1 : z ≠ 1) :
    iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) z =
      polyQ a h n rn p 1 0 c k 0 z +
        ∑ i ∈ Finset.Icc 1 (a + h),
          polyQ a h n rn p 1 0 c k i z * TauCeti.Polylog.polylog (i : ℤ) z⁻¹ :=
  iteratedDeriv_seriesInfClosed_eq_polyQ a h n rn p c hp hk
    (norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne')
    (inv_mem_polylogDomain_of_one_le_norm hz hz1)

end ShiftedPolynomials

/-! ### Part 2: Linear Form Coefficients `ellCoeff` and Cleared Polynomial Expansions -/

section LinearFormCoefficients

/-- The denominator-cleared linear-form coefficient $\ell^{(n)}_{p, k, i}(z_0)$. -/
noncomputable def ellCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) (z₀ : ℂ) (k i : ℕ) : ℂ :=
  (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
    ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
    polyQ a h n rn p α₀ α₁ c k i z₀

/-- Definitional unfolding of `Papers.arxiv_2109_10136.ellCoeff`. -/
theorem ellCoeff_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (q : ℕ) (z₀ : ℂ) (k i : ℕ) :
    ellCoeff a h n rn p α₀ α₁ c q z₀ k i =
      (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        polyQ a h n rn p α₀ α₁ c k i z₀ := by rfl

/-- Vanishing of `ellCoeff` above `b + p` when `c i₀ j₀ = 0` for `b < i₀ ≤ a` and `j₀ ≤ n`. -/
theorem ellCoeff_eq_zero_of_gt_add (a h b n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (q : ℕ) (z₀ : ℂ) (k : ℕ) {i : ℕ}
    (hi : b + p < i) : ellCoeff a h n rn p α₀ α₁ c q z₀ k i = 0 := by
  rw [ellCoeff_def, polyQ_eq_zero_of_gt_add a h b n rn p α₀ α₁ c hc k hi z₀, mul_zero]

/-- Cleared integer coefficient $\frac{\delta_k}{(k - 1)!} q_{k, i, j} \in \mathbb{Z}$. -/
noncomputable def clearedIntCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (k i j : ℕ) : ℤ :=
  ∑ I ∈ Finset.Icc 1 (a + h), ∑ T ∈ Finset.range (rn + n + 1),
    thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T

/-- Definitional unfolding of `Papers.arxiv_2109_10136.clearedIntCoeff`. -/
theorem clearedIntCoeff_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i j : ℕ) :
    clearedIntCoeff a h n rn p α₀ α₁ c k i j =
      ∑ I ∈ Finset.Icc 1 (a + h), ∑ T ∈ Finset.range (rn + n + 1),
        thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T := by rfl

/-- Rational cast of `clearedIntCoeff` at `i = 0` (`1 ≤ k`). -/
theorem cast_clearedIntCoeff_zero (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) {k : ℕ}
    (hk : 1 ≤ k) (j : ℕ) :
    ((clearedIntCoeff a h n rn p α₀ α₁ c k 0 j : ℤ) : ℚ) =
      ((deltaDenom (a + h) (rn + n) k : ℚ) / ((k - 1).factorial : ℚ)) *
        (clearedPolyZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k).coeff j := by
  rw [clearedIntCoeff_def, clearedPolyZero_coeff_eq_sum_thetaCoeff, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by
    rw [cast_thetaIntCoeff (a + h) (rn + n) α₀ α₁ hk 0 j I T, cast_shiftedIntCoeff, mul_assoc]

/-- Rational cast of `clearedIntCoeff` for `1 ≤ i` and `1 ≤ k`. -/
theorem cast_clearedIntCoeff_pos (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) {k i : ℕ}
    (hk : 1 ≤ k) (hi : 1 ≤ i) (j : ℕ) :
    ((clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℤ) : ℚ) =
      ((deltaDenom (a + h) (rn + n) k : ℚ) / ((k - 1).factorial : ℚ)) *
        (clearedPolyPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i).coeff j := by
  rw [clearedIntCoeff_def,
    clearedPolyPos_coeff_eq_sum_thetaCoeff (a + h) (rn + n) α₀ α₁ _ k hi j, Finset.mul_sum]
  push_cast; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by
    rw [cast_thetaIntCoeff (a + h) (rn + n) α₀ α₁ hk i j I T, cast_shiftedIntCoeff, mul_assoc]

private lemma eval_map_rat_eq_sum_range (P : ℚ[X]) {M : ℕ} (hdeg : P.natDegree ≤ M) (z : ℂ) :
    (P.map (Rat.castHom ℂ)).eval z =
      ∑ j ∈ Finset.range (M + 1), ((P.coeff j : ℚ) : ℂ) * z ^ j := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℂ)
    (Nat.lt_succ_of_le hdeg)]; rfl

/-- Polynomial sum expansion of `ellCoeff` for `1 ≤ i`, `1 ≤ k`, and `z₀ ≠ 0`. -/
theorem ellCoeff_pos_eq_sum_clearedIntCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) {z₀ : ℂ} (hz0 : z₀ ≠ 0) {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    ellCoeff a h n rn p α₀ α₁ c q z₀ k i =
      (q : ℂ) ^ (k - 1) * (1 - z₀) ^ (k - 1) *
        ∑ j ∈ Finset.range (rn + n + 1),
          (clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℂ) * (q : ℂ) ^ (rn + n) * z₀ ^ j := by
  rw [ellCoeff_def, polyQ_pos a h n rn p α₀ α₁ c k hi z₀, evalDiffPos_def,
    eval_map_rat_eq_sum_range _ (natDegree_clearedPolyPos_le (a + h) (rn + n) _ k i) z₀,
    show (q : ℂ) ^ (rn + n + k - 1) = (q : ℂ) ^ (k - 1) * (q : ℂ) ^ (rn + n) by
      rw [← pow_add]; congr 1; omega]
  have hzpow : z₀ ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hz0
  have hsum_eq : ∑ j ∈ Finset.range (rn + n + 1),
      (clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℂ) * (q : ℂ) ^ (rn + n) * z₀ ^ j =
      (q : ℂ) ^ (rn + n) * (((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        ∑ j ∈ Finset.range (rn + n + 1),
          (((clearedPolyPos (a + h) (rn + n) (shiftedCoeff a n rn p c) k i).coeff j : ℚ) : ℂ) *
            z₀ ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : (clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℂ) =
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
          (((clearedPolyPos (a + h) (rn + n)
            (shiftedCoeff a n rn p c) k i).coeff j : ℚ) : ℂ) := by
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using
        congrArg (Rat.cast : ℚ → ℂ) (cast_clearedIntCoeff_pos a h n rn p α₀ α₁ c hk hi j)
    rw [hcj]; ring
  rw [hsum_eq]; field_simp [hzpow]

/-- Polynomial sum expansion of `ellCoeff` at `i = 0` for `1 ≤ k`, `z₀ ≠ 0`, and `z₀ ≠ 1`. -/
theorem ellCoeff_zero_eq_sum_clearedIntCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ellCoeff a h n rn p α₀ α₁ c q z₀ k 0 =
      ∑ j ∈ Finset.range (rn + n + k),
        (clearedIntCoeff a h n rn p α₀ α₁ c k 0 j : ℂ) *
          (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ j := by
  have hdeg : (clearedPolyZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k).natDegree ≤
      rn + n + k - 1 := (natDegree_clearedPolyZero_le (a + h) (rn + n) α₀ α₁ _ k).trans (by omega)
  rw [ellCoeff_def, polyQ_zero, evalDiffZero_def, eval_map_rat_eq_sum_range _ hdeg z₀,
    show rn + n + k - 1 + 1 = rn + n + k by omega, mul_pow z₀ (1 - z₀) (k - 1)]
  have hzpow : z₀ ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hz0
  have h1zpow : (1 - z₀) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (sub_ne_zero.mpr hz1.symm)
  have hsum_eq : ∑ j ∈ Finset.range (rn + n + k),
      (clearedIntCoeff a h n rn p α₀ α₁ c k 0 j : ℂ) * (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ j =
      (q : ℂ) ^ (rn + n + k - 1) *
        (((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
          ∑ j ∈ Finset.range (rn + n + k),
            (((clearedPolyZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k).coeff j : ℚ) :
              ℂ) * z₀ ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : (clearedIntCoeff a h n rn p α₀ α₁ c k 0 j : ℂ) =
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
          (((clearedPolyZero (a + h) (rn + n) α₀ α₁ (shiftedCoeff a n rn p c) k).coeff j : ℚ) :
            ℂ) := by
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using
        congrArg (Rat.cast : ℚ → ℂ) (cast_clearedIntCoeff_zero a h n rn p α₀ α₁ c hk j)
    rw [hcj]; ring
  rw [hsum_eq]; field_simp [hzpow, h1zpow]

/-- Specialization of `ellCoeff` at `q = 1` and `z₀ = -1`. -/
theorem ellCoeff_one_neg_one (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) :
    ellCoeff a h n rn p α₀ α₁ c 1 (-1) k i =
      (-2 : ℂ) ^ (k - 1) * ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        polyQ a h n rn p α₀ α₁ c k i (-1) := by
  rw [ellCoeff_def]; simp only [Nat.cast_one, one_pow, one_mul]
  rw [show (-1 : ℂ) ^ (k - 1) * (1 - (-1 : ℂ)) ^ (k - 1) = (-2 : ℂ) ^ (k - 1) by
    rw [← mul_pow]; norm_num]

/-- Explicit integer value $\ell^{(n)}_{p, k, i} \in \mathbb{Z}$ at `q = 1, z₀ = -1`. -/
noncomputable def ellIntCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) : ℤ :=
  if k = 0 then 0
  else if i = 0 then
    ∑ j ∈ Finset.range (rn + n + k), clearedIntCoeff a h n rn p α₀ α₁ c k 0 j * (-1 : ℤ) ^ j
  else
    (2 : ℤ) ^ (k - 1) * ∑ j ∈ Finset.range (rn + n + 1),
      clearedIntCoeff a h n rn p α₀ α₁ c k i j * (-1 : ℤ) ^ j

/-- Definitional unfolding of `Papers.arxiv_2109_10136.ellIntCoeff`. -/
theorem ellIntCoeff_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) :
    ellIntCoeff a h n rn p α₀ α₁ c k i =
      if k = 0 then 0
      else if i = 0 then
        ∑ j ∈ Finset.range (rn + n + k), clearedIntCoeff a h n rn p α₀ α₁ c k 0 j * (-1 : ℤ) ^ j
      else
        (2 : ℤ) ^ (k - 1) * ∑ j ∈ Finset.range (rn + n + 1),
          clearedIntCoeff a h n rn p α₀ α₁ c k i j * (-1 : ℤ) ^ j := by rfl

/-- Casting `ellIntCoeff` to `ℂ` recovers `ellCoeff` at `q = 1, z₀ = -1`. -/
@[simp]
theorem cast_ellIntCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) :
    ((ellIntCoeff a h n rn p α₀ α₁ c k i : ℤ) : ℂ) =
      ellCoeff a h n rn p α₀ α₁ c 1 (-1) k i := by
  rw [ellIntCoeff_def]; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ellCoeff_def, polyQ_def, evalDiffZero_def, evalDiffPos_def]
  · rw [ite_eq_right_iff.mpr (by omega)]; rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim),
        ellCoeff_zero_eq_sum_clearedIntCoeff a h n rn p α₀ α₁ c 1 (by norm_num) (by norm_num) hk]
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [ite_eq_right_iff.mpr (by omega),
        ellCoeff_pos_eq_sum_clearedIntCoeff a h n rn p α₀ α₁ c 1 (by norm_num) hk hi]
      push_cast; congr 1; · norm_num
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every coefficient `ellCoeff a h n rn p α₀ α₁ c 1 (-1) k i` is a rational integer. -/
theorem ellCoeff_neg_one_isInt (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) :
    ∃ m : ℤ, ellCoeff a h n rn p α₀ α₁ c 1 (-1) k i = (m : ℂ) :=
  ⟨ellIntCoeff a h n rn p α₀ α₁ c k i, (cast_ellIntCoeff a h n rn p α₀ α₁ c k i).symm⟩

/-- Vanishing of `ellIntCoeff` above `b + p` when `c i₀ j₀ = 0` for `b < i₀ ≤ a` and `j₀ ≤ n`. -/
theorem ellIntCoeff_eq_zero_of_gt_add (a h b n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (k : ℕ) {i : ℕ} (hi : b + p < i) :
    ellIntCoeff a h n rn p α₀ α₁ c k i = 0 := by
  exact_mod_cast (cast_ellIntCoeff a h n rn p α₀ α₁ c k i).trans
    (ellCoeff_eq_zero_of_gt_add a h b n rn p α₀ α₁ c hc 1 (-1) k hi)

/-- Linear-form identity at `z₀ = -1` for `2 * rn + 2 ≤ k`:
$(-2)^{k-1} \frac{\delta_k}{(k-1)!} S_{n, p}^{(k-1)}(-1) = \ell^{(n)}_{p, k, 0} +
\sum_{i=1}^{a+h} \ell^{(n)}_{p, k, i} (1 - (-1)^i) \mathrm{Li}_i(-1)$. -/
theorem linear_form_neg_one_eq (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ) (h_rn : n ≤ rn) (hp : p ≤ h)
    {k : ℕ} (hk : 2 * rn + 2 ≤ k) :
    (-2 : ℂ) ^ (k - 1) * ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        iteratedDeriv (k - 1) (seriesSymClosed a n rn p c) (-1) =
      (ellIntCoeff a h n rn p 1 1 c k 0 : ℂ) +
        ∑ i ∈ Finset.Icc 1 (a + h),
          (ellIntCoeff a h n rn p 1 1 c k i : ℂ) *
            ((1 - (-1 : ℂ) ^ i) * TauCeti.Polylog.polylog (i : ℤ) (-1)) := by
  rw [iteratedDeriv_seriesSymClosed_eq_polyQ_of_norm_eq_one a h n rn p c h_rn hp hk
    (by norm_num) (by norm_num), mul_add, Finset.mul_sum, cast_ellIntCoeff, ellCoeff_one_neg_one]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cast_ellIntCoeff, ellCoeff_one_neg_one, polylogSym_def, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  ring

/-- Truncated linear-form identity at `z₀ = -1` summing over `1 ≤ i ≤ b + h` when `b ≤ a`,
`p ≤ h`, and `c i₀ j₀ = 0` for all `b < i₀ ≤ a` and `j₀ ≤ n`. -/
theorem linear_form_neg_one_truncated_eq (a h b n rn p : ℕ) (c : ℕ → ℕ → ℤ) (hba : b ≤ a)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (h_rn : n ≤ rn) (hp : p ≤ h)
    {k : ℕ} (hk : 2 * rn + 2 ≤ k) :
    (-2 : ℂ) ^ (k - 1) * ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        iteratedDeriv (k - 1) (seriesSymClosed a n rn p c) (-1) =
      (ellIntCoeff a h n rn p 1 1 c k 0 : ℂ) +
        ∑ i ∈ Finset.Icc 1 (b + h),
          (ellIntCoeff a h n rn p 1 1 c k i : ℂ) *
            ((1 - (-1 : ℂ) ^ i) * TauCeti.Polylog.polylog (i : ℤ) (-1)) := by
  rw [linear_form_neg_one_eq a h n rn p c h_rn hp hk]; congr 1; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  rw [ellIntCoeff_eq_zero_of_gt_add a h b n rn p 1 1 c hc k (by omega : b + p < i)]; simp

/-- General polylogarithm linear-form identity at `z₀` (`1 ≤ ‖z₀‖`, `z₀ ≠ 1`) for
`rn + n + 1 ≤ k` and `p ≤ h`. -/
theorem linear_form_polylog_eq (a h n rn p : ℕ) (c : ℕ → ℕ → ℤ) (q : ℕ) (hp : p ≤ h)
    {k : ℕ} (hk : rn + n + 1 ≤ k) {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1) :
    (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) z₀ =
      ellCoeff a h n rn p 1 0 c q z₀ k 0 +
        ∑ i ∈ Finset.Icc 1 (a + h),
          ellCoeff a h n rn p 1 0 c q z₀ k i * TauCeti.Polylog.polylog (i : ℤ) z₀⁻¹ := by
  rw [iteratedDeriv_seriesInfClosed_eq_polyQ_of_one_le_norm a h n rn p c hp hk hz hz1,
    mul_add, Finset.mul_sum, ← ellCoeff_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← ellCoeff_def]

/-- Truncated general polylogarithm linear-form identity summing over `1 ≤ i ≤ b + h` when
`b ≤ a`, `p ≤ h`, and `c i₀ j₀ = 0` for all `b < i₀ ≤ a` and `j₀ ≤ n`. -/
theorem linear_form_polylog_truncated_eq (a h b n rn p : ℕ) (c : ℕ → ℕ → ℤ) (hba : b ≤ a)
    (hc : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0) (q : ℕ) (hp : p ≤ h)
    {k : ℕ} (hk : rn + n + 1 ≤ k) {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1) :
    (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) z₀ =
      ellCoeff a h n rn p 1 0 c q z₀ k 0 +
        ∑ i ∈ Finset.Icc 1 (b + h),
          ellCoeff a h n rn p 1 0 c q z₀ k i * TauCeti.Polylog.polylog (i : ℤ) z₀⁻¹ := by
  rw [linear_form_polylog_eq a h n rn p c q hp hk hz hz1]; congr 1; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  rw [ellCoeff_eq_zero_of_gt_add a h b n rn p 1 0 c hc q z₀ k (by omega : b + p < i), zero_mul]

end LinearFormCoefficients

/-! ### Part 3: Algebraic Integrality and House Bounds for `ellCoeff` -/

section AlgebraicIntegralityAndHouseBounds

private lemma eval_map_rat_mem_intermediateField {K : IntermediateField ℚ ℂ} (P : ℚ[X])
    {z : ℂ} (hz : z ∈ K) : (P.map (Rat.castHom ℂ)).eval z ∈ K := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, Polynomial.eval_add]; exact K.add_mem hp hq
  | monomial m r =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    simp only [Rat.coe_castHom, Rat.cast_def]
    exact K.mul_mem (K.div_mem (K.intCast_mem r.num) (K.natCast_mem r.den)) (pow_mem hz m)

/-- For any intermediate field `K` containing `z₀`, `ellCoeff` lies in `K`. -/
theorem ellCoeff_mem_intermediateField {K : IntermediateField ℚ ℂ} (a h n rn p : ℕ)
    (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (q : ℕ) {z₀ : ℂ} (hz : z₀ ∈ K) (k i : ℕ) :
    ellCoeff a h n rn p α₀ α₁ c q z₀ k i ∈ K := by
  rw [ellCoeff_def]
  refine K.mul_mem (K.mul_mem (K.mul_mem
    (K.mul_mem (pow_mem (K.natCast_mem q) _) (pow_mem hz _))
    (pow_mem (K.sub_mem K.one_mem hz) _))
    (K.div_mem (K.natCast_mem _) (K.natCast_mem _))) ?_
  rw [polyQ_def]; split_ifs
  · rw [evalDiffZero_def]
    exact K.div_mem (eval_map_rat_mem_intermediateField _ hz)
      (pow_mem (K.mul_mem hz (K.sub_mem K.one_mem hz)) _)
  · rw [evalDiffPos_def]
    exact K.div_mem (eval_map_rat_mem_intermediateField _ hz) (pow_mem hz _)

/-- `ellCoeff` belongs to the simple extension `ℚ⟮z₀⟯`. -/
theorem ellCoeff_mem_adjoin (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) (z₀ : ℂ) (k i : ℕ) :
    ellCoeff a h n rn p α₀ α₁ c q z₀ k i ∈ (ℚ⟮z₀⟯ : IntermediateField ℚ ℂ) :=
  ellCoeff_mem_intermediateField a h n rn p α₀ α₁ c q
    (IntermediateField.mem_adjoin_simple_self ℚ z₀) k i

/-- The linear-form coefficient $\ell^{(n)}_{p, k, i}(z_0)$ viewed as an element of `ℚ⟮z₀⟯`. -/
noncomputable def ellAlgCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) (z₀ : ℂ) (k i : ℕ) : ℚ⟮z₀⟯ :=
  ⟨ellCoeff a h n rn p α₀ α₁ c q z₀ k i, ellCoeff_mem_adjoin a h n rn p α₀ α₁ c q z₀ k i⟩

/-- Definitional unfolding of `Papers.arxiv_2109_10136.ellAlgCoeff`. -/
theorem ellAlgCoeff_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) (z₀ : ℂ) (k i : ℕ) :
    ellAlgCoeff a h n rn p α₀ α₁ c q z₀ k i =
      ⟨ellCoeff a h n rn p α₀ α₁ c q z₀ k i,
        ellCoeff_mem_adjoin a h n rn p α₀ α₁ c q z₀ k i⟩ := by rfl

/-- Coercion of `ellAlgCoeff` to `ℂ` recovers `ellCoeff`. -/
@[simp]
theorem coe_ellAlgCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (q : ℕ) (z₀ : ℂ) (k i : ℕ) :
    ((ellAlgCoeff a h n rn p α₀ α₁ c q z₀ k i : ℚ⟮z₀⟯) : ℂ) =
      ellCoeff a h n rn p α₀ α₁ c q z₀ k i := by
  rw [ellAlgCoeff_def]

private lemma isIntegral_natCast_pow_mul_pow {q M j : ℕ} {z₀ : ℂ}
    (hqz : IsIntegral ℤ ((q : ℂ) * z₀)) (hj : j ≤ M) :
    IsIntegral ℤ ((q : ℂ) ^ M * z₀ ^ j) := by
  rw [show (q : ℂ) ^ M * z₀ ^ j = (q : ℂ) ^ (M - j) * ((q : ℂ) * z₀) ^ j by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]]
  exact ((isIntegral_natCast (R := ℤ) (B := ℂ) q).pow _).mul (hqz.pow _)

private lemma isIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, IsIntegral ℤ (f x)) : IsIntegral ℤ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_zero (R := ℤ) (B := ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Algebraic integrality of `ellCoeff` over `ℤ` when `1 ≤ k`, `z₀ ≠ 0`, `z₀ ≠ 1`, and `q * z₀`
is integral over `ℤ`. -/
theorem isIntegral_ellCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (q : ℕ)
    {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) (hqz : IsIntegral ℤ ((q : ℂ) * z₀))
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    IsIntegral ℤ (ellCoeff a h n rn p α₀ α₁ c q z₀ k i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ellCoeff_zero_eq_sum_clearedIntCoeff a h n rn p α₀ α₁ c q hz0 hz1 hk]
    refine isIntegral_finset_sum _ _ fun j hj ↦ ?_
    rw [mul_assoc]
    exact (isIntegral_intCast _).mul
      (isIntegral_natCast_pow_mul_pow hqz (by have := Finset.mem_range.mp hj; omega))
  · rw [ellCoeff_pos_eq_sum_clearedIntCoeff a h n rn p α₀ α₁ c q hz0 hk hi,
      show (q : ℂ) ^ (k - 1) * (1 - z₀) ^ (k - 1) = ((q : ℂ) - (q : ℂ) * z₀) ^ (k - 1) by
        rw [← mul_pow]; congr 1; ring]
    refine (((isIntegral_natCast (R := ℤ) (B := ℂ) q).sub hqz).pow (k - 1)).mul
      (isIntegral_finset_sum _ _ fun j hj ↦ ?_)
    rw [mul_assoc]
    exact (isIntegral_intCast _).mul
      (isIntegral_natCast_pow_mul_pow hqz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Algebraic integrality of `ellAlgCoeff` in `ℚ⟮z₀⟯` over `ℤ`. -/
theorem isIntegral_ellAlgCoeff (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (q : ℕ)
    {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) (hqz : IsIntegral ℤ ((q : ℂ) * z₀))
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    IsIntegral ℤ (ellAlgCoeff a h n rn p α₀ α₁ c q z₀ k i) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮z₀⟯) (B := ℂ)).mp
    (isIntegral_ellCoeff a h n rn p α₀ α₁ c q hz0 hz1 hqz hk i)

/-- Explicit upper bound on `|(clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℝ)|` when `1 ≤ k`,
`p ≤ h ≤ a`, and `max |α₀| |α₁| ≤ 1`. -/
theorem abs_clearedIntCoeff_le (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (hp : p ≤ h) (hh : h ≤ a) (hα : max |α₀| |α₁| ≤ 1) {k : ℕ} (hk : 1 ≤ k) (i j : ℕ)
    {C : ℝ} (hc : ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1), |(c i₀ j₀ : ℝ)| ≤ C) :
    |(clearedIntCoeff a h n rn p α₀ α₁ c k i j : ℝ)| ≤
      (a : ℝ) * (n + 1 : ℝ) * (a.ascFactorial a : ℝ) * (k : ℝ) ^ (2 * a + 1) *
        (8 : ℝ) ^ max (rn + n) k * (deltaDenom (a + h) (rn + n) k : ℝ) * C := by
  have htheta : ∀ I T : ℕ, |(thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℝ)| ≤
      (k : ℝ) ^ (2 * a + 1) * (8 : ℝ) ^ max (rn + n) k * (deltaDenom (a + h) (rn + n) k : ℝ) := by
    intro I T
    rw [show ((thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℤ) : ℝ) =
      (((thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℤ) : ℚ) : ℝ) by simp,
      cast_thetaIntCoeff (a + h) (rn + n) α₀ α₁ hk i j I T]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h0R : |(((deltaDenom (a + h) (rn + n) k : ℚ) / ((k - 1).factorial : ℚ) *
          thetaCoeff (a + h) (rn + n) α₀ α₁ k 0 j I T : ℚ) : ℝ)| ≤
          ((max |α₀| |α₁| : ℤ) : ℝ) * ((k : ℝ) ^ (a + h + 1) * (8 : ℝ) ^ max (rn + n) k *
            (deltaDenom (a + h) (rn + n) k : ℝ)) := by
        exact_mod_cast abs_thetaCoeff_zero_le (a + h) (rn + n) α₀ α₁ hk j I T
      refine (h0R.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hα : _ ≤ (1 : ℝ))
        (by positivity))).trans ?_
      rw [one_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast hk) (by omega)) (by positivity)) (by positivity)
    · have hpR : |(((deltaDenom (a + h) (rn + n) k : ℚ) / ((k - 1).factorial : ℚ) *
          thetaCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℚ) : ℝ)| ≤
          (k : ℝ) ^ (a + h) * (2 : ℝ) ^ (rn + n) * (deltaDenom (a + h) (rn + n) k : ℝ) := by
        exact_mod_cast abs_thetaCoeff_pos_le (a + h) (rn + n) α₀ α₁ hk hi j I T
      exact hpR.trans (mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by exact_mod_cast hk) (by omega))
        ((pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ≤ 8) _).trans
          (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)))
        (by positivity) (by positivity)) (by positivity))
  rw [clearedIntCoeff_def]
  have htrim : (∑ I ∈ Finset.Icc 1 (a + h), ∑ T ∈ Finset.range (rn + n + 1),
      thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T) =
      ∑ I ∈ Finset.Icc (p + 1) (a + p), ∑ T ∈ Finset.range (rn + n + 1),
        thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
      (fun I _ hnot ↦ Finset.sum_eq_zero fun T _ ↦ mul_eq_zero_of_right _ ?_)).symm
    rw [Finset.mem_Icc] at hnot; rw [shiftedIntCoeff_def, ite_eq_right_iff]; intro _; omega
  have htrim2 : (∑ I ∈ Finset.Icc (p + 1) (a + p), ∑ T ∈ Finset.range (rn + n + 1),
      thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T) =
      ∑ I ∈ Finset.Icc (p + 1) (a + p), ∑ T ∈ Finset.Icc rn (rn + n),
        thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T * shiftedIntCoeff a n rn p c I T := by
    refine Finset.sum_congr rfl fun I _ ↦ (Finset.sum_subset (fun T hT ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hT).2; omega))
      fun T _ hnot ↦ mul_eq_zero_of_right _ ?_).symm
    rw [Finset.mem_Icc] at hnot; rw [shiftedIntCoeff_def, ite_eq_right_iff]; intro _; omega
  rw [htrim, htrim2]; push_cast
  let B : ℝ := (k : ℝ) ^ (2 * a + 1) * (8 : ℝ) ^ max (rn + n) k *
    (deltaDenom (a + h) (rn + n) k : ℝ) * ((a.ascFactorial a : ℝ) * C)
  have hterm : ∀ I ∈ Finset.Icc (p + 1) (a + p), ∀ T ∈ Finset.Icc rn (rn + n),
      |(thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℝ) *
        (shiftedIntCoeff a n rn p c I T : ℝ)| ≤ B := by
    intro I hI T hT; rw [Finset.mem_Icc] at hI hT; rw [abs_mul]
    refine mul_le_mul (htheta I T) ?_ (abs_nonneg _) (by positivity)
    rw [shiftedIntCoeff_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hI.1, hI.2, hT.1, hT.2⟩).elim)]
    push_cast; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (a := ((I - p).ascFactorial p : ℝ)) (Nat.cast_nonneg _), mul_comm]
    have hasc : (I - p).ascFactorial p ≤ a.ascFactorial a := by
      have h1 : ∀ u v m : ℕ, u ≤ v → u.ascFactorial m ≤ v.ascFactorial m := by
        intro u v m huv; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]; exact Nat.mul_le_mul (by omega) ih
      have h2 : ∀ v m₁ m₂ : ℕ, 1 ≤ v → m₁ ≤ m₂ → v.ascFactorial m₁ ≤ v.ascFactorial m₂ := by
        intro v m₁ m₂ hv hm; induction hm with
        | refl => exact le_rfl
        | step _ ih =>
          rw [Nat.ascFactorial_succ]; exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))
      exact (h1 (I - p) a p (by omega)).trans (h2 a p a (by omega) (by omega))
    exact mul_le_mul (by exact_mod_cast hasc)
      (hc (I - p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (T - rn) (Finset.mem_range.mpr (by omega))) (abs_nonneg _) (Nat.cast_nonneg _)
  have hcardT : (Finset.Icc rn (rn + n)).card = n + 1 := by simp; omega
  calc
    |∑ I ∈ Finset.Icc (p + 1) (a + p), ∑ T ∈ Finset.Icc rn (rn + n),
        (thetaIntCoeff (a + h) (rn + n) α₀ α₁ k i j I T : ℝ) *
          (shiftedIntCoeff a n rn p c I T : ℝ)|
        ≤ ∑ I ∈ Finset.Icc (p + 1) (a + p), ∑ T ∈ Finset.Icc rn (rn + n), B :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I hI ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT ↦ hterm I hI T hT))
    _ = (a : ℝ) * (n + 1 : ℝ) * B := by simp [Finset.sum_const, hcardT, nsmul_eq_mul, mul_assoc]
    _ = _ := by dsimp only [B]; ring

private lemma isAlgebraic_and_house_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, IsAlgebraic ℚ (f x)) :
    IsAlgebraic ℚ (∑ x ∈ s, f x) ∧
      TauCeti.house (∑ x ∈ s, f x) ≤ ∑ x ∈ s, TauCeti.house (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero (R := ℚ) (A := ℂ)
  | insert a s ha ih =>
    have hfa : IsAlgebraic ℚ (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs, hle⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add hs, (TauCeti.house_add_le hfa hs).trans (by linarith)⟩

/-- Growth base $\beta = \chi (8 e^3 (2a + 1))^\kappa
(q \max(1, \overline{|z_0|}, \overline{|1 - z_0|}))^{\kappa + r + 1}$ for `ellCoeff`. -/
noncomputable def betaConst (a : ℕ) (χ r κ : ℝ) (q : ℕ) (z₀ : ℂ) : ℝ :=
  χ * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ *
    ((q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀)))) ^ (κ + r + 1)

/-- Definitional unfolding of `Papers.arxiv_2109_10136.betaConst`. -/
theorem betaConst_def (a : ℕ) (χ r κ : ℝ) (q : ℕ) (z₀ : ℂ) :
    betaConst a χ r κ q z₀ =
      χ * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ *
        ((q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀)))) ^ (κ + r + 1) := by
  rfl

/-- Positivity of `betaConst` when `0 < χ` and `1 ≤ q`. -/
theorem betaConst_pos (a : ℕ) {χ : ℝ} (hχ : 0 < χ) (r κ : ℝ) {q : ℕ} (hq : 1 ≤ q) (z₀ : ℂ) :
    0 < betaConst a χ r κ q z₀ := by
  rw [betaConst_def]
  have : (0 : ℝ) < (q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀))) :=
    mul_pos (by exact_mod_cast hq) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  positivity

/-- Strict lower bound `1 < betaConst` when `1 ≤ χ`, `0 < κ`, `0 ≤ κ + r + 1`, and `1 ≤ q`. -/
theorem one_lt_betaConst (a : ℕ) {χ r κ : ℝ} (hχ : 1 ≤ χ) (hκ : 0 < κ) (hκr : 0 ≤ κ + r + 1)
    {q : ℕ} (hq : 1 ≤ q) (z₀ : ℂ) : 1 < betaConst a χ r κ q z₀ := by
  rw [betaConst_def]
  have hb1 : 1 < (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ := Real.one_lt_rpow
    (by have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 3); have := Nat.cast_nonneg (α := ℝ) a
        nlinarith) hκ
  have hb2 : 1 ≤
      ((q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀)))) ^ (κ + r + 1) :=
    Real.one_le_rpow (by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀))) :=
          mul_le_mul (by exact_mod_cast hq) (le_max_left _ _) zero_le_one (Nat.cast_nonneg _)) hκr
  have : 1 < χ * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ := by nlinarith
  nlinarith

/-- Every polynomial multiple `C * n ^ d` is eventually bounded above by `exp (ε * n)` for
`0 < ε`. -/
theorem eventually_pow_mul_le_exp {C ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ d ≤ Real.exp (ε * (n : ℝ)) := by
  by_cases hC : C ≤ 0
  · exact Eventually.of_forall fun n ↦
      (mul_nonpos_of_nonpos_of_nonneg hC (by positivity)).trans (Real.exp_pos _).le
  push Not at hC
  have htend := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop' hε)
  filter_upwards [htend.eventually (gt_mem_nhds (div_pos (pow_pos hε d) hC))] with n hn
  have h0 : ε ^ d * (n : ℝ) ^ d * Real.exp (-(ε * (n : ℝ))) < ε ^ d / C := by
    dsimp only [Function.comp_def] at hn; rwa [← mul_pow]
  have hmul : ε ^ d * (C * (n : ℝ) ^ d * Real.exp (-(ε * (n : ℝ)))) < ε ^ d * 1 := by
    have hmul0 := mul_lt_mul_of_pos_left h0 hC
    rwa [show C * (ε ^ d * (n : ℝ) ^ d * Real.exp (-(ε * (n : ℝ)))) =
        ε ^ d * (C * (n : ℝ) ^ d * Real.exp (-(ε * (n : ℝ)))) by ring,
      show C * (ε ^ d / C) = ε ^ d * 1 by field_simp [hC.ne']] at hmul0
  have h2 := lt_of_mul_lt_mul_left hmul (pow_pos hε d).le
  calc C * (n : ℝ) ^ d
      = C * (n : ℝ) ^ d * Real.exp (-(ε * (n : ℝ))) * Real.exp (ε * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (ε * (n : ℝ)) := mul_le_mul_of_nonneg_right h2.le (Real.exp_pos _).le
    _ = Real.exp (ε * (n : ℝ)) := one_mul _

/-- Asymptotic house upper bound for `ellCoeff` along `Filter.atTop ⊓ Filter.principal Nset`,
valid simultaneously for both `(1, 1)` and `(1, 0)` (and any `max |α₀| |α₁| ≤ 1`). -/
theorem house_ellCoeff_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {α₀ α₁ : ℤ} (hα : max |α₀| |α₁| ≤ 1)
    {χ r κ : ℝ} (hχ : 1 ≤ χ) (hr : 0 ≤ r) (hκ : r + 1 ≤ κ)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz_alg : IsAlgebraic ℚ z₀) (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn : ℕ → ℕ} (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ i ≤ a + h, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        TauCeti.house (ellCoeff a h n (rn n) p α₀ α₁ (c n) q z₀ k i) ≤
          (betaConst a χ r κ q z₀) ^ ((1 + ε) * (n : ℝ)) := by
  intro ε hε
  let β := betaConst a χ r κ q z₀
  have hκ_pos : 0 < κ := by linarith
  have hβ1 : 1 < β := one_lt_betaConst a hχ hκ_pos (by linarith) hq z₀
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  let H : ℝ := max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀)))
  have hH1 : 1 ≤ H := le_max_left _ _
  have hzH : TauCeti.house z₀ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h1zH : TauCeti.house (1 - z₀) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hqH1 : 1 ≤ (q : ℝ) * H := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (q : ℝ) * H := mul_le_mul (by exact_mod_cast hq) hH1 zero_le_one (Nat.cast_nonneg _)
  have h1z_alg : IsAlgebraic ℚ (1 - z₀) := (isAlgebraic_one (R := ℚ) (A := ℂ)).sub hz_alg
  have hdel_ev : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom (a + h) (rn n + n) k : ℕ) : ℝ) ≤
        (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (deltaDenom_eventually_le (by omega : 1 ≤ a + h))
    refine eventually_atTop.mpr ⟨N₀, fun n hn k hk ↦ (hN₀ (rn n + n) (by omega) k hk).trans ?_⟩
    refine pow_le_pow_left₀ (by positivity) ?_ _; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : a + h + 1 ≤ 2 * a + 1))
      (Real.exp_pos 3).le
  let Cpoly : ℝ := (2 * κ + 1) * (a : ℝ) * 2 * (a.ascFactorial a : ℝ) * κ ^ (2 * a + 1)
  have hpoly_ev := eventually_pow_mul_le_exp (C := Cpoly)
    (mul_pos (half_pos hε) (Real.log_pos hβ1)) (2 * a + 3)
  filter_upwards [h_c_bound (ε / 2) (half_pos hε),
    (hdel_ev.and (hpoly_ev.and (eventually_ge_atTop 1))).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self Nset)] with n hc_n ⟨hdel_n, hpoly_n, hn1⟩ hnN
    p hp i _ k hk1 hkκ
  let N := rn n + n
  have hNr : (N : ℝ) = (r + 1) * (n : ℝ) := by dsimp only [N]; rw [Nat.cast_add, hrn n hnN]; ring
  let M_c : ℝ := (a : ℝ) * (n + 1 : ℝ) * (a.ascFactorial a : ℝ) * (k : ℝ) ^ (2 * a + 1) *
    (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) * χ ^ ((1 + ε / 2) * (n : ℝ))
  have hB_cle : ∀ j : ℕ, |(clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k i j : ℝ)| ≤ M_c := by
    intro j
    have habs := abs_clearedIntCoeff_le a h n (rn n) p α₀ α₁ (c n) hp hh hα hk1 i j hc_n
    have h8del : (8 : ℝ) ^ max N k * (deltaDenom (a + h) N k : ℝ) ≤
        (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) := by
      refine (?_ : _ ≤ (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ ((max N k : ℕ) : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le
          (by have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 3)
              have := Nat.cast_nonneg (α := ℝ) a; nlinarith)
          (by rw [Nat.cast_max, hNr]
              exact max_le (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n)) hkκ))
      rw [Real.rpow_natCast]
      calc (8 : ℝ) ^ max N k * (deltaDenom (a + h) N k : ℝ)
          ≤ (8 : ℝ) ^ max N k * (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max N k :=
            mul_le_mul_of_nonneg_left (hdel_n k hk1) (by positivity)
        _ = (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max N k := by rw [← mul_pow]; ring_nf
    refine habs.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
    rw [mul_assoc _ ((8 : ℝ) ^ max N k)]; exact mul_le_mul_of_nonneg_left h8del (by positivity)
  have hM_nn : 0 ≤ M_c := by
    dsimp only [M_c]; have := Real.rpow_nonneg (by positivity : 0 ≤ χ) ((1 + ε / 2) * (n : ℝ))
    positivity
  have hterm_bound : ∀ (M j : ℕ), j ≤ M →
      TauCeti.house ((clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k i j : ℂ) *
        (q : ℂ) ^ M * z₀ ^ j) ≤ M_c * ((q : ℝ) * H) ^ M := by
    intro M j hjle
    let m_int : ℤ := clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k i j
    have hm_alg : IsAlgebraic ℚ (m_int : ℂ) := isAlgebraic_intCast m_int
    have hqM_alg : IsAlgebraic ℚ ((q : ℂ) ^ M) := (isAlgebraic_natCast (R := ℚ) (A := ℂ) q).pow M
    have h1 := TauCeti.house_mul_le (hm_alg.mul hqM_alg) (hz_alg.pow j)
    have h2 := TauCeti.house_mul_le hm_alg hqM_alg
    rw [TauCeti.house_pow] at h1
    rw [TauCeti.house_intCast, TauCeti.house_pow, TauCeti.house_natCast] at h2
    have hz_le : TauCeti.house z₀ ^ j ≤ H ^ M :=
      (pow_le_pow_left₀ (TauCeti.house_nonneg z₀) hzH j).trans (pow_le_pow_right₀ hH1 hjle)
    calc TauCeti.house ((m_int : ℂ) * (q : ℂ) ^ M * z₀ ^ j)
        ≤ (|(m_int : ℝ)| * (q : ℝ) ^ M) * TauCeti.house z₀ ^ j :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (TauCeti.house_nonneg z₀) j))
      _ ≤ (M_c * (q : ℝ) ^ M) * H ^ M :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hB_cle j) (by positivity)) hz_le
            (pow_nonneg (TauCeti.house_nonneg z₀) j) (by positivity)
      _ = M_c * ((q : ℝ) * H) ^ M := by rw [mul_pow]; ring
  have hhouse_step : TauCeti.house (ellCoeff a h n (rn n) p α₀ α₁ (c n) q z₀ k i) ≤
      (N + k : ℝ) * M_c * ((q : ℝ) * H) ^ (N + k - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ellCoeff_zero_eq_sum_clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) q hz0 hz1 hk1]
      have halg : ∀ j ∈ Finset.range (N + k),
          IsAlgebraic ℚ ((clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k 0 j : ℂ) *
            (q : ℂ) ^ (N + k - 1) * z₀ ^ j) := fun j _ ↦
        ((isAlgebraic_intCast _).mul ((isAlgebraic_natCast _).pow _)).mul (hz_alg.pow j)
      exact (isAlgebraic_and_house_sum_le _ _ halg).2.trans
        ((Finset.sum_le_sum fun j hj ↦ hterm_bound (N + k - 1) j
          (by have := Finset.mem_range.mp hj; omega)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, Nat.cast_add]))
    · rw [ellCoeff_pos_eq_sum_clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) q hz0 hk1 hi]
      have halg_sum : ∀ j ∈ Finset.range (N + 1),
          IsAlgebraic ℚ ((clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k i j : ℂ) *
            (q : ℂ) ^ N * z₀ ^ j) := fun j _ ↦
        ((isAlgebraic_intCast _).mul ((isAlgebraic_natCast _).pow _)).mul (hz_alg.pow j)
      obtain ⟨hsum_alg, hsum_le⟩ := isAlgebraic_and_house_sum_le _ _ halg_sum
      have hq1_alg : IsAlgebraic ℚ ((q : ℂ) ^ (k - 1)) :=
        (isAlgebraic_natCast (R := ℚ) (A := ℂ) q).pow (k - 1)
      have h1z_pow_alg : IsAlgebraic ℚ ((1 - z₀) ^ (k - 1)) := h1z_alg.pow (k - 1)
      have houter1 := TauCeti.house_mul_le (hq1_alg.mul h1z_pow_alg) hsum_alg
      have houter2 := TauCeti.house_mul_le hq1_alg h1z_pow_alg
      rw [TauCeti.house_pow, TauCeti.house_natCast, TauCeti.house_pow] at houter2
      have h1z_pow : (q : ℝ) ^ (k - 1) * TauCeti.house (1 - z₀) ^ (k - 1) ≤
          ((q : ℝ) * H) ^ (k - 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (TauCeti.house_nonneg _) h1zH _) (by positivity)
      have hsum_bd : ∑ x ∈ Finset.range (N + 1),
          TauCeti.house ((clearedIntCoeff a h n (rn n) p α₀ α₁ (c n) k i x : ℂ) *
            (q : ℂ) ^ N * z₀ ^ x) ≤ (N + k : ℝ) * (M_c * ((q : ℝ) * H) ^ N) := by
        refine (Finset.sum_le_sum fun j hj ↦
          hterm_bound N j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + 1 ≤ N + k))
          (by positivity)
      refine houter1.trans ((mul_le_mul (houter2.trans h1z_pow) (hsum_le.trans hsum_bd)
        (TauCeti.house_nonneg _) (by positivity)).trans_eq ?_)
      rw [show ((q : ℝ) * H) ^ (k - 1) * ((N + k : ℝ) * (M_c * ((q : ℝ) * H) ^ N)) =
        (N + k : ℝ) * M_c * (((q : ℝ) * H) ^ (k - 1) * ((q : ℝ) * H) ^ N) by ring,
        ← pow_add, show k - 1 + N = N + k - 1 by omega]
  have hqH_pow : ((q : ℝ) * H) ^ (N + k - 1) ≤ ((q : ℝ) * H) ^ ((κ + r + 1) * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; refine Real.rpow_le_rpow_of_exponent_le hqH1 ?_
    have : ((N + k - 1 : ℕ) : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast Nat.sub_le (N + k) 1
    linarith [hNr, hkκ]
  have hpoly_bound : (N + k : ℝ) * (a : ℝ) * (n + 1 : ℝ) * (a.ascFactorial a : ℝ) *
      (k : ℝ) ^ (2 * a + 1) ≤ β ^ (ε / 2 * (n : ℝ)) := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hNk_le : (N + k : ℝ) ≤ (2 * κ + 1) * (n : ℝ) := by nlinarith [hNr, hkκ, hκ, hn1R]
    have hk_pow : (k : ℝ) ^ (2 * a + 1) ≤ κ ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkκ _
    refine (?_ : _ ≤ Cpoly * (n : ℝ) ^ (2 * a + 3)).trans
      (hpoly_n.trans_eq (by rw [Real.rpow_def_of_pos hβ0]; congr 1; ring))
    calc _ ≤ ((2 * κ + 1) * (n : ℝ)) * (a : ℝ) * (2 * (n : ℝ)) * (a.ascFactorial a : ℝ) *
            (κ ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hNk_le (Nat.cast_nonneg a)) (by linarith)
              (by positivity) (by positivity)) (Nat.cast_nonneg _)) hk_pow
            (by positivity) (by positivity)
      _ = Cpoly * (n : ℝ) ^ (2 * a + 3) := by dsimp only [Cpoly]; ring
  have hχ_split : χ ^ ((1 + ε / 2) * (n : ℝ)) ≤ χ ^ (n : ℝ) * β ^ (ε / 2 * (n : ℝ)) := by
    have hχ0 : 0 < χ := zero_lt_one.trans_le hχ
    have hχβ : χ ≤ β := by
      dsimp only [β]; rw [betaConst_def]
      have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 3)
      have := Nat.cast_nonneg (α := ℝ) a
      have := Real.one_le_rpow (x := 8 * Real.exp 3 * (2 * (a : ℝ) + 1)) (by nlinarith) hκ_pos.le
      have := Real.one_le_rpow hqH1 (by linarith : 0 ≤ κ + r + 1)
      have : χ ≤ χ * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ := by nlinarith
      nlinarith
    rw [show (1 + ε / 2) * (n : ℝ) = (n : ℝ) + ε / 2 * (n : ℝ) by ring, Real.rpow_add hχ0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hχ0.le hχβ (by positivity)) (Real.rpow_nonneg hχ0.le _)
  refine hhouse_step.trans ?_; dsimp only [M_c]
  have hβ_rpow :
      (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) * χ ^ (n : ℝ) *
        ((q : ℝ) * H) ^ ((κ + r + 1) * (n : ℝ)) = β ^ (n : ℝ) := by
    rw [Real.rpow_mul (x := 8 * Real.exp 3 * (2 * (a : ℝ) + 1)) (by positivity),
      Real.rpow_mul (x := (q : ℝ) * H) (by positivity)]
    rw [show ((8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ) ^ (n : ℝ) * χ ^ (n : ℝ) *
        (((q : ℝ) * H) ^ (κ + r + 1)) ^ (n : ℝ) =
        χ ^ (n : ℝ) * ((8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ) ^ (n : ℝ) *
          (((q : ℝ) * H) ^ (κ + r + 1)) ^ (n : ℝ) by ring,
      ← Real.mul_rpow (by linarith) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    rfl
  calc
    (N + k : ℝ) * ((a : ℝ) * (n + 1 : ℝ) * (a.ascFactorial a : ℝ) * (k : ℝ) ^ (2 * a + 1) *
        (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) *
        χ ^ ((1 + ε / 2) * (n : ℝ))) * ((q : ℝ) * H) ^ (N + k - 1)
        = ((N + k : ℝ) * (a : ℝ) * (n + 1 : ℝ) * (a.ascFactorial a : ℝ) *
            (k : ℝ) ^ (2 * a + 1)) * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) *
          χ ^ ((1 + ε / 2) * (n : ℝ)) * ((q : ℝ) * H) ^ (N + k - 1) := by ring
    _ ≤ β ^ (ε / 2 * (n : ℝ)) * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) *
          (χ ^ (n : ℝ) * β ^ (ε / 2 * (n : ℝ))) * ((q : ℝ) * H) ^ ((κ + r + 1) * (n : ℝ)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hpoly_bound (by positivity))
        hχ_split (by positivity) (by positivity)) hqH_pow (by positivity) (by positivity)
    _ = β ^ (ε / 2 * (n : ℝ)) * β ^ (ε / 2 * (n : ℝ)) *
          ((8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) * χ ^ (n : ℝ) *
            ((q : ℝ) * H) ^ ((κ + r + 1) * (n : ℝ))) := by ring
    _ = β ^ ((1 + ε) * (n : ℝ)) := by
      rw [hβ_rpow, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; congr 1; ring

/-- Combined algebraic integrality in `ℚ⟮z₀⟯` and asymptotic house estimate for the linear-form
coefficients $\ell^{(n)}_{p, k, i}(z_0)$. -/
theorem lemma_five_ellCoeff_bounds {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {α₀ α₁ : ℤ} (hα : max |α₀| |α₁| ≤ 1)
    {χ r κ : ℝ} (hχ : 1 ≤ χ) (hr : 0 ≤ r) (hκ : r + 1 ≤ κ)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz_alg : IsAlgebraic ℚ z₀) (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1)
    (hqz : IsIntegral ℤ ((q : ℂ) * z₀))
    {Nset : Set ℕ} {rn : ℕ → ℕ} (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ))) :
    (∀ n rn' p i : ℕ, ∀ {k : ℕ}, 1 ≤ k →
      IsIntegral ℤ (ellAlgCoeff a h n rn' p α₀ α₁ (c n) q z₀ k i)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ i ≤ a + h, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        TauCeti.house (ellCoeff a h n (rn n) p α₀ α₁ (c n) q z₀ k i) ≤
          (betaConst a χ r κ q z₀) ^ ((1 + ε) * (n : ℝ))) :=
  ⟨fun n rn' p i _ hk ↦ isIntegral_ellAlgCoeff a h n rn' p α₀ α₁ (c n) q hz0 hz1 hqz hk i,
    house_ellCoeff_eventually_le ha hh hα hχ hr hκ hq hz_alg hz0 hz1 hrn h_c_bound⟩

/-- Specialization of `house_ellCoeff_eventually_le` to `z₀ = -1, q = 1`: asymptotic
absolute-value bound on the rational integers `ellIntCoeff`. -/
theorem abs_ellIntCoeff_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {α₀ α₁ : ℤ} (hα : max |α₀| |α₁| ≤ 1)
    {χ r κ : ℝ} (hχ : 1 ≤ χ) (hr : 0 ≤ r) (hκ : r + 1 ≤ κ)
    {Nset : Set ℕ} {rn : ℕ → ℕ} (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ i ≤ a + h, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        |(ellIntCoeff a h n (rn n) p α₀ α₁ (c n) k i : ℝ)| ≤
          (betaConst a χ r κ 1 (-1)) ^ ((1 + ε) * (n : ℝ)) := by
  intro ε hε
  filter_upwards [house_ellCoeff_eventually_le ha hh hα hχ hr hκ (le_rfl : 1 ≤ 1)
    (isAlgebraic_one (R := ℚ) (A := ℂ)).neg (by norm_num) (by norm_num) hrn h_c_bound ε hε]
    with n hn p hp i hi k hk1 hkκ
  have hcast := hn p hp i hi k hk1 hkκ
  rwa [← cast_ellIntCoeff, TauCeti.house_intCast] at hcast

end AlgebraicIntegralityAndHouseBounds

end Papers.arxiv_2109_10136
