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

public import Papers.arxiv_2107_09149.Subpartitions

/-!
# Parameter Substitution $Z_r$, Geometric Inverse $(1 - y^r p_r)^{-1}$, and Prefix Sums

This module develops scoped field division on `MvPowerSeries`, the substitution parameter tuple
$Z_r = (y^r p_{r+1}, x_{r+2}, \dots, x_k, y)$ (`substParamZ`, `polySubstParamZ`), its induced
exponent map (`paramZExpMap`), the geometric inverse series $(1 - y^r p_r)^{-1}$
(`invOneSubYRPow`), and the coefficient formula for $\sum_{i=0}^{r-1} Q_i$ embedded into
`Fin (k + 1)` variables, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».instDivMvPowerSeries`, `mvPowerSeries_div_eq_mul_inv`,
  `mvPowerSeries_div_mul_cancel`: scoped division `f / g := f * g⁻¹` on `MvPowerSeries σ K` (and
  `PowerSeries K`) over a field `K`.
- `Papers.«arxiv-2107.09149».substParamZ`, `Papers.«arxiv-2107.09149».polySubstParamZ`,
  `Papers.«arxiv-2107.09149».paramZExpMap`,
  `Papers.«arxiv-2107.09149».coeff_subst_substParamZ_apply`,
  `Papers.«arxiv-2107.09149».coeff_subst_substParamZ_eq_zero`,
  `Papers.«arxiv-2107.09149».injective_aeval_polySubstParamZ`: substitution $Z_r$ and
  injectivity.
- `Papers.«arxiv-2107.09149».invOneSubYRPow`,
  `Papers.«arxiv-2107.09149».coeff_invOneSubYRPow_smul`,
  `Papers.«arxiv-2107.09149».coeff_invOneSubYRPow_eq_zero`,
  `Papers.«arxiv-2107.09149».coeff_mul_invOneSubYRPow_of_eq`: geometric inverse
  $(1 - y^r p_r)^{-1}$.
- `Papers.«arxiv-2107.09149».coeff_sum_range_rename_genSeries`: coefficients of
  $\sum_{i=0}^{r-1} Q_i$ embedded into $k$ variables.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2, `\label{T:main1}` (p. 3, lines 244–250): $Z_r$ and $(1 - y^r p_r)^{-1}$.
- Section 3, `\label{P:3rd_summand}` (pp. 7–8, lines 523–578): substitution $Z_r$ and geometric
  factor $(1 - y^r p_r)^{-1}$.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2107_09149

/-! ### 1. Scoped Field Division on `MvPowerSeries` and Monomial Helpers -/

/-- Scoped division `f / g := f * g⁻¹` on `MvPowerSeries σ K` (and hence `PowerSeries K`) over a
field `K`. -/
noncomputable scoped instance instDivMvPowerSeries (σ K : Type*) [Field K] :
    Div (MvPowerSeries σ K) where
  div f g := f * g⁻¹

/-- Division in `MvPowerSeries σ K` is multiplication by the formal inverse. -/
theorem mvPowerSeries_div_eq_mul_inv {σ K : Type*} [Field K] (f g : MvPowerSeries σ K) :
    f / g = f * g⁻¹ := rfl

/-- Canceling a nonzero-constant-term denominator in `MvPowerSeries σ K`. -/
theorem mvPowerSeries_div_mul_cancel {σ K : Type*} [Field K] (f : MvPowerSeries σ K)
    {g : MvPowerSeries σ K} (hg : MvPowerSeries.constantCoeff g ≠ 0) :
    (f / g) * g = f := by
  rw [mvPowerSeries_div_eq_mul_inv, mul_assoc, MvPowerSeries.inv_mul_cancel g hg, mul_one]

/-- Power of a unit-coefficient multivariate monomial. -/
theorem monomial_one_pow {σ R : Type*} [CommRing R] (u : σ →₀ ℕ) (m : ℕ) :
    (MvPowerSeries.monomial u (1 : R)) ^ m = MvPowerSeries.monomial (m • u) 1 := by
  induction m with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ m ih =>
    rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, one_mul, add_smul, one_smul]

/-- Finite product of powers of unit-coefficient multivariate monomials. -/
theorem monomial_one_finsuppProd_fintype {ι σ R : Type*} [Fintype ι] [CommRing R]
    (d : ι →₀ ℕ) (g : ι → (σ →₀ ℕ)) :
    (d.prod fun s m ↦ (MvPowerSeries.monomial (g s) (1 : R)) ^ m) =
      MvPowerSeries.monomial (∑ s, d s • g s) 1 := by
  classical
  have h1 : ∀ s ∈ d.support, (MvPowerSeries.monomial (g s) (1 : R)) ^ (d s) =
      MvPowerSeries.monomial (d s • g s) 1 := fun s _ ↦ monomial_one_pow (g s) (d s)
  rw [Finsupp.prod, Finset.prod_congr rfl h1]
  have h2 : ∀ t : Finset ι,
      (∏ s ∈ t, MvPowerSeries.monomial (d s • g s) (1 : R)) =
        MvPowerSeries.monomial (∑ s ∈ t, d s • g s) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [h2]
  congr 2
  refine Finset.sum_subset (Finset.subset_univ d.support) fun s _ hs ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hs, zero_smul]

/-- Monomial representation of `squareFreeMonomial R k r`. -/
theorem squareFreeMonomial_eq_monomial (R : Type*) [CommRing R] (k r : ℕ) :
    squareFreeMonomial R k r =
      MvPowerSeries.monomial
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r),
          Finsupp.single (Fin.castSucc i) 1) 1 := by
  rw [squareFreeMonomial_def]
  induction (Finset.univ.filter (fun i : Fin k ↦ i.1 < r)) using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_eq_C]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, one_mul]

/-! ### 2. Parameter Tuple $Z_r$ and Geometric Inverse $(1 - y^r p_r)^{-1}$ -/

/-- Parameter tuple $Z_r = (y^r p_{r+1}, x_{r+2}, \dots, x_k, y)$ in
`MvPowerSeries (Fin (k + 1)) R`. -/
noncomputable def substParamZ (R : Type*) [CommRing R] (k r : ℕ)
    (s : Fin (k - r + 1)) : MvPowerSeries (Fin (k + 1)) R :=
  Fin.lastCases (MvPowerSeries.X (Fin.last k)) (fun j : Fin (k - r) ↦
    if j.1 = 0 then MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k (r + 1)
    else if h : r + j.1 < k then MvPowerSeries.X (Fin.castSucc ⟨r + j.1, h⟩)
    else 0) s

theorem substParamZ_def (R : Type*) [CommRing R] (k r : ℕ) (s : Fin (k - r + 1)) :
    substParamZ R k r s =
      Fin.lastCases (MvPowerSeries.X (Fin.last k)) (fun j : Fin (k - r) ↦
        if j.1 = 0 then MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k (r + 1)
        else if h : r + j.1 < k then MvPowerSeries.X (Fin.castSucc ⟨r + j.1, h⟩)
        else 0) s := rfl

@[simp, grind =]
theorem substParamZ_last (R : Type*) [CommRing R] (k r : ℕ) :
    substParamZ R k r (Fin.last (k - r)) = MvPowerSeries.X (Fin.last k) := by
  rw [substParamZ_def, Fin.lastCases_last]

@[grind =]
theorem substParamZ_castSucc_zero (R : Type*) [CommRing R] (k r : ℕ) (h0 : 0 < k - r) :
    substParamZ R k r (Fin.castSucc ⟨0, h0⟩) =
      MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k (r + 1) := by
  rw [substParamZ_def, Fin.lastCases_castSucc]; simp

@[simp, grind =]
theorem substParamZ_zero (R : Type*) [CommRing R] {k r : ℕ} (h0 : 0 < k - r) :
    substParamZ R k r 0 =
      MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k (r + 1) := by
  have hz : (0 : Fin (k - r + 1)) = Fin.castSucc ⟨0, h0⟩ := rfl
  rw [hz, substParamZ_castSucc_zero]

@[simp, grind =]
theorem substParamZ_castSucc_of_pos (R : Type*) [CommRing R] {k r : ℕ} {j : Fin (k - r)}
    (hj : j.1 ≠ 0) (hrj : r + j.1 < k) :
    substParamZ R k r (Fin.castSucc j) = MvPowerSeries.X (Fin.castSucc ⟨r + j.1, hrj⟩) := by
  rw [substParamZ_def, Fin.lastCases_castSucc, ite_eq_right hj, dite_eq_left hrj]

/-- Polynomial parameter tuple $Z_r = (y^r p_{r+1}, x_{r+2}, \dots, x_k, y)$ in
`MvPolynomial (Fin (k + 1)) R`. -/
noncomputable def polySubstParamZ (R : Type*) [CommRing R] (k r : ℕ)
    (s : Fin (k - r + 1)) : MvPolynomial (Fin (k + 1)) R :=
  Fin.lastCases (MvPolynomial.X (Fin.last k)) (fun j : Fin (k - r) ↦
    if j.1 = 0 then MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial R k (r + 1)
    else if h : r + j.1 < k then MvPolynomial.X (Fin.castSucc ⟨r + j.1, h⟩)
    else 0) s

theorem polySubstParamZ_def (R : Type*) [CommRing R] (k r : ℕ) (s : Fin (k - r + 1)) :
    polySubstParamZ R k r s =
      Fin.lastCases (MvPolynomial.X (Fin.last k)) (fun j : Fin (k - r) ↦
        if j.1 = 0 then MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial R k (r + 1)
        else if h : r + j.1 < k then MvPolynomial.X (Fin.castSucc ⟨r + j.1, h⟩)
        else 0) s := rfl

theorem coe_polySubstParamZ (R : Type*) [CommRing R] (k r : ℕ) (s : Fin (k - r + 1)) :
    ((polySubstParamZ R k r s : MvPolynomial (Fin (k + 1)) R) :
      MvPowerSeries (Fin (k + 1)) R) = substParamZ R k r s := by
  cases s using Fin.lastCases with
  | last => simp [polySubstParamZ]
  | cast j =>
    rw [polySubstParamZ, Fin.lastCases_castSucc, substParamZ_def, Fin.lastCases_castSucc]
    split_ifs <;> simp [coe_polySquareFreeMonomial]

theorem hasSubst_substParamZ (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.HasSubst (substParamZ R k r) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
  cases s using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [substParamZ_def, Fin.lastCases_castSucc]
    split_ifs with hj
    · simp only [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (by omega : r ≠ 0),
        zero_mul]
    · simp
    · simp

@[simp]
theorem map_substParamZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k r : ℕ)
    (s : Fin (k - r + 1)) :
    MvPowerSeries.map f (substParamZ R k r s) = substParamZ S k r s := by
  cases s using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [substParamZ_def, Fin.lastCases_castSucc, substParamZ_def, Fin.lastCases_castSucc]
    split_ifs
    · rw [map_mul, map_pow, MvPowerSeries.map_X, squareFreeMonomial_def, map_prod]
      simp [squareFreeMonomial_def]
    · simp
    · simp

/-- Multi-index in `Fin (k + 1) →₀ ℕ` of the `s`-th component of $Z_r$. -/
noncomputable def paramZUnitExp (k r : ℕ) (s : Fin (k - r + 1)) : Fin (k + 1) →₀ ℕ :=
  Fin.lastCases (Finsupp.single (Fin.last k) 1) (fun j : Fin (k - r) ↦
    if j.1 = 0 then
      Finsupp.single (Fin.last k) r +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r + 1), Finsupp.single (Fin.castSucc i) 1
    else if h : r + j.1 < k then Finsupp.single (Fin.castSucc ⟨r + j.1, h⟩) 1
    else 0) s

private theorem substParamZ_eq_monomial (R : Type*) [CommRing R] {k r : ℕ} (hrk : r ≤ k)
    (s : Fin (k - r + 1)) :
    substParamZ R k r s = MvPowerSeries.monomial (paramZUnitExp k r s) 1 := by
  cases s using Fin.lastCases with
  | last => simp [paramZUnitExp, MvPowerSeries.X_def]
  | cast j =>
    have hrj : r + j.1 < k := by have hj := j.isLt; omega
    rw [substParamZ_def, Fin.lastCases_castSucc, paramZUnitExp, Fin.lastCases_castSucc]
    split_ifs with hj
    · rw [MvPowerSeries.X_def, monomial_one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
        squareFreeMonomial_eq_monomial, MvPowerSeries.monomial_mul_monomial, one_mul]
    · rw [MvPowerSeries.X_def]

/-- Linear exponent map $d \mapsto \sum_s d_s \cdot \mathrm{paramZUnitExp}\ k\ r\ s$ induced by
substituting $Z_r$. -/
noncomputable def paramZExpMap (k r : ℕ) (d : Fin (k - r + 1) →₀ ℕ) : Fin (k + 1) →₀ ℕ :=
  ∑ s : Fin (k - r + 1), d s • paramZUnitExp k r s

theorem paramZExpMap_def (k r : ℕ) (d : Fin (k - r + 1) →₀ ℕ) :
    paramZExpMap k r d = ∑ s : Fin (k - r + 1), d s • paramZUnitExp k r s := rfl

@[simp]
theorem paramZExpMap_last_eq {k r : ℕ} (hrk : r ≤ k) (d : Fin (k - r + 1) →₀ ℕ) :
    paramZExpMap k r d (Fin.last k) =
      d (Fin.last (k - r)) +
        if h0 : 0 < k - r then r * d (Fin.castSucc ⟨0, h0⟩) else 0 := by
  rw [paramZExpMap_def, Finsupp.finsetSum_apply, Fin.sum_univ_castSucc]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, paramZUnitExp, Fin.lastCases_last,
    Finsupp.single_eq_same, mul_one, Fin.lastCases_castSucc]
  have hsum : (∑ j : Fin (k - r), d (Fin.castSucc j) *
      ((if j.1 = 0 then Finsupp.single (Fin.last k) r +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r + 1),
            Finsupp.single (Fin.castSucc i) 1
        else if h : r + j.1 < k then Finsupp.single (Fin.castSucc ⟨r + j.1, h⟩) 1
        else 0) (Fin.last k))) =
      if h0 : 0 < k - r then r * d (Fin.castSucc ⟨0, h0⟩) else 0 := by
    by_cases h0 : 0 < k - r
    · rw [dite_eq_left h0, Finset.sum_eq_single ⟨0, h0⟩]
      · simp [mul_comm]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun hz ↦ hj (Fin.ext hz)
        have hrj : r + j.1 < k := by have := j.isLt; omega
        rw [ite_eq_right hj0, dite_eq_left hrj,
          Finsupp.single_eq_of_ne (Fin.castSucc_lt_last ⟨r + j.1, hrj⟩).ne.symm, mul_zero]
      · simp
    · rw [dite_eq_right h0]
      exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
  rw [hsum, add_comm]

@[simp]
theorem paramZExpMap_castSucc_of_le {k r : ℕ} (hrk : r < k) (d : Fin (k - r + 1) →₀ ℕ)
    {i : Fin k} (hi : i.1 ≤ r) :
    paramZExpMap k r d (Fin.castSucc i) = d (Fin.castSucc ⟨0, by omega⟩) := by
  rw [paramZExpMap_def, Finsupp.finsetSum_apply, Fin.sum_univ_castSucc]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, paramZUnitExp, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  rw [Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne, mul_zero, add_zero]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [ite_eq_left rfl, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne, zero_add,
      Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hi'.symm)
    · intro hni; exfalso; apply hni
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun hz ↦ hj (Fin.ext hz)
    have hrj : r + j.1 < k := by have := j.isLt; omega
    rw [ite_eq_right hj0, dite_eq_left hrj, Finsupp.single_eq_of_ne, mul_zero]
    intro heq
    have hval := congrArg Fin.val (Fin.castSucc_inj.mp heq)
    dsimp at hval; omega
  · simp

@[simp]
theorem paramZExpMap_castSucc_of_gt {k r : ℕ} (hrk : r < k) (d : Fin (k - r + 1) →₀ ℕ)
    {i : Fin k} (hi : r < i.1) :
    paramZExpMap k r d (Fin.castSucc i) = d (Fin.castSucc ⟨i.1 - r, by omega⟩) := by
  rw [paramZExpMap_def, Finsupp.finsetSum_apply, Fin.sum_univ_castSucc]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, paramZUnitExp, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  rw [Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne, mul_zero, add_zero]
  have hik : i.1 - r < k - r := by have := i.isLt; omega
  rw [Finset.sum_eq_single ⟨i.1 - r, hik⟩]
  · rw [ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
    have hfin : (⟨r + (i.1 - r), by omega⟩ : Fin k) = i := Fin.ext (Nat.add_sub_of_le hi.le)
    rw [hfin, Finsupp.single_eq_same, mul_one]
  · intro j _ hj
    have hrj : r + j.1 < k := by have := j.isLt; omega
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne, zero_add,
        Finsupp.finsetSum_apply, Finset.sum_eq_zero, mul_zero]
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr fun h ↦ by
        have := congrArg Fin.val h; omega)
    · rw [ite_eq_right hj0, dite_eq_left hrj, Finsupp.single_eq_of_ne, mul_zero]
      intro heq
      have hval := congrArg Fin.val (Fin.castSucc_inj.mp heq)
      dsimp at hval
      exact hj (Fin.ext (by dsimp; omega))
  · simp

theorem injective_paramZExpMap {k r : ℕ} (hrk : r ≤ k) :
    Function.Injective (paramZExpMap k r) := by
  intro d₁ d₂ h
  ext s
  cases s using Fin.lastCases with
  | last =>
    have hlast := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.last k)) h
    rw [paramZExpMap_last_eq hrk, paramZExpMap_last_eq hrk] at hlast
    split_ifs at hlast with h0
    · have h0' : d₁ (Fin.castSucc ⟨0, h0⟩) = d₂ (Fin.castSucc ⟨0, h0⟩) := by
        have hc := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, by omega⟩)) h
        rw [paramZExpMap_castSucc_of_le (by omega : r < k) d₁ le_rfl,
          paramZExpMap_castSucc_of_le (by omega : r < k) d₂ le_rfl] at hc
        exact hc
      rw [h0'] at hlast; omega
    · omega
  | cast j =>
    have hrk' : r < k := lt_of_le_of_ne hrk fun heq ↦ by
      have hj := j.isLt; subst heq; omega
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj']
      have hc := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, hrk'⟩)) h
      rw [paramZExpMap_castSucc_of_le hrk' d₁ le_rfl,
        paramZExpMap_castSucc_of_le hrk' d₂ le_rfl] at hc
      exact hc
    · have hrjk : r + j.1 < k := by have := j.isLt; omega
      have hc := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r + j.1, hrjk⟩)) h
      rw [paramZExpMap_castSucc_of_gt hrk' d₁ (by dsimp; omega),
        paramZExpMap_castSucc_of_gt hrk' d₂ (by dsimp; omega)] at hc
      have hfin : (⟨(⟨r + j.1, hrjk⟩ : Fin k).1 - r, by omega⟩ : Fin (k - r)) = j :=
        Fin.ext (by dsimp; omega)
      exact (congrArg (fun x ↦ d₁ (Fin.castSucc x)) hfin).symm.trans
        (hc.trans (congrArg (fun x ↦ d₂ (Fin.castSucc x)) hfin))

/-- Coefficient at `paramZExpMap k r d` of `subst (substParamZ R k r) F`. -/
@[simp]
theorem coeff_subst_substParamZ_apply (R : Type*) [CommRing R] {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (F : MvPowerSeries (Fin (k - r + 1)) R) (d : Fin (k - r + 1) →₀ ℕ) :
    MvPowerSeries.coeff (paramZExpMap k r d) (MvPowerSeries.subst (substParamZ R k r) F) =
      MvPowerSeries.coeff d F := by
  classical
  rw [MvPowerSeries.coeff_subst (hasSubst_substParamZ R k hr)]
  have hterm : ∀ d' : Fin (k - r + 1) →₀ ℕ,
      MvPowerSeries.coeff d' F • MvPowerSeries.coeff (paramZExpMap k r d)
        (d'.prod fun s m ↦ (substParamZ R k r s) ^ m) =
        if d' = d then MvPowerSeries.coeff d F else 0 := by
    intro d'
    have hprod : (d'.prod fun s m ↦ (substParamZ R k r s) ^ m) =
        MvPowerSeries.monomial (paramZExpMap k r d') (1 : R) := by
      simp_rw [substParamZ_eq_monomial R hrk]
      exact monomial_one_finsuppProd_fintype d' (paramZUnitExp k r)
    rw [hprod, MvPowerSeries.coeff_monomial]
    by_cases he : d' = d
    · subst he; rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
    · have hne : paramZExpMap k r d ≠ paramZExpMap k r d' :=
        fun h ↦ he (injective_paramZExpMap hrk h.symm)
      rw [ite_eq_right hne, ite_eq_right he, smul_zero]
  simp_rw [hterm]
  rw [finsum_eq_single _ d (fun d' hd' ↦ ite_eq_right hd'), ite_eq_left rfl]

/-- Zero-coefficient lemma for `subst (substParamZ R k r) F` outside
`Set.range (paramZExpMap k r)`. -/
theorem coeff_subst_substParamZ_eq_zero (R : Type*) [CommRing R] {k r : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k) (F : MvPowerSeries (Fin (k - r + 1)) R) {e : Fin (k + 1) →₀ ℕ}
    (he : e ∉ Set.range (paramZExpMap k r)) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (substParamZ R k r) F) = 0 := by
  rw [MvPowerSeries.coeff_subst (hasSubst_substParamZ R k hr)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  have hprod : (d.prod fun s m ↦ (substParamZ R k r s) ^ m) =
      MvPowerSeries.monomial (paramZExpMap k r d) (1 : R) := by
    simp_rw [substParamZ_eq_monomial R hrk]
    exact monomial_one_finsuppProd_fintype d (paramZUnitExp k r)
  have hne : e ≠ paramZExpMap k r d := fun h ↦ he ⟨d, h.symm⟩
  rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right hne, smul_zero]

/-- Injectivity of `MvPolynomial.aeval (polySubstParamZ R k r)` for `1 ≤ r ≤ k`. -/
theorem injective_aeval_polySubstParamZ (R : Type*) [CommRing R] {k r : ℕ}
    (hr : 1 ≤ r) (hrk : r ≤ k) :
    Function.Injective (MvPolynomial.aeval (R := R) (polySubstParamZ R k r)) := by
  intro p q hpq
  have hps : (p : MvPowerSeries (Fin (k - r + 1)) R).subst (substParamZ R k r) =
      (q : MvPowerSeries (Fin (k - r + 1)) R).subst (substParamZ R k r) := by
    have hfun : (fun s ↦ ((polySubstParamZ R k r s : MvPolynomial (Fin (k + 1)) R) :
        MvPowerSeries (Fin (k + 1)) R)) = substParamZ R k r :=
      funext (coe_polySubstParamZ R k r)
    rw [← hfun, MvPowerSeries.subst_coe_eq_coe_aeval, MvPowerSeries.subst_coe_eq_coe_aeval, hpq]
  ext d
  have hc := congrArg (MvPowerSeries.coeff (paramZExpMap k r d)) hps
  simpa [coeff_subst_substParamZ_apply R hr hrk] using hc

/-- Explicit geometric-series inverse of $1 - y^r p_r$ in `MvPowerSeries (Fin (k + 1)) R`. -/
noncomputable def invOneSubYRPow (R : Type*) [CommRing R] (k r : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  MvPowerSeries.invOfUnit (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r) 1

theorem constantCoeff_one_sub_yrPow (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r) = 1 := by
  simp [Nat.ne_of_gt hr]

@[simp]
theorem one_sub_yrPow_mul_invOneSubYRPow (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r) * invOneSubYRPow R k r = 1 :=
  MvPowerSeries.mul_invOfUnit _ 1 (by simpa using constantCoeff_one_sub_yrPow R k hr)

@[simp]
theorem invOneSubYRPow_mul_one_sub_yrPow (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    invOneSubYRPow R k r * (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r) = 1 :=
  MvPowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_one_sub_yrPow R k hr)

@[simp]
theorem invOneSubYRPow_eq_inv (K : Type*) [Field K] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    invOneSubYRPow K k r = (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r)⁻¹ :=
  MvPowerSeries.invOfUnit_eq' _ 1 (by simpa using constantCoeff_one_sub_yrPow K k hr)

/-- Multi-index of $y^r p_r$ in `Fin (k + 1) →₀ ℕ`. -/
noncomputable def yrMonomialExp (k r : ℕ) : Fin (k + 1) →₀ ℕ :=
  Finsupp.single (Fin.last k) r +
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), Finsupp.single (Fin.castSucc i) 1

@[simp, grind =]
theorem yrMonomialExp_last (k r : ℕ) : yrMonomialExp k r (Fin.last k) = r := by
  simp [yrMonomialExp]

@[simp, grind =]
theorem yrMonomialExp_castSucc (k r : ℕ) (i : Fin k) :
    yrMonomialExp k r (Fin.castSucc i) = if i.1 < r then 1 else 0 := by
  rw [yrMonomialExp, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
    zero_add, Finsupp.finsetSum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hj.symm)
    · intro hni; exfalso; exact hni (by simp [hi])
  · exact Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr fun h ↦ by
        have := congrArg Fin.val h; omega)

/-- Monomial representation of $y^r p_r$. -/
theorem yrPow_mul_squareFreeMonomial_eq_monomial (R : Type*) [CommRing R] (k r : ℕ) :
    MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r =
      MvPowerSeries.monomial (yrMonomialExp k r) 1 := by
  rw [MvPowerSeries.X_def, monomial_one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
    squareFreeMonomial_eq_monomial, MvPowerSeries.monomial_mul_monomial, one_mul, yrMonomialExp]

private theorem invOneSubYRPow_eq_geom (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    invOneSubYRPow R k r =
      fun e ↦ @ite _ (∃ s : ℕ, s • yrMonomialExp k r = e) (Classical.propDecidable _) 1 0 := by
  classical
  let G : MvPowerSeries (Fin (k + 1)) R :=
    fun e ↦ if ∃ s : ℕ, s • yrMonomialExp k r = e then 1 else 0
  have hmul : (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k r) * G = 1 := by
    rw [yrPow_mul_squareFreeMonomial_eq_monomial]
    ext a
    rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
    by_cases hle : yrMonomialExp k r ≤ a
    · rw [ite_eq_left hle]
      change (if ∃ s : ℕ, s • yrMonomialExp k r = a then (1 : R) else 0) -
          1 * (if ∃ s : ℕ, s • yrMonomialExp k r = a - yrMonomialExp k r then (1 : R) else 0) =
        if a = 0 then 1 else 0
      rw [one_mul]
      by_cases ha0 : a = 0
      · have hzero : yrMonomialExp k r = 0 := le_zero_iff.mp (ha0 ▸ hle)
        have hlast := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.last k)) hzero
        simp only [yrMonomialExp_last, Finsupp.zero_apply] at hlast
        omega
      · rw [ite_eq_right ha0]
        have hex : (∃ s : ℕ, s • yrMonomialExp k r = a) ↔
            ∃ s : ℕ, s • yrMonomialExp k r = a - yrMonomialExp k r := by
          constructor
          · rintro ⟨s, hs⟩
            rcases s with _ | s
            · rw [zero_smul] at hs; exact absurd hs.symm ha0
            · refine ⟨s, ?_⟩
              rw [← hs, add_smul, one_smul, add_tsub_cancel_right]
          · rintro ⟨s, hs⟩
            refine ⟨s + 1, ?_⟩
            rw [add_smul, one_smul, hs, tsub_add_cancel_of_le hle]
        by_cases h : ∃ s : ℕ, s • yrMonomialExp k r = a
        · rw [ite_eq_left h, ite_eq_left (hex.mp h), sub_self]
        · rw [ite_eq_right h, ite_eq_right (mt hex.mpr h), sub_zero]
    · rw [ite_eq_right hle, sub_zero]
      change (if ∃ s : ℕ, s • yrMonomialExp k r = a then (1 : R) else 0) =
        if a = 0 then 1 else 0
      by_cases ha0 : a = 0
      · subst ha0; rw [ite_eq_left rfl, ite_eq_left ⟨0, zero_smul ℕ _⟩]
      · rw [ite_eq_right ha0, ite_eq_right]
        rintro ⟨s, hs⟩
        rcases s with _ | s
        · rw [zero_smul] at hs; exact ha0 hs.symm
        · apply hle
          rw [← hs, add_smul, one_smul]
          exact le_add_self
  exact left_inv_eq_right_inv (invOneSubYRPow_mul_one_sub_yrPow R k hr) hmul

/-- Coefficient at `s • yrMonomialExp k r` of `invOneSubYRPow R k r`. -/
@[simp]
theorem coeff_invOneSubYRPow_smul (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    MvPowerSeries.coeff (s • yrMonomialExp k r) (invOneSubYRPow R k r) = 1 := by
  classical
  rw [invOneSubYRPow_eq_geom R k hr]
  change (if ∃ t : ℕ, t • yrMonomialExp k r = s • yrMonomialExp k r then (1 : R) else 0) = 1
  exact ite_eq_left ⟨s, rfl⟩

/-- Zero-coefficient lemma for `invOneSubYRPow R k r` away from multiples of `yrMonomialExp k r`. -/
theorem coeff_invOneSubYRPow_eq_zero (R : Type*) [CommRing R] (k : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {e : Fin (k + 1) →₀ ℕ} (he : ∀ s : ℕ, s • yrMonomialExp k r ≠ e) :
    MvPowerSeries.coeff e (invOneSubYRPow R k r) = 0 := by
  classical
  rw [invOneSubYRPow_eq_geom R k hr]
  change (if ∃ t : ℕ, t • yrMonomialExp k r = e then (1 : R) else 0) = 0
  exact ite_eq_right fun ⟨s, hs⟩ ↦ he s hs

/-- Product of `invOneSubYRPow R k r` with any series `M` whose nonzero terms all satisfy
`m (Fin.castSucc ⟨r, hrk⟩) = m (Fin.castSucc ⟨r - 1, _⟩)`. -/
theorem coeff_mul_invOneSubYRPow_of_eq (R : Type*) [CommRing R] {k r : ℕ}
    (hr : 1 ≤ r) (hrk : r < k) {M : MvPowerSeries (Fin (k + 1)) R}
    (hM : ∀ m : Fin (k + 1) →₀ ℕ, MvPowerSeries.coeff m M ≠ 0 →
      m (Fin.castSucc ⟨r, hrk⟩) = m (Fin.castSucc ⟨r - 1, by omega⟩))
    (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (invOneSubYRPow R k r * M) =
      let s := e (Fin.castSucc ⟨r - 1, by omega⟩) - e (Fin.castSucc ⟨r, hrk⟩)
      if s • yrMonomialExp k r ≤ e then MvPowerSeries.coeff (e - s • yrMonomialExp k r) M
      else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let s := e (Fin.castSucc ⟨r - 1, by omega⟩) - e (Fin.castSucc ⟨r, hrk⟩)
  change (∑ p ∈ Finset.antidiagonal e, MvPowerSeries.coeff p.1 (invOneSubYRPow R k r) *
      MvPowerSeries.coeff p.2 M) =
    if s • yrMonomialExp k r ≤ e then MvPowerSeries.coeff (e - s • yrMonomialExp k r) M
    else 0
  have huniq : ∀ p ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff p.1 (invOneSubYRPow R k r) * MvPowerSeries.coeff p.2 M ≠ 0 →
        p = (s • yrMonomialExp k r, e - s • yrMonomialExp k r) := by
    rintro ⟨u, m⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    have h1 : ∃ t : ℕ, t • yrMonomialExp k r = u := by
      by_contra hnot
      rw [not_exists] at hnot
      rw [coeff_invOneSubYRPow_eq_zero R k hr hnot, zero_mul] at hne
      exact hne rfl
    have h2 : MvPowerSeries.coeff m M ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hne; exact hne rfl
    obtain ⟨t, rfl⟩ := h1
    have hmeq := hM m h2
    have he_pred : e (Fin.castSucc ⟨r - 1, by omega⟩) =
        t + m (Fin.castSucc ⟨r - 1, by omega⟩) := by
      have := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r - 1, by omega⟩)) hp
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
        ite_eq_left (by omega : r - 1 < r), mul_one] at this
      exact this.symm
    have her : e (Fin.castSucc ⟨r, hrk⟩) = m (Fin.castSucc ⟨r, hrk⟩) := by
      have := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, hrk⟩)) hp
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
        ite_eq_right (lt_irrefl r), mul_zero, zero_add] at this
      exact this.symm
    have hts : t = s := by dsimp only [s]; omega
    rw [hts]
    have hm_eq : m = e - s • yrMonomialExp k r := by
      rw [← hts, ← hp, add_tsub_cancel_left]
    rw [hm_eq]
  by_cases hle : s • yrMonomialExp k r ≤ e
  · rw [ite_eq_left hle, Finset.sum_eq_single (s • yrMonomialExp k r, e - s • yrMonomialExp k r)]
    · rw [coeff_invOneSubYRPow_smul R k hr s, one_mul]
    · intro p hp hne
      by_contra hz
      exact hne (huniq p hp hz)
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal]
      exact add_tsub_cancel_of_le hle
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_contra hne
    have hpeq := huniq p hp hne
    rw [Finset.mem_antidiagonal, hpeq] at hp
    exact hle (hp ▸ le_add_right le_rfl)

/-! ### 3. Embedded Prefix Sums $\sum_{i=0}^{r-1} Q_i$ -/

private theorem coeff_rename_genSeries_le {R : Type*} [CommRing R] {i k : ℕ} (hik : i ≤ k)
    (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.rename (embedVars hik) (genSeries R i)) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i → 1 ≤ a j) ∧
          (∀ j : Fin k, i ≤ j.1 → a j = 0) then
        algebraMap ℤ R ((intervalPoly (YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1)).coeff
          (e (Fin.last k)))
      else 0 := by
  classical
  by_cases hrng : e ∈ Set.range (Finsupp.mapDomain (embedVars hik))
  · obtain ⟨e₀, rfl⟩ := hrng
    rw [← Finsupp.embDomain_eq_mapDomain (embedVars hik), MvPowerSeries.coeff_embDomain_rename,
      coeff_genSeries]
    dsimp only
    set a₀ : Fin i →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e₀ (Fin.castSucc j)
    set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm
      fun j : Fin k ↦ (Finsupp.embDomain (embedVars hik) e₀) (Fin.castSucc j)
    have ha_val : ∀ j : Fin k, a j = if h : j.1 < i then a₀ ⟨j.1, h⟩ else 0 := by
      intro j
      change (Finsupp.embDomain (embedVars hik) e₀) (Fin.castSucc j) = _
      by_cases hj : j.1 < i
      · rw [dite_eq_left hj]
        have hcast : Fin.castSucc j = embedVars hik (Fin.castSucc ⟨j.1, hj⟩) := by
          rw [embedVars_castSucc]; rfl
        rw [hcast, Finsupp.embDomain_apply_self]; rfl
      · rw [dite_eq_right hj, Finsupp.embDomain_of_notMem_range]
        rintro ⟨s, hs⟩
        cases s using Fin.lastCases with
        | last =>
          rw [embedVars_last] at hs
          exact (Fin.castSucc_lt_last j).ne hs.symm
        | cast s' =>
          rw [embedVars_castSucc] at hs
          have := congrArg Fin.val (Fin.castSucc_inj.mp hs)
          dsimp at this; omega
    have hlast_e : (Finsupp.embDomain (embedVars hik) e₀) (Fin.last k) = e₀ (Fin.last i) := by
      rw [← embedVars_last hik, Finsupp.embDomain_apply_self]
    rw [hlast_e]
    by_cases hv0 : Antitone (fun j : Fin i ↦ a₀ j) ∧ ∀ j : Fin i, 1 ≤ a₀ j
    · have hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i → 1 ≤ a j) ∧
          (∀ j : Fin k, i ≤ j.1 → a j = 0) := by
        refine ⟨fun j₁ j₂ hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp only
          rw [ha_val j₁, ha_val j₂]
          split_ifs with h1 h2 h2
          · exact hv0.1 hj
          · omega
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [ha_val j, dite_eq_left hj]; exact hv0.2 ⟨j.1, hj⟩
        · rw [ha_val j, dite_eq_right (Nat.not_lt.mpr hj)]
      rw [dite_eq_left hv0, dite_eq_left hv]
      have hdiag : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a j) hv.1 =
          YoungDiagram.ofRowLensFin (fun j : Fin i ↦ a₀ j) hv0.1 := by
        refine YoungDiagram.rowLen_injective (funext fun m ↦ ?_)
        by_cases hm : m < i
        · rw [rowLen_ofRowLensFin_nat (hm.trans_le hik), rowLen_ofRowLensFin_nat hm, ha_val,
            dite_eq_left hm]
        · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hm)]
          by_cases hmk : m < k
          · rw [rowLen_ofRowLensFin_nat hmk, ha_val, dite_eq_right hm]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hmk)]
      rw [hdiag]
    · rw [dite_eq_right hv0, dite_eq_right]
      rintro ⟨hanti, hpos, _⟩
      apply hv0
      refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_⟩
      · have h := hanti (show (⟨j₁.1, j₁.isLt.trans_le hik⟩ : Fin k) ≤
          ⟨j₂.1, j₂.isLt.trans_le hik⟩ from hj)
        have h1 := ha_val ⟨j₁.1, j₁.isLt.trans_le hik⟩
        have h2 := ha_val ⟨j₂.1, j₂.isLt.trans_le hik⟩
        rw [dite_eq_left j₁.isLt] at h1
        rw [dite_eq_left j₂.isLt] at h2
        change a ⟨j₂.1, _⟩ ≤ a ⟨j₁.1, _⟩ at h
        rwa [h1, h2] at h
      · have h := hpos ⟨j.1, j.isLt.trans_le hik⟩ j.isLt
        have hj' := ha_val ⟨j.1, j.isLt.trans_le hik⟩
        rw [dite_eq_left j.isLt] at hj'
        rwa [hj'] at h
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hrng, dite_eq_right]
    rintro ⟨_, _, hzero⟩
    apply hrng
    let e₀ : Fin (i + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.lastCases (e (Fin.last k))
        fun j : Fin i ↦ e (Fin.castSucc (Fin.castLE hik j)))
    refine ⟨e₀, ?_⟩
    rw [← Finsupp.embDomain_eq_mapDomain (embedVars hik)]
    ext s
    cases s using Fin.lastCases with
    | last =>
      rw [← embedVars_last hik, Finsupp.embDomain_apply_self]
      simp [e₀]
    | cast j =>
      by_cases hj : j.1 < i
      · have hcast : Fin.castSucc j = embedVars hik (Fin.castSucc ⟨j.1, hj⟩) := by
          rw [embedVars_castSucc]; rfl
        rw [hcast, Finsupp.embDomain_apply_self, embedVars_castSucc]
        dsimp only [e₀]
        rw [Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_castSucc]
      · rw [Finsupp.embDomain_of_notMem_range]
        · exact (hzero j (Nat.not_lt.mp hj)).symm
        · rintro ⟨s', hs'⟩
          cases s' using Fin.lastCases with
          | last => rw [embedVars_last] at hs'; exact (Fin.castSucc_lt_last j).ne hs'.symm
          | cast r' =>
            rw [embedVars_castSucc] at hs'
            have := congrArg Fin.val (Fin.castSucc_inj.mp hs')
            dsimp at this; omega

/-- Coefficient formula for $\sum_{i=0}^{r-1} Q_i$ embedded into `Fin (k + 1)` when
`1 ≤ r ≤ k`. -/
theorem coeff_sum_range_rename_genSeries (R : Type*) [CommRing R] {r k : ℕ}
    (hr : 1 ≤ r) (hrk : r ≤ k) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e
      (∑ i ∈ Finset.range r,
        if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, r - 1 ≤ j.1 → a j = 0 then
        algebraMap ℤ R ((intervalPoly (YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1)).coeff
          (e (Fin.last k)))
      else 0 := by
  dsimp only
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
  by_cases h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, r - 1 ≤ j.1 → a j = 0
  · rw [dite_eq_left h, map_sum]
    set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
    set i₀ := lam.colLen 0
    have hi₀_lt : i₀ < r := by
      by_contra hge
      have hpos : 0 < lam.rowLen (r - 1) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      have ha0 : a ⟨r - 1, by omega⟩ = 0 := h.2 ⟨r - 1, by omega⟩ le_rfl
      rw [show lam.rowLen (r - 1) = a ⟨r - 1, by omega⟩ from
        rowLen_ofRowLensFin_nat (by omega : r - 1 < k), ha0] at hpos
      omega
    have hi₀_mem : i₀ ∈ Finset.range r := Finset.mem_range.mpr hi₀_lt
    have hi₀_k : i₀ ≤ k := hi₀_lt.le.trans hrk
    rw [Finset.sum_eq_single i₀]
    · rw [dite_eq_left hi₀_k, coeff_rename_genSeries_le hi₀_k]; dsimp only
      have hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i₀ → 1 ≤ a j) ∧
          (∀ j : Fin k, i₀ ≤ j.1 → a j = 0) := by
        refine ⟨h.1, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · have hrl : lam.rowLen j.1 = a j := rowLen_ofRowLensFin_nat j.isLt
          rw [← hrl]
          exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hj)
        · have hrl : lam.rowLen j.1 = a j := rowLen_ofRowLensFin_nat j.isLt
          rw [← hrl]
          exact YoungDiagram.rowLen_eq_zero_of_colLen_le hj
      rw [dite_eq_left hv]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [dite_eq_left (hi.le.trans hrk), coeff_rename_genSeries_le (hi.le.trans hrk)]; dsimp only
      rw [dite_eq_right]
      rintro ⟨_, hpos, hzero⟩
      apply hne
      exact (mem_partitionsOfLen_iff_rowLen.mpr
        ⟨fun j hj ↦ by
          have hjk : j < k := lt_of_lt_of_le hj (hi.le.trans hrk)
          have hrl : lam.rowLen j = a ⟨j, hjk⟩ := rowLen_ofRowLensFin_nat hjk
          rw [hrl]; exact hpos ⟨j, hjk⟩ hj,
         fun j hj ↦ by
          by_cases hjk : j < k
          · have hrl : lam.rowLen j = a ⟨j, hjk⟩ := rowLen_ofRowLensFin_nat hjk
            rw [hrl]; exact hzero ⟨j, hjk⟩ hj
          · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hjk)⟩).symm
    · intro hni; exact absurd hi₀_mem hni
  · rw [dite_eq_right h, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [dite_eq_left (hi.le.trans hrk), coeff_rename_genSeries_le (hi.le.trans hrk)]; dsimp only
    rw [dite_eq_right]
    rintro ⟨hanti, _, hzero⟩
    exact h ⟨hanti, fun j hj ↦ hzero j (by omega)⟩

end Papers.arxiv_2107_09149
