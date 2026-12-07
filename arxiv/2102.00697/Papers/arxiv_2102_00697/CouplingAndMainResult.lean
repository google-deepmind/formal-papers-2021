module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_00697.CouplingAndZDistance

/-!
# Theorem 1 (``)

Formalizes Section III (``) and the completion of Section IV
(``) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Extreme source `\eqref{eq:probDist}`**: `bernoulliPMF`, `extremeSourcePMF`, `IsExtremeSource`.
- **Equation `\eqref{eq:zeroErrorEq3}`**: `condEntropy_msgPair_given_blockZ_pair_le_extreme`.
- **Theorem 1 (``)**: `mainResultL`, `mainResultLStar`,
  `mainResult_lower_bound_block`, `mainResult_lower_bound`, and joint non-vacuity
  `mainResult_nonvacuous`.

## Main declarations

- `Papers.arxiv_2102_00697.extremeSourcePMF`
- `Papers.arxiv_2102_00697.IsExtremeSource`
- `Papers.arxiv_2102_00697.condEntropy_msgPair_given_blockZ_pair_le_extreme`
- `Papers.arxiv_2102_00697.mainResultL`
- `Papers.arxiv_2102_00697.mainResultLStar`
- `Papers.arxiv_2102_00697.mainResult_lower_bound_block`
- `Papers.arxiv_2102_00697.mainResult_lower_bound`
- `Papers.arxiv_2102_00697.mainResult_nonvacuous`

## Source correspondence

- `\eqref{eq:probDist}` (lines 108–111): `extremeSourcePMF`, `IsExtremeSource`
- `\eqref{eq:zeroErrorEq3}` (lines 194–202): `condEntropy_msgPair_given_blockZ_pair_le_extreme`
- `` (Theorem 1, lines 114–125): `mainResultL`, `mainResultLStar`,
  `mainResult_lower_bound_block`, `mainResult_lower_bound`

## Formalization notes

None for Theorem 1 (``) itself. Bound comparisons with the cut-set
bound and Proposition 1 (``), including the counterexample to the
universal improvement claim in `main.tex:126` and Figure 2, are formalized in
`CouplingAndMainResult.lean` and documented in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

/-! ### Theorem 1 (``) -/

section MainResult

/-- Binary marginal distribution on `Bool` with $P(Z = \mathrm{false}) = p$ and
$P(Z = \mathrm{true}) = 1 - p$. -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun z : Bool ↦ if z then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `bernoulliPMF`. -/
lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 =
      PMF.ofFintype (fun z : Bool ↦ if z then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]) := by
  rfl

/-- Pointwise evaluation of `bernoulliPMF`. -/
lemma bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Bool) :
    bernoulliPMF p hp0 hp1 z =
      if z then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
  rfl

@[simp] lemma bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

@[simp] lemma bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]

/-- Canonical source distribution of `\eqref{eq:probDist}` (lines 108–111) with parameter
$p = P(Z = 0)$ (`false` denotes $0$, `true` denotes $1$):
$X \mid (Z = 0) \sim \mathrm{Bern}(1/2)$, $X \mid (Z = 1) = 1$,
$Y \mid (Z = 0) = 1$, $Y \mid (Z = 1) \sim \mathrm{Bern}(1/2)$. -/
def extremeSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Bool × Bool × Bool) :=
  mkMarkovSource (bernoulliPMF p hp0 hp1)
    (fun z ↦ if z then PMF.pure true else bernoulliPMF (1 / 2) (by norm_num) (by norm_num))
    (fun z ↦ if z then bernoulliPMF (1 / 2) (by norm_num) (by norm_num) else PMF.pure true)

/-- Definitional unfolding of `extremeSourcePMF`. -/
lemma extremeSourcePMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    extremeSourcePMF p hp0 hp1 =
      mkMarkovSource (bernoulliPMF p hp0 hp1)
        (fun z ↦ if z then PMF.pure true else bernoulliPMF (1 / 2) (by norm_num) (by norm_num))
        (fun z ↦ if z then bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
          else PMF.pure true) := by
  rfl

lemma isMarkovChainSource_extremeSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovChainSource (extremeSourcePMF p hp0 hp1) :=
  isMarkovChainSource_mkMarkovSource _ _ _

lemma extremeSourcePMF_map_sourceZ_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((extremeSourcePMF p hp0 hp1).map sourceZ false).toReal = p := by
  rw [extremeSourcePMF, mkMarkovSource_map_sourceZ, bernoulliPMF_false]

/-- Predicate characterizing any Markov source $\mu$ satisfying `\eqref{eq:probDist}` with
$P(Z = 0) = p$: $P(X=0, Z=0) = p/2$, $P(X=0, Z=1) = 0$, $P(Y=0, Z=0) = 0$,
$P(Y=0, Z=1) = (1-p)/2$, and $X - Z - Y$. -/
def IsExtremeSource (μ : PMF (Bool × Bool × Bool)) (p : ℝ) : Prop :=
  IsMarkovChainSource μ ∧
    (μ.map sourceZ false).toReal = p ∧
    (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal = p / 2 ∧
    (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal = 0 ∧
    (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = 0 ∧
    (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = (1 - p) / 2

/-- Definitional unfolding of `IsExtremeSource`. -/
lemma isExtremeSource_def (μ : PMF (Bool × Bool × Bool)) (p : ℝ) :
    IsExtremeSource μ p =
      (IsMarkovChainSource μ ∧
        (μ.map sourceZ false).toReal = p ∧
        (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal = p / 2 ∧
        (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal = 0 ∧
        (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = 0 ∧
        (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = (1 - p) / 2) := by
  rfl

/-- Equivalence characterization of `IsExtremeSource`. -/
@[simp, grind =] lemma isExtremeSource_iff (μ : PMF (Bool × Bool × Bool)) (p : ℝ) :
    IsExtremeSource μ p ↔
      IsMarkovChainSource μ ∧
        (μ.map sourceZ false).toReal = p ∧
        (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal = p / 2 ∧
        (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal = 0 ∧
        (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = 0 ∧
        (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = (1 - p) / 2 :=
  Iff.rfl

lemma isExtremeSource_extremeSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsExtremeSource (extremeSourcePMF p hp0 hp1) p := by
  refine ⟨isMarkovChainSource_extremeSourcePMF p hp0 hp1,
    extremeSourcePMF_map_sourceZ_false p hp0 hp1, ?_, ?_, ?_, ?_⟩
  · rw [extremeSourcePMF, mkMarkovSource_map_sourceX_sourceZ, ENNReal.toReal_mul,
      bernoulliPMF_false]
    simp only [Bool.false_eq_true, ↓reduceIte, bernoulliPMF_false]
    ring
  · rw [extremeSourcePMF, mkMarkovSource_map_sourceX_sourceZ]
    simp [PMF.pure_apply]
  · rw [extremeSourcePMF, mkMarkovSource_map_sourceY_sourceZ]
    simp [PMF.pure_apply]
  · rw [extremeSourcePMF, mkMarkovSource_map_sourceY_sourceZ, ENNReal.toReal_mul,
      bernoulliPMF_true]
    simp only [↓reduceIte, bernoulliPMF_false]
    ring

lemma IsExtremeSource.param_bounds {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (h : IsExtremeSource μ p) : 0 ≤ p ∧ p ≤ 1 := by
  have hp0 : 0 ≤ p := by rw [← h.2.1]; exact ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    let pZ := μ.map sourceZ
    have h1 : pZ false + pZ true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
    have hsum : (pZ false).toReal + (pZ true).toReal = 1 := by
      rw [← ENNReal.toReal_add (pZ.apply_ne_top _) (pZ.apply_ne_top _), h1, ENNReal.toReal_one]
    have hf : (pZ false).toReal = p := h.2.1
    linarith [ENNReal.toReal_nonneg (a := pZ true)]
  exact ⟨hp0, hp1⟩

lemma IsExtremeSource.support_spec {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (h : IsExtremeSource μ p) :
    (∀ x z y, (x, z, y) ∈ μ.support → (z = false → y = true) ∧ (z = true → x = true)) ∧
    condEntropyRVBits μ sourceX sourceZ = p ∧
    condEntropyRVBits μ sourceY sourceZ = 1 - p ∧
    pmfEntropyBase 2 μ = 1 + realBinaryEntropyBits p := by
  have hpZ1 : (μ.map sourceZ true).toReal = 1 - p := by
    let pZ := μ.map sourceZ
    have h1 : pZ false + pZ true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
    have hsum : (pZ false).toReal + (pZ true).toReal = 1 := by
      rw [← ENNReal.toReal_add (pZ.apply_ne_top _) (pZ.apply_ne_top _), h1, ENNReal.toReal_one]
    change (pZ true).toReal = 1 - p
    have hf : (pZ false).toReal = p := h.2.1
    linarith
  have hXZ_ff := h.2.2.1
  have hXZ_ft := h.2.2.2.1
  have hYZ_ff := h.2.2.2.2.1
  have hYZ_ft := h.2.2.2.2.2
  have hsupp : ∀ x z y, (x, z, y) ∈ μ.support →
      (z = false → y = true) ∧ (z = true → x = true) := by
    intro x z y hmem
    constructor
    · rintro rfl
      cases y
      · have hle : μ (x, false, false) ≤
            μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false) := by
          rw [PMF.map_apply, tsum_fintype]
          exact (Finset.single_le_sum (fun _ _ ↦ zero_le)
            (Finset.mem_univ (x, false, false))).trans_eq' (by simp)
        have hr := ENNReal.toReal_mono ((μ.map _).apply_ne_top _) hle
        rw [hYZ_ff] at hr
        have h0 : μ (x, false, false) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hr ENNReal.toReal_nonneg)).resolve_right
            (μ.apply_ne_top _)
        exact absurd h0 ((μ.mem_support_iff _).1 hmem)
      · rfl
    · rintro rfl
      cases x
      · have hle : μ (false, true, y) ≤
            μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true) := by
          rw [PMF.map_apply, tsum_fintype]
          exact (Finset.single_le_sum (fun _ _ ↦ zero_le)
            (Finset.mem_univ (false, true, y))).trans_eq' (by simp)
        have hr := ENNReal.toReal_mono ((μ.map _).apply_ne_top _) hle
        rw [hXZ_ft] at hr
        have h0 : μ (false, true, y) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hr ENNReal.toReal_nonneg)).resolve_right
            (μ.apply_ne_top _)
        exact absurd h0 ((μ.mem_support_iff _).1 hmem)
      · rfl
  have hHX : condEntropyRVBits μ sourceX sourceZ = p := by
    rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_bool,
      h.2.1, hpZ1, hXZ_ff, hXZ_ft, perspectiveBinEntropy_zero_right, zero_add]
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [perspectiveBinEntropy_def, show (p / 2) / p = 2⁻¹ by field_simp [hp0],
        realBinaryEntropyBits_two_inv, mul_one]
  have hHY : condEntropyRVBits μ sourceY sourceZ = 1 - p := by
    rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_bool,
      h.2.1, hpZ1, hYZ_ff, hYZ_ft, perspectiveBinEntropy_zero_right, add_zero]
    by_cases hp1 : 1 - p = 0
    · simp [hp1]
    · rw [perspectiveBinEntropy_def, show ((1 - p) / 2) / (1 - p) = 2⁻¹ by field_simp [hp1],
        realBinaryEntropyBits_two_inv, mul_one]
  have hHZ : entropyRVBits μ sourceZ = realBinaryEntropyBits p := by
    rw [entropyRVBits_bool, h.2.1]
  have hH_all := h.1.entropy_triple_eq
  rw [hHX, hHY, hHZ] at hH_all
  refine ⟨hsupp, hHX, hHY, by linarith⟩

/-- Auxiliary function $L(p, d)$ in Theorem 1 (``, lines 122–124):
$$L(p, d) \triangleq h_b(p) + \Bigl[d - p \, h_b\!\left(\frac{d}{2p}\right) -
  (1 - p) \, h_b\!\left(\frac{d}{2(1 - p)}\right)\Bigr].$$ -/
def mainResultL (p d : ℝ) : ℝ :=
  realBinaryEntropyBits p +
    (d - p * realBinaryEntropyBits (d / (2 * p)) -
      (1 - p) * realBinaryEntropyBits (d / (2 * (1 - p))))

/-- Definitional unfolding of `mainResultL`. -/
lemma mainResultL_def (p d : ℝ) :
    mainResultL p d = realBinaryEntropyBits p +
      (d - p * realBinaryEntropyBits (d / (2 * p)) -
        (1 - p) * realBinaryEntropyBits (d / (2 * (1 - p)))) := by rfl

/-- Minimum $L^*(p) = \inf_{0 \le d \le 2p(1-p)} L(p, d)$ in Theorem 1 (line 121). -/
def mainResultLStar (p : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2 * p * (1 - p) ∧ r = mainResultL p d }

/-- Definitional unfolding of `mainResultLStar`. -/
lemma mainResultLStar_def (p : ℝ) :
    mainResultLStar p =
      sInf { r : ℝ | ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2 * p * (1 - p) ∧ r = mainResultL p d } := by rfl

lemma mainResultL_ge_self {p d : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 2 * p * (1 - p)) :
    d ≤ mainResultL p d := by
  have hdp : d / 2 ≤ p := by
    have : 2 * p * (1 - p) ≤ 2 * p := mul_le_of_le_one_right (mul_nonneg (by norm_num) hp0)
      (by linarith)
    linarith
  have hdp' : d / 2 ≤ 1 - p := by
    have : 2 * p * (1 - p) ≤ 2 * (1 - p) := by
      nlinarith [sub_nonneg.2 hp1]
    linarith
  have hle := mul_realBinaryEntropyBits_div_add_le (div_nonneg hd0 (by norm_num)) hdp hdp'
  rw [div_div, div_div] at hle
  rw [mainResultL_def]
  linarith

lemma mainResultLStar_le {p d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 2 * p * (1 - p)) :
    mainResultLStar p ≤ mainResultL p d := by
  have hp01 : 0 ≤ p ∧ p ≤ 1 := by
    have hp : 0 ≤ p * (1 - p) := by linarith
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with h | h
    · have h1 : 1 - p > 0 := by linarith
      nlinarith
    · have h1 : 1 - p < 0 := by linarith
      have h2 : p > 1 := by linarith
      nlinarith
  have hbdd : BddBelow { r : ℝ | ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2 * p * (1 - p) ∧ r = mainResultL p d } := by
    refine ⟨0, ?_⟩
    rintro r ⟨d', hd0', hd1', rfl⟩
    exact hd0'.trans (mainResultL_ge_self hp01.1 hp01.2 hd0' hd1')
  exact csInf_le hbdd ⟨d, hd0, hd1, rfl⟩

private lemma condEntropy_blockX_add_blockY_extreme {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (hExt : IsExtremeSource μ p) {n : ℕ} (S : XorCodingScheme Bool n)
    (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockX q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) +
      condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockY q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
      (n : ℝ) * (1 - avgZDist μ S) := by
  let c := coupledBlockPMF μ S
  obtain ⟨g, hg⟩ := exists_sameFZeroError_fn hExt.1 S hS
  have hsupp := hExt.support_spec.1
  by_cases hn : n = 0
  · subst hn
    have hX0 : condEntropyRVBits c (fun q ↦ blockX q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) = 0 :=
      (condEntropyRVBits_eq_zero_iff c _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    have hY0 : condEntropyRVBits c (fun q ↦ blockY q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) = 0 :=
      (condEntropyRVBits_eq_zero_iff c _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    change condEntropyRVBits c (fun q ↦ blockX q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) +
        condEntropyRVBits c (fun q ↦ blockY q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤ _
    rw [hX0, hY0]
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hpiX := condEntropyRVBits_pi_le_sum c (fun q ↦ blockX q.1)
      (fun q ↦ (blockZ q.1, blockZ q.2))
    have hpiY := condEntropyRVBits_pi_le_sum c (fun q ↦ blockY q.1)
      (fun q ↦ (blockZ q.1, blockZ q.2))
    let K : Fin n →
        ((Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool))) →
        Bool × Bool × Bool := fun i q ↦ (blockZ q.1 i, blockZ q.2 i, g (blockZ q.1) (blockZ q.2) i)
    have hcompX : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockX q.1 i) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
          condEntropyRVBits c (fun q ↦ blockX q.1 i) (K i) := fun i ↦
      condEntropyRVBits_le_comp_right c (fun q ↦ blockX q.1 i)
        (fun q ↦ (blockZ q.1, blockZ q.2)) (fun zz ↦ (zz.1 i, zz.2 i, g zz.1 zz.2 i))
    have hcompY : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockY q.1 i) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
          condEntropyRVBits c (fun q ↦ blockY q.1 i) (K i) := fun i ↦
      condEntropyRVBits_le_comp_right c (fun q ↦ blockY q.1 i)
        (fun q ↦ (blockZ q.1, blockZ q.2)) (fun zz ↦ (zz.1 i, zz.2 i, g zz.1 zz.2 i))
    have hprob_K_le : ∀ (i : Fin n) (U : _ → Bool) (z1 z2 : Bool),
        (∑ b : Bool, perspectiveBinEntropy ((c.map (K i) (z1, z2, b)).toReal)
          ((c.map (fun q ↦ (U q, K i q)) (false, (z1, z2, b))).toReal)) ≤
        ((c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (z1, z2)).toReal) := by
      intro i U z1 z2
      have h1 : ∀ b : Bool, perspectiveBinEntropy ((c.map (K i) (z1, z2, b)).toReal)
            ((c.map (fun q ↦ (U q, K i q)) (false, (z1, z2, b))).toReal) ≤
          (c.map (K i) (z1, z2, b)).toReal := fun b ↦
        perspectiveBinEntropy_le_fst ENNReal.toReal_nonneg _
      have hmap : c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) =
          (c.map (K i)).map (fun t ↦ (t.1, t.2.1)) := by
        rw [PMF.map_comp]; rfl
      have hsum : ∑ b : Bool, c.map (K i) (z1, z2, b) =
          c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (z1, z2) := by
        rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases z1 <;> cases z2 <;> simp [add_comm]
      have hsum_r := congrArg ENNReal.toReal hsum
      rw [Fintype.sum_bool, ENNReal.toReal_add ((c.map _).apply_ne_top _)
        ((c.map _).apply_ne_top _)] at hsum_r
      rw [Fintype.sum_bool]
      linarith [h1 false, h1 true]
    have hX_coord : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockX q.1 i) (K i) ≤
          ((c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (false, false)).toReal) := by
      intro i
      rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have htrue_z1 : ∀ z2 b : Bool,
          (c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (true, z2, b))) = 0 := by
        intro z2 b
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro q
        by_cases hc : (false, (true, z2, b)) = (blockX q.1 i, K i q)
        · have hq0 : c q = 0 := by
            by_contra hne
            have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
            have h1mem : q.1 ∈ (blockSourcePMF μ n).support :=
              ((mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem).1
            have himem : q.1 i ∈ μ.support :=
              (support_blockSourcePMF μ n ▸ h1mem) i (Set.mem_univ i)
            have hxt : (q.1 i).1 = false := (congrArg Prod.fst hc).symm
            have hzt : (q.1 i).2.1 = true := (congrArg (fun t ↦ t.2.1) hc).symm
            have hspec := (hsupp (q.1 i).1 (q.1 i).2.1 (q.1 i).2.2 himem).2 hzt
            rw [hxt] at hspec; cases hspec
          simp only [hc, ↓reduceIte, hq0]
        · simp only [hc, ↓reduceIte]
      have htrue_z2 : ∀ b : Bool, perspectiveBinEntropy ((c.map (K i) (false, true, b)).toReal)
          ((c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (false, true, b))).toReal) = 0 := by
        intro b
        cases b
        · have h0 : c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (false, true, false)) = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff.2]
            intro q
            by_cases hc : (false, (false, true, false)) = (blockX q.1 i, K i q)
            · have hq0 : c q = 0 := by
                by_contra hne
                have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
                have hm := (mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem
                have h2mem : q.2 i ∈ μ.support :=
                  (support_blockSourcePMF μ n ▸ hm.2.1) i (Set.mem_univ i)
                have hzt2 : (q.2 i).2.1 = true :=
                  (congrArg (fun t ↦ t.2.2.1) hc).symm
                have hx2 : (q.2 i).1 = true :=
                  (hsupp (q.2 i).1 (q.2 i).2.1 (q.2 i).2.2 h2mem).2 hzt2
                have hx1 : (q.1 i).1 = false := (congrArg Prod.fst hc).symm
                have hg_val : g (blockZ q.1) (blockZ q.2) i = false :=
                  (congrArg (fun t ↦ t.2.2.2) hc).symm
                have hxor := congrFun (hg q hqmem).1 i
                simp only [vecXor_apply, blockX_apply, hx1, hx2, hg_val] at hxor
                cases hxor
              simp only [hc, ↓reduceIte, hq0]
            · simp only [hc, ↓reduceIte]
          rw [h0, ENNReal.toReal_zero, perspectiveBinEntropy_zero_right]
        · have hfull : c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (false, true, true)) =
              c.map (K i) (false, true, true) := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun q ↦ ?_
            by_cases hK : (false, true, true) = K i q
            · have hq_or : c q = 0 ∨ blockX q.1 i = false := by
                by_cases hne : c q = 0
                · exact Or.inl hne
                · right
                  have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
                  have hm := (mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem
                  have h2mem : q.2 i ∈ μ.support :=
                    (support_blockSourcePMF μ n ▸ hm.2.1) i (Set.mem_univ i)
                  have hzt2 : (q.2 i).2.1 = true := (congrArg (fun t ↦ t.2.1) hK).symm
                  have hx2 : (q.2 i).1 = true :=
                    (hsupp (q.2 i).1 (q.2 i).2.1 (q.2 i).2.2 h2mem).2 hzt2
                  have hg_val : g (blockZ q.1) (blockZ q.2) i = true :=
                    (congrArg (fun t ↦ t.2.2) hK).symm
                  have hxor := congrFun (hg q hqmem).1 i
                  simp only [vecXor_apply, blockX_apply, hx2, hg_val] at hxor
                  simp only [blockX_apply]
                  cases h1 : (q.1 i).1 <;> simp [h1] at hxor ⊢
              rcases hq_or with hq0 | hx1
              · simp [hq0]
              · have hKx : (false, (false, true, true)) = (blockX q.1 i, K i q) := by
                  rw [hx1, ← hK]
                simp only [hKx, ← hK, ↓reduceIte]
            · have hc' : (false, (false, true, true)) ≠ (blockX q.1 i, K i q) :=
                fun hp ↦ hK (congrArg Prod.snd hp)
              simp only [hc', hK, ↓reduceIte]
          rw [hfull, perspectiveBinEntropy_self]
      have hz_true : (∑ zb : Bool × Bool,
          perspectiveBinEntropy ((c.map (K i) (true, zb)).toReal)
            ((c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (true, zb))).toReal)) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun z2 _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [htrue_z1 z2 b, ENNReal.toReal_zero, perspectiveBinEntropy_zero_right]
      rw [hz_true, zero_add, Fintype.sum_prod_type, Fintype.sum_bool]
      have h01 : (∑ b : Bool, perspectiveBinEntropy ((c.map (K i) (false, true, b)).toReal)
          ((c.map (fun q ↦ (blockX q.1 i, K i q)) (false, (false, true, b))).toReal)) = 0 := by
        rw [Fintype.sum_bool, htrue_z2 false, htrue_z2 true, add_zero]
      rw [h01, zero_add, Fintype.sum_bool]
      have h00_sum := hprob_K_le i (fun q ↦ blockX q.1 i) false false
      rw [Fintype.sum_bool] at h00_sum
      linarith
    have hY_coord : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockY q.1 i) (K i) ≤
          ((c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (true, true)).toReal) := by
      intro i
      rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have hfalse_z1 : ∀ z2 b : Bool,
          (c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (false, z2, b))) = 0 := by
        intro z2 b
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro q
        by_cases hc : (false, (false, z2, b)) = (blockY q.1 i, K i q)
        · have hq0 : c q = 0 := by
            by_contra hne
            have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
            have h1mem : q.1 ∈ (blockSourcePMF μ n).support :=
              ((mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem).1
            have himem : q.1 i ∈ μ.support :=
              (support_blockSourcePMF μ n ▸ h1mem) i (Set.mem_univ i)
            have hyt : (q.1 i).2.2 = false := (congrArg Prod.fst hc).symm
            have hzt : (q.1 i).2.1 = false := (congrArg (fun t ↦ t.2.1) hc).symm
            have hspec := (hsupp (q.1 i).1 (q.1 i).2.1 (q.1 i).2.2 himem).1 hzt
            rw [hyt] at hspec; cases hspec
          simp only [hc, ↓reduceIte, hq0]
        · simp only [hc, ↓reduceIte]
      have hfalse_z2 : ∀ b : Bool, perspectiveBinEntropy ((c.map (K i) (true, false, b)).toReal)
          ((c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (true, false, b))).toReal) = 0 := by
        intro b
        cases b
        · have h0 : c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (true, false, false)) = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff.2]
            intro q
            by_cases hc : (false, (true, false, false)) = (blockY q.1 i, K i q)
            · have hq0 : c q = 0 := by
                by_contra hne
                have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
                have hm := (mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem
                have h2mem : q.2 i ∈ μ.support :=
                  (support_blockSourcePMF μ n ▸ hm.2.1) i (Set.mem_univ i)
                have hzt2 : (q.2 i).2.1 = false := (congrArg (fun t ↦ t.2.2.1) hc).symm
                have hy2 : (q.2 i).2.2 = true :=
                  (hsupp (q.2 i).1 (q.2 i).2.1 (q.2 i).2.2 h2mem).1 hzt2
                have hy1 : (q.1 i).2.2 = false := (congrArg Prod.fst hc).symm
                have hg_val : g (blockZ q.1) (blockZ q.2) i = false :=
                  (congrArg (fun t ↦ t.2.2.2) hc).symm
                have hxor := congrFun (hg q hqmem).2 i
                simp only [vecXor_apply, blockY_apply, hy1, hy2, hg_val] at hxor
                cases hxor
              simp only [hc, ↓reduceIte, hq0]
            · simp only [hc, ↓reduceIte]
          rw [h0, ENNReal.toReal_zero, perspectiveBinEntropy_zero_right]
        · have hfull : c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (true, false, true)) =
              c.map (K i) (true, false, true) := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun q ↦ ?_
            by_cases hK : (true, false, true) = K i q
            · have hq_or : c q = 0 ∨ blockY q.1 i = false := by
                by_cases hne : c q = 0
                · exact Or.inl hne
                · right
                  have hqmem : q ∈ c.support := (c.mem_support_iff q).2 hne
                  have hm := (mem_support_coupledBlockPMF μ S q.1 q.2).1 hqmem
                  have h2mem : q.2 i ∈ μ.support :=
                    (support_blockSourcePMF μ n ▸ hm.2.1) i (Set.mem_univ i)
                  have hzt2 : (q.2 i).2.1 = false := (congrArg (fun t ↦ t.2.1) hK).symm
                  have hy2 : (q.2 i).2.2 = true :=
                    (hsupp (q.2 i).1 (q.2 i).2.1 (q.2 i).2.2 h2mem).1 hzt2
                  have hg_val : g (blockZ q.1) (blockZ q.2) i = true :=
                    (congrArg (fun t ↦ t.2.2) hK).symm
                  have hxor := congrFun (hg q hqmem).2 i
                  simp only [vecXor_apply, blockY_apply, hy2, hg_val] at hxor
                  simp only [blockY_apply]
                  cases h1 : (q.1 i).2.2 <;> simp [h1] at hxor ⊢
              rcases hq_or with hq0 | hy1
              · simp [hq0]
              · have hKy : (false, (true, false, true)) = (blockY q.1 i, K i q) := by
                  rw [hy1, ← hK]
                simp only [hKy, ← hK, ↓reduceIte]
            · have hc' : (false, (true, false, true)) ≠ (blockY q.1 i, K i q) :=
                fun hp ↦ hK (congrArg Prod.snd hp)
              simp only [hc', hK, ↓reduceIte]
          rw [hfull, perspectiveBinEntropy_self]
      have hz_false : (∑ zb : Bool × Bool,
          perspectiveBinEntropy ((c.map (K i) (false, zb)).toReal)
            ((c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (false, zb))).toReal)) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun z2 _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hfalse_z1 z2 b, ENNReal.toReal_zero, perspectiveBinEntropy_zero_right]
      rw [hz_false, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
      have h10 : (∑ b : Bool, perspectiveBinEntropy ((c.map (K i) (true, false, b)).toReal)
          ((c.map (fun q ↦ (blockY q.1 i, K i q)) (false, (true, false, b))).toReal)) = 0 := by
        rw [Fintype.sum_bool, hfalse_z2 false, hfalse_z2 true, add_zero]
      rw [h10, add_zero, Fintype.sum_bool]
      have h11_sum := hprob_K_le i (fun q ↦ blockY q.1 i) true true
      rw [Fintype.sum_bool] at h11_sum
      linarith
    have hdiag_sum : ∀ i : Fin n,
        (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (false, false)).toReal +
          (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (true, true)).toReal =
          1 - coordZDist μ S i := fun i ↦ by
      let Q := c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))
      have h1 : ∑ x : Bool × Bool, Q x = 1 := (tsum_fintype Q).symm.trans Q.tsum_coe
      have hsum : ∑ x : Bool × Bool, (Q x).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun x _ ↦ Q.apply_ne_top x), h1, ENNReal.toReal_one]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsum
      have hpair := coordZDist_bool_eq_two_mul_offdiag μ S i
      change (Q (false, false)).toReal + (Q (true, true)).toReal = 1 - coordZDist μ S i
      linarith [hpair.1, hpair.2]
    have hsum_dist : ∑ i : Fin n, (1 - coordZDist μ S i) = (n : ℝ) * (1 - avgZDist μ S) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, avgZDist_eq_sum_coordZDist μ S]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      field_simp [hn_ne]
    calc
      condEntropyRVBits c (fun q ↦ blockX q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) +
          condEntropyRVBits c (fun q ↦ blockY q.1) (fun q ↦ (blockZ q.1, blockZ q.2))
        ≤ (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockX q.1 i)
            (fun q ↦ (blockZ q.1, blockZ q.2))) +
          (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockY q.1 i)
            (fun q ↦ (blockZ q.1, blockZ q.2))) := add_le_add hpiX hpiY
      _ ≤ (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockX q.1 i) (K i)) +
          (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockY q.1 i) (K i)) :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hcompX i)
            (Finset.sum_le_sum fun i _ ↦ hcompY i)
      _ ≤ (∑ i : Fin n,
            ((c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (false, false)).toReal)) +
          (∑ i : Fin n,
            ((c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (true, true)).toReal)) :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hX_coord i)
            (Finset.sum_le_sum fun i _ ↦ hY_coord i)
      _ = ∑ i : Fin n, (1 - coordZDist μ S i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hdiag_sum i
      _ = (n : ℝ) * (1 - avgZDist μ S) := hsum_dist

/-- **Equation `\eqref{eq:zeroErrorEq3}`** (lines 194–202): for any extreme source `μ`
satisfying `\eqref{eq:probDist}` and any zero-error coding scheme `S`,
$$H_2(M_1, M_2 \mid \mathbf{Z}, \tilde{\mathbf{Z}}) \le
  n\bigl(1 - d_{\mathrm{avg}}(\mathbf{Z})\bigr).$$ -/
theorem condEntropy_msgPair_given_blockZ_pair_le_extreme {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (hExt : IsExtremeSource μ p) {n : ℕ} (S : XorCodingScheme Bool n)
    (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ S.rvPair q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
      (n : ℝ) * (1 - avgZDist μ S) :=
  (condEntropy_msgPair_given_blockZ_pair_le μ S).trans
    (condEntropy_blockX_add_blockY_extreme hExt S hS)

/-- **Non-asymptotic Theorem 1 (``, lines 114–125)**:
for any Markov source `μ` satisfying `\eqref{eq:probDist}` with $P(Z = 0) = p$ and any zero-error
coding scheme `S`,
$$n \bigl(1 + L^*(p)\bigr) \le \mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))].$$ -/
theorem mainResult_lower_bound_block {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (hExt : IsExtremeSource μ p) {n : ℕ} (S : XorCodingScheme Bool n)
    (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * (1 + mainResultLStar p) ≤ expectedSchemeLength μ S := by
  have hspec := hExt.support_spec
  have hcit := common_it_bounds hExt.1 S hS
  have heq1 := condEntropy_blockZ_given_msgPair_eq hExt.1 S hS
  have heq2 := condEntropy_msgPair_given_blockZ_pair_le μ S
  have heq3 := condEntropy_blockX_add_blockY_extreme hExt S hS
  have heq4 := condEntropy_blockZ_snd_given_fst_le μ S
  have hd_le := avgZDist_le μ S
  rw [hExt.2.1] at heq4 hd_le
  have hLStar := mainResultLStar_le (avgZDist_nonneg μ S) hd_le
  rw [hspec.2.2.2] at hcit
  rw [hspec.2.1, hspec.2.2.1] at heq1
  have hZ_bnd : condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair ≤
      (n : ℝ) * (realBinaryEntropyBits p - mainResultLStar p) := by
    have h1 : condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair ≤
        (n : ℝ) * (realBinaryEntropyBits p - mainResultL p (avgZDist μ S)) := by
      rw [mainResultL_def]
      linarith
    have h2 : (n : ℝ) * (realBinaryEntropyBits p - mainResultL p (avgZDist μ S)) ≤
        (n : ℝ) * (realBinaryEntropyBits p - mainResultLStar p) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    linarith
  linarith

/-- **Theorem 1 (``, lines 114–125)**:
if $(X, Z, Y)$ satisfies `\eqref{eq:probDist}` with $p = P(Z = 0)$, then every achievable
zero-error sum-rate $R_1 + R_2$ satisfies
$$R_1 + R_2 \ge 1 + L^*(p).$$ -/
theorem mainResult_lower_bound {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (hExt : IsExtremeSource μ p) {Rsum : ℝ} (hR : IsAchievableXorSumRate μ Rsum) :
    1 + mainResultLStar p ≤ Rsum := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (isAchievableXorSumRate_iff μ Rsum).1 hR ε hε
  let n := max N 1
  have hn_ge : n ≥ N := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1 : 1 ≤ n)
  obtain ⟨S, hzero, hlen⟩ := hN n hn_ge
  have hblock := (mainResult_lower_bound_block hExt S hzero).trans hlen
  exact le_of_mul_le_mul_left hblock hn_pos

/-- Joint non-vacuity of Theorem 1: for any $p \in [0, 1]$, `extremeSourcePMF p` satisfies
`IsExtremeSource` and admits achievable sum-rate $2$, with $1 + L^*(p) \le 2$. -/
theorem mainResult_nonvacuous (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsExtremeSource (extremeSourcePMF p hp0 hp1) p ∧
      IsAchievableXorSumRate (extremeSourcePMF p hp0 hp1) 2 ∧
      1 + mainResultLStar p ≤ 2 :=
  ⟨isExtremeSource_extremeSourcePMF p hp0 hp1,
    isAchievableXorSumRate_two (extremeSourcePMF p hp0 hp1),
    mainResult_lower_bound (isExtremeSource_extremeSourcePMF p hp0 hp1)
      (isAchievableXorSumRate_two (extremeSourcePMF p hp0 hp1))⟩

/-- Cut-set lower bound on `\eqref{eq:probDist}` equals $1$ for every $p \in [0, 1]$, whereas
Theorem 1 gives $1 < 1 + L^*(p)$ for all $p \in (0, 1)$, strictly beating the cut-set bound
(``, `main.tex:126`). -/
theorem cutSet_lt_mainResult {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    max (condEntropyRVBits (extremeSourcePMF p hp0.le hp1.le) sourceX sourceZ +
          condEntropyRVBits (extremeSourcePMF p hp0.le hp1.le) sourceY sourceZ)
        (entropyRVBits (extremeSourcePMF p hp0.le hp1.le) sourceXor) = 1 ∧
      1 < 1 + mainResultLStar p := by
  let μ := extremeSourcePMF p hp0.le hp1.le
  have hExt := isExtremeSource_extremeSourcePMF p hp0.le hp1.le
  have hspec := hExt.support_spec
  have hxor : entropyRVBits μ sourceXor = 1 := by
    rw [entropyRVBits_bool]
    have h0 : (μ.map sourceXor false).toReal = 1 / 2 := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> simp [PMF.apply_ne_top])]
      trans ∑ ω : Bool × Bool × Bool,
          if ω.1 = true ∧ ω.2.2 = true then (if ω.2.1 then (1 - p) / 2 else p / 2) else 0
      · refine Finset.sum_congr rfl fun ⟨x, z, y⟩ _ ↦ ?_
        cases x <;> cases z <;> cases y <;>
          simp [sourceXor_apply, μ, extremeSourcePMF, mkMarkovSource_apply, PMF.pure_apply,
            ENNReal.toReal_mul] <;> ring
      · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, and_self, and_false, false_and]
        ring
    rw [h0, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, realBinaryEntropyBits_two_inv]
  have hcut : max (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ)
      (entropyRVBits μ sourceXor) = 1 := by
    rw [hspec.2.1, hspec.2.2.1, hxor]; norm_num
  have hcont : Continuous (fun d : ℝ ↦ mainResultL p d) := by
    simp only [mainResultL_def]
    exact continuous_const.add
      ((continuous_id.sub (continuous_const.mul
        (continuous_realBinaryEntropyBits.comp (continuous_id.div_const _)))).sub
        (continuous_const.mul
          (continuous_realBinaryEntropyBits.comp (continuous_id.div_const _))))
  have hne : (Set.Icc (0 : ℝ) (2 * p * (1 - p))).Nonempty :=
    ⟨0, le_rfl, mul_nonneg (mul_nonneg (by norm_num) hp0.le) (sub_nonneg.2 hp1.le)⟩
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hLStar_eq : mainResultLStar p = mainResultL p d₀ := by
    refine le_antisymm (mainResultLStar_le hd₀_mem.1 hd₀_mem.2) ?_
    refine le_csInf ⟨mainResultL p 0, ⟨0, le_rfl,
      mul_nonneg (mul_nonneg (by norm_num) hp0.le) (sub_nonneg.2 hp1.le), rfl⟩⟩ ?_
    rintro r ⟨d, hd0, hd1, rfl⟩
    exact hd₀_min ⟨hd0, hd1⟩
  have hpos : 0 < mainResultL p d₀ := by
    rcases eq_or_lt_of_le hd₀_mem.1 with h0 | hgt
    · rw [← h0, mainResultL_def]
      simp only [zero_div, realBinaryEntropyBits_zero, mul_zero, sub_zero, add_zero]
      exact realBinaryEntropyBits_pos hp0 hp1
    · exact hgt.trans_le (mainResultL_ge_self hp0.le hp1.le hd₀_mem.1 hd₀_mem.2)
  rw [hLStar_eq]
  exact ⟨hcut, by linarith⟩

/-! ### Comparison with Proposition 1 (`p = 1/2` vs `p = 1/16`) -/

private lemma mainResultLStar_half_ge :
    2 - Real.log 3 / Real.log 2 ≤ mainResultLStar (1 / 2) := by
  refine le_csInf ⟨mainResultL (1 / 2) 0, ⟨0, le_rfl, by norm_num, rfl⟩⟩ ?_
  rintro r ⟨d, hd0, hd1, rfl⟩
  have hd1' : d ≤ 1 / 2 := by linarith
  have hd_lt1 : d < 1 := by linarith
  rw [mainResultL_def, realBinaryEntropyBits_half]
  have hsimp : (1 : ℝ) / 2 * realBinaryEntropyBits (d / (2 * (1 / 2))) +
      (1 - 1 / 2) * realBinaryEntropyBits (d / (2 * (1 - 1 / 2))) = realBinaryEntropyBits d := by
    have h1 : 2 * ((1 : ℝ) / 2) = 1 := by norm_num
    have h2 : 2 * (1 - (1 : ℝ) / 2) = 1 := by norm_num
    rw [h1, h2, div_one]; ring
  rw [show 1 + (d - 1 / 2 * realBinaryEntropyBits (d / (2 * (1 / 2))) -
      (1 - 1 / 2) * realBinaryEntropyBits (d / (2 * (1 - 1 / 2)))) =
      1 + d - (1 / 2 * realBinaryEntropyBits (d / (2 * (1 / 2))) +
        (1 - 1 / 2) * realBinaryEntropyBits (d / (2 * (1 - 1 / 2)))) by ring, hsimp]
  rw [realBinaryEntropyBits_def, realBinaryEntropy_def]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht1 : d - 1 / 3 ≤ d * Real.log (3 * d) := by
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · simp
    · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / (3 * d) by positivity)
      have heq : Real.log (1 / (3 * d)) = -Real.log (3 * d) := by
        rw [one_div, Real.log_inv]
      rw [heq] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hd0
      have hrhs : d * -(1 / (3 * d) - 1) = d - 1 / 3 := by
        field_simp [hd_pos.ne']; ring
      linarith
  have ht2 : (1 - d) - 2 / 3 ≤ (1 - d) * Real.log (3 * (1 - d) / 2) := by
    have h1d_pos : 0 < 1 - d := sub_pos.2 hd_lt1
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 / (3 * (1 - d)) by positivity)
    have heq : Real.log (2 / (3 * (1 - d))) = -Real.log (3 * (1 - d) / 2) := by
      rw [← Real.log_inv, inv_div]
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) h1d_pos.le
    have hrhs : (1 - d) * -(2 / (3 * (1 - d)) - 1) = (1 - d) - 2 / 3 := by
      field_simp [h1d_pos.ne']; ring
    linarith
  have hlog4 : Real.log (3 * (1 - d) / 2) = Real.log 3 + Real.log (1 - d) - Real.log 2 := by
    have h1d_ne : 1 - d ≠ 0 := (sub_pos.2 hd_lt1).ne'
    rw [Real.log_div (mul_ne_zero (by norm_num) h1d_ne) (by norm_num),
      Real.log_mul (by norm_num) h1d_ne]
  have hd_kl : 0 ≤ Real.log 3 + d * Real.log d + (1 - d) * Real.log (1 - d) +
      (d - 1) * Real.log 2 := by
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero]
      linarith [Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)]
    · have hlog3 : Real.log (3 * d) = Real.log 3 + Real.log d :=
        Real.log_mul (by norm_num) hd_pos.ne'
      rw [hlog3] at ht1
      rw [hlog4] at ht2
      linarith
  have hneg : -(Real.negMulLog d + Real.negMulLog (1 - d)) =
      d * Real.log d + (1 - d) * Real.log (1 - d) := by
    simp [Real.negMulLog]; ring
  have hmul : (2 - Real.log 3 / Real.log 2) * Real.log 2 ≤
      (1 + d - (Real.negMulLog d + Real.negMulLog (1 - d)) / Real.log 2) * Real.log 2 := by
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hlog2

/-- At $p = 1/2$, Theorem 1 strictly improves upon Proposition 1 (``). -/
theorem nairExtension_lt_mainResult_half :
    nairExtensionBound (extremeSourcePMF (1 / 2) (by norm_num) (by norm_num)) <
      1 + mainResultLStar (1 / 2) := by
  let μ := extremeSourcePMF (1 / 2) (by norm_num) (by norm_num)
  let κ : Bool × Bool → PMF Bool := fun xz ↦
    if xz.2 then bernoulliPMF (1 / 2) (by norm_num) (by norm_num) else PMF.pure xz.1
  let q := AuxiliaryChannelXZ μ κ
  have hmarg : q.map Prod.fst = μ := auxiliaryChannelXZ_map_fst μ κ
  have hmk : IsMarkovAuxiliaryXZ q := isMarkovAuxiliaryXZ_auxiliaryChannelXZ μ κ
  have hU_le := nairExtensionTermU_le μ q hmarg hmk
  let flipZSwap : Bool × Bool × Bool → Bool × Bool × Bool := fun ω ↦ (ω.2.2, !ω.2.1, ω.1)
  have hflip_invol : Function.Involutive flipZSwap := fun ⟨x, z, y⟩ ↦ by
    simp [flipZSwap]
  have hflip_eq : μ.map flipZSwap = μ := by
    ext ⟨x, z, y⟩
    simp only [PMF.map_apply, μ]
    rw [tsum_eq_single (flipZSwap (x, z, y))]
    · have hsingle : flipZSwap (flipZSwap (x, z, y)) = (x, z, y) := hflip_invol _
      have hb12 : ∀ b : Bool, bernoulliPMF (1 / 2) (by norm_num) (by norm_num) b =
          ENNReal.ofReal (1 / 2) := fun b ↦ by
        cases b <;> simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      simp only [hsingle, ↓reduceIte, extremeSourcePMF, mkMarkovSource_apply, flipZSwap]
      simp_rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num] at hb12 ⊢
      cases x <;> cases z <;> cases y <;> simp [PMF.pure_apply, hb12]
    · intro ω' hne
      have hne' : (x, z, y) ≠ flipZSwap ω' := fun h ↦ hne (by rw [h, hflip_invol])
      simp [hne']
  let qV : PMF ((Bool × Bool × Bool) × Bool) := q.map fun p ↦ (flipZSwap p.1, p.2)
  have hmargV : qV.map Prod.fst = μ := by
    have hcomp : qV.map Prod.fst = (q.map Prod.fst).map flipZSwap := by
      dsimp only [qV]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hcomp, hmarg, hflip_eq]
  let negPair : Bool × Bool → Bool × Bool := fun yz ↦ (yz.1, !yz.2)
  have hneg_inj : Function.Injective negPair := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    cases b₁ <;> cases b₂ <;> simp_all [negPair, Prod.ext_iff]
  let negEquiv : (Bool × Bool) ≃ (Bool × Bool) :=
    ⟨negPair, negPair, fun ⟨a, b⟩ ↦ by simp [negPair], fun ⟨a, b⟩ ↦ by simp [negPair]⟩
  have hmkV : IsMarkovAuxiliaryYZ qV := by
    rw [isMarkovAuxiliaryYZ_iff]
    rw [isMarkovAuxiliaryXZ_iff] at hmk
    have h1 : entropyRVBits qV (fun p ↦ (p.2, (sourceY p.1, sourceZ p.1))) =
        entropyRVBits q (fun p ↦ (p.2, (sourceX p.1, sourceZ p.1))) := by
      dsimp only [qV]
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      have hfun : ((fun p : (Bool × Bool × Bool) × Bool ↦ (p.2, (sourceY p.1, sourceZ p.1))) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
          (Equiv.prodCongr (Equiv.refl Bool) negEquiv) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (p.2, (sourceX p.1, sourceZ p.1)) := rfl
      rw [hfun]
      exact entropyRVBits_comp_of_injective q _ (Equiv.injective _)
    have h2 : entropyRVBits qV (fun p ↦ (sourceY p.1, sourceZ p.1)) =
        entropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) := by
      dsimp only [qV]
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      have hfun : ((fun p : (Bool × Bool × Bool) × Bool ↦ (sourceY p.1, sourceZ p.1)) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
          negPair ∘ fun p : (Bool × Bool × Bool) × Bool ↦ (sourceX p.1, sourceZ p.1) := rfl
      rw [hfun]
      exact entropyRVBits_comp_of_injective q _ hneg_inj
    have h3 : entropyRVBits qV (fun p ↦ (sourceX p.1, (sourceY p.1, sourceZ p.1))) =
        entropyRVBits q (fun p ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1))) := by
      dsimp only [qV]
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      have hfun : ((fun p : (Bool × Bool × Bool) × Bool ↦
          (sourceX p.1, (sourceY p.1, sourceZ p.1))) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
          (Equiv.prodCongr (Equiv.refl Bool) negEquiv) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1)) := rfl
      rw [hfun]
      exact entropyRVBits_comp_of_injective q _ (Equiv.injective _)
    have h4 : entropyRVBits qV (fun p ↦ ((p.2, sourceX p.1), (sourceY p.1, sourceZ p.1))) =
        entropyRVBits q (fun p ↦ ((p.2, sourceY p.1), (sourceX p.1, sourceZ p.1))) := by
      dsimp only [qV]
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      have hfun : ((fun p : (Bool × Bool × Bool) × Bool ↦
          ((p.2, sourceX p.1), (sourceY p.1, sourceZ p.1))) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
          (Equiv.prodCongr (Equiv.refl (Bool × Bool)) negEquiv) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦
            ((p.2, sourceY p.1), (sourceX p.1, sourceZ p.1)) := rfl
      rw [hfun]
      exact entropyRVBits_comp_of_injective q _ (Equiv.injective _)
    rw [condMutualInfoRVBits_def, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub] at hmk ⊢
    rw [h1, h2, h3, h4]
    exact hmk
  have hV_le_qV := nairExtensionTermV_le μ qV hmargV hmkV
  have hV_le : nairExtensionTermV μ ≤
      condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd := by
    have hV1 : condEntropyRVBits qV (fun p ↦ sourceXor p.1) Prod.snd =
        condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd := by
      simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, qV, PMF.map_comp]
      have hf1 : ((fun p : (Bool × Bool × Bool) × Bool ↦ (sourceXor p.1, p.2)) ∘
          fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
          fun p : (Bool × Bool × Bool) × Bool ↦ (sourceXor p.1, p.2) := by
        ext ⟨⟨x, z, y⟩, u⟩
        · simp [sourceXor_apply, flipZSwap, Bool.bne_eq_xor, Bool.xor_comm]
        · rfl
      rw [hf1]; rfl
    have hV2 : condEntropyRVBits qV (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd =
        condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd := by
      simp only [condEntropyRVBits_eq_sub]
      have ha : entropyRVBits qV (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) =
          entropyRVBits q (fun p ↦ ((sourceY p.1, sourceZ p.1), p.2)) := by
        dsimp only [qV]
        rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
        have hfun : ((fun p : (Bool × Bool × Bool) × Bool ↦ ((sourceX p.1, sourceZ p.1), p.2)) ∘
            fun p : (Bool × Bool × Bool) × Bool ↦ (flipZSwap p.1, p.2)) =
            (Equiv.prodCongr negEquiv (Equiv.refl Bool)) ∘
            fun p : (Bool × Bool × Bool) × Bool ↦ ((sourceY p.1, sourceZ p.1), p.2) := rfl
        rw [hfun]
        exact entropyRVBits_comp_of_injective q _ (Equiv.injective _)
      have hb : entropyRVBits qV Prod.snd = entropyRVBits q Prod.snd := by
        dsimp only [qV]; rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
      rw [ha, hb]
    rwa [hV1, hV2] at hV_le_qV
  have hq_val : ∀ x z y u : Bool, (q ((x, z, y), u)).toReal =
      if z = false then (if y = true ∧ x = u then 1 / 4 else 0)
      else (if x = true then 1 / 8 else 0) := by
    intro x z y u
    simp only [q, AuxiliaryChannelXZ_apply, μ, extremeSourcePMF, mkMarkovSource_apply, κ]
    cases z <;> cases x <;> cases y <;> cases u <;>
      simp [PMF.pure_apply, ENNReal.toReal_mul, bernoulliPMF, PMF.ofFintype_apply] <;> norm_num
  have hU_marg : ∀ u : Bool, (q.map Prod.snd u).toReal = 1 / 2 := by
    intro u
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [Fintype.sum_prod_type]
      trans ∑ x : Bool, ∑ z : Bool, ∑ y : Bool, ∑ v : Bool,
          if u = v then (q ((x, z, y), v)).toReal else 0
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : u = v <;> simp only [h, ↓reduceIte, ENNReal.toReal_zero]
      · simp_rw [hq_val]
        simp only [Fintype.sum_bool]
        cases u <;> norm_num
    · intro p _; split_ifs <;> simp [q.apply_ne_top p]
  have hXor_cond : condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd =
      realBinaryEntropyBits (1 / 4) := by
    rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_bool]
    have hf : ∀ u : Bool, (q.map (fun p ↦ (sourceXor p.1, p.2)) (false, u)).toReal =
        if u then 3 / 8 else 1 / 8 := by
      intro u
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · simp_rw [Fintype.sum_prod_type]
        trans ∑ x : Bool, ∑ z : Bool, ∑ y : Bool, ∑ v : Bool,
            if (false, u) = (bne x y, v) then (q ((x, z, y), v)).toReal else 0
        · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
            Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : (false, u) = (bne x y, v) <;>
            simp only [h, sourceXor_apply, ↓reduceIte, ENNReal.toReal_zero]
        · simp_rw [hq_val]
          simp only [Fintype.sum_bool]
          cases u <;> simp; norm_num
      · intro p _; split_ifs <;> simp [q.apply_ne_top p]
    rw [hU_marg false, hU_marg true, hf false, hf true]
    simp only [perspectiveBinEntropy_def, ↓reduceIte, Bool.false_eq_true]
    norm_num
    rw [show (1 : ℝ) / 4 = 1 - 3 / 4 by norm_num, realBinaryEntropyBits_one_sub]
    ring
  have hYZ_cond : condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd = 3 / 2 := by
    have hU_ent : entropyRVBits q Prod.snd = 1 := by
      rw [entropyRVBits_bool, hU_marg false,
        show (1 : ℝ) / 2 = 2⁻¹ by norm_num, realBinaryEntropyBits_two_inv]
    have hJ_ent : entropyRVBits q (fun p ↦ ((sourceY p.1, sourceZ p.1), p.2)) = 5 / 2 := by
      rw [entropyRVBits_def, pmfShannonEntropyReal_def,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      have hp : ∀ y z u : Bool,
          (q.map (fun p ↦ ((sourceY p.1, sourceZ p.1), p.2)) ((y, z), u)).toReal =
          if z = false then (if y = true then 1 / 4 else 0) else 1 / 8 := by
        intro y z u
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
        · simp_rw [Fintype.sum_prod_type]
          trans ∑ x : Bool, ∑ z' : Bool, ∑ y' : Bool, ∑ v : Bool,
              if ((y, z), u) = ((y', z'), v) then (q ((x, z', y'), v)).toReal else 0
          · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z' _ ↦
              Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : ((y, z), u) = ((y', z'), v) <;>
              simp only [h, sourceY_apply, sourceZ_apply, ↓reduceIte, ENNReal.toReal_zero]
          · simp_rw [hq_val]
            simp only [Fintype.sum_bool]
            cases y <;> cases z <;> cases u <;> norm_num
        · intro p _; split_ifs <;> simp [q.apply_ne_top p]
      simp only [hp]
      have hlog4 : Real.negMulLog (1 / 4 : ℝ) = Real.log 2 / 2 := by
        simp only [Real.negMulLog, one_div, Real.log_inv]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
      have hlog8 : Real.negMulLog (1 / 8 : ℝ) = 3 * Real.log 2 / 8 := by
        simp only [Real.negMulLog, one_div, Real.log_inv]
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; ring
      norm_num [hlog4, hlog8]
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]; ring
    rw [condEntropyRVBits_eq_sub, hJ_ent, hU_ent]; norm_num
  have h14 : realBinaryEntropyBits (1 / 4) = 2 - 3 / 4 * (Real.log 3 / Real.log 2) := by
    rw [realBinaryEntropyBits_def, realBinaryEntropy_def]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring
  have hExt := isExtremeSource_extremeSourcePMF (1 / 2) (by norm_num) (by norm_num)
  have hspec := hExt.support_spec
  have hHZ : entropyRVBits μ sourceZ = 1 := by
    rw [entropyRVBits_bool, hExt.2.1,
      show (1 : ℝ) / 2 = 2⁻¹ by norm_num, realBinaryEntropyBits_two_inv]
  have hNW_le : nairExtensionBound μ ≤ 5 / 2 - 3 / 4 * (Real.log 3 / Real.log 2) := by
    rw [nairExtensionBound_def, hspec.2.1, hspec.2.2.1, hHZ]
    have hmax : max (nairExtensionTermU μ) (nairExtensionTermV μ) ≤
        realBinaryEntropyBits (1 / 4) - 3 / 2 := by
      rw [← hXor_cond, ← hYZ_cond]
      exact max_le hU_le hV_le
    linarith [hmax, h14]
  have hgap : 5 / 2 - 3 / 4 * (Real.log 3 / Real.log 2) < 3 - Real.log 3 / Real.log 2 := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlt : Real.log (3 : ℝ) < 2 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    have hdiv := (div_lt_iff₀ hlog2).2 hlt
    linarith
  linarith [hNW_le, hgap, mainResultLStar_half_ge]

private lemma g_nair_convex :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ realBinaryEntropyBits (t / 2) - realBinaryEntropyBits t - t) := by
  let g : ℝ → ℝ := fun t ↦ realBinaryEntropyBits (t / 2) - realBinaryEntropyBits t - t
  let g1 : ℝ → ℝ := fun s ↦
    (Real.log (2 - s) / 2 + Real.log s / 2 - Real.log (1 - s)) / Real.log 2 - 1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g1 s) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have h1 : HasDerivAt (fun x ↦ realBinaryEntropyBits (x / 2))
        (Real.logb 2 ((1 - s / 2) / (s / 2)) * (1 / 2)) s :=
      (hasDerivAt_realBinaryEntropyBits (by linarith) (by linarith)).comp s
        ((hasDerivAt_id' s).div_const 2)
    have h2 : HasDerivAt realBinaryEntropyBits (Real.logb 2 ((1 - s) / s)) s :=
      hasDerivAt_realBinaryEntropyBits hs0 hs1
    have h3 := (h1.sub h2).sub (hasDerivAt_id' s)
    refine h3.congr_deriv ?_
    simp only [g1, Real.logb, show (1 - s / 2) / (s / 2) = (2 - s) / s by field_simp [hs0.ne']]
    rw [Real.log_div (by linarith) hs0.ne', Real.log_div (sub_pos.2 hs1).ne' hs0.ne']
    field_simp [hlog2.ne']
    ring
  have hdiff_on : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
    fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg_eq : Set.EqOn (deriv g) g1 (Set.Ioo 0 1) :=
    fun s hs ↦ (hg_deriv s hs).deriv
  have hg1_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g1 (1 / (Real.log 2 * s * (1 - s) * (2 - s))) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have h1s_ne : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
    have h2s_ne : 2 - s ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x ↦ Real.log (2 - x)) (-(1 : ℝ) / (2 - s)) s :=
      ((Real.hasDerivAt_log h2s_ne).comp s
        ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id' s))).congr_deriv (by ring)
    have hd2 : HasDerivAt Real.log (s⁻¹) s := Real.hasDerivAt_log hs0.ne'
    have hd3 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 : ℝ) / (1 - s)) s :=
      ((Real.hasDerivAt_log h1s_ne).comp s
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s))).congr_deriv (by ring)
    refine ((((hd1.div_const 2).add (hd2.div_const 2)).sub hd3).div_const (Real.log 2)
      |>.sub (hasDerivAt_const s (1 : ℝ))).congr_deriv ?_
    field_simp [hlog2.ne', hs0.ne', h1s_ne, h2s_ne]
    ring
  have hdiff2_on : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) := fun t ht ↦
    ((hg1_deriv t ht).differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg_eq)).differentiableWithinAt
  have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv g) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have h2t : 0 < 2 - t := by linarith
    have heq_t : deriv (deriv g) t = deriv g1 t :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg_eq)
    rw [heq_t, (hg1_deriv t ht).deriv]
    positivity
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have hc : Continuous g :=
      ((continuous_realBinaryEntropyBits.comp (continuous_id.div_const 2)).sub
        continuous_realBinaryEntropyBits).sub continuous_id
    exact hc.continuousOn
  exact convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont (by simpa [interior_Icc] using hdiff_on)
    (by simpa [interior_Icc] using hdiff2_on) (by simpa [interior_Icc] using hderiv2)

private lemma realBinaryEntropyBits_ge_of_mem_Icc {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hsa : a ≤ s) (hs1 : s ≤ 1 - a) :
    realBinaryEntropyBits a ≤ realBinaryEntropyBits s := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have hs_eq : s = 1 / 2 := by linarith
    rw [hs_eq]
  · have hden_pos : 0 < 1 - 2 * a := by linarith
    let t : ℝ := (1 - a - s) / (1 - 2 * a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, div_le_one hden_pos]
      linarith
    have hsum_t : t + (1 - t) = 1 := by ring
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
    have ha'_mem : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hs_eq : t • a + (1 - t) • (1 - a) = s := by
      have hden_ne : 1 - a * 2 ≠ 0 := by linarith
      simp only [smul_eq_mul, t]
      field_simp [hden_ne]
      ring
    have hconc := strictConcaveOn_realBinaryEntropyBits.concaveOn.2 ha_mem ha'_mem ht0 ht1 hsum_t
    rw [hs_eq, smul_eq_mul, smul_eq_mul, realBinaryEntropyBits_one_sub] at hconc
    linarith

/-- **Disproof of `main.tex:126` / Figure 2 near $p = 0$**: at $p = 1/16$,
$1 + L^*(1/16) \le 143/128 < 15/16 + h_b(1/32) \le \mathrm{nairExtensionBound}\,\mu$,
so Proposition 1 (``) strictly exceeds Theorem 1
(``) on `\eqref{eq:probDist}` at $p = 1/16$. -/
theorem mainResult_lt_nairExtension_one_sixteenth :
    1 + mainResultLStar (1 / 16) <
      nairExtensionBound (extremeSourcePMF (1 / 16) (by norm_num) (by norm_num)) := by
  let μ := extremeSourcePMF (1 / 16) (by norm_num) (by norm_num)
  have hExt := isExtremeSource_extremeSourcePMF (1 / 16) (by norm_num) (by norm_num)
  have hspec := hExt.support_spec
  have hT1_le : 1 + mainResultLStar (1 / 16) ≤ 143 / 128 := by
    have hd_le := mainResultLStar_le (p := 1 / 16) (d := 2 * (1 / 16) * (1 - 1 / 16))
      (by norm_num) (by norm_num)
    have hval : mainResultL (1 / 16) (2 * (1 / 16) * (1 - 1 / 16)) = 15 / 128 := by
      rw [mainResultL_def]
      have heq := mul_realBinaryEntropyBits_div_add_eq_self (1 / 16)
      have h1 : (1 / 16 : ℝ) * (1 - 1 / 16) / (1 / 16) =
          (2 * (1 / 16) * (1 - 1 / 16)) / (2 * (1 / 16)) := by ring
      have h2 : (1 / 16 : ℝ) * (1 - 1 / 16) / (1 - 1 / 16) =
          (2 * (1 / 16) * (1 - 1 / 16)) / (2 * (1 - 1 / 16)) := by ring
      rw [h1, h2] at heq
      linarith
    linarith
  have hV_ge : realBinaryEntropyBits (1 / 32) - realBinaryEntropyBits (1 / 16) - 1 / 16 ≤
      nairExtensionTermV μ := by
    let q0 : PMF ((Bool × Bool × Bool) × Fin 1) := μ.map fun ω ↦ (ω, 0)
    have hmarg0 : q0.map Prod.fst = μ := by
      rw [PMF.map_comp]; exact PMF.map_id _
    have hmk0 : IsMarkovAuxiliaryYZ q0 := by
      rw [isMarkovAuxiliaryYZ_iff]
      exact condMutualInfoRVBits_of_subsingleton_left _ _ _ _
    rw [nairExtensionTermV_def]
    refine le_csInf ⟨_, ⟨1, one_pos, q0, hmarg0, hmk0, rfl⟩⟩ ?_
    rintro r ⟨k, _, q, hmarg, hmk, rfl⟩
    have hmc := (condMutualInfoRVBits_eq_zero_iff q _ _ _).1 ((isMarkovAuxiliaryYZ_iff q).1 hmk)
    have hsupp := hspec.1
    have hq_supp : ∀ x z y : Bool, ∀ v : Fin k,
        ((x, z, y), v) ∈ q.support → (z = false → y = true) ∧ (z = true → x = true) := by
      intro x z y v hmem
      have hm1 : (x, z, y) ∈ μ.support := by
        rw [← hmarg]
        exact (PMF.mem_support_map_iff Prod.fst q _).2 ⟨((x, z, y), v), hmem, rfl⟩
      exact hsupp x z y hm1
    let pv : Fin k → ℝ := fun v ↦ (q.map Prod.snd v).toReal
    let av : Fin k → ℝ := fun v ↦ (q.map (fun p ↦ (sourceZ p.1, p.2)) (false, v)).toReal
    let cv : Fin k → ℝ := fun v ↦ (q.map (fun p ↦ (sourceXor p.1, p.2)) (false, v)).toReal
    have hpv_nn : ∀ v : Fin k, 0 ≤ pv v := fun _ ↦ ENNReal.toReal_nonneg
    have hpv_sum : ∑ v : Fin k, pv v = 1 := by
      let qV := q.map Prod.snd
      rw [← ENNReal.toReal_sum (fun v _ ↦ qV.apply_ne_top v),
        (tsum_fintype qV).symm.trans qV.tsum_coe, ENNReal.toReal_one]
    have hav_nn : ∀ v : Fin k, 0 ≤ av v := fun _ ↦ ENNReal.toReal_nonneg
    have hav_le : ∀ v : Fin k, av v ≤ pv v := fun v ↦ by
      have hle : q.map (fun p ↦ (sourceZ p.1, p.2)) (false, v) ≤ q.map Prod.snd v := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hp : (false, v) = (sourceZ p.1, p.2)
        · have hv : p.2 = v := (congrArg Prod.snd hp).symm
          have h2 : v = p.2 := hv.symm
          simp only [hp, ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · simp only [hp, ↓reduceIte, zero_le]
      exact ENNReal.toReal_mono ((q.map Prod.snd).apply_ne_top v) hle
    have hav_sum : ∑ v : Fin k, av v = 1 / 16 := by
      let qZV := q.map (fun p ↦ (sourceZ p.1, p.2))
      have h1 : (∑ v : Fin k, qZV (false, v)) = qZV.map Prod.fst false := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add]
      have h2 : qZV.map Prod.fst = μ.map sourceZ := by
        dsimp only [qZV]; rw [PMF.map_comp, ← hmarg, PMF.map_comp]; rfl
      have hr : ∑ v : Fin k, (qZV (false, v)).toReal = (μ.map sourceZ false).toReal := by
        rw [← ENNReal.toReal_sum (fun v _ ↦ qZV.apply_ne_top _), h1, h2]
      change ∑ v : Fin k, (qZV (false, v)).toReal = 1 / 16
      rw [hr, hExt.2.1]
    have hq_zero_z0 : ∀ v : Fin k,
        (q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((false, false), v)).toReal =
          av v / 2 := by
      intro v
      have hmi := hmc v false (true, false)
      have h_yz_val : (q.map (fun p ↦ (sourceY p.1, sourceZ p.1)) (true, false)).toReal =
          1 / 16 := by
        have hm : q.map (fun p ↦ (sourceY p.1, sourceZ p.1)) =
            μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) := by
          rw [← hmarg, PMF.map_comp]; rfl
        rw [hm]
        dsimp only [μ]
        rw [extremeSourcePMF, mkMarkovSource_map_sourceY_sourceZ]
        simp [PMF.pure_apply, bernoulliPMF_false]
      have h_xyz_val : (q.map (fun p ↦ (sourceX p.1, (sourceY p.1, sourceZ p.1)))
          (false, (true, false))).toReal = 1 / 32 := by
        have hm : q.map (fun p ↦ (sourceX p.1, (sourceY p.1, sourceZ p.1))) =
            μ.map (fun ω ↦ (sourceX ω, (sourceY ω, sourceZ ω))) := by
          rw [← hmarg, PMF.map_comp]; rfl
        rw [hm, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (false, false, true)]
        · simp [μ, extremeSourcePMF, mkMarkovSource_apply, PMF.pure_apply, ENNReal.toReal_mul]
          norm_num
        · rintro ⟨a, b, c⟩ _ hne
          have hne' : (false, (true, false)) ≠ (a, (c, b)) := fun h ↦ hne
            (Prod.ext (congrArg Prod.fst h).symm (Prod.ext (congrArg (fun t ↦ t.2.2) h).symm
              (congrArg (fun t ↦ t.2.1) h).symm))
          simp [hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h_lhs : q.map (fun p ↦ (p.2, sourceX p.1, (sourceY p.1, sourceZ p.1)))
          (v, false, (true, false)) =
          q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((false, false), v) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ⟨⟨a, b, c⟩, w⟩ ↦ ?_
        by_cases hq0 : q ((a, b, c), w) = 0
        · simp [hq0]
        · have hmem : ((a, b, c), w) ∈ q.support := (q.mem_support_iff _).2 hq0
          have hc : b = false → c = true := (hq_supp a b c w hmem).1
          by_cases h1 : (v, false, (true, false)) = (w, a, (c, b)) <;>
            by_cases h2 : ((false, false), v) = ((a, b), w)
          · simp only [sourceX_apply, sourceY_apply, sourceZ_apply, h1, h2, ↓reduceIte]
          · simp only [Prod.mk.injEq] at h1 h2
            exact False.elim (h2 ⟨⟨h1.2.1, h1.2.2.2⟩, h1.1⟩)
          · simp only [Prod.mk.injEq] at h1 h2
            exact False.elim (h1 ⟨h2.2, h2.1.1, (hc h2.1.2.symm).symm, h2.1.2⟩)
          · simp only [sourceX_apply, sourceY_apply, sourceZ_apply, h1, h2, ↓reduceIte]
      have h_rhs : q.map (fun p ↦ (p.2, (sourceY p.1, sourceZ p.1))) (v, (true, false)) =
          q.map (fun p ↦ (sourceZ p.1, p.2)) (false, v) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ⟨⟨a, b, c⟩, w⟩ ↦ ?_
        by_cases hq0 : q ((a, b, c), w) = 0
        · simp [hq0]
        · have hmem : ((a, b, c), w) ∈ q.support := (q.mem_support_iff _).2 hq0
          have hc : b = false → c = true := (hq_supp a b c w hmem).1
          by_cases h1 : (v, (true, false)) = (w, (c, b)) <;>
            by_cases h2 : (false, v) = (b, w)
          · simp only [sourceY_apply, sourceZ_apply, h1, h2, ↓reduceIte]
          · simp only [Prod.mk.injEq] at h1 h2
            exact False.elim (h2 ⟨h1.2.2, h1.1⟩)
          · simp only [Prod.mk.injEq] at h1 h2
            exact False.elim (h1 ⟨h2.2, (hc h2.1.symm).symm, h2.1⟩)
          · simp only [sourceY_apply, sourceZ_apply, h1, h2, ↓reduceIte]
      have hmi_r := congrArg ENNReal.toReal hmi
      simp only [ENNReal.toReal_mul] at hmi_r
      have h_lhs_r := congrArg ENNReal.toReal h_lhs
      have h_rhs_r := congrArg ENNReal.toReal h_rhs
      rw [h_lhs_r, h_rhs_r, h_yz_val, h_xyz_val] at hmi_r
      change (q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((false, false), v)).toReal *
          (1 / 16) = av v * (1 / 32) at hmi_r
      linarith
    have hq_XZ_eq : condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd =
        ∑ v : Fin k, (perspectiveBinEntropy (pv v) (av v) + av v) := by
      rw [condEntropyRVBits_prod_left]
      have hZ : condEntropyRVBits q (fun p ↦ sourceZ p.1) Prod.snd =
          ∑ v : Fin k, perspectiveBinEntropy (pv v) (av v) :=
        condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy q _ _
      have hX : condEntropyRVBits q (fun p ↦ sourceX p.1) (fun p ↦ (sourceZ p.1, p.2)) =
          ∑ v : Fin k, av v := by
        rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_prod_type,
          Fintype.sum_bool]
        have htrue : ∑ v : Fin k,
            perspectiveBinEntropy ((q.map (fun p ↦ (sourceZ p.1, p.2)) (true, v)).toReal)
              ((q.map (fun p ↦ (sourceX p.1, (sourceZ p.1, p.2))) (false, (true, v))).toReal) =
            0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have h0 : q.map (fun p ↦ (sourceX p.1, (sourceZ p.1, p.2))) (false, (true, v)) = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff.2]
            rintro ⟨⟨a, b, c⟩, w⟩
            by_cases hq0 : q ((a, b, c), w) = 0
            · simp [hq0]
            · have hmem : ((a, b, c), w) ∈ q.support := (q.mem_support_iff _).2 hq0
              have hx : b = true → a = true := (hq_supp a b c w hmem).2
              by_cases hc : (false, (true, v)) = (sourceX (a, b, c), (sourceZ (a, b, c), w))
              · simp only [Prod.mk.injEq, sourceX_apply, sourceZ_apply] at hc
                exact False.elim (by have := hx hc.2.1.symm; rw [← hc.1] at this; cases this)
              · simp only [hc, ↓reduceIte]
          rw [h0, ENNReal.toReal_zero, perspectiveBinEntropy_zero_right]
        have hfalse : ∑ v : Fin k,
            perspectiveBinEntropy ((q.map (fun p ↦ (sourceZ p.1, p.2)) (false, v)).toReal)
              ((q.map (fun p ↦ (sourceX p.1, (sourceZ p.1, p.2))) (false, (false, v))).toReal) =
            ∑ v : Fin k, av v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hmeq : q.map (fun p ↦ (sourceX p.1, (sourceZ p.1, p.2))) (false, (false, v)) =
              q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((false, false), v) := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun ⟨⟨a, b, c⟩, w⟩ ↦ ?_
            by_cases h1 : (false, (false, v)) = (sourceX (a, b, c), (sourceZ (a, b, c), w)) <;>
              by_cases h2 : ((false, false), v) = ((sourceX (a, b, c), sourceZ (a, b, c)), w)
            · simp only [h1, h2, ↓reduceIte]
            · simp only [Prod.mk.injEq] at h1 h2
              exact False.elim (h2 ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩)
            · simp only [Prod.mk.injEq] at h1 h2
              exact False.elim (h1 ⟨h2.1.1, h2.1.2, h2.2⟩)
            · simp only [h1, h2, ↓reduceIte]
          rw [hmeq, hq_zero_z0 v]
          change perspectiveBinEntropy (av v) (av v / 2) = av v
          by_cases hav : av v = 0
          · simp [hav]
          · rw [perspectiveBinEntropy_def, show av v / 2 / av v = 2⁻¹ by field_simp [hav],
              realBinaryEntropyBits_two_inv, mul_one]
        rw [htrue, hfalse, zero_add]
      rw [hZ, hX, Finset.sum_add_distrib]
    have hcv_bounds : ∀ v : Fin k, av v / 2 ≤ cv v ∧ cv v ≤ pv v - av v / 2 := fun v ↦ by
      have h_one_zero : (q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2))
          ((true, false), v)).toReal = av v / 2 := by
        let qXZV := q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2))
        have hcomp : q.map (fun p ↦ (sourceZ p.1, p.2)) =
            qXZV.map (fun t ↦ (t.1.2, t.2)) := by
          dsimp only [qXZV]; rw [PMF.map_comp]; rfl
        have hsum : q.map (fun p ↦ (sourceZ p.1, p.2)) (false, v) =
            qXZV ((false, false), v) + qXZV ((true, false), v) := by
          rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type,
            Fintype.sum_bool]
          dsimp only
          have h1 : ∀ x : Bool,
              (∑ z : Bool, ∑ w : Fin k,
                if (false, v) = (z, w) then qXZV ((x, z), w) else 0) =
              qXZV ((x, false), v) := fun x ↦ by
            rw [Finset.sum_eq_single false]
            · rw [Finset.sum_eq_single v]
              · simp
              · intro w _ hw; simp [hw.symm]
              · intro hv; exact False.elim (hv (Finset.mem_univ _))
            · intro z _ hz
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              simp [hz.symm]
            · intro hz; exact False.elim (hz (Finset.mem_univ _))
          rw [add_comm]
          refine congrArg₂ (· + ·) ?_ ?_
          · convert h1 false
          · convert h1 true
        have hsum_r := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (qXZV.apply_ne_top _) (qXZV.apply_ne_top _)] at hsum_r
        linarith [hq_zero_z0 v]
      have hle_false : q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((true, false), v) ≤
          q.map (fun p ↦ (sourceXor p.1, p.2)) (false, v) := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_le_sum fun ⟨⟨a, b, c⟩, w⟩ _ ↦ ?_
        by_cases hq0 : q ((a, b, c), w) = 0
        · simp [hq0]
        · have hmem : ((a, b, c), w) ∈ q.support := (q.mem_support_iff _).2 hq0
          have hc : b = false → c = true := (hq_supp a b c w hmem).1
          by_cases h1 : ((true, false), v) = ((sourceX (a, b, c), sourceZ (a, b, c)), w)
          · have h1' := h1
            simp only [Prod.mk.injEq, sourceX_apply, sourceZ_apply] at h1'
            have hxor : (false, v) = (sourceXor (a, b, c), w) := by
              have hcc : c = true := hc h1'.1.2.symm
              simp [sourceXor_apply, ← h1'.1.1, hcc, ← h1'.2]
            simp only [h1, hxor, ↓reduceIte, le_rfl]
          · simp only [h1, ↓reduceIte, zero_le]
      have hle_true : q.map (fun p ↦ ((sourceX p.1, sourceZ p.1), p.2)) ((false, false), v) ≤
          q.map (fun p ↦ (sourceXor p.1, p.2)) (true, v) := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_le_sum fun ⟨⟨a, b, c⟩, w⟩ _ ↦ ?_
        by_cases hq0 : q ((a, b, c), w) = 0
        · simp [hq0]
        · have hmem : ((a, b, c), w) ∈ q.support := (q.mem_support_iff _).2 hq0
          have hc : b = false → c = true := (hq_supp a b c w hmem).1
          by_cases h1 : ((false, false), v) = ((sourceX (a, b, c), sourceZ (a, b, c)), w)
          · have h1' := h1
            simp only [Prod.mk.injEq, sourceX_apply, sourceZ_apply] at h1'
            have hxor : (true, v) = (sourceXor (a, b, c), w) := by
              have hcc : c = true := hc h1'.1.2.symm
              simp [sourceXor_apply, ← h1'.1.1, hcc, ← h1'.2]
            simp only [h1, hxor, ↓reduceIte, le_rfl]
          · simp only [h1, ↓reduceIte, zero_le]
      have hsum_xor : (q.map (fun p ↦ (sourceXor p.1, p.2)) (false, v)).toReal +
          (q.map (fun p ↦ (sourceXor p.1, p.2)) (true, v)).toReal = pv v := by
        let qXV := q.map (fun p ↦ (sourceXor p.1, p.2))
        have hcomp : q.map Prod.snd = qXV.map Prod.snd := by
          dsimp only [qXV]; rw [PMF.map_comp]; rfl
        have hsum : q.map Prod.snd v = qXV (false, v) + qXV (true, v) := by
          rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
          dsimp only
          have h1 : ∀ b : Bool, ∑ w : Fin k, (if v = w then qXV (b, w) else 0) = qXV (b, v) :=
            fun b ↦ by
              rw [Finset.sum_eq_single v]
              · simp
              · intro w _ hw; simp [hw.symm]
              · intro hv; exact False.elim (hv (Finset.mem_univ _))
          rw [add_comm]
          refine congrArg₂ (· + ·) ?_ ?_
          · convert h1 false
          · convert h1 true
        have hsum_r := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (qXV.apply_ne_top _) (qXV.apply_ne_top _)] at hsum_r
        exact hsum_r.symm
      have hr1 := ENNReal.toReal_mono ((q.map _).apply_ne_top _) hle_false
      have hr2 := ENNReal.toReal_mono ((q.map _).apply_ne_top _) hle_true
      rw [h_one_zero] at hr1
      rw [hq_zero_z0 v] at hr2
      exact ⟨hr1, by linarith⟩
    have h_xor_ge : ∑ v : Fin k, perspectiveBinEntropy (pv v) (av v / 2) ≤
        condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd := by
      rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rcases eq_or_lt_of_le (hpv_nn v) with hp0 | hp_pos
      · change perspectiveBinEntropy (pv v) (av v / 2) ≤ perspectiveBinEntropy (pv v) (cv v)
        rw [← hp0, perspectiveBinEntropy_zero_left, perspectiveBinEntropy_zero_left]
      · rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def]
        refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
        have ha0 : 0 ≤ av v / 2 / pv v :=
          div_nonneg (div_nonneg (hav_nn v) (by norm_num)) hp_pos.le
        have ha1 : av v / 2 / pv v ≤ 1 / 2 := by
          rw [div_le_iff₀ hp_pos]
          linarith [hav_le v]
        have hsa : av v / 2 / pv v ≤ cv v / pv v :=
          div_le_div_of_nonneg_right (hcv_bounds v).1 hp_pos.le
        have hs1 : cv v / pv v ≤ 1 - av v / 2 / pv v := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hp_pos]
          linarith [(hcv_bounds v).2]
        exact realBinaryEntropyBits_ge_of_mem_Icc ha0 ha1 hsa hs1
    let g : ℝ → ℝ := fun t ↦ realBinaryEntropyBits (t / 2) - realBinaryEntropyBits t - t
    let tv : Fin k → ℝ := fun v ↦ av v / pv v
    have htv_mem : ∀ v ∈ (Finset.univ : Finset (Fin k)), tv v ∈ Set.Icc (0 : ℝ) 1 := fun v _ ↦ by
      rcases eq_or_lt_of_le (hpv_nn v) with hp0 | hp_pos
      · simp [tv, ← hp0]
      · exact ⟨div_nonneg (hav_nn v) hp_pos.le, (div_le_one hp_pos).2 (hav_le v)⟩
    have havg : ∑ v : Fin k, pv v • tv v = 1 / 16 := by
      rw [← hav_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rcases eq_or_lt_of_le (hpv_nn v) with hp0 | hp_pos
      · have hav0 : av v = 0 := le_antisymm ((hav_le v).trans hp0.symm.le) (hav_nn v)
        simp [tv, ← hp0, hav0]
      · simp only [tv, smul_eq_mul]
        exact mul_div_cancel₀ _ hp_pos.ne'
    have hjensen := ConvexOn.map_sum_le g_nair_convex (fun v _ ↦ hpv_nn v) hpv_sum htv_mem
    rw [havg] at hjensen
    have hsum_g : ∑ v : Fin k, pv v • g (tv v) =
        ∑ v : Fin k, (perspectiveBinEntropy (pv v) (av v / 2) -
          perspectiveBinEntropy (pv v) (av v) - av v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rcases eq_or_lt_of_le (hpv_nn v) with hp0 | hp_pos
      · have hav0 : av v = 0 := le_antisymm ((hav_le v).trans hp0.symm.le) (hav_nn v)
        simp [← hp0, hav0]
      · simp only [g, tv, smul_eq_mul, perspectiveBinEntropy_def, mul_sub]
        have h1 : av v / pv v / 2 = av v / 2 / pv v := by ring
        have h2 : pv v * (av v / pv v) = av v := mul_div_cancel₀ _ hp_pos.ne'
        rw [h1, h2]
    rw [hsum_g, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hjensen
    rw [Finset.sum_add_distrib] at hq_XZ_eq
    rw [show (1 / 16 : ℝ) / 2 = 1 / 32 by norm_num] at hjensen
    linarith [h_xor_ge, hq_XZ_eq]
  have hNW_ge : 15 / 16 + realBinaryEntropyBits (1 / 32) ≤ nairExtensionBound μ := by
    have hHZ : entropyRVBits μ sourceZ = realBinaryEntropyBits (1 / 16) := by
      rw [entropyRVBits_bool, hExt.2.1]
    rw [nairExtensionBound_def, hspec.2.1, hspec.2.2.1, hHZ]
    linarith [le_max_right (nairExtensionTermU μ) (nairExtensionTermV μ)]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog31 : Real.log (31 / 32 : ℝ) ≤ -1 / 32 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 31 / 32 by norm_num)]
  have hbin32 : 23 / 128 < realBinaryEntropyBits (1 / 32) := by
    rw [realBinaryEntropyBits_def, realBinaryEntropy_def]
    simp only [Real.negMulLog]
    have hlog32 : Real.log (1 / 32 : ℝ) = -5 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      push_cast; ring
    rw [show (1 : ℝ) - 1 / 32 = 31 / 32 by norm_num, hlog32]
    have hnum : (31 / 1024 : ℝ) ≤ -(31 / 32 * Real.log (31 / 32)) := by nlinarith
    have hdiv : (31 / 1024 : ℝ) ≤ -(31 / 32 * Real.log (31 / 32)) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 (by nlinarith)
    have hsplit : (-(1 / 32) * (-5 * Real.log 2) + -(31 / 32) * Real.log (31 / 32)) /
        Real.log 2 = 5 / 32 + -(31 / 32 * Real.log (31 / 32)) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    linarith
  linarith

end MainResult

end Papers.arxiv_2102_00697

end
