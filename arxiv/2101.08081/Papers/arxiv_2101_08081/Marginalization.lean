module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Trifonov, "Recursive Trellis
   Processing of Large Polarization Kernels", arXiv:2101.08081 (v2),
   https://arxiv.org/abs/2101.08081. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08081.Defs

/-!
# Synthetic Channel Marginalization and Correlation LLR Reduction

This module formalizes the recursive kernel marginalization equations and single-kernel LLR
reduction of Section II-A of Peter Trifonov,
*Recursive Trellis Processing of Large Polarization Kernels* (`arXiv:2101.08081v2`):
exact synthetic channel probabilities $\mathcal{W}_m^{(i)}$, successive cancellation decoding,
recursive exact kernel marginalization (Equation (1)), recursive max-log kernel marginalization
(Equation (2), `\label{mKernProcMax}`), and the correlation-form LLR reduction (Equation (3),
`\label{mLLREW}`).

## Main declarations

- `Papers.«arxiv-2101.08081».syntheticChannelProb`,
  `Papers.«arxiv-2101.08081».maxLogChannelProb`, `Papers.«arxiv-2101.08081».scDecision`,
  `Papers.«arxiv-2101.08081».maxLogLLR`:
  exact probabilities $\mathcal{W}_m^{(i)}$, max-log probabilities $W_m^{(i)}$, SC decision rule
  $\hat{u}_i$, and multi-stage LLRs $S_m^{(i)}$.
- `Papers.«arxiv-2101.08081».syntheticChannelProb_succ`:
  Equation (1), exact recursive kernel marginalization for non-singular kernels $K$.
- `Papers.«arxiv-2101.08081».maxLogChannelProb_succ`:
  Equation (2) (`\label{mKernProcMax}`), recursive max-log kernel marginalization.
- `Papers.«arxiv-2101.08081».maxLogKernelLogLikelihood`,
  `Papers.«arxiv-2101.08081».maxKernelCorrelation`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR_eq_max_sum_log_sub`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR_eq_half_max_correlation_sub`:
  Equation (3) (`\label{mLLREW}`).

## Source correspondence

- Section II-A, SC decoding (lines 72–77): `scDecision`, `syntheticChannelProb`
- Section II-A, Equation (1) (lines 79–81): `syntheticChannelProb_succ`
- Section II-A, Equation (2) (`\label{mKernProcMax}`, lines 88–91): `maxLogChannelProb_succ`
- Section II-A, Equation (3) (`\label{mLLREW}`, lines 94–105): `maxLogLLR`,
  `kernelMaxLogLLR_eq_max_sum_log_sub`, `kernelMaxLogLLR_eq_half_max_correlation_sub`

## Formalization notes

Lines 76 and 86 of `rkp.tex` write $K^{\otimes l}$ for $K^{\otimes m}$ and index the $j$-th
product factor with subscript $i$ instead of $j$; see `Papers/arxiv-2101.08081/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset

private lemma zmod2_eq_zero_or_one_marg (b : ZMod 2) : b = 0 ∨ b = 1 := by
  decide +revert

/-- Exact synthetic channel probability (Section II-A, line 76):
$\mathcal{W}_m^{(i)}(u_0^i \mid r_0^{n-1}) =
  \sum_{u_{i+1}^{n-1}} \prod_{j=0}^{n-1} W_0^{(0)}((u_0^{n-1} K^{\otimes m})_j \mid r_j)$. -/
def syntheticChannelProb {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPref : Fin (i + 1) → ZMod 2) : ℝ :=
  ∑ uFut : Fin (l ^ m - (i + 1)) → ZMod 2,
    ∏ j : Fin (l ^ m), W₀ j ((assemblePrefix uPref uFut ᵥ* kroneckerPower K m) j)

/-- Unfolding lemma for `syntheticChannelProb`. -/
theorem syntheticChannelProb_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPref : Fin (i + 1) → ZMod 2) :
    syntheticChannelProb K m i W₀ uPref =
      ∑ uFut : Fin (l ^ m - (i + 1)) → ZMod 2,
        ∏ j : Fin (l ^ m), W₀ j ((assemblePrefix uPref uFut ᵥ* kroneckerPower K m) j) := by rfl

/-- Max-log approximated synthetic channel probability (Section II-A, line 86):
$W_m^{(i)}(u_0^i \mid r_0^{n-1}) =
  \max_{u_{i+1}^{n-1}} \prod_{j=0}^{n-1} W_0^{(0)}((u_0^{n-1} K^{\otimes m})_j \mid r_j)$. -/
def maxLogChannelProb {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPref : Fin (i + 1) → ZMod 2) : ℝ :=
  univMax fun uFut : Fin (l ^ m - (i + 1)) → ZMod 2 ↦
    ∏ j : Fin (l ^ m), W₀ j ((assemblePrefix uPref uFut ᵥ* kroneckerPower K m) j)

/-- Unfolding lemma for `maxLogChannelProb`. -/
theorem maxLogChannelProb_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPref : Fin (i + 1) → ZMod 2) :
    maxLogChannelProb K m i W₀ uPref =
      univMax fun uFut : Fin (l ^ m - (i + 1)) → ZMod 2 ↦
        ∏ j : Fin (l ^ m), W₀ j ((assemblePrefix uPref uFut ᵥ* kroneckerPower K m) j) := by rfl

/-- Successive cancellation (SC) decision rule at coordinate $i$ (Section II-A, lines 72–73):
returns $0$ if $i \in \mathcal{F}$, and otherwise returns $0$ if
$\mathcal{W}_m^{(i)}(\hat{u}_0^{i-1} \bullet 0 \mid r_0^{n-1}) \ge
 \mathcal{W}_m^{(i)}(\hat{u}_0^{i-1} \bullet 1 \mid r_0^{n-1})$ and $1$ otherwise. -/
def scDecision {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (hi : i < l ^ m) (F : Set (Fin (l ^ m)))
    (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPrev : Fin i → ZMod 2) : ZMod 2 :=
  @ite _ ((⟨i, hi⟩ : Fin (l ^ m)) ∈ F) (Classical.propDecidable _) 0
    (if syntheticChannelProb K m i W₀ (Fin.snoc uPrev 1) ≤
        syntheticChannelProb K m i W₀ (Fin.snoc uPrev 0) then 0 else 1)

/-- For any non-frozen coordinate $i \notin \mathcal{F}$, `scDecision` maximizes
$\mathcal{W}_m^{(i)}(\hat{u}_0^{i-1} \bullet u_i \mid r_0^{n-1})$ over $u_i \in \mathbb{F}_2$. -/
theorem scDecision_maximizes {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (hi : i < l ^ m) {F : Set (Fin (l ^ m))}
    (hF : (⟨i, hi⟩ : Fin (l ^ m)) ∉ F)
    (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPrev : Fin i → ZMod 2) (b : ZMod 2) :
    syntheticChannelProb K m i W₀ (Fin.snoc uPrev b) ≤
      syntheticChannelProb K m i W₀ (Fin.snoc uPrev (scDecision K m i hi F W₀ uPrev)) := by
  classical
  simp only [scDecision, hF, ↓reduceIte]
  split_ifs with h
  · rcases zmod2_eq_zero_or_one_marg b with rfl | rfl
    · exact le_rfl
    · exact h
  · rcases zmod2_eq_zero_or_one_marg b with rfl | rfl
    · linarith
    · exact le_rfl

/-- Multi-stage max-log LLR (Section II-A, lines 94–95):
$S_m^{(i)}(u_0^{i-1}, r_0^{n-1}) =
  \ln \frac{W_m^{(i)}(u_0^{i-1} \bullet 0 \mid r_0^{n-1})}
           {W_m^{(i)}(u_0^{i-1} \bullet 1 \mid r_0^{n-1})}$. -/
def maxLogLLR {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPrev : Fin i → ZMod 2) : ℝ :=
  Real.log (maxLogChannelProb K m i W₀ (Fin.snoc uPrev 0) /
    maxLogChannelProb K m i W₀ (Fin.snoc uPrev 1))

/-- Unfolding lemma for `maxLogLLR`. -/
theorem maxLogLLR_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m i : ℕ) (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (uPrev : Fin i → ZMod 2) :
    maxLogLLR K m i W₀ uPrev =
      Real.log (maxLogChannelProb K m i W₀ (Fin.snoc uPrev 0) /
        maxLogChannelProb K m i W₀ (Fin.snoc uPrev 1)) := by rfl

/-- Coordinate product equivalence $\mathrm{Fin}\ (l^m) \times \mathrm{Fin}\ l \simeq
\mathrm{Fin}\ (l^{m+1})$ matching `finProdFinEquiv`. -/
def stageProdEquiv (l m : ℕ) : Fin (l ^ m) × Fin l ≃ Fin (l ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ l m).symm)

theorem stageProdEquiv_val {l m : ℕ} (p : Fin (l ^ m)) (q : Fin l) :
    (stageProdEquiv l m (p, q)).val = l * p.val + q.val := by
  simp only [stageProdEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv, Equiv.coe_fn_mk]
  omega

/-- The $j$-th strided sub-channel received likelihood vector $r_{0,j}^{n-1} =
(r_j, r_{j+l}, \dots, r_{j+n-l})$ for $j \in [l]$ and $n = l^{m+1}$ (Section II-A, line 82). -/
def subchannelLikelihood {l m : ℕ}
    (W₀ : Fin (l ^ (m + 1)) → ZMod 2 → ℝ) (j : Fin l) (t : Fin (l ^ m)) (b : ZMod 2) : ℝ :=
  W₀ (stageProdEquiv l m (t, j)) b

/-- The $t$-th length-$l$ input block $u_{lt}^{l(t+1)-1}$ for $t \in [i + 1]$ formed from the
known prefix $u_0^{li+s}$ and the remaining bits $u_{li+s+1}^{l(i+1)-1}$ in block $i$. -/
def stageInputBlock {l i s : ℕ} (hs : s < l)
    (uPref : Fin (l * i + s + 1) → ZMod 2)
    (uRem : Fin (l - (s + 1)) → ZMod 2)
    (t : Fin (i + 1)) (r : Fin l) : ZMod 2 :=
  if hlt : t.val < i then
    uPref ⟨l * t.val + r.val, by
      have h1 : l * (t.val + 1) ≤ l * i := Nat.mul_le_mul_left l hlt
      have h2 : l * (t.val + 1) = l * t.val + l := by ring
      have := r.isLt
      omega⟩
  else if hr : r.val < s + 1 then
    uPref ⟨l * i + r.val, by omega⟩
  else
    uRem ⟨r.val - (s + 1), by omega⟩

/-- The transformed prefix vector $((u_{lt}^{l(t+1)-1} K)_j)_{t \in [i+1]}$ fed into the $j$-th
sub-decoder at stage $m$ in Equations (1) and (2) (`\label{mKernProcMax}`). -/
def stageTransformedPrefix {l i s : ℕ} (hs : s < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (uPref : Fin (l * i + s + 1) → ZMod 2)
    (uRem : Fin (l - (s + 1)) → ZMod 2)
    (j : Fin l) (t : Fin (i + 1)) : ZMod 2 :=
  (stageInputBlock hs uPref uRem t ᵥ* K) j

private def splitFutureEquiv (l m i s : ℕ) (hi : i < l ^ m) (hs : s < l) :
    (Fin (l ^ (m + 1) - (l * i + s + 1)) → ZMod 2) ≃
      (Fin (l - (s + 1)) → ZMod 2) × (Fin (l ^ m - (i + 1)) → Fin l → ZMod 2) where
  toFun uFut :=
    (fun r ↦ uFut ⟨r.val, by
        have h1 : l * (i + 1) ≤ l * l ^ m := Nat.mul_le_mul_left l hi
        have h2 : l ^ (m + 1) = l * l ^ m := by rw [pow_succ']
        have h3 : l * (i + 1) = l * i + l := by ring
        have := r.isLt
        omega⟩,
     fun t r ↦ uFut ⟨(l - (s + 1)) + (l * t.val + r.val), by
        have ht : i + 1 + t.val < l ^ m := by omega
        have hle : l * (i + 1 + t.val + 1) ≤ l * l ^ m := Nat.mul_le_mul_left l ht
        have h2 : l ^ (m + 1) = l * l ^ m := by rw [pow_succ']
        have h3 : l * (i + 1 + t.val + 1) = l * i + l + l * t.val + l := by ring
        have := r.isLt
        omega⟩)
  invFun p k :=
    if hlt : k.val < l - (s + 1) then
      p.1 ⟨k.val, hlt⟩
    else
      have hlpos : 0 < l := by omega
      let q := (k.val - (l - (s + 1))) / l
      let r := (k.val - (l - (s + 1))) % l
      p.2
        ⟨q, by
          have h2 : l ^ (m + 1) = l * l ^ m := by rw [pow_succ']
          have h3 : l * (i + 1) = l * i + l := by ring
          have hrem : k.val - (l - (s + 1)) < l * (l ^ m - (i + 1)) := by
            have := k.isLt
            rw [Nat.mul_sub_left_distrib]
            omega
          exact (Nat.div_lt_iff_lt_mul hlpos).mpr (by simpa [mul_comm] using hrem)⟩
        ⟨r, Nat.mod_lt _ hlpos⟩
  left_inv uFut := by
    ext k
    dsimp only
    by_cases hlt : k.val < l - (s + 1)
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      have hdm := Nat.div_add_mod (k.val - (l - (s + 1))) l
      omega
  right_inv p := by
    rcases p with ⟨uRem, uTail⟩
    apply Prod.ext
    · ext r
      simp [r.isLt]
    · ext t r
      have hnotlt : ¬ ((l - (s + 1)) + (l * t.val + r.val) < l - (s + 1)) := by omega
      dsimp only
      simp only [hnotlt, ↓reduceDIte]
      have hlpos : 0 < l := by omega
      have hdiv : (l * t.val + r.val) / l = t.val := by
        rw [Nat.mul_add_div hlpos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (l * t.val + r.val) % l = r.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hsub : (l - (s + 1)) + (l * t.val + r.val) - (l - (s + 1)) = l * t.val + r.val := by
        omega
      congr 1
      · ext; dsimp only; rw [hsub, hdiv]
      · ext; dsimp only; rw [hsub, hmod]

private def vecMulEquivOfIsUnit {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsUnit K) : (Fin l → ZMod 2) ≃ (Fin l → ZMod 2) :=
  { toFun := fun x ↦ x ᵥ* K
    invFun := fun y ↦ y ᵥ* (↑hK.unit⁻¹ : Matrix (Fin l) (Fin l) (ZMod 2))
    left_inv := fun x ↦ by
      dsimp only
      have hmul : K * (↑hK.unit⁻¹ : Matrix (Fin l) (Fin l) (ZMod 2)) = 1 := by
        simpa [hK.unit_spec] using hK.unit.mul_inv
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
    right_inv := fun y ↦ by
      dsimp only
      have hmul : (↑hK.unit⁻¹ : Matrix (Fin l) (Fin l) (ZMod 2)) * K = 1 := by
        simpa [hK.unit_spec] using hK.unit.inv_mul
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] }

private def stageTransformEquiv {l m i s : ℕ} (hi : i < l ^ m) (hs : s < l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) :
    (Fin (l ^ (m + 1) - (l * i + s + 1)) → ZMod 2) ≃
      (Fin (l - (s + 1)) → ZMod 2) × (Fin l → Fin (l ^ m - (i + 1)) → ZMod 2) :=
  (splitFutureEquiv l m i s hi hs).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.piCongrRight fun _ ↦ vecMulEquivOfIsUnit hK).trans (Equiv.piComm _)))

private lemma stage_codeword_eq {l m i s : ℕ} (hi : i < l ^ m) (hs : s < l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (uPref : Fin (l * i + s + 1) → ZMod 2)
    (uFut : Fin (l ^ (m + 1) - (l * i + s + 1)) → ZMod 2)
    (t' : Fin (l ^ m)) (j : Fin l) :
    (assemblePrefix uPref uFut ᵥ* kroneckerPower K (m + 1)) (stageProdEquiv l m (t', j)) =
      (assemblePrefix
          (stageTransformedPrefix hs K uPref (stageTransformEquiv hi hs hK uFut).1 j)
          ((stageTransformEquiv hi hs hK uFut).2 j) ᵥ*
        kroneckerPower K m) t' := by
  let uRem := (stageTransformEquiv hi hs hK uFut).1
  let vTail := (stageTransformEquiv hi hs hK uFut).2
  change (assemblePrefix uPref uFut ᵥ* kroneckerPower K (m + 1)) (stageProdEquiv l m (t', j)) =
    (assemblePrefix (stageTransformedPrefix hs K uPref uRem j) (vTail j) ᵥ*
      kroneckerPower K m) t'
  rw [Matrix.vecMul, dotProduct, ← (stageProdEquiv l m).sum_comp, Fintype.sum_prod_type]
  rw [Matrix.vecMul, dotProduct]
  refine Fintype.sum_congr _ _ fun t ↦ ?_
  have hkr : ∀ r : Fin l,
      kroneckerPower K (m + 1) (stageProdEquiv l m (t, r)) (stageProdEquiv l m (t', j)) =
        Matrix.kroneckerPowerMat K m t t' * K r j := fun r ↦ by
    change Matrix.kronMat (Matrix.kroneckerPowerMat K m) K
        (finProdFinEquiv (t, r)) (finProdFinEquiv (t', j)) = _
    exact Matrix.kronMat_apply_finProdFinEquiv _ _ t r t' j
  simp_rw [hkr]
  have hmul :
      ∑ r : Fin l, assemblePrefix uPref uFut (stageProdEquiv l m (t, r)) *
          (Matrix.kroneckerPowerMat K m t t' * K r j) =
        (∑ r : Fin l, assemblePrefix uPref uFut (stageProdEquiv l m (t, r)) * K r j) *
          Matrix.kroneckerPowerMat K m t t' := by
    rw [Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    ring
  rw [hmul]
  congr 1
  by_cases hlt : t.val < i + 1
  · rw [assemblePrefix_lt _ _ _ hlt, stageTransformedPrefix, Matrix.vecMul, dotProduct]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    congr 1
    by_cases hti : t.val < i
    · have hval : (stageProdEquiv l m (t, r)).val < l * i + s + 1 := by
        rw [stageProdEquiv_val]
        have h1 : l * (t.val + 1) ≤ l * i := Nat.mul_le_mul_left l hti
        have h2 : l * (t.val + 1) = l * t.val + l := by ring
        have := r.isLt
        omega
      rw [assemblePrefix_lt _ _ _ hval, stageInputBlock]
      simp only [hti, ↓reduceDIte]
      congr 1
      ext
      exact stageProdEquiv_val t r
    · have hteq : t.val = i := by omega
      by_cases hr : r.val < s + 1
      · have hval : (stageProdEquiv l m (t, r)).val < l * i + s + 1 := by
          rw [stageProdEquiv_val, hteq]
          omega
        rw [assemblePrefix_lt _ _ _ hval, stageInputBlock]
        simp only [hti, hr, ↓reduceDIte]
        congr 1
        ext
        rw [stageProdEquiv_val]
        dsimp only
        rw [hteq]
      · have hval : l * i + s + 1 ≤ (stageProdEquiv l m (t, r)).val := by
          rw [stageProdEquiv_val, hteq]
          omega
        rw [assemblePrefix_ge _ _ _ hval, stageInputBlock]
        simp only [hti, hr, ↓reduceDIte]
        change uFut _ = uFut _
        congr 1
        ext
        dsimp only
        rw [stageProdEquiv_val]
        have hli : l * t.val = l * i := by rw [hteq]
        omega
  · have hge : i + 1 ≤ t.val := by omega
    rw [assemblePrefix_ge _ _ _ hge]
    change (∑ r : Fin l, assemblePrefix uPref uFut (stageProdEquiv l m (t, r)) * K r j) =
      ((splitFutureEquiv l m i s hi hs uFut).2 ⟨t.val - (i + 1), by omega⟩ ᵥ* K) j
    rw [Matrix.vecMul, dotProduct]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    congr 1
    have hval : l * i + s + 1 ≤ (stageProdEquiv l m (t, r)).val := by
      rw [stageProdEquiv_val]
      have h1 : l * (i + 1) ≤ l * t.val := Nat.mul_le_mul_left l hge
      have h2 : l * (i + 1) = l * i + l := by ring
      omega
    rw [assemblePrefix_ge _ _ _ hval]
    change uFut _ = uFut _
    congr 1
    ext
    dsimp only [splitFutureEquiv]
    rw [stageProdEquiv_val]
    have hmul' : l * (i + 1) + l * (t.val - (i + 1)) = l * t.val := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hge]
    have h2 : l * (i + 1) = l * i + l := by ring
    omega

/-- **Equation (1) (Section II-A, lines 79–81)**: Exact recursive kernel marginalization for
any non-singular $l \times l$ polarization kernel $K$:
$$\mathcal{W}_{m+1}^{(li+s)}(u_0^{li+s} \mid r_0^{n-1}) =
  \sum_{u_{li+s+1}^{l(i+1)-1}} \prod_{j=0}^{l-1}
    \mathcal{W}_m^{(i)}\bigl(((u_{lt}^{l(t+1)-1} K)_j)_{t \in [i+1]} \mid r_{0,j}^{n-1}\bigr).$$ -/
theorem syntheticChannelProb_succ {l m i s : ℕ} (hi : i < l ^ m) (hs : s < l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (W₀ : Fin (l ^ (m + 1)) → ZMod 2 → ℝ)
    (uPref : Fin (l * i + s + 1) → ZMod 2) :
    syntheticChannelProb K (m + 1) (l * i + s) W₀ uPref =
      ∑ uRem : Fin (l - (s + 1)) → ZMod 2,
        ∏ j : Fin l,
          syntheticChannelProb K m i (subchannelLikelihood W₀ j)
            (stageTransformedPrefix hs K uPref uRem j) := by
  let e := stageTransformEquiv (m := m) hi hs hK
  rw [syntheticChannelProb_def]
  have hrew :
      ∀ uFut : Fin (l ^ (m + 1) - (l * i + s + 1)) → ZMod 2,
        (∏ k : Fin (l ^ (m + 1)),
            W₀ k ((assemblePrefix uPref uFut ᵥ* kroneckerPower K (m + 1)) k)) =
          ∏ j : Fin l, ∏ t' : Fin (l ^ m),
            subchannelLikelihood W₀ j t'
              ((assemblePrefix (stageTransformedPrefix hs K uPref (e uFut).1 j) ((e uFut).2 j) ᵥ*
                kroneckerPower K m) t') := by
    intro uFut
    rw [← (stageProdEquiv l m).prod_comp, Fintype.prod_prod_type, Finset.prod_comm]
    refine Fintype.prod_congr _ _ fun j ↦ Fintype.prod_congr _ _ fun t' ↦ ?_
    rw [stage_codeword_eq hi hs hK uPref uFut t' j, subchannelLikelihood]
  simp_rw [hrew]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun uRem ↦ ?_
  simp only [Equiv.apply_symm_apply]
  simp_rw [syntheticChannelProb_def]
  rw [Fintype.prod_sum]

/-- **Equation (2) (`\label{mKernProcMax}`, Section II-A, lines 88–91)**: Recursive max-log kernel
marginalization for any non-singular $l \times l$ polarization kernel $K$ and nonnegative channel
likelihoods $W_0^{(0)} \ge 0$:
$$W_{m+1}^{(li+s)}(u_0^{li+s} \mid r_0^{n-1}) =
  \max_{u_{li+s+1}^{l(i+1)-1}} \prod_{j=0}^{l-1}
    W_m^{(i)}\bigl(((u_{lt}^{l(t+1)-1} K)_j)_{t \in [i+1]} \mid r_{0,j}^{n-1}\bigr).$$ -/
theorem maxLogChannelProb_succ {l m i s : ℕ} (hi : i < l ^ m) (hs : s < l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (W₀ : Fin (l ^ (m + 1)) → ZMod 2 → ℝ) (hW₀ : ∀ k b, 0 ≤ W₀ k b)
    (uPref : Fin (l * i + s + 1) → ZMod 2) :
    maxLogChannelProb K (m + 1) (l * i + s) W₀ uPref =
      univMax fun uRem : Fin (l - (s + 1)) → ZMod 2 ↦
        ∏ j : Fin l,
          maxLogChannelProb K m i (subchannelLikelihood W₀ j)
            (stageTransformedPrefix hs K uPref uRem j) := by
  let e := stageTransformEquiv (m := m) hi hs hK
  rw [maxLogChannelProb_def]
  have hrew :
      ∀ uFut : Fin (l ^ (m + 1) - (l * i + s + 1)) → ZMod 2,
        (∏ k : Fin (l ^ (m + 1)),
            W₀ k ((assemblePrefix uPref uFut ᵥ* kroneckerPower K (m + 1)) k)) =
          ∏ j : Fin l, ∏ t' : Fin (l ^ m),
            subchannelLikelihood W₀ j t'
              ((assemblePrefix (stageTransformedPrefix hs K uPref (e uFut).1 j) ((e uFut).2 j) ᵥ*
                kroneckerPower K m) t') := by
    intro uFut
    rw [← (stageProdEquiv l m).prod_comp, Fintype.prod_prod_type, Finset.prod_comm]
    refine Fintype.prod_congr _ _ fun j ↦ Fintype.prod_congr _ _ fun t' ↦ ?_
    rw [stage_codeword_eq hi hs hK uPref uFut t' j, subchannelLikelihood]
  rw [univMax_congr hrew]
  have hreidx := univMax_equiv e.symm
    (fun uFut ↦ ∏ j : Fin l, ∏ t' : Fin (l ^ m),
      subchannelLikelihood W₀ j t'
        ((assemblePrefix (stageTransformedPrefix hs K uPref (e uFut).1 j) ((e uFut).2 j) ᵥ*
          kroneckerPower K m) t'))
  rw [← hreidx]
  simp only [Equiv.apply_symm_apply]
  have hsplit := univMax_prod (F := fun (uRem : Fin (l - (s + 1)) → ZMod 2)
      (vTail : Fin l → Fin (l ^ m - (i + 1)) → ZMod 2) ↦
    ∏ j : Fin l, ∏ t' : Fin (l ^ m),
      subchannelLikelihood W₀ j t'
        ((assemblePrefix (stageTransformedPrefix hs K uPref uRem j) (vTail j) ᵥ*
          kroneckerPower K m) t'))
  rw [hsplit]
  refine univMax_congr fun uRem ↦ ?_
  have hprod := univMax_prod_nonneg
    (g := fun (j : Fin l) (v : Fin (l ^ m - (i + 1)) → ZMod 2) ↦
      ∏ t' : Fin (l ^ m),
        subchannelLikelihood W₀ j t'
          ((assemblePrefix (stageTransformedPrefix hs K uPref uRem j) v ᵥ*
            kroneckerPower K m) t'))
    (fun j v ↦ Finset.prod_nonneg fun t' _ ↦ hW₀ (stageProdEquiv l m (t', j)) _)
  rw [hprod]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  rw [maxLogChannelProb_def]

/-! ### Single-kernel ($m = 1$) max-log LLR and Equation (3) (`\label{mLLREW}`) -/

/-- The max-log single-kernel log-likelihood at phase $i < l$ for prior decisions $u_0^{i-1}$
and candidate bit $b \in \mathbb{F}_2$. -/
def maxLogKernelLogLikelihood {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) : ℝ :=
  univMax fun uFut : Fin (l - (i + 1)) → ZMod 2 ↦
    ∑ j : Fin l, Real.log (W₀ j ((assembleInput uPrev b uFut ᵥ* K) j))

/-- The maximum correlation over future symbols $u_{i+1}^{l-1} \in \mathbb{F}_2^{l-i-1}$ at phase
$i < l$ for prior decisions $u_0^{i-1}$ and candidate symbol $b \in \mathbb{F}_2$. -/
def maxKernelCorrelation {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin l → ℝ)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) : ℝ :=
  univMax fun uFut : Fin (l - (i + 1)) → ZMod 2 ↦
    correlation (assembleInput uPrev b uFut ᵥ* K) s

/-- Unfolding lemma for `maxKernelCorrelation`. -/
theorem maxKernelCorrelation_def {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin l → ℝ)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) :
    maxKernelCorrelation K s uPrev b =
      univMax fun uFut : Fin (l - (i + 1)) → ZMod 2 ↦
        correlation (assembleInput uPrev b uFut ᵥ* K) s := by rfl

/-- The single-kernel ($m = 1$) max-log LLR $S_1^{(i)}(u_0^{i-1}, r_0^{l-1})$ defined directly via
$S_1^{(i)} = \ln \frac{W_1^{(i)}(u_0^{i-1} \bullet 0 \mid r)}
{W_1^{(i)}(u_0^{i-1} \bullet 1 \mid r)}$ (Section II-A, lines 94–96). -/
def kernelMaxLogLLR {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (uPrev : Fin i → ZMod 2) : ℝ :=
  maxLogLLR K 1 i (fun j ↦ W₀ (finCongr (pow_one l) j)) uPrev

private lemma kroneckerPower_one_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (a b : Fin (l ^ 1)) :
    kroneckerPower K 1 a b = K (finCongr (pow_one l) a) (finCongr (pow_one l) b) := by
  let z0 : Fin (l ^ 0) := ⟨0, by simp⟩
  have ha : a = stageProdEquiv l 0 (z0, finCongr (pow_one l) a) := by
    ext; rw [stageProdEquiv_val]; simp [z0]
  have hb : b = stageProdEquiv l 0 (z0, finCongr (pow_one l) b) := by
    ext; rw [stageProdEquiv_val]; simp [z0]
  conv_lhs => rw [ha, hb]
  change Matrix.kronMat (Matrix.kroneckerPowerMat K 0) K
      (finProdFinEquiv (z0, finCongr (pow_one l) a))
      (finProdFinEquiv (z0, finCongr (pow_one l) b)) = _
  rw [Matrix.kronMat_apply_finProdFinEquiv, Matrix.kroneckerPowerMat_zero]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) z0 z0 = 1 := rfl
  change (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) z0 z0 * _ = _
  rw [h1, one_mul]

private lemma maxLogChannelProb_one_eq {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) :
    maxLogChannelProb K 1 i (fun j ↦ W₀ (finCongr (pow_one l) j)) (Fin.snoc uPrev b) =
      univMax fun uFut : Fin (l - (i + 1)) → ZMod 2 ↦
        ∏ j : Fin l, W₀ j ((assembleInput uPrev b uFut ᵥ* K) j) := by
  rw [maxLogChannelProb_def]
  let eFut : (Fin (l - (i + 1)) → ZMod 2) ≃ (Fin (l ^ 1 - (i + 1)) → ZMod 2) :=
    Equiv.arrowCongr (finCongr (by rw [pow_one])) (Equiv.refl _)
  rw [← univMax_equiv eFut]
  refine univMax_congr fun uFut ↦ ?_
  rw [← (finCongr (pow_one l)).symm.prod_comp]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  have hj : finCongr (pow_one l) ((finCongr (pow_one l)).symm j) = j := by simp
  rw [hj]
  congr 1
  rw [Matrix.vecMul, dotProduct, Matrix.vecMul, dotProduct,
    ← (finCongr (pow_one l)).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [kroneckerPower_one_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    assemblePrefix_snoc]
  congr 1
  rcases lt_trichotomy r.val i with hlt | heq | hgt
  · rw [assembleInput_lt _ _ _ _ (by simpa using hlt), assembleInput_lt _ _ _ _ hlt]
    congr 1
  · rw [assembleInput_eq _ _ _ _ (by simpa using heq), assembleInput_eq _ _ _ _ heq]
  · rw [assembleInput_gt _ _ _ _ (by simpa using hgt), assembleInput_gt _ _ _ _ hgt]
    rfl

private lemma log_maxLogChannelProb_one {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) :
    Real.log (maxLogChannelProb K 1 i (fun j ↦ W₀ (finCongr (pow_one l) j)) (Fin.snoc uPrev b)) =
      maxLogKernelLogLikelihood K W₀ uPrev b := by
  rw [maxLogChannelProb_one_eq, log_univMax]
  · rw [maxLogKernelLogLikelihood]
    refine univMax_congr fun uFut ↦ ?_
    exact Real.log_prod fun j _ ↦ (hW₀ j _).ne'
  · intro uFut
    exact Finset.prod_pos fun j _ ↦ hW₀ j _

/-- **First equality of Equation (3) (`\label{mLLREW}`, lines 98–99)**: For positive channel
likelihoods $W_0 > 0$, $S_1^{(i)}(u_0^{i-1}, r_0^{l-1})$ equals the difference of maximum
log-likelihood sums for $u_i = 0$ and $u_i = 1$. -/
theorem kernelMaxLogLLR_eq_max_sum_log_sub {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    kernelMaxLogLLR K W₀ uPrev =
      maxLogKernelLogLikelihood K W₀ uPrev 0 -
        maxLogKernelLogLikelihood K W₀ uPrev 1 := by
  have hpos : ∀ b : ZMod 2,
      0 < maxLogChannelProb K 1 i (fun j ↦ W₀ (finCongr (pow_one l) j)) (Fin.snoc uPrev b) := by
    intro b
    rw [maxLogChannelProb_one_eq]
    exact lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ hW₀ j _)
      (le_univMax (fun uFut ↦ ∏ j : Fin l, W₀ j ((assembleInput uPrev b uFut ᵥ* K) j)) 0)
  rw [kernelMaxLogLLR, maxLogLLR_def, Real.log_div (hpos 0).ne' (hpos 1).ne',
    log_maxLogChannelProb_one K W₀ hW₀ uPrev 0, log_maxLogChannelProb_one K W₀ hW₀ uPrev 1]

private lemma univMax_add_const_half_mul {α : Type*} [Fintype α] [Nonempty α]
    (C : ℝ) (f : α → ℝ) :
    univMax (fun x : α ↦ C + (1 / 2) * f x) = C + (1 / 2) * univMax f := by
  apply le_antisymm
  · rw [univMax_le_iff]
    intro x
    have hx : f x ≤ univMax f := le_univMax f x
    linarith
  · obtain ⟨x, hx⟩ := exists_eq_univMax f
    rw [← hx]
    exact le_univMax (fun x' : α ↦ C + (1 / 2) * f x') x

/-- Relation between `maxLogKernelLogLikelihood` and `maxKernelCorrelation`: the max log-likelihood
equals the codeword-independent channel baseline plus $\frac{1}{2}$ times the max correlation. -/
theorem maxLogKernelLogLikelihood_eq_baseline_add_half_maxKernelCorrelation
    {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) :
    maxLogKernelLogLikelihood K W₀ uPrev b =
      (∑ j : Fin l, (Real.log (W₀ j 0) + Real.log (W₀ j 1)) / 2) +
        (1 / 2) * maxKernelCorrelation K (fun j ↦ channelLLR (W₀ j)) uPrev b := by
  unfold maxLogKernelLogLikelihood maxKernelCorrelation
  simp_rw [sum_log_channel_eq_baseline_add_half_correlation W₀ hW₀]
  exact univMax_add_const_half_mul
    (∑ j : Fin l, (Real.log (W₀ j 0) + Real.log (W₀ j 1)) / 2)
    (fun uFut ↦ correlation (assembleInput uPrev b uFut ᵥ* K) (fun j ↦ channelLLR (W₀ j)))

/-- **Equation (3) (`\label{mLLREW}`, lines 100–102)**: The single-kernel max-log LLR
$S_1^{(i)}(u_0^{i-1}, r_0^{l-1})$ equals
$\frac{1}{2} \max_{u_{i+1}^{l-1}} Q((u_0^{i-1} \bullet 0 \bullet u_{i+1}^{l-1})K, r_0^{l-1}) -
 \frac{1}{2} \max_{u_{i+1}^{l-1}} Q((u_0^{i-1} \bullet 1 \bullet u_{i+1}^{l-1})K, r_0^{l-1})$. -/
theorem kernelMaxLogLLR_eq_half_max_correlation_sub
    {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    kernelMaxLogLLR K W₀ uPrev =
      (1 / 2) * maxKernelCorrelation K (fun j ↦ channelLLR (W₀ j)) uPrev 0 -
        (1 / 2) * maxKernelCorrelation K (fun j ↦ channelLLR (W₀ j)) uPrev 1 := by
  rw [kernelMaxLogLLR_eq_max_sum_log_sub K W₀ hW₀ uPrev,
    maxLogKernelLogLikelihood_eq_baseline_add_half_maxKernelCorrelation K W₀ hW₀ uPrev 0,
    maxLogKernelLogLikelihood_eq_baseline_add_half_maxKernelCorrelation K W₀ hW₀ uPrev 1]
  ring

end Papers.arxiv_2101_08081

end
