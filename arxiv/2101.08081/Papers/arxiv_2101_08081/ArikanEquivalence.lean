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

public import Papers.arxiv_2101_08081.SpecialTrellises

/-!
# Equivalence with the Min-Sum Successive Cancellation Decoder for Arikan Kernels

This module formalizes the concluding equivalence claim of Section III-B.3 (lines 361–362) of
Peter Trifonov, *Recursive Trellis Processing of Large Polarization Kernels*
(`arXiv:2101.08081v2`): for every $\mu \in \mathbb{N}$, the max-log kernel LLR decoder for both
the pure Arikan Kronecker power $F_2^{\otimes \mu}$ and the bit-reversed Arikan kernel
$K = B_\mu F_2^{\otimes \mu}$ coincides identically with the recursive min-sum successive
cancellation (SC) algorithm built from Special Trellises 1 and 2.

## Main declarations

- `Papers.«arxiv-2101.08081».bitReversalEquiv`,
  `Papers.«arxiv-2101.08081».bitReversalEquiv_involutive`,
  `Papers.«arxiv-2101.08081».bitReversalMatrix`,
  `Papers.«arxiv-2101.08081».isUnit_bitReversalMatrix`,
  `Papers.«arxiv-2101.08081».arikanBitReversedKernel`,
  `Papers.«arxiv-2101.08081».isUnit_arikanBitReversedKernel`,
  `Papers.«arxiv-2101.08081».bitReversalMatrix_mul_kroneckerPower_arikanKernel`:
  recursive bit-reversal permutation $B_\mu$, invertibility, bitwise Kronecker-power product
  formula, and commutation $B_\mu F_2^{\otimes \mu} = F_2^{\otimes \mu} B_\mu$.
- `Papers.«arxiv-2101.08081».minSumSCLLR`,
  `Papers.«arxiv-2101.08081».minSumSCLLR_bitReversed`,
  `Papers.«arxiv-2101.08081».minSumSCLLR_bitReversed_eq_minSumSCLLR_comp_bitReversal`:
  recursive min-sum SC decoder LLRs in strided (even/odd) and butterfly (left/right half) orders.
- `Papers.«arxiv-2101.08081».half_maxKernelCorrelation_sub_arikanKernel_eq_minSumSCLLR`,
  `Papers.«arxiv-2101.08081».maxLogLLR_arikanKernel_eq_minSumSCLLR`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR_kroneckerPower_arikanKernel_eq_minSumSCLLR`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR_arikanBitReversed_eq_minSumSCLLR`:
  exact multi-stage equivalence theorems for all $\mu \in \mathbb{N}$.
- `Papers.«arxiv-2101.08081».arikanKernel_phase0_eq_minSum`,
  `Papers.«arxiv-2101.08081».arikanKernel_phase1_eq_minSum`,
  `Papers.«arxiv-2101.08081».arikanPhase0_extendedCBT_eq_shift_minSum`,
  `Papers.«arxiv-2101.08081».arikanPhase1_extendedCBT_eq_bitSign`:
  single-stage ($\mu = 1$) corollaries and direct connection from the extended-kernel CBT entries
  of `arikanPhase0SplitBasis` / `arikanPhase1SplitBasis` via Equation (6) to Special Trellises 1
  and 2.

## Source correspondence

- Section III-B.3 (lines 361–362): `bitReversalEquiv`, `bitReversalMatrix`,
  `arikanBitReversedKernel`, `bitReversalMatrix_mul_kroneckerPower_arikanKernel`, `minSumSCLLR`,
  `minSumSCLLR_bitReversed`, `maxLogLLR_arikanKernel_eq_minSumSCLLR`,
  `kernelMaxLogLLR_kroneckerPower_arikanKernel_eq_minSumSCLLR`,
  `kernelMaxLogLLR_arikanBitReversed_eq_minSumSCLLR`,
  `arikanKernel_phase0_eq_minSum`, `arikanKernel_phase1_eq_minSum`,
  `arikanPhase0_extendedCBT_eq_shift_minSum`, `arikanPhase1_extendedCBT_eq_bitSign`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)
open InformationTheory (arikanKernel)

private lemma zmod2_cases_aeq (b : ZMod 2) : b = 0 ∨ b = 1 := by
  decide +revert

private lemma zmod2_add_self_aeq (b : ZMod 2) : b + b = 0 := by
  decide +revert

private lemma stageProdEquiv_eq_finProdFinEquiv (l m : ℕ) (p : Fin (l ^ m)) (q : Fin l) :
    stageProdEquiv l m (p, q) = finCongr (pow_succ l m).symm (finProdFinEquiv (p, q)) := by
  apply Fin.ext
  rw [stageProdEquiv_val]
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

private lemma kroneckerPower_succ_stageProdEquiv {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m : ℕ) (p p' : Fin (l ^ m)) (q q' : Fin l) :
    kroneckerPower K (m + 1) (stageProdEquiv l m (p, q)) (stageProdEquiv l m (p', q')) =
      kroneckerPower K m p p' * K q q' := by
  rw [kroneckerPower, kroneckerPower, Matrix.kroneckerPowerMat_succ,
    stageProdEquiv_eq_finProdFinEquiv, stageProdEquiv_eq_finProdFinEquiv]
  exact Matrix.kronMat_apply_finProdFinEquiv (Matrix.kroneckerPowerMat K m) K p q p' q'

/-! ### 1. Bit-reversal permutation $B_\mu$ and commutation with $F_2^{\otimes \mu}$ -/

/-- The bit-reversal permutation on $\mathrm{Fin}(2^\mu)$, defined recursively by mapping
$2p + q$ ($p \in \mathrm{Fin}(2^\mu)$, $q \in \mathrm{Fin}\ 2$) to
$q \cdot 2^\mu + \mathrm{bitRev}_\mu(p)$. -/
def bitReversalEquiv : (μ : ℕ) → Fin (2 ^ μ) ≃ Fin (2 ^ μ)
  | 0 => Equiv.refl (Fin (2 ^ 0))
  | μ + 1 =>
    (stageProdEquiv 2 μ).symm.trans
      ((Equiv.prodComm (Fin (2 ^ μ)) (Fin 2)).trans
        ((Equiv.prodCongr (Equiv.refl (Fin 2)) (bitReversalEquiv μ)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ' 2 μ).symm))))

/-- At $\mu = 0$, the bit-reversal permutation is the identity on $\mathrm{Fin}\ 1$. -/
@[simp]
theorem bitReversalEquiv_zero : bitReversalEquiv 0 = Equiv.refl (Fin (2 ^ 0)) := by rfl

/-- Numeric action of `bitReversalEquiv (μ + 1)` on `stageProdEquiv 2 μ (p, q)` ($= 2p + q$):
it sends $2p + q$ to $q \cdot 2^\mu + \mathrm{bitRev}_\mu(p)$. -/
theorem bitReversalEquiv_succ_stageProdEquiv (μ : ℕ) (p : Fin (2 ^ μ)) (q : Fin 2) :
    (bitReversalEquiv (μ + 1) (stageProdEquiv 2 μ (p, q))).val =
      q.val * 2 ^ μ + (bitReversalEquiv μ p).val := by
  simp [bitReversalEquiv, finProdFinEquiv]
  ring

/-- Bitwise formula for `bitReversalEquiv`: for $b < \mu$, bit $b$ of $\mathrm{bitRev}_\mu(x)$
equals bit $\mu - 1 - b$ of $x$. -/
theorem bitReversalEquiv_div_two_pow_mod_two (μ : ℕ) (x : Fin (2 ^ μ)) {b : ℕ} (hb : b < μ) :
    ((bitReversalEquiv μ x).val / 2 ^ b) % 2 = (x.val / 2 ^ (μ - 1 - b)) % 2 := by
  induction μ generalizing b with
  | zero => omega
  | succ μ ih =>
    obtain ⟨⟨p, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective x
    rw [bitReversalEquiv_succ_stageProdEquiv, stageProdEquiv_val]
    by_cases hbm : b = μ
    · rw [hbm]
      have hr : (bitReversalEquiv μ p).val / 2 ^ μ = 0 :=
        Nat.div_eq_of_lt (bitReversalEquiv μ p).isLt
      have hpos : 0 < 2 ^ μ := Nat.two_pow_pos μ
      have hdiv : (q.val * 2 ^ μ + (bitReversalEquiv μ p).val) / 2 ^ μ = q.val := by
        rw [mul_comm q.val (2 ^ μ), Nat.mul_add_div hpos, hr, add_zero]
      have hsub : μ + 1 - 1 - μ = 0 := by omega
      rw [hdiv, hsub, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    · have hb' : b < μ := by omega
      have hposb : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmul_eq : q.val * 2 ^ μ = 2 ^ b * (q.val * 2 ^ (μ - b)) := by
        calc q.val * 2 ^ μ = q.val * (2 ^ (μ - b) * 2 ^ b) := by
              rw [← pow_add, Nat.sub_add_cancel hb'.le]
          _ = 2 ^ b * (q.val * 2 ^ (μ - b)) := by ring
      have hdivL : (q.val * 2 ^ μ + (bitReversalEquiv μ p).val) / 2 ^ b =
          q.val * 2 ^ (μ - b) + (bitReversalEquiv μ p).val / 2 ^ b := by
        rw [hmul_eq, Nat.mul_add_div hposb]
      have heven : 2 ∣ 2 ^ (μ - b) := by
        have h1 : 1 ≤ μ - b := by omega
        rw [← Nat.sub_add_cancel h1, pow_succ]
        exact dvd_mul_left 2 _
      have hmodL : (q.val * 2 ^ (μ - b) + (bitReversalEquiv μ p).val / 2 ^ b) % 2 =
          ((bitReversalEquiv μ p).val / 2 ^ b) % 2 := by
        rcases heven with ⟨t, ht⟩
        rw [ht, ← mul_assoc, mul_comm q.val 2, mul_assoc, Nat.mul_add_mod]
      have hsub : μ + 1 - 1 - b = (μ - 1 - b) + 1 := by omega
      have hdivR : (2 * p.val + q.val) / 2 ^ ((μ - 1 - b) + 1) = p.val / 2 ^ (μ - 1 - b) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hq : (2 * p.val + q.val) / 2 = p.val := by
          rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt q.isLt, add_zero]
        rw [hq]
      rw [hdivL, hmodL, ih p hb', hsub, hdivR]

/-- The bit-reversal permutation `bitReversalEquiv μ` is an involution. -/
@[simp]
theorem bitReversalEquiv_involutive (μ : ℕ) (x : Fin (2 ^ μ)) :
    bitReversalEquiv μ (bitReversalEquiv μ x) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < μ
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      bitReversalEquiv_div_two_pow_mod_two μ _ hb,
      bitReversalEquiv_div_two_pow_mod_two μ x (by omega : μ - 1 - b < μ)]
    have hidx : μ - 1 - (μ - 1 - b) = b := by omega
    rw [hidx]
  · have hle : 2 ^ μ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bitReversalEquiv μ _).isLt.trans_le hle),
      Nat.testBit_lt_two_pow (x.isLt.trans_le hle)]

/-- The $2^\mu \times 2^\mu$ bit-reversal permutation matrix $B_\mu$ over $\mathbb{F}_2$. -/
def bitReversalMatrix (μ : ℕ) : Matrix (Fin (2 ^ μ)) (Fin (2 ^ μ)) (ZMod 2) :=
  Matrix.of fun i j ↦ if bitReversalEquiv μ i = j then 1 else 0

/-- Entry evaluation of `bitReversalMatrix`. -/
@[simp]
theorem bitReversalMatrix_apply (μ : ℕ) (i j : Fin (2 ^ μ)) :
    bitReversalMatrix μ i j = if bitReversalEquiv μ i = j then 1 else 0 := by rfl

/-- Left multiplication by `bitReversalMatrix μ` permutes rows by `bitReversalEquiv μ`. -/
theorem bitReversalMatrix_mul_apply {α : Type*} (μ : ℕ)
    (A : Matrix (Fin (2 ^ μ)) α (ZMod 2)) (i : Fin (2 ^ μ)) (j : α) :
    (bitReversalMatrix μ * A) i j = A (bitReversalEquiv μ i) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (bitReversalEquiv μ i)]
  · simp
  · intro k hk
    simp [Ne.symm hk]

/-- Right multiplication by `bitReversalMatrix μ` permutes columns by `bitReversalEquiv μ`. -/
theorem mul_bitReversalMatrix_apply {α : Type*} (μ : ℕ)
    (A : Matrix α (Fin (2 ^ μ)) (ZMod 2)) (i : α) (j : Fin (2 ^ μ)) :
    (A * bitReversalMatrix μ) i j = A i (bitReversalEquiv μ j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (bitReversalEquiv μ j)]
  · simp
  · intro k hk
    have hne : bitReversalEquiv μ k ≠ j := by
      intro heq
      apply hk
      rw [← heq, bitReversalEquiv_involutive]
    simp [hne]

/-- The bit-reversal matrix $B_\mu$ is an involution: $B_\mu^2 = I_{2^\mu}$. -/
@[simp]
theorem bitReversalMatrix_mul_self (μ : ℕ) :
    bitReversalMatrix μ * bitReversalMatrix μ = 1 := by
  ext i j
  rw [bitReversalMatrix_mul_apply, bitReversalMatrix_apply, bitReversalEquiv_involutive,
    Matrix.one_apply]

/-- The bit-reversal permutation matrix $B_\mu$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_bitReversalMatrix (μ : ℕ) : IsUnit (bitReversalMatrix μ) :=
  ⟨⟨bitReversalMatrix μ, bitReversalMatrix μ,
    bitReversalMatrix_mul_self μ, bitReversalMatrix_mul_self μ⟩, rfl⟩

/-- The bit-reversed Arikan polarization kernel $K = B_\mu F_2^{\otimes \mu}$ (Section III-B.3,
line 362). -/
def arikanBitReversedKernel (μ : ℕ) : Matrix (Fin (2 ^ μ)) (Fin (2 ^ μ)) (ZMod 2) :=
  bitReversalMatrix μ * kroneckerPower arikanKernel μ

/-- Unfolding lemma for `arikanBitReversedKernel`. -/
theorem arikanBitReversedKernel_def (μ : ℕ) :
    arikanBitReversedKernel μ = bitReversalMatrix μ * kroneckerPower arikanKernel μ := by rfl

/-- The bit-reversed Arikan kernel $B_\mu F_2^{\otimes \mu}$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_arikanBitReversedKernel (μ : ℕ) : IsUnit (arikanBitReversedKernel μ) :=
  (isUnit_bitReversalMatrix μ).mul (isUnit_kroneckerPower isUnit_arikanKernel μ)

/-- Bitwise product formula for the $\mu$-fold Kronecker power of any $2 \times 2$ kernel $K$:
$(K^{\otimes \mu})_{i,j} = \prod_{b=0}^{\mu-1} K_{\mathrm{bit}_b(i),\, \mathrm{bit}_b(j)}$. -/
theorem kroneckerPower_two_apply (K : Matrix (Fin 2) (Fin 2) (ZMod 2)) (μ : ℕ)
    (i j : Fin (2 ^ μ)) :
    kroneckerPower K μ i j =
      ∏ b : Fin μ,
        K ⟨(i.val / 2 ^ b.val) % 2, Nat.mod_lt _ (by decide)⟩
          ⟨(j.val / 2 ^ b.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
  induction μ with
  | zero =>
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [kroneckerPower]
  | succ μ ih =>
    obtain ⟨⟨p, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective i
    obtain ⟨⟨p', q'⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective j
    rw [kroneckerPower_succ_stageProdEquiv, ih p p', Fin.prod_univ_succ, mul_comm]
    congr 1
    · congr 1
      · ext; dsimp only; rw [stageProdEquiv_val, Fin.val_zero, pow_zero, Nat.div_one,
          Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      · ext; dsimp only; rw [stageProdEquiv_val, Fin.val_zero, pow_zero, Nat.div_one,
          Nat.mul_add_mod, Nat.mod_eq_of_lt q'.isLt]
    · refine Fintype.prod_congr _ _ fun b ↦ ?_
      have hdiv : ∀ (a : Fin (2 ^ μ)) (c : Fin 2),
          (2 * a.val + c.val) / 2 ^ (b.val + 1) = a.val / 2 ^ b.val := fun a c ↦ by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 2),
          Nat.div_eq_of_lt c.isLt, add_zero]
      congr 1
      · ext; dsimp only; rw [stageProdEquiv_val, Fin.val_succ, hdiv]
      · ext; dsimp only; rw [stageProdEquiv_val, Fin.val_succ, hdiv]

/-- Invariance of any $2 \times 2$ Kronecker power $K^{\otimes \mu}$ under simultaneous
bit-reversal of row and column indices. -/
theorem kroneckerPower_bitReversalEquiv (K : Matrix (Fin 2) (Fin 2) (ZMod 2)) (μ : ℕ)
    (i j : Fin (2 ^ μ)) :
    kroneckerPower K μ (bitReversalEquiv μ i) (bitReversalEquiv μ j) =
      kroneckerPower K μ i j := by
  rw [kroneckerPower_two_apply, kroneckerPower_two_apply]
  refine Fintype.prod_equiv (Fin.revPerm (n := μ)) _ _ fun b ↦ ?_
  have hbi := bitReversalEquiv_div_two_pow_mod_two μ i b.isLt
  have hbj := bitReversalEquiv_div_two_pow_mod_two μ j b.isLt
  have hrev : (Fin.revPerm b).val = μ - 1 - b.val := by
    simp [Fin.revPerm, Fin.rev]
    omega
  congr 1
  · ext; dsimp only; rw [hrev]; exact hbi
  · ext; dsimp only; rw [hrev]; exact hbj

/-- **Commutation of bit-reversal with $F_2^{\otimes \mu}$**: for every $\mu \in \mathbb{N}$,
$B_\mu F_2^{\otimes \mu} = F_2^{\otimes \mu} B_\mu$. -/
theorem bitReversalMatrix_mul_kroneckerPower_arikanKernel (μ : ℕ) :
    bitReversalMatrix μ * kroneckerPower arikanKernel μ =
      kroneckerPower arikanKernel μ * bitReversalMatrix μ := by
  ext i j
  rw [bitReversalMatrix_mul_apply, mul_bitReversalMatrix_apply]
  simpa only [bitReversalEquiv_involutive] using
    kroneckerPower_bitReversalEquiv arikanKernel μ i (bitReversalEquiv μ j)

/-! ### 2. Recursive Min-Sum SC Decoder LLR -/

/-- Recursive min-sum successive cancellation (SC) LLR in strided (even/odd) order, corresponding
directly to the multi-stage Arikan transform $F_2^{\otimes \mu}$: even phases apply the min-sum
rule (`minSumVal`, Special Trellis 1) and odd phases apply the signed-sum rule
`bitSign u_{2k} * a + b` (Special Trellis 2). -/
def minSumSCLLR :
    (μ : ℕ) → (i : ℕ) → i < 2 ^ μ → (Fin (2 ^ μ) → ℝ) → (Fin i → ZMod 2) → ℝ
  | 0, _, _, s, _ => s ⟨0, by decide⟩
  | μ + 1, i, hi, s, uPrev =>
    let k := i / 2
    have hk : k < 2 ^ μ := by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega
    let sEven : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let sOdd : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val + 1, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let uL : Fin k → ZMod 2 := fun t ↦
      uPrev ⟨2 * t.val, by omega⟩ + uPrev ⟨2 * t.val + 1, by omega⟩
    let uR : Fin k → ZMod 2 := fun t ↦
      uPrev ⟨2 * t.val + 1, by omega⟩
    let a := minSumSCLLR μ k hk sEven uL
    let b := minSumSCLLR μ k hk sOdd uR
    if h : i % 2 = 0 then
      minSumVal a b
    else
      bitSign (uPrev ⟨2 * k, by omega⟩) * a + b

/-- Base case ($\mu = 0$) of `minSumSCLLR`. -/
@[simp]
theorem minSumSCLLR_zero (i : ℕ) (hi : i < 2 ^ 0) (s : Fin (2 ^ 0) → ℝ) (uPrev : Fin i → ZMod 2) :
    minSumSCLLR 0 i hi s uPrev = s ⟨0, by decide⟩ := by rfl

/-- Recursive min-sum SC LLR in standard bit-reversed butterfly order (splitting input LLRs into
left half $s(0..2^\mu-1)$ and right half $s(2^\mu..2^{\mu+1}-1)$ at each stage), corresponding to
the bit-reversed Arikan kernel $B_\mu F_2^{\otimes \mu}$. -/
def minSumSCLLR_bitReversed :
    (μ : ℕ) → (i : ℕ) → i < 2 ^ μ → (Fin (2 ^ μ) → ℝ) → (Fin i → ZMod 2) → ℝ
  | 0, _, _, s, _ => s ⟨0, by decide⟩
  | μ + 1, i, hi, s, uPrev =>
    let k := i / 2
    have hk : k < 2 ^ μ := by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega
    let sL : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨t.val, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let sR : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 ^ μ + t.val, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let uL : Fin k → ZMod 2 := fun t ↦
      uPrev ⟨2 * t.val, by omega⟩ + uPrev ⟨2 * t.val + 1, by omega⟩
    let uR : Fin k → ZMod 2 := fun t ↦
      uPrev ⟨2 * t.val + 1, by omega⟩
    let a := minSumSCLLR_bitReversed μ k hk sL uL
    let b := minSumSCLLR_bitReversed μ k hk sR uR
    if h : i % 2 = 0 then
      minSumVal a b
    else
      bitSign (uPrev ⟨2 * k, by omega⟩) * a + b

/-- Base case ($\mu = 0$) of `minSumSCLLR_bitReversed`. -/
@[simp]
theorem minSumSCLLR_bitReversed_zero (i : ℕ) (hi : i < 2 ^ 0)
    (s : Fin (2 ^ 0) → ℝ) (uPrev : Fin i → ZMod 2) :
    minSumSCLLR_bitReversed 0 i hi s uPrev = s ⟨0, by decide⟩ := by rfl

/-- The butterfly-order min-sum SC LLR `minSumSCLLR_bitReversed` equals the strided-order
`minSumSCLLR` evaluated on bit-reversed input LLRs $s \circ B_\mu$. -/
theorem minSumSCLLR_bitReversed_eq_minSumSCLLR_comp_bitReversal (μ i : ℕ) (hi : i < 2 ^ μ)
    (s : Fin (2 ^ μ) → ℝ) (uPrev : Fin i → ZMod 2) :
    minSumSCLLR_bitReversed μ i hi s uPrev =
      minSumSCLLR μ i hi (s ∘ bitReversalEquiv μ) uPrev := by
  induction μ generalizing i with
  | zero =>
    simp [minSumSCLLR_bitReversed, minSumSCLLR, bitReversalEquiv_zero]
  | succ μ ih =>
    simp only [minSumSCLLR_bitReversed, minSumSCLLR]
    have hL : (fun t : Fin (2 ^ μ) ↦ s ⟨t.val, by
          have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
          omega⟩) ∘ bitReversalEquiv μ =
        fun t : Fin (2 ^ μ) ↦
          (s ∘ bitReversalEquiv (μ + 1)) ⟨2 * t.val, by
            have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
            omega⟩ := by
      ext t
      simp only [Function.comp_apply]
      congr 1; apply Fin.ext
      have harg : (⟨2 * t.val, by
            have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
            omega⟩ : Fin (2 ^ (μ + 1))) = stageProdEquiv 2 μ (t, 0) := by
        apply Fin.ext; rw [stageProdEquiv_val]; simp
      rw [harg, bitReversalEquiv_succ_stageProdEquiv]; simp
    have hR : (fun t : Fin (2 ^ μ) ↦ s ⟨2 ^ μ + t.val, by
          have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
          omega⟩) ∘ bitReversalEquiv μ =
        fun t : Fin (2 ^ μ) ↦
          (s ∘ bitReversalEquiv (μ + 1)) ⟨2 * t.val + 1, by
            have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
            omega⟩ := by
      ext t
      simp only [Function.comp_apply]
      congr 1; apply Fin.ext
      have harg : (⟨2 * t.val + 1, by
            have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
            omega⟩ : Fin (2 ^ (μ + 1))) = stageProdEquiv 2 μ (t, 1) := by
        apply Fin.ext; rw [stageProdEquiv_val]; simp
      rw [harg, bitReversalEquiv_succ_stageProdEquiv]; simp
    have ha := ih (i / 2) (by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega)
      (fun t ↦ s ⟨t.val, by
        have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
        omega⟩)
      (fun t ↦ uPrev ⟨2 * t.val, by omega⟩ + uPrev ⟨2 * t.val + 1, by omega⟩)
    have hb := ih (i / 2) (by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega)
      (fun t ↦ s ⟨2 ^ μ + t.val, by
        have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
        omega⟩)
      (fun t ↦ uPrev ⟨2 * t.val + 1, by omega⟩)
    rw [hL] at ha; rw [hR] at hb; rw [ha, hb]

/-! ### 3. Exact Multi-Stage Equivalence Theorems (for all $\mu \in \mathbb{N}$) -/

private lemma univMax_add_const_half_mul_aeq {α : Type*} [Fintype α] [Nonempty α]
    (C : ℝ) (f : α → ℝ) :
    univMax (fun x : α ↦ C + (1 / 2) * f x) = C + (1 / 2) * univMax f := by
  apply le_antisymm
  · rw [univMax_le_iff]; intro x; have hx := le_univMax f x; linarith
  · obtain ⟨x, hx⟩ := exists_eq_univMax f
    rw [← hx]; exact le_univMax (fun x' : α ↦ C + (1 / 2) * f x') x

private lemma univMax_fin0_zmod2_aeq (f : (Fin 0 → ZMod 2) → ℝ) :
    univMax f = f Fin.elim0 := by
  apply le_antisymm
  · rw [univMax_le_iff]; intro w
    have hw : w = Fin.elim0 := by ext j; exact Fin.elim0 j
    rw [hw]
  · exact le_univMax f Fin.elim0

private lemma exists_assembleInput_of_eq_le {l i : ℕ}
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) (w : Fin l → ZMod 2)
    (hlt : ∀ j : Fin l, (h : j.val < i) → w j = uPrev ⟨j.val, h⟩)
    (heq : ∀ j : Fin l, j.val = i → w j = b) :
    ∃ uFut : Fin (l - (i + 1)) → ZMod 2, assembleInput uPrev b uFut = w := by
  refine ⟨fun r ↦ w ⟨i + 1 + r.val, by omega⟩, ?_⟩
  ext j
  rcases lt_trichotomy j.val i with h | h | h
  · rw [assembleInput_lt _ _ _ _ h, hlt j h]
  · rw [assembleInput_eq _ _ _ _ h, heq j h]
  · rw [assembleInput_gt _ _ _ _ h]; congr 1; ext; dsimp only; omega

private lemma correlation_arikan_succ_split (μ : ℕ)
    (u : Fin (2 ^ (μ + 1)) → ZMod 2) (s : Fin (2 ^ (μ + 1)) → ℝ) :
    let u0 : Fin (2 ^ μ) → ZMod 2 := fun t ↦
      u (stageProdEquiv 2 μ (t, 0)) + u (stageProdEquiv 2 μ (t, 1))
    let u1 : Fin (2 ^ μ) → ZMod 2 := fun t ↦ u (stageProdEquiv 2 μ (t, 1))
    let sEven : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val, by
      have : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let sOdd : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val + 1, by
      have : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    correlation (u ᵥ* kroneckerPower arikanKernel (μ + 1)) s =
      correlation (u0 ᵥ* kroneckerPower arikanKernel μ) sEven +
        correlation (u1 ᵥ* kroneckerPower arikanKernel μ) sOdd := by
  intro u0 u1 sEven sOdd
  have hcode : ∀ (t' : Fin (2 ^ μ)) (j : Fin 2),
      (u ᵥ* kroneckerPower arikanKernel (μ + 1)) (stageProdEquiv 2 μ (t', j)) =
        ((if j = 0 then u0 else u1) ᵥ* kroneckerPower arikanKernel μ) t' := by
    intro t' j
    rw [Matrix.vecMul, dotProduct, ← (stageProdEquiv 2 μ).sum_comp, Fintype.sum_prod_type]
    rw [Matrix.vecMul, dotProduct]
    refine Fintype.sum_congr _ _ fun t ↦ ?_
    simp_rw [kroneckerPower_succ_stageProdEquiv, Fin.sum_univ_two]
    fin_cases j
    · simp [u0, InformationTheory.arikanKernel_apply]; ring
    · simp [u1, InformationTheory.arikanKernel_apply]
  rw [correlation_def, correlation_def, correlation_def,
    ← (stageProdEquiv 2 μ).sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun t' ↦ ?_
  rw [Fin.sum_univ_two, hcode t' 0, hcode t' 1]
  simp only [↓reduceIte, Fin.reduceEq]
  have h0 : stageProdEquiv 2 μ (t', 0) = ⟨2 * t'.val, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩ := by ext; rw [stageProdEquiv_val]; simp
  have h1 : stageProdEquiv 2 μ (t', 1) = ⟨2 * t'.val + 1, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩ := by ext; rw [stageProdEquiv_val]; simp
  rw [h0, h1]

private def mergeArikanVec (μ : ℕ) (wL wR : Fin (2 ^ μ) → ZMod 2) : Fin (2 ^ (μ + 1)) → ZMod 2 :=
  fun j ↦
    let pq := (stageProdEquiv 2 μ).symm j
    if pq.2 = 0 then wL pq.1 + wR pq.1 else wR pq.1

private lemma mergeArikanVec_zero (μ : ℕ) (wL wR : Fin (2 ^ μ) → ZMod 2) (t : Fin (2 ^ μ)) :
    mergeArikanVec μ wL wR (stageProdEquiv 2 μ (t, 0)) = wL t + wR t := by
  simp [mergeArikanVec]

private lemma mergeArikanVec_one (μ : ℕ) (wL wR : Fin (2 ^ μ) → ZMod 2) (t : Fin (2 ^ μ)) :
    mergeArikanVec μ wL wR (stageProdEquiv 2 μ (t, 1)) = wR t := by
  simp [mergeArikanVec]

private lemma mergeArikanVec_left (μ : ℕ) (wL wR : Fin (2 ^ μ) → ZMod 2) :
    (fun t : Fin (2 ^ μ) ↦ mergeArikanVec μ wL wR (stageProdEquiv 2 μ (t, 0)) +
      mergeArikanVec μ wL wR (stageProdEquiv 2 μ (t, 1))) = wL := by
  ext t
  rw [mergeArikanVec_zero, mergeArikanVec_one, add_assoc, zmod2_add_self_aeq, add_zero]

/-- **Correlation-domain multi-stage equivalence for $F_2^{\otimes \mu}$**: for every
$\mu \in \mathbb{N}$, phase $i < 2^\mu$, arbitrary real LLR vector $s \in \mathbb{R}^{2^\mu}$,
and prior decisions $u_0^{i-1}$, the half-difference of `maxKernelCorrelation` for $F_2^{\otimes
\mu}$ equals `minSumSCLLR μ i hi s uPrev`. -/
theorem half_maxKernelCorrelation_sub_arikanKernel_eq_minSumSCLLR
    (μ i : ℕ) (hi : i < 2 ^ μ) (s : Fin (2 ^ μ) → ℝ) (uPrev : Fin i → ZMod 2) :
    (maxKernelCorrelation (kroneckerPower arikanKernel μ) s uPrev 0 -
      maxKernelCorrelation (kroneckerPower arikanKernel μ) s uPrev 1) / 2 =
      minSumSCLLR μ i hi s uPrev := by
  induction μ generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    have hcorr : ∀ b : ZMod 2,
        maxKernelCorrelation (kroneckerPower arikanKernel 0) s uPrev b =
          bitSign b * s ⟨0, by decide⟩ := by
      intro b
      rw [maxKernelCorrelation_def, univMax_fin0_zmod2_aeq, correlation_def]
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0))]
      · have h1 : kroneckerPower arikanKernel 0 = 1 := Matrix.kroneckerPowerMat_zero arikanKernel
        have hae : assembleInput (l := 2 ^ 0) uPrev b Fin.elim0 ⟨0, by decide⟩ = b :=
          assembleInput_eq (l := 2 ^ 0) uPrev b Fin.elim0 ⟨0, by decide⟩ rfl
        rw [h1, Matrix.vecMul_one, hae]
      · intro j _ hj; exact absurd (Fin.ext (by omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcorr 0, hcorr 1, bitSign_zero, bitSign_one, minSumSCLLR_zero]
    ring
  | succ μ ih =>
    let k := i / 2
    have hk : k < 2 ^ μ := by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega
    let sEven : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let sOdd : Fin (2 ^ μ) → ℝ := fun t ↦ s ⟨2 * t.val + 1, by
      have h2 : 2 ^ (μ + 1) = 2 * 2 ^ μ := pow_succ' 2 μ
      omega⟩
    let uL : Fin k → ZMod 2 := fun t ↦
      uPrev ⟨2 * t.val, by omega⟩ + uPrev ⟨2 * t.val + 1, by omega⟩
    let uR : Fin k → ZMod 2 := fun t ↦ uPrev ⟨2 * t.val + 1, by omega⟩
    let TL : ZMod 2 → ℝ := fun x ↦
      maxKernelCorrelation (kroneckerPower arikanKernel μ) sEven uL x
    let TR : ZMod 2 → ℝ := fun x ↦
      maxKernelCorrelation (kroneckerPower arikanKernel μ) sOdd uR x
    have ihL : (TL 0 - TL 1) / 2 = minSumSCLLR μ k hk sEven uL := ih k hk sEven uL
    have ihR : (TR 0 - TR 1) / 2 = minSumSCLLR μ k hk sOdd uR := ih k hk sOdd uR
    by_cases heven : i % 2 = 0
    · have hi_eq : i = 2 * k := by omega
      have hcorr : ∀ b : ZMod 2,
          maxKernelCorrelation (kroneckerPower arikanKernel (μ + 1)) s uPrev b =
            max (TL (b + 0) + TR 0) (TL (b + 1) + TR 1) := by
        intro b
        apply le_antisymm
        · rw [maxKernelCorrelation_def, univMax_le_iff]
          intro uFut
          rw [correlation_arikan_succ_split]
          let v : ZMod 2 := assembleInput uPrev b uFut (stageProdEquiv 2 μ (⟨k, hk⟩, 1))
          obtain ⟨fL, hfL⟩ := exists_assembleInput_of_eq_le uL (b + v)
            (fun t : Fin (2 ^ μ) ↦
              assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 0)) +
                assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 1)))
            (fun t hlt ↦ by
              rw [assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega),
                assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega)]
              dsimp only [uL]; congr 1
              · congr 1; ext; rw [stageProdEquiv_val]; simp
              · congr 1; ext; rw [stageProdEquiv_val]; simp)
            (fun t heq ↦ by
              have htk : t = ⟨k, hk⟩ := Fin.ext heq
              subst htk
              rw [assembleInput_eq _ _ _ _ (by rw [stageProdEquiv_val]; omega)])
          obtain ⟨fR, hfR⟩ := exists_assembleInput_of_eq_le uR v
            (fun t : Fin (2 ^ μ) ↦ assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 1)))
            (fun t hlt ↦ by
              rw [assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega)]
              dsimp only [uR]; congr 1; ext; rw [stageProdEquiv_val]; simp)
            (fun t heq ↦ by have htk : t = ⟨k, hk⟩ := Fin.ext heq; subst htk; rfl)
          rw [← hfL, ← hfR]
          have hleL : correlation (assembleInput uL (b + v) fL ᵥ* kroneckerPower arikanKernel μ)
              sEven ≤ TL (b + v) := by
            dsimp only [TL]; rw [maxKernelCorrelation_def]
            exact le_univMax (fun f ↦ correlation
              (assembleInput uL (b + v) f ᵥ* kroneckerPower arikanKernel μ) sEven) fL
          have hleR : correlation (assembleInput uR v fR ᵥ* kroneckerPower arikanKernel μ)
              sOdd ≤ TR v := by
            dsimp only [TR]; rw [maxKernelCorrelation_def]
            exact le_univMax (fun f ↦ correlation
              (assembleInput uR v f ᵥ* kroneckerPower arikanKernel μ) sOdd) fR
          rcases zmod2_cases_aeq v with hv | hv
          · have hle : TL (b + v) + TR v ≤ max (TL (b + 0) + TR 0) (TL (b + 1) + TR 1) := by
              rw [hv]; exact le_max_left _ _
            exact (add_le_add hleL hleR).trans hle
          · have hle : TL (b + v) + TR v ≤ max (TL (b + 0) + TR 0) (TL (b + 1) + TR 1) := by
              rw [hv]; exact le_max_right _ _
            exact (add_le_add hleL hleR).trans hle
        · have hge : ∀ v : ZMod 2, TL (b + v) + TR v ≤
              maxKernelCorrelation (kroneckerPower arikanKernel (μ + 1)) s uPrev b := by
            intro v
            obtain ⟨fL, hfL⟩ := exists_eq_univMax (fun f : Fin (2 ^ μ - (k + 1)) → ZMod 2 ↦
              correlation (assembleInput uL (b + v) f ᵥ* kroneckerPower arikanKernel μ) sEven)
            obtain ⟨fR, hfR⟩ := exists_eq_univMax (fun f : Fin (2 ^ μ - (k + 1)) → ZMod 2 ↦
              correlation (assembleInput uR v f ᵥ* kroneckerPower arikanKernel μ) sOdd)
            let w := mergeArikanVec μ (assembleInput uL (b + v) fL) (assembleInput uR v fR)
            obtain ⟨uFut, huFut⟩ := exists_assembleInput_of_eq_le uPrev b w
              (fun j hlt ↦ by
                obtain ⟨⟨t, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective j
                rw [stageProdEquiv_val] at hlt
                have htk : t.val < k := by omega
                have hq : q = 0 ∨ q = 1 := by fin_cases q <;> [left; right] <;> rfl
                rcases hq with rfl | rfl
                · dsimp only [w]
                  rw [mergeArikanVec_zero, assembleInput_lt _ _ _ _ htk,
                    assembleInput_lt _ _ _ _ htk]
                  dsimp only [uL, uR]
                  rw [add_assoc, zmod2_add_self_aeq, add_zero]
                  congr 1; ext; rw [stageProdEquiv_val]; simp
                · dsimp only [w]
                  rw [mergeArikanVec_one, assembleInput_lt _ _ _ _ htk]
                  dsimp only [uR]; congr 1; ext; rw [stageProdEquiv_val]; simp)
              (fun j heq ↦ by
                obtain ⟨⟨t, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective j
                rw [stageProdEquiv_val] at heq
                have htk : t.val = k := by omega
                have hq0 : q = 0 := Fin.ext (by omega)
                subst hq0
                dsimp only [w]
                rw [mergeArikanVec_zero, assembleInput_eq _ _ _ _ htk,
                  assembleInput_eq _ _ _ _ htk, add_assoc, zmod2_add_self_aeq, add_zero])
            have hval : correlation (assembleInput uPrev b uFut ᵥ*
                kroneckerPower arikanKernel (μ + 1)) s = TL (b + v) + TR v := by
              rw [huFut, correlation_arikan_succ_split]
              dsimp only [w]
              rw [mergeArikanVec_left]
              have hright : (fun t ↦ mergeArikanVec μ (assembleInput uL (b + v) fL)
                  (assembleInput uR v fR) (stageProdEquiv 2 μ (t, 1))) =
                  assembleInput uR v fR := by ext t; exact mergeArikanVec_one _ _ _ t
              rw [hright, hfL, hfR]
              dsimp only [TL, TR]
              rw [maxKernelCorrelation_def, maxKernelCorrelation_def]
            rw [← hval, maxKernelCorrelation_def]
            exact le_univMax (fun f ↦ correlation
              (assembleInput uPrev b f ᵥ* kroneckerPower arikanKernel (μ + 1)) s) uFut
          exact max_le (hge 0) (hge 1)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h0 := hcorr 0
      have h1 := hcorr 1
      simp only [zero_add, add_zero, h11] at h0 h1
      rw [max_comm (TL 1 + TR 0) (TL 0 + TR 1)] at h1
      have hst1 := specialTrellis1_cbt_eq_shift TL TR
      rw [h0, h1, ← finalLLR_sub_const_invariant _ _
        ((TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + max |(TL 0 - TL 1) / 2| |(TR 0 - TR 1) / 2|),
        hst1.1, hst1.2, ihL, ihR]
      simp only [minSumSCLLR, heven, ↓reduceDIte, sEven, sOdd, uL, uR, k]
      ring
    · have hi_eq : i = 2 * k + 1 := by omega
      let u0 : ZMod 2 := uPrev ⟨2 * k, by omega⟩
      have hcorr : ∀ b : ZMod 2,
          maxKernelCorrelation (kroneckerPower arikanKernel (μ + 1)) s uPrev b =
            TL (u0 + b) + TR b := by
        intro b
        apply le_antisymm
        · rw [maxKernelCorrelation_def, univMax_le_iff]
          intro uFut
          rw [correlation_arikan_succ_split]
          obtain ⟨fL, hfL⟩ := exists_assembleInput_of_eq_le uL (u0 + b)
            (fun t : Fin (2 ^ μ) ↦
              assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 0)) +
                assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 1)))
            (fun t hlt ↦ by
              rw [assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega),
                assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega)]
              dsimp only [uL]; congr 1
              · congr 1; ext; rw [stageProdEquiv_val]; simp
              · congr 1; ext; rw [stageProdEquiv_val]; simp)
            (fun t heq ↦ by
              rw [assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega),
                assembleInput_eq _ _ _ _ (by rw [stageProdEquiv_val]; omega)]
              dsimp only [u0]; congr 2; ext; dsimp only; rw [stageProdEquiv_val]; omega)
          obtain ⟨fR, hfR⟩ := exists_assembleInput_of_eq_le uR b
            (fun t : Fin (2 ^ μ) ↦ assembleInput uPrev b uFut (stageProdEquiv 2 μ (t, 1)))
            (fun t hlt ↦ by
              rw [assembleInput_lt _ _ _ _ (by rw [stageProdEquiv_val]; omega)]
              dsimp only [uR]; congr 1; ext; rw [stageProdEquiv_val]; simp)
            (fun t heq ↦ by
              rw [assembleInput_eq _ _ _ _ (by rw [stageProdEquiv_val]; omega)])
          rw [← hfL, ← hfR]
          dsimp only [TL, TR]
          rw [maxKernelCorrelation_def, maxKernelCorrelation_def]
          exact add_le_add
            (le_univMax (fun f ↦ correlation
              (assembleInput uL (u0 + b) f ᵥ* kroneckerPower arikanKernel μ) sEven) fL)
            (le_univMax (fun f ↦ correlation
              (assembleInput uR b f ᵥ* kroneckerPower arikanKernel μ) sOdd) fR)
        · obtain ⟨fL, hfL⟩ := exists_eq_univMax (fun f : Fin (2 ^ μ - (k + 1)) → ZMod 2 ↦
            correlation (assembleInput uL (u0 + b) f ᵥ* kroneckerPower arikanKernel μ) sEven)
          obtain ⟨fR, hfR⟩ := exists_eq_univMax (fun f : Fin (2 ^ μ - (k + 1)) → ZMod 2 ↦
            correlation (assembleInput uR b f ᵥ* kroneckerPower arikanKernel μ) sOdd)
          let w := mergeArikanVec μ (assembleInput uL (u0 + b) fL) (assembleInput uR b fR)
          obtain ⟨uFut, huFut⟩ := exists_assembleInput_of_eq_le uPrev b w
            (fun j hlt ↦ by
              obtain ⟨⟨t, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective j
              rw [stageProdEquiv_val] at hlt
              by_cases htk : t.val < k
              · have hq : q = 0 ∨ q = 1 := by fin_cases q <;> [left; right] <;> rfl
                rcases hq with rfl | rfl
                · dsimp only [w]
                  rw [mergeArikanVec_zero, assembleInput_lt _ _ _ _ htk,
                    assembleInput_lt _ _ _ _ htk]
                  dsimp only [uL, uR]
                  rw [add_assoc, zmod2_add_self_aeq, add_zero]
                  congr 1; ext; rw [stageProdEquiv_val]; simp
                · dsimp only [w]
                  rw [mergeArikanVec_one, assembleInput_lt _ _ _ _ htk]
                  dsimp only [uR]; congr 1; ext; rw [stageProdEquiv_val]; simp
              · have ht_eq : t.val = k := by omega
                have hq0 : q = 0 := Fin.ext (by omega)
                subst hq0
                dsimp only [w]
                rw [mergeArikanVec_zero, assembleInput_eq _ _ _ _ ht_eq,
                  assembleInput_eq _ _ _ _ ht_eq, add_assoc, zmod2_add_self_aeq, add_zero]
                dsimp only [u0]; congr 1; ext; dsimp only; rw [stageProdEquiv_val]; omega)
            (fun j heq ↦ by
              obtain ⟨⟨t, q⟩, rfl⟩ := (stageProdEquiv 2 μ).surjective j
              rw [stageProdEquiv_val] at heq
              have htk : t.val = k := by omega
              have hq1 : q = 1 := Fin.ext (by omega)
              subst hq1
              dsimp only [w]
              rw [mergeArikanVec_one, assembleInput_eq _ _ _ _ htk])
          have hval : correlation (assembleInput uPrev b uFut ᵥ*
              kroneckerPower arikanKernel (μ + 1)) s = TL (u0 + b) + TR b := by
            rw [huFut, correlation_arikan_succ_split]
            dsimp only [w]
            rw [mergeArikanVec_left]
            have hright : (fun t ↦ mergeArikanVec μ (assembleInput uL (u0 + b) fL)
                (assembleInput uR b fR) (stageProdEquiv 2 μ (t, 1))) =
                assembleInput uR b fR := by ext t; exact mergeArikanVec_one _ _ _ t
            rw [hright, hfL, hfR]
            dsimp only [TL, TR]
            rw [maxKernelCorrelation_def, maxKernelCorrelation_def]
          rw [← hval, maxKernelCorrelation_def]
          exact le_univMax (fun f ↦ correlation
            (assembleInput uPrev b f ᵥ* kroneckerPower arikanKernel (μ + 1)) s) uFut
      have h0 := hcorr 0
      have h1 := hcorr 1
      simp only [add_zero] at h0
      rw [add_comm u0 1] at h1
      have hst2 := specialTrellis2_cbt_eq_shift TL TR u0 0
      simp only [add_zero, bitSign_zero, one_mul] at hst2
      rw [h0, h1, ← finalLLR_sub_const_invariant _ _ ((TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2),
        hst2.1, hst2.2, ihL, ihR]
      simp only [minSumSCLLR, heven, ↓reduceDIte, sEven, sOdd, uL, uR, u0, k]
      ring

/-- For any kernel $K$, stage $m$, phase $i$, and positive channel likelihoods $W_0 > 0$, the
multi-stage max-log LLR `maxLogLLR K m i W₀ uPrev` equals the half-difference of
`maxKernelCorrelation` for $K^{\otimes m}$. -/
theorem maxLogLLR_eq_half_max_correlation_sub {l m i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin (l ^ m) → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    maxLogLLR K m i W₀ uPrev =
      (1 / 2) * maxKernelCorrelation (kroneckerPower K m)
          (fun j ↦ channelLLR (W₀ j)) uPrev 0 -
        (1 / 2) * maxKernelCorrelation (kroneckerPower K m)
          (fun j ↦ channelLLR (W₀ j)) uPrev 1 := by
  have hlog : ∀ b : ZMod 2,
      Real.log (maxLogChannelProb K m i W₀ (Fin.snoc uPrev b)) =
        (∑ j : Fin (l ^ m), (Real.log (W₀ j 0) + Real.log (W₀ j 1)) / 2) +
          (1 / 2) * maxKernelCorrelation (kroneckerPower K m)
            (fun j ↦ channelLLR (W₀ j)) uPrev b := by
    intro b
    rw [maxLogChannelProb_def, maxKernelCorrelation_def, log_univMax]
    · have hcongr : ∀ uFut : Fin (l ^ m - (i + 1)) → ZMod 2,
          Real.log (∏ j : Fin (l ^ m),
            W₀ j ((assemblePrefix (Fin.snoc uPrev b) uFut ᵥ* kroneckerPower K m) j)) =
          (∑ j : Fin (l ^ m), (Real.log (W₀ j 0) + Real.log (W₀ j 1)) / 2) +
            (1 / 2) * correlation (assembleInput uPrev b uFut ᵥ* kroneckerPower K m)
              (fun j ↦ channelLLR (W₀ j)) := by
        intro uFut
        rw [assemblePrefix_snoc, Real.log_prod fun j _ ↦ (hW₀ j _).ne']
        exact sum_log_channel_eq_baseline_add_half_correlation W₀ hW₀ _
      rw [univMax_congr hcongr]
      exact univMax_add_const_half_mul_aeq _ _
    · intro uFut
      exact Finset.prod_pos fun j _ ↦ hW₀ j _
  have hpos : ∀ b : ZMod 2, 0 < maxLogChannelProb K m i W₀ (Fin.snoc uPrev b) := fun b ↦ by
    rw [maxLogChannelProb_def]
    exact lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ hW₀ j _)
      (le_univMax (fun uFut ↦
        ∏ j : Fin (l ^ m),
          W₀ j ((assemblePrefix (Fin.snoc uPrev b) uFut ᵥ* kroneckerPower K m) j)) 0)
  rw [maxLogLLR_def, Real.log_div (hpos 0).ne' (hpos 1).ne', hlog 0, hlog 1]
  ring

/-- **Multi-stage equivalence for $F_2^{\otimes \mu}$**: for every $\mu \in \mathbb{N}$, phase
$i < 2^\mu$, positive channel likelihoods $W_0 > 0$, and prior decisions $u_0^{i-1}$, the
multi-stage max-log LLR `maxLogLLR arikanKernel μ i W₀ uPrev` equals the recursive min-sum SC
LLR `minSumSCLLR μ i hi (fun j ↦ channelLLR (W₀ j)) uPrev`. -/
theorem maxLogLLR_arikanKernel_eq_minSumSCLLR (μ i : ℕ) (hi : i < 2 ^ μ)
    (W₀ : Fin (2 ^ μ) → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    maxLogLLR arikanKernel μ i W₀ uPrev =
      minSumSCLLR μ i hi (fun j ↦ channelLLR (W₀ j)) uPrev := by
  rw [maxLogLLR_eq_half_max_correlation_sub arikanKernel W₀ hW₀ uPrev,
    ← half_maxKernelCorrelation_sub_arikanKernel_eq_minSumSCLLR μ i hi
      (fun j ↦ channelLLR (W₀ j)) uPrev]
  ring

/-- **Multi-stage single-kernel equivalence for $F_2^{\otimes \mu}$**: viewing $F_2^{\otimes \mu}$
as a single $2^\mu \times 2^\mu$ polarization kernel, its max-log LLR coincides with
`minSumSCLLR`. -/
theorem kernelMaxLogLLR_kroneckerPower_arikanKernel_eq_minSumSCLLR (μ i : ℕ) (hi : i < 2 ^ μ)
    (W₀ : Fin (2 ^ μ) → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    kernelMaxLogLLR (kroneckerPower arikanKernel μ) W₀ uPrev =
      minSumSCLLR μ i hi (fun j ↦ channelLLR (W₀ j)) uPrev := by
  rw [kernelMaxLogLLR_eq_half_max_correlation_sub (kroneckerPower arikanKernel μ) W₀ hW₀ uPrev,
    ← half_maxKernelCorrelation_sub_arikanKernel_eq_minSumSCLLR μ i hi
      (fun j ↦ channelLLR (W₀ j)) uPrev]
  ring

/-- **Main multi-stage equivalence (`rkp.tex`, Section III-B.3, lines 361–362)**: for every
$\mu \in \mathbb{N}$, phase $i < 2^\mu$, positive channel likelihoods $W_0 > 0$, and prior
decisions $u_0^{i-1}$, the max-log kernel LLR of the bit-reversed Arikan kernel
$K = B_\mu F_2^{\otimes \mu}$ equals the recursive min-sum SC decoder LLR
`minSumSCLLR_bitReversed`. -/
theorem kernelMaxLogLLR_arikanBitReversed_eq_minSumSCLLR (μ i : ℕ) (hi : i < 2 ^ μ)
    (W₀ : Fin (2 ^ μ) → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    kernelMaxLogLLR (arikanBitReversedKernel μ) W₀ uPrev =
      minSumSCLLR_bitReversed μ i hi (fun j ↦ channelLLR (W₀ j)) uPrev := by
  have hcorr : ∀ b : ZMod 2,
      maxKernelCorrelation (arikanBitReversedKernel μ) (fun j ↦ channelLLR (W₀ j)) uPrev b =
        maxKernelCorrelation (kroneckerPower arikanKernel μ)
          ((fun j ↦ channelLLR (W₀ j)) ∘ bitReversalEquiv μ) uPrev b := by
    intro b
    rw [maxKernelCorrelation_def, maxKernelCorrelation_def]
    refine univMax_congr fun uFut ↦ ?_
    rw [correlation_def, correlation_def, ← (bitReversalEquiv μ).sum_comp]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    rw [arikanBitReversedKernel_def, bitReversalMatrix_mul_kroneckerPower_arikanKernel,
      ← Matrix.vecMul_vecMul]
    change ∑ k : Fin (2 ^ μ),
        (assembleInput uPrev b uFut ᵥ* kroneckerPower arikanKernel μ) k *
          bitReversalMatrix μ k (bitReversalEquiv μ j) = _
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      have hne : bitReversalEquiv μ k ≠ bitReversalEquiv μ j :=
        fun h ↦ hk ((bitReversalEquiv μ).injective h)
      simp [hne]
  rw [kernelMaxLogLLR_eq_half_max_correlation_sub _ W₀ hW₀ uPrev, hcorr 0, hcorr 1,
    minSumSCLLR_bitReversed_eq_minSumSCLLR_comp_bitReversal,
    ← half_maxKernelCorrelation_sub_arikanKernel_eq_minSumSCLLR μ i hi
      ((fun j ↦ channelLLR (W₀ j)) ∘ bitReversalEquiv μ) uPrev]
  ring

/-! ### 4. Single-Stage $F_2$ ($\mu = 1$) Corollaries and Extended-Kernel CBT Connection -/

private lemma unitSectionBasis_G'_eq_one {n a b : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hb : b ≤ n} (B : SectionBasis C a b hb 0 1) (hab : b - a = 1) :
    B.G' 0 ⟨0, by omega⟩ = 1 := by
  rcases zmod2_cases_aeq (B.G' 0 ⟨0, by omega⟩) with h0 | h1
  · exfalso
    have hli := Fintype.linearIndependent_iff.mp B.rows_linIndep
    let c : Fin 0 ⊕ Fin 1 → ZMod 2 := Pi.single (Sum.inr (0 : Fin 1)) (1 : ZMod 2)
    have hzero : (∑ r : Fin 0 ⊕ Fin 1, c r • (Matrix.fromRows B.Gs B.G').row r) = 0 := by
      ext j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj
      simp [c, Fintype.sum_sum_type, Matrix.row, h0]
    have hcontra := hli c hzero (Sum.inr 0)
    simp [c] at hcontra
  · exact h1

private lemma finset_max'_eq_of_eq_singleton {S : Finset ℝ} (hS : S.Nonempty) {a : ℝ}
    (h : S = {a}) : S.max' hS = a := by
  subst h; simp

private lemma unitSectionBasis_cbtQ_eval {n a b : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hb : b ≤ n} (B : SectionBasis C a b hb 0 1) (hab : b - a = 1)
    (s : Fin n → ℝ) (v : Fin 1 → ZMod 2) :
    B.cbtQ s v = bitSign (v 0) * s ⟨a, by omega⟩ := by
  rw [SectionBasis.cbtQ_def, cosetMaxCorrelation_def]
  have hcoset : sectionCosetOfRep C hb (v ᵥ* B.G') = {v ᵥ* B.G'} := by
    rw [B.sectionCosetOfRep_eq_image]
    ext w
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u ᵥ* B.Gs = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
      rw [hu, zero_add]
    · rintro rfl
      refine ⟨Fin.elim0, ?_⟩
      have hu : Fin.elim0 ᵥ* B.Gs = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
      rw [hu, zero_add]
  have himg : (sectionCosetOfRep C hb (v ᵥ* B.G')).image
      (fun c ↦ sectionCorrelation hb c s) = {sectionCorrelation hb (v ᵥ* B.G') s} := by
    rw [hcoset, image_singleton]
  rw [finset_max'_eq_of_eq_singleton _ himg, sectionCorrelation_def,
    Finset.sum_eq_single (⟨0, by omega⟩ : Fin (b - a))]
  · have hG' := unitSectionBasis_G'_eq_one B hab
    have hval : (v ᵥ* B.G') ⟨0, by omega⟩ = v 0 := by
      simp [Matrix.vecMul, dotProduct, hG']
    rw [hval]
    exact congrArg (bitSign (v 0) * s ·) (Fin.ext (Nat.add_zero a))
  · intro j _ hj; exfalso; apply hj; ext; omega
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lastCases_fin3_zero (s : Fin 2 → ℝ) :
    Fin.lastCases 0 s ⟨0, by decide⟩ = s 0 := by
  have h : (⟨0, by decide⟩ : Fin 3) = (0 : Fin 2).castSucc := rfl
  rw [h, Fin.lastCases_castSucc]

private lemma lastCases_fin3_one (s : Fin 2 → ℝ) :
    Fin.lastCases 0 s ⟨1, by decide⟩ = s 1 := by
  have h : (⟨1, by decide⟩ : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [h, Fin.lastCases_castSucc]

/-- **Extended-kernel CBT connection at phase 0 (Special Trellis 1 + Equation (6))**: for
`arikanPhase0SplitBasis`, the translated full-section CBT entries `extendedCBTEntryQ` on $[0, 2)$
equal $\mathrm{minSumVal}(s_0, s_1)$ and $-\mathrm{minSumVal}(s_0, s_1)$ up to the common constant
shift $\max(|s_0|, |s_1|)$, and Equation (6) directly recovers `minSumVal`. -/
theorem arikanPhase0_extendedCBT_eq_shift_minSum
    (uPrev : Fin 0 → ZMod 2) (s : Fin 2 → ℝ) :
    let M := max |s 0| |s 1|
    extendedCBTEntryQ (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 0) s - M =
      minSumVal (s 0) (s 1) ∧
    extendedCBTEntryQ (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 1) s - M =
      -minSumVal (s 0) (s 1) ∧
    (extendedCBTEntryQ (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 0) s -
      extendedCBTEntryQ (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 1) s) / 2 =
      minSumVal (s 0) (s 1) := by
  intro M
  let sExt : Fin 3 → ℝ := Fin.lastCases 0 s
  have htr := arikanPhase0SplitBasis_specialTrellis1_and_4
  have hL0 : arikanPhase0SplitBasis.BL.cbtQ sExt 0 = s 0 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase0SplitBasis.BL rfl]
    simp only [Pi.zero_apply, bitSign_zero, one_mul, sExt, lastCases_fin3_zero]
  have hL1 : arikanPhase0SplitBasis.BL.cbtQ sExt (fun _ ↦ 1) = -s 0 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase0SplitBasis.BL rfl]
    simp only [bitSign_one, neg_one_mul, sExt, lastCases_fin3_zero]
  have hR0 : arikanPhase0SplitBasis.BR.cbtQ sExt 0 = s 1 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase0SplitBasis.BR rfl]
    simp only [Pi.zero_apply, bitSign_zero, one_mul, sExt, lastCases_fin3_one]
  have hR1 : arikanPhase0SplitBasis.BR.cbtQ sExt (fun _ ↦ 1) = -s 1 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase0SplitBasis.BR rfl]
    simp only [bitSign_one, neg_one_mul, sExt, lastCases_fin3_one]
  have hst := arikanPhase0SplitBasis.specialTrellis1_cbtQ_eq_shift
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 sExt
  dsimp only at hst
  rw [hL0, hL1, hR0, hR1] at hst
  have ha0 : (s 0 - -s 0) / 2 = s 0 := by ring
  have hb0 : (s 1 - -s 1) / 2 = s 1 := by ring
  have hm0 : (s 0 + -s 0) / 2 + (s 1 + -s 1) / 2 + max |s 0| |s 1| = M := by
    dsimp only [M]; ring
  rw [ha0, hb0, hm0] at hst
  have hG'1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* arikanPhase0SplitBasis.G' = ![0, 1] := by
    have hL := arikanPhase0SplitBasis.left_transition_eq 0 (fun _ ↦ 1)
    have hR := arikanPhase0SplitBasis.right_transition_eq 0 (fun _ ↦ 1)
    have hBL1 : arikanPhase0SplitBasis.BL.G' 0 0 = 1 :=
      unitSectionBasis_G'_eq_one arikanPhase0SplitBasis.BL rfl
    have hBR1 : arikanPhase0SplitBasis.BR.G' 0 0 = 1 :=
      unitSectionBasis_G'_eq_one arikanPhase0SplitBasis.BR rfl
    have hG10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* arikanPhase0SplitBasis.G10 = ![0] := by
      ext j; fin_cases j
      have hj := congr_fun hL 0
      simp only [Matrix.zero_vecMul, zero_add, Pi.add_apply, Matrix.vecMul, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
        Fin.sum_univ_zero] at hj
      rw [htr.2.1, hBL1] at hj
      simpa [Matrix.vecMul, dotProduct] using hj.symm
    have hG11 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* arikanPhase0SplitBasis.G11 = ![1] := by
      ext j; fin_cases j
      have hj := congr_fun hR 0
      simp only [Matrix.zero_vecMul, zero_add, Pi.add_apply, Matrix.vecMul, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
        Fin.sum_univ_zero] at hj
      rw [htr.2.2.2.1, hBR1] at hj
      simpa [Matrix.vecMul, dotProduct] using hj.symm
    rw [SplitSectionBasis.G'_def, vecMul_concatCols, hG10, hG11]
    ext j; fin_cases j
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
  have hcoset0 : sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
      (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 0) =
      sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
        ((fun _ : Fin 1 ↦ (0 : ZMod 2)) ᵥ* arikanPhase0SplitBasis.G') := by
    congr 1; ext j; simp [Matrix.vecMul, dotProduct]
  have hcoset1 : sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
      (fullKernelCosetRep (by decide : 0 < 2) arikanKernel 1) =
      sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
        ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* arikanPhase0SplitBasis.G') := by
    rw [sectionCosetOfRep_eq_iff, hG'1]
    have h11 : fullKernelCosetRep (by decide : 0 < 2) arikanKernel 1 - ![0, 1] =
        (fun _ ↦ 1) := by
      ext j; fin_cases j <;> simp [InformationTheory.arikanKernel_apply]
    rw [h11, ← htr.2.2.2.2]
    have hGsGen : arikanPhase0SplitBasis.Gs.generatedBy =
        shortenedSectionCode (extendedKernelCode arikanKernel 0 (by decide)) 0 2 (by decide) := by
      rw [SplitSectionBasis.Gs_def, SplitSectionBasis.G''_def]
      exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp arikanPhase0SplitBasis.Gs_gen
    rw [← hGsGen]
    have hrow : arikanPhase0SplitBasis.G''.row 0 = arikanPhase0SplitBasis.Gs.row (Sum.inr 0) := by
      ext j; simp [SplitSectionBasis.Gs_def, Matrix.row]
    rw [hrow]
    exact Matrix.row_mem_generatedBy arikanPhase0SplitBasis.Gs (Sum.inr 0)
  have hcbteq : ∀ b : ZMod 2,
      extendedCBTEntryQ (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
          (fullKernelCosetRep (by decide : 0 < 2) arikanKernel b) s =
        arikanPhase0SplitBasis.cbtQ sExt (fun _ ↦ b) := by
    intro b
    have hcos : sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
        (fullKernelCosetRep (by decide : 0 < 2) arikanKernel b) =
        sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
          ((fun _ : Fin 1 ↦ b) ᵥ* arikanPhase0SplitBasis.G') := by
      rcases zmod2_cases_aeq b with rfl | rfl
      · exact hcoset0
      · exact hcoset1
    rw [extendedCBTEntryQ_def, SplitSectionBasis.cbtQ_def, cosetMaxCorrelation_def,
      cosetMaxCorrelation_def]
    have hpw : priorDecisionWord (by decide : 0 ≤ 2) arikanKernel uPrev = 0 := by
      ext j; simp [priorDecisionWord_def, Matrix.vecMul, dotProduct]
    have htr_id : translatedSectionCoset (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
        (sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
          (fullKernelCosetRep (by decide : 0 < 2) arikanKernel b)) =
        sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
          ((fun _ : Fin 1 ↦ b) ᵥ* arikanPhase0SplitBasis.G') := by
      rw [hcos]; ext w
      rw [mem_translatedSectionCoset_iff, hpw, map_zero, sub_zero]
    have himg : (translatedSectionCoset (by decide : 0 ≤ 2) le_rfl arikanKernel uPrev
          (sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
            (fullKernelCosetRep (by decide : 0 < 2) arikanKernel b))).image
          (fun c ↦ sectionCorrelation le_rfl c s) =
        (sectionCosetOfRep (extendedKernelCode arikanKernel 0 (by decide)) (by decide)
          ((fun _ : Fin 1 ↦ b) ᵥ* arikanPhase0SplitBasis.G')).image
          (fun c ↦ sectionCorrelation (by decide : 2 ≤ 3) c sExt) := by
      rw [htr_id]
      refine Finset.image_congr fun c _ ↦ ?_
      rw [sectionCorrelation_def, sectionCorrelation_def]
      refine Fintype.sum_congr _ _ fun j ↦ ?_
      have hcast : (⟨0 + j.val, by omega⟩ : Fin 3) =
          (⟨0 + j.val, by omega⟩ : Fin 2).castSucc := rfl
      rw [hcast]; simp [sExt]
    simp only [himg]
  rw [hcbteq 0, hcbteq 1]
  refine ⟨hst.1, hst.2, ?_⟩
  rw [← finalLLR_sub_const_invariant _ _ M, hst.1, hst.2]
  ring

/-- **Extended-kernel CBT connection at phase 1 (Special Trellis 2 + Equation (6))**: for
`arikanPhase1SplitBasis`, the translated full-section CBT entries `extendedCBTEntryQ` on $[0, 2)$
equal $(-1)^{u_0} s_0 + s_1$ and $-((-1)^{u_0} s_0 + s_1)$ directly via
`specialTrellis2_extendedCBTEntryQ_eq_shift`, and Equation (6) recovers $(-1)^{u_0} s_0 + s_1$. -/
theorem arikanPhase1_extendedCBT_eq_bitSign
    (uPrev : Fin 1 → ZMod 2) (s : Fin 2 → ℝ) :
    extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 0) s =
      bitSign (uPrev 0) * s 0 + s 1 ∧
    extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 1) s =
      -(bitSign (uPrev 0) * s 0 + s 1) ∧
    (extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 0) s -
      extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
        (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 1) s) / 2 =
      bitSign (uPrev 0) * s 0 + s 1 := by
  let sExt : Fin 3 → ℝ := Fin.lastCases 0 s
  have htr := arikanPhase1SplitBasis_specialTrellis2
  have hBL1 : arikanPhase1SplitBasis.BL.G' 0 0 = 1 :=
    unitSectionBasis_G'_eq_one arikanPhase1SplitBasis.BL rfl
  have hBR1 : arikanPhase1SplitBasis.BR.G' 0 0 = 1 :=
    unitSectionBasis_G'_eq_one arikanPhase1SplitBasis.BR rfl
  have hL0 : arikanPhase1SplitBasis.BL.cbtQ sExt 0 = s 0 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase1SplitBasis.BL rfl]
    simp only [Pi.zero_apply, bitSign_zero, one_mul, sExt, lastCases_fin3_zero]
  have hL1 : arikanPhase1SplitBasis.BL.cbtQ sExt (fun _ ↦ 1) = -s 0 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase1SplitBasis.BL rfl]
    simp only [bitSign_one, neg_one_mul, sExt, lastCases_fin3_zero]
  have hR0 : arikanPhase1SplitBasis.BR.cbtQ sExt 0 = s 1 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase1SplitBasis.BR rfl]
    simp only [Pi.zero_apply, bitSign_zero, one_mul, sExt, lastCases_fin3_one]
  have hR1 : arikanPhase1SplitBasis.BR.cbtQ sExt (fun _ ↦ 1) = -s 1 := by
    rw [unitSectionBasis_cbtQ_eval arikanPhase1SplitBasis.BR rfl]
    simp only [bitSign_one, neg_one_mul, sExt, lastCases_fin3_one]
  have hdecompL : ∀ j : Fin 1,
      ((0 : Fin 1 → Fin 0 → ZMod 2) j ᵥ* arikanPhase1SplitBasis.BL.Gs) +
          ((fun _ _ ↦ (1 : ZMod 2)) j ᵥ* arikanPhase1SplitBasis.BL.G') =
        sectionRestrictLinear (x := 0) (by decide : 1 ≤ 2)
          (fun c ↦ arikanKernel ⟨j.val, by omega⟩ c) := by
    intro j; fin_cases j; ext c; fin_cases c
    rw [sectionRestrictLinear_apply]
    simp [Matrix.vecMul, dotProduct, hBL1, InformationTheory.arikanKernel_apply]
  have hdecompR : ∀ j : Fin 1,
      ((0 : Fin 1 → Fin 0 → ZMod 2) j ᵥ* arikanPhase1SplitBasis.BR.Gs) +
          ((0 : Fin 1 → Fin 1 → ZMod 2) j ᵥ* arikanPhase1SplitBasis.BR.G') =
        sectionRestrictLinear (x := 1) le_rfl
          (fun c ↦ arikanKernel ⟨j.val, by omega⟩ c) := by
    intro j; fin_cases j; ext c; fin_cases c
    rw [sectionRestrictLinear_apply]
    simp [InformationTheory.arikanKernel_apply]
  have hst := arikanPhase1SplitBasis.specialTrellis2_extendedCBTEntryQ_eq_shift
    (by decide : 1 ≤ 2) (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) le_rfl arikanKernel htr.1 htr.2
    0 (fun _ _ ↦ 1) hdecompL 0 0 hdecompR uPrev s
  dsimp only at hst
  change (extendedCBTEntryQ _ _ arikanKernel uPrev ((fun _ ↦ 0) ᵥ* arikanPhase1SplitBasis.G') s -
      ((arikanPhase1SplitBasis.BL.cbtQ sExt 0 +
          arikanPhase1SplitBasis.BL.cbtQ sExt (fun _ ↦ 1)) / 2 +
        (arikanPhase1SplitBasis.BR.cbtQ sExt 0 +
          arikanPhase1SplitBasis.BR.cbtQ sExt (fun _ ↦ 1)) / 2) =
      bitSign (priorDecisionOffset uPrev (fun _ _ ↦ 1) 0) *
          ((arikanPhase1SplitBasis.BL.cbtQ sExt 0 -
            arikanPhase1SplitBasis.BL.cbtQ sExt (fun _ ↦ 1)) / 2) +
        bitSign (priorDecisionOffset uPrev 0 0) *
          ((arikanPhase1SplitBasis.BR.cbtQ sExt 0 -
            arikanPhase1SplitBasis.BR.cbtQ sExt (fun _ ↦ 1)) / 2)) ∧ _ at hst
  rw [hL0, hL1, hR0, hR1] at hst
  have hG' : ∀ b : ZMod 2, (fun _ : Fin 1 ↦ b) ᵥ* arikanPhase1SplitBasis.G' =
      fullKernelCosetRep (by decide : 1 < 2) arikanKernel b := by
    intro b
    have hL := arikanPhase1SplitBasis.left_transition_eq 0 (fun _ ↦ b)
    have hR := arikanPhase1SplitBasis.right_transition_eq 0 (fun _ ↦ b)
    have hG10 : (fun _ : Fin 1 ↦ b) ᵥ* arikanPhase1SplitBasis.G10 = ![b] := by
      ext j; fin_cases j
      have hj := congr_fun hL 0
      simp only [Matrix.zero_vecMul, zero_add, Pi.add_apply, Matrix.vecMul, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
        Fin.sum_univ_zero] at hj
      rw [htr.1, hBL1] at hj
      simpa [Matrix.vecMul, dotProduct] using hj.symm
    have hG11 : (fun _ : Fin 1 ↦ b) ᵥ* arikanPhase1SplitBasis.G11 = ![b] := by
      ext j; fin_cases j
      have hj := congr_fun hR 0
      simp only [Matrix.zero_vecMul, zero_add, Pi.add_apply, Matrix.vecMul, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
        Fin.sum_univ_zero] at hj
      rw [htr.2, hBR1] at hj
      simpa [Matrix.vecMul, dotProduct] using hj.symm
    rw [SplitSectionBasis.G'_def, vecMul_concatCols, hG10, hG11]
    ext j; fin_cases j
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]
      simp [InformationTheory.arikanKernel_apply]
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]
      simp [InformationTheory.arikanKernel_apply]
  have h0 : extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
      (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 0) s =
      bitSign (uPrev 0) * s 0 + s 1 := by
    rw [← hG' 0]
    have h := hst.1
    simp only [priorDecisionOffset_apply, Fin.sum_univ_one, mul_one, Pi.zero_apply, mul_zero,
      bitSign_zero, one_mul] at h
    linarith
  have h1 : extendedCBTEntryQ (by decide : 1 ≤ 2) le_rfl arikanKernel uPrev
      (fullKernelCosetRep (by decide : 1 < 2) arikanKernel 1) s =
      -(bitSign (uPrev 0) * s 0 + s 1) := by
    rw [← hG' 1]
    have h := hst.2
    simp only [priorDecisionOffset_apply, Fin.sum_univ_one, mul_one, Pi.zero_apply, mul_zero,
      bitSign_zero, one_mul] at h
    linarith
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  ring

/-- **Single-stage Arikan $F_2$, phase 0 (via Equation (6) and Special Trellis 1)**:
$S_1^{(0)}(r_0^1) = \mathrm{minSumVal}(s_0, s_1)$. -/
theorem arikanKernel_phase0_eq_minSum
    (W₀ : Fin 2 → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin 0 → ZMod 2) :
    kernelMaxLogLLR arikanKernel W₀ uPrev =
      minSumVal (channelLLR (W₀ 0)) (channelLLR (W₀ 1)) := by
  rw [kernelMaxLogLLR_eq_half_extendedCBT_sub (by decide : 0 < 2) arikanKernel W₀ hW₀ uPrev]
  exact (arikanPhase0_extendedCBT_eq_shift_minSum uPrev (fun j ↦ channelLLR (W₀ j))).2.2

/-- **Single-stage Arikan $F_2$, phase 1 (via Equation (6) and Special Trellis 2)**:
$S_1^{(1)}(u_0, r_0^1) = (-1)^{u_0} s_0 + s_1$. -/
theorem arikanKernel_phase1_eq_minSum
    (W₀ : Fin 2 → ZMod 2 → ℝ) (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin 1 → ZMod 2) :
    kernelMaxLogLLR arikanKernel W₀ uPrev =
      bitSign (uPrev 0) * channelLLR (W₀ 0) + channelLLR (W₀ 1) := by
  rw [kernelMaxLogLLR_eq_half_extendedCBT_sub (by decide : 1 < 2) arikanKernel W₀ hW₀ uPrev]
  exact (arikanPhase1_extendedCBT_eq_bitSign uPrev (fun j ↦ channelLLR (W₀ j))).2.2

end Papers.arxiv_2101_08081

end
