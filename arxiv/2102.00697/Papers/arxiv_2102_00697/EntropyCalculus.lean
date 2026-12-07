module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Perspective Binary Entropy and Base-2 Discrete Entropy Calculus Helpers

Paper-specific base-$2$ binary entropy perspective concavity and discrete Shannon entropy helpers
for Milad Sefidgaran and Aslan Tchamkerten, *"Zero-Error Sum Modulo Two with a Common
Observation"* (`arXiv:2102.00697v2`), built directly on the canonical `PaperLib` carriers
`InformationTheory.realBinaryEntropyBits`, `InformationTheory.entropyRVBits`,
`InformationTheory.condEntropyRVBits`, `InformationTheory.condMutualInfoRVBits`, and
`InformationTheory.pmfEntropyBase`:

- **Perspective binary entropy (`PerspectiveBinaryEntropy`)**:
  `perspectiveBinEntropy` ($\phi(a, b) = a\,h_b(b / a)$), superadditivity
  (`sum_perspectiveBinEntropy_le`, `perspectiveBinEntropy_add_le`), and the two-fiber inequality
  `mul_realBinaryEntropyBits_div_add_le` with equality at $d' = p(1 - p)$
  (`mul_realBinaryEntropyBits_div_add_eq_self`).
- **Base-$2$ discrete entropy calculus helpers (`EntropyCalculus`)**:
  base-$2$ `PMF` bridges (`pmfEntropyBase_two_eq`, `pmfEntropyBase_two_bool`,
  `entropyRVBits_eq_pmfEntropyBase_two`, `entropyRVBits_bool`), support-injectivity equality
  (`entropyRVBits_comp_eq_iff`), deterministic vanishing (`condEntropyRVBits_eq_zero_iff`,
  `condEntropyRVBits_prod_det_left`, `condEntropyRVBits_prod_det_right`), subadditivity across
  product indices (`condEntropyRVBits_prod_le_add`, `condEntropyRVBits_pi_le_sum`), and binary
  perspective expansion (`condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy`).

## Main declarations

- `Papers.arxiv_2102_00697.perspectiveBinEntropy`
- `Papers.arxiv_2102_00697.sum_perspectiveBinEntropy_le`
- `Papers.arxiv_2102_00697.mul_realBinaryEntropyBits_div_add_le`
- `Papers.arxiv_2102_00697.entropyRVBits_comp_eq_iff`
- `Papers.arxiv_2102_00697.condEntropyRVBits_eq_zero_iff`
- `Papers.arxiv_2102_00697.condEntropyRVBits_pi_le_sum`
- `Papers.arxiv_2102_00697.condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy`

## Source correspondence

- Supports all entropy, chain-rule, strong-subadditivity, and Jensen concavity calculations across
  Sections II–V of `main.tex` (`arXiv:2102.00697v2`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Base-2 binary entropy helpers and perspective concavity -/

section PerspectiveBinaryEntropy

private lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log (2 : ℝ) ≠ 0 :=
  log_two_pos.ne'

/-- Binary entropy in bits at $2^{-1}$ equals $1$. -/
lemma realBinaryEntropyBits_two_inv : realBinaryEntropyBits 2⁻¹ = 1 := by
  rw [← one_div]
  exact realBinaryEntropyBits_half

/-- Bridge `realBinaryEntropyBits p = Real.binEntropy p / Real.log 2`. -/
lemma realBinaryEntropyBits_eq_binEntropy (p : ℝ) :
    realBinaryEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rw [realBinaryEntropyBits_def, realBinaryEntropy_eq_binEntropy]

/-- Perspective of base-$2$ binary entropy: $\phi(a, b) = a \, h_b(b / a)$. -/
def perspectiveBinEntropy (a b : ℝ) : ℝ :=
  a * realBinaryEntropyBits (b / a)

/-- Definitional unfolding of `perspectiveBinEntropy`. -/
lemma perspectiveBinEntropy_def (a b : ℝ) :
    perspectiveBinEntropy a b = a * realBinaryEntropyBits (b / a) := by rfl

@[simp, grind =] lemma perspectiveBinEntropy_zero_left (b : ℝ) :
    perspectiveBinEntropy 0 b = 0 := by
  rw [perspectiveBinEntropy_def, zero_mul]

@[simp, grind =] lemma perspectiveBinEntropy_zero_right (a : ℝ) :
    perspectiveBinEntropy a 0 = 0 := by
  rw [perspectiveBinEntropy_def, zero_div, realBinaryEntropyBits_zero, mul_zero]

@[simp, grind =] lemma perspectiveBinEntropy_self (a : ℝ) :
    perspectiveBinEntropy a a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [perspectiveBinEntropy_def, div_self ha, realBinaryEntropyBits_one, mul_zero]

@[simp, grind =] lemma perspectiveBinEntropy_one_left (b : ℝ) :
    perspectiveBinEntropy 1 b = realBinaryEntropyBits b := by
  rw [perspectiveBinEntropy_def, one_mul, div_one]

/-- Complement symmetry $\phi(a, a - b) = \phi(a, b)$. -/
theorem perspectiveBinEntropy_sub_self (a b : ℝ) :
    perspectiveBinEntropy a (a - b) = perspectiveBinEntropy a b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def,
      show (a - b) / a = 1 - b / a by rw [sub_div, div_self ha],
      realBinaryEntropyBits_one_sub]

/-- Positive homogeneity $\phi(c a, c b) = c \, \phi(a, b)$ for $c \in \mathbb{R}$. -/
theorem perspectiveBinEntropy_mul_left (c a b : ℝ) :
    perspectiveBinEntropy (c * a) (c * b) = c * perspectiveBinEntropy a b := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def,
      mul_div_mul_left b a hc, mul_assoc]

/-- Nonnegativity of $\phi(a, b)$ when $0 \le b \le a$. -/
theorem perspectiveBinEntropy_nonneg {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    0 ≤ perspectiveBinEntropy a b := by
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < a := lt_of_le_of_ne (hb0.trans hba) (Ne.symm ha)
    rw [perspectiveBinEntropy_def]
    exact mul_nonneg ha_pos.le
      (realBinaryEntropyBits_nonneg (div_nonneg hb0 ha_pos.le) ((div_le_one ha_pos).2 hba))

/-- Upper bound $\phi(a, b) \le a$ for $a \ge 0$. -/
theorem perspectiveBinEntropy_le_fst {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    perspectiveBinEntropy a b ≤ a := by
  rw [perspectiveBinEntropy_def]
  simpa using mul_le_mul_of_nonneg_left (realBinaryEntropyBits_le_one (b / a)) ha

/-- Vanishing $\phi(a, b) = 0$ when $a = 0$. -/
lemma perspectiveBinEntropy_eq_zero_of_fst_eq_zero {a b : ℝ} (ha : a = 0) :
    perspectiveBinEntropy a b = 0 := by
  simp [ha]

/-- **Superadditivity of perspective binary entropy**: for any finite index set $s$ and families
$a, b : \iota \to \mathbb{R}$ with $0 \le b_i \le a_i$ for all $i \in s$,
$\sum_{i \in s} \phi(a_i, b_i) \le \phi\bigl(\sum_{i \in s} a_i, \sum_{i \in s} b_i\bigr)$. -/
theorem sum_perspectiveBinEntropy_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, perspectiveBinEntropy (a i) (b i) ≤
      perspectiveBinEntropy (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  let sPos := s.filter (fun i ↦ 0 < a i)
  have ha_nonneg : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ (hb0 i hi).trans (hba i hi)
  have hzero : ∀ i ∈ s, i ∉ sPos → a i = 0 ∧ b i = 0 := fun i hi hni ↦ by
    have hle : a i ≤ 0 := not_lt.1 fun hpos ↦ hni (Finset.mem_filter.2 ⟨hi, hpos⟩)
    have hai : a i = 0 := le_antisymm hle (ha_nonneg i hi)
    exact ⟨hai, le_antisymm ((hba i hi).trans_eq hai) (hb0 i hi)⟩
  have hsum_a : ∑ i ∈ s, a i = ∑ i ∈ sPos, a i :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ (hzero i hi hni).1).symm
  have hsum_b : ∑ i ∈ s, b i = ∑ i ∈ sPos, b i :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ (hzero i hi hni).2).symm
  have hsum_phi : ∑ i ∈ s, perspectiveBinEntropy (a i) (b i) =
      ∑ i ∈ sPos, perspectiveBinEntropy (a i) (b i) :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ by
      simp [(hzero i hi hni).1]).symm
  rw [hsum_a, hsum_b, hsum_phi]
  rcases sPos.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · set A := ∑ i ∈ sPos, a i
    set B := ∑ i ∈ sPos, b i
    have hA_pos : 0 < A :=
      Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.1 hi).2) hne
    have hw_nn : ∀ i ∈ sPos, 0 ≤ a i / A := fun i hi ↦
      div_nonneg (Finset.mem_filter.1 hi).2.le hA_pos.le
    have hw_sum : ∑ i ∈ sPos, a i / A = 1 := by
      rw [← Finset.sum_div, div_self hA_pos.ne']
    have hp_mem : ∀ i ∈ sPos, b i / a i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
      have hmem := Finset.mem_filter.1 hi
      exact ⟨div_nonneg (hb0 i hmem.1) hmem.2.le, (div_le_one hmem.2).2 (hba i hmem.1)⟩
    have hjensen :=
      strictConcaveOn_realBinaryEntropyBits.concaveOn.le_map_sum hw_nn hw_sum hp_mem
    have havg : ∑ i ∈ sPos, (a i / A) • (b i / a i) = B / A := by
      rw [show B / A = ∑ i ∈ sPos, b i / A from Finset.sum_div _ _ _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai_ne : a i ≠ 0 := (Finset.mem_filter.1 hi).2.ne'
      simp only [smul_eq_mul]; field_simp [hai_ne, hA_pos.ne']
    rw [havg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hA_pos.le
    rw [Finset.mul_sum] at hmul
    rw [perspectiveBinEntropy_def]
    refine (le_of_eq ?_).trans hmul
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [perspectiveBinEntropy_def, smul_eq_mul]
    field_simp [hA_pos.ne']

/-- Binary superadditivity $\phi(a_1, b_1) + \phi(a_2, b_2) \le \phi(a_1 + a_2, b_1 + b_2)$ for
$0 \le b_1 \le a_1$ and $0 \le b_2 \le a_2$. -/
theorem perspectiveBinEntropy_add_le {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (ha₁ : b₁ ≤ a₁) (hb₂ : 0 ≤ b₂) (ha₂ : b₂ ≤ a₂) :
    perspectiveBinEntropy a₁ b₁ + perspectiveBinEntropy a₂ b₂ ≤
      perspectiveBinEntropy (a₁ + a₂) (b₁ + b₂) := by
  let a : Bool → ℝ := fun k ↦ if k then a₁ else a₂
  let b : Bool → ℝ := fun k ↦ if k then b₁ else b₂
  have h := sum_perspectiveBinEntropy_le (Finset.univ : Finset Bool) (a := a) (b := b)
    (fun k _ ↦ by cases k <;> [exact hb₂; exact hb₁])
    (fun k _ ↦ by cases k <;> [exact ha₂; exact ha₁])
  simpa [Fintype.sum_bool, a, b] using h

/-- **Two-fiber binary entropy bound**: for any $p, d' \in \mathbb{R}$ with $0 \le d' \le p$ and
$d' \le 1 - p$,
$p \, h_b(d' / p) + (1 - p) \, h_b(d' / (1 - p)) \le h_b(p)$. -/
theorem mul_realBinaryEntropyBits_div_add_le {p d' : ℝ}
    (hd0 : 0 ≤ d') (hdp : d' ≤ p) (hdp' : d' ≤ 1 - p) :
    p * realBinaryEntropyBits (d' / p) + (1 - p) * realBinaryEntropyBits (d' / (1 - p)) ≤
      realBinaryEntropyBits p := by
  rw [← perspectiveBinEntropy_def, ← perspectiveBinEntropy_def,
    ← perspectiveBinEntropy_sub_self p d']
  have hle := perspectiveBinEntropy_add_le (sub_nonneg.2 hdp) (sub_le_self p hd0) hd0 hdp'
  simpa [add_sub_cancel, sub_add_cancel] using hle

/-- At $d' = p(1 - p)$, equality holds in the two-fiber binary entropy bound:
$p \, h_b(p(1-p)/p) + (1-p) \, h_b(p(1-p)/(1-p)) = h_b(p)$. -/
theorem mul_realBinaryEntropyBits_div_add_eq_self (p : ℝ) :
    p * realBinaryEntropyBits (p * (1 - p) / p) +
      (1 - p) * realBinaryEntropyBits (p * (1 - p) / (1 - p)) = realBinaryEntropyBits p := by
  by_cases hp0 : p = 0
  · simp [hp0, realBinaryEntropyBits_zero]
  by_cases hp1 : p = 1
  · simp [hp1, realBinaryEntropyBits_zero, realBinaryEntropyBits_one]
  have hp1' : 1 - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp1)
  rw [mul_div_cancel_left₀ (1 - p) hp0, mul_div_cancel_right₀ p hp1',
    realBinaryEntropyBits_one_sub]
  ring

end PerspectiveBinaryEntropy

/-! ### Base-2 discrete Shannon entropy calculus helpers -/

section EntropyCalculus

variable {Ω X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Bridge `pmfEntropyBase 2 q = pmfShannonEntropyReal q / Real.log 2`. -/
lemma pmfEntropyBase_two_eq (q : PMF X) :
    pmfEntropyBase 2 q = pmfShannonEntropyReal q / Real.log 2 := by
  simp [pmfEntropyBase_def, pmfShannonEntropyReal_def]

/-- For a binary distribution `q : PMF Bool`, `pmfEntropyBase 2 q = h_b((q false).toReal)`. -/
theorem pmfEntropyBase_two_bool (q : PMF Bool) :
    pmfEntropyBase 2 q = realBinaryEntropyBits (q false).toReal := by
  rw [pmfEntropyBase_def, Fintype.sum_bool, realBinaryEntropyBits_def, realBinaryEntropy_def]
  have hsum : (q true).toReal + (q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using q.sum_toReal_eq_one
  rw [show (q true).toReal = 1 - (q false).toReal by linarith, add_comm]
  norm_num

/-- Bridge `entropyRVBits p U = pmfEntropyBase 2 (p.map U)`. -/
lemma entropyRVBits_eq_pmfEntropyBase_two (p : PMF Ω) (U : Ω → X) :
    entropyRVBits p U = pmfEntropyBase 2 (p.map U) := by
  rw [entropyRVBits_def, pmfEntropyBase_two_eq]

/-- For a binary random variable `U : Ω → Bool`,
`entropyRVBits p U = h_b((p.map U false).toReal)`. -/
theorem entropyRVBits_bool (p : PMF Ω) (U : Ω → Bool) :
    entropyRVBits p U = realBinaryEntropyBits ((p.map U) false).toReal := by
  rw [entropyRVBits_eq_pmfEntropyBase_two, pmfEntropyBase_two_bool]

/-- Difference form of conditional entropy: $H_2(U \mid V) = H_2(U, V) - H_2(V)$. -/
lemma condEntropyRVBits_eq_sub (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyRVBits p U V = entropyRVBits p (fun ω ↦ (U ω, V ω)) - entropyRVBits p V := by
  linarith [entropyRVBits_prod_eq_right p U V]

/-- Support-injectivity characterization of $H_2(f \circ U) = H_2(U)$. -/
theorem entropyRVBits_comp_eq_iff (p : PMF Ω) (U : Ω → X) (f : X → Y) :
    entropyRVBits p (f ∘ U) = entropyRVBits p U ↔ Set.InjOn f (p.map U).support := by
  rw [entropyRVBits_def, entropyRVBits_def, ← PMF.map_comp,
    div_left_inj₀ log_two_ne_zero, pmfShannonEntropyReal_map_eq_iff]

/-- Invariance of $H_2(f \circ U)$ under an injective map $f : X \to Y$. -/
theorem entropyRVBits_comp_of_injective (p : PMF Ω) (U : Ω → X) {f : X → Y}
    (hf : Function.Injective f) :
    entropyRVBits p (f ∘ U) = entropyRVBits p U :=
  (entropyRVBits_comp_eq_iff p U f).2 hf.injOn

/-- Symmetry of joint entropy $H_2(U, V) = H_2(V, U)$. -/
theorem entropyRVBits_prod_comm (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    entropyRVBits p (fun ω ↦ (U ω, V ω)) = entropyRVBits p (fun ω ↦ (V ω, U ω)) :=
  (entropyRVBits_comp_equiv p (Equiv.prodComm X Y) (fun ω ↦ (U ω, V ω))).symm

/-- Deterministic vanishing $H_2(U \mid V) = 0$ holds iff $U$ is determined by $V$ on
$\mathrm{supp}(p)$. -/
theorem condEntropyRVBits_eq_zero_iff (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyRVBits p U V = 0 ↔
      ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, V ω₁ = V ω₂ → U ω₁ = U ω₂ := by
  have hcomp : entropyRVBits p V = entropyRVBits p (Prod.snd ∘ fun ω ↦ (U ω, V ω)) := rfl
  rw [condEntropyRVBits_eq_sub, sub_eq_zero, eq_comm, hcomp,
    entropyRVBits_comp_eq_iff p (fun ω ↦ (U ω, V ω)) Prod.snd]
  constructor
  · intro hinj ω₁ hω₁ ω₂ hω₂ hV
    have h₁ : (U ω₁, V ω₁) ∈ (p.map fun ω ↦ (U ω, V ω)).support :=
      (PMF.mem_support_map_iff _ p _).2 ⟨ω₁, hω₁, rfl⟩
    have h₂ : (U ω₂, V ω₂) ∈ (p.map fun ω ↦ (U ω, V ω)).support :=
      (PMF.mem_support_map_iff _ p _).2 ⟨ω₂, hω₂, rfl⟩
    exact congrArg Prod.fst (hinj h₁ h₂ hV)
  · rintro h ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hy : y₁ = y₂)
    obtain ⟨ω₁, hω₁, hEq₁⟩ := (PMF.mem_support_map_iff _ p _).1 h₁
    obtain ⟨ω₂, hω₂, hEq₂⟩ := (PMF.mem_support_map_iff _ p _).1 h₂
    have hx₁ : U ω₁ = x₁ := congrArg Prod.fst hEq₁
    have hy₁ : V ω₁ = y₁ := congrArg Prod.snd hEq₁
    have hx₂ : U ω₂ = x₂ := congrArg Prod.fst hEq₂
    have hy₂ : V ω₂ = y₂ := congrArg Prod.snd hEq₂
    exact Prod.ext
      (hx₁.symm.trans ((h ω₁ hω₁ ω₂ hω₂ (hy₁.trans (hy.trans hy₂.symm))).trans hx₂)) hy

/-- Conditional chain rule conditioning on the first component:
$H_2(U, V \mid W) = H_2(U \mid W) + H_2(V \mid U, W)$. -/
theorem condEntropyRVBits_prod_right (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W_rv : Ω → Z) :
    condEntropyRVBits p (fun ω ↦ (U ω, V ω)) W_rv =
      condEntropyRVBits p U W_rv + condEntropyRVBits p V (fun ω ↦ (U ω, W_rv ω)) := by
  have hcomm : condEntropyRVBits p (fun ω ↦ (U ω, V ω)) W_rv =
      condEntropyRVBits p (fun ω ↦ (V ω, U ω)) W_rv :=
    (condEntropyRVBits_comp_equiv_left p (Equiv.prodComm X Y)
      (fun ω ↦ (U ω, V ω)) W_rv).symm
  rw [hcomm, condEntropyRVBits_prod_left]

/-- Adding a deterministic function of $(U, V)$ does not change $H_2(U \mid V)$. -/
theorem condEntropyRVBits_prod_det_left (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    {M : Ω → Z} (hM : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      U ω₁ = U ω₂ → V ω₁ = V ω₂ → M ω₁ = M ω₂) :
    condEntropyRVBits p (fun ω ↦ (U ω, M ω)) V = condEntropyRVBits p U V := by
  rw [condEntropyRVBits_prod_right,
    (condEntropyRVBits_eq_zero_iff p M (fun ω ↦ (U ω, V ω))).2
      (fun ω₁ h₁ ω₂ h₂ hUV ↦ hM ω₁ h₁ ω₂ h₂ (congrArg Prod.fst hUV) (congrArg Prod.snd hUV)),
    add_zero]

/-- Adding a deterministic function of $V$ to the conditioning variable does not change
$H_2(U \mid V)$. -/
theorem condEntropyRVBits_prod_det_right (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    {M : Ω → Z} (hM : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, V ω₁ = V ω₂ → M ω₁ = M ω₂) :
    condEntropyRVBits p U (fun ω ↦ (V ω, M ω)) = condEntropyRVBits p U V := by
  have hMV : condEntropyRVBits p M V = 0 :=
    (condEntropyRVBits_eq_zero_iff p M V).2 hM
  have hMU : condEntropyRVBits p M (fun ω ↦ (U ω, V ω)) = 0 :=
    (condEntropyRVBits_eq_zero_iff p M (fun ω ↦ (U ω, V ω))).2
      fun ω₁ h₁ ω₂ h₂ hUV ↦ hM ω₁ h₁ ω₂ h₂ (congrArg Prod.snd hUV)
  have hcomm : condEntropyRVBits p U (fun ω ↦ (V ω, M ω)) =
      condEntropyRVBits p U (fun ω ↦ (M ω, V ω)) :=
    (condEntropyRVBits_comp_equiv_right p (Equiv.prodComm Y Z) U
      (fun ω ↦ (V ω, M ω))).symm
  have h1 := condEntropyRVBits_prod_left p U M V
  have h2 := condEntropyRVBits_prod_right p U M V
  linarith

/-- **Subadditivity of conditional joint entropy**:
$H_2(U, V \mid W) \le H_2(U \mid W) + H_2(V \mid W)$. -/
theorem condEntropyRVBits_prod_le_add (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W_rv : Ω → Z) :
    condEntropyRVBits p (fun ω ↦ (U ω, V ω)) W_rv ≤
      condEntropyRVBits p U W_rv + condEntropyRVBits p V W_rv := by
  have h := condMutualInfoRVBits_nonneg p U V W_rv
  rw [condMutualInfoRVBits_def] at h
  linarith

/-- **$n$-variable subadditivity of conditional entropy**: for
$U : \Omega \to (\mathrm{Fin}\,n \to X)$ and $V : \Omega \to Y$,
$H_2(U \mid V) \le \sum_{i : \mathrm{Fin}\,n} H_2(U_i \mid V)$. -/
theorem condEntropyRVBits_pi_le_sum {n : ℕ} (p : PMF Ω)
    (U : Ω → (Fin n → X)) (V : Ω → Y) :
    condEntropyRVBits p U V ≤ ∑ i : Fin n, condEntropyRVBits p (fun ω ↦ U ω i) V := by
  induction n with
  | zero =>
    simp [condEntropyRVBits_of_subsingleton_left]
  | succ m ih =>
    let e : X × (Fin m → X) ≃ (Fin (m + 1) → X) := Fin.consEquiv (fun _ ↦ X)
    have heq : condEntropyRVBits p U V =
        condEntropyRVBits p (fun ω ↦ (U ω 0, fun j : Fin m ↦ U ω j.succ)) V :=
      condEntropyRVBits_equiv_left p e.symm U
        (fun ω ↦ (U ω 0, fun j : Fin m ↦ U ω j.succ)) (fun _ ↦ rfl) V
    rw [heq]
    calc
      condEntropyRVBits p (fun ω ↦ (U ω 0, fun j : Fin m ↦ U ω j.succ)) V
        ≤ condEntropyRVBits p (fun ω ↦ U ω 0) V +
            condEntropyRVBits p (fun ω (j : Fin m) ↦ U ω j.succ) V :=
          condEntropyRVBits_prod_le_add p _ _ V
      _ ≤ condEntropyRVBits p (fun ω ↦ U ω 0) V +
            ∑ j : Fin m, condEntropyRVBits p (fun ω ↦ U ω j.succ) V :=
          add_le_add_right (ih (fun ω j ↦ U ω j.succ)) _
      _ = ∑ i : Fin (m + 1), condEntropyRVBits p (fun ω ↦ U ω i) V :=
          (Fin.sum_univ_succ (fun i : Fin (m + 1) ↦
            condEntropyRVBits p (fun ω ↦ U ω i) V)).symm

/-- **Binary conditional entropy perspective expansion**: for any binary random variable
$U : \Omega \to \mathrm{Bool}$ and finite conditioning variable $V : \Omega \to Y$ under
$p : \mathrm{PMF}\,\Omega$,
$H_2(U \mid V) = \sum_{y : Y} \phi\bigl(P(V = y),\, P(U = \mathrm{false}, V = y)\bigr)$. -/
theorem condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy (p : PMF Ω)
    (U : Ω → Bool) (V : Ω → Y) :
    condEntropyRVBits p U V =
      ∑ y : Y, perspectiveBinEntropy ((p.map V y).toReal)
        ((p.map (fun ω ↦ (U ω, V ω)) (false, y)).toReal) := by
  classical
  set q : PMF (Bool × Y) := p.map fun ω ↦ (U ω, V ω)
  have hmap_snd : q.map Prod.snd = p.map V := by
    rw [PMF.map_comp]; rfl
  rw [condEntropyRVBits_eq_sub, entropyRVBits_def, entropyRVBits_def, ← hmap_snd, ← sub_div,
    pmfShannonEntropyReal_grouping q Prod.snd, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : q.map Prod.snd y = 0
  · simp [hy]
  · rw [dite_eq_left_of_eq_true (eq_true hy), mul_div_assoc, ← pmfEntropyBase_two_eq]
    let c : PMF Bool := (q.fiberCond Prod.snd y hy).map Prod.fst
    have hinj : Set.InjOn Prod.fst (q.fiberCond Prod.snd y hy).support := by
      rintro ⟨b₁, y₁⟩ h₁ ⟨b₂, y₂⟩ h₂ (hb : b₁ = b₂)
      rw [PMF.support_fiberCond] at h₁ h₂
      exact Prod.ext hb (h₁.1.trans h₂.1.symm)
    have hent_c : pmfEntropyBase 2 (q.fiberCond Prod.snd y hy) = pmfEntropyBase 2 c := by
      rw [pmfEntropyBase_two_eq, pmfEntropyBase_two_eq]
      dsimp only [c]
      rw [(pmfShannonEntropyReal_map_eq_iff _ Prod.fst).2 hinj]
    have hc_false : (c false).toReal = (q (false, y)).toReal / (q.map Prod.snd y).toReal := by
      have hc_eq : c false = q (false, y) * (q.map Prod.snd y)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single (false, y)]
        · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff]
        · rintro ⟨b', y'⟩ hne
          by_cases hb' : b' = false
          · subst hb'
            have hy' : y' ≠ y := fun h ↦ hne (Prod.ext rfl h)
            simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hy']
          · simp [Ne.symm hb']
      rw [hc_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    rw [perspectiveBinEntropy_def]
    congr 1
    exact hent_c.trans (by rw [pmfEntropyBase_two_bool, hc_false])

end EntropyCalculus

end Papers.arxiv_2102_00697

end
