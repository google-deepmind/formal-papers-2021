module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elyas Sabeti, Peter X. K. Song, Alfred O.
   Hero, "Data Discovery Using Lossless Compression-Based Sparse Representation",
   arXiv:2103.08765 (v2), https://arxiv.org/abs/2103.08765. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08765.SparseModel
import Mathlib.Tactic.FinCases

/-!
# Atypicality Anomaly Detection, Model Selection Criteria, and Dyadic Wavelet Witnesses

Formalization of the experimental model-selection comparison (AIC, BIC, relative sparsity ratio,
and post-to-pre inoculation standard deviation ratio), the training-dictionary typical encoder
codelength $L_t$, the universal atypical encoder codelengths $L_a$ and $L'_a = L_a - \tau$,
anomaly detection criteria, and concrete non-degenerate dyadic orthonormal wavelet witnesses on
$\mathbb{R}^4$.

## Main declarations
* `Papers.«arxiv-2103.08765».aicSparseObjective`,
  `Papers.«arxiv-2103.08765».bicSparseObjective`,
  `Papers.«arxiv-2103.08765».bicSparseObjective_sub_aicSparseObjective`,
  `Papers.«arxiv-2103.08765».sparsityRatio`,
  `Papers.«arxiv-2103.08765».stdDevRatio`,
  `Papers.«arxiv-2103.08765».one_lt_stdDevRatio_iff`.
* `Papers.«arxiv-2103.08765».DictionaryEntry`,
  `Papers.«arxiv-2103.08765».entryOfSupport`,
  `Papers.«arxiv-2103.08765».trainSegmentEntry`,
  `Papers.«arxiv-2103.08765».typicalEntryObjective`,
  `Papers.«arxiv-2103.08765».typicalCodelength`,
  `Papers.«arxiv-2103.08765».sparseMDLObjective_eq_typicalEntryObjective_add_entropy`,
  `Papers.«arxiv-2103.08765».typicalCodelength_le_of_mem`,
  `Papers.«arxiv-2103.08765».exists_mem_dictionary_achieving_typicalCodelength`,
  `Papers.«arxiv-2103.08765».inf_typicalEntryObjective_antitone`.
* `Papers.«arxiv-2103.08765».atypicalCodelength`,
  `Papers.«arxiv-2103.08765».reducedAtypicalCodelength`,
  `Papers.«arxiv-2103.08765».atypicalCodelength_eq_optimalSparseCodelength_add`,
  `Papers.«arxiv-2103.08765».reducedAtypicalCodelength_eq_optimalSparseCodelength_add`,
  `Papers.«arxiv-2103.08765».reducedAtypicalCodelength_indep_threshold`,
  `Papers.«arxiv-2103.08765».IsDetectedAnomaly`,
  `Papers.«arxiv-2103.08765».IsShorterAtypicalCode`,
  `Papers.«arxiv-2103.08765».isDetectedAnomaly_iff_atypicalCodelength`,
  `Papers.«arxiv-2103.08765».isDetectedAnomaly_iff_optimalSparseCodelength`,
  `Papers.«arxiv-2103.08765».isShorterAtypicalCode_iff_reducedAtypicalCodelength`,
  `Papers.«arxiv-2103.08765».IsDetectedAnomaly.of_le_threshold`,
  `Papers.«arxiv-2103.08765».IsShorterAtypicalCode.of_le_threshold`.
* `Papers.«arxiv-2103.08765».benchmarkOrthoMatrix4`,
  `Papers.«arxiv-2103.08765».benchmarkOrthoMatrix4_mem_orthogonalGroup`,
  `Papers.«arxiv-2103.08765».benchmarkCoeffs4`,
  `Papers.«arxiv-2103.08765».benchmarkSignal4`,
  `Papers.«arxiv-2103.08765».benchmarkDictionary4`,
  `Papers.«arxiv-2103.08765».exists_intended_domain_dyadic_sparse_mdl_witness`.

## Source correspondence
* `ICASSP2021_Final.tex`, Section 3 (`\label{sec:Experiment}`),
  Table 1 (`\label{tab:Comparison}`), Figure 2 (`\label{fig:ShedderNonShedder}`), Section 3.1
  (`\label{sec:atypicality}`, typical codelength $L_t$, atypical codelengths $L_a$ and $L'_a$, and
  anomaly detection criteria), and Figure 3 (`\label{fig:atypicality}`).

## Formalization notes
None.
-/

public section

open Finset Matrix Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2103_08765

/-! ### 1. Model Selection Comparison: AIC, BIC, Sparsity Ratio, and Standard Deviation Ratio -/

/-- Akaike Information Criterion (AIC) sparse wavelet model-selection objective
$2k + l \ln\left(\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2 / l\right)$ at sparsity level $k$. -/
noncomputable def aicSparseObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  2 * (k : ℝ) + (l : ℝ) * Real.log (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 / l)

/-- Bayesian Information Criterion (BIC) sparse wavelet model-selection objective
$k \ln l + l \ln\left(\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2 / l\right)$ at sparsity level
$k$. -/
noncomputable def bicSparseObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  (k : ℝ) * Real.log l + (l : ℝ) * Real.log (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 / l)

theorem aicSparseObjective_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    aicSparseObjective W x k =
      2 * (k : ℝ) +
        (l : ℝ) * Real.log (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 / l) := by rfl

theorem bicSparseObjective_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    bicSparseObjective W x k =
      (k : ℝ) * Real.log l +
        (l : ℝ) * Real.log (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2 / l) := by rfl

/-- The difference between the BIC and AIC sparse objectives at sparsity level $k$ equals the
complexity-penalty difference $k(\ln l - 2)$, independent of the data residual. -/
theorem bicSparseObjective_sub_aicSparseObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    bicSparseObjective W x k - aicSparseObjective W x k = (k : ℝ) * (Real.log l - 2) := by
  rw [bicSparseObjective_def, aicSparseObjective_def]
  ring

/-- At sparsity level $k = 0$, the AIC and BIC sparse objectives coincide. -/
@[simp]
theorem bicSparseObjective_zero_eq_aicSparseObjective_zero {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    bicSparseObjective W x 0 = aicSparseObjective W x 0 := by
  rw [bicSparseObjective_def, aicSparseObjective_def]
  ring

/-- Relative sparsity ratio $k / l$ representing the fraction of retained wavelet coefficients in a
length-$l$ segment. -/
noncomputable def sparsityRatio (l k : ℕ) : ℝ := (k : ℝ) / l

theorem sparsityRatio_def (l k : ℕ) : sparsityRatio l k = (k : ℝ) / l := by rfl

/-- For every admissible sparsity level $k \in \{1, \ldots, \lceil l/2 \rceil - 1\}$, the relative
sparsity ratio $k / l$ lies strictly in $(0, 1/2)$. -/
theorem sparsityRatio_mem_Ioo_of_mem_admissibleSparsitySet {l k : ℕ}
    (hk : k ∈ admissibleSparsitySet l) :
    sparsityRatio l k ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [mem_admissibleSparsitySet_iff] at hk
  rcases hk with ⟨hk1, hkl⟩
  have hk_pos : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hl_pos : (0 : ℝ) < l := by linarith
  rw [sparsityRatio_def, Set.mem_Ioo]
  refine ⟨div_pos hk_pos hl_pos, ?_⟩
  rw [div_lt_iff₀ hl_pos]
  linarith

/-- Ratio $\sigma_{\mathrm{after}} / \sigma_{\mathrm{before}}$ of the post-inoculation to
pre-inoculation averaged standard deviation of the optimal sparsity level $k$. -/
noncomputable def stdDevRatio (σAfter σBefore : ℝ) : ℝ := σAfter / σBefore

theorem stdDevRatio_def (σAfter σBefore : ℝ) :
    stdDevRatio σAfter σBefore = σAfter / σBefore := by rfl

/-- For $\sigma_{\mathrm{before}} > 0$, the post-to-pre inoculation standard deviation ratio
strictly exceeds $1$ if and only if $\sigma_{\mathrm{before}} < \sigma_{\mathrm{after}}$. -/
@[simp, grind =]
theorem one_lt_stdDevRatio_iff {σAfter σBefore : ℝ} (hBefore : 0 < σBefore) :
    1 < stdDevRatio σAfter σBefore ↔ σBefore < σAfter := by
  rw [stdDevRatio_def, one_lt_div hBefore]

/-- For $\sigma_{\mathrm{before}} > 0$, the post-to-pre inoculation standard deviation ratio equals
$1$ if and only if $\sigma_{\mathrm{after}} = \sigma_{\mathrm{before}}$. -/
theorem stdDevRatio_eq_one_iff {σAfter σBefore : ℝ} (hBefore : 0 < σBefore) :
    stdDevRatio σAfter σBefore = 1 ↔ σAfter = σBefore := by
  rw [stdDevRatio_def, div_eq_one_iff_eq hBefore.ne']

/-- For $\sigma_{\mathrm{after}} > 0$ and $\sigma_{\mathrm{before}} > 0$, the standard deviation
ratio is strictly positive. -/
theorem stdDevRatio_pos {σAfter σBefore : ℝ} (hAfter : 0 < σAfter) (hBefore : 0 < σBefore) :
    0 < stdDevRatio σAfter σBefore := by
  rw [stdDevRatio_def]
  exact div_pos hAfter hBefore

/-! ### 2. Training Dictionary $\mathcal{D}$ and Typical Encoder Codelength $L_t$ -/

/-- Learned dictionary entry $d \in \mathcal{D}$ from a training-data segment of length $l$,
storing the selected sparsity level $k_d$ and the finset of $k_d$ non-zero wavelet coefficient
indices. -/
@[ext]
structure DictionaryEntry (l : ℕ) where
  /-- Number of non-zero wavelet coefficients $k_d$ for the dictionary atom. -/
  k_d : ℕ
  /-- Finset of $k_d$ selected non-zero wavelet coefficient indices. -/
  support : Finset (Fin l)
  /-- The support index set has cardinality $k_d$. -/
  card_support : support.card = k_d
  deriving DecidableEq

/-- The sparsity level $k_d$ of any dictionary entry in `DictionaryEntry l` is at most the segment
length $l$. -/
theorem DictionaryEntry.k_d_le_length {l : ℕ} (d : DictionaryEntry l) : d.k_d ≤ l := by
  rw [← d.card_support]
  simpa using d.support.card_le_univ

/-- Canonical constructor building a `DictionaryEntry l` from any support index finset
$S \subseteq \{0, \ldots, l - 1\}$. -/
def entryOfSupport {l : ℕ} (S : Finset (Fin l)) : DictionaryEntry l :=
  ⟨S.card, S, rfl⟩

theorem entryOfSupport_def {l : ℕ} (S : Finset (Fin l)) :
    entryOfSupport S = ⟨S.card, S, rfl⟩ := by rfl

@[simp, grind =]
theorem entryOfSupport_k_d {l : ℕ} (S : Finset (Fin l)) :
    (entryOfSupport S).k_d = S.card := by rfl

@[simp, grind =]
theorem entryOfSupport_support {l : ℕ} (S : Finset (Fin l)) :
    (entryOfSupport S).support = S := by rfl

/-- Dictionary entry extracted from a training segment
$\mathbf{x}_{\mathrm{train}} \in \mathbb{R}^l$ at sparsity level $k$ by selecting the $k$ wavelet
coefficient indices of $\mathbf{W}\mathbf{x}_{\mathrm{train}}$ with largest magnitude. -/
noncomputable def trainSegmentEntry {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (xTrain : EuclideanSpace ℝ (Fin l)) (k : ℕ) : DictionaryEntry l :=
  entryOfSupport (largestMagIndices (waveletCoeffs W xTrain) k)

theorem trainSegmentEntry_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (xTrain : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    trainSegmentEntry W xTrain k =
      entryOfSupport (largestMagIndices (waveletCoeffs W xTrain) k) := by rfl

@[simp, grind =]
theorem trainSegmentEntry_support {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (xTrain : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    (trainSegmentEntry W xTrain k).support = largestMagIndices (waveletCoeffs W xTrain) k := by rfl

@[simp, grind =]
theorem trainSegmentEntry_k_d {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (xTrain : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    (trainSegmentEntry W xTrain k).k_d =
      (largestMagIndices (waveletCoeffs W xTrain) k).card := by rfl

/-- Typical-encoder bit objective
$\frac{5}{2}k_d + \frac{k_d}{2}\log_2 l +
\frac{l}{2}\log_2\|\nabla^{(l-k_d)}\mathbf{W}\mathbf{x}\|^2$
evaluated at a dictionary atom $d \in \mathcal{D}$ on a test segment
$\mathbf{x} \in \mathbb{R}^l$. -/
noncomputable def typicalEntryObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) : ℝ :=
  (5 / 2 : ℝ) * d.k_d + ((d.k_d : ℝ) / 2) * log2 l +
    ((l : ℝ) / 2) * log2 (‖keepSmallest (l - d.k_d) (waveletCoeffs W x)‖ ^ 2)

/-- Typical-encoder total codelength
$L_t = \min_{d \in \mathcal{D}} \left\{\frac{5}{2}k_d + \frac{k_d}{2}\log_2 l +
\frac{l}{2}\log_2\|\nabla^{(l-k_d)}\mathbf{W}\mathbf{x}\|^2\right\} +
\log_2|\mathcal{D}| + \frac{l}{2}\log_2\frac{2\pi}{l} + \frac{l}{2\ln 2}$
over a nonempty finite training dictionary $\mathcal{D}$. -/
noncomputable def typicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty) : ℝ :=
  D.inf' hD (typicalEntryObjective W x) + log2 D.card +
    ((l : ℝ) / 2) * log2 (2 * Real.pi / l) + (l : ℝ) / (2 * Real.log 2)

theorem typicalEntryObjective_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) :
    typicalEntryObjective W x d =
      (5 / 2 : ℝ) * d.k_d + ((d.k_d : ℝ) / 2) * log2 l +
        ((l : ℝ) / 2) * log2 (‖keepSmallest (l - d.k_d) (waveletCoeffs W x)‖ ^ 2) := by rfl

theorem typicalCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty) :
    typicalCodelength W x D hD =
      D.inf' hD (typicalEntryObjective W x) + log2 D.card +
        ((l : ℝ) / 2) * log2 (2 * Real.pi / l) + (l : ℝ) / (2 * Real.log 2) := by rfl

/-- The parameter-complexity portion of `typicalEntryObjective` equals the parameter-independent
MDL parameter codelength `paramCodelengthIndep d.k_d l`. -/
theorem typicalEntryObjective_eq_paramCodelengthIndep_add {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) :
    typicalEntryObjective W x d =
      paramCodelengthIndep d.k_d l +
        ((l : ℝ) / 2) * log2 (‖keepSmallest (l - d.k_d) (waveletCoeffs W x)‖ ^ 2) := by
  rw [typicalEntryObjective_def, paramCodelengthIndep_def]

/-- The universal sparse MDL objective at sparsity $k_d$ decomposes into the training-dictionary
typical entry objective plus the support-location entropy term $l H(k_d / l)$ that the typical
encoder replaces by the dictionary index cost $\log_2 |\mathcal{D}|$. -/
theorem sparseMDLObjective_eq_typicalEntryObjective_add_entropy {l : ℕ}
    (W : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) :
    sparseMDLObjective W x d.k_d =
      typicalEntryObjective W x d + (l : ℝ) * binaryEntropyBits ((d.k_d : ℝ) / l) := by
  rw [sparseMDLObjective_def, typicalEntryObjective_def]
  ring

/-- For any dictionary entry $d$, the typical entry objective is at most the universal sparse MDL
objective at sparsity $k_d$, since the binary entropy term $l H(k_d / l)$ is nonnegative. -/
theorem typicalEntryObjective_le_sparseMDLObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) :
    typicalEntryObjective W x d ≤ sparseMDLObjective W x d.k_d := by
  rw [sparseMDLObjective_eq_typicalEntryObjective_add_entropy]
  have hkd : (d.k_d : ℝ) ≤ l := by exact_mod_cast d.k_d_le_length
  have hp0 : 0 ≤ (d.k_d : ℝ) / l := by positivity
  have hp1 : (d.k_d : ℝ) / l ≤ 1 := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · exact div_le_one_of_le₀ hkd (by positivity)
  have hent : 0 ≤ (l : ℝ) * binaryEntropyBits ((d.k_d : ℝ) / l) :=
    mul_nonneg (by positivity) (binaryEntropyBits_nonneg hp0 hp1)
  linarith

/-- For every atom $d \in \mathcal{D}$ in a nonempty dictionary, the typical codelength $L_t$ is at
most the codelength achieved by encoding with $d$. -/
theorem typicalCodelength_le_of_mem {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) {D : Finset (DictionaryEntry l)} (hD : D.Nonempty)
    {d : DictionaryEntry l} (hd : d ∈ D) :
    typicalCodelength W x D hD ≤
      typicalEntryObjective W x d + log2 D.card +
        ((l : ℝ) / 2) * log2 (2 * Real.pi / l) + (l : ℝ) / (2 * Real.log 2) := by
  rw [typicalCodelength_def]
  have hinf : D.inf' hD (typicalEntryObjective W x) ≤ typicalEntryObjective W x d :=
    Finset.inf'_le (typicalEntryObjective W x) hd
  linarith

/-- In any nonempty finite dictionary $\mathcal{D}$, there exists an optimal atom
$d \in \mathcal{D}$ attaining the minimum in the typical codelength $L_t$. -/
theorem exists_mem_dictionary_achieving_typicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) {D : Finset (DictionaryEntry l)} (hD : D.Nonempty) :
    ∃ d ∈ D,
      typicalCodelength W x D hD =
        typicalEntryObjective W x d + log2 D.card +
          ((l : ℝ) / 2) * log2 (2 * Real.pi / l) + (l : ℝ) / (2 * Real.log 2) := by
  obtain ⟨d, hd, hmin⟩ := Finset.exists_mem_eq_inf' hD (typicalEntryObjective W x)
  refine ⟨d, hd, ?_⟩
  rw [typicalCodelength_def, hmin]

/-- Enlarging the training dictionary $\mathcal{D}_1 \subseteq \mathcal{D}_2$ monotonically reduces
(or preserves) the minimum typical entry objective across the dictionary. -/
theorem inf_typicalEntryObjective_antitone {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) {D₁ D₂ : Finset (DictionaryEntry l)}
    (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty) (hsub : D₁ ⊆ D₂) :
    D₂.inf' hD₂ (typicalEntryObjective W x) ≤ D₁.inf' hD₁ (typicalEntryObjective W x) :=
  Finset.inf'_mono (typicalEntryObjective W x) hsub hD₁

/-- For a singleton training dictionary $\mathcal{D} = \{d\}$, the dictionary index cost
$\log_2|\mathcal{D}|$ vanishes and $L_t$ reduces to the single atom's objective plus the Gaussian
normalization constants. -/
@[simp]
theorem typicalCodelength_singleton {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (d : DictionaryEntry l) :
    typicalCodelength W x {d} (Finset.singleton_nonempty d) =
      typicalEntryObjective W x d +
        ((l : ℝ) / 2) * log2 (2 * Real.pi / l) + (l : ℝ) / (2 * Real.log 2) := by
  rw [typicalCodelength_def, Finset.inf'_singleton, Finset.card_singleton, Nat.cast_one, log2_one,
    add_zero]

/-! ### 3. Atypical Encoder Codelengths $L_a$, $L'_a$, and Anomaly Detection Criteria -/

/-- Universal atypical-encoder codelength
$L_a = \min_{1 \le k < l/2} J(k) + \frac{5}{2} + 3\log_2 l + \frac{l}{2}\log_2\frac{2\pi}{l} +
\frac{l}{2\ln 2} + \log_2\frac{\pi}{8} + \tau$,
incorporating the extra $\log_2 l + \tau$ penalty for unknown anomaly start and end points. -/
noncomputable def atypicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) : ℝ :=
  minSparseMDLObjective W x h +
    (5 / 2 + 3 * log2 l + ((l : ℝ) / 2) * log2 (2 * Real.pi / l) +
      (l : ℝ) / (2 * Real.log 2) + log2 (Real.pi / 8) + τ)

/-- Threshold-shifted atypical codelength $L'_a = L_a - \tau$. -/
noncomputable def reducedAtypicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) : ℝ :=
  atypicalCodelength W x h τ - τ

theorem atypicalCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    atypicalCodelength W x h τ =
      minSparseMDLObjective W x h +
        (5 / 2 + 3 * log2 l + ((l : ℝ) / 2) * log2 (2 * Real.pi / l) +
          (l : ℝ) / (2 * Real.log 2) + log2 (Real.pi / 8) + τ) := by rfl

theorem reducedAtypicalCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    reducedAtypicalCodelength W x h τ = atypicalCodelength W x h τ - τ := by rfl

/-- The atypical codelength $L_a$ equals the optimal sparse MDL codelength $L$ plus the
subsequence boundary penalty $\log_2 l + \tau$. -/
theorem atypicalCodelength_eq_optimalSparseCodelength_add {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    atypicalCodelength W x h τ = optimalSparseCodelength W x h + log2 l + τ := by
  rw [atypicalCodelength_def, optimalSparseCodelength_def, sparseMDLConstant_def]
  ring

/-- The reduced atypical codelength $L'_a = L_a - \tau$ equals the optimal sparse MDL codelength
$L$ plus $\log_2 l$. -/
theorem reducedAtypicalCodelength_eq_optimalSparseCodelength_add {l : ℕ}
    (W : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l))
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    reducedAtypicalCodelength W x h τ = optimalSparseCodelength W x h + log2 l := by
  rw [reducedAtypicalCodelength_def, atypicalCodelength_eq_optimalSparseCodelength_add]
  ring

/-- The reduced atypical codelength $L'_a = L_a - \tau$ is independent of the detection threshold
hyperparameter $\tau$. -/
theorem reducedAtypicalCodelength_indep_threshold {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) (τ₁ τ₂ : ℝ) :
    reducedAtypicalCodelength W x h τ₁ = reducedAtypicalCodelength W x h τ₂ := by
  rw [reducedAtypicalCodelength_eq_optimalSparseCodelength_add,
    reducedAtypicalCodelength_eq_optimalSparseCodelength_add]

/-- In the codelength difference $L'_a - L_t$, the common Gaussian normalization terms
$\frac{l}{2}\log_2\frac{2\pi}{l} + \frac{l}{2\ln 2}$ cancel identically. -/
theorem reducedAtypicalCodelength_sub_typicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    reducedAtypicalCodelength W x h τ - typicalCodelength W x D hD =
      minSparseMDLObjective W x h - D.inf' hD (typicalEntryObjective W x) +
        5 / 2 + 3 * log2 l + log2 (Real.pi / 8) - log2 D.card := by
  rw [reducedAtypicalCodelength_def, atypicalCodelength_def, typicalCodelength_def]
  ring

/-- Threshold anomaly detection criterion $L'_a - L_t > \tau$ from the experimental atypicality
detector. -/
def IsDetectedAnomaly {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) : Prop :=
  reducedAtypicalCodelength W x h τ - typicalCodelength W x D hD > τ

/-- Fundamental atypicality criterion $L_a < L_t$, holding when a data segment is described with
strictly fewer bits by the universal atypical encoder than by the training-dictionary typical
encoder. -/
def IsShorterAtypicalCode {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) : Prop :=
  atypicalCodelength W x h τ < typicalCodelength W x D hD

theorem isDetectedAnomaly_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsDetectedAnomaly W x D hD h τ =
      (reducedAtypicalCodelength W x h τ - typicalCodelength W x D hD > τ) := by rfl

theorem isShorterAtypicalCode_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsShorterAtypicalCode W x D hD h τ =
      (atypicalCodelength W x h τ < typicalCodelength W x D hD) := by rfl

@[simp, grind =]
theorem isDetectedAnomaly_iff {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsDetectedAnomaly W x D hD h τ ↔
      reducedAtypicalCodelength W x h τ - typicalCodelength W x D hD > τ := by rfl

@[simp, grind =]
theorem isShorterAtypicalCode_iff {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsShorterAtypicalCode W x D hD h τ ↔
      atypicalCodelength W x h τ < typicalCodelength W x D hD := by rfl

/-- Characterization of `IsDetectedAnomaly` in terms of the unshifted atypical codelength $L_a$:
$L'_a - L_t > \tau \iff L_a - L_t > 2\tau$. -/
theorem isDetectedAnomaly_iff_atypicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsDetectedAnomaly W x D hD h τ ↔
      atypicalCodelength W x h τ - typicalCodelength W x D hD > 2 * τ := by
  rw [isDetectedAnomaly_def, reducedAtypicalCodelength_def]
  constructor <;> intro h1 <;> linarith

/-- Characterization of `IsDetectedAnomaly` directly in terms of the optimal sparse MDL codelength
$L$: $L'_a - L_t > \tau \iff L + \log_2 l - L_t > \tau$. -/
theorem isDetectedAnomaly_iff_optimalSparseCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsDetectedAnomaly W x D hD h τ ↔
      optimalSparseCodelength W x h + log2 l - typicalCodelength W x D hD > τ := by
  rw [isDetectedAnomaly_def, reducedAtypicalCodelength_eq_optimalSparseCodelength_add]

/-- Characterization of `IsShorterAtypicalCode` in terms of the reduced atypical codelength
$L'_a$: $L_a < L_t \iff L_t - L'_a > \tau$. -/
theorem isShorterAtypicalCode_iff_reducedAtypicalCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (D : Finset (DictionaryEntry l)) (hD : D.Nonempty)
    (h : (admissibleSparsitySet l).Nonempty) (τ : ℝ) :
    IsShorterAtypicalCode W x D hD h τ ↔
      typicalCodelength W x D hD - reducedAtypicalCodelength W x h τ > τ := by
  rw [isShorterAtypicalCode_def, reducedAtypicalCodelength_def]
  constructor <;> intro h1 <;> linarith

/-- Lowering the detection threshold $\tau_1 \le \tau_2$ preserves anomaly detection under
`IsDetectedAnomaly`. -/
theorem IsDetectedAnomaly.of_le_threshold {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x : EuclideanSpace ℝ (Fin l)} {D : Finset (DictionaryEntry l)} {hD : D.Nonempty}
    {h : (admissibleSparsitySet l).Nonempty} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hanom : IsDetectedAnomaly W x D hD h τ₂) :
    IsDetectedAnomaly W x D hD h τ₁ := by
  rw [isDetectedAnomaly_iff_optimalSparseCodelength] at hanom ⊢
  linarith

/-- Lowering the penalty threshold $\tau_1 \le \tau_2$ preserves `IsShorterAtypicalCode`. -/
theorem IsShorterAtypicalCode.of_le_threshold {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x : EuclideanSpace ℝ (Fin l)} {D : Finset (DictionaryEntry l)} {hD : D.Nonempty}
    {h : (admissibleSparsitySet l).Nonempty} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hshort : IsShorterAtypicalCode W x D hD h τ₂) :
    IsShorterAtypicalCode W x D hD h τ₁ := by
  rw [isShorterAtypicalCode_def, atypicalCodelength_eq_optimalSparseCodelength_add] at hshort ⊢
  linarith

/-! ### 4. Concrete Intended-Domain Non-Vacuity & Benchmark Witnesses on Dyadic Wavelet Space
($l = 4 = 2^2$) -/

/-- For the dyadic block length $l = 4 = 2^2$, the admissible sparsity set
$\{k \in \mathbb{N} : 1 \le k < 4/2\}$ is the singleton $\{1\}$. -/
theorem admissibleSparsitySet_four : admissibleSparsitySet 4 = {1} := by
  have heven : Even 4 := ⟨2, rfl⟩
  rw [admissibleSparsitySet_eq_Ico_of_even heven]
  rfl

/-- The admissible sparsity set for $l = 4$ is nonempty. -/
theorem admissibleSparsitySet_four_nonempty : (admissibleSparsitySet 4).Nonempty := by
  rw [admissibleSparsitySet_four]
  exact Finset.singleton_nonempty 1

/-- Concrete $4 \times 4$ orthonormal Walsh-Hadamard wavelet matrix on $\mathbb{R}^4$ with first
row equal to the constant scaling filter $(1/2, 1/2, 1/2, 1/2)$ and remaining rows equal to
zero-mean detail filters. -/
noncomputable def benchmarkOrthoMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- The $4 \times 4$ Walsh-Hadamard wavelet matrix `benchmarkOrthoMatrix4` is symmetric. -/
theorem benchmarkOrthoMatrix4_transpose :
    benchmarkOrthoMatrix4.transpose = benchmarkOrthoMatrix4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The $4 \times 4$ Walsh-Hadamard wavelet matrix `benchmarkOrthoMatrix4` is a genuine
non-identity transform ($\mathbf{W} \neq \mathbf{I}$). -/
theorem benchmarkOrthoMatrix4_ne_one : benchmarkOrthoMatrix4 ≠ 1 := by
  intro h
  have h00 : benchmarkOrthoMatrix4 0 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 := by rw [h]
  change (1 / 2 : ℝ) = 1 at h00
  norm_num at h00

/-- The $4 \times 4$ Walsh-Hadamard wavelet matrix `benchmarkOrthoMatrix4` belongs to the
orthogonal group $O(4)$. -/
theorem benchmarkOrthoMatrix4_mem_orthogonalGroup :
    benchmarkOrthoMatrix4 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  have hmul : benchmarkOrthoMatrix4 * benchmarkOrthoMatrix4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkOrthoMatrix4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  change benchmarkOrthoMatrix4 * benchmarkOrthoMatrix4.transpose = 1
  rw [benchmarkOrthoMatrix4_transpose, hmul]

/-- Concrete wavelet coefficient vector $\boldsymbol{\alpha} = (1, 2, 3, 4)^T \in \mathbb{R}^4$
with four distinct strictly positive coefficient magnitudes. -/
noncomputable def benchmarkCoeffs4 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 2, 3, 4]

/-- Concrete time-domain signal $\mathbf{x} = \mathbf{W}^T\boldsymbol{\alpha} \in \mathbb{R}^4$
whose forward wavelet transform under `benchmarkOrthoMatrix4` is `benchmarkCoeffs4`. -/
noncomputable def benchmarkSignal4 : EuclideanSpace ℝ (Fin 4) :=
  waveletRecon benchmarkOrthoMatrix4 benchmarkCoeffs4

/-- Forward wavelet transform of `benchmarkSignal4` under `benchmarkOrthoMatrix4` recovers
`benchmarkCoeffs4`. -/
@[simp]
theorem waveletCoeffs_benchmarkSignal4 :
    waveletCoeffs benchmarkOrthoMatrix4 benchmarkSignal4 = benchmarkCoeffs4 :=
  waveletCoeffs_waveletRecon benchmarkOrthoMatrix4_mem_orthogonalGroup benchmarkCoeffs4

/-- Every wavelet coefficient of `benchmarkCoeffs4` is nonzero, so its support finset is all of
`Fin 4`. -/
theorem supportFinset_benchmarkCoeffs4 :
    supportFinset benchmarkCoeffs4 = Finset.univ := by
  ext i
  rw [mem_supportFinset_iff]
  simp only [Finset.mem_univ, iff_true]
  fin_cases i <;> simp [benchmarkCoeffs4]

/-- The exact $\ell_0$ sparsity norm of `benchmarkCoeffs4` equals $4$. -/
@[simp]
theorem l0Norm_benchmarkCoeffs4 : l0Norm benchmarkCoeffs4 = 4 := by
  rw [l0Norm_def, supportFinset_benchmarkCoeffs4, Finset.card_univ, Fintype.card_fin]

/-- Coordinate $0$ of `benchmarkCoeffs4` has the strictly smallest magnitude ($1 < 2 < 3 < 4$),
so its magnitude rank is $0$. -/
theorem magRank_benchmarkCoeffs4_zero : magRank benchmarkCoeffs4 0 = 0 := by
  classical
  rw [magRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  rw [magStrictLt_def]
  fin_cases j <;> simp [benchmarkCoeffs4]

/-- Retaining the $4 - k$ smallest-magnitude wavelet coefficients of `benchmarkCoeffs4` for any
$k \in \mathrm{admissibleSparsitySet}(4)$ yields a nonzero residual vector. -/
theorem keepSmallest_benchmarkCoeffs4_ne_zero {k : ℕ} (hk : k ∈ admissibleSparsitySet 4) :
    keepSmallest (4 - k) benchmarkCoeffs4 ≠ 0 := by
  rw [admissibleSparsitySet_four, Finset.mem_singleton] at hk
  subst hk
  intro hzero
  have h0 : keepSmallest (4 - 1) benchmarkCoeffs4 0 = (0 : EuclideanSpace ℝ (Fin 4)) 0 := by
    rw [hzero]
  rw [keepSmallest_apply, magRank_benchmarkCoeffs4_zero] at h0
  change (if (0 : ℕ) < 3 then (1 : ℝ) else 0) = 0 at h0
  norm_num at h0

/-- Concrete learned dictionary entry on $\mathbb{R}^4$ selecting the top-magnitude wavelet index
$\{3\}$ with sparsity level $k_d = 1$. -/
def benchmarkEntry4 : DictionaryEntry 4 :=
  entryOfSupport {3}

@[simp]
theorem benchmarkEntry4_k_d : benchmarkEntry4.k_d = 1 := by
  simp [benchmarkEntry4]

/-- Concrete nonempty training dictionary $\mathcal{D} = \{\mathrm{benchmarkEntry4}\}$ on
$\mathbb{R}^4$. -/
def benchmarkDictionary4 : Finset (DictionaryEntry 4) :=
  {benchmarkEntry4}

theorem benchmarkDictionary4_nonempty : benchmarkDictionary4.Nonempty :=
  Finset.singleton_nonempty benchmarkEntry4

/-- Every entry in `benchmarkDictionary4` has an admissible sparsity level
$k_d \in \mathrm{admissibleSparsitySet}(4)$. -/
theorem benchmarkDictionary4_k_d_mem_admissibleSparsitySet :
    ∀ d ∈ benchmarkDictionary4, d.k_d ∈ admissibleSparsitySet 4 := by
  intro d hd
  rw [benchmarkDictionary4, Finset.mem_singleton] at hd
  subst hd
  rw [benchmarkEntry4_k_d, admissibleSparsitySet_four, Finset.mem_singleton]

/-- Joint intended-domain non-vacuity witness on dyadic wavelet space ($l = 4 = 2^2$): there exist
a non-identity orthonormal wavelet matrix $\mathbf{W} \in O(4)$, a signal
$\mathbf{x} \in \mathbb{R}^4$ with full wavelet support $\|\mathbf{W}\mathbf{x}\|_0 = 4$ and
non-vanishing smallest-magnitude residuals $\nabla^{(4-k)}\mathbf{W}\mathbf{x} \neq \mathbf{0}$ for
all admissible $k$, and a nonempty training dictionary $\mathcal{D}$ of admissible sparsity
atoms. -/
theorem exists_intended_domain_dyadic_sparse_mdl_witness :
    ∃ (W : Matrix (Fin 4) (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4))
      (D : Finset (DictionaryEntry 4)),
      IsDyadicLength 4 ∧
      W ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      W ≠ 1 ∧
      (admissibleSparsitySet 4).Nonempty ∧
      (∀ k ∈ admissibleSparsitySet 4, keepSmallest (4 - k) (waveletCoeffs W x) ≠ 0) ∧
      l0Norm (waveletCoeffs W x) = 4 ∧
      D.Nonempty ∧
      (∀ d ∈ D, d.k_d ∈ admissibleSparsitySet 4) := by
  refine ⟨benchmarkOrthoMatrix4, benchmarkSignal4, benchmarkDictionary4, isDyadicLength_four,
    benchmarkOrthoMatrix4_mem_orthogonalGroup, benchmarkOrthoMatrix4_ne_one,
    admissibleSparsitySet_four_nonempty, ?_, ?_, benchmarkDictionary4_nonempty,
    benchmarkDictionary4_k_d_mem_admissibleSparsitySet⟩
  · intro k hk
    rw [waveletCoeffs_benchmarkSignal4]
    exact keepSmallest_benchmarkCoeffs4_ne_zero hk
  · rw [waveletCoeffs_benchmarkSignal4, l0Norm_benchmarkCoeffs4]

/-- Both anomaly-detection predicates `IsDetectedAnomaly` and `IsShorterAtypicalCode` are
satisfiable on the concrete dyadic benchmark witness $(\mathbf{W}, \mathbf{x}, \mathcal{D})$ for
appropriate threshold settings $\tau$. -/
theorem exists_threshold_isDetectedAnomaly_and_isShorterAtypicalCode_benchmark4 :
    (∃ τ : ℝ,
      IsDetectedAnomaly benchmarkOrthoMatrix4 benchmarkSignal4 benchmarkDictionary4
        benchmarkDictionary4_nonempty admissibleSparsitySet_four_nonempty τ) ∧
    (∃ τ : ℝ,
      IsShorterAtypicalCode benchmarkOrthoMatrix4 benchmarkSignal4 benchmarkDictionary4
        benchmarkDictionary4_nonempty admissibleSparsitySet_four_nonempty τ) := by
  constructor
  · refine ⟨reducedAtypicalCodelength benchmarkOrthoMatrix4 benchmarkSignal4
        admissibleSparsitySet_four_nonempty 0 -
      typicalCodelength benchmarkOrthoMatrix4 benchmarkSignal4 benchmarkDictionary4
        benchmarkDictionary4_nonempty - 1, ?_⟩
    rw [isDetectedAnomaly_def,
      reducedAtypicalCodelength_indep_threshold _ _ _ _ 0]
    linarith
  · refine ⟨typicalCodelength benchmarkOrthoMatrix4 benchmarkSignal4 benchmarkDictionary4
        benchmarkDictionary4_nonempty -
      optimalSparseCodelength benchmarkOrthoMatrix4 benchmarkSignal4
        admissibleSparsitySet_four_nonempty - log2 (4 : ℕ) - 1, ?_⟩
    rw [isShorterAtypicalCode_def, atypicalCodelength_eq_optimalSparseCodelength_add]
    linarith

end Papers.arxiv_2103_08765
