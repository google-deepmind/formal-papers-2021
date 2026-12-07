module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Papers.arxiv_2106_03880.Defs
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Int.Interval
import Mathlib.Data.Sym.Card

/-!
# Encoding-Dependent Frequency Counting Bounds for Parametrized Quantum Circuits

Section 6 frequency-counting bounds under standard Lean axioms (`prod_le_mean_pow`,
`sum_rpow_div_le`, `sum_pow_div_le`, sumset factorization, Pauli, half-Pauli, $\kappa$-local with
saturation/counterexample, repeated Hamiltonians, repeated $\kappa$-local, and Table 1).

## Source correspondence

- `draft.tex` Section 6 (``, lines 1152–1258,
  ``, ``).
-/

public section
namespace Papers.arxiv_2106_03880
open scoped Pointwise Matrix MatrixGroups

/-! ### Arithmetic-Geometric Mean and Superadditivity Inequalities -/

/-- Uniform AM-GM inequality $\prod_{i=1}^d a_i \le (\frac{1}{d}\sum_i a_i)^d$. -/
theorem prod_le_mean_pow {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) (ha : ∀ i : Fin d, 0 ≤ a i) :
    (∏ i : Fin d, a i) ≤ ((∑ i : Fin d, a i) / (d : ℝ)) ^ d := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / d) a
    (fun _ _ ↦ by positivity) (by simp [div_eq_mul_inv, hdR.ne']) (fun i _ ↦ ha i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) hgm d
  have hlhs : (∏ i : Fin d, a i ^ ((1 : ℝ) / d)) ^ d = ∏ i : Fin d, a i := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), one_div_mul_cancel hdR.ne', Real.rpow_one]
  rwa [hlhs, ← Finset.mul_sum, one_div_mul_eq_div] at hpow

/-- Normalized $\ell_q$-superadditivity
$\frac{1}{d}\sum_i a_i^q \le \frac{1}{d}(\sum_i a_i)^q$. -/
theorem sum_rpow_div_le {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) (ha : ∀ i : Fin d, 0 ≤ a i)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑ i : Fin d, a i ^ q) / (d : ℝ) ≤ ((∑ i : Fin d, a i) ^ q) / (d : ℝ) :=
  (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd)).mpr <| by
    have hs : ∀ s : Finset (Fin d), (∑ i ∈ s, a i ^ q) ≤ (∑ i ∈ s, a i) ^ q := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [Real.rpow_nonneg le_rfl q]
      | cons j t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (add_le_add_right ih _).trans
          (Real.add_rpow_le_rpow_add (ha j) (Finset.sum_nonneg fun i _ ↦ ha i) hq)
    exact hs Finset.univ

/-- Natural-exponent superadditivity $\frac{1}{d}\sum_i a_i^q \le \frac{1}{d}(\sum_i a_i)^q$. -/
theorem sum_pow_div_le {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) (ha : ∀ i : Fin d, 0 ≤ a i)
    {q : ℕ} (hq : 1 ≤ q) :
    (∑ i : Fin d, a i ^ q) / (d : ℝ) ≤ ((∑ i : Fin d, a i) ^ q) / (d : ℝ) := by
  simpa [Real.rpow_natCast] using sum_rpow_div_le hd a ha (Nat.one_le_cast.mpr hq)

/-! ### Coordinate Sumset Product Identity and Integer Spectrum Criterion -/

private lemma coordDiffs_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    [inst : DecidableEq ℝ] (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    𝒟.coordDiffs i = ((𝒟.gates i).map (fun H ↦ eigenvalueDiffs H.2)).sum := by
  have h : Classical.decEq ℝ = inst := Subsingleton.elim _ _; rw [𝒟.coordDiffs_def]; dsimp; rw [h]

/-- Cartesian product identity $\Omega(\mathcal{D}) = \prod_{i=1}^d \Delta^{(i)}$. -/
theorem EncodingStrategy.accessibleFreqs_eq_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (𝒟 : EncodingStrategy ι d) : 𝒟.accessibleFreqs = Fintype.piFinset 𝒟.coordDiffs := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  have hmem : ∀ (s : Finset (Fin d)) (ω : Fin d → ℝ),
      ω ∈ (∑ i ∈ s, 𝒟.coordFreqs i) ↔ (∀ i ∈ s, ω i ∈ 𝒟.coordDiffs i) ∧ ∀ i ∉ s, ω i = 0 := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro ω; simp [funext_iff]
    | cons a t hat ih =>
      intro ω; rw [Finset.sum_cons, Finset.mem_add]; constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨δ, hδ, rfl⟩ := 𝒟.mem_coordFreqs_iff.mp hu; obtain ⟨ht1, ht2⟩ := (ih v).mp hv
        refine ⟨fun i hi ↦ (Finset.mem_cons.mp hi).elim (fun h ↦ by subst h; simpa [ht2 _ hat]
          using hδ) (fun hit ↦ by
            simpa [Pi.single_eq_of_ne (fun h : i = a ↦ hat (h ▸ hit))] using ht1 i hit),
          fun i hi ↦ by simp [Pi.single_eq_of_ne (fun h : i = a ↦
            hi (h ▸ Finset.mem_cons_self a t)), ht2 i fun hit ↦ hi (Finset.mem_cons_of_mem hit)]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Pi.single a (ω a), 𝒟.mem_coordFreqs_iff.mpr ⟨_, h1 a (Finset.mem_cons_self _ _),
          rfl⟩, Function.update ω a 0, (ih _).mpr ⟨fun i hit ↦ ?_, fun i hn ↦ ?_⟩,
          funext fun i ↦ by by_cases hia : i = a <;> simp [hia]⟩
        · rw [Function.update_of_ne (fun (h : i = a) ↦ hat (h ▸ hit))]
          exact h1 i (Finset.mem_cons_of_mem hit)
        · by_cases hia : i = a
          · simp [hia]
          · rw [Function.update_of_ne hia]; exact h2 i fun h ↦ (Finset.mem_cons.mp h).elim hia hn
  rw [EncodingStrategy.accessibleFreqs_def]; dsimp only; rw [hdec]; ext ω
  simp [hmem, Fintype.mem_piFinset]

/-- Product cardinality identity $|\Omega(\mathcal{D})| = \prod_{i=1}^d |\Delta^{(i)}|$. -/
theorem EncodingStrategy.card_accessibleFreqs_eq_prod_coordDiffs {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (𝒟 : EncodingStrategy ι d) :
    𝒟.accessibleFreqs.card = ∏ i : Fin d, (𝒟.coordDiffs i).card := by
  rw [𝒟.accessibleFreqs_eq_piFinset, Fintype.card_piFinset]

/-- Product cardinality identity $|\Omega(\mathcal{D})| = \prod_{i=1}^d |\Omega^{(i)}|$. -/
theorem EncodingStrategy.card_accessibleFreqs_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (𝒟 : EncodingStrategy ι d) :
    𝒟.accessibleFreqs.card = ∏ i : Fin d, (𝒟.coordFreqs i).card :=
  𝒟.card_accessibleFreqs_eq_prod_coordDiffs.trans
    (Finset.prod_congr rfl fun i _ ↦ (𝒟.card_coordFreqs_eq_card_coordDiffs i).symm)

/-- Integer eigenvalue differences of gates imply $\Omega(\mathcal{D}) \subseteq \mathbb{Z}^d$. -/
theorem EncodingStrategy.isIntegerSpectrum_accessibleFreqs_of_gates {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (𝒟 : EncodingStrategy ι d)
    (hInt : ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, ∀ δ ∈ eigenvalueDiffs H.2, ∃ k : ℤ, δ = (k : ℝ)) :
    IsIntegerSpectrum 𝒟.accessibleFreqs := by
  classical
  have hsum : ∀ L : List (Finset ℝ), (∀ S ∈ L, ∀ δ ∈ S, ∃ k : ℤ, δ = (k : ℝ)) →
      ∀ x ∈ L.sum, ∃ k : ℤ, x = (k : ℝ) := fun L ↦ by
    induction L with
    | nil => intro _ x hx; rw [List.sum_nil, Finset.mem_zero] at hx; exact ⟨0, by simp [hx]⟩
    | cons S tl ih =>
      intro hL x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (by rwa [List.sum_cons] at hx)
      obtain ⟨k₁, rfl⟩ := hL S (by simp) u hu
      obtain ⟨k₂, rfl⟩ := ih (fun T hT ↦ hL T (List.mem_cons_of_mem S hT)) v hv
      exact ⟨k₁ + k₂, by push_cast; rfl⟩
  rw [isIntegerSpectrum_iff, 𝒟.accessibleFreqs_eq_piFinset]; intro ω hω i
  exact hsum _ (fun S hS δ hδ ↦ by
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hS; exact hInt i H hH δ hδ) _
    (by rw [← coordDiffs_eq_sum]; exact Fintype.mem_piFinset.mp hω i)

/-! ### Eigenvalue Helpers, Pauli Encodings, and Half-Pauli Encodings -/

private lemma eigenvectorBasis_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (a : ι) :
    (⇑(hH.eigenvectorBasis a) : ι → ℂ) ≠ 0 := fun h0 ↦ (zero_ne_one (α := ℝ)) <| by
  simpa [show hH.eigenvectorBasis a = 0 from by ext j; exact congrFun h0 j] using
    hH.eigenvectorBasis.orthonormal.1 a

private lemma exists_eigenvalue_eq_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {w : ι → ℂ} (hw : w ≠ 0) {μ : ℝ}
    (heig : H *ᵥ w = (μ : ℂ) • w) : ∃ s : ι, μ = hH.eigenvalues s := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hu : (star U) *ᵥ w ≠ 0 := fun h0 ↦ hw <| by
    have hU := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rw [← Matrix.one_mulVec w, ← hU, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hu; let e : ι → ℂ := ⇑(hH.eigenvectorBasis s)
  have hne : star e ⬝ᵥ w ≠ 0 := (by
    simp only [U, e, Matrix.star_eq_conjTranspose, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply] :
    star e ⬝ᵥ w = ((star U) *ᵥ w) s).trans_ne hs
  have h2 : star e ⬝ᵥ (H *ᵥ w) = (hH.eigenvalues s : ℂ) * (star e ⬝ᵥ w) := by
    have hHe : H *ᵥ e = (hH.eigenvalues s : ℂ) • e := by
      simpa [e, Complex.real_smul] using hH.mulVec_eigenvectorBasis s
    rw [Matrix.dotProduct_mulVec, show star e ᵥ* H = star e ᵥ* Hᴴ from congrArg (star e ᵥ* ·)
      hH.eq.symm, Matrix.vecMul_conjTranspose, star_star, hHe, star_smul, smul_dotProduct,
      RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
  have h1 : star e ⬝ᵥ (H *ᵥ w) = (μ : ℂ) * (star e ⬝ᵥ w) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  exact ⟨s, Complex.ofReal_injective (mul_right_cancel₀ hne (h1.symm.trans h2))⟩

/-- Every $n$-qubit Pauli tensor Hamiltonian squares to the identity: $H^2 = I$. -/
theorem IsPauliTensorHamiltonian.mul_self {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : IsPauliTensorHamiltonian H) :
    H * H = 1 := by
  obtain ⟨x, z, rfl⟩ := isPauliTensorHamiltonian_iff.mp hH
  rw [QuantumInformation.pauliNMat_mul]
  simp_rw [QuantumInformation.pauliMulPhase_self, Finset.sum_const_zero, add_zero, Bool.xor_self,
    QuantumInformation.pauliNMat_zero_false_false]

private lemma scaled_pauli_eigenvalueDiffs {n : ℕ} [DecidableEq ℝ] {x z : Fin n → Bool}
    {r : ℝ} (hr : 0 < r) {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hEq : H = (r : ℂ) • QuantumInformation.pauliNMat 0 x z) (hH : H.IsHermitian) :
    eigenvalueDiffs hH ⊆ {-2 * r, 0, 2 * r} ∧
    (QuantumInformation.pauliNMat 0 x z ≠ 1 → eigenvalueDiffs hH = {-2 * r, 0, 2 * r}) := by
  have heig : ∀ a : Fin n → Bool, hH.eigenvalues a = r ∨ hH.eigenvalues a = -r := fun a ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (eigenvectorBasis_ne_zero hH a)
    have hv : H *ᵥ (⇑(hH.eigenvectorBasis a)) =
        (hH.eigenvalues a : ℂ) • (⇑(hH.eigenvectorBasis a)) := by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis a
    have hsq : H * H = ((r ^ 2 : ℝ) : ℂ) • 1 := by
      rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, IsPauliTensorHamiltonian.mul_self
        (isPauliTensorHamiltonian_iff.mpr ⟨x, z, rfl⟩), ← sq, Complex.ofReal_pow]
    have hvv : ((r ^ 2 : ℝ) : ℂ) • (⇑(hH.eigenvectorBasis a)) =
        ((hH.eigenvalues a ^ 2 : ℝ) : ℂ) • (⇑(hH.eigenvectorBasis a)) := by
      calc ((r ^ 2 : ℝ) : ℂ) • (⇑(hH.eigenvectorBasis a))
          = (H * H) *ᵥ (⇑(hH.eigenvectorBasis a)) := by
            rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = ((hH.eigenvalues a ^ 2 : ℝ) : ℂ) • (⇑(hH.eigenvectorBasis a)) := by
            rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, ← sq,
              Complex.ofReal_pow]
    have hj2 : ((r ^ 2 : ℝ) : ℂ) = ((hH.eigenvalues a ^ 2 : ℝ) : ℂ) := by
      simpa [Pi.smul_apply, smul_eq_mul] using mul_right_cancel₀ hj (congrFun hvv j)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (Complex.ofReal_injective hj2).symm
  have hsub : eigenvalueDiffs hH ⊆ {-2 * r, 0, 2 * r} := fun δ hδ ↦ by
    obtain ⟨a, b, rfl⟩ := mem_eigenvalueDiffs_iff.mp hδ
    rcases heig a with ha | ha <;> rcases heig b with hb | hb <;>
      simp [ha, hb, show -r - r = -2 * r by ring, show r - -r = 2 * r by ring]
  refine ⟨hsub, fun hne ↦ Finset.Subset.antisymm hsub ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i = true ∨ z i = true := by
    by_contra! hall; apply hne
    rw [show x = fun _ ↦ false from funext fun i ↦ Bool.eq_false_iff.mpr (hall i).1,
      show z = fun _ ↦ false from funext fun i ↦ Bool.eq_false_iff.mpr (hall i).2,
      QuantumInformation.pauliNMat_zero_false_false]
  have hbit : (QuantumInformation.pauliBitMat (x i₀) (z i₀)).trace = 0 := by
    cases hx : x i₀ <;> cases hz : z i₀ <;> simp_all [QuantumInformation.pauliBitMat_false_true,
      QuantumInformation.pauliBitMat_true_false, QuantumInformation.pauliBitMat_true_true,
      QuantumInformation.pauliZMatC_def, QuantumInformation.pauliXMatC_def, Matrix.trace]
  have htrP : (QuantumInformation.pauliNMat 0 x z).trace = 0 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, QuantumInformation.pauliNMat_def,
      QuantumInformation.pauliPhase_zero, one_mul, ← Fintype.prod_sum fun j (b : Bool) ↦
        QuantumInformation.pauliBitMat (x j) (z j) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
      rwa [Fintype.sum_equiv finTwoEquiv.symm _
        (fun k ↦ QuantumInformation.pauliBitMat (x i₀) (z i₀) k k) (fun _ ↦ rfl)]
  have hsum : (∑ a : Fin n → Bool, hH.eigenvalues a) = 0 := Complex.ofReal_injective <| by
    have htr0 : H.trace = 0 := by rw [hEq, Matrix.trace_smul, htrP, smul_zero]
    simpa [htr0] using hH.trace_eq_sum_eigenvalues.symm
  have hcard : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ap, hap⟩ : ∃ a, hH.eigenvalues a = r := by_contra fun hall ↦ by
    push Not at hall
    have : ∑ a : Fin n → Bool, hH.eigenvalues a = -(Fintype.card (Fin n → Bool) : ℝ) * r := by
      simp [fun a ↦ (heig a).resolve_left (hall a)]
    nlinarith
  obtain ⟨an, han⟩ : ∃ b, hH.eigenvalues b = -r := by_contra fun hall ↦ by
    push Not at hall
    have : ∑ b : Fin n → Bool, hH.eigenvalues b = (Fintype.card (Fin n → Bool) : ℝ) * r := by
      simp [fun b ↦ (heig b).resolve_right (hall b)]
    nlinarith
  intro δ hδ; simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl <;> exact mem_eigenvalueDiffs_iff.mpr
    (by first | exact ⟨an, ap, by linarith⟩ | exact ⟨ap, ap, by linarith⟩ |
      exact ⟨ap, an, by linarith⟩)

/-- Every Pauli tensor Hamiltonian has eigenvalue differences in $\{-2, 0, 2\}$. -/
theorem eigenvalueDiffs_subset_of_isPauliTensorHamiltonian {n : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliTensorHamiltonian H)
    (hH : H.IsHermitian) : eigenvalueDiffs hH ⊆ {-2, 0, 2} := by
  obtain ⟨x, z, rfl⟩ := isPauliTensorHamiltonian_iff.mp hP
  simpa using (scaled_pauli_eigenvalueDiffs zero_lt_one (x := x) (z := z) (by simp) hH).1

/-- Every non-identity Pauli tensor Hamiltonian satisfies $\Delta(H) = \{-2, 0, 2\}$. -/
theorem eigenvalueDiffs_eq_of_isPauliTensorHamiltonian_of_ne_one {n : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsPauliTensorHamiltonian H)
    (hH : H.IsHermitian) (hne : H ≠ 1) : eigenvalueDiffs hH = {-2, 0, 2} := by
  obtain ⟨x, z, rfl⟩ := isPauliTensorHamiltonian_iff.mp hP
  simpa using (scaled_pauli_eigenvalueDiffs zero_lt_one (x := x) (z := z) (by simp) hH).2 hne

/-- Predicate stating $H = \frac{1}{2} \bigotimes_{k=1}^n P^{(k)}$ for Pauli operators. -/
def IsHalfPauliTensorHamiltonian {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ x z : Fin n → Bool, H = (1 / 2 : ℂ) • QuantumInformation.pauliNMat 0 x z
/-- Definitional expansion of `IsHalfPauliTensorHamiltonian`. -/
theorem isHalfPauliTensorHamiltonian_def {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsHalfPauliTensorHamiltonian H =
      ∃ x z : Fin n → Bool, H = (1 / 2 : ℂ) • QuantumInformation.pauliNMat 0 x z := by rfl
/-- Characterization of `IsHalfPauliTensorHamiltonian`. -/
@[simp] theorem isHalfPauliTensorHamiltonian_iff {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsHalfPauliTensorHamiltonian H ↔
      ∃ x z : Fin n → Bool, H = (1 / 2 : ℂ) • QuantumInformation.pauliNMat 0 x z := by rfl

/-- Every half-Pauli tensor Hamiltonian is Hermitian. -/
theorem IsHalfPauliTensorHamiltonian.isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : IsHalfPauliTensorHamiltonian H) :
    H.IsHermitian := by
  obtain ⟨x, z, rfl⟩ := isHalfPauliTensorHamiltonian_iff.mp hH
  change ((1 / 2 : ℂ) • QuantumInformation.pauliNMat 0 x z)ᴴ = _; simp

/-- Every half-Pauli tensor Hamiltonian has eigenvalue differences in $\{-1, 0, 1\}$. -/
theorem eigenvalueDiffs_subset_of_isHalfPauliTensorHamiltonian {n : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsHalfPauliTensorHamiltonian H)
    (hH : H.IsHermitian) : eigenvalueDiffs hH ⊆ {-1, 0, 1} := by
  obtain ⟨x, z, hEq⟩ := isHalfPauliTensorHamiltonian_iff.mp hP
  have h := (scaled_pauli_eigenvalueDiffs (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa using hEq) hH).1
  intro δ hδ; have hm := h hδ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; norm_num at hm; exact hm

/-- Every non-scalar half-Pauli tensor Hamiltonian satisfies $\Delta(H) = \{-1, 0, 1\}$. -/
theorem eigenvalueDiffs_eq_of_isHalfPauliTensorHamiltonian_of_ne {n : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : IsHalfPauliTensorHamiltonian H)
    (hH : H.IsHermitian) (hne : H ≠ (1 / 2 : ℂ) • 1) : eigenvalueDiffs hH = {-1, 0, 1} := by
  obtain ⟨x, z, hEq⟩ := isHalfPauliTensorHamiltonian_iff.mp hP
  have h := (scaled_pauli_eigenvalueDiffs (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa using hEq) hH).2 (fun h1 ↦ hne (by rw [hEq, h1]))
  ext δ; rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num

/-- Predicate stating every gate in $\mathcal{D}$ is a Pauli tensor Hamiltonian. -/
def EncodingStrategy.IsPauli {n d : ℕ} (𝒟 : EncodingStrategy (Fin n → Bool) d) : Prop :=
  ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsPauliTensorHamiltonian H.1
/-- Definitional expansion of `EncodingStrategy.IsPauli`. -/
theorem EncodingStrategy.isPauli_def {n d : ℕ} (𝒟 : EncodingStrategy (Fin n → Bool) d) :
    𝒟.IsPauli = ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsPauliTensorHamiltonian H.1 := by rfl
/-- Characterization of `EncodingStrategy.IsPauli`. -/
@[simp] theorem EncodingStrategy.isPauli_iff {n d : ℕ} {𝒟 : EncodingStrategy (Fin n → Bool) d} :
    𝒟.IsPauli ↔ ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsPauliTensorHamiltonian H.1 := by rfl

/-- Predicate stating every gate in $\mathcal{D}$ is a half-Pauli tensor Hamiltonian. -/
def EncodingStrategy.IsHalfPauli {n d : ℕ} (𝒟 : EncodingStrategy (Fin n → Bool) d) : Prop :=
  ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsHalfPauliTensorHamiltonian H.1
/-- Definitional expansion of `EncodingStrategy.IsHalfPauli`. -/
theorem EncodingStrategy.isHalfPauli_def {n d : ℕ} (𝒟 : EncodingStrategy (Fin n → Bool) d) :
    𝒟.IsHalfPauli = ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsHalfPauliTensorHamiltonian H.1 := by rfl
/-- Characterization of `EncodingStrategy.IsHalfPauli`. -/
@[simp] theorem EncodingStrategy.isHalfPauli_iff {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} :
    𝒟.IsHalfPauli ↔ ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsHalfPauliTensorHamiltonian H.1 := by rfl

private lemma card_coordFreqs_triple {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    [DecidableEq ℝ] (𝒟 : EncodingStrategy ι d) (i : Fin d) {c : ℝ} (hc : c ≠ 0)
    (hsub : ∀ H ∈ 𝒟.gates i, eigenvalueDiffs H.2 ⊆ {-c, 0, c}) :
    ((𝒟.coordFreqs i).card ≤ 2 * 𝒟.coordGateCount i + 1) ∧
    ((∀ H ∈ 𝒟.gates i, eigenvalueDiffs H.2 = {-c, 0, c}) →
      (𝒟.coordFreqs i).card = 2 * 𝒟.coordGateCount i + 1) := by
  let box (k : ℕ) : Finset ℝ :=
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun m : ℤ ↦ c * (m : ℝ))
  have hsubI : ∀ L : List (Finset ℝ), (∀ S ∈ L, S ⊆ {-c, 0, c}) → L.sum ⊆ box L.length := by
    intro L; induction L with
    | nil => intro _ x hx; simp only [List.sum_nil, Finset.mem_zero] at hx
             exact Finset.mem_image.mpr ⟨0, by simp, by simp [hx]⟩
    | cons S tl ih =>
      intro hL x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (by rwa [List.sum_cons] at hx)
      obtain ⟨k, hk, rfl⟩ :=
        Finset.mem_image.mp (ih (fun T hT ↦ hL T (List.mem_cons_of_mem S hT)) hv)
      rw [Finset.mem_Icc] at hk; rw [List.length_cons]
      have hSm := hL S (by simp) hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hSm
      rcases hSm with rfl | rfl | rfl <;> refine Finset.mem_image.mpr ?_
      · exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
      · exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
  rw [𝒟.card_coordFreqs_eq_card_coordDiffs, coordDiffs_eq_sum, 𝒟.coordGateCount_apply]
  set L := (𝒟.gates i).map fun H ↦ eigenvalueDiffs H.2
  have hLs : ∀ S ∈ L, S ⊆ {-c, 0, c} := fun S hS ↦ by
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hS; exact hsub H hH
  refine ⟨(Finset.card_le_card (hsubI L hLs)).trans (Finset.card_image_le.trans_eq
    (by rw [List.length_map, Int.card_Icc]; omega)), fun heq ↦ ?_⟩
  have hsup : ∀ M : List (Finset ℝ), (∀ S ∈ M, S = {-c, 0, c}) → box M.length ⊆ M.sum := by
    intro M; induction M with
    | nil => intro _ x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
             simp only [List.length_nil, CharP.cast_eq_zero, neg_zero, Finset.Icc_self,
               Finset.mem_singleton] at hk; simp [hk]
    | cons S tl ih =>
      intro hM x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, Finset.mem_Icc] at hk
      rw [List.sum_cons, hM S (by simp)]
      have mi : ∀ m : ℤ, -(tl.length : ℤ) ≤ m → m ≤ tl.length → c * (m : ℝ) ∈ tl.sum :=
        fun m h1 h2 ↦ ih (fun T hT ↦ hM T (List.mem_cons_of_mem S hT))
          (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩)
      rcases le_or_gt k (-(tl.length : ℤ) - 1) with h1 | h1
      · exact Finset.mem_add.mpr ⟨-c, by simp, _, mi (-tl.length) le_rfl (by omega),
          by rw [show k = -tl.length - 1 by omega]; push_cast; ring⟩
      · rcases le_or_gt ((tl.length : ℤ) + 1) k with h2 | h2
        · exact Finset.mem_add.mpr ⟨c, by simp, _, mi tl.length (by omega) le_rfl,
            by rw [show k = tl.length + 1 by omega]; push_cast; ring⟩
        · exact Finset.mem_add.mpr ⟨0, by simp, _, mi k (by omega) (by omega), by ring⟩
  have hLe : ∀ S ∈ L, S = {-c, 0, c} := fun S hS ↦ by
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hS; exact heq H hH
  rw [Finset.Subset.antisymm (hsubI L hLs) (hsup L hLe),
    Finset.card_image_of_injective _ (fun a b h ↦ Int.cast_injective (mul_left_cancel₀ hc h)),
    Int.card_Icc, List.length_map]; omega

private lemma isIntegerSpectrum_of_gates_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) {k : ℤ}
    (h : ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, eigenvalueDiffs H.2 ⊆ {-(k : ℝ), 0, (k : ℝ)}) :
    IsIntegerSpectrum 𝒟.accessibleFreqs := by
  classical
  refine 𝒟.isIntegerSpectrum_accessibleFreqs_of_gates fun i H hH δ hδ ↦ ?_
  rcases Finset.mem_insert.mp (h i H hH hδ) with rfl | h1
  · exact ⟨-k, by push_cast; rfl⟩
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · exact ⟨0, by simp⟩
    · rw [Finset.mem_singleton] at h2; exact ⟨k, h2⟩

/-- Pauli tensor encoding strategies generate integer spectra
$\Omega(\mathcal{D}) \subseteq \mathbb{Z}^d$. -/
theorem EncodingStrategy.isIntegerSpectrum_of_isPauli {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsPauli) :
    IsIntegerSpectrum 𝒟.accessibleFreqs :=
  isIntegerSpectrum_of_gates_sub 𝒟 (k := 2) fun i H hH ↦ by
    simpa using eigenvalueDiffs_subset_of_isPauliTensorHamiltonian (h𝒟 i H hH) H.2

/-- Half-Pauli encoding strategies generate integer spectra
$\Omega(\mathcal{D}) \subseteq \mathbb{Z}^d$. -/
theorem EncodingStrategy.isIntegerSpectrum_of_isHalfPauli {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsHalfPauli) :
    IsIntegerSpectrum 𝒟.accessibleFreqs :=
  isIntegerSpectrum_of_gates_sub 𝒟 (k := 1) fun i H hH ↦ by
    simpa using eigenvalueDiffs_subset_of_isHalfPauliTensorHamiltonian (h𝒟 i H hH) H.2

/-- Coordinate frequency bound $|\Omega^{(i)}| \le 2 N^{(i)} + 1$ for Pauli encodings. -/
theorem EncodingStrategy.card_coordFreqs_le_of_isPauli {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsPauli) (i : Fin d) :
    (𝒟.coordFreqs i).card ≤ 2 * 𝒟.coordGateCount i + 1 := by
  classical
  exact (card_coordFreqs_triple 𝒟 i (by norm_num : (2 : ℝ) ≠ 0) fun H hH ↦ by
    simpa using eigenvalueDiffs_subset_of_isPauliTensorHamiltonian (h𝒟 i H hH) H.2).1

/-- Exact coordinate cardinality $|\Omega^{(i)}| = 2 N^{(i)} + 1$ for non-identity Pauli
encodings. -/
theorem EncodingStrategy.card_coordFreqs_eq_of_isPauli_of_ne_one {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsPauli) (i : Fin d)
    (hne : ∀ H ∈ 𝒟.gates i, H.1 ≠ 1) :
    (𝒟.coordFreqs i).card = 2 * 𝒟.coordGateCount i + 1 := by
  classical
  refine (card_coordFreqs_triple 𝒟 i (by norm_num : (2 : ℝ) ≠ 0) fun H hH ↦ ?_).2 fun H hH ↦ ?_
  · simpa using eigenvalueDiffs_subset_of_isPauliTensorHamiltonian (h𝒟 i H hH) H.2
  · simpa using
      eigenvalueDiffs_eq_of_isPauliTensorHamiltonian_of_ne_one (h𝒟 i H hH) H.2 (hne H hH)

/-- Coordinate frequency bound $|\Omega^{(i)}| \le 2 N^{(i)} + 1$ for half-Pauli encodings. -/
theorem EncodingStrategy.card_coordFreqs_le_of_isHalfPauli {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsHalfPauli) (i : Fin d) :
    (𝒟.coordFreqs i).card ≤ 2 * 𝒟.coordGateCount i + 1 := by
  classical
  exact (card_coordFreqs_triple 𝒟 i one_ne_zero fun H hH ↦ by
    simpa using eigenvalueDiffs_subset_of_isHalfPauliTensorHamiltonian (h𝒟 i H hH) H.2).1

/-- Exact coordinate cardinality $|\Omega^{(i)}| = 2 N^{(i)} + 1$ for non-scalar half-Pauli
gates. -/
theorem EncodingStrategy.card_coordFreqs_eq_of_isHalfPauli_of_ne {n d : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsHalfPauli) (i : Fin d)
    (hne : ∀ H ∈ 𝒟.gates i, H.1 ≠ (1 / 2 : ℂ) • 1) :
    (𝒟.coordFreqs i).card = 2 * 𝒟.coordGateCount i + 1 := by
  classical
  refine (card_coordFreqs_triple 𝒟 i one_ne_zero fun H hH ↦ ?_).2 fun H hH ↦ ?_
  · simpa using eigenvalueDiffs_subset_of_isHalfPauliTensorHamiltonian (h𝒟 i H hH) H.2
  · simpa using
      eigenvalueDiffs_eq_of_isHalfPauliTensorHamiltonian_of_ne (h𝒟 i H hH) H.2 (hne H hH)

/-! ### $\kappa$-Local Hamiltonian Spectrum, Sharpness, and Counterexample -/

/-- Every eigenvalue of a $\kappa$-local Hamiltonian belongs to its local witness spectrum. -/
theorem exists_local_eigenvalues_subset_of_isKappaLocalHamiltonian {n κ : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH_loc : IsKappaLocalHamiltonian κ H)
    (hH : H.IsHermitian) :
    ∃ (S : Finset (Fin n)) (H₀ : Matrix (S → Bool) (S → Bool) ℂ) (hH₀ : H₀.IsHermitian),
      S.card ≤ κ ∧ Finset.univ.image hH.eigenvalues ⊆ Finset.univ.image hH₀.eigenvalues := by
  obtain ⟨S, H₀, hScard, hH₀, hEq⟩ := isKappaLocalHamiltonian_iff.mp hH_loc
  refine ⟨S, H₀, hH₀, hScard, fun μ hμ ↦ ?_⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hμ
  let v : (Fin n → Bool) → ℂ := ⇑(hH.eigenvectorBasis a)
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp (eigenvectorBasis_ne_zero hH a)
  let extS : (S → Bool) → (Fin n → Bool) := fun u j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else x₀ j
  have hw_ne : (fun u ↦ v (extS u)) ≠ 0 := fun h0 ↦ hx₀ <| by
    simpa [show extS (fun j : S ↦ x₀ j.1) = x₀ from by ext j; simp [extS]] using
      congrFun h0 (fun j ↦ x₀ j.1)
  have heig_w : H₀ *ᵥ (fun u ↦ v (extS u)) = (hH.eigenvalues a : ℂ) • (fun u ↦ v (extS u)) := by
    ext u
    have hv_eig : (H *ᵥ v) (extS u) = (hH.eigenvalues a : ℂ) * v (extS u) := by
      simpa [v, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis a) (extS u)
    rw [Pi.smul_apply, smul_eq_mul, ← hv_eig, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    have hsplit : (∑ b : Fin n → Bool, H (extS u) b * v b) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ ∀ j ∉ S, extS u j = b j),
          H₀ u (fun j ↦ b j.1) * v b := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hEq (extS u) b]
      have hu_proj : (fun j : S ↦ (extS u) j.1) = u := by ext ⟨j, hj⟩; simp [extS, hj]
      split_ifs <;> simp [hu_proj]
    symm; rw [hsplit]
    refine Finset.sum_bij (fun b _ ↦ fun j : S ↦ b j.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ hp ↦ funext fun j ↦ if hj : j ∈ S then congrFun hp ⟨j, hj⟩ else
        ((Finset.mem_filter.mp hb₁).2 j hj).symm.trans ((Finset.mem_filter.mp hb₂).2 j hj))
      (fun u' _ ↦ ⟨extS u', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j hj ↦ by simp [extS, hj]⟩, by ext ⟨j, hj⟩; simp [extS, hj]⟩)
      fun b hb ↦ by simp [show extS (fun j : S ↦ b j.1) = b from funext fun j ↦
        if hj : j ∈ S then by simp [extS, hj] else by
          simpa [extS, hj] using (Finset.mem_filter.mp hb).2 j hj]
  obtain ⟨s, hs⟩ := exists_eigenvalue_eq_of_mulVec hH₀ hw_ne heig_w
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs.symm⟩

/-- A $\kappa$-local $n$-qubit Hamiltonian has at most $2^\kappa$ distinct eigenvalues. -/
theorem card_image_eigenvalues_le_of_isKappaLocalHamiltonian {n κ : ℕ} [DecidableEq ℝ]
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH_loc : IsKappaLocalHamiltonian κ H)
    (hH : H.IsHermitian) : (Finset.univ.image hH.eigenvalues).card ≤ 2 ^ κ := by
  obtain ⟨S, H₀, hH₀, hScard, hsub⟩ :=
    exists_local_eigenvalues_subset_of_isKappaLocalHamiltonian hH_loc hH
  calc (Finset.univ.image hH.eigenvalues).card
      ≤ (Finset.univ.image hH₀.eigenvalues).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S → Bool)).card := Finset.card_image_le
    _ ≤ 2 ^ κ := by simpa using Nat.pow_le_pow_right (by norm_num) hScard

/-- Finite difference-set bound $|E - E| \le M(M - 1) + 1$ for $|E| \le M$. -/
theorem card_image_sub_le [DecidableEq ℝ] {E : Finset ℝ} {M : ℕ} (hM : E.card ≤ M) :
    ((E ×ˢ E).image (fun p : ℝ × ℝ ↦ p.1 - p.2)).card ≤ M * (M - 1) + 1 := by
  have hsub : (E ×ˢ E).image (fun p : ℝ × ℝ ↦ p.1 - p.2) ⊆
      insert 0 (E.offDiag.image (fun p : ℝ × ℝ ↦ p.1 - p.2)) := fun δ hδ ↦ by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hδ
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact if hEq : x = y then by subst hEq; simp else Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hEq⟩, rfl⟩)
  calc ((E ×ˢ E).image (fun p : ℝ × ℝ ↦ p.1 - p.2)).card
      ≤ (E.offDiag.image (fun p : ℝ × ℝ ↦ p.1 - p.2)).card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    _ ≤ E.card * (E.card - 1) + 1 := Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib,
          mul_one])) 1
    _ ≤ M * (M - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)) 1

private lemma eigenvalueDiffs_eq_image_sub_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ℝ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    eigenvalueDiffs hH = ((Finset.univ.image hH.eigenvalues ×ˢ
      Finset.univ.image hH.eigenvalues).image (fun p : ℝ × ℝ ↦ p.1 - p.2)) := by
  ext δ; simp only [mem_eigenvalueDiffs_iff, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨_, _, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, h⟩,
    fun ⟨_, _, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, h⟩ ↦ ⟨a, b, h⟩⟩

/-- Sharp $\kappa$-local difference bound $|\Delta(H)| \le 2^\kappa (2^\kappa - 1) + 1$. -/
theorem card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian {n κ : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH_loc : IsKappaLocalHamiltonian κ H)
    (hH : H.IsHermitian) : (eigenvalueDiffs hH).card ≤ 2 ^ κ * (2 ^ κ - 1) + 1 := by
  classical
  rw [eigenvalueDiffs_eq_image_sub_eigenvalues hH]
  exact card_image_sub_le (card_image_eigenvalues_le_of_isKappaLocalHamiltonian hH_loc hH)

private lemma two_pow_mul_sub_one_add_one_le (κ : ℕ) : 2 ^ κ * (2 ^ κ - 1) + 1 ≤ 2 ^ (2 * κ) := by
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  calc 2 ^ κ * (2 ^ κ - 1) + 1 ≤ 2 ^ κ * (2 ^ κ - 1) + 2 ^ κ := Nat.add_le_add_left h1 _
    _ = 2 ^ (2 * κ) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1, ← pow_add, two_mul]

/-- Worst-case bound $|\Delta(H)| \le 2^{2\kappa}$ for $\kappa$-local Hamiltonians. -/
theorem card_eigenvalueDiffs_le_two_pow_of_isKappaLocalHamiltonian {n κ : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH_loc : IsKappaLocalHamiltonian κ H)
    (hH : H.IsHermitian) : (eigenvalueDiffs hH).card ≤ 2 ^ (2 * κ) :=
  (card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian hH_loc hH).trans
    (two_pow_mul_sub_one_add_one_le κ)

/-- Positive half-spectrum bound $|\Omega_+| \le 2^\kappa (2^\kappa - 1) / 2$ for a $\kappa$-local
gate. -/
theorem card_halfSpectrum_freqs_le_of_isKappaLocalHamiltonian {n d κ : ℕ}
    (g : EncodingGate (Fin n → Bool) d) (hg : IsKappaLocalHamiltonian κ g.ham)
    {Ωpos : Finset (Fin d → ℝ)} (hΩpos : IsHalfSpectrum g.freqs Ωpos) :
    Ωpos.card ≤ 2 ^ κ * (2 ^ κ - 1) / 2 := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  have hcard : g.freqs.card = (eigenvalueDiffs g.isHermitian).card := by
    rw [EncodingGate.freqs_def]; dsimp only; rw [hdec]
    exact Finset.card_image_of_injective _ fun a b h ↦ by simpa using congrFun h g.coord
  have hbound := card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian hg g.isHermitian
  rw [← hcard, hΩpos.card_eq] at hbound; omega

private lemma isKappaLocalHamiltonian_self {κ : ℕ}
    {H : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ} (hH : H.IsHermitian) :
    IsKappaLocalHamiltonian κ H := by
  rw [isKappaLocalHamiltonian_iff]
  refine ⟨Finset.univ, Matrix.of (fun u v ↦ H (fun j ↦ u ⟨j, Finset.mem_univ j⟩)
      (fun j ↦ v ⟨j, Finset.mem_univ j⟩)), by simp, ?_, fun a b ↦ ?_⟩
  · ext u v; simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hH.eq (fun j ↦ u ⟨j, Finset.mem_univ j⟩))
        (fun j ↦ v ⟨j, Finset.mem_univ j⟩)
  · split_ifs with hc
    · rfl
    · exact False.elim (hc fun j hj ↦ False.elim (hj (Finset.mem_univ j)))

/-- Single-qubit Pauli-$Z$ counterexample (`n = 1`, `κ = 1`): $|\Delta(Z)| = 3 > 2$. -/
theorem exists_counterexample_kappaLocal_eigenvalueDiffs_halved :
    ∃ (H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hH : H.IsHermitian),
      IsKappaLocalHamiltonian 1 H ∧ IsPauliTensorHamiltonian H ∧
      (eigenvalueDiffs hH).card = 3 ∧
      2 ^ 1 * (2 ^ 1 - 1) / 2 + 1 < (eigenvalueDiffs hH).card := by
  classical
  let H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    QuantumInformation.pauliNMat 0 (fun _ ↦ false) (fun _ ↦ true)
  have hP : IsPauliTensorHamiltonian H :=
    isPauliTensorHamiltonian_iff.mpr ⟨fun _ ↦ false, fun _ ↦ true, rfl⟩
  have hne : H ≠ 1 := fun h1 ↦ by
    have hinj := @QuantumInformation.pauliNUnitary_injective 1
      (0, fun _ ↦ false, fun _ ↦ true) (0, fun _ ↦ false, fun _ ↦ false)
      (Subtype.ext (by simpa [H] using h1))
    simpa using congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hinj).2).2 0
  have hcard : (eigenvalueDiffs hP.isHermitian).card = 3 := by
    rw [eigenvalueDiffs_eq_of_isPauliTensorHamiltonian_of_ne_one hP hP.isHermitian hne,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  exact ⟨H, hP.isHermitian, isKappaLocalHamiltonian_self hP.isHermitian, hP, hcard, by omega⟩

/-- Saturation witness on $\kappa$ qubits achieving $|\Delta(H)| = 2^\kappa (2^\kappa - 1) + 1$.
-/
theorem exists_kappaLocalHamiltonian_card_eigenvalueDiffs_eq (κ : ℕ) :
    ∃ (H : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) (hH_loc : IsKappaLocalHamiltonian κ H),
      (eigenvalueDiffs hH_loc.isHermitian).card = 2 ^ κ * (2 ^ κ - 1) + 1 := by
  classical
  let e : (Fin κ → Bool) ≃ Fin (2 ^ κ) := Fintype.equivFinOfCardEq (by simp)
  let d : (Fin κ → Bool) → ℝ := fun a ↦ (3 : ℝ) ^ (e a).val
  let H : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ := Matrix.diagonal (fun a ↦ (d a : ℂ))
  have hH_loc : IsKappaLocalHamiltonian κ H := isKappaLocalHamiltonian_self <| by
    ext a b; by_cases hab : a = b <;> simp [H, hab, eq_comm]
  have himg : Finset.univ.image d ⊆ Finset.univ.image hH_loc.isHermitian.eigenvalues := by
    intro μ hμ; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hμ
    obtain ⟨s, hs⟩ := exists_eigenvalue_eq_of_mulVec hH_loc.isHermitian
      (w := (Pi.single a (1 : ℂ) : (Fin κ → Bool) → ℂ)) (μ := d a)
      (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 a))
      (by ext b; by_cases hba : b = a <;> simp [H, hba, Matrix.mulVec_diagonal])
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs.symm⟩
  have hdiff_inj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, b₁ < a₁ → b₂ < a₂ →
      (3 : ℝ) ^ a₁ - (3 : ℝ) ^ b₁ = (3 : ℝ) ^ a₂ - (3 : ℝ) ^ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    have hlt : ∀ {a b c d : ℕ}, a < c → d < c → (3 : ℝ) ^ a - (3 : ℝ) ^ b < (3 : ℝ) ^ c - 3 ^ d :=
      fun {a b c d} hac hdc ↦ by
        have h1 : (3 : ℝ) ^ a ≤ (3 : ℝ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : 3 * (3 : ℝ) ^ (c - 1) = (3 : ℝ) ^ c := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hpos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
        have hpos' : (0 : ℝ) < (3 : ℝ) ^ (c - 1) := by positivity
        linarith
    intro a₁ b₁ a₂ b₂ h₁ h₂ heq
    have ha : a₁ = a₂ := (lt_trichotomy a₁ a₂).elim
      (fun h ↦ absurd heq (hlt h h₂).ne) (·.elim id fun h ↦ absurd heq.symm (hlt h h₁).ne)
    subst ha
    exact ⟨rfl, (pow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num)).eq_iff.mp
      (by linarith)⟩
  let f : Fin (2 ^ κ) × Fin (2 ^ κ) → ℝ := fun p ↦ (3 : ℝ) ^ p.1.val - (3 : ℝ) ^ p.2.val
  let off : Finset (Fin (2 ^ κ) × Fin (2 ^ κ)) := (Finset.univ : Finset (Fin (2 ^ κ))).offDiag
  have hinj : Set.InjOn f (off : Set (Fin (2 ^ κ) × Fin (2 ^ κ))) := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq; dsimp only [f] at heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_offDiag.mp h₁).2.2) with hlt₁ | hgt₁ <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_offDiag.mp h₂).2.2) with hlt₂ | hgt₂
    · obtain ⟨hj, hi⟩ := hdiff_inj hlt₁ hlt₂ (by linarith)
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    · linarith [sub_neg.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hlt₁),
        sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hgt₂)]
    · linarith [sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hgt₁),
        sub_neg.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hlt₂)]
    · obtain ⟨hi, hj⟩ := hdiff_inj hgt₁ hgt₂ heq; exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  refine ⟨H, hH_loc, le_antisymm
    (card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian hH_loc hH_loc.isHermitian) ?_⟩
  rw [eigenvalueDiffs_eq_image_sub_eigenvalues hH_loc.isHermitian]
  have hsub : insert (0 : ℝ) (off.image f) ⊆ ((Finset.univ.image hH_loc.isHermitian.eigenvalues ×ˢ
      Finset.univ.image hH_loc.isHermitian.eigenvalues).image (fun p : ℝ × ℝ ↦ p.1 - p.2)) := by
    intro δ hδ; rcases Finset.mem_insert.mp hδ with rfl | hmem
    · have h0m := himg (Finset.mem_image_of_mem d (Finset.mem_univ (fun _ ↦ false)))
      exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨h0m, h0m⟩, sub_self _⟩
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨(d (e.symm i), d (e.symm j)), Finset.mem_product.mpr
        ⟨himg (Finset.mem_image_of_mem d (Finset.mem_univ _)),
          himg (Finset.mem_image_of_mem d (Finset.mem_univ _))⟩, by simp [d, f]⟩
  have h0_not : (0 : ℝ) ∉ off.image f := fun h0 ↦ by
    obtain ⟨⟨i, j⟩, hij, hEq⟩ := Finset.mem_image.mp h0
    exact (Finset.mem_offDiag.mp hij).2.2 (Fin.ext ((pow_right_injective₀
      (by norm_num : (0 : ℝ) < 3) (by norm_num)).eq_iff.mp (sub_eq_zero.mp hEq)))
  calc 2 ^ κ * (2 ^ κ - 1) + 1
      = (off.image f).card + 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card, Finset.card_univ,
          Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
    _ = (insert (0 : ℝ) (off.image f)).card := (Finset.card_insert_of_notMem h0_not).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Predicate stating every gate in $\mathcal{D}$ is $\kappa$-local. -/
def EncodingStrategy.IsKappaLocal {n d : ℕ} (κ : ℕ)
    (𝒟 : EncodingStrategy (Fin n → Bool) d) : Prop :=
  ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsKappaLocalHamiltonian κ H.1
/-- Definitional expansion of `EncodingStrategy.IsKappaLocal`. -/
theorem EncodingStrategy.isKappaLocal_def {n d : ℕ} (κ : ℕ)
    (𝒟 : EncodingStrategy (Fin n → Bool) d) :
    𝒟.IsKappaLocal κ = ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsKappaLocalHamiltonian κ H.1 := by rfl
/-- Characterization of `EncodingStrategy.IsKappaLocal`. -/
@[simp] theorem EncodingStrategy.isKappaLocal_iff {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} :
    𝒟.IsKappaLocal κ ↔ ∀ i : Fin d, ∀ H ∈ 𝒟.gates i, IsKappaLocalHamiltonian κ H.1 := by rfl

private lemma card_list_sum_le_pow {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (L : List (Finset α)) (B : ℕ) (hL : ∀ S ∈ L, S.card ≤ B) : L.sum.card ≤ B ^ L.length := by
  induction L with
  | nil => simp
  | cons S tl ih =>
    rw [List.sum_cons, List.length_cons, pow_succ']
    exact Finset.card_add_le.trans (Nat.mul_le_mul (hL S (by simp))
      (ih fun T hT ↦ hL T (List.mem_cons_of_mem S hT)))

/-- Sharp coordinate bound $|\Omega^{(i)}| \le (2^\kappa (2^\kappa - 1) + 1)^{N^{(i)}}$ for
$\kappa$-local strategies. -/
theorem EncodingStrategy.card_coordFreqs_le_of_isKappaLocal {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsKappaLocal κ) (i : Fin d) :
    (𝒟.coordFreqs i).card ≤ (2 ^ κ * (2 ^ κ - 1) + 1) ^ 𝒟.coordGateCount i := by
  classical
  rw [𝒟.card_coordFreqs_eq_card_coordDiffs, coordDiffs_eq_sum, 𝒟.coordGateCount_apply]
  refine (card_list_sum_le_pow ((𝒟.gates i).map fun H ↦ eigenvalueDiffs H.2)
    (2 ^ κ * (2 ^ κ - 1) + 1) fun S hS ↦ ?_).trans_eq (by rw [List.length_map])
  obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hS
  exact card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian (h𝒟 i H hH) H.2

/-- Power-of-two coordinate bound $|\Omega^{(i)}| \le 2^{2 \kappa N^{(i)}}$ for $\kappa$-local
strategies. -/
theorem EncodingStrategy.card_coordFreqs_le_two_pow_of_isKappaLocal {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsKappaLocal κ) (i : Fin d) :
    (𝒟.coordFreqs i).card ≤ 2 ^ (2 * κ * 𝒟.coordGateCount i) :=
  (𝒟.card_coordFreqs_le_of_isKappaLocal h𝒟 i).trans
    ((Nat.pow_le_pow_left (two_pow_mul_sub_one_add_one_le κ) _).trans_eq (pow_mul _ _ _).symm)

/-- Total accessible frequency bound $|\Omega(\mathcal{D})| \le 2^{2 \kappa N}$ for
$\kappa$-local strategies. -/
theorem EncodingStrategy.card_accessibleFreqs_le_two_pow_of_isKappaLocal {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsKappaLocal κ) :
    𝒟.accessibleFreqs.card ≤ 2 ^ (2 * κ * 𝒟.totalGateCount) := by
  rw [𝒟.card_accessibleFreqs_eq_prod]
  calc (∏ i : Fin d, (𝒟.coordFreqs i).card)
      ≤ ∏ i : Fin d, 2 ^ (2 * κ * 𝒟.coordGateCount i) :=
        Finset.prod_le_prod fun i _ ↦ 𝒟.card_coordFreqs_le_two_pow_of_isKappaLocal h𝒟 i
    _ = 2 ^ (2 * κ * 𝒟.totalGateCount) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← 𝒟.totalGateCount_def]

/-! ### Repeated Single Hamiltonian with $2T + 1$ Frequencies via Weak Compositions -/

/-- Stars-and-bars weak-composition count $|\mathcal{C}(N, T)| = \binom{N + T - 1}{N}$. -/
theorem card_antidiagonalTuple_eq_choose {T : ℕ} (hT : 0 < T) (N : ℕ) :
    (Finset.Nat.antidiagonalTuple T N).card = (N + T - 1).choose N := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
    ← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin T)) N, Finset.card_map,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
    Nat.add_comm T N, Nat.add_sub_assoc hT]

/-- Polynomial upper bound $\binom{N + T - 1}{N} \le T N^{T - 1}$ for $0 < T$ and $0 < N$. -/
theorem choose_add_sub_one_le {T N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    (((N + T - 1).choose N : ℕ) : ℝ) ≤ (T : ℝ) * (N : ℝ) ^ (T - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have hnat : ∀ k : ℕ, (N + k).choose N ≤ (k + 1) * N ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_symm_add] at ih ⊢
      have hlin : N + k + 1 ≤ (k + 2) * N := by linarith [Nat.le_mul_of_pos_right (k + 1) hN]
      exact Nat.le_of_mul_le_mul_right (by
        calc (N + k + 1).choose (k + 1) * (k + 1) = (N + k + 1) * (N + k).choose k :=
              (Nat.add_one_mul_choose_eq (N + k) k).symm
          _ ≤ ((k + 2) * N) * ((k + 1) * N ^ k) := Nat.mul_le_mul hlin ih
          _ = ((k + 2) * N ^ (k + 1)) * (k + 1) := by rw [pow_succ]; ring) (Nat.succ_pos k)
  simpa [Nat.add_sub_assoc (Nat.succ_pos m)] using (by exact_mod_cast hnat m :
    (((N + m).choose N : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ m)

/-- Weak-composition bound
$|N \cdot \Delta_0| \le \sum_{c \in \mathcal{C}(N, T)} \prod_k (2c_k + 1)$. -/
theorem card_sum_replicate_le_sum_antidiagonalTuple [DecidableEq ℝ] {Δ₀ : Finset ℝ} {T : ℕ}
    (hT : 0 < T) (h0 : (0 : ℝ) ∈ Δ₀) (hsym : ∀ δ ∈ Δ₀, -δ ∈ Δ₀)
    (hcard : Δ₀.card ≤ 2 * T + 1) (N : ℕ) :
    ((List.replicate N Δ₀).sum).card ≤
      ∑ c ∈ Finset.Nat.antidiagonalTuple T N, ∏ k : Fin T, (2 * c k + 1) := by
  let Δpos : Finset ℝ := Δ₀.filter (0 < ·)
  have hdisj : Disjoint Δpos (Δpos.image (-·)) := Finset.disjoint_right.mpr fun x h1 h2 ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
    linarith [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp h2).2]
  have h0n : (0 : ℝ) ∉ Δpos ∪ Δpos.image (-·) := fun hc ↦ (Finset.mem_union.mp hc).elim
    (fun h1 ↦ lt_irrefl 0 (Finset.mem_filter.mp h1).2) fun h2 ↦ by
      obtain ⟨y, hy, _⟩ := Finset.mem_image.mp h2; linarith [(Finset.mem_filter.mp hy).2]
  have hsubD : insert 0 (Δpos ∪ Δpos.image (-·)) ⊆ Δ₀ := by
    rintro x hmem; rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact h0
    · rcases Finset.mem_union.mp hmem with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hsym y (Finset.mem_filter.mp hy).1
  have hpos_le : Δpos.card ≤ T := by
    have hc := Finset.card_le_card hsubD
    rw [Finset.card_insert_of_notMem h0n, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective, ← two_mul] at hc; omega
  let e : Δpos ≃ Fin Δpos.card := Δpos.equivFin
  let δ : Fin T → ℝ := fun k ↦ if hk : k.val < Δpos.card then (e.symm ⟨k.val, hk⟩).1 else 0
  have hbin : ∀ x ∈ Δ₀, ∃ (k : Fin T) (ε : ℤ), -1 ≤ ε ∧ ε ≤ 1 ∧ x = (ε : ℝ) * δ k := fun x hx ↦ by
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · let idx := e ⟨-x, Finset.mem_filter.mpr ⟨hsym x hx, neg_pos.mpr hn⟩⟩
      exact ⟨⟨idx.val, idx.isLt.trans_le hpos_le⟩, -1, by omega, by omega,
        by simp [δ, idx.isLt, idx]⟩
    · exact ⟨⟨0, hT⟩, 0, by omega, by omega, by simp⟩
    · let idx := e ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩
      exact ⟨⟨idx.val, idx.isLt.trans_le hpos_le⟩, 1, by omega, by omega,
        by simp [δ, idx.isLt, idx]⟩
  have hsub : ∀ M : ℕ, (List.replicate M Δ₀).sum ⊆
      (Finset.Nat.antidiagonalTuple T M).biUnion (fun c ↦
        (Fintype.piFinset (fun k : Fin T ↦ Finset.Icc (-(c k : ℤ)) (c k : ℤ))).image
          (fun m : Fin T → ℤ ↦ ∑ k : Fin T, (m k : ℝ) * δ k)) := fun M ↦ by
    induction M with
    | zero =>
      intro x hx; rw [List.replicate_zero, List.sum_nil, Finset.mem_zero] at hx; subst hx
      exact Finset.mem_biUnion.mpr ⟨0, Finset.Nat.mem_antidiagonalTuple.mpr (by simp),
        Finset.mem_image.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp, by simp⟩⟩
    | succ M ih =>
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ :=
        Finset.mem_add.mp (by rwa [List.replicate_succ, List.sum_cons] at hz)
      obtain ⟨k₀, ε, hε1, hε2, rfl⟩ := hbin x hx
      obtain ⟨c, hc, hmy⟩ := Finset.mem_biUnion.mp (ih hy)
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hmy
      refine Finset.mem_biUnion.mpr ⟨c + Pi.single k₀ 1, Finset.Nat.mem_antidiagonalTuple.mpr ?_,
        Finset.mem_image.mpr ⟨m + Pi.single k₀ ε, Fintype.mem_piFinset.mpr fun k ↦ ?_, ?_⟩⟩
      · simp [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp hc]
      · have hmk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm k)
        by_cases hk : k = k₀
        · subst hk; simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
            Finset.mem_Icc]; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero, Finset.mem_Icc]; exact hmk
      · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
        rw [add_comm]; congr 1; simp [Pi.single_apply]
  calc ((List.replicate N Δ₀).sum).card
      ≤ ∑ c ∈ Finset.Nat.antidiagonalTuple T N,
          (Fintype.piFinset (fun k : Fin T ↦ Finset.Icc (-(c k : ℤ)) (c k : ℤ))).card :=
        (Finset.card_le_card (hsub N)).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    _ = ∑ c ∈ Finset.Nat.antidiagonalTuple T N, ∏ k : Fin T, (2 * c k + 1) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun k _ ↦ by rw [Int.card_Icc]; omega

/-- Binomial-AM-GM bound $|N \cdot \Delta_0| \le \binom{N + T - 1}{N} (2N/T + 1)^T$. -/
theorem card_sum_replicate_le_choose_mul_pow [DecidableEq ℝ] {Δ₀ : Finset ℝ} {T : ℕ}
    (hT : 0 < T) (h0 : (0 : ℝ) ∈ Δ₀) (hsym : ∀ δ ∈ Δ₀, -δ ∈ Δ₀)
    (hcard : Δ₀.card ≤ 2 * T + 1) (N : ℕ) :
    (((List.replicate N Δ₀).sum).card : ℝ) ≤
      ((N + T - 1).choose N : ℝ) * (2 * (N : ℝ) / (T : ℝ) + 1) ^ T := by
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1 : (((List.replicate N Δ₀).sum).card : ℝ) ≤
      ∑ c ∈ Finset.Nat.antidiagonalTuple T N, ∏ k : Fin T, (2 * (c k : ℝ) + 1) := by
    exact_mod_cast card_sum_replicate_le_sum_antidiagonalTuple hT h0 hsym hcard N
  have h2 : ∑ c ∈ Finset.Nat.antidiagonalTuple T N, ∏ k : Fin T, (2 * (c k : ℝ) + 1) ≤
      ∑ _c ∈ Finset.Nat.antidiagonalTuple T N, (2 * (N : ℝ) / (T : ℝ) + 1) ^ T :=
    Finset.sum_le_sum fun c hc ↦ (prod_le_mean_pow hT _ fun _ ↦ by positivity).trans_eq <| by
      have hcsum : (∑ k : Fin T, (c k : ℝ)) = (N : ℝ) := by
        exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hc
      congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcsum]; simp [add_div, hTR.ne']
  exact h1.trans (h2.trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, card_antidiagonalTuple_eq_choose hT N]))

/-- Polynomial scaling $|N \cdot \Delta_0| \le T \cdot 3^T N^{2T - 1}$ for $0 < T$ and $0 < N$. -/
theorem card_sum_replicate_le_mul_pow_of_pos [DecidableEq ℝ] {Δ₀ : Finset ℝ} {T N : ℕ}
    (hT : 0 < T) (hN : 0 < N) (h0 : (0 : ℝ) ∈ Δ₀) (hsym : ∀ δ ∈ Δ₀, -δ ∈ Δ₀)
    (hcard : Δ₀.card ≤ 2 * T + 1) :
    (((List.replicate N Δ₀).sum).card : ℝ) ≤ (T : ℝ) * (3 : ℝ) ^ T * (N : ℝ) ^ (2 * T - 1) := by
  have hbase : 2 * (N : ℝ) / (T : ℝ) + 1 ≤ 3 * (N : ℝ) := by
    have : 2 * (N : ℝ) / (T : ℝ) ≤ 2 * (N : ℝ) :=
      div_le_self (by positivity) (Nat.one_le_cast.mpr hT)
    linarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr hN]
  have hpow : (2 * (N : ℝ) / (T : ℝ) + 1) ^ T ≤ (3 : ℝ) ^ T * (N : ℝ) ^ T :=
    (pow_le_pow_left₀ (by positivity) hbase T).trans_eq (mul_pow 3 (N : ℝ) T)
  calc (((List.replicate N Δ₀).sum).card : ℝ)
      ≤ ((T : ℝ) * (N : ℝ) ^ (T - 1)) * ((3 : ℝ) ^ T * (N : ℝ) ^ T) :=
        (card_sum_replicate_le_choose_mul_pow hT h0 hsym hcard N).trans
          (mul_le_mul (choose_add_sub_one_le hT hN) hpow (by positivity) (by positivity))
    _ = (T : ℝ) * (3 : ℝ) ^ T * (N : ℝ) ^ (2 * T - 1) := by
        rw [show ((T : ℝ) * (N : ℝ) ^ (T - 1)) * ((3 : ℝ) ^ T * (N : ℝ) ^ T) =
          (T : ℝ) * (3 : ℝ) ^ T * ((N : ℝ) ^ (T - 1) * (N : ℝ) ^ T) by ring,
          ← pow_add, show T - 1 + T = 2 * T - 1 by omega]

/-- Uniform polynomial scaling $|N \cdot \Delta_0| \le 1 + T \cdot 3^T N^{2T - 1}$ for all $N$. -/
theorem card_sum_replicate_le_one_add_mul_pow [DecidableEq ℝ] {Δ₀ : Finset ℝ} {T : ℕ}
    (hT : 0 < T) (h0 : (0 : ℝ) ∈ Δ₀) (hsym : ∀ δ ∈ Δ₀, -δ ∈ Δ₀)
    (hcard : Δ₀.card ≤ 2 * T + 1) (N : ℕ) :
    (((List.replicate N Δ₀).sum).card : ℝ) ≤
      1 + (T : ℝ) * (3 : ℝ) ^ T * (N : ℝ) ^ (2 * T - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [List.replicate_zero, List.sum_nil, Finset.card_zero, Nat.cast_one, Nat.cast_zero]
    linarith [show (0 : ℝ) ≤ (T : ℝ) * (3 : ℝ) ^ T * (0 : ℝ) ^ (2 * T - 1) by positivity]
  · exact (card_sum_replicate_le_mul_pow_of_pos hT hN h0 hsym hcard).trans (by linarith)

/-- Predicate stating $\mathcal{D}$ repeats a single Hamiltonian with $\le 2T + 1$ frequencies per
coordinate. -/
def EncodingStrategy.IsRepeatedFreq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : ℕ) (𝒟 : EncodingStrategy ι d) : Prop :=
  ∀ i : Fin d, ∃ H : {H : Matrix ι ι ℂ // H.IsHermitian},
    (eigenvalueDiffs H.2).card ≤ 2 * T + 1 ∧ 𝒟.gates i = List.replicate (𝒟.coordGateCount i) H
/-- Definitional expansion of `EncodingStrategy.IsRepeatedFreq`. -/
theorem EncodingStrategy.isRepeatedFreq_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : ℕ) (𝒟 : EncodingStrategy ι d) :
    𝒟.IsRepeatedFreq T = ∀ i : Fin d, ∃ H : {H : Matrix ι ι ℂ // H.IsHermitian},
      (eigenvalueDiffs H.2).card ≤ 2 * T + 1 ∧
        𝒟.gates i = List.replicate (𝒟.coordGateCount i) H := by rfl
/-- Characterization of `EncodingStrategy.IsRepeatedFreq`. -/
@[simp] theorem EncodingStrategy.isRepeatedFreq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d T : ℕ} {𝒟 : EncodingStrategy ι d} :
    𝒟.IsRepeatedFreq T ↔ ∀ i : Fin d, ∃ H : {H : Matrix ι ι ℂ // H.IsHermitian},
      (eigenvalueDiffs H.2).card ≤ 2 * T + 1 ∧
        𝒟.gates i = List.replicate (𝒟.coordGateCount i) H := by rfl

/-- Coordinate frequency bound $|\Omega^{(i)}| \le 1 + T \cdot 3^T (N^{(i)})^{2T - 1}$ for
`IsRepeatedFreq`. -/
theorem EncodingStrategy.card_coordFreqs_le_of_isRepeatedFreq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {d T : ℕ} (hT : 0 < T) {𝒟 : EncodingStrategy ι d}
    (h𝒟 : 𝒟.IsRepeatedFreq T) (i : Fin d) :
    ((𝒟.coordFreqs i).card : ℝ) ≤
      1 + (T : ℝ) * (3 : ℝ) ^ T * (𝒟.coordGateCount i : ℝ) ^ (2 * T - 1) := by
  classical
  obtain ⟨H, hcard, hgates⟩ := h𝒟 i
  rw [𝒟.card_coordFreqs_eq_card_coordDiffs, coordDiffs_eq_sum, hgates, List.map_replicate]
  exact card_sum_replicate_le_one_add_mul_pow hT (zero_mem_eigenvalueDiffs H.2)
    (fun _ hδ ↦ neg_mem_eigenvalueDiffs hδ) hcard _

/-! ### Repeated Single $\kappa$-Local Hamiltonian -/

/-- Predicate stating $\mathcal{D}$ repeats a single $\kappa$-local Hamiltonian per coordinate. -/
def EncodingStrategy.IsRepeatedKappaLocal {n d : ℕ} (κ : ℕ)
    (𝒟 : EncodingStrategy (Fin n → Bool) d) : Prop :=
  ∀ i : Fin d, ∃ H : {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ // H.IsHermitian},
    IsKappaLocalHamiltonian κ H.1 ∧ 𝒟.gates i = List.replicate (𝒟.coordGateCount i) H
/-- Definitional expansion of `EncodingStrategy.IsRepeatedKappaLocal`. -/
theorem EncodingStrategy.isRepeatedKappaLocal_def {n d : ℕ} (κ : ℕ)
    (𝒟 : EncodingStrategy (Fin n → Bool) d) :
    𝒟.IsRepeatedKappaLocal κ =
      ∀ i : Fin d, ∃ H : {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ // H.IsHermitian},
        IsKappaLocalHamiltonian κ H.1 ∧
          𝒟.gates i = List.replicate (𝒟.coordGateCount i) H := by rfl
/-- Characterization of `EncodingStrategy.IsRepeatedKappaLocal`. -/
@[simp] theorem EncodingStrategy.isRepeatedKappaLocal_iff {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} :
    𝒟.IsRepeatedKappaLocal κ ↔
      ∀ i : Fin d, ∃ H : {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ // H.IsHermitian},
        IsKappaLocalHamiltonian κ H.1 ∧
          𝒟.gates i = List.replicate (𝒟.coordGateCount i) H := by rfl

/-- Sharpened coordinate bound $|\Omega^{(i)}| \le (2 N^{(i)} + 1)^{2^\kappa - 1}$ for repeated
$\kappa$-local encodings. -/
theorem EncodingStrategy.card_coordFreqs_le_pow_two_pow_sub_one_of_isRepeatedKappaLocal
    {n d κ : ℕ} {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsRepeatedKappaLocal κ)
    (i : Fin d) : (𝒟.coordFreqs i).card ≤ (2 * 𝒟.coordGateCount i + 1) ^ (2 ^ κ - 1) := by
  classical
  obtain ⟨H, hLoc, hgates⟩ := h𝒟 i
  rw [𝒟.card_coordFreqs_eq_card_coordDiffs, coordDiffs_eq_sum, hgates, List.map_replicate]
  let E : Finset ℝ := Finset.univ.image H.2.eigenvalues
  let a₀ : Fin n → Bool := fun _ ↦ false; let e₀ : ℝ := H.2.eigenvalues a₀
  let E' : Finset ℝ := E.erase e₀
  have hE'_card : E'.card ≤ 2 ^ κ - 1 := Nat.le_sub_of_add_le
    ((Finset.card_erase_add_one (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))).trans_le
      (card_image_eigenvalues_le_of_isKappaLocalHamiltonian hLoc H.2))
  let eqv : E' ≃ Fin E'.card := E'.equivFin
  let g : Fin (2 ^ κ - 1) → ℝ := fun k ↦
    if hk : k.val < E'.card then (eqv.symm ⟨k.val, hk⟩).1 - e₀ else 0
  have hgen : ∀ x ∈ E, x = e₀ ∨ ∃ k : Fin (2 ^ κ - 1), x - e₀ = g k := fun x hx ↦
    if hxe : x = e₀ then Or.inl hxe else
      let idx := eqv ⟨x, Finset.mem_erase.mpr ⟨hxe, hx⟩⟩
      Or.inr ⟨⟨idx.val, idx.isLt.trans_le hE'_card⟩, by simp [g, idx.isLt, idx]⟩
  have hs : ∀ j : Fin (2 ^ κ - 1),
      (∑ k : Fin (2 ^ κ - 1), ((Pi.single (M := fun _ ↦ ℤ) j 1 k : ℤ) : ℝ) * g k) = g j :=
    fun j ↦ (Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp)
  have hstep : ∀ δ ∈ eigenvalueDiffs H.2, ∃ c : Fin (2 ^ κ - 1) → ℤ,
      (∀ k, -1 ≤ c k ∧ c k ≤ 1) ∧ δ = ∑ k : Fin (2 ^ κ - 1), (c k : ℝ) * g k := by
    intro δ hδ; obtain ⟨a, b, rfl⟩ := mem_eigenvalueDiffs_iff.mp hδ
    rcases hgen _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) with ha0 | ⟨k₁, hk₁⟩ <;>
      rcases hgen _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)) with hb0 | ⟨k₂, hk₂⟩
    · exact ⟨0, fun _ ↦ by simp, by simp [ha0, hb0]⟩
    · refine ⟨-Pi.single (M := fun _ ↦ ℤ) k₂ 1, fun k ↦ by
        simp only [Pi.neg_apply, Pi.single_apply]; split_ifs <;> omega, ?_⟩
      simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hs]; linarith
    · refine ⟨Pi.single (M := fun _ ↦ ℤ) k₁ 1, fun k ↦ by
        simp only [Pi.single_apply]; split_ifs <;> omega, ?_⟩
      rw [hs]; linarith
    · refine ⟨Pi.single (M := fun _ ↦ ℤ) k₁ 1 - Pi.single (M := fun _ ↦ ℤ) k₂ 1,
        fun k ↦ by simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> omega, ?_⟩
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hs]; linarith
  have hsub : ∀ N : ℕ, (List.replicate N (eigenvalueDiffs H.2)).sum ⊆
      (Fintype.piFinset (fun _ : Fin (2 ^ κ - 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))).image
        (fun c : Fin (2 ^ κ - 1) → ℤ ↦ ∑ k : Fin (2 ^ κ - 1), (c k : ℝ) * g k) := fun N ↦ by
    induction N with
    | zero =>
      intro x hx; rw [List.replicate_zero, List.sum_nil, Finset.mem_zero] at hx; subst hx
      exact Finset.mem_image.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp, by simp⟩
    | succ N ih =>
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ :=
        Finset.mem_add.mp (by rwa [List.replicate_succ, List.sum_cons] at hz)
      obtain ⟨c₁, hc₁, rfl⟩ := hstep x hx; obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (ih hy)
      refine Finset.mem_image.mpr ⟨c₁ + c₂, Fintype.mem_piFinset.mpr fun k ↦ ?_, by
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
      have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc₂ k); have h1 := hc₁ k
      simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one, Finset.mem_Icc]; omega
  refine (Finset.card_le_card (hsub (𝒟.coordGateCount i))).trans (Finset.card_image_le.trans_eq
    (by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]; congr 1; omega))

/-- Coordinate bound $|\Omega^{(i)}| \le (2 N^{(i)} + 1)^{2^{\kappa + 1} - 1}$ for repeated
$\kappa$-local encodings. -/
theorem EncodingStrategy.card_coordFreqs_le_of_isRepeatedKappaLocal {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsRepeatedKappaLocal κ) (i : Fin d) :
    (𝒟.coordFreqs i).card ≤ (2 * 𝒟.coordGateCount i + 1) ^ (2 ^ (κ + 1) - 1) :=
  (𝒟.card_coordFreqs_le_pow_two_pow_sub_one_of_isRepeatedKappaLocal h𝒟 i).trans
    (Nat.pow_le_pow_right (by omega)
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ κ)) 1))

/-! ### Global Multi-Coordinate Frequency Bounds (Table 1) -/

private lemma card_accessibleFreqs_le_two_mul_div_add_one_pow {n d : ℕ} (hd : 0 < d)
    (𝒟 : EncodingStrategy (Fin n → Bool) d)
    (hc : ∀ i : Fin d, (𝒟.coordFreqs i).card ≤ 2 * 𝒟.coordGateCount i + 1) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (2 * (𝒟.totalGateCount : ℝ) / (d : ℝ) + 1) ^ d := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [𝒟.card_accessibleFreqs_eq_prod, Nat.cast_prod]
  calc (∏ i : Fin d, ((𝒟.coordFreqs i).card : ℝ))
      ≤ ∏ i : Fin d, (2 * (𝒟.coordGateCount i : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by exact_mod_cast hc i
    _ ≤ ((∑ i : Fin d, (2 * (𝒟.coordGateCount i : ℝ) + 1)) / (d : ℝ)) ^ d :=
        prod_le_mean_pow hd _ fun _ ↦ by positivity
    _ = (2 * (𝒟.totalGateCount : ℝ) / (d : ℝ) + 1) ^ d := by
        congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
          ← 𝒟.totalGateCount_def]; simp [add_div, hdR.ne']

private lemma two_mul_div_add_one_le_three_mul_div {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (2 * (N : ℝ) / (d : ℝ) + 1) ^ d ≤ (3 * (N : ℝ) / (d : ℝ)) ^ d :=
  pow_le_pow_left₀ (by positivity) (by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr hdN)
    linarith [show 3 * (N : ℝ) / (d : ℝ) = 2 * (N : ℝ) / (d : ℝ) + (N : ℝ) / (d : ℝ) by ring]) d

/-- Global frequency bound $|\Omega(\mathcal{D})| \le (2N/d + 1)^d$ for Pauli encodings. -/
theorem EncodingStrategy.card_accessibleFreqs_le_of_isPauli {n d : ℕ} (hd : 0 < d)
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsPauli) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (2 * (𝒟.totalGateCount : ℝ) / (d : ℝ) + 1) ^ d :=
  card_accessibleFreqs_le_two_mul_div_add_one_pow hd 𝒟 (𝒟.card_coordFreqs_le_of_isPauli h𝒟)

/-- Pure-monomial global Pauli bound $|\Omega(\mathcal{D})| \le (3N/d)^d$ when $d \le N$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_three_mul_div_pow_of_isPauli {n d : ℕ}
    (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsPauli)
    (hdN : d ≤ 𝒟.totalGateCount) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (3 * (𝒟.totalGateCount : ℝ) / (d : ℝ)) ^ d :=
  (𝒟.card_accessibleFreqs_le_of_isPauli hd h𝒟).trans (two_mul_div_add_one_le_three_mul_div hd hdN)

/-- Global frequency bound $|\Omega(\mathcal{D})| \le (2N/d + 1)^d$ for half-Pauli encodings. -/
theorem EncodingStrategy.card_accessibleFreqs_le_of_isHalfPauli {n d : ℕ} (hd : 0 < d)
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsHalfPauli) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (2 * (𝒟.totalGateCount : ℝ) / (d : ℝ) + 1) ^ d :=
  card_accessibleFreqs_le_two_mul_div_add_one_pow hd 𝒟 (𝒟.card_coordFreqs_le_of_isHalfPauli h𝒟)

/-- Pure-monomial global half-Pauli bound $|\Omega(\mathcal{D})| \le (3N/d)^d$ when $d \le N$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_three_mul_div_pow_of_isHalfPauli {n d : ℕ}
    (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsHalfPauli)
    (hdN : d ≤ 𝒟.totalGateCount) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (3 * (𝒟.totalGateCount : ℝ) / (d : ℝ)) ^ d :=
  (𝒟.card_accessibleFreqs_le_of_isHalfPauli hd h𝒟).trans
    (two_mul_div_add_one_le_three_mul_div hd hdN)

private lemma prod_one_add_const_mul_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d q : ℕ}
    (hd : 0 < d) (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) (𝒟 : EncodingStrategy ι d)
    (hcoord : ∀ i : Fin d, ((𝒟.coordFreqs i).card : ℝ) ≤ 1 + C * (𝒟.coordGateCount i : ℝ) ^ q) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (1 + C * (𝒟.totalGateCount : ℝ) ^ q / (d : ℝ)) ^ d := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [𝒟.card_accessibleFreqs_eq_prod, Nat.cast_prod]
  have hsup := sum_pow_div_le hd (fun i ↦ (𝒟.coordGateCount i : ℝ)) (fun _ ↦ by positivity) hq
  rw [← Nat.cast_sum, ← 𝒟.totalGateCount_def] at hsup
  calc (∏ i : Fin d, ((𝒟.coordFreqs i).card : ℝ))
      ≤ ∏ i : Fin d, (1 + C * (𝒟.coordGateCount i : ℝ) ^ q) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord i
    _ ≤ ((∑ i : Fin d, (1 + C * (𝒟.coordGateCount i : ℝ) ^ q)) / (d : ℝ)) ^ d :=
        prod_le_mean_pow hd _ fun _ ↦ by positivity
    _ = (1 + C * ((∑ i : Fin d, (𝒟.coordGateCount i : ℝ) ^ q) / (d : ℝ))) ^ d := by
        congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [add_div, mul_div_assoc, hdR.ne']
    _ ≤ (1 + C * (𝒟.totalGateCount : ℝ) ^ q / (d : ℝ)) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        linarith [mul_le_mul_of_nonneg_left hsup hC,
          show C * ((𝒟.totalGateCount : ℝ) ^ q / (d : ℝ)) =
            C * (𝒟.totalGateCount : ℝ) ^ q / (d : ℝ) from (mul_div_assoc _ _ _).symm]

private lemma one_add_const_mul_pow_div_le {d q : ℕ} (hd : 0 < d) (hq : 1 ≤ q) {N : ℕ}
    (hdN : d ≤ N) (C : ℝ) :
    1 + C * (N : ℝ) ^ q / (d : ℝ) ≤ (1 + C) * (N : ℝ) ^ q / (d : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ q / (d : ℝ) := (one_le_div (Nat.cast_pos.mpr hd)).mpr <|
    (Nat.cast_le.mpr hdN).trans (le_self_pow₀ (Nat.one_le_cast.mpr (hd.trans_le hdN)) (by omega))
  linarith [show (1 + C) * (N : ℝ) ^ q / (d : ℝ) =
    (N : ℝ) ^ q / (d : ℝ) + C * (N : ℝ) ^ q / (d : ℝ) by ring]

private lemma card_accessibleFreqs_le_of_repeated_pow {n d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {𝒟 : EncodingStrategy (Fin n → Bool) d}
    (hc : ∀ i : Fin d, (𝒟.coordFreqs i).card ≤ (2 * 𝒟.coordGateCount i + 1) ^ m) :
    (𝒟.accessibleFreqs.card : ℝ) ≤
      (1 + (3 : ℝ) ^ m * (𝒟.totalGateCount : ℝ) ^ m / (d : ℝ)) ^ d := by
  refine prod_one_add_const_mul_pow_le hd hm (by positivity) 𝒟 fun i ↦
    (Nat.cast_le.mpr (hc i)).trans ?_
  rcases Nat.eq_zero_or_pos (𝒟.coordGateCount i) with h0 | hpos
  · simp only [h0, mul_zero, zero_add, one_pow, Nat.cast_one, Nat.cast_zero]
    linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ m * (0 : ℝ) ^ m by positivity]
  · have hlin : 2 * (𝒟.coordGateCount i : ℝ) + 1 ≤ 3 * (𝒟.coordGateCount i : ℝ) := by
      linarith [show (1 : ℝ) ≤ (𝒟.coordGateCount i : ℝ) from Nat.one_le_cast.mpr hpos]
    have hpow := (pow_le_pow_left₀ (by positivity) hlin m).trans_eq (mul_pow 3 _ m)
    exact (show (((2 * 𝒟.coordGateCount i + 1) ^ m : ℕ) : ℝ) ≤
      (3 : ℝ) ^ m * (𝒟.coordGateCount i : ℝ) ^ m by
      push_cast; exact hpow).trans (le_add_of_nonneg_left zero_le_one)

private lemma one_le_two_pow_succ_sub_one (k : ℕ) : 1 ≤ 2 ^ (k + 1) - 1 := by
  have : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith [@Nat.one_le_two_pow k]
  omega

/-- Global frequency bound $|\Omega(\mathcal{D})| \le (1 + T \cdot 3^T N^{2T - 1} / d)^d$ for
repeated-Hamiltonian strategies. -/
theorem EncodingStrategy.card_accessibleFreqs_le_of_isRepeatedFreq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {d T : ℕ} (hT : 0 < T) (hd : 0 < d)
    {𝒟 : EncodingStrategy ι d} (h𝒟 : 𝒟.IsRepeatedFreq T) :
    (𝒟.accessibleFreqs.card : ℝ) ≤
      (1 + (T : ℝ) * (3 : ℝ) ^ T * (𝒟.totalGateCount : ℝ) ^ (2 * T - 1) / (d : ℝ)) ^ d :=
  prod_one_add_const_mul_pow_le hd (by omega) (by positivity) 𝒟
    (fun i ↦ 𝒟.card_coordFreqs_le_of_isRepeatedFreq hT h𝒟 i)

/-- Pure-monomial global bound $|\Omega(\mathcal{D})| \le ((1 + T \cdot 3^T) N^{2T - 1} / d)^d$
for repeated-Hamiltonian strategies when $d \le N$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedFreq {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {d T : ℕ} (hT : 0 < T) (hd : 0 < d)
    {𝒟 : EncodingStrategy ι d} (h𝒟 : 𝒟.IsRepeatedFreq T) (hdN : d ≤ 𝒟.totalGateCount) :
    (𝒟.accessibleFreqs.card : ℝ) ≤
      ((1 + (T : ℝ) * (3 : ℝ) ^ T) * (𝒟.totalGateCount : ℝ) ^ (2 * T - 1) / (d : ℝ)) ^ d :=
  (𝒟.card_accessibleFreqs_le_of_isRepeatedFreq hT hd h𝒟).trans
    (pow_le_pow_left₀ (by positivity) (one_add_const_mul_pow_div_le hd (by omega) hdN _) d)

/-- Global frequency bound $|\Omega(\mathcal{D})| \le (1 + 3^{2^{\kappa+1}-1} N^{2^{\kappa+1}-1}
/ d)^d$ for repeated $\kappa$-local strategies (Table 1 row 3). -/
theorem EncodingStrategy.card_accessibleFreqs_le_of_isRepeatedKappaLocal {n d κ : ℕ}
    (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsRepeatedKappaLocal κ) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1) *
      (𝒟.totalGateCount : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)) ^ d :=
  card_accessibleFreqs_le_of_repeated_pow hd (one_le_two_pow_succ_sub_one κ)
    (𝒟.card_coordFreqs_le_of_isRepeatedKappaLocal h𝒟)

/-- Pure-monomial global bound $|\Omega(\mathcal{D})| \le ((1 + 3^{2^{\kappa+1}-1})
N^{2^{\kappa+1}-1} / d)^d$ for repeated $\kappa$-local strategies when $d \le N$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedKappaLocal
    {n d κ : ℕ} (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d}
    (h𝒟 : 𝒟.IsRepeatedKappaLocal κ) (hdN : d ≤ 𝒟.totalGateCount) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) *
      (𝒟.totalGateCount : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)) ^ d :=
  (𝒟.card_accessibleFreqs_le_of_isRepeatedKappaLocal hd h𝒟).trans (pow_le_pow_left₀
    (by positivity) (one_add_const_mul_pow_div_le hd (one_le_two_pow_succ_sub_one κ) hdN _) d)

/-- Sharpened global bound $|\Omega(\mathcal{D})| \le (1 + 3^{2^\kappa - 1} N^{2^\kappa - 1}
/ d)^d$ for repeated $\kappa$-local strategies when $0 < \kappa$ and $0 < d$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_sharp_of_isRepeatedKappaLocal {n d κ : ℕ}
    (hκ : 0 < κ) (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d}
    (h𝒟 : 𝒟.IsRepeatedKappaLocal κ) :
    (𝒟.accessibleFreqs.card : ℝ) ≤
      (1 + (3 : ℝ) ^ (2 ^ κ - 1) * (𝒟.totalGateCount : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hκ.ne'
  exact card_accessibleFreqs_le_of_repeated_pow hd (one_le_two_pow_succ_sub_one m)
    (𝒟.card_coordFreqs_le_pow_two_pow_sub_one_of_isRepeatedKappaLocal h𝒟)

/-- Sharpened pure-monomial global bound $|\Omega(\mathcal{D})| \le ((1 + 3^{2^\kappa - 1})
N^{2^\kappa - 1} / d)^d$ when $0 < \kappa$, $0 < d$, and $d \le N$. -/
theorem EncodingStrategy.card_accessibleFreqs_le_sharp_mul_pow_div_of_isRepeatedKappaLocal
    {n d κ : ℕ} (hκ : 0 < κ) (hd : 0 < d) {𝒟 : EncodingStrategy (Fin n → Bool) d}
    (h𝒟 : 𝒟.IsRepeatedKappaLocal κ) (hdN : d ≤ 𝒟.totalGateCount) :
    (𝒟.accessibleFreqs.card : ℝ) ≤
      ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) * (𝒟.totalGateCount : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hκ.ne'
  exact (𝒟.card_accessibleFreqs_le_sharp_of_isRepeatedKappaLocal hκ hd h𝒟).trans
    (pow_le_pow_left₀ (by positivity)
      (one_add_const_mul_pow_div_le hd (one_le_two_pow_succ_sub_one m) hdN _) d)

/-- Global real-cast frequency bound $|\Omega(\mathcal{D})| \le 2^{2 \kappa N}$ for arbitrary
$\kappa$-local encoding strategies (Table 1 row 4). -/
theorem EncodingStrategy.card_accessibleFreqs_le_of_isKappaLocal {n d κ : ℕ}
    {𝒟 : EncodingStrategy (Fin n → Bool) d} (h𝒟 : 𝒟.IsKappaLocal κ) :
    (𝒟.accessibleFreqs.card : ℝ) ≤ (2 : ℝ) ^ (2 * κ * 𝒟.totalGateCount) := by
  exact_mod_cast 𝒟.card_accessibleFreqs_le_two_pow_of_isKappaLocal h𝒟

end Papers.arxiv_2106_03880
