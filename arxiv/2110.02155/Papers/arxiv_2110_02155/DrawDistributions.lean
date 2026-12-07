module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.MultinomialDraws

/-!
# Hypergeometric and Pólya Draw Distributions

Multivariate hypergeometric and Pólya draw distributions together with their sequential
frequentist-learning decompositions for Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`),
covering Sections 4.2 and 4.3.

## Main declarations

- **Hypergeometric distributions**:
  - `hypergeometricPMF`: multivariate hypergeometric distribution for draws without replacement of
    size `K ≤ υ.degree`, with `hypergeometricPMF_apply`, `hypergeometricPMF_apply_of_drawsLe`,
    `support_hypergeometricPMF`, sequential decomposition
    `hypergeometricPMF_apply_eq_sum_accFiber`, and benchmark `hypergeometricPMF_example_four_six`.
- **Pólya distributions**:
  - `polyaPMF`: multivariate Pólya distribution for draws with reinforcement from a non-empty urn
    `υ ≠ 0`, with `polyaPMF_apply`, `polyaPMF_apply_subset`, `polyaPMF_apply_of_mem_drawsSupp`,
    `support_polyaPMF`, sequential decomposition `polyaPMF_apply_eq_sum_accFiber`, and benchmark
    `polyaPMF_example_four_six`.

## Source correspondence

- **Section 4.2**:
  `hypergeometricPMF`, `hypergeometricPMF_apply`, `hypergeometricPMF_apply_of_drawsLe`,
  `hypergeometricPMF_apply_eq_sum_accFiber`, `hypergeometricPMF_example_four_six`.
- **Section 4.3**:
  `polyaPMF`, `polyaPMF_apply`, `polyaPMF_apply_of_mem_drawsSupp`,
  `polyaPMF_apply_eq_sum_accFiber`, `polyaPMF_example_four_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section SequentialHelpers

private lemma prod_natCast_div {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    (∏ i ∈ s, (f i : ℝ≥0∞) / (g i : ℝ≥0∞)) =
      ((∏ i ∈ s, f i : ℕ) : ℝ≥0∞) / ((∏ i ∈ s, g i : ℕ) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    ring

private lemma multinomial_mul_factorial_div_cancel {X : Type*} {K c d : ℕ} {φ : X →₀ ℕ}
    (hdeg : φ.degree = K) :
    (φ.multinomial : ℝ≥0∞) *
        (((multisetFactorial φ * c : ℕ) : ℝ≥0∞) / ((K.factorial * d : ℕ) : ℝ≥0∞)) =
      (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hnum : φ.multinomial * (multisetFactorial φ * c) = K.factorial * c := by
    rw [← mul_assoc, mul_comm φ.multinomial, multisetFactorial_mul_multinomial, hdeg]
  rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul, hnum, Nat.cast_mul, Nat.cast_mul,
    ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_left (c : ℝ≥0∞) (d : ℝ≥0∞)
    (by positivity) (ENNReal.natCast_ne_top K.factorial)

private lemma ennreal_nat_div_eq {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have h1 := ENNReal.mul_div_mul_left (a : ℝ≥0∞) (b : ℝ≥0∞)
    (by positivity : (d : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top d)
  have h2 := ENNReal.mul_div_mul_left (c : ℝ≥0∞) (d : ℝ≥0∞)
    (by positivity : (b : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top b)
  rw [← h1, ← h2, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  have hm1 : d * a = b * c := by linarith
  rw [hm1, mul_comm d b]

private lemma finsuppProd_update_succ {X : Type*} [DecidableEq X] (F : X → ℕ → ℕ)
    (h0 : ∀ x, F x 0 = 1) (φ : X →₀ ℕ) (a : X) :
    (φ + Finsupp.single a 1).prod F =
      F a (φ a + 1) * ∏ x ∈ φ.support.erase a, F x (φ x) := by
  set ψ : X →₀ ℕ := φ + Finsupp.single a 1
  have hsub : ψ.support ⊆ insert a φ.support :=
    Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert a φ.support)
      (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a φ.support))))
  have hprod : ψ.prod F = ∏ x ∈ insert a φ.support, F x (ψ x) :=
    Finset.prod_subset hsub fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, h0]
  rw [hprod, ← Finset.insert_erase (Finset.mem_insert_self a φ.support),
    Finset.prod_insert (Finset.notMem_erase a _)]
  simp only [Finset.erase_insert_eq_erase]
  have hψa : ψ a = φ a + 1 := by simp [ψ]
  rw [hψa]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hψx : ψ x = φ x := by
    simp [ψ, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hψx]

end SequentialHelpers

section Hypergeometric

/-- Normalization of `multisetChoose υ φ / υ.degree.choose K` over `drawsLeFinset K υ` when
`K ≤ υ.degree`. -/
theorem sum_drawsLeFinset_multisetChoose_div {X : Type*} (K : ℕ) (υ : X →₀ ℕ)
    (hK : K ≤ υ.degree) :
    ∑ φ ∈ drawsLeFinset K υ,
        (if φ.degree = K then
          (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
        else 0) = 1 := by
  have hcongr : ∑ φ ∈ drawsLeFinset K υ,
      (if φ.degree = K then (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
       else 0) =
      ∑ φ ∈ drawsLeFinset K υ,
        (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞) :=
    Finset.sum_congr rfl fun φ hφ ↦
      ite_eq_left (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hφ)).1
  rw [hcongr]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_drawsLeFinset_multisetChoose]
  have hpos : 0 < υ.degree.choose K := Nat.choose_pos hK
  exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)

/-- Vanishing of the hypergeometric weight outside `drawsLeFinset K υ`. -/
theorem hypergeometricWeight_eq_zero_of_notMem {X : Type*} (K : ℕ) (υ φ : X →₀ ℕ)
    (hφ : φ ∉ drawsLeFinset K υ) :
    (if φ.degree = K then (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
     else 0) = 0 := by
  rw [mem_drawsLeFinset_iff, drawsLe_iff] at hφ
  split_ifs with hdeg
  · have hnotle : ¬ φ ≤ υ := fun hle ↦ hφ ⟨hdeg, hle⟩
    simp [multisetChoose_eq_zero_of_not_le hnotle]
  · rfl

/-- Multivariate hypergeometric distribution for draws without replacement of size `K ≤ υ.degree`
from an urn `υ : X →₀ ℕ`. -/
def hypergeometricPMF {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hK : K ≤ υ.degree) : PMF (X →₀ ℕ) :=
  PMF.ofFinset
    (fun φ ↦ if φ.degree = K then
        (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
      else 0)
    (drawsLeFinset K υ)
    (sum_drawsLeFinset_multisetChoose_div K υ hK)
    (hypergeometricWeight_eq_zero_of_notMem K υ)

theorem hypergeometricPMF_def {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hK : K ≤ υ.degree) :
    hypergeometricPMF K υ hK = PMF.ofFinset
      (fun φ ↦ if φ.degree = K then
          (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
        else 0)
      (drawsLeFinset K υ)
      (sum_drawsLeFinset_multisetChoose_div K υ hK)
      (hypergeometricWeight_eq_zero_of_notMem K υ) := by rfl

@[simp, grind =]
theorem hypergeometricPMF_apply {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hK : K ≤ υ.degree)
    (φ : X →₀ ℕ) :
    hypergeometricPMF K υ hK φ =
      if φ.degree = K then (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞)
      else 0 := by
  rw [hypergeometricPMF_def]; rfl

/-- On valid submultiset draws `φ ≤_K υ`, `hypergeometricPMF K υ hK φ` equals
`multisetChoose υ φ / υ.degree.choose K`. -/
theorem hypergeometricPMF_apply_of_drawsLe {X : Type*} {K : ℕ} {υ φ : X →₀ ℕ} {hK : K ≤ υ.degree}
    (hφ : DrawsLe K φ υ) :
    hypergeometricPMF K υ hK φ =
      (multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose K : ℝ≥0∞) := by
  rw [hypergeometricPMF_apply, ite_eq_left (drawsLe_iff.mp hφ).1]

@[grind =]
theorem toReal_hypergeometricPMF_apply {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hK : K ≤ υ.degree)
    (φ : X →₀ ℕ) :
    (hypergeometricPMF K υ hK φ).toReal =
      if φ.degree = K then (multisetChoose υ φ : ℝ) / (υ.degree.choose K : ℝ)
      else 0 := by
  rw [hypergeometricPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  · exact ENNReal.toReal_zero

@[simp]
theorem support_hypergeometricPMF {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hK : K ≤ υ.degree) :
    (hypergeometricPMF K υ hK).support = (drawsLeFinset K υ : Set (X →₀ ℕ)) := by
  ext φ
  rw [PMF.mem_support_iff, hypergeometricPMF_apply, Finset.mem_coe, mem_drawsLeFinset_iff,
    drawsLe_iff]
  have hden_pos : 0 < υ.degree.choose K := Nat.choose_pos hK
  refine ⟨fun hne ↦ ?_, fun ⟨hdeg, hle⟩ ↦ ?_⟩
  · split_ifs at hne with hdeg
    · refine ⟨hdeg, not_not.mp fun hnotle ↦ hne ?_⟩
      simp [multisetChoose_eq_zero_of_not_le hnotle]
    · exact absurd rfl hne
  · rw [ite_eq_left hdeg, ne_eq, ENNReal.div_eq_zero_iff, not_or]
    have hnum_pos : 0 < multisetChoose υ φ := by
      rw [multisetChoose_eq_prod_support hle]
      exact Finset.prod_pos fun x _ ↦ Nat.choose_pos (hle x)
    exact ⟨by positivity, ENNReal.natCast_ne_top _⟩

private lemma prod_tsub_accPrefix_apply {X : Type*} {K : ℕ} (υ : X →₀ ℕ) (v : Fin K → X) :
    ∏ i : Fin K, (υ - accPrefix v i) (v i) =
      (acc v).prod fun x k ↦ (υ x).descFactorial k := by
  classical
  induction K with
  | zero => simp [acc_zero]
  | succ K ih =>
    rw [← Fin.snoc_init_self v, Fin.prod_univ_castSucc, acc_snoc]
    simp_rw [accPrefix_castSucc_snoc, Fin.snoc_castSucc, accPrefix_last_snoc, Fin.snoc_last]
    set u := Fin.init v
    set a := v (Fin.last K)
    rw [ih u, finsuppProd_update_succ (fun x k ↦ (υ x).descFactorial k)
      (fun x ↦ Nat.descFactorial_zero _) (acc u) a, Nat.descFactorial_succ, Finsupp.tsub_apply]
    by_cases ha : a ∈ (acc u).support
    · rw [Finsupp.prod, ← Finset.mul_prod_erase (acc u).support
        (fun x ↦ (υ x).descFactorial (acc u x)) ha]
      ring
    · rw [Finsupp.prod, Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha,
        Nat.descFactorial_zero]
      ring

private lemma prod_sub_fin (L K : ℕ) : ∏ i : Fin K, (L - i.1) = L.descFactorial K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_castSucc, Nat.descFactorial_succ, mul_comm]
    simp [ih]

/-- Sequential frequentist-learning decomposition of `hypergeometricPMF K υ hK φ` for `φ ≤_K υ`
as a sum over sequences `v ∈ accFiber K φ` of step-by-step urn sampling probabilities without
replacement. -/
theorem hypergeometricPMF_apply_eq_sum_accFiber {X : Type*} {K : ℕ} {υ φ : X →₀ ℕ}
    {hK : K ≤ υ.degree} (hφ : DrawsLe K φ υ) :
    hypergeometricPMF K υ hK φ =
      ∑ v ∈ accFiber K φ,
        ∏ i : Fin K, flrnPMF (υ - accPrefix v i) (tsub_accPrefix_ne_zero hK v i) (v i) := by
  obtain ⟨hdeg, hle⟩ := drawsLe_iff.mp hφ
  have hterm : ∀ v ∈ accFiber K φ,
      (∏ i : Fin K, flrnPMF (υ - accPrefix v i) (tsub_accPrefix_ne_zero hK v i) (v i)) =
        (((multisetFactorial φ * multisetChoose υ φ : ℕ) : ℝ≥0∞) /
          ((K.factorial * υ.degree.choose K : ℕ) : ℝ≥0∞)) := by
    intro v hv
    have hacc : acc v = φ := mem_accFiber_iff.mp hv
    simp_rw [flrnPMF_apply]
    rw [prod_natCast_div]
    congr 2
    · rw [prod_tsub_accPrefix_apply, hacc,
        multisetFactorial_eq_prod_of_support_subset (Finsupp.support_mono hle),
        multisetChoose_eq_prod_support hle, ← Finset.prod_mul_distrib]
      have hsub : φ.support ⊆ υ.support := Finsupp.support_mono hle
      rw [Finsupp.prod, Finset.prod_subset hsub (fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, Nat.descFactorial_zero])]
      exact Finset.prod_congr rfl fun x _ ↦ Nat.descFactorial_eq_factorial_mul_choose (υ x) (φ x)
    · have hdeg_i : ∀ i : Fin K, (υ - accPrefix v i).degree = υ.degree - i.1 := fun i ↦ by
        rw [degree_tsub_of_le ((accPrefix_le_acc v i).trans (hacc.symm ▸ hle)), degree_accPrefix]
      simp_rw [hdeg_i]
      rw [prod_sub_fin, Nat.descFactorial_eq_factorial_mul_choose]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_accFiber,
    ite_eq_left hdeg, multinomial_mul_factorial_div_cancel hdeg,
    hypergeometricPMF_apply_of_drawsLe hφ]

/-- Concrete two-colour benchmark for `hypergeometricPMF` on the urn `4|0⟩ + 6|1⟩` of size `10`
with draw size `3`, yielding probabilities `1/30, 3/10, 1/2, 1/6`. -/
theorem hypergeometricPMF_example_four_six :
    let υ : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 6
    let hK : 3 ≤ υ.degree := by simp [υ]
    hypergeometricPMF 3 υ hK (Finsupp.single 0 3) = 1 / 30 ∧
      hypergeometricPMF 3 υ hK (Finsupp.single 0 2 + Finsupp.single 1 1) = 3 / 10 ∧
      hypergeometricPMF 3 υ hK (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 / 2 ∧
      hypergeometricPMF 3 υ hK (Finsupp.single 1 3) = 1 / 6 := by
  dsimp only
  let υ : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 6
  let hK : 3 ≤ υ.degree := by simp [υ]
  have hdeg_υ : υ.degree = 10 := by simp [υ]
  have heval : ∀ (a b c d : ℕ) (hd : d ≠ 0) (hab : a + b = 3),
      (4).choose a * (6).choose b * d = c * (10).choose 3 →
      hypergeometricPMF 3 υ hK (Finsupp.single 0 a + Finsupp.single 1 b) =
        (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
    intro a b c d hd hab hcross
    set φ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
    have hdeg_φ : φ.degree = 3 := by simp [φ, hab]
    rw [hypergeometricPMF_apply, ite_eq_left hdeg_φ, hdeg_υ, multisetChoose_eq_prod_univ,
      Fin.prod_univ_two, show υ 0 = 4 by simp [υ], show υ 1 = 6 by simp [υ],
      show φ 0 = a by simp [φ], show φ 1 = b by simp [φ]]
    exact ennreal_nat_div_eq (by decide) hd hcross
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_zero (Finsupp.single (0 : Fin 2) 3), ← Finsupp.single_zero (1 : Fin 2),
      heval 3 0 1 30 (by decide) rfl (by decide)]; norm_num
  · rw [heval 2 1 3 10 (by decide) rfl (by decide)]; norm_num
  · rw [heval 1 2 1 2 (by decide) rfl (by decide)]; norm_num
  · rw [← zero_add (Finsupp.single (1 : Fin 2) 3), ← Finsupp.single_zero (0 : Fin 2),
      heval 0 3 1 6 (by decide) rfl (by decide)]; norm_num

end Hypergeometric

section Polya

/-- Normalization of `multisetMultichoose υ φ / υ.degree.multichoose K` over
`drawsSupp υ.support K` for a non-empty urn `υ ≠ 0`. -/
theorem sum_drawsSupp_multisetMultichoose_div {X : Type*} (K : ℕ) {υ : X →₀ ℕ} (hυ : υ ≠ 0) :
    ∑ φ ∈ drawsSupp υ.support K,
        (if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
          (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
        else 0) = 1 := by
  have hcongr : ∑ φ ∈ drawsSupp υ.support K,
      (if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
        (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
       else 0) =
      ∑ φ ∈ drawsSupp υ.support K,
        (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞) :=
    Finset.sum_congr rfl fun φ hφ ↦ by
      obtain ⟨hsub, hdeg⟩ := mem_drawsSupp_iff.mp hφ
      exact ite_eq_left ⟨fun x hx ↦ Finsupp.mem_support_iff.mp (hsub hx), hdeg⟩
  rw [hcongr]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_drawsSupp_multisetMultichoose hυ K]
  have hdeg_pos : 0 < υ.degree :=
    Nat.pos_of_ne_zero fun h0 ↦ hυ ((Finsupp.degree_eq_zero_iff υ).mp h0)
  have hmc_pos : 0 < υ.degree.multichoose K := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)

/-- Vanishing of the Pólya weight outside `drawsSupp υ.support K`. -/
theorem polyaWeight_eq_zero_of_notMem {X : Type*} (K : ℕ) (υ φ : X →₀ ℕ)
    (hφ : φ ∉ drawsSupp υ.support K) :
    (if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
      (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
     else 0) = 0 := by
  rw [mem_drawsSupp_iff] at hφ
  refine ite_eq_right fun ⟨hsub, hdeg⟩ ↦
    hφ ⟨fun x hx ↦ Finsupp.mem_support_iff.mpr (hsub x hx), hdeg⟩

/-- Multivariate Pólya distribution for draws with reinforcement of size `K` from a non-empty urn
`υ ≠ 0`. -/
def polyaPMF {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) : PMF (X →₀ ℕ) :=
  PMF.ofFinset
    (fun φ ↦ if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
        (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
      else 0)
    (drawsSupp υ.support K)
    (sum_drawsSupp_multisetMultichoose_div K hυ)
    (polyaWeight_eq_zero_of_notMem K υ)

theorem polyaPMF_def {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) :
    polyaPMF K υ hυ = PMF.ofFinset
      (fun φ ↦ if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
          (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
        else 0)
      (drawsSupp υ.support K)
      (sum_drawsSupp_multisetMultichoose_div K hυ)
      (polyaWeight_eq_zero_of_notMem K υ) := by rfl

@[simp, grind =]
theorem polyaPMF_apply {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) (φ : X →₀ ℕ) :
    polyaPMF K υ hυ φ =
      if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
        (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
      else 0 := by
  rw [polyaPMF_def]; rfl

/-- Pointwise evaluation of `polyaPMF` in terms of `φ.support ⊆ υ.support ∧ φ.degree = K`. -/
theorem polyaPMF_apply_subset {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) (φ : X →₀ ℕ)
    [Decidable (φ.support ⊆ υ.support)] :
    polyaPMF K υ hυ φ =
      if φ.support ⊆ υ.support ∧ φ.degree = K then
        (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞)
      else 0 := by
  rw [polyaPMF_apply]
  congr 1
  exact propext (and_congr_left' ⟨fun h x hx ↦ Finsupp.mem_support_iff.mpr (h x hx),
    fun h x hx ↦ Finsupp.mem_support_iff.mp (h hx)⟩)

/-- On draws `φ ∈ drawsSupp υ.support K`, `polyaPMF K υ hυ φ` equals
`multisetMultichoose υ φ / υ.degree.multichoose K`. -/
theorem polyaPMF_apply_of_mem_drawsSupp {X : Type*} {K : ℕ} {υ φ : X →₀ ℕ} {hυ : υ ≠ 0}
    (hφ : φ ∈ drawsSupp υ.support K) :
    polyaPMF K υ hυ φ =
      (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose K : ℝ≥0∞) := by
  obtain ⟨hsub, hdeg⟩ := mem_drawsSupp_iff.mp hφ
  rw [polyaPMF_apply, ite_eq_left ⟨fun x hx ↦ Finsupp.mem_support_iff.mp (hsub hx), hdeg⟩]

@[grind =]
theorem toReal_polyaPMF_apply {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) (φ : X →₀ ℕ) :
    (polyaPMF K υ hυ φ).toReal =
      if (∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K then
        (multisetMultichoose υ φ : ℝ) / (υ.degree.multichoose K : ℝ)
      else 0 := by
  rw [polyaPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  · exact ENNReal.toReal_zero

@[simp]
theorem support_polyaPMF {X : Type*} (K : ℕ) (υ : X →₀ ℕ) (hυ : υ ≠ 0) :
    (polyaPMF K υ hυ).support = (drawsSupp υ.support K : Set (X →₀ ℕ)) := by
  ext φ
  rw [PMF.mem_support_iff, polyaPMF_apply, Finset.mem_coe, mem_drawsSupp_iff]
  have hdeg_pos : 0 < υ.degree :=
    Nat.pos_of_ne_zero fun h0 ↦ hυ ((Finsupp.degree_eq_zero_iff υ).mp h0)
  have hmc_pos : 0 < υ.degree.multichoose K := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  have hiff : ((∀ x ∈ φ.support, υ x ≠ 0) ∧ φ.degree = K) ↔ φ.support ⊆ υ.support ∧ φ.degree = K :=
    and_congr_left' ⟨fun h x hx ↦ Finsupp.mem_support_iff.mpr (h x hx),
      fun h x hx ↦ Finsupp.mem_support_iff.mp (h hx)⟩
  refine ⟨fun hne ↦ ?_, fun hmem ↦ ?_⟩
  · split_ifs at hne with hcond
    · exact hiff.mp hcond
    · exact absurd rfl hne
  · rw [ite_eq_left (hiff.mpr hmem), ne_eq, ENNReal.div_eq_zero_iff, not_or]
    have hnum_pos := multisetMultichoose_pos υ φ
    exact ⟨by positivity, ENNReal.natCast_ne_top _⟩

private lemma prod_add_accPrefix_apply {X : Type*} {K : ℕ} (υ : X →₀ ℕ) (v : Fin K → X) :
    ∏ i : Fin K, (υ + accPrefix v i) (v i) =
      (acc v).prod fun x k ↦ (υ x).ascFactorial k := by
  classical
  induction K with
  | zero => simp [acc_zero]
  | succ K ih =>
    rw [← Fin.snoc_init_self v, Fin.prod_univ_castSucc, acc_snoc]
    simp_rw [accPrefix_castSucc_snoc, Fin.snoc_castSucc, accPrefix_last_snoc, Fin.snoc_last]
    set u := Fin.init v
    set a := v (Fin.last K)
    rw [ih u, finsuppProd_update_succ (fun x k ↦ (υ x).ascFactorial k)
      (fun x ↦ Nat.ascFactorial_zero _) (acc u) a, Nat.ascFactorial_succ, Finsupp.add_apply]
    by_cases ha : a ∈ (acc u).support
    · rw [Finsupp.prod, ← Finset.mul_prod_erase (acc u).support
        (fun x ↦ (υ x).ascFactorial (acc u x)) ha]
      ring
    · rw [Finsupp.prod, Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha,
        Nat.ascFactorial_zero]
      ring

private lemma prod_add_fin (L K : ℕ) : ∏ i : Fin K, (L + i.1) = L.ascFactorial K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_castSucc, Nat.ascFactorial_succ, mul_comm]
    simp [ih]

/-- Sequential frequentist-learning decomposition of `polyaPMF K υ hυ φ` for draws of degree `K`
supported inside `υ.support`, expressing `polyaPMF K υ hυ φ` as a sum over `v ∈ accFiber K φ` of
step-by-step urn sampling probabilities with reinforcement. -/
theorem polyaPMF_apply_eq_sum_accFiber {X : Type*} {K : ℕ} {υ φ : X →₀ ℕ} {hυ : υ ≠ 0}
    (hdeg : φ.degree = K) (hsupp : φ.support ⊆ υ.support) :
    polyaPMF K υ hυ φ =
      ∑ v ∈ accFiber K φ,
        ∏ i : Fin K, flrnPMF (υ + accPrefix v i) (add_accPrefix_ne_zero hυ v i) (v i) := by
  have hterm : ∀ v ∈ accFiber K φ,
      (∏ i : Fin K, flrnPMF (υ + accPrefix v i) (add_accPrefix_ne_zero hυ v i) (v i)) =
        (((multisetFactorial φ * multisetMultichoose υ φ : ℕ) : ℝ≥0∞) /
          ((K.factorial * υ.degree.multichoose K : ℕ) : ℝ≥0∞)) := by
    intro v hv
    have hacc : acc v = φ := mem_accFiber_iff.mp hv
    simp_rw [flrnPMF_apply]; rw [prod_natCast_div]
    congr 2
    · rw [prod_add_accPrefix_apply, hacc,
        multisetFactorial_eq_prod_of_support_subset hsupp,
        multisetMultichoose_def, ← Finset.prod_mul_distrib,
        Finsupp.prod, Finset.prod_subset hsupp (fun x _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, Nat.ascFactorial_zero])]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Nat.ascFactorial_eq_factorial_mul_choose', ← Nat.multichoose_eq]
    · have hdeg_i : ∀ i : Fin K, (υ + accPrefix v i).degree = υ.degree + i.1 := fun i ↦ by
        rw [map_add, degree_accPrefix]
      simp_rw [hdeg_i]
      rw [prod_add_fin, Nat.ascFactorial_eq_factorial_mul_choose', ← Nat.multichoose_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_accFiber,
    ite_eq_left hdeg, multinomial_mul_factorial_div_cancel hdeg,
    polyaPMF_apply_of_mem_drawsSupp (mem_drawsSupp_iff.mpr ⟨hsupp, hdeg⟩)]

/-- Concrete two-colour benchmark for `polyaPMF` on the urn `4|0⟩ + 6|1⟩` of size `10` with draw
size `3`, yielding probabilities `1/11, 3/11, 21/55, 14/55`. -/
theorem polyaPMF_example_four_six :
    let υ : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 6
    let hυ : υ ≠ 0 := by intro h; simpa [υ] using DFunLike.congr_fun h 0
    polyaPMF 3 υ hυ (Finsupp.single 0 3) = 1 / 11 ∧
      polyaPMF 3 υ hυ (Finsupp.single 0 2 + Finsupp.single 1 1) = 3 / 11 ∧
      polyaPMF 3 υ hυ (Finsupp.single 0 1 + Finsupp.single 1 2) = 21 / 55 ∧
      polyaPMF 3 υ hυ (Finsupp.single 1 3) = 14 / 55 := by
  dsimp only
  let υ : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 6
  let hυ : υ ≠ 0 := by intro h; simpa [υ] using DFunLike.congr_fun h 0
  have hsupp_υ : υ.support = Finset.univ := by ext i; fin_cases i <;> simp [υ]
  have hdeg_υ : υ.degree = 10 := by simp [υ]
  have heval : ∀ (a b c d : ℕ) (hd : d ≠ 0) (hab : a + b = 3),
      (4 + a - 1).choose a * (6 + b - 1).choose b * d = c * (12).choose 3 →
      polyaPMF 3 υ hυ (Finsupp.single 0 a + Finsupp.single 1 b) =
        (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
    intro a b c d hd hab hcross
    set φ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
    have hmem : φ ∈ drawsSupp υ.support 3 :=
      mem_drawsSupp_iff.mpr ⟨hsupp_υ ▸ Finset.subset_univ _, by simp [φ, hab]⟩
    rw [polyaPMF_apply_of_mem_drawsSupp hmem, hdeg_υ, multisetMultichoose_def, hsupp_υ,
      Fin.prod_univ_two, show υ 0 = 4 by simp [υ], show υ 1 = 6 by simp [υ],
      show φ 0 = a by simp [φ], show φ 1 = b by simp [φ],
      Nat.multichoose_eq, Nat.multichoose_eq, Nat.multichoose_eq]
    exact ennreal_nat_div_eq (by decide) hd hcross
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_zero (Finsupp.single (0 : Fin 2) 3), ← Finsupp.single_zero (1 : Fin 2),
      heval 3 0 1 11 (by decide) rfl (by decide)]; norm_num
  · rw [heval 2 1 3 11 (by decide) rfl (by decide)]; norm_num
  · rw [heval 1 2 21 55 (by decide) rfl (by decide)]; norm_num
  · rw [← zero_add (Finsupp.single (1 : Fin 2) 3), ← Finsupp.single_zero (0 : Fin 2),
      heval 0 3 14 55 (by decide) rfl (by decide)]; norm_num

end Polya

end

end Papers.arxiv_2110_02155
