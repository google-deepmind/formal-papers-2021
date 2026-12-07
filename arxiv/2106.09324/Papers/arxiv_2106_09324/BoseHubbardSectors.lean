module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Sowa, J. Fransson, "Solving the
   Bose-Hubbard model in new ways", arXiv:2106.09324 (v3), https://arxiv.org/abs/2106.09324,
   DOI: https://doi.org/10.22331/q-2022-06-02-728. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.TridiagonalOperator
public import Papers.arxiv_2106_09324.BoseHubbardHamiltonian
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bounded $k$-Particle Sector Hamiltonians and Single-Particle Toeplitz Spectrum

Formalizes the bounded $k$-particle sector operator `bhOnKParticle`, the single-particle ($k = 1$)
Toeplitz conjugation `bhOnKParticle_one_conj`, exact spectrum, $t = 0$ degeneration, approximate
eigenfunctions, and negative-$t$ interval erratum from Subsection 2.2 of Sowa and Fransson,
*Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under standard Lean axioms.

## Source correspondence

Subsection 2.2 (`Block_factorization`, `Toep`, lines 165–190) of
`Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`). At line 187, $[-\mu - 2t,
-\mu + 2t]$ is empty when $t < 0$ (e.g. $t = -0.1, \mu = 0$ in Figure 1; see
`toep_printed_Icc_empty_of_neg` and `toep_counterexample_neg_t`); the exact spectrum is
`Complex.ofReal '' Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|)`.
-/

public section

namespace Papers.arxiv_2106_09324

open scoped BigOperators InnerProductSpace ENNReal

/-! ### Bounded $k$-Particle Sector Operators -/

private lemma norm_sq_coreToHilbert (g : ArithmeticCore) :
    ‖coreToHilbert g‖ ^ 2 = ∑ m ∈ g.support, ‖g m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (coreToHilbert g)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simp only [coreToHilbert_apply, Real.rpow_two] at h
  rw [h, tsum_eq_sum]; intro m hm; simp [Finsupp.notMem_support_iff.mp hm]

private lemma norm_coreToHilbert_le_of_coeff_le {g f : ArithmeticCore} {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ m : ℕ+, ‖g m‖ ≤ C * ‖f m‖) : ‖coreToHilbert g‖ ≤ C * ‖coreToHilbert f‖ := by
  have hsub : g.support ⊆ f.support := fun m hm ↦ Finsupp.mem_support_iff.mpr fun hf0 ↦
    Finsupp.mem_support_iff.mp hm (norm_le_zero_iff.mp (by simpa [hf0] using hcoeff m))
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  calc ‖coreToHilbert g‖ ^ 2 = ∑ m ∈ g.support, ‖g m‖ ^ 2 := norm_sq_coreToHilbert g
    _ ≤ ∑ m ∈ f.support, (C * ‖f m‖) ^ 2 :=
        (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoeff m) 2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
    _ = (C * ‖coreToHilbert f‖) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, ← norm_sq_coreToHilbert]

/-- Uniform $\ell_2$-bound for `orderCore` on `kParticleCore k`. -/
theorem norm_coreToHilbert_orderCore_le {U μ : ℝ} {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : ‖coreToHilbert (orderCore U μ f)‖ ≤
      (|U| / 2 * (k : ℝ) ^ 2 + (|U| / 2 + |μ|) * (k : ℝ)) * ‖coreToHilbert f‖ := by
  refine norm_coreToHilbert_le_of_coeff_le (by positivity) fun m ↦ ?_
  rw [orderCore_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hm : totalOmega m = k
  · have hQ : (sqOmega m : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast hm ▸ sqOmega_le_totalOmega_sq m
    have htri : |U / 2 + μ| ≤ |U| / 2 + |μ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast,
      Nat.abs_cast, hm]; gcongr
  · simp [(mem_kParticleCore_iff k f).mp hf m hm]

private lemma divPrime_filter_card_le (y : ℕ+) {r : ℕ+ → Nat.Primes}
    (hr_inj : Function.Injective r) (s : Finset ℕ+) :
    (s.filter fun n ↦ (r n : ℕ) ∣ (y : ℕ)).card ≤ totalOmega y := by
  refine (Finset.card_le_card_of_injOn (fun n ↦ (r n : ℕ)) (fun n hn ↦ Nat.mem_primeFactors.mpr
    ⟨(r n).prop, (Finset.mem_filter.mp hn).2, y.ne_zero⟩)
    fun _ _ _ _ hab ↦ hr_inj (Nat.Primes.coe_nat_injective hab)).trans ?_
  rw [totalOmega_def, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    y.ne_zero (Nat.dvd_of_mem_primeFactors hp)

private lemma sum_primeMult_filter_le (m : ℕ+) {p : ℕ+ → Nat.Primes}
    (hp_inj : Function.Injective p) (s : Finset ℕ+) :
    ∑ n ∈ s.filter fun n ↦ (p n : ℕ) ∣ (m : ℕ), primeMult (p n) m ≤ totalOmega m := by
  rw [totalOmega_def, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization]
  refine Finset.sum_le_sum_of_injOn (fun n ↦ (p n : ℕ))
    (fun _ _ _ _ hab ↦ hp_inj (Nat.Primes.coe_nat_injective hab)) (fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      exact Nat.mem_primeFactors.mpr ⟨(p n).prop, (Finset.mem_filter.mp hn).2, m.ne_zero⟩)
    (fun _ _ ↦ (primeMult_def _ _).le) (fun _ _ _ ↦ Nat.zero_le _)

private lemma pnat_mul_right_cancel' {a b c : ℕ+} (h : a * c = b * c) : a = b :=
  PNat.coe_injective (Nat.eq_of_mul_eq_mul_right c.pos (congr_arg PNat.val h))

private noncomputable def hopHalfFun (p q : ℕ+ → Nat.Primes) (f : ArithmeticCore)
    (m : ℕ+) : ℂ :=
  ∑ n ∈ Finset.Icc 1 m, if h : (p n : ℕ) ∣ (m : ℕ) then
    (Real.sqrt ((primeMult (q n) m : ℝ) + 1) : ℂ) *
      (Real.sqrt (primeMult (p n) m : ℝ) : ℂ) * f (divPrime m (p n) h * (q n : ℕ+)) else 0

private lemma sum_hopHalfFun_sq_le {p q : ℕ+ → Nat.Primes} (hp_inj : Function.Injective p)
    (hq_inj : Function.Injective q) {k : ℕ} {f : ArithmeticCore} (hf : f ∈ kParticleCore k)
    (S : Finset ℕ+) : ∑ m ∈ S, ‖hopHalfFun p q f m‖ ^ 2 ≤
      (k : ℝ) ^ 2 * ((k : ℝ) + 1) * ‖coreToHilbert f‖ ^ 2 := by
  let N : ℕ+ := S.sup id
  let w : ℕ+ → ℕ+ → ℝ := fun m n ↦ if (p n : ℕ) ∣ (m : ℕ) then
    Real.sqrt ((primeMult (q n) m : ℝ) + 1) * Real.sqrt (primeMult (p n) m : ℝ) else 0
  let amp : ℕ+ → ℕ+ → ℝ := fun m n ↦
    if h : (p n : ℕ) ∣ (m : ℕ) then ‖f (divPrime m (p n) h * (q n : ℕ+))‖ else 0
  have hrow : ∀ m ∈ S, ‖hopHalfFun p q f m‖ ^ 2 ≤
      (k : ℝ) * ((k : ℝ) + 1) * ∑ n ∈ Finset.Icc 1 N, amp m n ^ 2 := fun m hm ↦ by
    by_cases hmk : totalOmega m = k
    · let sm := (Finset.Icc 1 m).filter fun n ↦ (p n : ℕ) ∣ (m : ℕ)
      have hnorm_le : ‖hopHalfFun p q f m‖ ≤ ∑ n ∈ sm, w m n * amp m n := by
        rw [hopHalfFun, ← Finset.sum_subset (Finset.filter_subset _ (Finset.Icc 1 m))
          fun n hnm hn ↦ dite_eq_right_iff.mpr fun hd ↦ False.elim <|
            hn (Finset.mem_filter.mpr ⟨hnm, hd⟩)]
        exact (norm_sum_le sm _).trans (Finset.sum_le_sum fun n hn ↦ by
          simp only [(Finset.mem_filter.mp hn).2, ↓reduceDIte, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), w, amp, ↓reduceIte, le_rfl])
      have hw_sum : ∑ n ∈ sm, w m n ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
        have hp_sum : ∑ n ∈ sm, (primeMult (p n) m : ℝ) ≤ k := by
          rw [← Nat.cast_sum]
          exact_mod_cast (sum_primeMult_filter_le m hp_inj (Finset.Icc 1 m)).trans_eq hmk
        calc ∑ n ∈ sm, w m n ^ 2
            = ∑ n ∈ sm, ((primeMult (q n) m : ℝ) + 1) * (primeMult (p n) m : ℝ) :=
              Finset.sum_congr rfl fun n hn ↦ by
                simp only [w, (Finset.mem_filter.mp hn).2, ↓reduceIte, mul_pow,
                  Real.sq_sqrt (Nat.cast_nonneg _),
                  Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (primeMult (q n) m : ℝ) + 1)]
          _ ≤ ∑ n ∈ sm, ((k : ℝ) + 1) * (primeMult (p n) m : ℝ) := Finset.sum_le_sum fun n _ ↦ by
              have : (primeMult (q n) m : ℝ) ≤ k := by
                exact_mod_cast (primeMult_le_totalOmega (q n) m).trans_eq hmk
              gcongr
          _ ≤ (k : ℝ) * ((k : ℝ) + 1) := by rw [← Finset.mul_sum]; nlinarith
      have hsub : sm ⊆ Finset.Icc 1 N := (Finset.filter_subset _ _).trans
        (Finset.Icc_subset_Icc_right (Finset.le_sup (f := id) hm))
      calc ‖hopHalfFun p q f m‖ ^ 2 ≤ (∑ n ∈ sm, w m n * amp m n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑ n ∈ sm, w m n ^ 2) * ∑ n ∈ sm, amp m n ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq sm _ _
        _ ≤ ((k : ℝ) * ((k : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 N, amp m n ^ 2 :=
            mul_le_mul hw_sum (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    · have hz : hopHalfFun p q f m = 0 := Finset.sum_eq_zero fun n _ ↦ dite_eq_right_iff.mpr
        fun hd ↦ by
          have hdm := congr_arg totalOmega (divPrime_mul hd)
          rw [totalOmega_mul, totalOmega_prime] at hdm
          rw [(mem_kParticleCore_iff k f).mp hf _
            (by rw [totalOmega_mul, totalOmega_prime, hdm]; exact hmk), mul_zero]
      rw [hz, norm_zero, sq, zero_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcol n (_ : n ∈ Finset.Icc 1 N) : ∑ m ∈ S, amp m n ^ 2 ≤
      ∑ x ∈ f.support.filter (fun x : ℕ+ ↦ (q n : ℕ) ∣ (x : ℕ)), ‖f x‖ ^ 2 := by
    classical
    let φ : ℕ+ → ℕ+ := fun m ↦
      if h : (p n : ℕ) ∣ (m : ℕ) then divPrime m (p n) h * (q n : ℕ+) else 1
    let T : Finset ℕ+ := S.filter fun m ↦
      ∃ h : (p n : ℕ) ∣ (m : ℕ), divPrime m (p n) h * (q n : ℕ+) ∈ f.support
    rw [← (Finset.sum_subset (Finset.filter_subset _ S) fun m hm hmn ↦ by
      simp only [amp]; split_ifs with hd
      · simp [Finsupp.notMem_support_iff.mp fun hs ↦ hmn (Finset.mem_filter.mpr ⟨hm, hd, hs⟩)]
      · simp : ∑ m ∈ T, amp m n ^ 2 = ∑ m ∈ S, amp m n ^ 2)]
    refine Finset.sum_le_sum_of_injOn φ (fun m₁ hm₁ m₂ hm₂ hφ ↦ ?_) (fun x hx ↦ ?_)
      (fun m hm ↦ by rcases (Finset.mem_filter.mp hm).2 with ⟨hd, _⟩; simp [amp, φ, hd])
      (fun _ _ _ ↦ sq_nonneg _)
    · obtain ⟨h₁, _⟩ := (Finset.mem_filter.mp hm₁).2
      obtain ⟨h₂, _⟩ := (Finset.mem_filter.mp hm₂).2
      simp only [φ, h₁, h₂, ↓reduceDIte] at hφ
      rw [← divPrime_mul h₁, ← divPrime_mul h₂, pnat_mul_right_cancel' hφ]
    · rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      obtain ⟨hd, hmem⟩ := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_filter, φ, hd, ↓reduceDIte]
      exact ⟨hmem, by rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _⟩
  have hcol_sum : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ S, amp m n ^ 2 ≤ (k : ℝ) * ‖coreToHilbert f‖ ^ 2 := by
    refine (Finset.sum_le_sum hcol).trans ?_
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, norm_sq_coreToHilbert f, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]).trans_le
      (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (by
        have hxk : totalOmega x = k := by_contra fun hne ↦
          (Finsupp.mem_support_iff.mp hx) ((mem_kParticleCore_iff k f).mp hf x hne)
        exact_mod_cast (divPrime_filter_card_le x hq_inj (Finset.Icc 1 N)).trans_eq hxk)
        (sq_nonneg _))
  exact ((Finset.sum_le_sum hrow).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])).trans
    ((mul_le_mul_of_nonneg_left hcol_sum (by positivity)).trans_eq (by ring))

/-- Uniform $\ell_2$-bound for `hopCore` on `kParticleCore k`. -/
theorem norm_coreToHilbert_hopCore_le {k : ℕ} {f : ArithmeticCore} (hf : f ∈ kParticleCore k) :
    ‖coreToHilbert (hopCore f)‖ ≤ (2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * ‖coreToHilbert f‖ := by
  let S := (hopCore f).support
  let g₁ := hopHalfFun nthPrime (fun n ↦ nthPrime (n + 1)) f
  let g₂ := hopHalfFun (fun n ↦ nthPrime (n + 1)) nthPrime f
  let C := (k : ℝ) * Real.sqrt ((k : ℝ) + 1) * ‖coreToHilbert f‖
  have hCsq : (k : ℝ) ^ 2 * ((k : ℝ) + 1) * ‖coreToHilbert f‖ ^ 2 = C ^ 2 := by
    simp only [C, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have h1 := (sum_hopHalfFun_sq_le nthPrime_inj succPrime_inj hf S).trans_eq hCsq
  have h2 := (sum_hopHalfFun_sq_le succPrime_inj nthPrime_inj hf S).trans_eq hCsq
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖coreToHilbert (hopCore f)‖ ^ 2
      = ∑ m ∈ S, ‖g₁ m + g₂ m‖ ^ 2 := (norm_sq_coreToHilbert _).trans <|
        Finset.sum_congr rfl fun m _ ↦ by rw [hopCore_apply_sum_Icc, Finset.sum_add_distrib]; rfl
    _ ≤ ∑ m ∈ S, (2 * ‖g₁ m‖ ^ 2 + 2 * ‖g₂ m‖ ^ 2) := Finset.sum_le_sum fun m _ ↦ by
        nlinarith [norm_add_le (g₁ m) (g₂ m), sq_nonneg (‖g₁ m‖ - ‖g₂ m‖),
          norm_nonneg (g₁ m + g₂ m)]
    _ = 2 * ∑ m ∈ S, ‖g₁ m‖ ^ 2 + 2 * ∑ m ∈ S, ‖g₂ m‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (2 * C) ^ 2 := by nlinarith
    _ = ((2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * ‖coreToHilbert f‖) ^ 2 := by simp only [C]; ring

/-- Uniform $\ell_2$-bound for `bhCore` on `kParticleCore k`. -/
theorem norm_coreToHilbert_bhCore_le {U μ t : ℝ} {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : ‖coreToHilbert (bhCore U μ t f)‖ ≤
      (|U| / 2 * (k : ℝ) ^ 2 + (|U| / 2 + |μ|) * (k : ℝ) +
        2 * |t| * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * ‖coreToHilbert f‖ := by
  rw [bhCore_def, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add (norm_coreToHilbert_orderCore_le hf)
    (mul_le_mul_of_nonneg_left (norm_coreToHilbert_hopCore_le hf) (abs_nonneg t))).trans_eq
    (by ring)

/-- Every element of `kParticleCore k` embeds into `kParticleSpace k`. -/
theorem coreToHilbert_mem_kParticleSpace {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : coreToHilbert f ∈ kParticleSpace k := by
  rw [mem_kParticleSpace_iff]; intro n hn; rw [coreToHilbert_apply]
  exact (mem_kParticleCore_iff k f).mp hf n hn

scoped instance instCompleteSpaceKParticleSpace (k : ℕ) : CompleteSpace (kParticleSpace k) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_kParticleSpace k).isComplete

private noncomputable def kCoreToSpace (k : ℕ) : kParticleCore k →ₗ[ℂ] kParticleSpace k where
  toFun f := ⟨coreToHilbert f.1, coreToHilbert_mem_kParticleSpace f.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

private noncomputable def bhCoreK (U μ t : ℝ) (k : ℕ) :
    kParticleCore k →ₗ[ℂ] kParticleSpace k where
  toFun f := ⟨coreToHilbert (bhCore U μ t f.1),
    coreToHilbert_mem_kParticleSpace (bhCore_mem_kParticleCore f.2)⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

private lemma denseRange_kCoreToSpace (k : ℕ) : DenseRange (kCoreToSpace k) := by
  rw [Metric.denseRange_iff]; intro y ε hε
  rcases Metric.mem_closure_iff.mp ((SetLike.ext_iff.mp
      (kParticleSpace_eq_topologicalClosure_span k) _).mp y.2) ε hε with ⟨v, hv_mem, hv_dist⟩
  have hspan : Submodule.span ℂ (delta '' {n : ℕ+ | totalOmega n = k}) =
      (kParticleCore k).map coreToHilbert := by
    rw [kParticleCore_eq_span k, Submodule.map_span]; congr 1; ext x
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨_, ⟨n, hn, rfl⟩, h ▸ coreToHilbert_single_one n⟩,
      fun ⟨_, ⟨n, hn, rfl⟩, h⟩ ↦ ⟨n, hn, h ▸ (coreToHilbert_single_one n).symm⟩⟩
  rw [hspan] at hv_mem; rcases Submodule.mem_map.mp hv_mem with ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, by simpa [kCoreToSpace, Subtype.dist_eq] using hv_dist⟩

private lemma norm_bhCoreK_le (U μ t : ℝ) (k : ℕ) (f : kParticleCore k) :
    ‖bhCoreK U μ t k f‖ ≤ (|U| / 2 * (k : ℝ) ^ 2 + (|U| / 2 + |μ|) * (k : ℝ) +
        2 * |t| * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * ‖kCoreToSpace k f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe]; exact norm_coreToHilbert_bhCore_le f.2

/-- Bounded continuous linear Bose-Hubbard Hamiltonian on the $k$-particle sector
`kParticleSpace k`, extending `bhCore` from `kParticleCore k`. -/
noncomputable def bhOnKParticle (U μ t : ℝ) (k : ℕ) : kParticleSpace k →L[ℂ] kParticleSpace k :=
  (bhCoreK U μ t k).extendOfNorm (kCoreToSpace k)

/-- Agreement of `bhOnKParticle` with `bhCore` on the dense $k$-particle core `kParticleCore k`. -/
theorem bhOnKParticle_apply_core (U μ t : ℝ) (k : ℕ) (f : ArithmeticCore)
    (hf : f ∈ kParticleCore k) :
    bhOnKParticle U μ t k ⟨coreToHilbert f, coreToHilbert_mem_kParticleSpace hf⟩ =
      ⟨coreToHilbert (bhCore U μ t f),
        coreToHilbert_mem_kParticleSpace (bhCore_mem_kParticleCore hf)⟩ :=
  LinearMap.extendOfNorm_eq (denseRange_kCoreToSpace k) ⟨_, norm_bhCoreK_le U μ t k⟩ ⟨f, hf⟩

/-- Explicit operator norm bound on `bhOnKParticle`. -/
theorem norm_bhOnKParticle_le (U μ t : ℝ) (k : ℕ) :
    ‖bhOnKParticle U μ t k‖ ≤ |U| / 2 * (k : ℝ) ^ 2 + (|U| / 2 + |μ|) * (k : ℝ) +
      2 * |t| * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_kCoreToSpace k) (by positivity)
    (norm_bhCoreK_le U μ t k)

/-- Symmetry of `bhOnKParticle` on the Hilbert space `kParticleSpace k`. -/
theorem bhOnKParticle_isSymmetric (U μ t : ℝ) (k : ℕ) :
    (bhOnKParticle U μ t k : kParticleSpace k →ₗ[ℂ] kParticleSpace k).IsSymmetric := by
  have hd := denseRange_kCoreToSpace k
  intro x y
  refine hd.induction_on x (isClosed_eq ((bhOnKParticle U μ t k).continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) fun f ↦
    hd.induction_on y (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (bhOnKParticle U μ t k).continuous)) fun g ↦ ?_
  dsimp only [kCoreToSpace, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ContinuousLinearMap.coe_coe]
  rw [bhOnKParticle_apply_core U μ t k f.1 f.2, bhOnKParticle_apply_core U μ t k g.1 g.2]
  exact inner_coreToHilbert_bhCore U μ t f.1 g.1

/-- Self-adjointness of `bhOnKParticle` on `kParticleSpace k`. -/
theorem bhOnKParticle_isSelfAdjoint (U μ t : ℝ) (k : ℕ) :
    IsSelfAdjoint (bhOnKParticle U μ t k) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (bhOnKParticle_isSymmetric U μ t k)

/-! ### Single-Particle Space ($k = 1$) and Isomorphism with $\ell_2(\mathbb{N})$ -/

/-- Every enumerated prime has total prime multiplicity $\Omega(p_{i+1}) = 1$. -/
theorem totalOmega_nthPrime (i : ℕ) :
    totalOmega (nthPrime ⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = 1 := totalOmega_prime _

/-- Positive integers with $\Omega(n) = 1$ are precisely the enumerated primes $p_{i+1}$. -/
theorem totalOmega_eq_one_iff {n : ℕ+} :
    totalOmega n = 1 ↔ ∃ i : ℕ, n = (nthPrime ⟨i + 1, Nat.succ_pos i⟩ : ℕ+) := by
  refine ⟨fun hn ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ totalOmega_nthPrime i⟩
  rw [totalOmega_def, ArithmeticFunction.cardFactors_apply] at hn
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hn
  have hprod := Nat.prod_primeFactorsList n.ne_zero; rw [hp, List.prod_singleton] at hprod
  obtain ⟨k, hk⟩ := nthPrime_surjective
    ⟨(n : ℕ), hprod ▸ Nat.prime_of_mem_primeFactorsList (hp ▸ List.mem_singleton_self p)⟩
  exact ⟨(k : ℕ) - 1, PNat.coe_injective <| by
    rw [show (⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k from
      PNat.coe_injective (by change (k : ℕ) - 1 + 1 = (k : ℕ); have := k.pos; omega), hk]; rfl⟩

/-- Every single-particle basis ket $\delta_{p_{i+1}}$ belongs to `kParticleSpace 1`. -/
theorem delta_nthPrime_mem_kParticleOne (i : ℕ) :
    delta (nthPrime ⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ∈ kParticleSpace 1 := by
  rw [mem_kParticleSpace_iff]; intro n hn; rw [delta_apply]
  split_ifs with h; exacts [False.elim (hn (h ▸ totalOmega_nthPrime i)), rfl]

private def pnatIdx (i : ℕ) : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
private noncomputable def primeIdx (i : ℕ) : ℕ+ := (nthPrime (pnatIdx i) : ℕ+)
private noncomputable def pBasis (i : ℕ) : ArithmeticCore := Finsupp.single (primeIdx i) 1

private lemma pBasis_mem_kParticleCore (i : ℕ) : pBasis i ∈ kParticleCore 1 := by
  rw [mem_kParticleCore_iff]; intro n hn
  simp [pBasis, show n ≠ primeIdx i from fun h ↦ hn (h ▸ totalOmega_nthPrime i)]

private lemma primeIdx_inj : Function.Injective primeIdx := fun i j h ↦ by
  have hv := congr_arg PNat.val (nthPrime_inj (Nat.Primes.coe_pnat_injective h))
  change i + 1 = j + 1 at hv; omega

private lemma mem_range_primeIdx_iff (n : ℕ+) : n ∈ Set.range primeIdx ↔ totalOmega n = 1 := by
  rw [totalOmega_eq_one_iff]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Unitary equivalence between `kParticleSpace 1` and $\ell_2(\mathbb{N})$, identifying
$\delta_{p_{i+1}}$ with the standard basis vector $e_i$. -/
noncomputable def kParticleOneEquivL2 :
    kParticleSpace 1 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ (f : ArithmeticHilbert) (primeIdx i),
    memℓp_gen (((lp.memℓp (f : ArithmeticHilbert)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).comp_injective primeIdx_inj)⟩
  invFun g := ⟨⟨Function.extend primeIdx g (0 : ℕ+ → ℂ), by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine memℓp_gen ((primeIdx_inj.summable_iff fun n hn ↦ ?_).mp (by
      simpa [Function.comp_def, primeIdx_inj.extend_apply] using (lp.memℓp g).summable hpos))
    rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, norm_zero, Real.zero_rpow hpos.ne']⟩, by
    rw [mem_kParticleSpace_iff]; intro n hn
    exact (Function.extend_apply' _ _ _ fun h ↦ hn ((mem_range_primeIdx_iff n).mp h)).trans rfl⟩
  left_inv f := by
    ext n; by_cases hn : n ∈ Set.range primeIdx
    · obtain ⟨i, rfl⟩ := hn; exact primeIdx_inj.extend_apply _ _ i
    · exact (Function.extend_apply' _ _ _ hn).trans (((mem_kParticleSpace_iff 1 f).mp f.2 n
        fun h ↦ hn ((mem_range_primeIdx_iff n).mpr h)).symm)
  right_inv g := by ext i; exact primeIdx_inj.extend_apply _ _ i
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change ‖(⟨fun i ↦ (f : ArithmeticHilbert) (primeIdx i), _⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ =
      ‖(f : ArithmeticHilbert)‖
    rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne',
      lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    exact primeIdx_inj.tsum_eq (f := fun n : ℕ+ ↦ ‖(f : ArithmeticHilbert) n‖ ^ _) fun n hn ↦ by
      rw [mem_range_primeIdx_iff]; by_contra hne
      simp [Function.mem_support, (mem_kParticleSpace_iff 1 f).mp f.2 n hne] at hn

/-- Coordinate formula for `kParticleOneEquivL2`. -/
@[simp] theorem kParticleOneEquivL2_apply (f : kParticleSpace 1) (i : ℕ) :
    kParticleOneEquivL2 f i = (f : ArithmeticHilbert) (nthPrime ⟨i + 1, Nat.succ_pos i⟩) := by rfl

/-- Inverse coordinate formula for `kParticleOneEquivL2`. -/
theorem kParticleOneEquivL2_symm_apply (g : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (kParticleOneEquivL2.symm g : ArithmeticHilbert) (nthPrime ⟨i + 1, Nat.succ_pos i⟩) = g i := by
  exact primeIdx_inj.extend_apply _ _ i

/-- `kParticleOneEquivL2` maps the prime basis ket $\delta_{p_{i+1}}$ to $e_i$. -/
@[simp] theorem kParticleOneEquivL2_delta (i : ℕ) :
    kParticleOneEquivL2 ⟨delta (nthPrime ⟨i + 1, Nat.succ_pos i⟩ : ℕ+),
      delta_nthPrime_mem_kParticleOne i⟩ = lp.single 2 i (1 : ℂ) := by
  ext j; classical
  rw [kParticleOneEquivL2_apply, delta_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  exacts [rfl, False.elim (h2 (primeIdx_inj h1)), False.elim (h1 (congrArg primeIdx h2)), rfl]

/-- `kParticleOneEquivL2.symm` maps `lp.single 2 i c` to $c\,\delta_{p_{i+1}}$. -/
@[simp] theorem kParticleOneEquivL2_symm_single (i : ℕ) (c : ℂ) :
    kParticleOneEquivL2.symm (lp.single 2 i c) =
      c • ⟨delta (nthPrime ⟨i + 1, Nat.succ_pos i⟩ : ℕ+),
        delta_nthPrime_mem_kParticleOne i⟩ := by
  apply kParticleOneEquivL2.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, kParticleOneEquivL2_delta]
  classical
  ext j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs <;> ring

/-! ### Toeplitz Conjugation and Exact $k = 1$ Spectrum (`Toep`) -/

private lemma sqOmega_prime (p : Nat.Primes) : sqOmega (p : ℕ+) = 1 := by
  rw [sqOmega_def, Nat.Primes.coe_pnat_nat, p.prop.primeFactors]; simp [p.prop.factorization_self]

private lemma orderCore_pBasis (U μ : ℝ) (i : ℕ) :
    orderCore U μ (pBasis i) = ((-μ : ℝ) : ℂ) • pBasis i := by
  rw [pBasis, primeIdx, orderCore_single, sqOmega_prime, totalOmega_prime]; congr 1; push_cast; ring

private lemma create_annihil_single_prime (p q r : Nat.Primes) :
    createCore p (annihilCore q (Finsupp.single (r : ℕ+) 1)) =
      if q = r then Finsupp.single (p : ℕ+) 1 else 0 := by
  split_ifs with hqr
  · subst hqr; have hd : (q : ℕ) ∣ ((q : ℕ+) : ℕ) := by rw [Nat.Primes.coe_pnat_nat]
    rw [annihilCore_single_of_dvd q hd, primeMult_prime_self, divPrime_prime_self hd]
    simp [createCore_single]
  · rw [annihilCore_single_of_not_dvd q fun hd ↦ hqr <| by
      rw [Nat.Primes.coe_pnat_nat, Nat.dvd_prime r.prop] at hd
      exact Nat.Primes.coe_nat_injective (hd.resolve_left q.prop.ne_one), map_zero]

private lemma pnatIdx_zero : pnatIdx 0 = 1 := rfl
private lemma pnatIdx_succ (k : ℕ) : pnatIdx (k + 1) = pnatIdx k + 1 := PNat.coe_injective rfl

private lemma hopBondCore_pBasis (n : ℕ+) (j : ℕ) :
    hopBondCore n (pBasis j) =
      (if n + 1 = pnatIdx j then Finsupp.single (nthPrime n : ℕ+) 1 else 0) +
        (if n = pnatIdx j then pBasis (j + 1) else 0) := by
  simp only [hopBondCore_def, LinearMap.add_apply, LinearMap.comp_apply, pBasis, primeIdx,
    create_annihil_single_prime, nthPrime_inj.eq_iff]
  by_cases h1 : n + 1 = pnatIdx j <;> by_cases h2 : n = pnatIdx j <;> simp [h1, h2, pnatIdx_succ]

private lemma hopCore_pBasis_zero : hopCore (pBasis 0) = pBasis 1 := by
  classical
  rw [hopCore_eq_finsum, finsum_eq_sum_of_support_subset _ (s := {1}) fun n hn ↦ ?_,
    Finset.sum_singleton, hopBondCore_pBasis]
  · simp [pnatIdx_zero, show (1 : ℕ+) + 1 ≠ 1 by decide]
  · by_contra hne; apply hn; rw [hopBondCore_pBasis, pnatIdx_zero]
    have hns : n + 1 ≠ 1 := fun h ↦ by
      have := congr_arg PNat.val h; change (n : ℕ) + 1 = 1 at this; have := n.pos; omega
    simp [hns, show n ≠ 1 from by simpa using hne]

private lemma hopCore_pBasis_succ (k : ℕ) :
    hopCore (pBasis (k + 1)) = pBasis k + pBasis (k + 2) := by
  classical
  have hne_s : pnatIdx k ≠ pnatIdx (k + 1) :=
    fun h ↦ by have := congr_arg PNat.val h; change k + 1 = k + 2 at this; omega
  rw [hopCore_eq_finsum, finsum_eq_sum_of_support_subset _
      (s := {pnatIdx k, pnatIdx (k + 1)}) fun n hn ↦ ?_, Finset.sum_pair hne_s]
  · have hne_a : pnatIdx (k + 1) + 1 ≠ pnatIdx (k + 1) :=
      fun h ↦ by have := congr_arg PNat.val h; change k + 3 = k + 2 at this; omega
    simp only [hopBondCore_pBasis, hne_a, ↓reduceIte, zero_add]
    simp [(pnatIdx_succ k).symm, hne_s, pBasis, primeIdx]
  · by_contra hne; apply hn; rw [hopBondCore_pBasis]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have h1 : n + 1 ≠ pnatIdx (k + 1) := fun h ↦ hne.1 <| PNat.coe_injective <| by
      have := congr_arg PNat.val h; change (n : ℕ) + 1 = k + 2 at this
      change (n : ℕ) = k + 1; omega
    simp [h1, hne.2]

/-- Conjugation of `bhOnKParticle U μ t 1` by `kParticleOneEquivL2` yields the bounded
tridiagonal Toeplitz operator `lp.tridiagToeplitzOp ℂ (-μ) (-t)` on $\ell_2(\mathbb{N})$ (`Toep`).
-/
theorem bhOnKParticle_one_conj (U μ t : ℝ) :
    kParticleOneEquivL2.toLinearIsometry.toContinuousLinearMap ∘L bhOnKParticle U μ t 1 ∘L
        kParticleOneEquivL2.symm.toLinearIsometry.toContinuousLinearMap =
      lp.tridiagToeplitzOp ℂ (-μ) (-t) := by
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun i ↦ ContinuousLinearMap.ext_ring ?_
  let ket (j : ℕ) : kParticleSpace 1 :=
    ⟨coreToHilbert (pBasis j), coreToHilbert_mem_kParticleSpace (pBasis_mem_kParticleCore j)⟩
  have hket (j : ℕ) : kParticleOneEquivL2 (ket j) = lp.single 2 j 1 := by
    simp only [ket, pBasis, coreToHilbert_single_one]; exact kParticleOneEquivL2_delta j
  have hstep (j : ℕ) (rhs : kParticleSpace 1)
      (hrhs : (rhs : ArithmeticHilbert) = coreToHilbert (hopCore (pBasis j))) :
      kParticleOneEquivL2 ⟨coreToHilbert (bhCore U μ t (pBasis j)),
        coreToHilbert_mem_kParticleSpace
          (bhCore_mem_kParticleCore (pBasis_mem_kParticleCore j))⟩ =
        ((-μ : ℝ) : ℂ) • lp.single 2 j 1 + ((-t : ℝ) : ℂ) • kParticleOneEquivL2 rhs := by
    rw [← hket j, ← map_smul, ← map_smul, ← map_add]; congr 1; refine Subtype.ext ?_; dsimp only
    rw [bhCore_def, LinearMap.sub_apply, LinearMap.smul_apply, orderCore_pBasis, sub_eq_add_neg,
      ← neg_smul, ← Complex.ofReal_neg, map_add, map_smul, map_smul, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, hrhs]
  change kParticleOneEquivL2 (bhOnKParticle U μ t 1
      (kParticleOneEquivL2.symm (lp.single 2 i 1))) =
    lp.tridiagToeplitzOp ℂ (-μ) (-t) (lp.single 2 i 1)
  rw [kParticleOneEquivL2.injective ((kParticleOneEquivL2.apply_symm_apply _).trans (hket i).symm),
    bhOnKParticle_apply_core U μ t 1 (pBasis i) (pBasis_mem_kParticleCore i)]
  cases i with
  | zero =>
    rw [hstep 0 (ket 1) (by rw [hopCore_pBasis_zero]), hket 1, lp.tridiagToeplitzOp_def]
    simp only [add_apply, smul_apply, one_apply_eq_self, lp.rightShiftCLM_single,
      lp.leftShiftCLM_single_zero, add_zero]; rfl
  | succ k =>
    rw [hstep (k + 1) (ket k + ket (k + 2)) (by rw [hopCore_pBasis_succ, map_add,
        Submodule.coe_add]),
      map_add, hket k, hket (k + 2), lp.tridiagToeplitzOp_def]
    simp only [add_apply, smul_apply, one_apply_eq_self, lp.rightShiftCLM_single,
      lp.leftShiftCLM_single_succ, add_comm, show k + 2 = 1 + (k + 1) by omega]; rfl

/-- Conjugation by a `LinearIsometryEquiv` preserves the complex spectrum of a bounded
operator. -/
theorem spectrum_conj_linearIsometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (E : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    spectrum ℂ (E.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        E.symm.toLinearIsometry.toContinuousLinearMap) = spectrum ℂ A :=
  AlgEquiv.spectrum_eq ({
    toFun := fun B ↦ E.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
      E.symm.toLinearIsometry.toContinuousLinearMap
    invFun := fun B ↦ E.symm.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
      E.toLinearIsometry.toContinuousLinearMap
    left_inv := fun _ ↦ by ext x; simp [LinearIsometry.coe_toContinuousLinearMap]
    right_inv := fun _ ↦ by ext x; simp [LinearIsometry.coe_toContinuousLinearMap]
    map_mul' := fun _ _ ↦ by ext x; simp [LinearIsometry.coe_toContinuousLinearMap]
    map_add' := fun _ _ ↦ by ext x; simp [LinearIsometry.coe_toContinuousLinearMap]
    commutes' := fun _ ↦ by ext x; simp [LinearIsometry.coe_toContinuousLinearMap]
  } : (H₁ →L[ℂ] H₁) ≃ₐ[ℂ] (H₂ →L[ℂ] H₂)) A

/-- Exact spectrum of the single-particle sector Hamiltonian `bhOnKParticle U μ t 1` (`Toep`,
line 187). -/
theorem spectrum_bhOnKParticle_one (U μ t : ℝ) :
    spectrum ℂ (bhOnKParticle U μ t 1) =
      Complex.ofReal '' Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|) := by
  rw [← spectrum_conj_linearIsometryEquiv kParticleOneEquivL2 (bhOnKParticle U μ t 1),
    bhOnKParticle_one_conj, lp.spectrum_tridiagToeplitzOp, abs_neg]

/-- When $t = 0$, every prime ket $\delta_p$ is an eigenvector of `bhCore` with eigenvalue
$-\mu$. -/
theorem bhCore_prime_t_zero (U μ : ℝ) (p : Nat.Primes) :
    bhCore U μ 0 (Finsupp.single (p : ℕ+) 1) = ((-μ : ℝ) : ℂ) • Finsupp.single (p : ℕ+) 1 := by
  rw [bhCore_def, LinearMap.sub_apply, LinearMap.smul_apply, Complex.ofReal_zero, zero_smul,
    sub_zero, orderCore_single, sqOmega_prime, totalOmega_prime]; congr 1; push_cast; ring

/-- When $t = 0$, `bhOnKParticle U μ 0 1` degenerates to scalar multiplication by $-\mu$. -/
theorem bhOnKParticle_one_t_zero (U μ : ℝ) :
    bhOnKParticle U μ 0 1 = ((-μ : ℝ) : ℂ) • (1 : kParticleSpace 1 →L[ℂ] kParticleSpace 1) := by
  refine ContinuousLinearMap.ext fun v ↦ kParticleOneEquivL2.injective ?_
  have hv := DFunLike.congr_fun (bhOnKParticle_one_conj U μ 0) (kParticleOneEquivL2 v)
  simp only [neg_zero, lp.tridiagToeplitzOp_zero_offdiag, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply, smul_apply, one_apply_eq_self] at hv
  rw [smul_apply, one_apply_eq_self, map_smul]; exact hv

/-- When $t = 0$, the single-particle spectrum degenerates to $\{-\mu\}$ (line 187). -/
theorem spectrum_bhOnKParticle_one_t_zero (U μ : ℝ) :
    spectrum ℂ (bhOnKParticle U μ 0 1) = {((-μ : ℝ) : ℂ)} := by
  rw [spectrum_bhOnKParticle_one]; simp [Set.Icc_self]

/-! ### Approximate Eigenfunctions and Erratum on the Printed Interval -/

private noncomputable def waveCore (θ : ℝ) (m : ℕ) : ArithmeticCore :=
  ∑ j ∈ Finset.range (m + 1), Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) • pBasis j

private lemma waveCore_mem_kParticleCore (θ : ℝ) (m : ℕ) : waveCore θ m ∈ kParticleCore 1 :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (pBasis_mem_kParticleCore j)

private lemma norm_exp_pBasis (z : ℂ) (hz : z.re = 0) (j : ℕ) :
    ‖coreToHilbert (Complex.exp z • pBasis j)‖ = 1 := by
  rw [map_smul, pBasis, coreToHilbert_single_one, norm_smul, delta_def,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one, Complex.norm_exp, hz,
    Real.exp_zero]

private lemma norm_waveCore_sq (θ : ℝ) (m : ℕ) :
    ‖coreToHilbert (waveCore θ m)‖ ^ 2 = (m : ℝ) + 1 := by
  induction m with
  | zero =>
    rw [show waveCore θ 0 = Complex.exp 0 • pBasis 0 by simp [waveCore], norm_exp_pBasis 0 rfl 0]
    norm_num
  | succ m ih =>
    let w := Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (θ : ℂ)) • pBasis (m + 1)
    have horth : ⟪coreToHilbert (waveCore θ m), coreToHilbert w⟫_ℂ = 0 := by
      rw [waveCore, map_sum, sum_inner]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : primeIdx j ≠ primeIdx (m + 1) :=
        fun h ↦ absurd (primeIdx_inj h) (Nat.ne_of_lt (Finset.mem_range.mp hj))
      simp only [w, pBasis, map_smul, coreToHilbert_single_one, inner_smul_left, inner_smul_right,
        inner_delta_left, delta_apply, hne, ↓reduceIte, mul_zero]
    rw [show waveCore θ (m + 1) = waveCore θ m + w by simp [waveCore, Finset.sum_range_succ, w],
      map_add, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, ih,
      norm_exp_pBasis _ (by simp) (m + 1)]; push_cast; ring

private lemma two_cos_waveCore_sub_hopCore (θ : ℝ) (m : ℕ) :
    (2 * (Real.cos θ : ℂ)) • waveCore θ m - hopCore (waveCore θ m) =
      Complex.exp (-(Complex.I * (θ : ℂ))) • pBasis 0 +
        Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (θ : ℂ)) • pBasis m -
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) • pBasis (m + 1) := by
  have htwo : 2 * (Real.cos θ : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.two_cos]; congr 1 <;> congr 1 <;> ring
  induction m with
  | zero =>
    rw [show waveCore θ 0 = pBasis 0 by simp [waveCore], hopCore_pBasis_zero, htwo, add_smul]
    simp; abel
  | succ m ih =>
    let c (j : ℕ) : ℂ := Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
    have hmul : (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) *
        c (m + 1) = c (m + 2) + c m := by
      simp only [c, add_mul, ← Complex.exp_add]; congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [show waveCore θ (m + 1) = waveCore θ m + c (m + 1) • pBasis (m + 1) by
        simp [waveCore, Finset.sum_range_succ, c], smul_add, map_add, map_smul,
      add_sub_add_comm, ih, hopCore_pBasis_succ m, smul_add, smul_smul, htwo, hmul, add_smul]
    dsimp only [c]; abel

/-- Every point $\lambda \in [-\mu - 2|t|, -\mu + 2|t|]$ admits a sequence of unit-norm
approximate eigenfunctions in `kParticleCore 1` for the full Hamiltonian `bhCore` (line 187). -/
theorem bhCore_approx_eigenfunction (U μ t lam : ℝ)
    (hlam : lam ∈ Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|)) :
    ∃ u : ℕ → ArithmeticCore,
      (∀ m, u m ∈ kParticleCore 1) ∧ (∀ m, ‖coreToHilbert (u m)‖ = 1) ∧
      Filter.Tendsto
        (fun m ↦ ‖coreToHilbert (bhCore U μ t (u m)) - (lam : ℂ) • coreToHilbert (u m)‖)
        Filter.atTop (nhds 0) := by
  by_cases ht : t = 0
  · subst ht; obtain rfl : lam = -μ := by
      have ⟨h1, h2⟩ := hlam; simp only [abs_zero, mul_zero, sub_zero, add_zero] at h1 h2; linarith
    exact ⟨fun _ ↦ pBasis 0, fun _ ↦ pBasis_mem_kParticleCore 0,
      fun _ ↦ by simpa using norm_exp_pBasis 0 rfl 0,
      by simp [pBasis, primeIdx, bhCore_prime_t_zero]⟩
  · have hmem : (lam + μ) / (-2 * t) ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
      rw [abs_div, abs_mul, abs_neg, abs_two, div_le_one (by positivity : 0 < 2 * |t|)]
      exact abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    let θ := Real.arccos ((lam + μ) / (-2 * t))
    have hlam_eq : lam = -μ - 2 * t * Real.cos θ := by
      rw [Real.cos_arccos hmem.1 hmem.2]; have : -2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
      field_simp; ring
    let s (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) + 1)
    have hmpos (m : ℕ) : 0 < s m := Real.sqrt_pos.mpr (by positivity)
    let u : ℕ → ArithmeticCore := fun m ↦ (((s m)⁻¹ : ℝ) : ℂ) • waveCore θ m
    refine ⟨u, fun m ↦ Submodule.smul_mem _ _ (waveCore_mem_kParticleCore θ m), fun m ↦ ?_, ?_⟩
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (hmpos m),
        ← Real.sqrt_sq (norm_nonneg (coreToHilbert (waveCore θ m))), norm_waveCore_sq,
        inv_mul_cancel₀ (hmpos m).ne']
    · rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨Nat.ceil ((3 * |t| / ε) ^ 2), fun m hm ↦ ?_⟩
      have horder : orderCore U μ (waveCore θ m) = ((-μ : ℝ) : ℂ) • waveCore θ m := by
        simp only [waveCore, map_sum, map_smul, orderCore_pBasis, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      have hres_u : coreToHilbert (bhCore U μ t (u m)) - (lam : ℂ) • coreToHilbert (u m) =
          (((s m)⁻¹ : ℝ) : ℂ) • (t : ℂ) •
            coreToHilbert ((2 * (Real.cos θ : ℂ)) • waveCore θ m - hopCore (waveCore θ m)) := by
        dsimp only [u]; rw [← map_smul coreToHilbert, ← map_sub, map_smul (bhCore U μ t),
          smul_comm (lam : ℂ) _, ← smul_sub, bhCore_def, LinearMap.sub_apply, LinearMap.smul_apply,
          horder, sub_right_comm, ← sub_smul,
          show ((-μ : ℝ) : ℂ) - (lam : ℂ) = (t : ℂ) * (2 * (Real.cos θ : ℂ)) by
            rw [hlam_eq]; push_cast; ring, ← smul_smul, ← smul_sub, map_smul, map_smul]
      have htri : ‖coreToHilbert ((2 * (Real.cos θ : ℂ)) • waveCore θ m -
          hopCore (waveCore θ m))‖ ≤ 3 := by
        rw [two_cos_waveCore_sub_hopCore, map_sub, map_add]
        exact (norm_sub_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans_eq <| by
          rw [norm_exp_pBasis _ (by simp) 0, norm_exp_pBasis _ (by simp) m,
            norm_exp_pBasis _ (by simp) (m + 1)]; norm_num
      have hsq : (3 * |t| / ε) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have hlt : 3 * |t| / ε < s m :=
        (Real.sqrt_sq (by positivity : 0 ≤ 3 * |t| / ε)).symm.trans_lt <|
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hres_u, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hmpos m)]
      have hle : (s m)⁻¹ * (|t| * ‖coreToHilbert ((2 * (Real.cos θ : ℂ)) •
          waveCore θ m - hopCore (waveCore θ m))‖) ≤ 3 * |t| / s m :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
          (inv_nonneg.mpr (hmpos m).le)).trans_eq (by ring)
      exact hle.trans_lt ((div_lt_iff₀ (hmpos m)).mpr (by linarith [(div_lt_iff₀ hε).mp hlt]))

/-- Approximate eigenfunctions in `kParticleSpace 1` for every spectral point
$\lambda \in [-\mu - 2|t|, -\mu + 2|t|]$ (line 187). -/
theorem bhOnKParticle_one_approx_eigenfunction (U μ t lam : ℝ)
    (hlam : lam ∈ Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|)) :
    ∃ v : ℕ → kParticleSpace 1, (∀ m, ‖v m‖ = 1) ∧ Filter.Tendsto
      (fun m ↦ ‖bhOnKParticle U μ t 1 (v m) - (lam : ℂ) • v m‖) Filter.atTop (nhds 0) := by
  obtain ⟨u, hu_mem, hu_norm, hu_lim⟩ := bhCore_approx_eigenfunction U μ t lam hlam
  refine ⟨fun m ↦ ⟨coreToHilbert (u m), coreToHilbert_mem_kParticleSpace (hu_mem m)⟩, hu_norm,
    hu_lim.congr fun m ↦ ?_⟩
  dsimp only; rw [bhOnKParticle_apply_core U μ t 1 (u m) (hu_mem m)]; rfl

/-- Erratum to (`Toep`), line 187: whenever $t < 0$, the printed closed interval
$[-\mu - 2t, -\mu + 2t]$ is empty. -/
theorem toep_printed_Icc_empty_of_neg {μ t : ℝ} (ht : t < 0) :
    Set.Icc (-μ - 2 * t) (-μ + 2 * t) = ∅ := Set.Icc_eq_empty (by linarith)

/-- The point $-\mu$ always belongs to the spectrum of `bhOnKParticle U μ t 1` for all real
parameters $U, \mu, t$. -/
theorem neg_mu_mem_spectrum_bhOnKParticle_one (U μ t : ℝ) :
    ((-μ : ℝ) : ℂ) ∈ spectrum ℂ (bhOnKParticle U μ t 1) := by
  rw [spectrum_bhOnKParticle_one]
  exact ⟨-μ, ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩, rfl⟩

/-- Concrete counterexample to the printed (`Toep`) interval at Figure 1 parameters $\mu = 0$
and $t = -0.1$: the printed interval $[-\mu - 2t, -\mu + 2t]$ is empty while
$0 \in \sigma(\mathcal{H}|_{\mathbb{H}_{\mathrm{SP}}^{\odot 1}})$. -/
theorem toep_counterexample_neg_t (U : ℝ) :
    Set.Icc (-(0 : ℝ) - 2 * (-1 / 10 : ℝ)) (-(0 : ℝ) + 2 * (-1 / 10 : ℝ)) = ∅ ∧
      (0 : ℂ) ∈ spectrum ℂ (bhOnKParticle U 0 (-1 / 10) 1) :=
  ⟨toep_printed_Icc_empty_of_neg (by norm_num),
    by simpa using neg_mu_mem_spectrum_bhOnKParticle_one U 0 (-1 / 10)⟩

end Papers.arxiv_2106_09324
