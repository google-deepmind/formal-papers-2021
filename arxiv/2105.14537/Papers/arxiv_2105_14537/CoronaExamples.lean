module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.FundMonotoneCoronas

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Lattice Norms, Exponential Decay, and Explicit Corona Examples

Formalization of Section 8 ((8.12)--(8.20)) of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- Equations (8.12)--(8.14): `exists_pointwiseMono_not_pointwiseMono_fibNorm`,
  `IsProdPointwiseMono`, `IsProdNatHomog`, `IsProdSubadditive`, `posRatNorm`, `fibNorm_le_fib_mul`,
  `fib_add_three_mul_le_two_mul_fibNorm`, `iterate_phiCorona_exponential_decay`,
  `fib_ge_goldenRatio_pow`, `tendsto_two_mul_div_fib_add_three`.
- Equations (8.15)--(8.16): `lpNorm`, `linfNorm`, `lpCorona`, `linfCorona`,
  `lpCorona_antitone_exponent`, `lpCorona_subset_linfCorona`,
  `linfCorona_subset_lpCorona_two_mul`, `lpCorona_inclusion_chain`.
- Equations (8.17)--(8.20): `matNorm`, `matNorm_eq`, `matCorona`, `linearMat`,
  `linearProdNorm`, `linearNorm`, `vertexLinearNorm`, `linearNorm_eq_add_vertices`,
  `linearNorm_act`, `linearCorona`, `linearCorona_inter_interval`.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 2: Lattice Norms and Exponential Decay ((8.12)--(8.14)) -/

private lemma mediant_lower_upper {a b : FareyVertex} (h : IsFareyEdge a b) :
    h.mediant.lowerVertex = a ∧ h.mediant.upperVertex = b := by
  have hsl : h.mediant.toSL2Nat = sl2NatEquivFareyEdge.symm ⟨(a, b), h⟩ := by
    apply sl2NatEquivPosRatPair.injective
    rw [sl2NatEquivPosRatPair_apply, PosRatPair.one_act_toSL2Nat]
    ext <;> apply Int.ofNat_inj.mp <;> simp
  exact ⟨by rw [PosRatPair.lowerVertex_def, hsl, FareyVertex.zero_act,
      sl2NatEquivFareyEdge.apply_symm_apply],
    by rw [PosRatPair.upperVertex_def, hsl, FareyVertex.infty_act,
      sl2NatEquivFareyEdge.apply_symm_apply]⟩

/-- Counterexample showing `fibNorm f 1` need not be pointwise monotone even when `f` is
pointwise monotone (`fib.tex:3153--3155`). -/
theorem exists_pointwiseMono_not_pointwiseMono_fibNorm :
    ∃ f : PosRatPair → ℝ, IsPointwiseMonotone f ∧ ¬ IsPointwiseMonotone (fibNorm f 1) := by
  let f : PosRatPair → ℝ := fun v ↦ (v.y : ℝ)
  refine ⟨f, fun _ _ h ↦ ?_, fun hpm ↦ ?_⟩
  · dsimp [f]; exact_mod_cast ((PosRatPair.pointwiseLE_def _ _).mp h).2
  let u : PosRatPair := ⟨3, 7, by decide, by decide, by decide⟩
  let v : PosRatPair := ⟨5, 7, by decide, by decide, by decide⟩
  have hle := hpm (show u.PointwiseLE v by rw [PosRatPair.pointwiseLE_def]; decide)
  rw [fibNorm_one, fibNorm_one] at hle
  have h1 : IsFareyEdge ⟨1, 2, by decide⟩ ⟨2, 5, by decide⟩ := by rw [isFareyEdge_iff]; decide
  have h3 : IsFareyEdge ⟨3, 4, by decide⟩ ⟨2, 3, by decide⟩ := by rw [isFareyEdge_iff]; decide
  have hup_u : u.upperVertex = ⟨2, 5, by decide⟩ := by
    rw [show u = h1.mediant by ext <;> rfl]; exact (mediant_lower_upper h1).2
  have hlo_v : v.lowerVertex = ⟨3, 4, by decide⟩ := by
    rw [show v = h3.mediant by ext <;> rfl]; exact (mediant_lower_upper h3).1
  have hup_v : v.upperVertex = ⟨2, 3, by decide⟩ := by
    rw [show v = h3.mediant by ext <;> rfl]; exact (mediant_lower_upper h3).2
  have h12 : (12 : ℝ) ≤ f u.upperChild := by simp [f, PosRatPair.upperChild_y, hup_u, u]
  have h11 : max (f v.upperChild) (f v.lowerChild) = 11 := by
    simp [f, PosRatPair.upperChild_y, PosRatPair.lowerChild_y, hup_v, hlo_v, v]; norm_num
  linarith [le_max_left (f u.upperChild) (f u.lowerChild)]

/-- Pointwise monotonicity on $\mathbb{N} \times \mathbb{N}$. -/
@[expose] def IsProdPointwiseMono (g : ℕ × ℕ → ℝ) : Prop :=
  ∀ ⦃p q : ℕ × ℕ⦄, p.1 ≤ q.1 → p.2 ≤ q.2 → g p ≤ g q

/-- Positive integer homogeneity on $\mathbb{N} \times \mathbb{N}$ (`fib.tex:3157`):
$g(a \cdot x, a \cdot y) = a \cdot g(x, y)$ for $a \in \mathbb{N}^+$. -/
@[expose] def IsProdNatHomog (g : ℕ × ℕ → ℝ) : Prop :=
  ∀ (a : ℕ) (p : ℕ × ℕ), 0 < a → g (a * p.1, a * p.2) = (a : ℝ) * g p

/-- Subadditivity (triangle inequality) on $\mathbb{N} \times \mathbb{N}$ (`fib.tex:3165`). -/
@[expose] def IsProdSubadditive (g : ℕ × ℕ → ℝ) : Prop :=
  ∀ p q : ℕ × ℕ, g (p.1 + q.1, p.2 + q.2) ≤ g p + g q

/-- Restriction of a norm on $\mathbb{N} \times \mathbb{N}$ to $\underline{\mathbb{Q}}^+$. -/
@[expose] def posRatNorm (g : ℕ × ℕ → ℝ) (v : PosRatPair) : ℝ := g (v.x, v.y)

@[simp] theorem posRatNorm_apply (g : ℕ × ℕ → ℝ) (v : PosRatPair) :
    posRatNorm g v = g (v.x, v.y) := rfl

lemma isPointwiseMonotone_posRatNorm {g : ℕ × ℕ → ℝ} (hg : IsProdPointwiseMono g) :
    IsPointwiseMonotone (posRatNorm g) := fun _ _ huv ↦ by
  rw [PosRatPair.pointwiseLE_def] at huv; exact hg huv.1 huv.2

lemma isFundMonotone_posRatNorm {g : ℕ × ℕ → ℝ} (hg : IsProdPointwiseMono g) :
    IsFundMonotone (posRatNorm g) := (isPointwiseMonotone_posRatNorm hg).isFundMonotone

lemma isProd_nonneg {g : ℕ × ℕ → ℝ} (hg_mono : IsProdPointwiseMono g)
    (hg_hom : IsProdNatHomog g) (p : ℕ × ℕ) : 0 ≤ g p := by
  have hle : g p ≤ g (2 * p.1, 2 * p.2) := hg_mono (by omega) (by omega)
  rw [hg_hom 2 p (by norm_num)] at hle
  norm_num at hle; linarith

private lemma fibUpperShift_le_fib_mul (v : PosRatPair) (n : ℕ) :
    (v.fibUpperShift n).x ≤ Nat.fib (n + 2) * v.x ∧
      (v.fibUpperShift n).y ≤ Nat.fib (n + 2) * v.y := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.le_succ _)
  simp only [PosRatPair.fibUpperShift_x, PosRatPair.fibUpperShift_y, ← hmx, ← hmy]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma fibLowerShift_le_fib_mul (v : PosRatPair) (n : ℕ) :
    (v.fibLowerShift n).x ≤ Nat.fib (n + 2) * v.x ∧
      (v.fibLowerShift n).y ≤ Nat.fib (n + 2) * v.y := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.le_succ _)
  simp only [PosRatPair.fibLowerShift_x, PosRatPair.fibLowerShift_y, ← hmx, ← hmy]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma fibUpperShift_add_fibLowerShift (v : PosRatPair) (n : ℕ) :
    (v.fibUpperShift n).x + (v.fibLowerShift n).x = Nat.fib (n + 3) * v.x ∧
      (v.fibUpperShift n).y + (v.fibLowerShift n).y = Nat.fib (n + 3) * v.y := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  simp only [PosRatPair.fibUpperShift_x, PosRatPair.fibUpperShift_y,
    PosRatPair.fibLowerShift_x, PosRatPair.fibLowerShift_y, ← hmx, ← hmy, hfib]
  constructor <;> ring

/-- Upper bound (8.12): $|v|_n \le a_{n+2} \cdot |v|$. -/
theorem fibNorm_le_fib_mul {g : ℕ × ℕ → ℝ} (hg_mono : IsProdPointwiseMono g)
    (hg_hom : IsProdNatHomog g) (n : ℕ) (v : PosRatPair) :
    fibNorm (posRatNorm g) n v ≤ (Nat.fib (n + 2) : ℝ) * posRatNorm g v := by
  have hpos : 0 < Nat.fib (n + 2) := Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
  have h1 := fibUpperShift_le_fib_mul v n
  have h2 := fibLowerShift_le_fib_mul v n
  rw [fibNorm_def]
  refine max_le ?_ ?_
  · rw [posRatNorm_apply, posRatNorm_apply, ← hg_hom _ (v.x, v.y) hpos]
    exact hg_mono h1.1 h1.2
  · rw [posRatNorm_apply, posRatNorm_apply, ← hg_hom _ (v.x, v.y) hpos]
    exact hg_mono h2.1 h2.2

/-- Lower bound (8.13): $a_{n+3} \cdot |v| \le 2 |v|_n$. -/
theorem fib_add_three_mul_le_two_mul_fibNorm {g : ℕ × ℕ → ℝ} (hg_hom : IsProdNatHomog g)
    (hg_sub : IsProdSubadditive g) (n : ℕ) (v : PosRatPair) :
    (Nat.fib (n + 3) : ℝ) * posRatNorm g v ≤ 2 * fibNorm (posRatNorm g) n v := by
  have hpos : 0 < Nat.fib (n + 3) := Nat.fib_pos.mpr (Nat.succ_pos (n + 2))
  have hsum := fibUpperShift_add_fibLowerShift v n
  calc
    (Nat.fib (n + 3) : ℝ) * posRatNorm g v
      = g (Nat.fib (n + 3) * v.x, Nat.fib (n + 3) * v.y) := (hg_hom _ (v.x, v.y) hpos).symm
    _ = g ((v.fibUpperShift n).x + (v.fibLowerShift n).x,
          (v.fibUpperShift n).y + (v.fibLowerShift n).y) := by rw [hsum.1, hsum.2]
    _ ≤ posRatNorm g (v.fibUpperShift n) + posRatNorm g (v.fibLowerShift n) :=
        hg_sub ((v.fibUpperShift n).x, (v.fibUpperShift n).y)
          ((v.fibLowerShift n).x, (v.fibLowerShift n).y)
    _ ≤ 2 * fibNorm (posRatNorm g) n v := by
        rw [fibNorm_def]; linarith [le_max_left (posRatNorm g (v.fibUpperShift n))
          (posRatNorm g (v.fibLowerShift n)), le_max_right (posRatNorm g (v.fibUpperShift n))
          (posRatNorm g (v.fibLowerShift n))]

lemma finite_posRatNorm_div_fib {g : ℕ × ℕ → ℝ} (hg_mono : IsProdPointwiseMono g)
    (hg_hom : IsProdNatHomog g) {R : ℝ} (hfin : Set.Finite {v : PosRatPair | posRatNorm g v ≤ R})
    (k : ℕ) (hk : 1 ≤ Nat.fib k) :
    Set.Finite {v : PosRatPair | posRatNorm g v ≤ R / (Nat.fib k : ℝ)} := by
  by_cases hR : R < 0
  · have hfib_pos : (0 : ℝ) < (Nat.fib k : ℝ) := by exact_mod_cast hk
    have hdiv_neg : R / (Nat.fib k : ℝ) < 0 := div_neg_of_neg_of_pos hR hfib_pos
    have hemp : {v : PosRatPair | posRatNorm g v ≤ R / (Nat.fib k : ℝ)} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hdiv_neg.trans_le (isProd_nonneg hg_mono hg_hom (v.x, v.y))
    rw [hemp]; exact Set.finite_empty
  · push Not at hR
    have h1 : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast hk
    exact hfin.subset fun v hv ↦ hv.trans (div_le_self hR h1)

lemma finite_posRatNorm_two_mul_div_fib {g : ℕ × ℕ → ℝ} (hg_mono : IsProdPointwiseMono g)
    (hg_hom : IsProdNatHomog g) {R : ℝ} (hfin : Set.Finite {v : PosRatPair | posRatNorm g v ≤ R})
    (n : ℕ) :
    Set.Finite {v : PosRatPair | posRatNorm g v ≤ 2 * R / (Nat.fib (n + 3) : ℝ)} := by
  have h2fib : 2 ≤ Nat.fib (n + 3) := by
    have h := Nat.fib_mono (show 3 ≤ n + 3 by omega)
    have h3 : Nat.fib 3 = 2 := by decide
    linarith
  have hfib_pos : (0 : ℝ) < (Nat.fib (n + 3) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.fib (n + 3))
  by_cases hR : R < 0
  · have hdiv_neg : 2 * R / (Nat.fib (n + 3) : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hfib_pos
    have hemp : {v : PosRatPair | posRatNorm g v ≤ 2 * R / (Nat.fib (n + 3) : ℝ)} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hdiv_neg.trans_le (isProd_nonneg hg_mono hg_hom (v.x, v.y))
    rw [hemp]; exact Set.finite_empty
  · push Not at hR
    have h2 : (2 : ℝ) ≤ (Nat.fib (n + 3) : ℝ) := by exact_mod_cast h2fib
    have hle : 2 * R / (Nat.fib (n + 3) : ℝ) ≤ R := by
      rw [div_le_iff₀ hfib_pos]; nlinarith
    exact hfin.subset fun v hv ↦ hv.trans hle

/-- **Exponential decay (8.14)**:
$c(|\cdot| \le R / a_{n+2}) \subseteq \Phi^n c(|\cdot| \le R) \subseteq
c(|\cdot| \le 2 R / a_{n+3})$. -/
theorem iterate_phiCorona_exponential_decay {g : ℕ × ℕ → ℝ} (hg_mono : IsProdPointwiseMono g)
    (hg_hom : IsProdNatHomog g) (hg_sub : IsProdSubadditive g) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | posRatNorm g v ≤ R}) (n : ℕ) :
    fundIdeal (isFundMonotone_posRatNorm hg_mono) (R / (Nat.fib (n + 2) : ℝ))
        (finite_posRatNorm_div_fib hg_mono hg_hom hfin (n + 2)
          (Nat.fib_pos.mpr (Nat.succ_pos (n + 1)))) ≤
      (IdealSet.phiCorona^[n] (fundCorona (isFundMonotone_posRatNorm hg_mono) R hfin)).1 ∧
    (IdealSet.phiCorona^[n] (fundCorona (isFundMonotone_posRatNorm hg_mono) R hfin)).1 ≤
      fundIdeal (isFundMonotone_posRatNorm hg_mono) (2 * R / (Nat.fib (n + 3) : ℝ))
        (finite_posRatNorm_two_mul_div_fib hg_mono hg_hom hfin n) := by
  have hpm := isPointwiseMonotone_posRatNorm hg_mono
  have h2pos : (0 : ℝ) < (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
  have h3pos : (0 : ℝ) < (Nat.fib (n + 3) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (n + 2))
  constructor
  · intro v hv
    rw [IdealSet.mem_carrier, mem_fundIdeal] at hv
    rw [IdealSet.mem_carrier, mem_iterate_phiCorona_fundCorona_of_pointwiseMono hpm R hfin n]
    have hmul : (Nat.fib (n + 2) : ℝ) * posRatNorm g v ≤ R := (le_div_iff₀' h2pos).mp hv
    exact (fibNorm_le_fib_mul hg_mono hg_hom n v).trans hmul
  · intro v hv
    rw [IdealSet.mem_carrier,
      mem_iterate_phiCorona_fundCorona_of_pointwiseMono hpm R hfin n] at hv
    rw [IdealSet.mem_carrier, mem_fundIdeal, le_div_iff₀' h3pos]
    exact (fib_add_three_mul_le_two_mul_fibNorm hg_hom hg_sub n v).trans (by linarith)

/-- Golden-ratio exponential lower bound on Fibonacci numbers ((8.9), (8.14)):
$\varphi^n \le a_{n+2}$ where $\varphi = (1 + \sqrt{5}) / 2$. -/
theorem fib_ge_goldenRatio_pow (n : ℕ) :
    ((1 + Real.sqrt 5) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hsqrt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hf3 : (Nat.fib (1 + 2) : ℝ) = 2 := by exact_mod_cast (by decide : Nat.fib 3 = 2)
    rw [pow_one, hf3]; linarith
  | more n ih0 ih1 =>
    have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 = ((1 + Real.sqrt 5) / 2) + 1 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 4 : ℝ) * h5
    have hpow : ((1 + Real.sqrt 5) / 2) ^ (n + 2) =
        ((1 + Real.sqrt 5) / 2) ^ n + ((1 + Real.sqrt 5) / 2) ^ (n + 1) := by
      rw [pow_add, hsq]; ring
    have hfib : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hpow, show n + 2 + 2 = n + 4 by rfl, hfib]
    exact add_le_add ih0 ih1

/-- Binet-formula corollary ((8.14)): $2 R / a_{n+3} \to 0$ exponentially as
$n \to \infty$. -/
theorem tendsto_two_mul_div_fib_add_three (R : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * R / (Nat.fib (n + 3) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : 1 < (1 + Real.sqrt 5) / 2 := by
    have : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (n + 1)) Filter.atTop
      Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt h1).comp (Filter.tendsto_add_atTop_nat 1)
  have ht_fib : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 3) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ fib_ge_goldenRatio_pow (n + 1)) ht1
  simpa using tendsto_const_nhds.div_atTop ht_fib

/-! ### Part 3: $\ell_p$ and $\ell_\infty$ Coronas ((8.15)--(8.16)) -/

/-- $\ell_p$ norm $|(x, y)|_p = (x^p + y^p)^{1/p}$ on $\mathbb{N} \times \mathbb{N}$
((8.15)). -/
@[expose] noncomputable def lpNorm (p : ℝ) (q : ℕ × ℕ) : ℝ :=
  ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p)

lemma lpNorm_def (p : ℝ) (q : ℕ × ℕ) :
    lpNorm p q = ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p) := rfl

/-- $\ell_\infty$ norm $|(x, y)|_\infty = \max\{x, y\}$ on $\mathbb{N} \times \mathbb{N}$
((8.15)). -/
@[expose] noncomputable def linfNorm (q : ℕ × ℕ) : ℝ := max (q.1 : ℝ) (q.2 : ℝ)

lemma linfNorm_def (q : ℕ × ℕ) : linfNorm q = max (q.1 : ℝ) (q.2 : ℝ) := rfl

lemma isProdPointwiseMono_lpNorm {p : ℝ} (hp : 0 ≤ p) : IsProdPointwiseMono (lpNorm p) := by
  intro u v h1 h2
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_nonneg.mpr hp)
  exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h1) hp)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2) hp)

lemma isProdNatHomog_lpNorm {p : ℝ} (hp : 0 < p) : IsProdNatHomog (lpNorm p) := by
  intro a q ha
  rw [lpNorm_def, lpNorm_def]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hsum0 : (0 : ℝ) ≤ (q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p := by positivity
  simp only [Nat.cast_mul, Real.mul_rpow ha0 (Nat.cast_nonneg _), ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg ha0 p) hsum0, ← Real.rpow_mul ha0,
    mul_one_div_cancel hp.ne', Real.rpow_one]

lemma isProdSubadditive_lpNorm {p : ℝ} (hp : 1 ≤ p) : IsProdSubadditive (lpNorm p) := by
  intro u v
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := ![(u.1 : ℝ), (u.2 : ℝ)]) (g := ![(v.1 : ℝ), (v.2 : ℝ)]) hp
    (fun i _ ↦ by fin_cases i <;> simp) (fun i _ ↦ by fin_cases i <;> simp)
  simpa [lpNorm_def, Fin.sum_univ_two, Nat.cast_add] using h

lemma isProdPointwiseMono_linfNorm : IsProdPointwiseMono linfNorm := fun _ _ h1 h2 ↦
  max_le_max (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma isProdNatHomog_linfNorm : IsProdNatHomog linfNorm := fun a q _ ↦ by
  simp only [linfNorm_def, Nat.cast_mul, ← mul_max_of_nonneg _ _ (Nat.cast_nonneg a)]

lemma isProdSubadditive_linfNorm : IsProdSubadditive linfNorm := fun u v ↦ by
  simp only [linfNorm_def, Nat.cast_add]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma linfNorm_le_lpNorm {p : ℝ} (hp : 0 < p) (q : ℕ × ℕ) : linfNorm q ≤ lpNorm p q := by
  rw [linfNorm_def, lpNorm_def]
  have h1 : (q.1 : ℝ) ≤ ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p) := by
    calc
      (q.1 : ℝ) = ((q.1 : ℝ) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity))
          (one_div_nonneg.mpr hp.le)
  have h2 : (q.2 : ℝ) ≤ ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p) := by
    calc
      (q.2 : ℝ) = ((q.2 : ℝ) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity))
          (one_div_nonneg.mpr hp.le)
  exact max_le h1 h2

lemma finite_linfNorm (R : ℝ) : Set.Finite {v : PosRatPair | posRatNorm linfNorm v ≤ R} := by
  by_cases hR : R < 0
  · have hemp : {v : PosRatPair | posRatNorm linfNorm v ≤ R} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hR.trans_le (le_max_of_le_left (Nat.cast_nonneg _))
    rw [hemp]; exact Set.finite_empty
  · push Not at hR
    have hsub : {v : PosRatPair | posRatNorm linfNorm v ≤ R} ⊆
        Set.range (fun p : Fin (Nat.floor R + 1) × Fin (Nat.floor R + 1) ↦
          if h : 0 < p.1.1 ∧ 0 < p.2.1 ∧ Nat.Coprime p.1.1 p.2.1
          then ⟨p.1.1, p.2.1, h.1, h.2.1, h.2.2⟩ else PosRatPair.one) := by
      intro v hv
      rw [Set.mem_ofPred_eq, posRatNorm_apply, linfNorm_def, max_le_iff] at hv
      have hx : v.x ≤ Nat.floor R := Nat.le_floor hv.1
      have hy : v.y ≤ Nat.floor R := Nat.le_floor hv.2
      refine ⟨(⟨v.x, by omega⟩, ⟨v.y, by omega⟩), ?_⟩
      dsimp only; split_ifs with h
      · rfl
      · exact absurd ⟨v.x_pos, v.y_pos, v.coprime⟩ h
    exact (Set.finite_range _).subset hsub

lemma finite_lpNorm {p : ℝ} (hp : 0 < p) (R : ℝ) :
    Set.Finite {v : PosRatPair | posRatNorm (lpNorm p) v ≤ R} :=
  (finite_linfNorm R).subset fun v hv ↦ (linfNorm_le_lpNorm hp (v.x, v.y)).trans hv

/-- The $\ell_p$-corona $c_R^{(p)} = c((x^p + y^p)^{1/p} \le R)$ for $p \ge 1$
((8.15)). -/
@[expose] noncomputable def lpCorona (p : ℝ) (hp : 1 ≤ p) (R : ℝ) : IdealSet.Corona :=
  fundCorona (isFundMonotone_posRatNorm (isProdPointwiseMono_lpNorm (by linarith))) R
    (finite_lpNorm (p := p) (by linarith) R)

/-- The $\ell_\infty$-corona $c_R^{(\infty)} = c(\max\{x, y\} \le R)$ ((8.15)). -/
@[expose] noncomputable def linfCorona (R : ℝ) : IdealSet.Corona :=
  fundCorona (isFundMonotone_posRatNorm isProdPointwiseMono_linfNorm) R (finite_linfNorm R)

@[simp] theorem mem_lpCorona {p : ℝ} (hp : 1 ≤ p) (R : ℝ) {v : PosRatPair} :
    v ∈ (lpCorona p hp R).1 ↔ ((v.x : ℝ) ^ p + (v.y : ℝ) ^ p) ^ (1 / p) ≤ R := by
  rw [lpCorona, mem_fundCorona, posRatNorm_apply, lpNorm_def]

theorem mem_lpCorona_of_nonneg {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 ≤ R) {v : PosRatPair} :
    v ∈ (lpCorona p hp R).1 ↔ (v.x : ℝ) ^ p + (v.y : ℝ) ^ p ≤ R ^ p := by
  rw [mem_lpCorona]
  have hp0 : 0 < p := by linarith
  have hsum : 0 ≤ (v.x : ℝ) ^ p + (v.y : ℝ) ^ p := by positivity
  constructor
  · intro h
    calc
      (v.x : ℝ) ^ p + (v.y : ℝ) ^ p = (((v.x : ℝ) ^ p + (v.y : ℝ) ^ p) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hsum, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ R ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) h hp0.le
  · intro h
    calc
      ((v.x : ℝ) ^ p + (v.y : ℝ) ^ p) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum h (one_div_nonneg.mpr hp0.le)
      _ = R := by rw [← Real.rpow_mul hR, mul_one_div_cancel hp0.ne', Real.rpow_one]

@[simp] theorem mem_linfCorona (R : ℝ) {v : PosRatPair} :
    v ∈ (linfCorona R).1 ↔ max (v.x : ℝ) (v.y : ℝ) ≤ R := by
  rw [linfCorona, mem_fundCorona, posRatNorm_apply, linfNorm_def]

theorem one_mem_lpCorona {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 2 ≤ R) :
    PosRatPair.one ∈ (lpCorona p hp R).1 := by
  rw [mem_lpCorona_of_nonneg hp (by linarith)]
  simp only [PosRatPair.one_x, PosRatPair.one_y, Nat.cast_one, Real.one_rpow]
  have h2R : (2 : ℝ) ^ (1 : ℝ) ≤ R ^ p :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans
      (Real.rpow_le_rpow (by norm_num) hR (by linarith))
  linarith [show (2 : ℝ) ^ (1 : ℝ) = 2 by simp]

theorem one_mem_linfCorona {R : ℝ} (hR : 1 ≤ R) : PosRatPair.one ∈ (linfCorona R).1 := by
  rw [mem_linfCorona]; simp [hR]

lemma lpNorm_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (a : ℕ × ℕ) :
    lpNorm q a ≤ lpNorm p a := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases ha : a.1 = 0 ∧ a.2 = 0
  · simp [lpNorm_def, ha.1, ha.2, hp.ne', hq.ne']
  · have hpos_sum : 0 < (a.1 : ℝ) ^ p + (a.2 : ℝ) ^ p := by
      rcases not_and_or.mp ha with h1 | h2
      · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) p)
          (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) p)
    set N : ℝ := lpNorm p a
    have hN_pos : 0 < N := Real.rpow_pos_of_pos hpos_sum _
    have hx_le : (a.1 : ℝ) ≤ N := (le_max_left _ _).trans (linfNorm_le_lpNorm hp a)
    have hy_le : (a.2 : ℝ) ≤ N := (le_max_right _ _).trans (linfNorm_le_lpNorm hp a)
    have hx_pow : ((a.1 : ℝ) / N) ^ q ≤ ((a.1 : ℝ) / N) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr hx_le) hp.le hpq
    have hy_pow : ((a.2 : ℝ) / N) ^ q ≤ ((a.2 : ℝ) / N) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr hy_le) hp.le hpq
    have hNp : N ^ p = (a.1 : ℝ) ^ p + (a.2 : ℝ) ^ p := by
      dsimp [N]; rw [lpNorm_def, ← Real.rpow_mul hpos_sum.le, one_div_mul_cancel hp.ne',
        Real.rpow_one]
    have hdiv_sum : ((a.1 : ℝ) / N) ^ q + ((a.2 : ℝ) / N) ^ q ≤ 1 := by
      calc
        ((a.1 : ℝ) / N) ^ q + ((a.2 : ℝ) / N) ^ q ≤ ((a.1 : ℝ) / N) ^ p + ((a.2 : ℝ) / N) ^ p :=
          add_le_add hx_pow hy_pow
        _ = ((a.1 : ℝ) ^ p + (a.2 : ℝ) ^ p) / N ^ p := by
          rw [Real.div_rpow (Nat.cast_nonneg _) hN_pos.le,
            Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, add_div]
        _ = 1 := by rw [hNp, div_self hpos_sum.ne']
    have hsum_q : (a.1 : ℝ) ^ q + (a.2 : ℝ) ^ q ≤ N ^ q := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hN_pos.le,
        Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, ← add_div,
        div_le_one (Real.rpow_pos_of_pos hN_pos q)] at hdiv_sum
      exact hdiv_sum
    calc
      lpNorm q a = ((a.1 : ℝ) ^ q + (a.2 : ℝ) ^ q) ^ (1 / q) := rfl
      _ ≤ (N ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity) hsum_q (one_div_nonneg.mpr hq.le)
      _ = N := by rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem lpCorona_antitone_exponent {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (R : ℝ) :
    (lpCorona p hp R).1 ≤ (lpCorona q (hp.trans hpq) R).1 := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_lpCorona] at hv ⊢
  exact (lpNorm_le_of_le (by linarith) hpq (v.x, v.y)).trans hv

theorem lpCorona_subset_linfCorona {p : ℝ} (hp : 1 ≤ p) (R : ℝ) :
    (lpCorona p hp R).1 ≤ (linfCorona R).1 := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_lpCorona] at hv
  rw [IdealSet.mem_carrier, mem_linfCorona]
  exact (linfNorm_le_lpNorm (by linarith) (v.x, v.y)).trans hv

theorem linfCorona_subset_lpCorona_two_mul (R : ℝ) :
    (linfCorona R).1 ≤ (lpCorona 1 le_rfl (2 * R)).1 := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_linfCorona, max_le_iff] at hv
  rw [IdealSet.mem_carrier, mem_lpCorona]
  simp only [div_one, Real.rpow_one]
  linarith

theorem lpCorona_mono_radius {p : ℝ} (hp : 1 ≤ p) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    (lpCorona p hp R₁).1 ≤ (lpCorona p hp R₂).1 := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_lpCorona] at hv ⊢; exact hv.trans hR

theorem linfCorona_mono_radius {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    (linfCorona R₁).1 ≤ (linfCorona R₂).1 := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_linfCorona] at hv ⊢; exact hv.trans hR

/-- Inclusion chain (8.16):
$c_R^{(1)} \subseteq c_R^{(2)} \subseteq c_R^{(\infty)} \subseteq c_{2R}^{(1)} \subseteq
c_{2R}^{(2)} \subseteq c_{2R}^{(\infty)} \subseteq c_{4R}^{(1)}$. -/
theorem lpCorona_inclusion_chain (R : ℝ) :
    (lpCorona 1 le_rfl R).1 ≤ (lpCorona 2 (by norm_num) R).1 ∧
      (lpCorona 2 (by norm_num) R).1 ≤ (linfCorona R).1 ∧
      (linfCorona R).1 ≤ (lpCorona 1 le_rfl (2 * R)).1 ∧
      (lpCorona 1 le_rfl (2 * R)).1 ≤ (lpCorona 2 (by norm_num) (2 * R)).1 ∧
      (lpCorona 2 (by norm_num) (2 * R)).1 ≤ (linfCorona (2 * R)).1 ∧
      (linfCorona (2 * R)).1 ≤ (lpCorona 1 le_rfl (4 * R)).1 :=
  ⟨lpCorona_antitone_exponent le_rfl (by norm_num) R,
    lpCorona_subset_linfCorona (by norm_num) R,
    linfCorona_subset_lpCorona_two_mul R,
    lpCorona_antitone_exponent le_rfl (by norm_num) (2 * R),
    lpCorona_subset_linfCorona (by norm_num) (2 * R),
    by simpa [mul_assoc, show (2 : ℝ) * (2 * R) = 4 * R by ring] using
      linfCorona_subset_lpCorona_two_mul (2 * R)⟩

/-! ### Part 4: Matrix Norms, Linear Norms, and Interval Intersection
((8.17)--(8.20)) -/

/-- Matrix norm $|g|_A := \mathrm{tr}(g \cdot A^t)$ on $\mathrm{SL}_2(\mathbb{N})$
((8.17)). -/
@[expose] noncomputable def matNorm (A : Matrix (Fin 2) (Fin 2) ℝ) (g : SL2Nat) : ℝ :=
  Matrix.trace (g.1.1.map Int.cast * A.transpose)

lemma matNorm_def (A : Matrix (Fin 2) (Fin 2) ℝ) (g : SL2Nat) :
    matNorm A g = Matrix.trace (g.1.1.map Int.cast * A.transpose) := rfl

theorem matNorm_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (g : SL2Nat) :
    matNorm A g = (g.1.1 0 0 : ℝ) * A 0 0 + (g.1.1 0 1 : ℝ) * A 0 1 +
      (g.1.1 1 0 : ℝ) * A 1 0 + (g.1.1 1 1 : ℝ) * A 1 1 := by
  simp only [matNorm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]
  ring

theorem matNorm_toSL2Nat (A : Matrix (Fin 2) (Fin 2) ℝ) (v : PosRatPair) :
    matNorm A v.toSL2Nat = (v.lowerVertex.x : ℝ) * A 0 0 + (v.lowerVertex.y : ℝ) * A 0 1 +
      (v.upperVertex.x : ℝ) * A 1 0 + (v.upperVertex.y : ℝ) * A 1 1 := by
  rw [matNorm_eq, PosRatPair.toSL2Nat_00, PosRatPair.toSL2Nat_01, PosRatPair.toSL2Nat_10,
    PosRatPair.toSL2Nat_11]
  push_cast; rfl

theorem isFundMonotone_matNorm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsFundMonotone (fun v ↦ matNorm A v.toSL2Nat) := by
  intro u v huv
  dsimp only
  rw [PosRatPair.fundLE_def, FareyVertex.pointwiseLE_def, FareyVertex.pointwiseLE_def] at huv
  rw [matNorm_toSL2Nat, matNorm_toSL2Nat]
  exact add_le_add
    (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast huv.2.1) (hA 0 0))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast huv.2.2) (hA 0 1)))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast huv.1.1) (hA 1 0)))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast huv.1.2) (hA 1 1))

private lemma posRatPair_real_coords_eq_add_vertices (v : PosRatPair) :
    (v.x : ℝ) = (v.lowerVertex.x : ℝ) + (v.upperVertex.x : ℝ) ∧
      (v.y : ℝ) = (v.lowerVertex.y : ℝ) + (v.upperVertex.y : ℝ) := by
  have hm := v.mediant_isFareyEdge_lower_upper
  exact ⟨by exact_mod_cast (congrArg PosRatPair.x hm).symm,
    by exact_mod_cast (congrArg PosRatPair.y hm).symm⟩

lemma finite_matNorm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 < A i j) (R : ℝ) :
    Set.Finite {v : PosRatPair | matNorm A v.toSL2Nat ≤ R} := by
  let c : ℝ := min (min (A 0 0) (A 0 1)) (min (A 1 0) (A 1 1))
  have hc : 0 < c := lt_min (lt_min (hA 0 0) (hA 0 1)) (lt_min (hA 1 0) (hA 1 1))
  have hc00 : c ≤ A 0 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hc01 : c ≤ A 0 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc10 : c ≤ A 1 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hc11 : c ≤ A 1 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine (finite_lpNorm zero_lt_one (R / c)).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, posRatNorm_apply, lpNorm_def, div_one, Real.rpow_one, Real.rpow_one,
    Real.rpow_one, le_div_iff₀ hc]
  obtain ⟨hmx, hmy⟩ := posRatPair_real_coords_eq_add_vertices v
  rw [Set.mem_ofPred_eq, matNorm_toSL2Nat] at hv
  calc
    ((v.x : ℝ) + (v.y : ℝ)) * c
      = (v.lowerVertex.x : ℝ) * c + (v.lowerVertex.y : ℝ) * c +
          (v.upperVertex.x : ℝ) * c + (v.upperVertex.y : ℝ) * c := by rw [hmx, hmy]; ring
    _ ≤ (v.lowerVertex.x : ℝ) * A 0 0 + (v.lowerVertex.y : ℝ) * A 0 1 +
          (v.upperVertex.x : ℝ) * A 1 0 + (v.upperVertex.y : ℝ) * A 1 1 :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hc00 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hc01 (Nat.cast_nonneg _)))
          (mul_le_mul_of_nonneg_left hc10 (Nat.cast_nonneg _)))
          (mul_le_mul_of_nonneg_left hc11 (Nat.cast_nonneg _))
    _ ≤ R := hv

/-- Corona $c(|\cdot|_A \le R)$ defined by a positive real $2 \times 2$ matrix $A$
((8.17)). -/
@[expose] noncomputable def matCorona (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 < A i j)
    (R : ℝ) : IdealSet.Corona :=
  fundCorona (isFundMonotone_matNorm fun i j ↦ (hA i j).le) R (finite_matNorm hA R)

@[simp] theorem mem_matCorona (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 < A i j)
    (R : ℝ) {v : PosRatPair} : v ∈ (matCorona A hA R).1 ↔ matNorm A v.toSL2Nat ≤ R :=
  mem_fundCorona _ R _

/-- Rank-one matrix $\begin{pmatrix} \alpha & \beta \\ \alpha & \beta \end{pmatrix}$ defining
linear norms ((8.18)). -/
@[expose] def linearMat (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![α, β; α, β]

/-- Linear norm $|(x, y)|_{(\alpha, \beta)} = \alpha x + \beta y$ on
$\mathbb{N} \times \mathbb{N}$ (`fib.tex:3217`). -/
@[expose] def linearProdNorm (α β : ℝ) (q : ℕ × ℕ) : ℝ := α * (q.1 : ℝ) + β * (q.2 : ℝ)

/-- Linear norm $|v|_{(\alpha, \beta)} = \alpha v_x + \beta v_y$ on $\underline{\mathbb{Q}}^+$
((8.18)). -/
@[expose] def linearNorm (α β : ℝ) (v : PosRatPair) : ℝ := α * (v.x : ℝ) + β * (v.y : ℝ)

/-- Linear norm $|u|_{(\alpha, \beta)} = \alpha u_x + \beta u_y$ on Farey vertices
$\mathcal{G}_0$ ((8.18)). -/
@[expose] def vertexLinearNorm (α β : ℝ) (u : FareyVertex) : ℝ := α * (u.x : ℝ) + β * (u.y : ℝ)

lemma linearProdNorm_def (α β : ℝ) (q : ℕ × ℕ) :
    linearProdNorm α β q = α * (q.1 : ℝ) + β * (q.2 : ℝ) := rfl

lemma linearNorm_def (α β : ℝ) (v : PosRatPair) :
    linearNorm α β v = α * (v.x : ℝ) + β * (v.y : ℝ) := rfl

lemma vertexLinearNorm_def (α β : ℝ) (u : FareyVertex) :
    vertexLinearNorm α β u = α * (u.x : ℝ) + β * (u.y : ℝ) := rfl

lemma posRatNorm_linearProdNorm (α β : ℝ) (v : PosRatPair) :
    posRatNorm (linearProdNorm α β) v = linearNorm α β v := rfl

lemma isProdPointwiseMono_linearProdNorm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsProdPointwiseMono (linearProdNorm α β) := fun _ _ h1 h2 ↦ by
  simp only [linearProdNorm_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hα)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hβ)

lemma isProdNatHomog_linearProdNorm (α β : ℝ) : IsProdNatHomog (linearProdNorm α β) :=
  fun a q _ ↦ by simp only [linearProdNorm_def, Nat.cast_mul]; ring

lemma isProdSubadditive_linearProdNorm (α β : ℝ) : IsProdSubadditive (linearProdNorm α β) :=
  fun u v ↦ by simp only [linearProdNorm_def, Nat.cast_add]; linarith

theorem linearNorm_eq_matNorm (α β : ℝ) (v : PosRatPair) :
    linearNorm α β v = matNorm (linearMat α β) v.toSL2Nat := by
  obtain ⟨hmx, hmy⟩ := posRatPair_real_coords_eq_add_vertices v
  rw [linearNorm_def, matNorm_toSL2Nat, hmx, hmy]
  simp only [linearMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one]
  ring

/-- Vertex additivity of linear norms ((8.18)):
$|v|_{(\alpha, \beta)} = |v_+|_{(\alpha, \beta)} + |v_-|_{(\alpha, \beta)}$. -/
theorem linearNorm_eq_add_vertices (α β : ℝ) (v : PosRatPair) :
    linearNorm α β v =
      vertexLinearNorm α β v.upperVertex + vertexLinearNorm α β v.lowerVertex := by
  obtain ⟨hmx, hmy⟩ := posRatPair_real_coords_eq_add_vertices v
  rw [linearNorm_def, vertexLinearNorm_def, vertexLinearNorm_def, hmx, hmy]; ring

private lemma act_zero_infty_coords (g : SL2Nat) :
    ((FareyVertex.zero.act g).x : ℝ) = g.1.1 0 0 ∧
      ((FareyVertex.zero.act g).y : ℝ) = g.1.1 0 1 ∧
      ((FareyVertex.infty.act g).x : ℝ) = g.1.1 1 0 ∧
      ((FareyVertex.infty.act g).y : ℝ) = g.1.1 1 1 :=
  ⟨by exact_mod_cast (by simp : ((FareyVertex.zero.act g).x : ℤ) = g.1.1 0 0),
    by exact_mod_cast (by simp : ((FareyVertex.zero.act g).y : ℤ) = g.1.1 0 1),
    by exact_mod_cast (by simp : ((FareyVertex.infty.act g).x : ℤ) = g.1.1 1 0),
    by exact_mod_cast (by simp : ((FareyVertex.infty.act g).y : ℤ) = g.1.1 1 1)⟩

theorem linearMat_mul_transpose (α β : ℝ) (g : SL2Nat) :
    linearMat α β * (g.1.1.map Int.cast).transpose =
      linearMat (vertexLinearNorm α β (FareyVertex.zero.act g))
        (vertexLinearNorm α β (FareyVertex.infty.act g)) := by
  obtain ⟨h0x, h0y, h1x, h1y⟩ := act_zero_infty_coords g
  rw [vertexLinearNorm_def, vertexLinearNorm_def, h0x, h0y, h1x, h1y]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [linearMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix transformation identity (8.18):
$|v \cdot g|_{(\alpha, \beta)} = |v|_{(\alpha, \beta) g^t}$. -/
theorem linearNorm_act (α β : ℝ) (v : PosRatPair) (g : SL2Nat) :
    linearNorm α β (v.act g) =
      linearNorm (vertexLinearNorm α β (FareyVertex.zero.act g))
        (vertexLinearNorm α β (FareyVertex.infty.act g)) v := by
  obtain ⟨h0x, h0y, h1x, h1y⟩ := act_zero_infty_coords g
  have hx : ((v.act g).x : ℝ) = (v.x : ℝ) * g.1.1 0 0 + (v.y : ℝ) * g.1.1 1 0 := by
    exact_mod_cast PosRatPair.act_x v g
  have hy : ((v.act g).y : ℝ) = (v.x : ℝ) * g.1.1 0 1 + (v.y : ℝ) * g.1.1 1 1 := by
    exact_mod_cast PosRatPair.act_y v g
  rw [linearNorm_def, linearNorm_def, vertexLinearNorm_def, vertexLinearNorm_def, hx, hy,
    h0x, h0y, h1x, h1y]
  ring

lemma vertexLinearNorm_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u : FareyVertex) :
    0 < vertexLinearNorm α β u := by
  rw [vertexLinearNorm_def]
  have hu := u.one_le_l1Norm
  rw [FareyVertex.l1Norm_def] at hu
  rcases Nat.eq_zero_or_pos u.x with hx | hx
  · have hy : 1 ≤ u.y := by omega
    exact add_pos_of_nonneg_of_pos (mul_nonneg hα.le (Nat.cast_nonneg _))
      (mul_pos hβ (by exact_mod_cast hy))
  · exact add_pos_of_pos_of_nonneg (mul_pos hα (by exact_mod_cast hx))
      (mul_nonneg hβ.le (Nat.cast_nonneg _))

lemma vertexLinearNorm_zero_act_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : SL2Nat) :
    0 < vertexLinearNorm α β (FareyVertex.zero.act g) :=
  vertexLinearNorm_pos hα hβ _

lemma vertexLinearNorm_infty_act_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : SL2Nat) :
    0 < vertexLinearNorm α β (FareyVertex.infty.act g) :=
  vertexLinearNorm_pos hα hβ _

lemma finite_linearNorm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) :
    Set.Finite {v : PosRatPair | linearNorm α β v ≤ R} := by
  have hpos : ∀ i j, 0 < linearMat α β i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [linearMat, hα, hβ]
  simpa only [linearNorm_eq_matNorm] using finite_matNorm hpos R

/-- Linear-norm corona $c_R^{(\alpha, \beta)} = \{(x, y) \in \underline{\mathbb{Q}}^+ \mid
\alpha x + \beta y \le R\}$ ((8.19)). -/
@[expose] noncomputable def linearCorona {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) :
    IdealSet.Corona :=
  fundCorona (isFundMonotone_posRatNorm (isProdPointwiseMono_linearProdNorm hα.le hβ.le)) R
    (finite_linearNorm hα hβ R)

@[simp] theorem mem_linearCorona {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ)
    {v : PosRatPair} : v ∈ (linearCorona hα hβ R).1 ↔ α * (v.x : ℝ) + β * (v.y : ℝ) ≤ R :=
  mem_fundCorona _ R _

private lemma mem_range_act_iff_between (g : SL2Nat) (u : PosRatPair) :
    (FareyVertex.zero.act g < (u : FareyVertex) ∧
      (u : FareyVertex) < FareyVertex.infty.act g) ↔ ∃ v : PosRatPair, v.act g = u := by
  constructor
  · rintro ⟨h1, h2⟩
    have he : IsFareyEdge (FareyVertex.zero.act g) (FareyVertex.infty.act g) :=
      isFareyEdge_zero_infty.act g
    obtain ⟨a, b, ha, hb, hx, hy⟩ := he.exists_pos_linear_combination_of_between h1 h2
    rw [PosRatPair.toVertex_x] at hx; rw [PosRatPair.toVertex_y] at hy
    have hcop : Nat.Coprime a b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_x : Nat.gcd a b ∣ u.x := by
        rw [hx]; exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)
      have hdvd_y : Nat.gcd a b ∣ u.y := by
        rw [hy]; exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)
      exact Nat.dvd_one.mp (u.coprime.gcd_eq_one ▸ Nat.dvd_gcd hdvd_x hdvd_y)
    refine ⟨⟨a, b, ha, hb, hcop⟩, ?_⟩
    have h0x : ((FareyVertex.zero.act g).x : ℤ) = g.1.1 0 0 := by simp
    have h0y : ((FareyVertex.zero.act g).y : ℤ) = g.1.1 0 1 := by simp
    have h1x : ((FareyVertex.infty.act g).x : ℤ) = g.1.1 1 0 := by simp
    have h1y : ((FareyVertex.infty.act g).y : ℤ) = g.1.1 1 1 := by simp
    ext
    · apply Int.ofNat_inj.mp; rw [PosRatPair.act_x, ← h0x, ← h1x]; exact_mod_cast hx.symm
    · apply Int.ofNat_inj.mp; rw [PosRatPair.act_y, ← h0y, ← h1y]; exact_mod_cast hy.symm
  · rintro ⟨v, rfl⟩
    exact ⟨FareyVertex.strictMono_act g v.zero_lt_toVertex,
      FareyVertex.strictMono_act g v.toVertex_lt_infty⟩

/-- Interval intersection identity (8.20):
$c_R^{(\alpha, \beta)} \cap (\underline{0} g, \underline{\infty} g) =
(c_R^{(\alpha, \beta) g^t}) g$. -/
theorem linearCorona_inter_interval {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (g : SL2Nat) :
    {u : PosRatPair | u ∈ (linearCorona hα hβ R).1 ∧
        FareyVertex.zero.act g < (u : FareyVertex) ∧
        (u : FareyVertex) < FareyVertex.infty.act g} =
      (fun v : PosRatPair ↦ v.act g) ''
        ((linearCorona (vertexLinearNorm_zero_act_pos hα hβ g)
          (vertexLinearNorm_infty_act_pos hα hβ g) R).1 : Set PosRatPair) := by
  ext u
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image, mem_linearCorona]
  constructor
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨v, rfl⟩ := (mem_range_act_iff_between g u).mp ⟨h1, h2⟩
    have hact := linearNorm_act α β v g
    rw [linearNorm_def, linearNorm_def] at hact
    exact ⟨v, by linarith, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hact := linearNorm_act α β v g
    rw [linearNorm_def, linearNorm_def] at hact
    exact ⟨by linarith, (mem_range_act_iff_between g (v.act g)).mpr ⟨v, rfl⟩⟩

theorem linearCorona_inter_interval_finset {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ)
    (g : SL2Nat) :
    ((linearCorona hα hβ R).1.carrier.filter fun u : PosRatPair ↦
        FareyVertex.zero.act g < (u : FareyVertex) ∧
        (u : FareyVertex) < FareyVertex.infty.act g) =
      (linearCorona (vertexLinearNorm_zero_act_pos hα hβ g)
        (vertexLinearNorm_infty_act_pos hα hβ g) R).1.carrier.image (·.act g) := by
  rw [← Finset.coe_inj, Finset.coe_filter, Finset.coe_image]
  exact linearCorona_inter_interval hα hβ R g

/-- When the interval intersection (8.20) is nonempty, the interval endpoints satisfy
the linear-norm bound `< R`. -/
theorem linearCorona_endpoints_lt_of_inter_nonempty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (R : ℝ) (g : SL2Nat)
    (hne : (linearCorona (vertexLinearNorm_zero_act_pos hα hβ g)
      (vertexLinearNorm_infty_act_pos hα hβ g) R).1.carrier.Nonempty) :
    vertexLinearNorm α β (FareyVertex.zero.act g) < R ∧
      vertexLinearNorm α β (FareyVertex.infty.act g) < R := by
  obtain ⟨v, hv⟩ := hne
  rw [IdealSet.mem_carrier, mem_linearCorona] at hv
  have h0pos := vertexLinearNorm_zero_act_pos hα hβ g
  have h1pos := vertexLinearNorm_infty_act_pos hα hβ g
  have hvx : (1 : ℝ) ≤ (v.x : ℝ) := by exact_mod_cast v.x_pos
  have hvy : (1 : ℝ) ≤ (v.y : ℝ) := by exact_mod_cast v.y_pos
  have hmul0 := le_mul_of_one_le_right h0pos.le hvx
  have hmul1 := le_mul_of_one_le_right h1pos.le hvy
  exact ⟨by linarith [mul_pos h1pos (by positivity : (0 : ℝ) < (v.y : ℝ))],
    by linarith [mul_pos h0pos (by positivity : (0 : ℝ) < (v.x : ℝ))]⟩

end Papers.arxiv_2105_14537

end
