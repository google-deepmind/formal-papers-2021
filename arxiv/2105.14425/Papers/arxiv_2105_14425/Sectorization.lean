module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sectorization Change-of-Variables Theorem on the Positive Orthant

Recursive decomposition of the positive orthant `(0, ∞)^{m + 1}` into `(0, ∞) × (0, 1)^m` with
Jacobian `s^m ∏ k, t_k^{m - 1 - k}` (`arXiv:2105.14425v2`, Section 4.1).

## Main declarations

* `Papers.arxiv_2105_14425.posOrthant`, `Papers.arxiv_2105_14425.posOrthant_def`,
  `Papers.arxiv_2105_14425.mem_posOrthant`,
  `Papers.arxiv_2105_14425.measurableSet_posOrthant`: the positive orthant `(0, ∞)^m`.
* `Papers.arxiv_2105_14425.unitCube`, `Papers.arxiv_2105_14425.unitCube_def`,
  `Papers.arxiv_2105_14425.mem_unitCube`, `Papers.arxiv_2105_14425.measurableSet_unitCube`:
  the open unit cube `(0, 1)^m`.
* `Papers.arxiv_2105_14425.sectorJacobian`, `Papers.arxiv_2105_14425.sectorJacobian_def`,
  `Papers.arxiv_2105_14425.sectorJacobian_zero`,
  `Papers.arxiv_2105_14425.sectorJacobian_succ`,
  `Papers.arxiv_2105_14425.sectorJacobian_pos`: angular Jacobian on `(0, 1)^m`.
* `Papers.arxiv_2105_14425.integrableOn_sector_iff`,
  `Papers.arxiv_2105_14425.integral_Ioi_pi_eq_sector`: integrability equivalence and recursive
  sectorization change-of-variables theorems.

## Source correspondence

* `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
  - Section 4.1 (``, Change of parametrization, lines 597–607):
    `posOrthant`, `unitCube`, `sectorJacobian`, `integrableOn_sector_iff`,
    `integral_Ioi_pi_eq_sector`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2105_14425

/-- The positive orthant `(0, ∞)^m` in `Fin m → ℝ`. -/
@[expose] def posOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioi 0

/-- Unfolds `posOrthant m` to `Set.pi Set.univ fun _ ↦ Set.Ioi 0`. -/
theorem posOrthant_def (m : ℕ) :
    posOrthant m = Set.pi Set.univ fun _ ↦ Set.Ioi 0 := rfl

/-- Membership characterization for `posOrthant m`. -/
@[simp, grind =]
theorem mem_posOrthant {m : ℕ} {x : Fin m → ℝ} :
    x ∈ posOrthant m ↔ ∀ i, 0 < x i := by
  simp [posOrthant_def]

/-- `posOrthant m` is measurable. -/
theorem measurableSet_posOrthant (m : ℕ) : MeasurableSet (posOrthant m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- The open unit cube `(0, 1)^m` in `Fin m → ℝ`. -/
@[expose] def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo 0 1

/-- Unfolds `unitCube m` to `Set.pi Set.univ fun _ ↦ Set.Ioo 0 1`. -/
theorem unitCube_def (m : ℕ) :
    unitCube m = Set.pi Set.univ fun _ ↦ Set.Ioo 0 1 := rfl

/-- Membership characterization for `unitCube m`. -/
@[simp, grind =]
theorem mem_unitCube {m : ℕ} {t : Fin m → ℝ} :
    t ∈ unitCube m ↔ ∀ i, t i ∈ Set.Ioo 0 1 := by
  simp [unitCube_def]

/-- `unitCube m` is measurable. -/
theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Angular Jacobian `∏ k : Fin m, (t k) ^ (m - 1 - k.1)` for sectorization on `(0, 1)^m`. -/
@[expose] def sectorJacobian (m : ℕ) (t : Fin m → ℝ) : ℝ :=
  ∏ k : Fin m, (t k) ^ (m - 1 - k.1)

/-- Unfolds `sectorJacobian m t` to `∏ k : Fin m, (t k) ^ (m - 1 - k.1)`. -/
theorem sectorJacobian_def (m : ℕ) (t : Fin m → ℝ) :
    sectorJacobian m t = ∏ k : Fin m, (t k) ^ (m - 1 - k.1) := rfl

/-- Base value `sectorJacobian 0 t = 1`. -/
@[simp, grind =]
theorem sectorJacobian_zero (t : Fin 0 → ℝ) : sectorJacobian 0 t = 1 := by
  simp [sectorJacobian_def]

/-- Recursive factorization
`sectorJacobian (m + 1) t = (t 0)^m * sectorJacobian m (t ∘ Fin.succ)`. -/
@[simp, grind =]
theorem sectorJacobian_succ (m : ℕ) (t : Fin (m + 1) → ℝ) :
    sectorJacobian (m + 1) t = (t 0) ^ m * sectorJacobian m (fun j ↦ t j.succ) := by
  rw [sectorJacobian_def, Fin.prod_univ_succ]
  congr 1
  rw [sectorJacobian_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Fin.val_succ]
  omega

/-- Strict positivity of `sectorJacobian m t` on `unitCube m`. -/
theorem sectorJacobian_pos {m : ℕ} {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 < sectorJacobian m t := by
  rw [sectorJacobian_def]
  exact Finset.prod_pos fun k _ ↦ pow_pos (mem_unitCube.mp ht k).1 _

private lemma measurable_sectorJacobian (m : ℕ) : Measurable (sectorJacobian m) := by
  rw [show sectorJacobian m = fun t : Fin m → ℝ ↦ ∏ k : Fin m, (t k) ^ (m - 1 - k.1) from rfl]
  fun_prop

private lemma image_const_mul_Ioi' {c : ℝ} (hc : 0 < c) :
    (fun s : ℝ ↦ c * s) '' Ioi 0 = Ioi 0 := by
  ext u
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨s, hs, hsu⟩ ↦ hsu ▸ mul_pos hc hs, fun hu ↦ ⟨u / c, div_pos hu hc, ?_⟩⟩
  field_simp [hc.ne']

private def sectorInv : (m : ℕ) → (Fin (m + 1) → ℝ) → ℝ × (Fin m → ℝ)
  | 0, x => (x 0, Fin.elim0)
  | m + 1, x =>
    let p := sectorInv m (Fin.init x)
    (p.1 + x (Fin.last (m + 1)), Fin.cons (p.1 / (p.1 + x (Fin.last (m + 1)))) p.2)

private lemma measurable_sectorInv (m : ℕ) : Measurable (sectorInv m) := by
  induction m with
  | zero =>
    exact (continuous_apply 0).measurable.prodMk measurable_const
  | succ m ih =>
    have hinit : Measurable (Fin.init : (Fin (m + 2) → ℝ) → Fin (m + 1) → ℝ) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
    have hcomp := ih.comp hinit
    have hlast : Measurable (fun x : Fin (m + 2) → ℝ ↦ x (Fin.last (m + 1))) :=
      measurable_pi_apply _
    refine (hcomp.fst.add hlast).prodMk ?_
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hcomp.fst.div (hcomp.fst.add hlast)
    · exact (measurable_pi_apply j).comp hcomp.snd

private lemma measurable_sectorMap
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦ u m p.1 p.2) := by
  induction m with
  | zero =>
    have h_eq : (fun p : ℝ × (Fin 0 → ℝ) ↦ u 0 p.1 p.2) = fun p _ ↦ p.1 := by
      ext p i
      exact hu0 p.1 p.2 i
    rw [h_eq]
    exact Measurable.of_eval fun _ ↦ measurable_fst
  | succ m ih =>
    have h_eq : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ u (m + 1) p.1 p.2) =
        fun p ↦ Fin.snoc (u m (p.1 * p.2 0) (fun j ↦ p.2 j.succ)) (p.1 * (1 - p.2 0)) := by
      ext p i
      rw [hu_succ]
    rw [h_eq]
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_fst.mul (measurable_const.sub ((measurable_pi_apply 0).comp measurable_snd))
    · simp only [Fin.snoc_castSucc]
      have h_inner : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          (p.1 * p.2 0, fun k : Fin m ↦ p.2 k.succ)) :=
        (measurable_fst.mul ((measurable_pi_apply 0).comp measurable_snd)).prodMk
          (Measurable.of_eval fun k : Fin m ↦ (measurable_pi_apply k.succ).comp measurable_snd)
      exact (measurable_pi_apply j).comp (ih.comp h_inner)

private lemma sectorInv_right_inv
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    (m : ℕ) {x : Fin (m + 1) → ℝ} (hx : x ∈ posOrthant (m + 1)) :
    sectorInv m x ∈ Ioi 0 ×ˢ unitCube m ∧ u m (sectorInv m x).1 (sectorInv m x).2 = x := by
  induction m with
  | zero =>
    have hx0 : 0 < x 0 := mem_posOrthant.mp hx 0
    refine ⟨⟨hx0, mem_unitCube.mpr fun i ↦ Fin.elim0 i⟩, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    exact hu0 (x 0) Fin.elim0 0
  | succ m ih =>
    have hy_mem : Fin.init x ∈ posOrthant (m + 1) :=
      mem_posOrthant.mpr fun j ↦ mem_posOrthant.mp hx j.castSucc
    have hz : 0 < x (Fin.last (m + 1)) := mem_posOrthant.mp hx (Fin.last (m + 1))
    obtain ⟨⟨hr, ht'⟩, hu_eq⟩ := ih hy_mem
    set r := (sectorInv m (Fin.init x)).1
    set t' := (sectorInv m (Fin.init x)).2
    set z := x (Fin.last (m + 1))
    have hrz : 0 < r + z := add_pos hr hz
    have ht0 : r / (r + z) ∈ Ioo 0 1 :=
      ⟨div_pos hr hrz, (div_lt_one hrz).mpr (lt_add_of_pos_right r hz)⟩
    refine ⟨⟨hrz, mem_unitCube.mpr fun i ↦ Fin.cases ht0 (fun j ↦ mem_unitCube.mp ht' j) i⟩, ?_⟩
    simp only [sectorInv]
    rw [hu_succ]
    let c : Fin (m + 1) → ℝ := Fin.cons (r / (r + z)) t'
    have h1 : (r + z) * c 0 = r := by
      simp only [c, Fin.cons_zero]
      field_simp [hrz.ne']
    have h2 : (fun j : Fin m ↦ c j.succ) = t' := by
      ext j
      simp [c]
    have h3 : (r + z) * (1 - c 0) = z := by
      simp only [c, Fin.cons_zero]
      field_simp [hrz.ne']
      ring
    rw [h1, h2, h3, hu_eq, Fin.snoc_init_self]

private lemma sectorInv_left_inv
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    (m : ℕ) {p : ℝ × (Fin m → ℝ)} (hp : p ∈ Ioi 0 ×ˢ unitCube m) :
    u m p.1 p.2 ∈ posOrthant (m + 1) ∧ sectorInv m (u m p.1 p.2) = p := by
  induction m with
  | zero =>
    obtain ⟨s, t⟩ := p
    have hs : 0 < s := hp.1
    refine ⟨mem_posOrthant.mpr fun i ↦ by rw [hu0]; exact hs, ?_⟩
    exact Prod.ext (hu0 s t 0) (Subsingleton.elim _ _)
  | succ m ih =>
    obtain ⟨s, t⟩ := p
    have hs : 0 < s := hp.1
    have ht : t ∈ unitCube (m + 1) := hp.2
    have ht0 : t 0 ∈ Ioo 0 1 := mem_unitCube.mp ht 0
    have ht' : (fun j : Fin m ↦ t j.succ) ∈ unitCube m :=
      mem_unitCube.mpr fun j ↦ mem_unitCube.mp ht j.succ
    have hr : 0 < s * t 0 := mul_pos hs ht0.1
    have hz : 0 < s * (1 - t 0) := mul_pos hs (sub_pos.mpr ht0.2)
    have hp' : (s * t 0, fun j : Fin m ↦ t j.succ) ∈ Ioi 0 ×ˢ unitCube m := ⟨hr, ht'⟩
    obtain ⟨hu_mem, hinv_eq⟩ := ih hp'
    rw [hu_succ]
    refine ⟨mem_posOrthant.mpr fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hz
      · simpa using mem_posOrthant.mp hu_mem j
    · dsimp only [sectorInv]
      rw [Fin.init_snoc, Fin.snoc_last, hinv_eq]
      ext
      · dsimp only
        ring
      · rename_i i
        dsimp only
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          have h_add : s * t 0 + s * (1 - t 0) = s := by ring
          rw [h_add]
          field_simp [hs.ne']
        · simp

private lemma lintegral_Ioi_prod_Ioi_eq_Ioi_prod_Ioo
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal q.1 * H (q.1 * (1 - q.2), q.1 * q.2)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H p := by
  have h1 : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H p) =
      ∫⁻ z in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal z * H (z, z * w) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have himg : (fun w : ℝ ↦ z * w) '' Ioi 0 = Ioi 0 := image_const_mul_Ioi' hz
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun w _ ↦ ((hasDerivAt_id' w).const_mul z).hasDerivWithinAt)
      (mul_right_injective₀ hz.ne').injOn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [mul_one, abs_of_pos hz]
  have h2 : (∫⁻ z in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal z * H (z, z * w)) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * H (z, z * w) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * H (p.1, p.1 * p.2)) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
        (hH.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))
    exact lintegral_lintegral_swap hm.aemeasurable
  have h3 : (∫⁻ w in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * H (z, z * w)) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (1 + w) ^ 2) * H (s / (1 + w), s * w / (1 + w)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    have hw1 : 0 < 1 + w := by linarith
    have himg : (fun s : ℝ ↦ s / (1 + w)) '' Ioi 0 = Ioi 0 := by
      simpa [div_eq_inv_mul] using image_const_mul_Ioi' (inv_pos.mpr hw1)
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun s _ ↦ ((hasDerivAt_id' s).div_const (1 + w)).hasDerivWithinAt)
      (fun s₁ _ s₂ _ h ↦ by
        rw [div_eq_div_iff hw1.ne' hw1.ne'] at h
        exact mul_right_cancel₀ hw1.ne' h)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [one_div, abs_of_pos (inv_pos.mpr hw1), ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hw1.le)]
    congr 2
    · field_simp [hw1.ne']
    · ring_nf
  have h4 : (∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (1 + w) ^ 2) * H (s / (1 + w), s * w / (1 + w))) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (1 + w) ^ 2) * H (s / (1 + w), s * w / (1 + w)) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.2 / (1 + p.1) ^ 2) * H (p.2 / (1 + p.1), p.2 * p.1 / (1 + p.1))) :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_snd.div
        ((measurable_const.add measurable_fst).pow_const 2))).mul
        (hH.comp ((measurable_snd.div (measurable_const.add measurable_fst)).prodMk
          ((measurable_snd.mul measurable_fst).div (measurable_const.add measurable_fst))))
    exact lintegral_lintegral_swap hm.aemeasurable
  have h5 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (1 + w) ^ 2) * H (s / (1 + w), s * w / (1 + w))) =
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal q.1 * H (q.1 * (1 - q.2), q.1 * q.2) := by
    have hm_rhs : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal q.1 * H (q.1 * (1 - q.2), q.1 * q.2)) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
        (hH.comp ((measurable_fst.mul (measurable_const.sub measurable_snd)).prodMk
          (measurable_fst.mul measurable_snd)))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_rhs.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    let σ : ℝ → ℝ := fun w ↦ w / (1 + w)
    have hσ_img : σ '' Ioi 0 = Ioo 0 1 := by
      ext t₀
      simp only [mem_image, mem_Ioi, mem_Ioo, σ]
      refine ⟨fun ⟨w, hw, hwt⟩ ↦ ?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
      · have hw1 : 0 < 1 + w := by linarith
        rw [← hwt]
        exact ⟨div_pos hw hw1, (div_lt_one hw1).mpr (lt_one_add w)⟩
      · refine ⟨t₀ / (1 - t₀), div_pos ht0 (sub_pos.mpr ht1), ?_⟩
        field_simp [(sub_pos.mpr ht1).ne']
        ring
    have hσ_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt σ (1 / (1 + w) ^ 2) (Ioi 0) w := by
      intro w (hw : 0 < w)
      have hw1 : 1 + w ≠ 0 := by linarith
      have hd := HasDerivAt.div (hasDerivAt_id w) ((hasDerivAt_id w).const_add 1) hw1
      refine hd.hasDerivWithinAt.congr_deriv ?_
      simp only [id_eq]
      ring
    have hσ_inj : InjOn σ (Ioi 0) := by
      intro w₁ (hw₁ : 0 < w₁) w₂ (hw₂ : 0 < w₂) h
      have h1 : 1 + w₁ ≠ 0 := by linarith
      have h2 : 1 + w₂ ≠ 0 := by linarith
      simp only [σ] at h
      rw [div_eq_div_iff h1 h2] at h
      linarith
    rw [← hσ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hσ_deriv hσ_inj]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    have hw1 : 0 < 1 + w := by linarith
    rw [abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hw1)), ← mul_assoc,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr (sq_nonneg (1 + w)))]
    congr 2
    · ring
    · dsimp only [σ]
      ext <;> field_simp [hw1.ne'] ; ring
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm

private lemma map_sectorMap_withDensity
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    (m : ℕ) :
    Measure.map (fun p : ℝ × (Fin m → ℝ) ↦ u m p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ unitCube m)).withDensity
        (fun p ↦ ENNReal.ofReal (p.1 ^ m * sectorJacobian m p.2))) =
      volume.restrict (posOrthant (m + 1)) := by
  induction m with
  | zero =>
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_sectorMap hu0 hu_succ 0) hE,
      withDensity_apply _ ((measurable_sectorMap hu0 hu_succ 0) hE),
      Measure.restrict_apply hE]
    let e : ℝ × (Fin 0 → ℝ) ≃ᵐ (Fin 1 → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm
    have he_eq : ∀ p : ℝ × (Fin 0 → ℝ), u 0 p.1 p.2 = e p := fun p ↦ by
      ext i
      rw [Fin.eq_zero i, hu0]
      simp [e]
    have h_pre : e ⁻¹' (E ∩ posOrthant 1) = e ⁻¹' E ∩ (Ioi 0 ×ˢ unitCube 0) := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_posOrthant, Fin.forall_fin_one, mem_prod,
        mem_Ioi, mem_unitCube, IsEmpty.forall_iff, and_true]
      simp [e]
    have h_dens : ∀ p ∈ Ioi (0 : ℝ) ×ˢ unitCube 0,
        ENNReal.ofReal (p.1 ^ 0 * sectorJacobian 0 p.2) = 1 := fun p _ ↦ by
      simp
    rw [Measure.restrict_restrict ((measurable_sectorMap hu0 hu_succ 0) hE)]
    calc
      ∫⁻ p in (fun p : ℝ × (Fin 0 → ℝ) ↦ u 0 p.1 p.2) ⁻¹' E ∩ (Ioi 0 ×ˢ unitCube 0),
          ENNReal.ofReal (p.1 ^ 0 * sectorJacobian 0 p.2)
          = ∫⁻ p in e ⁻¹' E ∩ (Ioi 0 ×ˢ unitCube 0), 1 := by
            simp_rw [he_eq]
            exact setLIntegral_congr_fun
              ((e.measurable hE).inter
                ((measurableSet_Ioi (a := (0 : ℝ))).prod (measurableSet_unitCube 0)))
              fun p hp ↦ h_dens p hp.2
      _ = volume (e ⁻¹' (E ∩ posOrthant 1)) := by
            rw [setLIntegral_one, h_pre]
      _ = volume (E ∩ posOrthant 1) := by
            rw [← he_mp.map_eq,
              Measure.map_apply e.measurable (hE.inter (measurableSet_posOrthant 1))]
  | succ m ih =>
    refine Measure.ext fun E hE ↦ ?_
    let U : (k : ℕ) → ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ := fun k p ↦ u k p.1 p.2
    let w : (k : ℕ) → ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun k p ↦
      ENNReal.ofReal (p.1 ^ k * sectorJacobian k p.2)
    let S : (k : ℕ) → Set (ℝ × (Fin k → ℝ)) := fun k ↦ Ioi (0 : ℝ) ×ˢ unitCube k
    have hw_meas : ∀ k, Measurable (w k) := fun k ↦
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_fst.pow_const k).mul ((measurable_sectorJacobian k).comp measurable_snd))
    have hU_meas : ∀ k, Measurable (U k) := fun k ↦ measurable_sectorMap hu0 hu_succ k
    let g : (Fin (m + 2) → ℝ) → ℝ≥0∞ := E.indicator 1
    have hg : Measurable g := measurable_const.indicator hE
    have hgU : Measurable (fun p ↦ g (U (m + 1) p)) := hg.comp (hU_meas (m + 1))
    have h_wd_succ :
        (∫⁻ p in S (m + 1), w (m + 1) p * g (U (m + 1) p)) =
          ∫⁻ p, g (U (m + 1) p) ∂((volume.restrict (S (m + 1))).withDensity (w (m + 1))) :=
      (lintegral_withDensity_eq_lintegral_mul₀ (hw_meas (m + 1)).aemeasurable hgU.aemeasurable).symm
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE,
      lintegral_map hg (hU_meas (m + 1)), ← h_wd_succ]
    let e_head : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have he_head_mp : MeasurePreserving e_head volume volume :=
      volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
    let e_prod : ℝ × (Fin (m + 1) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin m → ℝ) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e_head).trans
        MeasurableEquiv.prodAssoc.symm
    have he_prod_mp : MeasurePreserving e_prod volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e_head)
          volume volume := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod he_head_mp
      exact (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin m → ℝ)).symm.comp h1
    have h_coe (s t₀ : ℝ) (t' : Fin m → ℝ) :
        e_prod.symm ((s, t₀), t') = (s, Fin.cons t₀ t') := by
      change (s, e_head.symm (t₀, t')) = (s, Fin.cons t₀ t')
      congr 1
      ext i
      simp [e_head]
    have h_S_pre : e_prod.symm ⁻¹' S (m + 1) = (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) ×ˢ unitCube m := by
      ext ⟨⟨s, t₀⟩, t'⟩
      rw [mem_preimage, h_coe]
      simp only [S, mem_prod, mem_Ioi, mem_unitCube, mem_Ioo]
      constructor
      · rintro ⟨hs, ht⟩
        exact ⟨⟨hs, ht 0⟩, fun j ↦ ht j.succ⟩
      · rintro ⟨⟨hs, ht₀⟩, ht'⟩
        exact ⟨hs, Fin.cases ht₀ ht'⟩
    have h_step_split :
        (∫⁻ p in S (m + 1), w (m + 1) p * g (U (m + 1) p)) =
          ∫⁻ t' in unitCube m, ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
            ENNReal.ofReal q.1 * (w m (q.1 * q.2, t') *
              g (Fin.snoc (U m (q.1 * q.2, t')) (q.1 * (1 - q.2)))) := by
      rw [← he_prod_mp.symm.setLIntegral_comp_preimage_emb e_prod.symm.measurableEmbedding,
        h_S_pre, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact lintegral_prod_symm' (μ := volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
        (ν := volume.restrict (unitCube m)) _
        ((hw_meas (m + 1)).comp e_prod.symm.measurable |>.mul
          (hg.comp ((hU_meas (m + 1)).comp e_prod.symm.measurable))) |>.trans
        (setLIntegral_congr_fun (measurableSet_unitCube m) fun t' _ ↦
          setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨s, t₀⟩ hq ↦ by
            have hs : 0 < s := hq.1
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [h_coe]
            have hU_eq : U (m + 1) (s, Fin.cons t₀ t') =
                Fin.snoc (U m (s * t₀, t')) (s * (1 - t₀)) := by
              simp only [U, hu_succ, Fin.cons_zero]
              rfl
            have hw_eq : w (m + 1) (s, Fin.cons t₀ t') =
                ENNReal.ofReal s * w m (s * t₀, t') := by
              simp only [w]
              rw [← ENNReal.ofReal_mul hs.le]
              congr 1
              have h_succ : (fun j : Fin m ↦ (Fin.cons t₀ t' : Fin (m + 1) → ℝ) j.succ) = t' := by
                ext j
                simp
              rw [sectorJacobian_succ, h_succ, Fin.cons_zero, mul_pow]
              ring
            rw [hU_eq, hw_eq, mul_assoc])
    have h_2d :
        (∫⁻ t' in unitCube m, ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
          ENNReal.ofReal q.1 * (w m (q.1 * q.2, t') *
            g (Fin.snoc (U m (q.1 * q.2, t')) (q.1 * (1 - q.2))))) =
          ∫⁻ z in Ioi (0 : ℝ), ∫⁻ p in S m, w m p * g (Fin.snoc (U m p) z) := by
      have h_inner_2d (t' : Fin m → ℝ) :
          (∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
            ENNReal.ofReal q.1 * (w m (q.1 * q.2, t') *
              g (Fin.snoc (U m (q.1 * q.2, t')) (q.1 * (1 - q.2))))) =
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            w m (p.2, t') * g (Fin.snoc (U m (p.2, t')) p.1) := by
        let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
          w m (p.2, t') * g (Fin.snoc (α := fun _ ↦ ℝ) (U m (p.2, t')) p.1)
        have hH : Measurable H := by
          have h_snoc : Measurable (fun p : ℝ × ℝ ↦
              Fin.snoc (α := fun _ ↦ ℝ) (U m (p.2, t')) p.1) := by
            refine Measurable.of_eval fun i ↦ ?_
            induction i using Fin.lastCases with
            | last => simp [measurable_fst]
            | cast j =>
              simpa only [Fin.snoc_castSucc, Function.comp_def] using
                (measurable_pi_apply j).comp
                  ((hU_meas m).comp (measurable_snd.prodMk measurable_const))
          exact ((hw_meas m).comp (measurable_snd.prodMk measurable_const)).mul (hg.comp h_snoc)
        exact lintegral_Ioi_prod_Ioi_eq_Ioi_prod_Ioo hH
      simp_rw [h_inner_2d]
      have hm_triple : Measurable (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
          w m (q.2.2, q.1) * g (Fin.snoc (α := fun _ ↦ ℝ) (U m (q.2.2, q.1)) q.2.1)) := by
        have h_snoc : Measurable (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (U m (q.2.2, q.1)) q.2.1) := by
          refine Measurable.of_eval fun i ↦ ?_
          induction i using Fin.lastCases with
          | last =>
            simpa only [Fin.snoc_last, Function.comp_def] using measurable_fst.comp measurable_snd
          | cast j =>
            simpa only [Fin.snoc_castSucc, Function.comp_def] using
              (measurable_pi_apply j).comp
                ((hU_meas m).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
        exact ((hw_meas m).comp
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).mul (hg.comp h_snoc)
      have h_swap1 :
          (∫⁻ t' in unitCube m, ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            w m (p.2, t') * g (Fin.snoc (U m (p.2, t')) p.1)) =
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∫⁻ t' in unitCube m,
            w m (p.2, t') * g (Fin.snoc (U m (p.2, t')) p.1) := by
        rw [← lintegral_prod _ hm_triple.aemeasurable,
          ← lintegral_prod_symm' (μ := volume.restrict (unitCube m))
            (ν := volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) _ hm_triple,
          lintegral_prod _ hm_triple.aemeasurable]
      rw [h_swap1]
      have hm_zr : Measurable (fun q : (ℝ × ℝ) × (Fin m → ℝ) ↦
          w m (q.1.2, q.2) * g (Fin.snoc (α := fun _ ↦ ℝ) (U m (q.1.2, q.2)) q.1.1)) :=
        hm_triple.comp measurable_swap
      rw [← lintegral_prod _ hm_zr.aemeasurable]
      let e_assoc : (ℝ × ℝ) × (Fin m → ℝ) ≃ᵐ ℝ × (ℝ × (Fin m → ℝ)) :=
        MeasurableEquiv.prodAssoc
      have he_assoc_mp : MeasurePreserving e_assoc
          ((volume.restrict (Ioi 0 ×ˢ Ioi 0)).prod (volume.restrict (unitCube m)))
          ((volume.restrict (Ioi 0)).prod (volume.restrict (S m))) := by
        simp only [S, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact measurePreserving_prodAssoc _ _ _
      have hm_assoc : Measurable (fun b : ℝ × (ℝ × (Fin m → ℝ)) ↦
          w m b.2 * g (Fin.snoc (α := fun _ ↦ ℝ) (U m b.2) b.1)) :=
        hm_zr.comp e_assoc.symm.measurable
      have h_assoc_int :
          (∫⁻ q : (ℝ × ℝ) × (Fin m → ℝ),
            w m (q.1.2, q.2) * g (Fin.snoc (U m (q.1.2, q.2)) q.1.1)
            ∂((volume.restrict (Ioi 0 ×ˢ Ioi 0)).prod (volume.restrict (unitCube m)))) =
          ∫⁻ b : ℝ × (ℝ × (Fin m → ℝ)), w m b.2 * g (Fin.snoc (U m b.2) b.1)
            ∂((volume.restrict (Ioi 0)).prod (volume.restrict (S m))) := by
        rw [← he_assoc_mp.lintegral_comp' hm_assoc.aemeasurable]
        rfl
      rw [h_assoc_int]
      exact lintegral_prod _ hm_assoc.aemeasurable
    have h_apply_ih :
        (∫⁻ z in Ioi (0 : ℝ), ∫⁻ p in S m, w m p * g (Fin.snoc (U m p) z)) =
          ∫⁻ z in Ioi (0 : ℝ), ∫⁻ y in posOrthant (m + 1), g (Fin.snoc y z) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      have hg_snoc : Measurable (fun y : Fin (m + 1) → ℝ ↦ g (Fin.snoc y z)) := by
        refine hg.comp (Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
        · simp
        · simpa using measurable_pi_apply j
      have hgU_m : Measurable (fun p ↦ g (Fin.snoc (U m p) z)) := hg_snoc.comp (hU_meas m)
      have h_wd : (∫⁻ p in S m, w m p * g (Fin.snoc (U m p) z)) =
          ∫⁻ p, g (Fin.snoc (U m p) z) ∂((volume.restrict (S m)).withDensity (w m)) :=
        (lintegral_withDensity_eq_lintegral_mul₀ (hw_meas m).aemeasurable hgU_m.aemeasurable).symm
      rw [h_wd, ← lintegral_map hg_snoc (hU_meas m), ih]
    have h_last :
        (∫⁻ z in Ioi (0 : ℝ), ∫⁻ y in posOrthant (m + 1), g (Fin.snoc y z)) =
          ∫⁻ x in posOrthant (m + 2), g x := by
      let e_last : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (m + 1))
      have he_last_mp : MeasurePreserving e_last.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (m + 1))).symm
      have h_el (z : ℝ) (y : Fin (m + 1) → ℝ) : e_last.symm (z, y) = Fin.snoc y z := by
        ext i
        simp [e_last]
      have h_pre : e_last.symm ⁻¹' posOrthant (m + 2) = Ioi 0 ×ˢ posOrthant (m + 1) := by
        ext ⟨z, y⟩
        rw [mem_preimage, h_el]
        simp only [mem_posOrthant, mem_prod, mem_Ioi]
        constructor
        · intro h
          exact ⟨by simpa using h (Fin.last (m + 1)), fun j ↦ by simpa using h j.castSucc⟩
        · rintro ⟨hz, hy⟩ i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using hz
          · simpa using hy j
      rw [← he_last_mp.setLIntegral_comp_preimage_emb e_last.symm.measurableEmbedding, h_pre,
        Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp_rw [h_el]
      have h_snoc_meas : Measurable (fun q : ℝ × (Fin (m + 1) → ℝ) ↦
          Fin.snoc (α := fun _ ↦ ℝ) q.2 q.1) := by
        refine Measurable.of_eval fun i ↦ ?_
        induction i using Fin.lastCases with
        | last => simp [measurable_fst]
        | cast j =>
          simpa only [Fin.snoc_castSucc, Function.comp_def] using
            (measurable_pi_apply j).comp measurable_snd
      exact (lintegral_prod (fun q : ℝ × (Fin (m + 1) → ℝ) ↦ g (Fin.snoc q.2 q.1))
        (hg.comp h_snoc_meas).aemeasurable).symm
    exact h_step_split.trans (h_2d.trans (h_apply_ih.trans h_last))

/-- Integrability equivalence under the recursive sectorization map `u`:
`f` is integrable on `posOrthant (m + 1)` if and only if
`(s, t) ↦ (s^m * sectorJacobian m t) • f (u m s t)` is integrable on `Set.Ioi 0 ×ˢ unitCube m`. -/
theorem integrableOn_sector_iff
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℂ) :
    IntegrableOn f (posOrthant (m + 1)) ↔
      IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦ (p.1 ^ m * sectorJacobian m p.2 : ℝ) • f (u m p.1 p.2))
        (Ioi 0 ×ˢ unitCube m) := by
  let U : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℝ := fun p ↦ u m p.1 p.2
  let w : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ p.1 ^ m * sectorJacobian m p.2
  let S : Set (ℝ × (Fin m → ℝ)) := Ioi 0 ×ˢ unitCube m
  let μ : Measure (ℝ × (Fin m → ℝ)) :=
    (volume.restrict S).withDensity (fun p ↦ ENNReal.ofReal (w p))
  have hU_meas : Measurable U := measurable_sectorMap hu0 hu_succ m
  have hw_meas : Measurable w :=
    (measurable_fst.pow_const m).mul ((measurable_sectorJacobian m).comp measurable_snd)
  have hw_nonneg : ∀ᵐ p ∂volume.restrict S, 0 ≤ w p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_unitCube m))] with p hp
    exact mul_nonneg (pow_nonneg hp.1.le m) (sectorJacobian_pos hp.2).le
  have h_map : Measure.map U μ = volume.restrict (posOrthant (m + 1)) :=
    map_sectorMap_withDensity hu0 hu_succ m
  let wNN : ℝ × (Fin m → ℝ) → ℝ≥0 := fun p ↦ Real.toNNReal (w p)
  have hwNN_meas : AEMeasurable wNN (volume.restrict S) := hw_meas.real_toNNReal.aemeasurable
  have h_w_eq : (fun p ↦ w p • f (U p)) =ᵐ[volume.restrict S]
      fun p ↦ (wNN p : ℝ) • f (U p) := by
    filter_upwards [hw_nonneg] with p hp
    simp [wNN, Real.coe_toNNReal _ hp]
  have h_with : Integrable (fun p ↦ w p • f (U p)) (volume.restrict S) ↔ Integrable (f ∘ U) μ := by
    rw [integrable_congr h_w_eq]
    exact (integrable_withDensity_iff_integrable_coe_smul₀ hwNN_meas).symm
  rw [IntegrableOn, IntegrableOn, h_with]
  constructor
  · intro hf
    rw [← h_map] at hf
    exact hf.comp_measurable hU_meas
  · intro hfU
    let V := sectorInv m
    have hV_meas : Measurable V := measurable_sectorInv m
    have h_map_V : Measure.map V (volume.restrict (posOrthant (m + 1))) = μ := by
      rw [← h_map, Measure.map_map hV_meas hU_meas]
      trans Measure.map id μ
      · refine Measure.map_congr ?_
        change ∀ᵐ p ∂μ, V (U p) = p
        dsimp only [μ]
        rw [ae_withDensity_iff (f := fun p ↦ ENNReal.ofReal (w p))
          (ENNReal.continuous_ofReal.measurable.comp hw_meas)]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_unitCube m))]
          with p hp _
        exact (sectorInv_left_inv hu0 hu_succ m hp).2
      · exact Measure.map_id
    have hfUV : Integrable (fun x ↦ f (U (V x))) (volume.restrict (posOrthant (m + 1))) := by
      have hfU' : Integrable (f ∘ U) (Measure.map V (volume.restrict (posOrthant (m + 1)))) := by
        rwa [h_map_V]
      exact hfU'.comp_measurable hV_meas
    refine hfUV.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant (m + 1))] with x hx
    exact congrArg f (sectorInv_right_inv hu0 hu_succ m hx).2

/-- Sectorization change-of-variables formula on `(0, ∞)^{m + 1}`:
`∫ x in posOrthant (m + 1), f x =`
`∫ s in Ioi 0, ∫ t in unitCube m, (s^m * sectorJacobian m t) • f (u m s t)`. -/
theorem integral_Ioi_pi_eq_sector
    {u : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hu0 : ∀ (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1), u 0 s t i = s)
    (hu_succ : ∀ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ),
      u (m + 1) s t = Fin.snoc (u m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)))
    {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℂ} (hf : IntegrableOn f (posOrthant (m + 1))) :
    ∫ x in posOrthant (m + 1), f x =
      ∫ s in Ioi (0 : ℝ), ∫ t in unitCube m,
        (s ^ m * sectorJacobian m t : ℝ) • f (u m s t) := by
  let U : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℝ := fun p ↦ u m p.1 p.2
  let w : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ p.1 ^ m * sectorJacobian m p.2
  let S : Set (ℝ × (Fin m → ℝ)) := Ioi 0 ×ˢ unitCube m
  let μ : Measure (ℝ × (Fin m → ℝ)) :=
    (volume.restrict S).withDensity (fun p ↦ ENNReal.ofReal (w p))
  have hU_meas : Measurable U := measurable_sectorMap hu0 hu_succ m
  have hw_meas : Measurable w :=
    (measurable_fst.pow_const m).mul ((measurable_sectorJacobian m).comp measurable_snd)
  have hw_nonneg : ∀ᵐ p ∂volume.restrict S, 0 ≤ w p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_unitCube m))] with p hp
    exact mul_nonneg (pow_nonneg hp.1.le m) (sectorJacobian_pos hp.2).le
  have h_map : Measure.map U μ = volume.restrict (posOrthant (m + 1)) :=
    map_sectorMap_withDensity hu0 hu_succ m
  have hf_map : AEStronglyMeasurable f (Measure.map U μ) := by
    rw [h_map]
    exact hf.aestronglyMeasurable
  let wNN : ℝ × (Fin m → ℝ) → ℝ≥0 := fun p ↦ Real.toNNReal (w p)
  have hwNN_meas : AEMeasurable wNN (volume.restrict S) := hw_meas.real_toNNReal.aemeasurable
  have h_w_eq : (fun p ↦ wNN p • f (U p)) =ᵐ[volume.restrict S]
      fun p ↦ w p • f (U p) := by
    filter_upwards [hw_nonneg] with p hp
    simp [wNN, NNReal.smul_def, Real.coe_toNNReal _ hp]
  rw [← h_map, integral_map hU_meas.aemeasurable hf_map]
  change (∫ x, f (U x) ∂((volume.restrict S).withDensity (fun p ↦ (wNN p : ℝ≥0∞)))) = _
  rw [integral_withDensity_eq_integral_smul₀ hwNN_meas, integral_congr_ae h_w_eq]
  have h_int_S : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ w p • f (U p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (unitCube m))) := by
    rw [Measure.prod_restrict]
    exact (integrableOn_sector_iff hu0 hu_succ m f).mp hf
  dsimp only [S]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ h_int_S

end Papers.arxiv_2105_14425

end
