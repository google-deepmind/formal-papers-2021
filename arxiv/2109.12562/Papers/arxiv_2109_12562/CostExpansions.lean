module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.CostAlgebra

/-!
# Valid AoI Reception Histories and Deterministic Plant/Estimate Expansions

Formalizes valid reception histories (`ValidCovHistory`, `ValidPreHistory`), pre-decision AoI
transition soundness (`validPreHistory_preExtStateStep`), the delayed state-shift relation
(`shiftPreState_eq`), and exact deterministic expansions of $\mathbf{x}_k$ and $\hat{\mathbf{x}}_k$
(`arXiv:2109.12562v5`, Section IV-B) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.12562».HistoryTimestamps`,
  `Papers.«arxiv-2109.12562».ValidCovHistory`, `Papers.«arxiv-2109.12562».ValidPreHistory`.
- `Papers.«arxiv-2109.12562».validPreHistory_preExtStateStep`,
  `Papers.«arxiv-2109.12562».shiftPreState_eq`.
- `Papers.«arxiv-2109.12562».paperG`, `Papers.«arxiv-2109.12562».paperR`,
  `Papers.«arxiv-2109.12562».G_additivity`, `Papers.«arxiv-2109.12562».x_expansion_pre`,
  `Papers.«arxiv-2109.12562».R_simplification`.
- `Papers.«arxiv-2109.12562».plantState_eq_decomp`,
  `Papers.«arxiv-2109.12562».remoteEstimate_eq_decomp`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Sections IV-A–IV-B (lines 536–573): `ValidPreHistory`, `x_expansion_pre`,
    `ValidCovHistory.deltaIdx_eq_sub`.
  - Self-contained deterministic expansions underlying Propositions 1 and 2 (Section IV-B,
    detailed proofs deferred to [28] in `Manuscript.tex:621`): `paperG`, `G_additivity`,
    `R_simplification`, `plantState_eq_decomp`, `shiftPreState_eq`, `remoteEstimate_eq_decomp`.
-/

public section

open Filter Matrix
open scoped BigOperators

namespace Papers.arxiv_2109_12562

/-! ### Reception timestamp histories and AoI invariants -/

/-- Totalized natural-number lookup into a finite sequence `f : Fin m → ℕ`. -/
def tsAt {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ := if hi : i < m then f ⟨i, hi⟩ else 0

lemma tsAt_def {m : ℕ} (f : Fin m → ℕ) (i : ℕ) :
    tsAt f i = if hi : i < m then f ⟨i, hi⟩ else 0 := by unfold tsAt; rfl

@[simp, grind =] lemma tsAt_of_lt {m : ℕ} (f : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    tsAt f i = f ⟨i, hi⟩ := by unfold tsAt; exact dite_eq_left hi

lemma tsAt_coe {m : ℕ} (f : Fin m → ℕ) (j : Fin m) :
    tsAt f j = f j := by rw [tsAt_of_lt f j.isLt, Fin.eta]

/-- Timestamp consistency predicate for `m + 2` controller-to-actuator receptions `t` and
`m + 1` sensor-to-controller receptions `s` prior to slot `k`. -/
structure HistoryTimestamps (m : ℕ) (β γ : ℕ → Bool) (k : ℕ)
    (t : Fin (m + 2) → ℕ) (s : Fin (m + 1) → ℕ) (tau eta : Fin (m + 1) → ℕ) : Prop where
  /-- Current reference slot $t^0 = k$. -/
  ht0 : t 0 = k
  /-- Strict ordering $t^{j+1} < t^j$ of downlink reception slots. -/
  ht_strict : ∀ j : Fin (m + 1), t j.succ < t j.castSucc
  /-- Sensor reception $s^j$ precedes downlink reception $t^j$. -/
  hs_lt : ∀ j : Fin (m + 1), s j < t j.castSucc
  /-- Successful uplink reception at $s^j$. -/
  hβ_true : ∀ j : Fin (m + 1), β (s j) = true
  /-- No uplink success strictly between $s^j$ and $t^j$. -/
  hβ_none : ∀ j : Fin (m + 1), ∀ r, s j < r → r < t j.castSucc → β r = false
  /-- Successful downlink reception at $t^{j+1}$. -/
  hγ_true : ∀ j : Fin (m + 1), γ (t j.succ) = true
  /-- No downlink success strictly between $t^{j+1}$ and $t^j$. -/
  hγ_none : ∀ j : Fin (m + 1), ∀ r, t j.succ < r → r < t j.castSucc → γ r = false
  /-- Sensor AoI $\tau^j = t^j - s^j$. -/
  htau : ∀ j : Fin (m + 1), tau j = t j.castSucc - s j
  /-- Actuator AoI $\eta^j = t^j - t^{j+1}$. -/
  heta : ∀ j : Fin (m + 1), eta j = t j.castSucc - t j.succ

/-- Valid timestamp history justifying a covariance-state representation `st : AoiState v`. -/
def ValidCovHistory (v : ℕ) (β γ : ℕ → Bool) (k : ℕ)
    (t : Fin (v + 2) → ℕ) (s : Fin (v + 1) → ℕ) (st : AoiState v) : Prop :=
  HistoryTimestamps v β γ k t s st.tau st.eta

/-- Valid extended pre-decision timestamp history for `ext : ExtendedAoiState v`. -/
def ValidPreHistory (v : ℕ) (β γ : ℕ → Bool) (k : ℕ)
    (t : Fin (v + 3) → ℕ) (s : Fin (v + 2) → ℕ) (ext : ExtendedAoiState v) : Prop :=
  HistoryTimestamps (v + 1) β γ k t s ext.tau ext.eta

lemma validCovHistory_iff {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v} :
    ValidCovHistory v β γ k t s st ↔ HistoryTimestamps v β γ k t s st.tau st.eta := by
  unfold ValidCovHistory; rfl

lemma validPreHistory_iff {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v} :
    ValidPreHistory v β γ k t s ext ↔
      HistoryTimestamps (v + 1) β γ k t s ext.tau ext.eta := by
  unfold ValidPreHistory; rfl

lemma ValidCovHistory.toTimestamps {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) : HistoryTimestamps v β γ k t s st.tau st.eta :=
  validCovHistory_iff.mp h

lemma ValidCovHistory.ofTimestamps {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : HistoryTimestamps v β γ k t s st.tau st.eta) : ValidCovHistory v β γ k t s st :=
  validCovHistory_iff.mpr h

lemma ValidPreHistory.toTimestamps {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : ValidPreHistory v β γ k t s ext) :
    HistoryTimestamps (v + 1) β γ k t s ext.tau ext.eta :=
  validPreHistory_iff.mp h

lemma ValidPreHistory.ofTimestamps {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : HistoryTimestamps (v + 1) β γ k t s ext.tau ext.eta) :
    ValidPreHistory v β γ k t s ext :=
  validPreHistory_iff.mpr h

section TimestampLemmas

lemma HistoryTimestamps.t_strictMono_rev {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) : ∀ {a b : ℕ} (ha : a < b) (hb : b < m + 2),
      t ⟨b, hb⟩ < t ⟨a, ha.trans hb⟩ := by
  intro a b ha hb
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  subst hd
  induction d with
  | zero => exact h.ht_strict ⟨a, by omega⟩
  | succ d ih =>
    exact lt_trans (h.ht_strict ⟨a + 1 + d, by omega⟩) (ih (by omega) (by omega))

lemma HistoryTimestamps.t_anti {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) {a b : ℕ} (ha : a ≤ b) (hb : b < m + 2) :
    t ⟨b, hb⟩ ≤ t ⟨a, lt_of_le_of_lt ha hb⟩ := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact le_rfl
  · exact (h.t_strictMono_rev hlt hb).le

lemma HistoryTimestamps.s_step {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) (j : Fin m) :
    s j.succ ≤ s j.castSucc := by
  by_contra hlt
  push Not at hlt
  have h1 : s j.succ < t j.succ.castSucc := h.hs_lt j.succ
  have h2 : t j.succ.castSucc < t j.castSucc.castSucc := h.ht_strict j.castSucc
  have hf := h.hβ_none j.castSucc (s j.succ) hlt (lt_trans h1 h2)
  rw [h.hβ_true j.succ] at hf
  exact absurd hf (by decide)

lemma HistoryTimestamps.s_anti {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) {a b : ℕ} (ha : a ≤ b) (hb : b < m + 1) :
    s ⟨b, hb⟩ ≤ s ⟨a, lt_of_le_of_lt ha hb⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  subst hd
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hb' : a + d < m + 1 := by omega
    exact le_trans (h.s_step ⟨a + d, by omega⟩) (ih (by omega) hb')

lemma HistoryTimestamps.s_eq_of_lt_t {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) {j : Fin m}
    (hlt : s j.castSucc < t j.succ.castSucc) : s j.castSucc = s j.succ := by
  refine le_antisymm ?_ (h.s_step j)
  by_contra hlt'
  push Not at hlt'
  have hf := h.hβ_none j.succ (s j.castSucc) hlt' hlt
  rw [h.hβ_true j.castSucc] at hf
  exact absurd hf (by decide)

lemma HistoryTimestamps.tau_pos {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) (j : Fin (m + 1)) : 1 ≤ tau j := by
  have hs := h.hs_lt j
  rw [h.htau j]; omega

lemma HistoryTimestamps.eta_pos {m : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (m + 2) → ℕ} {s : Fin (m + 1) → ℕ} {tau eta : Fin (m + 1) → ℕ}
    (h : HistoryTimestamps m β γ k t s tau eta) (j : Fin (m + 1)) : 1 ≤ eta j := by
  have ht := h.ht_strict j
  rw [h.heta j]; omega

private lemma sensorAoi_eq_of_latest {τ₀ : ℕ} {β : ℕ → Bool} {s q : ℕ}
    (hsq : s < q) (hs : β s = true) (hnone : ∀ r, s < r → r < q → β r = false) :
    sensorAoi τ₀ β q = q - s := by
  obtain ⟨d, hd⟩ : ∃ d, q = s + d + 1 := ⟨q - s - 1, by omega⟩
  subst hd
  induction d with
  | zero => simp [hs]
  | succ d ih =>
    have hnone' : ∀ r, s < r → r < s + d + 1 → β r = false := fun r h1 h2 ↦
      hnone r h1 (by omega)
    have hlast : β (s + d + 1) = false := hnone (s + d + 1) (by omega) (by omega)
    rw [show s + (d + 1) + 1 = (s + d + 1) + 1 by omega, sensorAoi_succ, hlast]
    simp only [Bool.false_eq_true, ↓reduceIte, ih (by omega) hnone']
    omega

private lemma actuatorAoi_eq_of_latest {η₀ : ℕ} {γ : ℕ → Bool} {p q : ℕ}
    (hpq : p ≤ q) (hp : γ p = true) (hnone : ∀ r, p < r → r ≤ q → γ r = false) :
    actuatorAoi η₀ γ q = q - p + 1 := by
  obtain ⟨d, hd⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  subst hd
  induction d with
  | zero => rcases p with _ | p <;> simp [hp]
  | succ d ih =>
    have hnone' : ∀ r, p < r → r ≤ p + d → γ r = false := fun r h1 h2 ↦
      hnone r h1 (by omega)
    have hlast : γ (p + d + 1) = false := hnone (p + d + 1) (by omega) (by omega)
    rw [show p + (d + 1) = (p + d) + 1 by omega, actuatorAoi_succ]
    simp [hlast, ih (by omega) hnone']
    omega

lemma ValidCovHistory.to_truncate {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : ValidPreHistory v β γ k t s ext) :
    ValidCovHistory v β γ k (fun j ↦ t j.castSucc) (fun j ↦ s j.castSucc) ext.toAoiState where
  ht0 := h.ht0
  ht_strict j := h.ht_strict j.castSucc
  hs_lt j := h.hs_lt j.castSucc
  hβ_true j := h.hβ_true j.castSucc
  hβ_none j r h1 h2 := h.hβ_none j.castSucc r h1 h2
  hγ_true j := h.hγ_true j.castSucc
  hγ_none j r h1 h2 := h.hγ_none j.castSucc r h1 h2
  htau j := by rw [ExtendedAoiState.toAoiState_tau]; exact h.htau j.castSucc
  heta j := by
    rw [ExtendedAoiState.toAoiState_eta, show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
    exact h.heta j.castSucc

/-- Delayed AoI state-shift identity: shifting an extended pre-decision AoI state gives the
valid covariance state observed at the latest downlink reception `t 1 = k - ext.eta 0`. -/
lemma shiftPreState_eq {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : ValidPreHistory v β γ k t s ext) :
    ValidCovHistory v β γ (t 1) (fun j ↦ t j.succ) (fun j ↦ s j.succ)
      (shiftPreState ext) where
  ht0 := rfl
  ht_strict j := h.ht_strict j.succ
  hs_lt j := h.hs_lt j.succ
  hβ_true j := h.hβ_true j.succ
  hβ_none j r h1 h2 := h.hβ_none j.succ r h1 h2
  hγ_true j := h.hγ_true j.succ
  hγ_none j r h1 h2 := h.hγ_none j.succ r h1 h2
  htau j := by
    rw [shiftPreState_tau, show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
    exact h.htau j.succ
  heta j := by
    rw [shiftPreState_eta, show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
    exact h.heta j.succ

/-- Pre-decision transition soundness (`preExtStateStep` preserves `ValidPreHistory`). -/
theorem validPreHistory_preExtStateStep {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : ValidPreHistory v β γ k t s ext) :
    ∃ t' s', ValidPreHistory v β γ (k + 1) t' s' (preExtStateStep ext (β k) (γ k)) := by
  have ht0_k : t 0 = k := h.ht0
  by_cases hγ : γ k = true
  · let t' : Fin (v + 3) → ℕ := Fin.cases (k + 1) fun j ↦ t j.castSucc
    let s' : Fin (v + 2) → ℕ :=
      Fin.cases (if β k then k else s 0) fun j ↦ s j.castSucc
    have ht'0 : t' 0 = k + 1 := rfl
    have ht'1 : t' (Fin.succ 0) = k := by
      dsimp only [t']; rw [Fin.cases_succ]; exact h.ht0
    refine ⟨t', s', ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · change t' (Fin.succ 0) < t' (Fin.castSucc 0)
        rw [ht'1, Fin.castSucc_zero, ht'0]; exact Nat.lt_succ_self k
      · exact h.ht_strict j.castSucc
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', t', hβ]
        · have hs0 := h.hs_lt 0
          rw [Fin.castSucc_zero, ht0_k] at hs0
          simp only [s', t', hβ, Bool.false_eq_true, ↓reduceIte, Fin.cases_zero,
            Fin.castSucc_zero]
          omega
      · exact h.hs_lt j.castSucc
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', hβ]
        · simpa [s', hβ] using h.hβ_true 0
      · exact h.hβ_true j.castSucc
    · refine Fin.cases ?_ (fun j r h1 h2 ↦ ?_)
      · intro r h1 h2
        by_cases hβ : β k = true
        · simp only [s', t', hβ, ↓reduceIte, Fin.cases_zero, Fin.castSucc_zero] at h1 h2
          omega
        · simp only [s', t', hβ, Bool.false_eq_true, ↓reduceIte, Fin.cases_zero,
            Fin.castSucc_zero] at h1 h2
          have hrk : r ≤ k := by omega
          rcases eq_or_lt_of_le hrk with rfl | hrlt
          · exact Bool.eq_false_iff.mpr hβ
          · exact h.hβ_none 0 r h1 (ht0_k.symm ▸ hrlt)
      · exact h.hβ_none j.castSucc r h1 h2
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · exact ht'1.symm ▸ hγ
      · exact h.hγ_true j.castSucc
    · refine Fin.cases ?_ (fun j r h1 h2 ↦ ?_)
      · intro r h1 h2
        rw [ht'1] at h1
        rw [Fin.castSucc_zero, ht'0] at h2
        omega
      · exact h.hγ_none j.castSucc r h1 h2
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', t', hβ]
        · have hs0 := h.hs_lt 0
          have ht0 := h.htau 0
          rw [Fin.castSucc_zero, ht0_k] at hs0 ht0
          simp only [preExtStateStep_tau, preTauUpdate_zero, s', t', hβ, Bool.false_eq_true,
            ↓reduceIte, Fin.cases_zero, Fin.castSucc_zero, ht0]
          omega
      · simpa [preExtStateStep_tau, preTauUpdate_succ, hγ, s', t'] using h.htau j.castSucc
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · simp only [preExtStateStep_eta, preEtaUpdate_zero, hγ, ↓reduceIte, Fin.castSucc_zero,
          ht'0, ht'1]
        omega
      · simpa [preExtStateStep_eta, preEtaUpdate_succ, hγ, t'] using h.heta j.castSucc
  · let t' : Fin (v + 3) → ℕ := Fin.cases (k + 1) fun j ↦ t j.succ
    let s' : Fin (v + 2) → ℕ :=
      Fin.cases (if β k then k else s 0) fun j ↦ s j.succ
    have ht'0 : t' 0 = k + 1 := rfl
    have ht'1 : t' (Fin.succ 0) = t (Fin.succ 0) := by dsimp only [t']; rw [Fin.cases_succ]
    refine ⟨t', s', ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · have ht := h.ht_strict 0
        rw [Fin.castSucc_zero, ht0_k] at ht
        rw [Fin.castSucc_zero, ht'0, ht'1]; omega
      · exact h.ht_strict j.succ
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', t', hβ]
        · have hs0 := h.hs_lt 0
          rw [Fin.castSucc_zero, ht0_k] at hs0
          simp only [s', t', hβ, Bool.false_eq_true, ↓reduceIte, Fin.cases_zero,
            Fin.castSucc_zero]
          omega
      · exact h.hs_lt j.succ
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', hβ]
        · simpa [s', hβ] using h.hβ_true 0
      · exact h.hβ_true j.succ
    · refine Fin.cases ?_ (fun j r h1 h2 ↦ ?_)
      · intro r h1 h2
        by_cases hβ : β k = true
        · simp only [s', t', hβ, ↓reduceIte, Fin.cases_zero, Fin.castSucc_zero] at h1 h2
          omega
        · simp only [s', t', hβ, Bool.false_eq_true, ↓reduceIte, Fin.cases_zero,
            Fin.castSucc_zero] at h1 h2
          have hrk : r ≤ k := by omega
          rcases eq_or_lt_of_le hrk with rfl | hrlt
          · exact Bool.eq_false_iff.mpr hβ
          · exact h.hβ_none 0 r h1 (ht0_k.symm ▸ hrlt)
      · exact h.hβ_none j.succ r h1 h2
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · exact ht'1.symm ▸ h.hγ_true 0
      · exact h.hγ_true j.succ
    · refine Fin.cases ?_ (fun j r h1 h2 ↦ ?_)
      · intro r h1 h2
        rw [ht'1] at h1
        rw [Fin.castSucc_zero, ht'0] at h2
        have ht1k : t (Fin.succ 0) < k := by simpa [ht0_k] using h.ht_strict 0
        have hrk : r ≤ k := by omega
        rcases eq_or_lt_of_le hrk with rfl | hrlt
        · exact Bool.eq_false_iff.mpr hγ
        · exact h.hγ_none 0 r h1 (ht0_k.symm ▸ hrlt)
      · exact h.hγ_none j.succ r h1 h2
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · by_cases hβ : β k = true
        · simp [s', t', hβ]
        · have hs0 := h.hs_lt 0
          have ht0 := h.htau 0
          rw [Fin.castSucc_zero, ht0_k] at hs0 ht0
          simp only [preExtStateStep_tau, preTauUpdate_zero, s', t', hβ, Bool.false_eq_true,
            ↓reduceIte, Fin.cases_zero, Fin.castSucc_zero, ht0]
          omega
      · simpa [preExtStateStep_tau, preTauUpdate_succ, hγ, s', t'] using h.htau j.succ
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · have ht := h.ht_strict 0
        have he0 := h.heta 0
        rw [Fin.castSucc_zero, ht0_k] at ht he0
        simp only [preExtStateStep_eta, preEtaUpdate_zero, hγ, Bool.false_eq_true, ↓reduceIte,
          Fin.castSucc_zero, ht'0, ht'1, he0]
        omega
      · simpa [preExtStateStep_eta, preEtaUpdate_succ, hγ, t'] using h.heta j.succ

lemma ValidCovHistory.etaSum_eq_sub {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v + 1) :
    etaSum st i j = tsAt t i - tsAt t j := by
  rw [etaSum_def]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : i + d < v + 1 := by omega
    have hcast : (⟨i + d, hd⟩ : Fin (v + 1)).castSucc = ⟨i + d, by omega⟩ := rfl
    have hsucc : (⟨i + d, hd⟩ : Fin (v + 1)).succ = ⟨i + d + 1, by omega⟩ := rfl
    rw [show i + (d + 1) = (i + d) + 1 from (Nat.add_assoc i d 1).symm,
      Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega),
      st.etaAt_of_lt (by omega), h.heta ⟨i + d, hd⟩, hcast, hsucc,
      tsAt_of_lt t (show i < v + 2 by omega),
      tsAt_of_lt t (show i + d < v + 2 by omega),
      tsAt_of_lt t (show i + d + 1 < v + 2 by omega)]
    have h1 : t ⟨i + d + 1, by omega⟩ ≤ t ⟨i + d, by omega⟩ := by
      rw [← hsucc, ← hcast]; exact (h.ht_strict ⟨i + d, hd⟩).le
    have h2 : t ⟨i + d, by omega⟩ ≤ t ⟨i, by omega⟩ := h.t_anti (by omega) (by omega)
    omega

lemma ValidCovHistory.deltaIdx_eq_sub {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v) :
    deltaIdx st i j = tsAt s i - tsAt s j := by
  rw [deltaIdx_def, h.etaSum_eq_sub hij (by omega), st.tauAt_of_lt (by omega),
    st.tauAt_of_lt (by omega), h.htau ⟨j, by omega⟩, h.htau ⟨i, by omega⟩,
    tsAt_of_lt t (by omega), tsAt_of_lt t (by omega), tsAt_of_lt s (by omega),
    tsAt_of_lt s (by omega)]
  have hsi : s ⟨i, by omega⟩ < t ⟨i, by omega⟩ := h.hs_lt ⟨i, by omega⟩
  have hsj : s ⟨j, by omega⟩ < t ⟨j, by omega⟩ := h.hs_lt ⟨j, by omega⟩
  have hti : t ⟨j, by omega⟩ ≤ t ⟨i, by omega⟩ := h.t_anti hij (by omega)
  have hsji : s ⟨j, by omega⟩ ≤ s ⟨i, by omega⟩ := h.s_anti hij (by omega)
  change (t ⟨i, by omega⟩ - t ⟨j, by omega⟩) + (t ⟨j, by omega⟩ - s ⟨j, by omega⟩) -
    (t ⟨i, by omega⟩ - s ⟨i, by omega⟩) = _
  omega

lemma ValidCovHistory.etaSum_ge {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) : v ≤ etaSum st 0 v := by
  rw [etaSum_def]
  have hle : ∑ _m ∈ Finset.Ico 0 v, 1 ≤ ∑ m ∈ Finset.Ico 0 v, st.etaAt m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm' : m < v := (Finset.mem_Ico.mp hm).2
    rw [st.etaAt_of_lt (by omega)]
    exact h.eta_pos ⟨m, by omega⟩
  simpa using hle

lemma ValidCovHistory.sensorAoi_at_t {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) (τ₀ : ℕ) (j : Fin (v + 1)) :
    sensorAoi τ₀ β (t j.castSucc) = st.tau j := by
  rw [sensorAoi_eq_of_latest (h.hs_lt j) (h.hβ_true j) (h.hβ_none j), h.htau j]

lemma ValidCovHistory.actuatorAoi_between {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 2) → ℕ} {s : Fin (v + 1) → ℕ} {st : AoiState v}
    (h : ValidCovHistory v β γ k t s st) (η₀ : ℕ) (j : Fin (v + 1)) {d : ℕ}
    (hd : d < st.eta j) :
    actuatorAoi η₀ γ (t j.succ + d) = d + 1 ∧ ∃ r ≤ t j.succ + d, γ r = true := by
  have hdj : t j.succ + d < t j.castSucc := by
    have := h.ht_strict j; rw [h.heta j] at hd; omega
  have hact : actuatorAoi η₀ γ (t j.succ + d) = t j.succ + d - t j.succ + 1 :=
    actuatorAoi_eq_of_latest (p := t j.succ) (Nat.le_add_right _ _) (h.hγ_true j)
      fun r h1 h2 ↦ h.hγ_none j r h1 (lt_of_le_of_lt h2 hdj)
  refine ⟨by rw [hact]; omega, t j.succ, Nat.le_add_right _ _, h.hγ_true j⟩

lemma ValidPreHistory.actuatorAoi_at_k {v : ℕ} {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (v + 3) → ℕ} {s : Fin (v + 2) → ℕ} {ext : ExtendedAoiState v}
    (h : ValidPreHistory v β γ k t s ext) (η₀ : ℕ) :
    (γ k = true → actuatorAoi η₀ γ k = 1 ∧ k + 1 - actuatorAoi η₀ γ k = k) ∧
    (γ k = false → actuatorAoi η₀ γ k = ext.eta 0 + 1 ∧
      k + 1 - actuatorAoi η₀ γ k = t 1) ∧
    (∃ r ≤ k, γ r = true) := by
  have h1k : t 1 < k := by simpa [h.ht0] using h.ht_strict 0
  have he0 : ext.eta 0 = k - t 1 := by simpa [h.ht0] using h.heta 0
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_, t 1, h1k.le, h.hγ_true 0⟩
  · have hact : actuatorAoi η₀ γ k = 1 := by rcases k with _ | k <;> simp [hγ]
    exact ⟨hact, by omega⟩
  · have hact : actuatorAoi η₀ γ k = k - t 1 + 1 := by
      refine actuatorAoi_eq_of_latest h1k.le (h.hγ_true 0) fun r hr1 hr2 ↦ ?_
      rcases eq_or_lt_of_le hr2 with rfl | hrlt
      · exact hγ
      · exact h.hγ_none 0 r hr1 (h.ht0.symm ▸ hrlt)
    rw [he0]
    exact ⟨hact, by omega⟩

end TimestampLemmas

/-! ### Closed-loop backward iteration and $G$ simplifications -/

section DeterministicExpansions

private lemma plantState_add_openLoop (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool)
    (t d : ℕ) (hu : ∀ r < d, u (t + r) = (P.Ktilde * P.phi ^ r) *ᵥ
      (plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t)) :
    plantState P x₀ u w (t + d) = (P.phi ^ d) *ᵥ plantState P x₀ u w t +
      (P.A ^ d - P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t +
      ∑ i ∈ Finset.Ico t (t + d), (P.A ^ (t + d - 1 - i)) *ᵥ w i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hu' := ih fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)
    have hud := hu d (Nat.lt_succ_self d)
    rw [show t + (d + 1) = (t + d) + 1 by omega, plantState_succ, hu', hud]
    have hstep1 : P.A *ᵥ ((P.phi ^ d) *ᵥ plantState P x₀ u w t +
        (P.A ^ d - P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t) +
        P.B *ᵥ ((P.Ktilde * P.phi ^ d) *ᵥ
          (plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t)) =
        (P.phi ^ (d + 1)) *ᵥ plantState P x₀ u w t +
          (P.A ^ (d + 1) - P.phi ^ (d + 1)) *ᵥ
            remoteError P x₀ xs₀ xhat₀ u w v β t := by
      have hphi : P.phi ^ (d + 1) = P.A * P.phi ^ d + P.B * (P.Ktilde * P.phi ^ d) := by
        rw [pow_succ', LinearPlant.phi_def, Matrix.add_mul, Matrix.mul_assoc]
      rw [hphi, pow_succ' P.A d]
      simp only [mulVec_add, mulVec_sub, mulVec_mulVec, add_mulVec, sub_mulVec]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hstep2 : P.A *ᵥ (∑ i ∈ Finset.Ico t (t + d), (P.A ^ (t + d - 1 - i)) *ᵥ w i) +
        w (t + d) =
        ∑ i ∈ Finset.Ico t (t + d + 1), (P.A ^ (t + d + 1 - 1 - i)) *ᵥ w i := by
      rw [Finset.sum_Ico_succ_top (by omega), Matrix.mulVec_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : i < t + d := (Finset.mem_Ico.mp hi).2
      rw [mulVec_mulVec, ← pow_succ', show t + d - 1 - i + 1 = t + d - i by omega]
    calc P.A *ᵥ ((P.phi ^ d) *ᵥ plantState P x₀ u w t +
          (P.A ^ d - P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t +
          ∑ i ∈ Finset.Ico t (t + d), (P.A ^ (t + d - 1 - i)) *ᵥ w i) +
          P.B *ᵥ ((P.Ktilde * P.phi ^ d) *ᵥ
            (plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t)) + w (t + d)
        = (P.A *ᵥ ((P.phi ^ d) *ᵥ plantState P x₀ u w t +
            (P.A ^ d - P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t) +
            P.B *ᵥ ((P.Ktilde * P.phi ^ d) *ᵥ
              (plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t))) +
          (P.A *ᵥ (∑ i ∈ Finset.Ico t (t + d), (P.A ^ (t + d - 1 - i)) *ᵥ w i) +
            w (t + d)) := by
          rw [mulVec_add]; ext i; simp only [Pi.add_apply]; ring
      _ = _ := by rw [hstep1, hstep2]

/-- Auxiliary disturbance sum $G$, shifted by $+1$ in its first index
so `m = 0` corresponds to `G(-1, \cdot)` and `m = j - 1` to `G(j - 2, \cdot)`. -/
def paperG (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (w : ℕ → Fin P.n → ℝ) (m δ₁ δ₂ : ℕ) : Fin P.n → ℝ :=
  (P.phi ^ etaSum st 0 m) *ᵥ
    ∑ i ∈ Finset.Ico δ₁ δ₂, (P.A ^ (tsAt t m - 1 - i)) *ᵥ w i

lemma paperG_def (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (w : ℕ → Fin P.n → ℝ) (m δ₁ δ₂ : ℕ) : paperG P st t w m δ₁ δ₂ =
    (P.phi ^ etaSum st 0 m) *ᵥ
      ∑ i ∈ Finset.Ico δ₁ δ₂, (P.A ^ (tsAt t m - 1 - i)) *ᵥ w i := by rfl

@[simp, grind =]
lemma paperG_self (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (w : ℕ → Fin P.n → ℝ) (m δ : ℕ) : paperG P st t w m δ δ = 0 := by
  rw [paperG_def P st, Finset.Ico_self, Finset.sum_empty, mulVec_zero]

/-- Additivity of `paperG` over contiguous time intervals. -/
theorem G_additivity (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (w : ℕ → Fin P.n → ℝ) (m : ℕ) {δ₁ δ₂ δ₃ : ℕ} (h12 : δ₁ ≤ δ₂) (h23 : δ₂ ≤ δ₃) :
    paperG P st t w m δ₁ δ₂ + paperG P st t w m δ₂ δ₃ = paperG P st t w m δ₁ δ₃ := by
  rw [paperG_def P st, paperG_def P st, paperG_def P st, ← mulVec_add,
    Finset.sum_Ico_consecutive _ h12 h23]

/-- Auxiliary disturbance remainder $\mathbf{R}$ from Appendix B (line 1113). -/
def paperR (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (s : Fin (P.v + 1) → ℕ) (w : ℕ → Fin P.n → ℝ) : Fin P.n → ℝ :=
  ∑ j ∈ Finset.Icc 1 P.v, (paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1)) +
    paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
    paperG P st t w j (tsAt s j) (tsAt t j))

lemma paperR_def (P : LinearPlant) (st : AoiState P.v) (t : Fin (P.v + 2) → ℕ)
    (s : Fin (P.v + 1) → ℕ) (w : ℕ → Fin P.n → ℝ) :
    paperR P st t s w = ∑ j ∈ Finset.Icc 1 P.v,
      (paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1)) +
        paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
        paperG P st t w j (tsAt s j) (tsAt t j)) := by rfl

/-- First backward expansion of $\mathbf{x}_k$ into $\mathbf{w}' + \mathbf{e}'$
(Section IV-B, `Manuscript.tex:541–551`). -/
theorem x_expansion_pre (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ)
    (v : ℕ → Fin P.p → ℝ) (β γ : ℕ → Bool) (xhat : ℕ → Fin P.n → ℝ)
    (hxhat : ∀ m, xhat m = remoteEstimate P x₀ xs₀ xhat₀ u w v β m)
    (hu : ∀ m, u m = appliedControl P buf₀ xhat γ m)
    {k : ℕ} {t : Fin (P.v + 2) → ℕ} {s : Fin (P.v + 1) → ℕ}
    {st : AoiState P.v} (h : ValidCovHistory P.v β γ k t s st) :
    plantState P x₀ u w k =
      (∑ j ∈ Finset.Icc 1 P.v, paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1))) +
      (∑ j ∈ Finset.Icc 1 P.v, (P.phi ^ etaSum st 0 (j - 1)) *ᵥ
        ((P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *ᵥ
          remoteError P x₀ xs₀ xhat₀ u w v β (tsAt t j))) := by
  have hseg : ∀ (j : Fin (P.v + 1)),
      plantState P x₀ u w (t j.castSucc) = (P.phi ^ st.eta j) *ᵥ plantState P x₀ u w (t j.succ) +
        (P.A ^ st.eta j - P.phi ^ st.eta j) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β (t j.succ) +
        ∑ i ∈ Finset.Ico (t j.succ) (t j.castSucc), (P.A ^ (t j.castSucc - 1 - i)) *ᵥ w i := by
    intro j
    have htj : t j.succ + st.eta j = t j.castSucc := by
      have := h.ht_strict j; rw [h.heta j]; omega
    have hu_seg : ∀ r < st.eta j, u (t j.succ + r) = (P.Ktilde * P.phi ^ r) *ᵥ
        (plantState P x₀ u w (t j.succ) - remoteError P x₀ xs₀ xhat₀ u w v β (t j.succ)) := by
      intro r hr
      obtain ⟨hact, hrec⟩ := h.actuatorAoi_between 1 j hr
      rw [hu, appliedControl_eq P buf₀ xhat 1 γ hrec, hact, Nat.add_sub_cancel,
        hxhat, remoteError_def]
      simp [sub_sub_cancel]
    have hex := plantState_add_openLoop P x₀ xs₀ xhat₀ u w v β (t j.succ) (st.eta j) hu_seg
    rwa [htj] at hex
  have hind : ∀ n (hn : n ≤ P.v), plantState P x₀ u w k =
      (P.phi ^ etaSum st 0 n) *ᵥ plantState P x₀ u w (t ⟨n, by omega⟩) +
      (∑ j ∈ Finset.Icc 1 n, paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1))) +
      (∑ j ∈ Finset.Icc 1 n, (P.phi ^ etaSum st 0 (j - 1)) *ᵥ
        ((P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *ᵥ
          remoteError P x₀ xs₀ xhat₀ u w v β (tsAt t j))) := by
    intro n hn
    induction n with
    | zero => simp [h.ht0]
    | succ n ih =>
      have ihn := ih (Nat.le_of_succ_le hn)
      have hSn := hseg ⟨n, by omega⟩
      have hG : paperG P st t w n (tsAt t (n + 1)) (tsAt t n) =
          (P.phi ^ etaSum st 0 n) *ᵥ ∑ i ∈ Finset.Ico (t ⟨n + 1, by omega⟩) (t ⟨n, by omega⟩),
            (P.A ^ (t ⟨n, by omega⟩ - 1 - i)) *ᵥ w i := by
        rw [paperG_def, tsAt_of_lt t (by omega), tsAt_of_lt t (by omega)]
      have heta_sum : etaSum st 0 (n + 1) = etaSum st 0 n + st.eta ⟨n, by omega⟩ := by
        rw [etaSum_def, Finset.sum_Ico_succ_top (by omega), ← etaSum_def,
          st.etaAt_of_lt (by omega)]
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Nat.add_sub_cancel, hG, ihn, tsAt_of_lt t (show n + 1 < P.v + 2 by omega)]
      have hcast : (⟨n, by omega⟩ : Fin (P.v + 1)).castSucc =
          (⟨n, by omega⟩ : Fin (P.v + 2)) := rfl
      have hsucc : (⟨n, by omega⟩ : Fin (P.v + 1)).succ =
          (⟨n + 1, by omega⟩ : Fin (P.v + 2)) := rfl
      rw [← hcast, hSn, hsucc, mulVec_add, mulVec_add, mulVec_mulVec, ← pow_add, ← heta_sum,
        st.etaAt_of_lt (by omega)]
      abel
  have hmain := hind P.v le_rfl
  have hnil : P.phi ^ etaSum st 0 P.v = 0 := P.phi_pow_eq_zero_of_le h.etaSum_ge
  rw [hnil, zero_mulVec, zero_add] at hmain
  exact hmain

/-- Unified simplification of the disturbance remainder $\mathbf{R}$
covering both $t_k^j \le s_k^{j-1}$ and $s_k^{j-1} < t_k^j$ (when $s_k^{j-1} = s_k^j$). -/
theorem R_simplification (P : LinearPlant) {β γ : ℕ → Bool} {k : ℕ}
    {t : Fin (P.v + 2) → ℕ} {s : Fin (P.v + 1) → ℕ} {st : AoiState P.v}
    (h : ValidCovHistory P.v β γ k t s st) (w : ℕ → Fin P.n → ℝ) :
    paperR P st t s w = (∑ j ∈ Finset.Icc 1 P.v,
      paperG P st t w (j - 1) (tsAt s j) (tsAt s (j - 1))) +
      paperG P st t w 0 (tsAt s 0) (tsAt t 0) := by
  have hstep : ∀ j ∈ Finset.Icc 1 P.v,
      paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1)) +
      paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
      paperG P st t w j (tsAt s j) (tsAt t j) =
      paperG P st t w (j - 1) (tsAt s j) (tsAt s (j - 1)) +
      (paperG P st t w (j - 1) (tsAt s (j - 1)) (tsAt t (j - 1)) -
        paperG P st t w j (tsAt s j) (tsAt t j)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjv : j ≤ P.v := (Finset.mem_Icc.mp hj).2
    have hsj : tsAt s j ≤ tsAt t j := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt t (by omega)]
      exact (h.hs_lt ⟨j, by omega⟩).le
    have htj : tsAt t j ≤ tsAt t (j - 1) := by
      rw [tsAt_of_lt t (by omega), tsAt_of_lt t (by omega)]
      exact h.t_anti (by omega) (by omega)
    have hss : tsAt s j ≤ tsAt s (j - 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact h.s_anti (by omega) (by omega)
    have hst : tsAt s (j - 1) ≤ tsAt t (j - 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt t (by omega)]
      exact (h.hs_lt ⟨j - 1, by omega⟩).le
    have h1 := G_additivity P st t w (j - 1) hsj htj
    have h2 := G_additivity P st t w (j - 1) hss hst
    have hcomb : paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1)) +
        paperG P st t w (j - 1) (tsAt s j) (tsAt t j) =
        paperG P st t w (j - 1) (tsAt s j) (tsAt s (j - 1)) +
        paperG P st t w (j - 1) (tsAt s (j - 1)) (tsAt t (j - 1)) := by
      rw [add_comm (paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1))), h1, h2]
    rw [sub_eq_add_neg, hcomb, add_assoc, ← sub_eq_add_neg]
  rw [paperR_def, Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have htel : ∑ j ∈ Finset.Icc 1 P.v,
      (paperG P st t w (j - 1) (tsAt s (j - 1)) (tsAt t (j - 1)) -
        paperG P st t w j (tsAt s j) (tsAt t j)) =
      paperG P st t w 0 (tsAt s 0) (tsAt t 0) -
        paperG P st t w P.v (tsAt s P.v) (tsAt t P.v) := by
    have hind : ∀ n ≤ P.v, ∑ j ∈ Finset.Icc 1 n,
        (paperG P st t w (j - 1) (tsAt s (j - 1)) (tsAt t (j - 1)) -
          paperG P st t w j (tsAt s j) (tsAt t j)) =
        paperG P st t w 0 (tsAt s 0) (tsAt t 0) -
          paperG P st t w n (tsAt s n) (tsAt t n) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih (Nat.le_of_succ_le hn), Nat.add_sub_cancel]
        abel
    exact hind P.v le_rfl
  have hnil : paperG P st t w P.v (tsAt s P.v) (tsAt t P.v) = 0 := by
    rw [paperG_def, P.phi_pow_eq_zero_of_le h.etaSum_ge, zero_mulVec]
  rw [htel, hnil, sub_zero]

/-! ### Full sample-path decompositions for $\mathbf{x}_k$ and $\hat{\mathbf{x}}_k$ -/

private lemma sum_Icc_w_eq_Ico {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (w : ℕ → Fin q → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc 1 (b - a), M (m - 1) *ᵥ w (b - m) =
      ∑ i ∈ Finset.Ico a b, M (b - 1 - i) *ᵥ w i := by
  refine Finset.sum_bij (fun m _ ↦ b - m)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      exact ⟨b - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; congr 2; omega)

private lemma sum_Icc_v_eq_Ico {q r : ℕ} (M : ℕ → Matrix (Fin q) (Fin r) ℝ)
    (v : ℕ → Fin r → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc 1 (b - a), M (m - 1) *ᵥ v (b - m + 1) =
      ∑ i ∈ Finset.Ico (a + 1) (b + 1), M (b - i) *ᵥ v i := by
  refine Finset.sum_bij (fun m _ ↦ b - m + 1)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      exact ⟨b + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; congr 2; omega)

private lemma sum_Ico_split_seq {E : Type*} [AddCommMonoid E]
    (s : ℕ → ℕ) (hs : ∀ n, s (n + 1) ≤ s n) (f : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico (s b) (s a), f i =
      ∑ n ∈ Finset.Ico a b, ∑ i ∈ Finset.Ico (s (n + 1)) (s n), f i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hs1 : s (a + d + 1) ≤ s (a + d) := hs (a + d)
    have hle : ∀ m, s (a + m) ≤ s a := fun m ↦ Nat.rec le_rfl (fun j hj ↦ (hs (a + j)).trans hj) m
    have hs2 : s (a + d) ≤ s a := hle d
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ← ih (by omega), add_comm (∑ i ∈ Finset.Ico (s (a + d)) (s a), f i),
      Finset.sum_Ico_consecutive f hs1 hs2]

private lemma sum_Icc_Ico_swap {E : Type*} [AddCommMonoid E]
    (v : ℕ) (s : ℕ → ℕ) (hs : ∀ n, s (n + 1) ≤ s n) (F : ℕ → ℕ → E) :
    ∑ j ∈ Finset.Icc 1 v, ∑ i ∈ Finset.Ico (s v) (s j), F j i =
      ∑ n ∈ Finset.Ico 1 v, ∑ i ∈ Finset.Ico (s (n + 1)) (s n), ∑ j ∈ Finset.Icc 1 n, F j i := by
  induction v with
  | zero => simp
  | succ v ih =>
    rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, add_zero,
        Finset.sum_Ico_succ_top (by omega)]
      have hsplit : ∀ j ∈ Finset.Icc 1 v, ∑ i ∈ Finset.Ico (s (v + 1)) (s j), F j i =
          (∑ i ∈ Finset.Ico (s (v + 1)) (s v), F j i) +
            ∑ i ∈ Finset.Ico (s v) (s j), F j i := fun j hj ↦ by
        have hjv : j ≤ v := (Finset.mem_Icc.mp hj).2
        have hsv : s v ≤ s j := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjv
          subst hd
          clear ih hj hv hjv
          induction d with
          | zero => exact le_rfl
          | succ d ih' => exact le_trans (hs (j + d)) ih'
        exact (Finset.sum_Ico_consecutive (F j) (hs v) hsv).symm
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, add_comm,
        Finset.sum_comm (s := Finset.Icc 1 v)]

private lemma sum_Ico_eq_sum_range_rev {E : Type*} [AddCommMonoid E]
    {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℕ → E) :
    ∑ i ∈ Finset.Ico a b, g (b - 1 - i) i =
      ∑ r ∈ Finset.range (b - a), g r (b - 1 - r) := by
  refine Finset.sum_bij (fun i _ ↦ b - 1 - i)
    (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
    (fun r hr ↦ by
      simp only [Finset.mem_range] at hr
      exact ⟨b - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; rw [show b - 1 - (b - 1 - i) = i by omega])

private lemma sum_Ico_succ_eq_sum_range_rev {E : Type*} [AddCommMonoid E]
    {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℕ → E) :
    ∑ i ∈ Finset.Ico (a + 1) (b + 1), g (b - i) i =
      ∑ r ∈ Finset.range (b - a), g r (b - r) := by
  refine Finset.sum_bij (fun i _ ↦ b - i)
    (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
    (fun r hr ↦ by
      simp only [Finset.mem_range] at hr
      exact ⟨b - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; rw [show b - (b - i) = i by omega])

/-- Exact deterministic decomposition of $\mathbf{x}_k$ (Proposition 1)
in terms of $\mathbf{e}^s_{s_k^v}$ and block-indexed disturbances $\mathbf{w}, \mathbf{v}$. -/
theorem plantState_eq_decomp (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ)
    (v : ℕ → Fin P.p → ℝ) (β γ : ℕ → Bool) (xhat : ℕ → Fin P.n → ℝ)
    (hxhat : ∀ m, xhat m = remoteEstimate P x₀ xs₀ xhat₀ u w v β m)
    (hu : ∀ m, u m = appliedControl P buf₀ xhat γ m)
    {k : ℕ} {t : Fin (P.v + 2) → ℕ} {s : Fin (P.v + 1) → ℕ}
    {st : AoiState P.v} (h : ValidCovHistory P.v β γ k t s st) :
    plantState P x₀ u w k =
      matrixD P st *ᵥ sensorError P x₀ xs₀ u w v (tsAt s P.v) +
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkE P st n r *ᵥ w (tsAt s n - 1 - r)) +
      (∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r)) -
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkF P st n r *ᵥ v (tsAt s n - r)) := by
  have hv := P.hv
  have ht0_k : t ⟨0, by omega⟩ = k := h.ht0
  let es := sensorError P x₀ xs₀ u w v
  let sAt : ℕ → ℕ := fun j ↦ if hj : j < P.v + 1 then s ⟨j, hj⟩ else s ⟨P.v, by omega⟩
  have hsAt_anti : ∀ j, sAt (j + 1) ≤ sAt j := fun j ↦ by
    by_cases h1 : j + 1 < P.v + 1
    · simp only [sAt, h1, ↓reduceDIte, show j < P.v + 1 by omega]
      exact h.s_anti (by omega) (by omega)
    · by_cases h0 : j < P.v + 1
      · have hjv : j = P.v := by omega
        subst hjv; simp only [sAt, lt_irrefl, ↓reduceDIte, Nat.lt_succ_self, le_rfl]
      · simp only [sAt, h1, h0, ↓reduceDIte, le_rfl]
  have hsAt_eq : ∀ j (hj : j < P.v + 1), sAt j = tsAt s j := fun j hj ↦ by
    simp only [sAt, hj, dite_eq_left, tsAt_of_lt s hj]
  have he_exp : ∀ j ∈ Finset.Icc 1 P.v,
      remoteError P x₀ xs₀ xhat₀ u w v β (tsAt t j) =
      (P.A ^ st.tauAt j * P.errProp ^ deltaIdx st j P.v) *ᵥ es (tsAt s P.v) +
      (∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
        (P.A ^ st.tauAt j * (P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i) -
      (∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
        (P.A ^ st.tauAt j * (P.errProp ^ (sAt j - i) * P.steadyGain)) *ᵥ v i) +
      ∑ i ∈ Finset.Ico (tsAt s j) (tsAt t j), (P.A ^ (tsAt t j - 1 - i)) *ᵥ w i := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjv : j ≤ P.v := (Finset.mem_Icc.mp hj).2
    rw [tsAt_of_lt t (i := j) (by omega), tsAt_of_lt s (i := j) (by omega)]
    have hsaoi : sensorAoi 1 β (t ⟨j, by omega⟩) = st.tau ⟨j, by omega⟩ :=
      h.sensorAoi_at_t 1 ⟨j, by omega⟩
    have htauj : st.tau ⟨j, by omega⟩ = t ⟨j, by omega⟩ - s ⟨j, by omega⟩ :=
      h.htau ⟨j, by omega⟩
    have hsj_lt : s ⟨j, by omega⟩ < t ⟨j, by omega⟩ := h.hs_lt ⟨j, by omega⟩
    have hle_t : sensorAoi 1 β (t ⟨j, by omega⟩) ≤ t ⟨j, by omega⟩ := by rw [hsaoi, htauj]; omega
    have hrem := remoteError_eq P x₀ xs₀ xhat₀ u w v 1 β (by intro h0; omega) hle_t
    have hsub_t : t ⟨j, by omega⟩ - sensorAoi 1 β (t ⟨j, by omega⟩) = s ⟨j, by omega⟩ := by
      rw [hsaoi, htauj]; omega
    have hsens_eq : sensorAoi 1 β (t ⟨j, by omega⟩) = st.tauAt j := by
      rw [hsaoi, st.tauAt_of_lt (by omega)]
    rw [hsub_t, hsens_eq] at hrem
    have hss : s ⟨P.v, by omega⟩ ≤ s ⟨j, by omega⟩ := h.s_anti hjv (by omega)
    have hsub_s : s ⟨j, by omega⟩ - (s ⟨j, by omega⟩ - s ⟨P.v, by omega⟩) =
        s ⟨P.v, by omega⟩ := by omega
    have hsens := sensorError_sub P x₀ xs₀ u w v (k := s ⟨j, by omega⟩)
      (K := s ⟨j, by omega⟩ - s ⟨P.v, by omega⟩) (by omega)
    have hdel : deltaIdx st j P.v = s ⟨j, by omega⟩ - s ⟨P.v, by omega⟩ := by
      rw [h.deltaIdx_eq_sub hjv le_rfl, tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
    rw [hsub_s, ← hdel] at hsens
    have hw_s := sum_Icc_w_eq_Ico (fun r ↦ P.errProp ^ r * (1 - P.steadyGain * P.C)) w hss
    have hv_s := sum_Icc_v_eq_Ico (fun r ↦ P.errProp ^ r * P.steadyGain) v hss
    rw [← hdel] at hw_s hv_s
    have hes_arg : sensorError P x₀ xs₀ u w v (s ⟨P.v, by omega⟩) = es (tsAt s P.v) := by
      rw [tsAt_of_lt s (by omega)]
    have hsv_eq : s ⟨P.v, by omega⟩ = sAt P.v := by
      rw [hsAt_eq P.v (by omega), tsAt_of_lt s (by omega)]
    have hsj_eq : s ⟨j, by omega⟩ = sAt j := by
      rw [hsAt_eq j (by omega), tsAt_of_lt s (by omega)]
    rw [hsens, hw_s, hv_s, hes_arg, hsv_eq, hsj_eq, mulVec_sub, mulVec_add, mulVec_mulVec,
      Matrix.mulVec_sum, Matrix.mulVec_sum] at hrem
    have hw_t : ∑ m ∈ Finset.Icc 1 (st.tauAt j), (P.A ^ (m - 1)) *ᵥ w (t ⟨j, by omega⟩ - m) =
        ∑ i ∈ Finset.Ico (s ⟨j, by omega⟩) (t ⟨j, by omega⟩),
          (P.A ^ (t ⟨j, by omega⟩ - 1 - i)) *ᵥ w i := by
      have htau_eq : st.tauAt j = t ⟨j, by omega⟩ - s ⟨j, by omega⟩ := by
        rw [st.tauAt_of_lt (by omega), htauj]
      rw [htau_eq]
      exact sum_Icc_w_eq_Ico (fun r ↦ P.A ^ r) w hsj_lt.le
    rw [hrem, hw_t]
    congr 1; congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec]
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec]
  rw [x_expansion_pre P x₀ xs₀ xhat₀ buf₀ u w v β γ xhat hxhat hu h]
  have he_sum : ∑ j ∈ Finset.Icc 1 P.v, (P.phi ^ etaSum st 0 (j - 1)) *ᵥ
      ((P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *ᵥ
        remoteError P x₀ xs₀ xhat₀ u w v β (tsAt t j)) =
      matrixD P st *ᵥ es (tsAt s P.v) +
      (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
        (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
          P.A ^ st.tauAt j * P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) -
      (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
        (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
          P.A ^ st.tauAt j * P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) +
      ∑ j ∈ Finset.Icc 1 P.v,
        (paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
          paperG P st t w j (tsAt s j) (tsAt t j)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 P.v, (P.phi ^ etaSum st 0 (j - 1)) *ᵥ
        ((P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *ᵥ
          remoteError P x₀ xs₀ xhat₀ u w v β (tsAt t j)) =
        (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
          P.A ^ st.tauAt j * P.errProp ^ deltaIdx st j P.v) *ᵥ es (tsAt s P.v) +
        (∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) -
        (∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) +
        (paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
          paperG P st t w j (tsAt s j) (tsAt t j)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjv : j ≤ P.v := (Finset.mem_Icc.mp hj).2
      rw [he_exp j hj, mulVec_add, mulVec_sub, mulVec_add, mulVec_add, mulVec_sub, mulVec_add]
      have hG_diff : (P.phi ^ etaSum st 0 (j - 1)) *ᵥ
          ((P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *ᵥ
            ∑ i ∈ Finset.Ico (tsAt s j) (tsAt t j), (P.A ^ (tsAt t j - 1 - i)) *ᵥ w i) =
          paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
          paperG P st t w j (tsAt s j) (tsAt t j) := by
        rw [sub_mulVec, mulVec_sub, paperG_def, paperG_def]
        congr 1
        · congr 1; rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [tsAt_of_lt t (by omega)] at hi ⊢
          have hi2 : i < t ⟨j, by omega⟩ := (Finset.mem_Ico.mp hi).2
          have heta : st.etaAt (j - 1) = t ⟨j - 1, by omega⟩ - t ⟨j, by omega⟩ := by
            rw [st.etaAt_of_lt (by omega), h.heta ⟨j - 1, by omega⟩]
            have hidx : (⟨j - 1, by omega⟩ : Fin (P.v + 1)).succ = ⟨j, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx]; rfl
          have htj : t ⟨j, by omega⟩ ≤ t ⟨j - 1, by omega⟩ := h.t_anti (by omega) (by omega)
          rw [mulVec_mulVec, ← pow_add, heta, tsAt_of_lt t (by omega),
            show t ⟨j - 1, by omega⟩ - t ⟨j, by omega⟩ + (t ⟨j, by omega⟩ - 1 - i) =
              t ⟨j - 1, by omega⟩ - 1 - i by omega]
        · have heta_sum : etaSum st 0 j = etaSum st 0 (j - 1) + st.etaAt (j - 1) := by
            rw [etaSum_def, etaSum_def,
              show Finset.Ico 0 j = Finset.Ico 0 ((j - 1) + 1) from by congr 1; omega,
              Finset.sum_Ico_succ_top (by omega)]
          rw [mulVec_mulVec, ← pow_add, ← heta_sum]
      rw [hG_diff]
      simp only [mulVec_mulVec, Matrix.mulVec_sum, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    rw [matrixD_def, Matrix.sum_mulVec]
  rw [he_sum]
  have hcombineR :
      (∑ j ∈ Finset.Icc 1 P.v, paperG P st t w (j - 1) (tsAt t j) (tsAt t (j - 1))) +
      (matrixD P st *ᵥ es (tsAt s P.v) +
        (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) -
        (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) +
        ∑ j ∈ Finset.Icc 1 P.v, (paperG P st t w (j - 1) (tsAt s j) (tsAt t j) -
          paperG P st t w j (tsAt s j) (tsAt t j))) =
      matrixD P st *ᵥ es (tsAt s P.v) +
        (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) +
        paperR P st t s w -
        (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
          (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
            P.A ^ st.tauAt j * P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) := by
    rw [paperR_def]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib]
    abel
  rw [hcombineR, R_simplification P h w]
  have hGsplit : (∑ j ∈ Finset.Icc 1 P.v, paperG P st t w (j - 1) (tsAt s j) (tsAt s (j - 1))) +
      paperG P st t w 0 (tsAt s 0) (tsAt t 0) =
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.phi ^ etaSum st 0 n * P.A ^ (st.tauAt n + r)) *ᵥ w (tsAt s n - 1 - r)) +
      ∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r) := by
    rw [show Finset.Icc 1 P.v = insert 1 (Finset.Icc 2 P.v) from by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (show (1 : ℕ) ∉ Finset.Icc 2 P.v by simp)]
    have hG1 : paperG P st t w 0 (tsAt s 1) (tsAt s 0) +
        paperG P st t w 0 (tsAt s 0) (tsAt t 0) =
        ∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r) := by
      have hss0 : tsAt s 1 ≤ tsAt s 0 := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti (by omega) (by omega)
      have hst0 : tsAt s 0 ≤ tsAt t 0 := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt t (by omega)]; exact (h.hs_lt 0).le
      rw [G_additivity P st t w 0 hss0 hst0, paperG_def, etaSum_self, pow_zero, one_mulVec,
        tsAt_of_lt t (by omega), ht0_k]
      have hlen : k - tsAt s 1 = st.etaAt 0 + st.tauAt 1 := by
        have he0 : st.eta ⟨0, by omega⟩ = k - t ⟨1, by omega⟩ := by
          have := h.heta ⟨0, by omega⟩
          rwa [show (⟨0, by omega⟩ : Fin (P.v + 1)).castSucc = ⟨0, by omega⟩ from rfl,
            ht0_k, show (⟨0, by omega⟩ : Fin (P.v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
        have ht1 : st.tau ⟨1, by omega⟩ = t ⟨1, by omega⟩ - s ⟨1, by omega⟩ :=
          h.htau ⟨1, by omega⟩
        rw [st.etaAt_of_lt (by omega), st.tauAt_of_lt (by omega), he0, ht1, tsAt_of_lt s (by omega)]
        have h10 : t ⟨1, by omega⟩ < k := by
          have := h.ht_strict ⟨0, by omega⟩
          rwa [show (⟨0, by omega⟩ : Fin (P.v + 1)).castSucc = ⟨0, by omega⟩ from rfl,
            ht0_k, show (⟨0, by omega⟩ : Fin (P.v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
        have hs1 : s ⟨1, by omega⟩ < t ⟨1, by omega⟩ := h.hs_lt ⟨1, by omega⟩
        omega
      rw [← hlen]
      have hss_k : tsAt s 1 ≤ k := by rw [← ht0_k, ← tsAt_of_lt t (by omega)]; exact hss0.trans hst0
      exact sum_Ico_eq_sum_range_rev hss_k (fun r i ↦ P.A ^ r *ᵥ w i)
    have hGrest : ∑ j ∈ Finset.Icc 2 P.v, paperG P st t w (j - 1) (tsAt s j) (tsAt s (j - 1)) =
        ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.phi ^ etaSum st 0 n * P.A ^ (st.tauAt n + r)) *ᵥ w (tsAt s n - 1 - r) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun n hn ↦ by
          simp only [Finset.mem_Ico] at hn
          exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_Icc] at hj
      have hjv : j ≤ P.v := hj.2
      rw [paperG_def, Matrix.mulVec_sum, show j - 1 + 1 = j by omega,
        h.deltaIdx_eq_sub (by omega) hjv]
      have hsn : tsAt s j ≤ tsAt s (j - 1) := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
        exact h.s_anti (by omega) (by omega)
      have hcongr1 : ∑ i ∈ Finset.Ico (tsAt s j) (tsAt s (j - 1)),
          (P.phi ^ etaSum st 0 (j - 1)) *ᵥ ((P.A ^ (tsAt t (j - 1) - 1 - i)) *ᵥ w i) =
          ∑ i ∈ Finset.Ico (tsAt s j) (tsAt s (j - 1)),
            (P.phi ^ etaSum st 0 (j - 1) *
              P.A ^ (st.tauAt (j - 1) + (tsAt s (j - 1) - 1 - i))) *ᵥ w i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : i < tsAt s (j - 1) := (Finset.mem_Ico.mp hi).2
        rw [tsAt_of_lt s (by omega)] at hi2 ⊢
        rw [tsAt_of_lt t (by omega)]
        have hst : s ⟨j - 1, by omega⟩ < t ⟨j - 1, by omega⟩ := h.hs_lt ⟨j - 1, by omega⟩
        have htau : st.tauAt (j - 1) = t ⟨j - 1, by omega⟩ - s ⟨j - 1, by omega⟩ := by
          rw [st.tauAt_of_lt (by omega), h.htau ⟨j - 1, by omega⟩]; rfl
        rw [mulVec_mulVec, htau,
          show t ⟨j - 1, by omega⟩ - s ⟨j - 1, by omega⟩ + (s ⟨j - 1, by omega⟩ - 1 - i) =
            t ⟨j - 1, by omega⟩ - 1 - i by omega]
      rw [hcongr1]
      exact sum_Ico_eq_sum_range_rev hsn (fun r i ↦
        (P.phi ^ etaSum st 0 (j - 1) * P.A ^ (st.tauAt (j - 1) + r)) *ᵥ w i)
    simp only [Nat.sub_self]
    calc (paperG P st t w 0 (tsAt s 1) (tsAt s 0) + ∑ x ∈ Finset.Icc 2 P.v, _) +
          paperG P st t w 0 (tsAt s 0) (tsAt t 0)
        = (∑ x ∈ Finset.Icc 2 P.v, _) + (paperG P st t w 0 (tsAt s 1) (tsAt s 0) +
            paperG P st t w 0 (tsAt s 0) (tsAt t 0)) := by abel
      _ = _ := by rw [hG1, hGrest, add_comm]
  have hEsplit : (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v) (sAt j),
        (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
          P.A ^ st.tauAt j * P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) =
      ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
          (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
          P.errProp ^ (r + deltaIdx st j n) * (1 - P.steadyGain * P.C)) *ᵥ
            w (tsAt s n - 1 - r) := by
    rw [sum_Icc_Ico_swap P.v sAt hsAt_anti]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnv : n < P.v := (Finset.mem_Ico.mp hn).2
    rw [hsAt_eq (n + 1) (by omega), hsAt_eq n (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
    have hsn : tsAt s (n + 1) ≤ tsAt s n := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti (by omega) (by omega)
    have hin : ∀ i ∈ Finset.Ico (tsAt s (n + 1)) (tsAt s n),
        (∑ j ∈ Finset.Icc 1 n, (P.phi ^ etaSum st 0 (j - 1) *
          (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
          P.errProp ^ (sAt j - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i) =
        (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
          (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
          P.errProp ^ ((tsAt s n - 1 - i) + deltaIdx st j n) *
          (1 - P.steadyGain * P.C)) *ᵥ w i := fun i hi ↦ by
      have hi2 : i < tsAt s n := (Finset.mem_Ico.mp hi).2
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hsnj : tsAt s n ≤ tsAt s j := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti hjn (by omega)
      rw [hsAt_eq j (by omega), h.deltaIdx_eq_sub hjn (by omega),
        show tsAt s j - 1 - i = (tsAt s n - 1 - i) + (tsAt s j - tsAt s n) by omega]
    rw [Finset.sum_congr rfl hin]
    exact sum_Ico_eq_sum_range_rev hsn (fun r i ↦
      (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
        (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
        P.errProp ^ (r + deltaIdx st j n) * (1 - P.steadyGain * P.C)) *ᵥ w i)
  have hFsplit : (∑ j ∈ Finset.Icc 1 P.v, ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt j + 1),
        (P.phi ^ etaSum st 0 (j - 1) * (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) *
          P.A ^ st.tauAt j * P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) =
      ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkF P st n r *ᵥ v (tsAt s n - r) := by
    let s1 : ℕ → ℕ := fun n ↦ sAt n + 1
    have hs1 : ∀ n, s1 (n + 1) ≤ s1 n := fun n ↦ Nat.add_le_add_right (hsAt_anti n) 1
    rw [sum_Icc_Ico_swap P.v s1 hs1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnv : n < P.v := (Finset.mem_Ico.mp hn).2
    simp only [s1]
    rw [hsAt_eq (n + 1) (by omega), hsAt_eq n (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
    have hsn : tsAt s (n + 1) ≤ tsAt s n := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti (by omega) (by omega)
    have hin : ∀ i ∈ Finset.Ico (tsAt s (n + 1) + 1) (tsAt s n + 1),
        (∑ j ∈ Finset.Icc 1 n, (P.phi ^ etaSum st 0 (j - 1) *
          (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
          P.errProp ^ (sAt j - i) * P.steadyGain) *ᵥ v i) =
        checkF P st n (tsAt s n - i) *ᵥ v i := fun i hi ↦ by
      have hi2 : i ≤ tsAt s n := by have := (Finset.mem_Ico.mp hi).2; omega
      rw [checkF_def, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hsnj : tsAt s n ≤ tsAt s j := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti hjn (by omega)
      rw [hsAt_eq j (by omega), h.deltaIdx_eq_sub hjn (by omega),
        show tsAt s j - i = (tsAt s j - tsAt s n) + (tsAt s n - i) by omega]
    rw [Finset.sum_congr rfl hin]
    exact sum_Ico_succ_eq_sum_range_rev hsn (fun r i ↦ checkF P st n r *ᵥ v i)
  rw [hGsplit, hEsplit, hFsplit]
  have hcheckE_sum :
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
          (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
          P.errProp ^ (r + deltaIdx st j n) * (1 - P.steadyGain * P.C)) *ᵥ
            w (tsAt s n - 1 - r)) +
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.phi ^ etaSum st 0 n * P.A ^ (st.tauAt n + r)) *ᵥ w (tsAt s n - 1 - r)) =
      ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkE P st n r *ᵥ w (tsAt s n - 1 - r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [checkE_def, add_mulVec]
    abel
  calc matrixD P st *ᵥ es (tsAt s P.v) +
        (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
            (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
            P.errProp ^ (r + deltaIdx st j n) * (1 - P.steadyGain * P.C)) *ᵥ
              w (tsAt s n - 1 - r)) +
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.phi ^ etaSum st 0 n * P.A ^ (st.tauAt n + r)) *ᵥ w (tsAt s n - 1 - r)) +
          ∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r)) -
        (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          checkF P st n r *ᵥ v (tsAt s n - r))
      = matrixD P st *ᵥ es (tsAt s P.v) +
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum st 0 (j - 1) *
            (P.A ^ st.etaAt (j - 1) - P.phi ^ st.etaAt (j - 1)) * P.A ^ st.tauAt j *
            P.errProp ^ (r + deltaIdx st j n) * (1 - P.steadyGain * P.C)) *ᵥ
              w (tsAt s n - 1 - r)) +
        (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.phi ^ etaSum st 0 n * P.A ^ (st.tauAt n + r)) *ᵥ w (tsAt s n - 1 - r))) +
        (∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r)) -
        (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          checkF P st n r *ᵥ v (tsAt s n - r)) := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    _ = _ := by rw [hcheckE_sum]

/-- Exact repaired decomposition of the remote state estimate $\hat{\mathbf{x}}_k =
\mathbf{x}_k - \mathbf{e}_k$ (Proposition 2) in terms of `tildeD`, `repairedDotE`,
`repairedDotF`, and single-interval $(s_k^1, s_k^0]$ noise coefficients. -/
theorem remoteEstimate_eq_decomp (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ)
    (v : ℕ → Fin P.p → ℝ) (β γ : ℕ → Bool) (xhat : ℕ → Fin P.n → ℝ)
    (hxhat : ∀ m, xhat m = remoteEstimate P x₀ xs₀ xhat₀ u w v β m)
    (hu : ∀ m, u m = appliedControl P buf₀ xhat γ m)
    {k : ℕ} {t : Fin (P.v + 2) → ℕ} {s : Fin (P.v + 1) → ℕ}
    {st : AoiState P.v} (h : ValidCovHistory P.v β γ k t s st) :
    xhat k = tildeD P st *ᵥ sensorError P x₀ xs₀ u w v (tsAt s P.v) +
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotE P st n r *ᵥ w (tsAt s n - 1 - r)) +
      (∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ (st.tauAt 0 + r) - P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ
          w (tsAt s 0 - 1 - r)) +
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotF P st n r *ᵥ v (tsAt s n - r)) +
      (∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ st.tauAt 0 * P.errProp ^ r * P.steadyGain) *ᵥ v (tsAt s 0 - r)) := by
  have hv := P.hv
  have ht0_k : t ⟨0, by omega⟩ = k := h.ht0
  let es := sensorError P x₀ xs₀ u w v
  let sAt : ℕ → ℕ := fun j ↦ if hj : j < P.v + 1 then s ⟨j, hj⟩ else s ⟨P.v, by omega⟩
  have hsAt_anti : ∀ j, sAt (j + 1) ≤ sAt j := fun j ↦ by
    by_cases h1 : j + 1 < P.v + 1
    · simp only [sAt, h1, ↓reduceDIte, show j < P.v + 1 by omega]
      exact h.s_anti (by omega) (by omega)
    · by_cases h0 : j < P.v + 1
      · have hjv : j = P.v := by omega
        subst hjv; simp only [sAt, lt_irrefl, ↓reduceDIte, Nat.lt_succ_self, le_rfl]
      · simp only [sAt, h1, h0, ↓reduceDIte, le_rfl]
  have hsAt_eq : ∀ j (hj : j < P.v + 1), sAt j = tsAt s j := fun j hj ↦ by
    simp only [sAt, hj, dite_eq_left, tsAt_of_lt s hj]
  have hxhat_eq : xhat k = plantState P x₀ u w k - remoteError P x₀ xs₀ xhat₀ u w v β k := by
    rw [hxhat, remoteError_def, sub_sub_cancel]
  have hek : remoteError P x₀ xs₀ xhat₀ u w v β k =
      (P.A ^ st.tauAt 0 * P.errProp ^ deltaIdx st 0 P.v) *ᵥ es (tsAt s P.v) +
      (∑ i ∈ Finset.Ico (sAt P.v) (sAt 0),
        (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i) -
      (∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt 0 + 1),
        (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i) +
      ∑ i ∈ Finset.Ico (tsAt s 0) k, (P.A ^ (k - 1 - i)) *ᵥ w i := by
    have hsaoi : sensorAoi 1 β k = st.tau 0 := by simpa [h.ht0] using h.sensorAoi_at_t 1 0
    have htau0 : st.tau 0 = k - s 0 := by
      simpa [Fin.castSucc_zero, h.ht0] using h.htau 0
    have hs0_lt : s 0 < k := by simpa [Fin.castSucc_zero, h.ht0] using h.hs_lt 0
    have hle_k : sensorAoi 1 β k ≤ k := by rw [hsaoi, htau0]; omega
    have hrem := remoteError_eq P x₀ xs₀ xhat₀ u w v 1 β (by intro h0; omega) hle_k
    have hsub_k : k - sensorAoi 1 β k = s 0 := by rw [hsaoi, htau0]; omega
    have htau0_eq : sensorAoi 1 β k = st.tauAt 0 := by rw [hsaoi, st.tauAt_of_lt (by omega)]; rfl
    rw [hsub_k, htau0_eq] at hrem
    have hss0 : s ⟨P.v, by omega⟩ ≤ s 0 := h.s_anti (Nat.zero_le P.v) (by omega)
    have hsens :=
      sensorError_sub P x₀ xs₀ u w v (k := s 0) (K := s 0 - s ⟨P.v, by omega⟩) (by omega)
    have hdel : deltaIdx st 0 P.v = s 0 - s ⟨P.v, by omega⟩ := by
      rw [h.deltaIdx_eq_sub (Nat.zero_le P.v) le_rfl, tsAt_of_lt s (by omega),
        tsAt_of_lt s (by omega)]; rfl
    rw [show s 0 - (s 0 - s ⟨P.v, by omega⟩) = s ⟨P.v, by omega⟩ by omega, ← hdel] at hsens
    have hw_s := sum_Icc_w_eq_Ico (fun r ↦ P.errProp ^ r * (1 - P.steadyGain * P.C)) w hss0
    have hv_s := sum_Icc_v_eq_Ico (fun r ↦ P.errProp ^ r * P.steadyGain) v hss0
    rw [← hdel] at hw_s hv_s
    have hes_arg : sensorError P x₀ xs₀ u w v (s ⟨P.v, by omega⟩) = es (tsAt s P.v) := by
      rw [tsAt_of_lt s (by omega)]
    have hsv_eq : s ⟨P.v, by omega⟩ = sAt P.v := by
      rw [hsAt_eq P.v (by omega), tsAt_of_lt s (by omega)]
    have hs0_eq : s 0 = sAt 0 := by
      rw [hsAt_eq 0 (by omega), tsAt_of_lt s (by omega)]; rfl
    rw [hsens, hw_s, hv_s, hes_arg, hsv_eq, hs0_eq, mulVec_sub, mulVec_add, mulVec_mulVec,
      Matrix.mulVec_sum, Matrix.mulVec_sum] at hrem
    have hwk : ∑ m ∈ Finset.Icc 1 (st.tauAt 0), (P.A ^ (m - 1)) *ᵥ w (k - m) =
        ∑ i ∈ Finset.Ico (tsAt s 0) k, (P.A ^ (k - 1 - i)) *ᵥ w i := by
      have htau0' : st.tauAt 0 = k - s 0 := by
        rw [st.tauAt_of_lt (by omega), show st.tau ⟨0, by omega⟩ = st.tau 0 from rfl, htau0]
      rw [htau0', tsAt_of_lt s (by omega)]
      exact sum_Icc_w_eq_Ico (fun r ↦ P.A ^ r) w hs0_lt.le
    rw [hrem, hwk]
    congr 1; congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec]
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec]
  have hs0_k : tsAt s 0 < k := by rw [tsAt_of_lt s (by omega)]; simpa [h.ht0] using h.hs_lt 0
  have hs1_s0 : tsAt s 1 ≤ tsAt s 0 := by
    rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]; exact h.s_anti (by omega) (by omega)
  have hsw_top : ∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), P.A ^ r *ᵥ w (k - 1 - r) =
      ∑ i ∈ Finset.Ico (tsAt s 1) k, (P.A ^ (k - 1 - i)) *ᵥ w i := by
    have hlen : k - tsAt s 1 = st.etaAt 0 + st.tauAt 1 := by
      have he0 : st.eta ⟨0, by omega⟩ = k - t ⟨1, by omega⟩ := by
        have := h.heta ⟨0, by omega⟩
        rwa [show (⟨0, by omega⟩ : Fin (P.v + 1)).castSucc = ⟨0, by omega⟩ from rfl,
          ht0_k, show (⟨0, by omega⟩ : Fin (P.v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
      have ht1 : st.tau ⟨1, by omega⟩ = t ⟨1, by omega⟩ - s ⟨1, by omega⟩ :=
        h.htau ⟨1, by omega⟩
      rw [st.etaAt_of_lt (by omega), st.tauAt_of_lt (by omega), he0, ht1, tsAt_of_lt s (by omega)]
      have h1k : t ⟨1, by omega⟩ < k := by
        have := h.ht_strict ⟨0, by omega⟩
        rwa [show (⟨0, by omega⟩ : Fin (P.v + 1)).castSucc = ⟨0, by omega⟩ from rfl,
          ht0_k, show (⟨0, by omega⟩ : Fin (P.v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
      have hs1t : s ⟨1, by omega⟩ < t ⟨1, by omega⟩ := h.hs_lt ⟨1, by omega⟩
      omega
    rw [← hlen]
    exact (sum_Ico_eq_sum_range_rev (hs1_s0.trans hs0_k.le) (fun r i ↦ P.A ^ r *ᵥ w i)).symm
  have hsw_top_split : ∑ i ∈ Finset.Ico (tsAt s 1) k, (P.A ^ (k - 1 - i)) *ᵥ w i =
      (∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0), (P.A ^ (k - 1 - i)) *ᵥ w i) +
      ∑ i ∈ Finset.Ico (tsAt s 0) k, (P.A ^ (k - 1 - i)) *ᵥ w i :=
    (Finset.sum_Ico_consecutive (fun i ↦ (P.A ^ (k - 1 - i)) *ᵥ w i) hs1_s0 hs0_k.le).symm
  have hsw0_split : ∑ i ∈ Finset.Ico (sAt P.v) (sAt 0),
        (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i =
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * (1 - P.steadyGain * P.C)) *ᵥ
          w (tsAt s n - 1 - r)) +
      ∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ w (tsAt s 0 - 1 - r) := by
    have hs_v1 : sAt P.v ≤ sAt 1 := by
      rw [hsAt_eq P.v (by omega), hsAt_eq 1 (by omega), tsAt_of_lt s (by omega),
        tsAt_of_lt s (by omega)]
      exact h.s_anti P.hv (by omega)
    have hs_10 : sAt 1 ≤ sAt 0 := by
      rw [hsAt_eq 1 (by omega), hsAt_eq 0 (by omega)]; exact hs1_s0
    have hsp : ∑ i ∈ Finset.Ico (sAt P.v) (sAt 0),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i =
        (∑ i ∈ Finset.Ico (sAt P.v) (sAt 1),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i) +
        ∑ i ∈ Finset.Ico (sAt 1) (sAt 0),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i :=
      (Finset.sum_Ico_consecutive _ hs_v1 hs_10).symm
    rw [hsp, sum_Ico_split_seq sAt hsAt_anti _ P.hv]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnv : n < P.v := (Finset.mem_Ico.mp hn).2
      rw [hsAt_eq (n + 1) (by omega), hsAt_eq n (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
      have hsn : tsAt s (n + 1) ≤ tsAt s n := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
        exact h.s_anti (by omega) (by omega)
      have hcon : ∑ i ∈ Finset.Ico (tsAt s (n + 1)) (tsAt s n),
            (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i =
          ∑ i ∈ Finset.Ico (tsAt s (n + 1)) (tsAt s n),
            (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + (tsAt s n - 1 - i)) *
              (1 - P.steadyGain * P.C)) *ᵥ w i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : i < tsAt s n := (Finset.mem_Ico.mp hi).2
        have hsn0 : tsAt s n ≤ tsAt s 0 := by
          rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
          exact h.s_anti (Nat.zero_le n) (by omega)
        rw [hsAt_eq 0 (by omega), h.deltaIdx_eq_sub (Nat.zero_le n) (by omega), Matrix.mul_assoc,
          show tsAt s 0 - 1 - i = (tsAt s 0 - tsAt s n) + (tsAt s n - 1 - i) by omega]
      rw [hcon]
      exact sum_Ico_eq_sum_range_rev hsn (fun r i ↦
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * (1 - P.steadyGain * P.C)) *ᵥ w i)
    · rw [hsAt_eq 1 (by omega), hsAt_eq 0 (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
      have hcon : ∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0), (P.A ^ st.tauAt 0 *
            (P.errProp ^ (tsAt s 0 - 1 - i) * (1 - P.steadyGain * P.C))) *ᵥ w i =
          ∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0), (P.A ^ st.tauAt 0 *
            P.errProp ^ (tsAt s 0 - 1 - i) * (1 - P.steadyGain * P.C)) *ᵥ w i := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_assoc]
      rw [hcon]
      exact sum_Ico_eq_sum_range_rev hs1_s0 (fun r i ↦
        (P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ w i)
  have hwc_rng : ∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0), (P.A ^ (k - 1 - i)) *ᵥ w i =
      ∑ r ∈ Finset.range (deltaIdx st 0 1), P.A ^ (st.tauAt 0 + r) *ᵥ w (tsAt s 0 - 1 - r) := by
    rw [h.deltaIdx_eq_sub (by omega) P.hv]
    have hcon : ∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0), (P.A ^ (k - 1 - i)) *ᵥ w i =
        ∑ i ∈ Finset.Ico (tsAt s 1) (tsAt s 0),
          (P.A ^ (st.tauAt 0 + (tsAt s 0 - 1 - i))) *ᵥ w i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : i < tsAt s 0 := (Finset.mem_Ico.mp hi).2
      have htau0 : st.tauAt 0 = k - tsAt s 0 := by
        rw [st.tauAt_of_lt (by omega), show st.tau ⟨0, by omega⟩ = st.tau 0 from rfl, h.htau 0,
          Fin.castSucc_zero, h.ht0, tsAt_of_lt s (by omega),
          show s ⟨0, by omega⟩ = s 0 from rfl]
      rw [htau0, show k - tsAt s 0 + (tsAt s 0 - 1 - i) = k - 1 - i by omega]
    rw [hcon]
    exact sum_Ico_eq_sum_range_rev hs1_s0 (fun r i ↦ P.A ^ (st.tauAt 0 + r) *ᵥ w i)
  have hsv0_split : ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt 0 + 1),
        (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i =
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * P.steadyGain) *ᵥ
          v (tsAt s n - r)) +
      ∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ st.tauAt 0 * P.errProp ^ r * P.steadyGain) *ᵥ v (tsAt s 0 - r) := by
    let s1 : ℕ → ℕ := fun n ↦ sAt n + 1
    have hs1 : ∀ n, s1 (n + 1) ≤ s1 n := fun n ↦ Nat.add_le_add_right (hsAt_anti n) 1
    have hs_v1 : s1 P.v ≤ s1 1 := by
      simp only [s1]; rw [hsAt_eq P.v (by omega), hsAt_eq 1 (by omega),
        tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact Nat.add_le_add_right (h.s_anti P.hv (by omega)) 1
    have hs_10 : s1 1 ≤ s1 0 := by
      simp only [s1]; rw [hsAt_eq 1 (by omega), hsAt_eq 0 (by omega)]
      exact Nat.add_le_add_right hs1_s0 1
    have hsp : ∑ i ∈ Finset.Ico (sAt P.v + 1) (sAt 0 + 1),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i =
        (∑ i ∈ Finset.Ico (s1 P.v) (s1 1),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i) +
        ∑ i ∈ Finset.Ico (s1 1) (s1 0),
          (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i :=
      (Finset.sum_Ico_consecutive _ hs_v1 hs_10).symm
    rw [hsp, sum_Ico_split_seq s1 hs1 _ P.hv]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnv : n < P.v := (Finset.mem_Ico.mp hn).2
      simp only [s1]
      rw [hsAt_eq (n + 1) (by omega), hsAt_eq n (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
      have hsn : tsAt s (n + 1) ≤ tsAt s n := by
        rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
        exact h.s_anti (by omega) (by omega)
      have hcon : ∑ i ∈ Finset.Ico (tsAt s (n + 1) + 1) (tsAt s n + 1),
            (P.A ^ st.tauAt 0 * (P.errProp ^ (sAt 0 - i) * P.steadyGain)) *ᵥ v i =
          ∑ i ∈ Finset.Ico (tsAt s (n + 1) + 1) (tsAt s n + 1),
            (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + (tsAt s n - i)) *
              P.steadyGain) *ᵥ v i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : i ≤ tsAt s n := by have := (Finset.mem_Ico.mp hi).2; omega
        have hsn0 : tsAt s n ≤ tsAt s 0 := by
          rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
          exact h.s_anti (Nat.zero_le n) (by omega)
        rw [hsAt_eq 0 (by omega), h.deltaIdx_eq_sub (Nat.zero_le n) (by omega), Matrix.mul_assoc,
          show tsAt s 0 - i = (tsAt s 0 - tsAt s n) + (tsAt s n - i) by omega]
      rw [hcon]
      exact sum_Ico_succ_eq_sum_range_rev hsn (fun r i ↦
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * P.steadyGain) *ᵥ v i)
    · simp only [s1]
      rw [hsAt_eq 1 (by omega), hsAt_eq 0 (by omega), h.deltaIdx_eq_sub (by omega) (by omega)]
      have hcon : ∑ i ∈ Finset.Ico (tsAt s 1 + 1) (tsAt s 0 + 1),
            (P.A ^ st.tauAt 0 * (P.errProp ^ (tsAt s 0 - i) * P.steadyGain)) *ᵥ v i =
          ∑ i ∈ Finset.Ico (tsAt s 1 + 1) (tsAt s 0 + 1),
            (P.A ^ st.tauAt 0 * P.errProp ^ (tsAt s 0 - i) * P.steadyGain) *ᵥ v i := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_assoc]
      rw [hcon]
      exact sum_Ico_succ_eq_sum_range_rev hs1_s0 (fun r i ↦
        (P.A ^ st.tauAt 0 * P.errProp ^ r * P.steadyGain) *ᵥ v i)
  rw [hxhat_eq, plantState_eq_decomp P x₀ xs₀ xhat₀ buf₀ u w v β γ xhat hxhat hu h,
    hek, hsw_top, hsw_top_split, hwc_rng, hsw0_split, hsv0_split]
  have hD : matrixD P st *ᵥ es (tsAt s P.v) -
      (P.A ^ st.tauAt 0 * P.errProp ^ deltaIdx st 0 P.v) *ᵥ es (tsAt s P.v) =
      tildeD P st *ᵥ es (tsAt s P.v) := by
    rw [tildeD_def, sub_mulVec]
  have hEw : (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkE P st n r *ᵥ w (tsAt s n - 1 - r)) -
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * (1 - P.steadyGain * P.C)) *ᵥ
          w (tsAt s n - 1 - r)) =
      ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotE P st n r *ᵥ w (tsAt s n - 1 - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [repairedDotE_def, sub_mulVec]
  have hEc : (∑ r ∈ Finset.range (deltaIdx st 0 1),
        P.A ^ (st.tauAt 0 + r) *ᵥ w (tsAt s 0 - 1 - r)) -
      (∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ
          w (tsAt s 0 - 1 - r)) =
      ∑ r ∈ Finset.range (deltaIdx st 0 1),
        (P.A ^ (st.tauAt 0 + r) - P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ
          w (tsAt s 0 - 1 - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [sub_mulVec]
  have hFv : (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * P.steadyGain) *ᵥ
          v (tsAt s n - r)) -
      (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkF P st n r *ᵥ v (tsAt s n - r)) =
      ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotF P st n r *ᵥ v (tsAt s n - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [repairedDotF_def, sub_mulVec]
  calc (matrixD P st *ᵥ es (tsAt s P.v) +
        (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          checkE P st n r *ᵥ w (tsAt s n - 1 - r)) +
        ((∑ r ∈ Finset.range (deltaIdx st 0 1), P.A ^ (st.tauAt 0 + r) *ᵥ w (tsAt s 0 - 1 - r)) +
          ∑ i ∈ Finset.Ico (tsAt s 0) k, (P.A ^ (k - 1 - i)) *ᵥ w i) -
        ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          checkF P st n r *ᵥ v (tsAt s n - r)) -
      ((P.A ^ st.tauAt 0 * P.errProp ^ deltaIdx st 0 P.v) *ᵥ es (tsAt s P.v) +
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * (1 - P.steadyGain * P.C)) *ᵥ
            w (tsAt s n - 1 - r)) +
          ∑ r ∈ Finset.range (deltaIdx st 0 1),
            (P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ
              w (tsAt s 0 - 1 - r)) -
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * P.steadyGain) *ᵥ
            v (tsAt s n - r)) +
          ∑ r ∈ Finset.range (deltaIdx st 0 1),
            (P.A ^ st.tauAt 0 * P.errProp ^ r * P.steadyGain) *ᵥ v (tsAt s 0 - r)) +
        ∑ i ∈ Finset.Ico (tsAt s 0) k, (P.A ^ (k - 1 - i)) *ᵥ w i)
      = (matrixD P st *ᵥ es (tsAt s P.v) -
          (P.A ^ st.tauAt 0 * P.errProp ^ deltaIdx st 0 P.v) *ᵥ es (tsAt s P.v)) +
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          checkE P st n r *ᵥ w (tsAt s n - 1 - r)) -
          (∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
            (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * (1 - P.steadyGain * P.C)) *ᵥ
              w (tsAt s n - 1 - r))) +
        ((∑ r ∈ Finset.range (deltaIdx st 0 1),
            P.A ^ (st.tauAt 0 + r) *ᵥ w (tsAt s 0 - 1 - r)) -
          ∑ r ∈ Finset.range (deltaIdx st 0 1),
            (P.A ^ st.tauAt 0 * P.errProp ^ r * (1 - P.steadyGain * P.C)) *ᵥ
              w (tsAt s 0 - 1 - r)) +
        ((∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
          (P.A ^ st.tauAt 0 * P.errProp ^ (deltaIdx st 0 n + r) * P.steadyGain) *ᵥ
            v (tsAt s n - r)) -
          ∑ n ∈ Finset.Ico 1 P.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
            checkF P st n r *ᵥ v (tsAt s n - r)) +
        ∑ r ∈ Finset.range (deltaIdx st 0 1),
          (P.A ^ st.tauAt 0 * P.errProp ^ r * P.steadyGain) *ᵥ v (tsAt s 0 - r) := by
            ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    _ = _ := by rw [hD, hEw, hEc, hFv]

end DeterministicExpansions

end Papers.arxiv_2109_12562
