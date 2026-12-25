module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace VerrecchiaPalomarUpgrade

/-! ### Part A: General n-Attribute Verrecchia Origin Slope & Silence Equilibrium -/

structure IIDData where
  B : ℝ
  p : ℝ
  c : ℝ
  f : ℝ → ℝ
  F : ℝ → ℝ

def τ (L : IIDData) : ℝ := L.p + L.c

def gamma (L : IIDData) (n : ℕ) : ℝ :=
  (n : ℝ) * L.c * L.f (τ L) / L.F (τ L)

def rho (L : IIDData) (z : ℝ) : ℝ :=
  τ L * L.f (τ L * z) / L.F (τ L)

structure IsValidIID (L : IIDData) : Prop where
  p_pos : 0 < L.p
  c_pos : 0 < L.c
  tau_lt_B : τ L < L.B
  F_zero : L.F 0 = 0
  F_B : L.F L.B = 1
  F_tau_pos : 0 < L.F (τ L)
  f_cont : Continuous L.f
  f_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) L.B, 0 ≤ L.f x
  hasDeriv_F : ∀ x ∈ Set.Icc (0 : ℝ) L.B, HasDerivAt L.F (L.f x) x
  centered : (∫ x in (0 : ℝ)..τ L, (x - L.p) * L.f x) = 0

lemma IsValidIID.tau_pos {L : IIDData} (hL : IsValidIID L) : 0 < τ L :=
  add_pos hL.p_pos hL.c_pos

lemma IsValidIID.D_pos {L : IIDData} (hL : IsValidIID L) : 0 < L.B - τ L :=
  sub_pos.mpr hL.tau_lt_B

lemma IsValidIID.integral_f_eq {L : IIDData} (hL : IsValidIID L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L.B) :
    ∫ x in a..b, L.f x = L.F b - L.F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) (hL.f_cont.intervalIntegrable a b)
  rw [Set.uIcc_of_le hab] at hx
  exact hL.hasDeriv_F x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩

lemma IsValidIID.F_mono {L : IIDData} (hL : IsValidIID L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L.B) : L.F a ≤ L.F b := by
  have h0 : 0 ≤ ∫ x in a..b, L.f x :=
    intervalIntegral.integral_nonneg hab fun x hx =>
      hL.f_nonneg x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
  rw [hL.integral_f_eq ha hab hb] at h0
  linarith

lemma IsValidIID.integral_f_shift {L : IIDData} (hL : IsValidIID L) {d : ℝ}
    (hd0 : 0 ≤ d) (hdB : d ≤ L.B - τ L) :
    ∫ v in (0 : ℝ)..d, L.f (τ L + v) = L.F (τ L + d) - L.F (τ L) := by
  have hder : ∀ v ∈ Set.uIcc (0 : ℝ) d, HasDerivAt (fun u => L.F (τ L + u)) (L.f (τ L + v)) v := by
    intro v hv
    rw [Set.uIcc_of_le hd0] at hv
    have hmem : τ L + v ∈ Set.Icc (0 : ℝ) L.B := ⟨by linarith [hL.tau_pos, hv.1], by linarith [hv.2]⟩
    have hfeq : (fun u => L.F (τ L + u)) = L.F ∘ (fun u => τ L + u) := rfl
    rw [hfeq]
    convert (hL.hasDeriv_F (τ L + v) hmem).comp v ((hasDerivAt_id v).const_add (τ L)) using 1
    ring
  have hint : IntervalIntegrable (fun v => L.f (τ L + v)) volume 0 d :=
    (hL.f_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 d
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint

/-! #### 1. Explicit n-Attribute Disclosure Payoff & Exact Silence Region -/

def maskPayoff (L : IIDData) (n : ℕ) (x : Fin n → ℝ) (P_sil : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then P_sil else ∑ i ∈ S, (x i - L.c) + ∑ i ∈ Sᶜ, L.p

def excessSum (L : IIDData) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, max 0 (x i - τ L)

def SilencePrefers (L : IIDData) (n : ℕ) (x : Fin n → ℝ) (P_sil : ℝ) : Prop :=
  ∀ S : Finset (Fin n), maskPayoff L n x P_sil S ≤ maskPayoff L n x P_sil ∅

lemma maskPayoff_nonempty (L : IIDData) (n : ℕ) (x : Fin n → ℝ) (P_sil : ℝ)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    maskPayoff L n x P_sil S = (n : ℝ) * L.p + ∑ i ∈ S, (x i - τ L) := by
  simp only [maskPayoff, if_neg hS]
  have h1 : ∑ i ∈ S, (x i - L.c) = (∑ i ∈ S, (x i - τ L)) + ∑ _i ∈ S, L.p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [τ]; ring
  have h2 : (∑ _i ∈ S, L.p) + (∑ _i ∈ Sᶜ, L.p) = (n : ℝ) * L.p := by
    rw [Finset.sum_add_sum_compl S (fun _ : Fin n => L.p)]
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

theorem silencePrefers_iff_excessSum_le (L : IIDData) (n : ℕ) (x : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    SilencePrefers L n x ((n : ℝ) * L.p + δ) ↔ excessSum L n x ≤ δ := by
  constructor
  · intro hpref
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 ≤ x i - τ L)
    have hex : excessSum L n x = ∑ i ∈ S, (x i - τ L) := by
      unfold excessSum
      rw [← Finset.sum_add_sum_compl S (fun i => max 0 (x i - τ L))]
      have hpos : ∑ i ∈ S, max 0 (x i - τ L) = ∑ i ∈ S, (x i - τ L) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact max_eq_right hi
      have hneg : ∑ i ∈ Sᶜ, max 0 (x i - τ L) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          exact max_eq_left (le_of_lt hi)
      rw [hpos, hneg, add_zero]
    rw [hex]
    by_cases hS : S = ∅
    · simp [hS, hδ]
    · have h := hpref S
      rw [maskPayoff_nonempty L n x _ hS] at h
      simp only [maskPayoff, ↓reduceIte] at h
      linarith
  · intro hex S
    by_cases hS : S = ∅
    · simp [hS]
    · rw [maskPayoff_nonempty L n x _ hS]
      simp only [maskPayoff, ↓reduceIte]
      have h1 : ∑ i ∈ S, (x i - τ L) ≤ ∑ i ∈ S, max 0 (x i - τ L) :=
        Finset.sum_le_sum fun i _ => le_max_right 0 _
      have h2 : ∑ i ∈ S, max 0 (x i - τ L) ≤ excessSum L n x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => le_max_left 0 _
      linarith

/-! #### 2. Elementary Continuity & Origin-Derivative Lemmas for Convolutions -/

lemma abs_le_max_of_mem_uIoc {a b v : ℝ} (hv : v ∈ Set.uIoc a b) :
    |v| ≤ max |a| |b| := by
  rcases le_total a b with h | h
  · rw [Set.uIoc_of_le h] at hv
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) (le_of_lt hv.1),
      le_trans hv.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  · rw [Set.uIoc_of_ge h] at hv
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le b, le_max_right |a| |b|]) (le_of_lt hv.1),
      le_trans hv.2 (le_trans (le_abs_self a) (le_max_left |a| |b|))⟩

lemma abs_sub_le_of_mem_uIoc_zero {δ v : ℝ} (hv : v ∈ Set.uIoc (0 : ℝ) δ) :
    |v| ≤ |δ| ∧ |δ - v| ≤ |δ| := by
  rcases le_total 0 δ with h | h
  · rw [Set.uIoc_of_le h] at hv
    rw [abs_of_nonneg h, abs_of_pos hv.1,
      abs_of_nonneg (sub_nonneg.mpr hv.2)]
    exact ⟨hv.2, by linarith [hv.1]⟩
  · rw [Set.uIoc_of_ge h] at hv
    rw [abs_of_nonpos h, abs_of_nonpos hv.2,
      abs_of_nonpos (sub_nonpos.mpr hv.1.le)]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

lemma continuous_integral_conv_min {H g m : ℝ → ℝ}
    (hH : Continuous H) (hg : Continuous g) (hm : Continuous m) :
    Continuous (fun δ => ∫ v in (0 : ℝ)..m δ, H (δ - v) * g v) := by
  rw [Metric.continuous_iff]
  intro δ₀ ε hε
  set R : ℝ := max |δ₀| |m δ₀| + 1
  have hR_d : |δ₀| ≤ R := by
    dsimp [R]
    linarith [le_max_left |δ₀| |m δ₀|]
  have hR_m : |m δ₀| ≤ R := by
    dsimp [R]
    linarith [le_max_right |δ₀| |m δ₀|]
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -(2 * R + 2)) (b := 2 * R + 2)).exists_bound_of_continuousOn
    hH.continuousOn
  set Mg' : ℝ := max Mg 1
  set MH' : ℝ := max MH 1
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMH'_pos : 0 < MH' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg_le : ∀ v ∈ Set.Icc (-(R + 1)) (R + 1), |g v| ≤ Mg' := by
    intro v hv
    have hv' : |g v| ≤ Mg := by simpa only [Real.norm_eq_abs] using hMg v hv
    exact hv'.trans (le_max_left Mg 1)
  have hMH_le : ∀ u ∈ Set.Icc (-(2 * R + 2)) (2 * R + 2), |H u| ≤ MH' := by
    intro u hu
    have hu' : |H u| ≤ MH := by simpa only [Real.norm_eq_abs] using hMH u hu
    exact hu'.trans (le_max_left MH 1)
  set η : ℝ := ε / (2 * Mg' * (|m δ₀| + 1))
  have hη : 0 < η := by positivity
  obtain ⟨r₁, hr₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(2 * R + 2)) (b := 2 * R + 2)).uniformContinuousOn_of_continuous
      hH.continuousOn) η hη
  set η₂ : ℝ := ε / (2 * MH' * Mg')
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨r₂, hr₂, hm_cont⟩ := Metric.continuousAt_iff.mp (hm.continuousAt (x := δ₀))
    (min 1 η₂) (lt_min zero_lt_one hη₂)
  refine ⟨min (min 1 r₁) r₂, lt_min (lt_min zero_lt_one hr₁) hr₂, fun δ hδ => ?_⟩
  have hδ1 : |δ - δ₀| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδr₁ : |δ - δ₀| < r₁ := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδr₂ : dist δ δ₀ < r₂ := lt_of_lt_of_le hδ (min_le_right _ _)
  have hm_lt := hm_cont hδr₂
  rw [Real.dist_eq] at hm_lt
  have hm1 : |m δ - m δ₀| < 1 := lt_of_lt_of_le hm_lt (min_le_left _ _)
  have hm2 : |m δ - m δ₀| < η₂ := lt_of_lt_of_le hm_lt (min_le_right _ _)
  have hδ_abs : |δ| ≤ R + 1 := by
    have := abs_add_le (δ - δ₀) δ₀; simp only [sub_add_cancel] at this; linarith
  have hm_abs : |m δ| ≤ R + 1 := by
    have := abs_add_le (m δ - m δ₀) (m δ₀); simp only [sub_add_cancel] at this; linarith
  have hi1 : IntervalIntegrable (fun v => H (δ - v) * g v) volume 0 (m δ₀) :=
    ((hH.comp (continuous_const.sub continuous_id)).mul hg).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v => H (δ - v) * g v) volume (m δ₀) (m δ) :=
    ((hH.comp (continuous_const.sub continuous_id)).mul hg).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun v => H (δ₀ - v) * g v) volume 0 (m δ₀) :=
    ((hH.comp (continuous_const.sub continuous_id)).mul hg).intervalIntegrable _ _
  have hsplit : (∫ v in (0 : ℝ)..m δ, H (δ - v) * g v) -
      (∫ v in (0 : ℝ)..m δ₀, H (δ₀ - v) * g v) =
      (∫ v in (0 : ℝ)..m δ₀, (H (δ - v) - H (δ₀ - v)) * g v) +
      (∫ v in m δ₀..m δ, H (δ - v) * g v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hsub : (∫ v in (0 : ℝ)..m δ₀, (H (δ - v) - H (δ₀ - v)) * g v) =
        (∫ v in (0 : ℝ)..m δ₀, H (δ - v) * g v) - (∫ v in (0 : ℝ)..m δ₀, H (δ₀ - v) * g v) := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub hi1 hi3
    linarith
  have hterm1 : |∫ v in (0 : ℝ)..m δ₀, (H (δ - v) - H (δ₀ - v)) * g v| ≤ (η * Mg') * |m δ₀| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := m δ₀)
      (f := fun v => (H (δ - v) - H (δ₀ - v)) * g v) (C := η * Mg') fun v hv => by
      have hv_le : |v| ≤ R + 1 := by
        have := abs_le_max_of_mem_uIoc hv; simp only [abs_zero] at this
        exact le_trans this (max_le (by linarith [abs_nonneg δ₀]) (by linarith))
      have hv_mem : v ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.mp hv_le
      have hu1 : δ - v ∈ Set.Icc (-(2 * R + 2)) (2 * R + 2) := abs_le.mp <| by
        have := abs_sub δ v; linarith
      have hu2 : δ₀ - v ∈ Set.Icc (-(2 * R + 2)) (2 * R + 2) := abs_le.mp <| by
        have := abs_sub δ₀ v; linarith
      have hdist : dist (δ - v) (δ₀ - v) < r₁ := by
        rw [Real.dist_eq, show δ - v - (δ₀ - v) = δ - δ₀ by ring]
        exact hδr₁
      have hHdiff : |H (δ - v) - H (δ₀ - v)| ≤ η := by
        rw [← Real.dist_eq]
        apply le_of_lt
        apply huc <;> assumption
      simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul hHdiff (hMg_le v hv_mem) (abs_nonneg _) (le_of_lt hη)
    simpa [Real.norm_eq_abs] using hb
  have hterm2 : |∫ v in m δ₀..m δ, H (δ - v) * g v| ≤ (MH' * Mg') * |m δ - m δ₀| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := m δ₀) (b := m δ)
      (f := fun v => H (δ - v) * g v) (C := MH' * Mg') fun v hv => by
      have hv_le : |v| ≤ R + 1 := le_trans (abs_le_max_of_mem_uIoc hv) (max_le (by linarith) hm_abs)
      have hv_mem : v ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.mp hv_le
      have hu1 : δ - v ∈ Set.Icc (-(2 * R + 2)) (2 * R + 2) := abs_le.mp <| by
        have := abs_sub δ v; linarith
      simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hMH_le _ hu1) (hMg_le v hv_mem) (abs_nonneg _) (le_of_lt hMH'_pos)
    simpa [Real.norm_eq_abs] using hb
  have hlt1 : (η * Mg') * |m δ₀| < ε / 2 := by
    have hden : (0 : ℝ) < |m δ₀| + 1 := by linarith [abs_nonneg (m δ₀)]
    have hfrac : (η * Mg') * (|m δ₀| + 1) = ε / 2 := by
      dsimp [η]
      field_simp [hMg'_pos.ne', hden.ne'] <;> ring
    have : (η * Mg') * |m δ₀| < (η * Mg') * (|m δ₀| + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hη hMg'_pos)
    linarith
  have hlt2 : (MH' * Mg') * |m δ - m δ₀| < ε / 2 := by
    have hprod : (MH' * Mg') * η₂ = ε / 2 := by
      dsimp [η₂]
      field_simp [hMH'_pos.ne', hMg'_pos.ne'] <;> ring
    have : (MH' * Mg') * |m δ - m δ₀| < (MH' * Mg') * η₂ :=
      mul_lt_mul_of_pos_left hm2 (mul_pos hMH'_pos hMg'_pos)
    linarith
  rw [Real.dist_eq, hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

lemma hasDerivAt_integral_conv_zero {H g : ℝ → ℝ} (hH : Continuous H) (hg : Continuous g) :
    HasDerivAt (fun δ => ∫ v in (0 : ℝ)..δ, H (δ - v) * g v) (H 0 * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hφ : Continuous (fun p : ℝ × ℝ => H p.1 * g p.2) :=
    (hH.comp continuous_fst).mul (hg.comp continuous_snd)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (hφ.continuousAt (x := (0, 0))) (ε / 2) (half_pos hε)
  have hb : Metric.ball (0 : ℝ) r ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hb, self_mem_nhdsWithin] with δ hδr hδne
  have hδ : δ ≠ 0 := hδne
  have hδabs : |δ| < r := by
    simpa [Metric.mem_ball, Real.dist_eq] using hδr
  have hsub : δ⁻¹ * (∫ v in (0 : ℝ)..δ, H (δ - v) * g v) - H 0 * g 0 =
      δ⁻¹ * ∫ v in (0 : ℝ)..δ, (H (δ - v) * g v - H 0 * g 0) := by
    have h1 : IntervalIntegrable (fun v => H (δ - v) * g v) volume 0 δ :=
      ((hH.comp (continuous_const.sub continuous_id)).mul hg).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  have hbound : |∫ v in (0 : ℝ)..δ, (H (δ - v) * g v - H 0 * g 0)| ≤ (ε / 2) * |δ| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (f := fun v => H (δ - v) * g v - H 0 * g 0) (C := ε / 2) fun v hv => by
      obtain ⟨hv1, hv2⟩ := abs_sub_le_of_mem_uIoc_zero hv
      have hdist : dist (δ - v, v) ((0 : ℝ), (0 : ℝ)) < r := by
        rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]
        exact max_lt (lt_of_le_of_lt hv2 hδabs) (lt_of_le_of_lt hv1 hδabs)
      have hlt := hball hdist
      simpa [Real.norm_eq_abs, Real.dist_eq] using le_of_lt hlt
    simpa [Real.norm_eq_abs] using hb
  rw [Real.dist_eq, hsub, abs_mul, abs_inv]
  have hpos : 0 < |δ| := abs_pos.mpr hδ
  calc |δ|⁻¹ * |∫ v in (0 : ℝ)..δ, (H (δ - v) * g v - H 0 * g 0)|
      ≤ |δ|⁻¹ * ((ε / 2) * |δ|) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := by field_simp [hpos.ne'] <;> ring
    _ < ε := half_lt_self hε

lemma hasDerivAt_integral_conv_min_zero {H g : ℝ → ℝ} {D : ℝ}
    (hD : 0 < D) (hH : Continuous H) (hg : Continuous g) :
    HasDerivAt (fun δ => ∫ v in (0 : ℝ)..min δ D, H (δ - v) * g v) (H 0 * g 0) 0 := by
  have hev : (fun δ => ∫ v in (0 : ℝ)..min δ D, H (δ - v) * g v) =ᶠ[𝓝 (0 : ℝ)]
      (fun δ => ∫ v in (0 : ℝ)..δ, H (δ - v) * g v) := by
    filter_upwards [Iio_mem_nhds hD] with δ hδ
    rw [min_eq_left (le_of_lt hδ)]
  exact (hasDerivAt_integral_conv_zero hH hg).congr_of_eventuallyEq hev

/-! #### 3. Physical Silence Operators, Normalized `silenceIntegral`, and Unconditional Slope -/

def physMass (L : IIDData) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, δ =>
      L.F (τ L) * physMass L n δ +
        ∫ v in (0 : ℝ)..min δ (L.B - τ L), physMass L n (δ - v) * L.f (τ L + v)

def physExcess (L : IIDData) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, δ =>
      L.F (τ L) * physExcess L n δ +
        ∫ v in (0 : ℝ)..min δ (L.B - τ L),
          (physExcess L n (δ - v) + (L.c + v) * physMass L n (δ - v)) * L.f (τ L + v)

def phi (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  physExcess L n δ / physMass L n δ

def silenceIntegral (L : IIDData) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, t, a, b => a - b * t
  | n + 1, t, a, b =>
      (∫ z in (0 : ℝ)..1,
        silenceIntegral L n t (a + b * (z - L.p / τ L)) b * rho L z) +
      (∫ u in (0 : ℝ)..t,
        silenceIntegral L n u (a + b * (L.c / τ L)) b * rho L (1 + t - u))

def normMass (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  silenceIntegral L n (δ / τ L) 1 0

def normNumerator (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  τ L * silenceIntegral L n (δ / τ L) (δ / τ L) 1

def IsSilenceEquilibrium (L : IIDData) (n : ℕ) (P_sil : ℝ) : Prop :=
  (n : ℝ) * L.p ≤ P_sil ∧ P_sil = (n : ℝ) * L.p + phi L n (P_sil - (n : ℝ) * L.p)

lemma physMass_zero (L : IIDData) (hL : IsValidIID L) : ∀ n, physMass L n 0 = (L.F (τ L)) ^ n
  | 0 => by simp [physMass]
  | n + 1 => by
      simp only [physMass, min_eq_left (le_of_lt hL.D_pos), intervalIntegral.integral_same,
        add_zero, physMass_zero L hL n, pow_succ']

lemma physExcess_zero (L : IIDData) (hL : IsValidIID L) : ∀ n, physExcess L n 0 = 0
  | 0 => by simp [physExcess]
  | n + 1 => by
      simp only [physExcess, min_eq_left (le_of_lt hL.D_pos), intervalIntegral.integral_same,
        add_zero, physExcess_zero L hL n, mul_zero]

lemma phi_zero (L : IIDData) (hL : IsValidIID L) (n : ℕ) : phi L n 0 = 0 := by
  simp [phi, physExcess_zero L hL n]

lemma physMass_continuous (L : IIDData) (hL : IsValidIID L) :
    ∀ n, Continuous (physMass L n)
  | 0 => by
      have e : physMass L 0 = fun _ => 1 := by
        funext d
        rw [physMass]
      rw [e]
      exact continuous_const
  | n + 1 => by
      have hM := physMass_continuous L hL n
      have hf : Continuous (fun v => L.f (τ L + v)) :=
        hL.f_cont.comp (continuous_const.add continuous_id)
      have hm : Continuous (fun d => min d (L.B - τ L)) :=
        continuous_id.min continuous_const
      have e : physMass L (n + 1) = fun d =>
          L.F (τ L) * physMass L n d +
          ∫ v in (0 : ℝ)..min d (L.B - τ L),
            physMass L n (d - v) * L.f (τ L + v) := by
        funext d
        rw [physMass]
      rw [e]
      exact (continuous_const.mul hM).add (continuous_integral_conv_min hM hf hm)

lemma physExcess_continuous (L : IIDData) (hL : IsValidIID L) : ∀ n, Continuous (physExcess L n)
  | 0 => by
      have e : physExcess L 0 = fun _ => 0 := by
        funext d
        rw [physExcess]
      rw [e]
      exact continuous_const
  | n + 1 => by
      have hM := physMass_continuous L hL n
      have hE := physExcess_continuous L hL n
      have hf : Continuous (fun v => L.f (τ L + v)) := hL.f_cont.comp (continuous_const.add continuous_id)
      have hm : Continuous (fun δ => min δ (L.B - τ L)) := continuous_id.min continuous_const
      have heq : physExcess L (n + 1) = fun δ =>
          L.F (τ L) * physExcess L n δ +
            ((∫ v in (0 : ℝ)..min δ (L.B - τ L),
                (physExcess L n (δ - v) + L.c * physMass L n (δ - v)) * L.f (τ L + v)) +
             (∫ v in (0 : ℝ)..min δ (L.B - τ L),
                physMass L n (δ - v) * (v * L.f (τ L + v)))) := by
        funext δ
        simp only [physExcess]
        congr 1
        have h1 : IntervalIntegrable
            (fun v => (physExcess L n (δ - v) + L.c * physMass L n (δ - v)) * L.f (τ L + v))
            volume 0 (min δ (L.B - τ L)) :=
          (((hE.comp (continuous_const.sub continuous_id)).add
            (continuous_const.mul (hM.comp (continuous_const.sub continuous_id)))).mul hf).intervalIntegrable _ _
        have h2 : IntervalIntegrable
            (fun v => physMass L n (δ - v) * (v * L.f (τ L + v)))
            volume 0 (min δ (L.B - τ L)) :=
          ((hM.comp (continuous_const.sub continuous_id)).mul (continuous_id.mul hf)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun v _ => by ring
      rw [heq]
      have hA : Continuous (fun d => physExcess L n d + L.c * physMass L n d) :=
        hE.add (continuous_const.mul hM)
      have hB : Continuous (fun v => v * L.f (τ L + v)) :=
        continuous_id.mul hf
      exact (continuous_const.mul hE).add
        ((continuous_integral_conv_min hA hf hm).add
          (continuous_integral_conv_min hM hB hm))

lemma physMass_bounds (L : IIDData) (hL : IsValidIID L) :
    ∀ n δ, 0 ≤ δ → (L.F (τ L)) ^ n ≤ physMass L n δ ∧ physMass L n δ ≤ 1
  | 0, _, _ => by simp [physMass]
  | n + 1, δ, hδ => by
      have hm0 : 0 ≤ min δ (L.B - τ L) := le_min hδ (le_of_lt hL.D_pos)
      have hmB : min δ (L.B - τ L) ≤ L.B - τ L := min_le_right _ _
      have ih0 := physMass_bounds L hL n δ hδ
      have hf_cont : Continuous (fun v => L.f (τ L + v)) :=
        hL.f_cont.comp (continuous_const.add continuous_id)
      have hM_cont : Continuous (fun v => physMass L n (δ - v)) :=
        (physMass_continuous L hL n).comp (continuous_const.sub continuous_id)
      have hI_nonneg : 0 ≤ ∫ v in (0 : ℝ)..min δ (L.B - τ L),
          physMass L n (δ - v) * L.f (τ L + v) := by
        refine intervalIntegral.integral_nonneg hm0 fun v hv => ?_
        have hdv : 0 ≤ δ - v := by linarith [hv.2, min_le_left δ (L.B - τ L)]
        have hMp : 0 ≤ physMass L n (δ - v) :=
          le_trans (pow_nonneg (le_of_lt hL.F_tau_pos) n) (physMass_bounds L hL n (δ - v) hdv).1
        have hfp : 0 ≤ L.f (τ L + v) :=
          hL.f_nonneg (τ L + v) ⟨by linarith [hL.tau_pos, hv.1], by linarith [hv.2]⟩
        exact mul_nonneg hMp hfp
      have hI_le : (∫ v in (0 : ℝ)..min δ (L.B - τ L), physMass L n (δ - v) * L.f (τ L + v)) ≤
          1 - L.F (τ L) := by
        have hmono : (∫ v in (0 : ℝ)..min δ (L.B - τ L), physMass L n (δ - v) * L.f (τ L + v)) ≤
            ∫ v in (0 : ℝ)..min δ (L.B - τ L), L.f (τ L + v) := by
          refine intervalIntegral.integral_mono_on hm0
            ((hM_cont.mul hf_cont).intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _) fun v hv => ?_
          have hdv : 0 ≤ δ - v := by linarith [hv.2, min_le_left δ (L.B - τ L)]
          have hfp : 0 ≤ L.f (τ L + v) :=
            hL.f_nonneg (τ L + v) ⟨by linarith [hL.tau_pos, hv.1], by linarith [hv.2]⟩
          simpa using mul_le_mul_of_nonneg_right (physMass_bounds L hL n (δ - v) hdv).2 hfp
        rw [hL.integral_f_shift hm0 hmB] at hmono
        have hF_le : L.F (τ L + min δ (L.B - τ L)) ≤ 1 := by
          rw [← hL.F_B]
          exact hL.F_mono (by linarith [hL.tau_pos]) (by linarith) le_rfl
        linarith
      constructor
      · simp only [physMass, pow_succ']
        have h1 : L.F (τ L) * (L.F (τ L)) ^ n ≤ L.F (τ L) * physMass L n δ :=
          mul_le_mul_of_nonneg_left ih0.1 (le_of_lt hL.F_tau_pos)
        linarith
      · simp only [physMass]
        have h1 : L.F (τ L) * physMass L n δ ≤ L.F (τ L) := by
          simpa using mul_le_mul_of_nonneg_left ih0.2 (le_of_lt hL.F_tau_pos)
        linarith

def massDeriv (L : IIDData) : ℕ → ℝ
  | 0 => 0
  | n + 1 => L.F (τ L) * massDeriv L n + (L.F (τ L)) ^ n * L.f (τ L)

lemma physMass_hasDerivAt_zero (L : IIDData) (hL : IsValidIID L) :
    ∀ n, HasDerivAt (physMass L n) (massDeriv L n) 0
  | 0 => by
      have e : physMass L 0 = fun _ => 1 := by funext d; rw [physMass]
      rw [e, massDeriv]
      exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | n + 1 => by
      have hf : Continuous (fun v => L.f (τ L + v)) :=
        hL.f_cont.comp (continuous_const.add continuous_id)
      have h1 := (physMass_hasDerivAt_zero L hL n).const_mul (L.F (τ L))
      have h2 := hasDerivAt_integral_conv_min_zero hL.D_pos
        (physMass_continuous L hL n) hf
      have e : physMass L (n + 1) = fun d =>
          L.F (τ L) * physMass L n d +
          ∫ v in (0 : ℝ)..min d (L.B - τ L),
            physMass L n (d - v) * L.f (τ L + v) := by
        funext d
        rw [physMass]
      rw [e, massDeriv]
      convert h1.add h2 using 1
      rw [physMass_zero L hL n, add_zero]

lemma physExcess_hasDerivAt_zero (L : IIDData) (hL : IsValidIID L) :
    ∀ n, HasDerivAt (physExcess L n) (gamma L n * (L.F (τ L)) ^ n) 0
  | 0 => by
      have e : physExcess L 0 = fun _ => 0 := by funext d; rw [physExcess]
      rw [e]
      simpa [gamma] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | n + 1 => by
      have hM := physMass_continuous L hL n
      have hE := physExcess_continuous L hL n
      have hf : Continuous (fun v => L.f (τ L + v)) := hL.f_cont.comp (continuous_const.add continuous_id)
      have h1 := (physExcess_hasDerivAt_zero L hL n).const_mul (L.F (τ L))
      have hA : Continuous (fun d => physExcess L n d + L.c * physMass L n d) :=
        hE.add (continuous_const.mul hM)
      have hB : Continuous (fun v => v * L.f (τ L + v)) :=
        continuous_id.mul hf
      have h2 := hasDerivAt_integral_conv_min_zero hL.D_pos hA hf
      have h3 := hasDerivAt_integral_conv_min_zero hL.D_pos hM hB
      have hsum := h1.add (h2.add h3)
      have heq : (fun δ => L.F (τ L) * physExcess L n δ +
          ((∫ v in (0 : ℝ)..min δ (L.B - τ L),
              (physExcess L n (δ - v) + L.c * physMass L n (δ - v)) * L.f (τ L + v)) +
           (∫ v in (0 : ℝ)..min δ (L.B - τ L),
              physMass L n (δ - v) * (v * L.f (τ L + v))))) = physExcess L (n + 1) := by
        funext δ
        simp only [physExcess]
        congr 1
        have hi1 : IntervalIntegrable
            (fun v => (physExcess L n (δ - v) + L.c * physMass L n (δ - v)) * L.f (τ L + v))
            volume 0 (min δ (L.B - τ L)) :=
          (((hE.comp (continuous_const.sub continuous_id)).add
            (continuous_const.mul (hM.comp (continuous_const.sub continuous_id)))).mul hf).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun v => physMass L n (δ - v) * (v * L.f (τ L + v)))
            volume 0 (min δ (L.B - τ L)) :=
          ((hM.comp (continuous_const.sub continuous_id)).mul (continuous_id.mul hf)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun v _ => by ring
      rw [← heq]
      have hF : L.F (τ L) ≠ 0 := hL.F_tau_pos.ne'
      convert hsum using 1 <;>
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, physExcess_zero L hL n,
          physMass_zero L hL n, add_zero, zero_add, zero_mul, mul_zero,
          gamma, Nat.cast_succ, pow_succ] <;>
        field_simp [hF] <;> ring

theorem phi_hasDerivAt_zero (L : IIDData) (hL : IsValidIID L) (n : ℕ) :
    HasDerivAt (phi L n) (gamma L n) 0 := by
  have hF : (L.F (τ L)) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hL.F_tau_pos)
  have hd := (physExcess_hasDerivAt_zero L hL n).div (physMass_hasDerivAt_zero L hL n)
    (by rw [physMass_zero L hL n]; exact hF)
  unfold phi
  convert hd using 1 <;>
    simp only [physMass_zero L hL n, physExcess_zero L hL n, zero_mul,
      mul_zero, sub_zero] <;>
    field_simp [hF] <;> ring

/-! #### 4. Exact Bridge Between `silenceIntegral` and `(physMass, physExcess)` -/

lemma rho_integral_one (L : IIDData) (hL : IsValidIID L) :
    ∫ z in (0 : ℝ)..1, rho L z = 1 := by
  have hder : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => L.F (τ L * u) / L.F (τ L)) (rho L z) z := by
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hmem : τ L * z ∈ Set.Icc (0 : ℝ) L.B :=
      ⟨mul_nonneg (le_of_lt hL.tau_pos) hz.1,
       le_trans (by nlinarith [hL.tau_pos, hz.2]) (le_of_lt hL.tau_lt_B)⟩
    have hc := ((hL.hasDeriv_F (τ L * z) hmem).comp z ((hasDerivAt_id z).const_mul (τ L))).div_const (L.F (τ L))
    convert hc using 1 <;> simp [rho, Function.comp_def] <;> ring
  have hint : IntervalIntegrable (rho L) volume 0 1 :=
    (((continuous_const.mul (hL.f_cont.comp (continuous_const.mul continuous_id)))).div_const _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [mul_one, mul_zero, hL.F_zero, zero_div, sub_zero]
  exact div_self (ne_of_gt hL.F_tau_pos)

lemma rho_centered (L : IIDData) (hL : IsValidIID L) :
    ∫ z in (0 : ℝ)..1, (z - L.p / τ L) * rho L z = 0 := by
  let H : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, (u - L.p) * L.f u
  have hcont : Continuous (fun u => (u - L.p) * L.f u) :=
    (continuous_id.sub continuous_const).mul hL.f_cont
  have hder : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun w => H (τ L * w) / (τ L * L.F (τ L))) ((z - L.p / τ L) * rho L z) z := by
    intro z _
    have hH : HasDerivAt H ((τ L * z - L.p) * L.f (τ L * z)) (τ L * z) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hc := (hH.comp z ((hasDerivAt_id z).const_mul (τ L))).div_const (τ L * L.F (τ L))
    have hτ : τ L ≠ 0 := hL.tau_pos.ne'
    have hF : L.F (τ L) ≠ 0 := hL.F_tau_pos.ne'
    convert hc using 1 <;>
      simp only [rho, Function.comp_apply, id_eq] <;>
      field_simp [hτ, hF] <;> ring
  have hint : IntervalIntegrable (fun z => (z - L.p / τ L) * rho L z) volume 0 1 :=
    ((continuous_id.sub continuous_const).mul
      ((continuous_const.mul (hL.f_cont.comp (continuous_const.mul continuous_id))).div_const _)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [H, mul_one, mul_zero, hL.centered, intervalIntegral.integral_same, zero_div, sub_zero]

lemma integral_rho_conv (L : IIDData) (hL : IsValidIID L) {G : ℝ → ℝ}
    (hG : Continuous G) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, G u * rho L (1 + t - u) =
      (L.F (τ L))⁻¹ * ∫ w in (0 : ℝ)..(τ L * t), G (t - w / τ L) * L.f (τ L + w) := by
  let K : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, G (t - w / τ L) * L.f (τ L + w)
  have hcont : Continuous (fun w => G (t - w / τ L) * L.f (τ L + w)) :=
    (hG.comp (continuous_const.sub (continuous_id.div_const _))).mul
      (hL.f_cont.comp (continuous_const.add continuous_id))
  have hτ : τ L ≠ 0 := ne_of_gt hL.tau_pos
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -(L.F (τ L))⁻¹ * K (τ L * (t - s))) (G u * rho L (1 + t - u)) u := by
    intro u _
    have hK : HasDerivAt K (G (t - (τ L * (t - u)) / τ L) * L.f (τ L + τ L * (t - u))) (τ L * (t - u)) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hv : HasDerivAt (fun s => τ L * (t - s)) (τ L * (0 - 1)) u :=
      ((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (τ L)
    have hc := (hK.comp u hv).const_mul (-(L.F (τ L))⁻¹)
    have harg1 : t - τ L * (t - u) / τ L = u := by
      field_simp [hτ] <;> ring
    have harg2 : τ L + τ L * (t - u) = τ L * (1 + t - u) := by ring
    convert hc using 1 <;>
      simp only [Function.comp_apply, harg1, harg2, rho, id_eq] <;>
      field_simp [hL.F_tau_pos.ne'] <;> ring
  have hint : IntervalIntegrable (fun u => G u * rho L (1 + t - u)) volume 0 t :=
    (hG.mul ((continuous_const.mul
      (hL.f_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))).div_const _)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp [K]

lemma silenceIntegral_eq_phys (L : IIDData) (hL : IsValidIID L) :
    ∀ n t a b, τ L * t ≤ L.B - τ L →
      silenceIntegral L n t a b =
        ((a - b * t) * physMass L n (τ L * t) + (b / τ L) * physExcess L n (τ L * t)) /
          (L.F (τ L)) ^ n
  | 0, t, a, b, _ => by simp [silenceIntegral, physMass, physExcess]
  | n + 1, t, a, b, ht => by
      have hF : L.F (τ L) ≠ 0 := ne_of_gt hL.F_tau_pos
      have hFn : (L.F (τ L)) ^ n ≠ 0 := pow_ne_zero n hF
      have hτ : τ L ≠ 0 := ne_of_gt hL.tau_pos
      have hrho_cont : Continuous (rho L) :=
        (continuous_const.mul (hL.f_cont.comp (continuous_const.mul continuous_id))).div_const _
      have h1 : (∫ z in (0 : ℝ)..1,
          silenceIntegral L n t (a + b * (z - L.p / τ L)) b * rho L z) =
          ((a - b * t) * physMass L n (τ L * t) + (b / τ L) * physExcess L n (τ L * t)) /
            (L.F (τ L)) ^ n := by
        have hcongr : (∫ z in (0 : ℝ)..1,
            silenceIntegral L n t (a + b * (z - L.p / τ L)) b * rho L z) =
            ∫ z in (0 : ℝ)..1,
              (((a - b * t) * physMass L n (τ L * t) + (b / τ L) * physExcess L n (τ L * t)) /
                (L.F (τ L)) ^ n * rho L z +
               (b * physMass L n (τ L * t) / (L.F (τ L)) ^ n) * ((z - L.p / τ L) * rho L z)) := by
          refine intervalIntegral.integral_congr fun z _ => ?_
          rw [silenceIntegral_eq_phys L hL n t (a + b * (z - L.p / τ L)) b ht]
          ring
        rw [hcongr]
        have hi1 : IntervalIntegrable
            (fun z => ((a - b * t) * physMass L n (τ L * t) + (b / τ L) * physExcess L n (τ L * t)) /
              (L.F (τ L)) ^ n * rho L z) volume 0 1 :=
          (continuous_const.mul hrho_cont).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable
            (fun z => (b * physMass L n (τ L * t) / (L.F (τ L)) ^ n) * ((z - L.p / τ L) * rho L z))
            volume 0 1 :=
          (continuous_const.mul ((continuous_id.sub continuous_const).mul hrho_cont)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          rho_integral_one L hL, rho_centered L hL, mul_one, mul_zero, add_zero]
      let G : ℝ → ℝ := fun u =>
        ((a + b * (L.c / τ L) - b * u) * physMass L n (τ L * u) +
          (b / τ L) * physExcess L n (τ L * u)) / (L.F (τ L)) ^ n
      have hG_cont : Continuous G :=
        (((continuous_const.sub (continuous_const.mul continuous_id)).mul
            ((physMass_continuous L hL n).comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul ((physExcess_continuous L hL n).comp
            (continuous_const.mul continuous_id)))).div_const _
      have h2 : (∫ u in (0 : ℝ)..t,
          silenceIntegral L n u (a + b * (L.c / τ L)) b * rho L (1 + t - u)) =
          (L.F (τ L))⁻¹ * ∫ w in (0 : ℝ)..(τ L * t), G (t - w / τ L) * L.f (τ L + w) := by
        rw [← integral_rho_conv L hL hG_cont t]
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hu_le : τ L * u ≤ L.B - τ L := by
          rcases le_total 0 t with ht0 | ht0
          · rw [Set.uIcc_of_le ht0] at hu
            exact le_trans (mul_le_mul_of_nonneg_left hu.2 (le_of_lt hL.tau_pos)) ht
          · rw [Set.uIcc_of_ge ht0] at hu
            have : τ L * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL.tau_pos) hu.2
            linarith [hL.D_pos]
        rw [silenceIntegral_eq_phys L hL n u (a + b * (L.c / τ L)) b hu_le]
      have hG_simp : (∫ w in (0 : ℝ)..(τ L * t), G (t - w / τ L) * L.f (τ L + w)) =
          ((a - b * t) * (∫ w in (0 : ℝ)..(τ L * t), physMass L n (τ L * t - w) * L.f (τ L + w)) +
           (b / τ L) * (∫ w in (0 : ℝ)..(τ L * t),
             (physExcess L n (τ L * t - w) + (L.c + w) * physMass L n (τ L * t - w)) * L.f (τ L + w))) /
            (L.F (τ L)) ^ n := by
        have hf_cont : Continuous (fun w => L.f (τ L + w)) :=
          hL.f_cont.comp (continuous_const.add continuous_id)
        have hM_cont : Continuous (fun w => physMass L n (τ L * t - w)) :=
          (physMass_continuous L hL n).comp (continuous_const.sub continuous_id)
        have hE_cont : Continuous (fun w => physExcess L n (τ L * t - w)) :=
          (physExcess_continuous L hL n).comp (continuous_const.sub continuous_id)
        have hcongr : (∫ w in (0 : ℝ)..(τ L * t), G (t - w / τ L) * L.f (τ L + w)) =
            ∫ w in (0 : ℝ)..(τ L * t),
              (((a - b * t) / (L.F (τ L)) ^ n) * (physMass L n (τ L * t - w) * L.f (τ L + w)) +
               ((b / τ L) / (L.F (τ L)) ^ n) *
                 ((physExcess L n (τ L * t - w) + (L.c + w) * physMass L n (τ L * t - w)) * L.f (τ L + w))) := by
          refine intervalIntegral.integral_congr fun w _ => ?_
          have harg : τ L * (t - w / τ L) = τ L * t - w := by
            field_simp [hτ] <;> ring
          dsimp only [G]
          rw [harg]
          field_simp [hτ, hFn] <;> ring
        rw [hcongr]
        have hi1 : IntervalIntegrable
            (fun w => ((a - b * t) / (L.F (τ L)) ^ n) * (physMass L n (τ L * t - w) * L.f (τ L + w)))
            volume 0 (τ L * t) :=
          (continuous_const.mul (hM_cont.mul hf_cont)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun w => ((b / τ L) / (L.F (τ L)) ^ n) *
              ((physExcess L n (τ L * t - w) + (L.c + w) * physMass L n (τ L * t - w)) * L.f (τ L + w)))
            volume 0 (τ L * t) :=
          (continuous_const.mul ((hE_cont.add ((continuous_const.add continuous_id).mul hM_cont)).mul hf_cont)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      simp only [silenceIntegral, physMass, physExcess, min_eq_left ht, pow_succ']
      rw [h1, h2, hG_simp]
      field_simp [hF, hFn] <;> ring

lemma norm_ratio_eq_phi (L : IIDData) (hL : IsValidIID L) (n : ℕ) {δ : ℝ} (hδ : δ ≤ L.B - τ L) :
    normNumerator L n δ / normMass L n δ = phi L n δ := by
  have hτ : τ L ≠ 0 := ne_of_gt hL.tau_pos
  have hFn : (L.F (τ L)) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hL.F_tau_pos)
  have hs : τ L * (δ / τ L) = δ := by field_simp [hτ]
  have ht : τ L * (δ / τ L) ≤ L.B - τ L := hs.le.trans hδ
  have hM : normMass L n δ = physMass L n δ / (L.F (τ L)) ^ n := by
    unfold normMass
    rw [silenceIntegral_eq_phys L hL n (δ / τ L) 1 0 ht, hs]
    ring
  have hN : normNumerator L n δ = physExcess L n δ / (L.F (τ L)) ^ n := by
    unfold normNumerator
    rw [silenceIntegral_eq_phys L hL n (δ / τ L) (δ / τ L) 1 ht, hs]
    field_simp [hτ, hFn] <;> ring
  rw [hM, hN, phi]
  by_cases hm : physMass L n δ = 0
  · simp [hm]
  · field_simp [hm, hFn] <;> ring

lemma phi_continuousOn (L : IIDData) (hL : IsValidIID L) (n : ℕ) :
    ContinuousOn (phi L n) (Set.Ici 0) := by
  unfold phi
  refine (physExcess_continuous L hL n).continuousOn.div
    (physMass_continuous L hL n).continuousOn ?_
  intro d hd
  exact (lt_of_lt_of_le (pow_pos hL.F_tau_pos n)
    (physMass_bounds L hL n d hd).1).ne'

lemma silence_equilibrium_iff (L : IIDData) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    IsSilenceEquilibrium L n ((n : ℝ) * L.p + δ) ↔ phi L n δ = δ := by
  unfold IsSilenceEquilibrium
  rw [add_sub_cancel_left]
  constructor
  · intro h
    exact (add_left_cancel h.2).symm
  · intro h
    exact ⟨le_add_of_nonneg_right hd, by rw [h]⟩

/-! #### 5. Saturation, Unconditional Endpoint Contraction & Interior Equilibrium -/

def meanVal (L : IIDData) : ℝ := ∫ x in (0 : ℝ)..L.B, x * L.f x

lemma tail_excess_eq (L : IIDData) (hL : IsValidIID L) :
    ∫ v in (0 : ℝ)..(L.B - τ L), (L.c + v) * L.f (τ L + v) = meanVal L - L.p := by
  let K : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, (x - L.p) * L.f x
  have hcont : Continuous (fun x => (x - L.p) * L.f x) :=
    (continuous_id.sub continuous_const).mul hL.f_cont
  have hder : ∀ v ∈ Set.uIcc (0 : ℝ) (L.B - τ L),
      HasDerivAt (fun s => K (τ L + s)) ((L.c + v) * L.f (τ L + v)) v := by
    intro v _
    have hK : HasDerivAt K ((τ L + v - L.p) * L.f (τ L + v)) (τ L + v) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hfeq : (fun s => K (τ L + s)) = K ∘ (fun s => τ L + s) := rfl
    rw [hfeq]
    convert hK.comp v ((hasDerivAt_id v).const_add (τ L)) using 1
    simp only [τ, Function.comp_apply, id_eq]
    ring
  have hint : IntervalIntegrable (fun v => (L.c + v) * L.f (τ L + v)) volume 0 (L.B - τ L) :=
    ((continuous_const.add continuous_id).mul (hL.f_cont.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hB : τ L + (L.B - τ L) = L.B := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [K, hB, add_zero, hL.centered, sub_zero]
  have hsub : (∫ x in (0 : ℝ)..L.B, (x - L.p) * L.f x) =
      (∫ x in (0 : ℝ)..L.B, x * L.f x) - (∫ x in (0 : ℝ)..L.B, L.p * L.f x) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub
      ((continuous_id.mul hL.f_cont).intervalIntegrable 0 L.B)
      ((continuous_const.mul hL.f_cont).intervalIntegrable 0 L.B)
  rw [hsub, intervalIntegral.integral_const_mul,
    hL.integral_f_eq le_rfl (le_of_lt (lt_trans hL.tau_pos hL.tau_lt_B)) le_rfl,
    hL.F_B, hL.F_zero, sub_zero, mul_one, meanVal]

lemma meanVal_lt_B (L : IIDData) (hL : IsValidIID L) : meanVal L < L.B := by
  have hB0 : 0 ≤ L.B := le_of_lt (lt_trans hL.tau_pos hL.tau_lt_B)
  have hdiff : L.B - meanVal L = ∫ x in (0 : ℝ)..L.B, (L.B - x) * L.f x := by
    have h1 : (∫ x in (0 : ℝ)..L.B, (L.B - x) * L.f x) =
        (∫ x in (0 : ℝ)..L.B, L.B * L.f x) - (∫ x in (0 : ℝ)..L.B, x * L.f x) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub
        ((continuous_const.mul hL.f_cont).intervalIntegrable 0 L.B)
        ((continuous_id.mul hL.f_cont).intervalIntegrable 0 L.B)
    rw [h1, intervalIntegral.integral_const_mul, hL.integral_f_eq le_rfl hB0 le_rfl,
      hL.F_B, hL.F_zero, sub_zero, mul_one, meanVal]
  have hsplit : (∫ x in (0 : ℝ)..L.B, (L.B - x) * L.f x) =
      (∫ x in (0 : ℝ)..τ L, (L.B - x) * L.f x) + (∫ x in τ L..L.B, (L.B - x) * L.f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_const.sub continuous_id).mul hL.f_cont).intervalIntegrable 0 (τ L))
      (((continuous_const.sub continuous_id).mul hL.f_cont).intervalIntegrable (τ L) L.B)).symm
  have hpart1 : (L.B - τ L) * L.F (τ L) ≤ ∫ x in (0 : ℝ)..τ L, (L.B - x) * L.f x := by
    have hlo : (∫ x in (0 : ℝ)..τ L, (L.B - τ L) * L.f x) ≤ ∫ x in (0 : ℝ)..τ L, (L.B - x) * L.f x :=
      intervalIntegral.integral_mono_on (le_of_lt hL.tau_pos)
        ((continuous_const.mul hL.f_cont).intervalIntegrable 0 (τ L))
        (((continuous_const.sub continuous_id).mul hL.f_cont).intervalIntegrable 0 (τ L))
        fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.2])
          (hL.f_nonneg x ⟨hx.1, le_trans hx.2 (le_of_lt hL.tau_lt_B)⟩)
    rw [intervalIntegral.integral_const_mul,
      hL.integral_f_eq le_rfl (le_of_lt hL.tau_pos) (le_of_lt hL.tau_lt_B),
      hL.F_zero, sub_zero] at hlo
    exact hlo
  have hpart2 : 0 ≤ ∫ x in τ L..L.B, (L.B - x) * L.f x :=
    intervalIntegral.integral_nonneg (le_of_lt hL.tau_lt_B) fun x hx =>
      mul_nonneg (by linarith [hx.2])
        (hL.f_nonneg x ⟨le_trans (le_of_lt hL.tau_pos) hx.1, hx.2⟩)
  have hpos : 0 < (L.B - τ L) * L.F (τ L) := mul_pos hL.D_pos hL.F_tau_pos
  linarith

lemma phys_saturation (L : IIDData) (hL : IsValidIID L) :
    ∀ (n : ℕ) (δ : ℝ), (n : ℝ) * (L.B - τ L) ≤ δ →
      physMass L n δ = 1 ∧ physExcess L n δ = (n : ℝ) * (meanVal L - L.p)
  | 0, _, _ => by simp [physMass, physExcess]
  | n + 1, δ, hδ => by
      have hD : 0 < L.B - τ L := hL.D_pos
      have hδD : L.B - τ L ≤ δ := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have : (L.B - τ L) ≤ ((n + 1 : ℕ) : ℝ) * (L.B - τ L) := by
          rw [Nat.cast_succ]; nlinarith
        linarith
      have hδn : (n : ℝ) * (L.B - τ L) ≤ δ := by
        rw [Nat.cast_succ] at hδ; linarith
      have ih_at_δ := phys_saturation L hL n δ hδn
      have hmin : min δ (L.B - τ L) = L.B - τ L := min_eq_right hδD
      have hM_int : (∫ v in (0 : ℝ)..(L.B - τ L), physMass L n (δ - v) * L.f (τ L + v)) =
          1 - L.F (τ L) := by
        have hc : (∫ v in (0 : ℝ)..(L.B - τ L), physMass L n (δ - v) * L.f (τ L + v)) =
            ∫ v in (0 : ℝ)..(L.B - τ L), L.f (τ L + v) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le (le_of_lt hD)] at hv
          have hdv : (n : ℝ) * (L.B - τ L) ≤ δ - v := by
            rw [Nat.cast_succ] at hδ; linarith [hv.2]
          rw [(phys_saturation L hL n (δ - v) hdv).1, one_mul]
        have hB : τ L + (L.B - τ L) = L.B := by ring
        rw [hc, hL.integral_f_shift (le_of_lt hD) le_rfl, hB, hL.F_B]
      have hE_int : (∫ v in (0 : ℝ)..(L.B - τ L),
            (physExcess L n (δ - v) + (L.c + v) * physMass L n (δ - v)) * L.f (τ L + v)) =
          (n : ℝ) * (meanVal L - L.p) * (1 - L.F (τ L)) + (meanVal L - L.p) := by
        have hc : (∫ v in (0 : ℝ)..(L.B - τ L),
              (physExcess L n (δ - v) + (L.c + v) * physMass L n (δ - v)) * L.f (τ L + v)) =
            ∫ v in (0 : ℝ)..(L.B - τ L),
              (((n : ℝ) * (meanVal L - L.p)) * L.f (τ L + v) + (L.c + v) * L.f (τ L + v)) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le (le_of_lt hD)] at hv
          have hdv : (n : ℝ) * (L.B - τ L) ≤ δ - v := by
            rw [Nat.cast_succ] at hδ; linarith [hv.2]
          have ihv := phys_saturation L hL n (δ - v) hdv
          rw [ihv.1, ihv.2]; ring
        rw [hc]
        have hf : Continuous (fun v => L.f (τ L + v)) := hL.f_cont.comp (continuous_const.add continuous_id)
        have hB : τ L + (L.B - τ L) = L.B := by ring
        have hadd : (∫ v in (0 : ℝ)..(L.B - τ L),
              (((n : ℝ) * (meanVal L - L.p)) * L.f (τ L + v) + (L.c + v) * L.f (τ L + v))) =
            (∫ v in (0 : ℝ)..(L.B - τ L), ((n : ℝ) * (meanVal L - L.p)) * L.f (τ L + v)) +
            (∫ v in (0 : ℝ)..(L.B - τ L), (L.c + v) * L.f (τ L + v)) :=
          intervalIntegral.integral_add
            ((continuous_const.mul hf).intervalIntegrable _ _)
            (((continuous_const.add continuous_id).mul hf).intervalIntegrable _ _)
        rw [hadd, intervalIntegral.integral_const_mul,
          hL.integral_f_shift (le_of_lt hD) le_rfl, tail_excess_eq L hL, hB, hL.F_B]
      constructor
      · simp only [physMass, hmin, ih_at_δ.1, mul_one, hM_int]; ring
      · simp only [physExcess, hmin, ih_at_δ.2, hE_int, Nat.cast_succ]; ring

theorem general_verrecchia_slope_and_silence_equilibrium
    (L : IIDData) (hL : IsValidIID L) (n : ℕ) :
    (∀ (x : Fin n → ℝ) (δ : ℝ), 0 ≤ δ →
      (SilencePrefers L n x ((n : ℝ) * L.p + δ) ↔ excessSum L n x ≤ δ)) ∧
    (∀ δ ≤ L.B - τ L, normNumerator L n δ / normMass L n δ = phi L n δ) ∧
    phi L n 0 = 0 ∧
    HasDerivAt (phi L n) (gamma L n) 0 ∧
    HasDerivAt (fun δ => normNumerator L n δ / normMass L n δ) (gamma L n) 0 ∧
    (1 ≤ n → phi L n ((n : ℝ) * (L.B - L.p)) < (n : ℝ) * (L.B - L.p)) ∧
    (1 ≤ n → 1 < gamma L n →
      ∃ δ : ℝ, 0 < δ ∧ δ < (n : ℝ) * (L.B - L.p) ∧
        IsSilenceEquilibrium L n ((n : ℝ) * L.p + δ)) := by
  have hphi0 := phi_zero L hL n
  have hderiv := phi_hasDerivAt_zero L hL n
  have hnorm_eq : ∀ δ ≤ L.B - τ L, normNumerator L n δ / normMass L n δ = phi L n δ :=
    fun δ hδ => norm_ratio_eq_phi L hL n hδ
  have hnorm_deriv : HasDerivAt (fun δ => normNumerator L n δ / normMass L n δ) (gamma L n) 0 := by
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hL.D_pos] with δ hδ
    exact hnorm_eq δ (le_of_lt hδ)
  have hend : 1 ≤ n → phi L n ((n : ℝ) * (L.B - L.p)) < (n : ℝ) * (L.B - L.p) := by
    intro hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    have hsat : (n : ℝ) * (L.B - τ L) ≤ (n : ℝ) * (L.B - L.p) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hn_pos)
      simp only [τ]; linarith [hL.c_pos]
    obtain ⟨hM, hE⟩ := phys_saturation L hL n ((n : ℝ) * (L.B - L.p)) hsat
    rw [phi, hE, hM, div_one]
    have hmu := meanVal_lt_B L hL
    nlinarith
  refine ⟨fun x δ hδ => silencePrefers_iff_excessSum_le L n x δ hδ,
    hnorm_eq, hphi0, hderiv, hnorm_deriv, hend, fun hn hγ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hBp_pos : 0 < L.B - L.p := by
    have := hL.tau_lt_B; simp only [τ] at this; linarith [hL.c_pos]
  set δ₂ : ℝ := (n : ℝ) * (L.B - L.p)
  have hδ₂_pos : 0 < δ₂ := mul_pos hn_pos hBp_pos
  let g : ℝ → ℝ := fun δ => phi L n δ - δ
  have hg_deriv : HasDerivAt g (gamma L n - 1) 0 := hderiv.sub (hasDerivAt_id 0)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
  simp only [g, zero_add, hphi0, sub_zero, smul_eq_mul] at hslope
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d⁻¹ * (phi L n d - d) :=
    (hslope.mono_left hright).eventually (Ioi_mem_nhds (sub_pos.mpr hγ))
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < δ₂ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₂_pos)
  have hpositive : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d :=
    self_mem_nhdsWithin
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hpos_slope⟩ :=
    (hpositive.and (hsmall.and hpos)).exists
  have hg_pos : 0 < g δ₁ := by
    have := mul_pos hδ₁_pos hpos_slope
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ₁_pos), one_mul] at this
  have hg_neg : g δ₂ < 0 := sub_neg.mpr (hend hn)
  have hg_cont : ContinuousOn g (Set.Icc δ₁ δ₂) := by
    have hc := (phi_continuousOn L hL n).mono
      (show Set.Icc δ₁ δ₂ ⊆ Set.Ici (0 : ℝ) from
        fun _ hx => hδ₁_pos.le.trans hx.1)
    exact hc.sub continuousOn_id
  obtain ⟨δ, hδ_mem, hδ_root⟩ :=
    intermediate_value_Icc' (le_of_lt hδ₁_lt) hg_cont ⟨le_of_lt hg_neg, le_of_lt hg_pos⟩
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₁_pos hδ_mem.1
  have hδ_lt : δ < δ₂ := lt_of_le_of_ne hδ_mem.2 fun heq => by
    rw [heq] at hδ_root
    exact hg_neg.ne hδ_root
  have hfix : phi L n δ = δ := sub_eq_zero.mp hδ_root
  exact ⟨δ, hδ_pos, hδ_lt, (silence_equilibrium_iff L n hδ_pos.le).2 hfix⟩

/-! #### 6. Non-Vacuity Concrete Law Witnesses (`uniformLaw` & `linearLaw`) -/

def uniformLaw : IIDData where
  B := 6
  p := 1
  c := 1
  f := fun _ => (1 : ℝ) / 6
  F := fun x => x / 6

lemma uniformLaw_isValidIID : IsValidIID uniformLaw ∧ 1 < gamma uniformLaw 3 := by
  constructor
  · refine ⟨by norm_num [uniformLaw], by norm_num [uniformLaw], by norm_num [uniformLaw, τ],
      by norm_num [uniformLaw], by norm_num [uniformLaw], by norm_num [uniformLaw, τ],
      continuous_const, fun _ _ => by norm_num [uniformLaw],
      fun x _ => by simpa [uniformLaw] using (hasDerivAt_id x).div_const (6 : ℝ), ?_⟩
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (τ uniformLaw),
        HasDerivAt (fun u => (u ^ 2 / 2 - u) / 6) ((x - 1) * (1 / 6)) x := fun x _ => by
      have h := (((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub (hasDerivAt_id x)).div_const (6 : ℝ)
      convert h using 1; norm_num; ring
    have hint : IntervalIntegrable (fun x : ℝ => (x - 1) * (1 / 6)) volume 0 (τ uniformLaw) :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
    simp only [uniformLaw, τ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uniformLaw, τ] using hder)
      (by simpa [uniformLaw, τ] using hint)]
    norm_num
  · norm_num [gamma, uniformLaw, τ]

def linearLaw : IIDData where
  B := 6
  p := 2
  c := 1
  f := fun x => x / 18
  F := fun x => x ^ 2 / 36

lemma linearLaw_isValidIID : IsValidIID linearLaw ∧ 1 < gamma linearLaw 2 := by
  constructor
  · refine ⟨by norm_num [linearLaw], by norm_num [linearLaw], by norm_num [linearLaw, τ],
      by norm_num [linearLaw], by norm_num [linearLaw], by norm_num [linearLaw, τ],
      continuous_id.div_const 18,
      fun x hx => by
        change 0 ≤ x / 18
        exact div_nonneg hx.1 (by norm_num),
      fun x _ => by
        change HasDerivAt (fun u : ℝ => u ^ 2 / 36) (x / 18) x
        have h := (hasDerivAt_pow 2 x).div_const (36 : ℝ)
        convert h using 1 <;> norm_num <;> ring, ?_⟩
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (τ linearLaw),
        HasDerivAt (fun u => (u ^ 3 / 3 - u ^ 2) / 18) ((x - 2) * (x / 18)) x := fun x _ => by
      have h := (((hasDerivAt_pow 3 x).div_const (3 : ℝ)).sub
        (hasDerivAt_pow 2 x)).div_const (18 : ℝ)
      convert h using 1 <;> norm_num <;> ring
    have hint : IntervalIntegrable (fun x : ℝ => (x - 2) * (x / 18)) volume 0 (τ linearLaw) :=
      ((continuous_id.sub continuous_const).mul (continuous_id.div_const 18)).intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..τ linearLaw, (x - 2) * (x / 18)) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    norm_num [linearLaw, τ]
  · norm_num [gamma, linearLaw, τ]

/-! ### Part B: Unified Single-Game 2^[2] Farrell Neologism Failure & 2-Item Menu Resolution -/

section PartB
open Classical

@[simp] private lemma fin3_val_zero : (0 : Fin 3).val = 0 := rfl
@[simp] private lemma fin3_val_one : (1 : Fin 3).val = 1 := rfl
@[simp] private lemma fin3_val_two : (2 : Fin 3).val = 2 := rfl
@[simp] private lemma fin2_val_zero : (0 : Fin 2).val = 0 := rfl
@[simp] private lemma fin2_val_one : (1 : Fin 2).val = 1 := rfl

inductive Mask : Type
  | empty | attr1 | attr2 | both
  deriving DecidableEq, Repr

instance : Fintype Mask where
  elems := {.empty, .attr1, .attr2, .both}
  complete m := by cases m <;> simp

structure TwoAttrGame (Θ : Type*) [Fintype Θ] [DecidableEq Θ] where
  weight : Θ → ℝ
  weight_pos : ∀ t, 0 < weight t
  val1 : Θ → ℝ
  val2 : Θ → ℝ
  cost1 : Θ → ℝ
  cost2 : Θ → ℝ

def TwoAttrGame.totalVal {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (t : Θ) : ℝ := G.val1 t + G.val2 t

def TwoAttrGame.cost {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (t : Θ) : Mask → ℝ
  | .empty => 0
  | .attr1 => G.cost1 t
  | .attr2 => G.cost2 t
  | .both  => G.cost1 t + G.cost2 t

def TwoAttrGame.cert {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (t : Θ) : Mask → Option ℝ × Option ℝ
  | .empty => (none, none)
  | .attr1 => (some (G.val1 t), none)
  | .attr2 => (none, some (G.val2 t))
  | .both  => (some (G.val1 t), some (G.val2 t))

def TwoAttrGame.payoff {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (P : Mask → Option ℝ × Option ℝ → ℝ) (t : Θ) (m : Mask) : ℝ :=
  P m (G.cert t m) - G.cost t m

structure IsStrictPBE {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (σ : Θ → Mask) (P : Mask → Option ℝ × Option ℝ → ℝ) : Prop where
  sender_opt : ∀ t m, m ≠ σ t → G.payoff P t m < G.payoff P t (σ t)
  on_path_bayes : ∀ (m : Mask) (c : Option ℝ × Option ℝ),
    let pool := Finset.univ.filter (fun t => σ t = m ∧ G.cert t m = c)
    pool.Nonempty → ∑ t ∈ pool, G.weight t * (P m c - G.totalVal t) = 0
  supported_beliefs : ∀ (m : Mask) (c : Option ℝ × Option ℝ),
    (∃ t, G.cert t m = c) →
    ∃ I : Finset Θ, I.Nonempty ∧ (∀ t ∈ I, G.cert t m = c) ∧
      ∑ t ∈ I, G.weight t * (P m c - G.totalVal t) = 0

def IsCredibleNeologism {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (U_base : Θ → ℝ)
    (m : Mask) (c : Option ℝ × Option ℝ) (p : ℝ) (I : Finset Θ) : Prop :=
  I.Nonempty ∧
  (∀ t ∈ I, G.cert t m = c) ∧
  (∀ t ∈ I, U_base t ≤ p - G.cost t m) ∧
  (∀ t : Θ, G.cert t m = c → U_base t < p - G.cost t m → t ∈ I) ∧
  (∃ t ∈ I, U_base t < p - G.cost t m) ∧
  0 ≤ ∑ t ∈ I, G.weight t * (G.totalVal t - p)

abbrev CarbonType := Fin 3 × Fin 2

def carbonGame (a c₂ : ℝ) (ha1 : a ≤ 1) : TwoAttrGame CarbonType where
  weight t := if t.2.val = 0 then (63 : ℝ) / 20 else (137 : ℝ) / 20 - a
  weight_pos t := by rcases t with ⟨i, j⟩; fin_cases j <;> simp <;> linarith
  val1 t := if t.1.val = 0 then 9 else 11
  val2 t := if t.2.val = 0 then a else 10
  cost1 t := if t.1.val = 0 then 100 else if t.1.val = 1 then 4 else (1 : ℝ) / 2
  cost2 _ := c₂

def carbonBaseStrat (t : CarbonType) : Mask :=
  if t.1.val = 2 then
    if t.2.val = 0 then .attr1 else .both
  else
    if t.2.val = 0 then .empty else .attr2

def carbonMenuStrat (t : CarbonType) : Mask :=
  if t.1.val = 2 then .attr1 else .empty

def carbonBasePrice (a : ℝ) : Mask → Option ℝ × Option ℝ → ℝ
  | .empty, _ => 10 + a
  | .attr1, (some v1, _) => v1 + a
  | .attr1, (none, _) => 10 + a
  | .attr2, (_, some v2) => 10 + v2
  | .attr2, (_, none) => 10 + a
  | .both, (some v1, some v2) => v1 + v2
  | .both, _ => 10 + a

def carbonMenuPrice : Mask → Option ℝ × Option ℝ → ℝ
  | .empty, _ => 10 + (137 : ℝ) / 20
  | .attr1, (some v1, _) => v1 + (137 : ℝ) / 20
  | .attr1, (none, _) => 10 + (137 : ℝ) / 20
  | .attr2, (_, some v2) => 10 + v2
  | .attr2, (_, none) => 10 + (137 : ℝ) / 20
  | .both, (some v1, some v2) => v1 + v2
  | .both, _ => 10 + (137 : ℝ) / 20

lemma sum_eq_sum_ite_carbon (I : Finset CarbonType) (f : CarbonType → ℝ) :
    ∑ t ∈ I, f t =
      (if ((0 : Fin 3), (0 : Fin 2)) ∈ I then f (0, 0) else 0) +
      (if ((0 : Fin 3), (1 : Fin 2)) ∈ I then f (0, 1) else 0) +
      (if ((1 : Fin 3), (0 : Fin 2)) ∈ I then f (1, 0) else 0) +
      (if ((1 : Fin 3), (1 : Fin 2)) ∈ I then f (1, 1) else 0) +
      (if ((2 : Fin 3), (0 : Fin 2)) ∈ I then f (2, 0) else 0) +
      (if ((2 : Fin 3), (1 : Fin 2)) ∈ I then f (2, 1) else 0) := by
  have h1 : ∑ t ∈ I, f t = ∑ t : CarbonType, if t ∈ I then f t else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext t; simp
  rw [h1, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  ring

lemma ite_le_of_le_of_nonneg {P : Prop} [Decidable P] {x B : ℝ}
    (hx : x ≤ B) (hB : 0 ≤ B) : (if P then x else 0) ≤ B := by
  split_ifs <;> linarith

lemma sum_neg_of_forall_lt {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGame Θ) (I : Finset Θ) (p : ℝ) (hI : I.Nonempty)
    (hlt : ∀ t ∈ I, G.totalVal t < p) :
    ∑ t ∈ I, G.weight t * (G.totalVal t - p) < 0 := by
  have : ∑ t ∈ I, G.weight t * (G.totalVal t - p) < ∑ _t ∈ I, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hI fun t ht =>
      mul_neg_of_pos_of_neg (G.weight_pos t) (sub_neg.mpr (hlt t ht))
  simpa using this

lemma carbon_base_pbe (a c₂ : ℝ) (ha1 : a ≤ 1)
    (hc2_lo : (63 : ℝ) / 20 < c₂) (hc2_hi : c₂ < (199 : ℝ) / 60) :
    IsStrictPBE (carbonGame a c₂ ha1) carbonBaseStrat (carbonBasePrice a) := by
  have ha_ne : a ≠ 10 := by linarith
  have ha_ne' : (10 : ℝ) ≠ a := by linarith
  have h911 : (9 : ℝ) ≠ 11 := by norm_num
  have h119 : (11 : ℝ) ≠ 9 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro t m hne
    rcases t with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> cases m <;>
      simp [carbonGame, carbonBaseStrat, carbonBasePrice,
        TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at hne ⊢ <;> linarith
  · intro m c
    dsimp only
    rintro ⟨⟨i, j⟩, ht⟩
    obtain ⟨_, hm, hc⟩ := Finset.mem_filter.mp ht
    subst m
    subst c
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [carbonGame, carbonBaseStrat, carbonBasePrice,
        TwoAttrGame.cert, TwoAttrGame.totalVal, ha_ne, ha_ne', h911, h119] <;>
      norm_num <;> ring
  · rintro m c ⟨⟨i, j⟩, hc⟩
    subst c
    cases m
    · refine ⟨{(0, 0), (1, 0)}, by simp, ?_, ?_⟩
      · intro t _
        rfl
      · norm_num [carbonGame, carbonBasePrice, TwoAttrGame.cert,
          TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(i, 0)}, by simp, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
        rfl
      · simp [carbonGame, carbonBasePrice, TwoAttrGame.cert,
          TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(0, j), (1, j)}, by simp, ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> rfl
      · fin_cases j <;>
          norm_num [carbonGame, carbonBasePrice, TwoAttrGame.cert,
            TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(i, j)}, by simp, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
      · simp [carbonGame, carbonBasePrice, TwoAttrGame.cert,
          TwoAttrGame.totalVal] <;> ring

lemma carbon_menu_pbe (a c₂ : ℝ) (ha1 : a ≤ 1)
    (hc2_lo : (63 : ℝ) / 20 < c₂) :
    IsStrictPBE (carbonGame a c₂ ha1) carbonMenuStrat carbonMenuPrice := by
  have h911 : (9 : ℝ) ≠ 11 := by norm_num
  have h119 : (11 : ℝ) ≠ 9 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro t m hne
    rcases t with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> cases m <;>
      simp [carbonGame, carbonMenuStrat, carbonMenuPrice,
        TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at hne ⊢ <;> linarith
  · intro m c
    dsimp only
    rintro ⟨⟨i, j⟩, ht⟩
    obtain ⟨_, hm, hc⟩ := Finset.mem_filter.mp ht
    subst m
    subst c
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [carbonGame, carbonMenuStrat, carbonMenuPrice,
        TwoAttrGame.cert, TwoAttrGame.totalVal, h911, h119] <;>
      norm_num <;> ring
  · rintro m c ⟨⟨i, j⟩, hc⟩
    subst c
    cases m
    · refine ⟨{(0, 0), (1, 0), (0, 1), (1, 1)}, by simp, ?_, ?_⟩
      · intro t _
        rfl
      · norm_num [carbonGame, carbonMenuPrice, TwoAttrGame.cert,
          TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(i, 0), (i, 1)}, by simp, ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> rfl
      · fin_cases i <;>
          norm_num [carbonGame, carbonMenuPrice, TwoAttrGame.cert,
            TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(0, j), (1, j)}, by simp, ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> rfl
      · fin_cases j <;>
          norm_num [carbonGame, carbonMenuPrice, TwoAttrGame.cert,
            TwoAttrGame.totalVal] <;> ring
    · refine ⟨{(i, j)}, by simp, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
      · simp [carbonGame, carbonMenuPrice, TwoAttrGame.cert,
          TwoAttrGame.totalVal] <;> ring

lemma carbon_no_neologism (a c₂ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc2_lo : (63 : ℝ) / 20 < c₂) (hc2_hi : c₂ < (199 : ℝ) / 60)
    (m : Mask) (c : Option ℝ × Option ℝ) (p : ℝ) (I : Finset CarbonType) :
    ¬ IsCredibleNeologism (carbonGame a c₂ ha1)
      (fun t => (carbonGame a c₂ ha1).payoff (carbonBasePrice a) t (carbonBaseStrat t)) m c p I := by
  intro ⟨hIne, hcert, hweak, hstrict, ⟨t₁, ht₁I, ht₁s⟩, hcred⟩
  set G := carbonGame a c₂ ha1
  have hV1 : (0 : ℝ) < (137 : ℝ) / 20 - a := by linarith
  have hc_eq : c = G.cert t₁ m := (hcert t₁ ht₁I).symm
  subst c
  have hsum_neg : ∑ t ∈ I, G.weight t * (G.totalVal t - p) < 0 := by
    cases m
    · -- Mask .empty
      have hp0 : 10 + a < p := by
        rcases t₁ with ⟨i₁, j₁⟩
        fin_cases i₁ <;> fin_cases j₁ <;>
          simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
            TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at ht₁s <;> linarith
      have h00 : ((0 : Fin 3), (0 : Fin 2)) ∈ I := hstrict (0, 0) rfl (by
        simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
      have h10 : ((1 : Fin 3), (0 : Fin 2)) ∈ I := hstrict (1, 0) rfl (by
        simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
      rw [sum_eq_sum_ite_carbon]
      simp only [if_pos h00, if_pos h10]
      by_cases hp1 : p < 20 - c₂
      · have h01 : ((0 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
          have := hweak _ hm; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
        have h11 : ((1 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
          have := hweak _ hm; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
        have h21 : ((2 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
          have := hweak _ hm; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
        simp only [if_neg h01, if_neg h11, if_neg h21, add_zero]
        by_cases h20 : ((2 : Fin 3), (0 : Fin 2)) ∈ I
        · have hp20 : (21 : ℝ) / 2 + a ≤ p := by
            have := hweak _ h20; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
          simp only [if_pos h20, G, carbonGame, TwoAttrGame.totalVal]
          norm_num; linarith
        · simp only [if_neg h20, G, carbonGame, TwoAttrGame.totalVal]
          norm_num; linarith
      · have hp1 : 20 - c₂ ≤ p := le_of_not_gt hp1
        have h20 : ((2 : Fin 3), (0 : Fin 2)) ∈ I := hstrict (2, 0) rfl (by
          simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
        simp only [if_pos h20]
        by_cases hp2 : p < (41 : ℝ) / 2 - c₂
        · have h21 : ((2 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
            have := hweak _ hm; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
          simp only [if_neg h21, add_zero]
          have hb01 : (if ((0 : Fin 3), (1 : Fin 2)) ∈ I
              then G.weight (0, 1) * (G.totalVal (0, 1) - p) else 0) ≤
              ((137 : ℝ) / 20 - a) * (c₂ - 1) := by
            refine ite_le_of_le_of_nonneg ?_ (mul_nonneg (le_of_lt hV1) (by linarith))
            simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
          have hb11 : (if ((1 : Fin 3), (1 : Fin 2)) ∈ I
              then G.weight (1, 1) * (G.totalVal (1, 1) - p) else 0) ≤
              ((137 : ℝ) / 20 - a) * (c₂ + 1) := by
            refine ite_le_of_le_of_nonneg ?_ (mul_nonneg (le_of_lt hV1) (by linarith))
            simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
          have hcore : G.weight (0, 0) * (G.totalVal (0, 0) - p) +
              G.weight (1, 0) * (G.totalVal (1, 0) - p) +
              G.weight (2, 0) * (G.totalVal (2, 0) - p) ≤
              ((63 : ℝ) / 20) * (3 * a - 29 + 3 * c₂) := by
            simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; linarith
          nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ c₂)]
        · have hp2 : (41 : ℝ) / 2 - c₂ ≤ p := le_of_not_gt hp2
          have hpw := mul_nonneg hV1.le (sub_nonneg.mpr hp2)
          have hpl := mul_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 20)
            (sub_nonneg.mpr hp2)
          have h01 : ((0 : Fin 3), (1 : Fin 2)) ∈ I := hstrict (0, 1) rfl (by
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
          have h11 : ((1 : Fin 3), (1 : Fin 2)) ∈ I := hstrict (1, 1) rfl (by
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
          simp only [if_pos h01, if_pos h11]
          have hb21 : (if ((2 : Fin 3), (1 : Fin 2)) ∈ I
              then G.weight (2, 1) * (G.totalVal (2, 1) - p) else 0) ≤
              ((137 : ℝ) / 20 - a) * (c₂ + 1 / 2) := by
            refine ite_le_of_le_of_nonneg ?_ (mul_nonneg (le_of_lt hV1) (by linarith))
            simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
          have hcore : G.weight (0, 0) * (G.totalVal (0, 0) - p) +
              G.weight (0, 1) * (G.totalVal (0, 1) - p) +
              G.weight (1, 0) * (G.totalVal (1, 0) - p) +
              G.weight (1, 1) * (G.totalVal (1, 1) - p) +
              G.weight (2, 0) * (G.totalVal (2, 0) - p) ≤
              ((63 : ℝ) / 20) * (3 * a - 61 / 2 + 3 * c₂) +
              ((137 : ℝ) / 20 - a) * (2 * c₂ - 1) := by
            simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
          have hfac : ((63 : ℝ) / 20) * (3 * a - 61 / 2 + 3 * c₂) +
              ((137 : ℝ) / 20 - a) * (2 * c₂ - 1) +
              ((137 : ℝ) / 20 - a) * (c₂ + 1 / 2) =
              3 * (10 - a) * (c₂ - 199 / 60) := by ring
          have hneg : 3 * (10 - a) * (c₂ - 199 / 60) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith
    · -- Mask .attr1
      rcases t₁ with ⟨i₁, j₁⟩
      by_cases hi₁ : i₁.val = 0
      · refine sum_neg_of_forall_lt G I p hIne fun t ht => ?_
        have hp_hi : 100 < p := by
          fin_cases i₁ <;> fin_cases j₁ <;>
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
              TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at hi₁ ht₁s <;> linarith
        rcases t with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp [G, carbonGame, TwoAttrGame.totalVal] <;> linarith
      · have hi₁0 : i₁ ≠ 0 := fun h => hi₁ (by subst h; rfl)
        have h00 : ((0 : Fin 3), (0 : Fin 2)) ∉ I := fun hm => by
          have h := hcert _ hm
          simp [G, carbonGame, TwoAttrGame.cert, hi₁, hi₁0] at h
        have h01 : ((0 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
          have h := hcert _ hm
          simp [G, carbonGame, TwoAttrGame.cert, hi₁, hi₁0] at h
        have hp0 : 11 + a < p := by
          fin_cases i₁ <;> fin_cases j₁ <;>
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
              TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at hi₁ ht₁s <;> linarith
        by_cases hp1 : p < 21 - c₂
        · refine sum_neg_of_forall_lt G I p hIne fun t ht => ?_
          rcases t with ⟨i, j⟩
          fin_cases i <;> fin_cases j
          · exact absurd ht h00
          · exact absurd ht h01
          · simp [G, carbonGame, TwoAttrGame.totalVal]; linarith
          · have := hweak _ ht; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
          · simp [G, carbonGame, TwoAttrGame.totalVal]; linarith
          · have := hweak _ ht; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
        · have hp1 : 21 - c₂ ≤ p := le_of_not_gt hp1
          have hpw := mul_nonneg hV1.le (sub_nonneg.mpr hp1)
          have h10 : ((1 : Fin 3), (0 : Fin 2)) ∈ I := hstrict (1, 0)
            (by simp [G, carbonGame, TwoAttrGame.cert, hi₁, hi₁0])
            (by simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
          have h20 : ((2 : Fin 3), (0 : Fin 2)) ∈ I := hstrict (2, 0)
            (by simp [G, carbonGame, TwoAttrGame.cert, hi₁, hi₁0])
            (by simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
          rw [sum_eq_sum_ite_carbon]
          simp only [if_neg h00, if_neg h01, if_pos h10, if_pos h20, zero_add]
          by_cases hp2 : p < 24 - c₂
          · have h11 : ((1 : Fin 3), (1 : Fin 2)) ∉ I := fun hm => by
              have := hweak _ hm; simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this; linarith
            simp only [if_neg h11, add_zero]
            have hb21 : (if ((2 : Fin 3), (1 : Fin 2)) ∈ I
                then G.weight (2, 1) * (G.totalVal (2, 1) - p) else 0) ≤
                ((137 : ℝ) / 20 - a) * c₂ := by
              refine ite_le_of_le_of_nonneg ?_ (mul_nonneg (le_of_lt hV1) (by linarith))
              simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
            have hcore : G.weight (1, 0) * (G.totalVal (1, 0) - p) +
                G.weight (2, 0) * (G.totalVal (2, 0) - p) ≤
                2 * ((63 : ℝ) / 20) * (a - 10 + c₂) := by
              simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; linarith
            nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ c₂)]
          · have hp2 : 24 - c₂ ≤ p := le_of_not_gt hp2
            have hpw' := mul_nonneg hV1.le (sub_nonneg.mpr hp2)
            have h21 : ((2 : Fin 3), (1 : Fin 2)) ∈ I := hstrict (2, 1)
              (by simp [G, carbonGame, TwoAttrGame.cert, hi₁, hi₁0])
              (by simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
            simp only [if_pos h21]
            have hb11 : (if ((1 : Fin 3), (1 : Fin 2)) ∈ I
                then G.weight (1, 1) * (G.totalVal (1, 1) - p) else 0) ≤
                ((137 : ℝ) / 20 - a) * (c₂ - 3) := by
              refine ite_le_of_le_of_nonneg ?_ (mul_nonneg (le_of_lt hV1) (by linarith))
              simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
            have hcore : G.weight (1, 0) * (G.totalVal (1, 0) - p) +
                G.weight (2, 0) * (G.totalVal (2, 0) - p) +
                G.weight (2, 1) * (G.totalVal (2, 1) - p) ≤
                2 * ((63 : ℝ) / 20) * (a - 13 + c₂) + ((137 : ℝ) / 20 - a) * (c₂ - 3) := by
              simp only [G, carbonGame, TwoAttrGame.totalVal]; norm_num; nlinarith
            nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ c₂ - 3)]
    · -- Mask .attr2
      rcases t₁ with ⟨i₁, j₁⟩
      fin_cases j₁
      · refine sum_neg_of_forall_lt G I p hIne fun t ht => ?_
        have hp_hi : 10 + a + c₂ < p := by
          fin_cases i₁ <;>
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
              TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at ht₁s <;> linarith
        have htj : t.2.val = 0 := by
          have := hcert t ht
          rcases t with ⟨i, j⟩; fin_cases j
          · rfl
          · simp [G, carbonGame, TwoAttrGame.cert] at this; linarith
        rcases t with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [G, carbonGame, TwoAttrGame.totalVal] at htj ⊢ <;> linarith
      · have hp20 : 20 < p := by
          fin_cases i₁ <;>
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
              TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at ht₁s <;> linarith
        have h00 : ((0 : Fin 3), (0 : Fin 2)) ∉ I := fun hm => by
          have := hcert _ hm; simp [G, carbonGame, TwoAttrGame.cert] at this; linarith
        have h10 : ((1 : Fin 3), (0 : Fin 2)) ∉ I := fun hm => by
          have := hcert _ hm; simp [G, carbonGame, TwoAttrGame.cert] at this; linarith
        have h20 : ((2 : Fin 3), (0 : Fin 2)) ∉ I := fun hm => by
          have := hcert _ hm; simp [G, carbonGame, TwoAttrGame.cert] at this; linarith
        have h01 : ((0 : Fin 3), (1 : Fin 2)) ∈ I := hstrict (0, 1)
          (by simp [G, carbonGame, TwoAttrGame.cert])
          (by simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
        have h11 : ((1 : Fin 3), (1 : Fin 2)) ∈ I := hstrict (1, 1)
          (by simp [G, carbonGame, TwoAttrGame.cert])
          (by simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost]; linarith)
        rw [sum_eq_sum_ite_carbon]
        simp only [if_neg h00, if_neg h10, if_neg h20, if_pos h01, if_pos h11, zero_add, add_zero]
        by_cases h21 : ((2 : Fin 3), (1 : Fin 2)) ∈ I
        · have hp41 : (41 : ℝ) / 2 ≤ p := by
            have := hweak _ h21
            simp [G, carbonGame, carbonBaseStrat, carbonBasePrice, TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] at this
            linarith
          have hprod := mul_nonneg hV1.le (sub_nonneg.mpr hp41)
          simp only [if_pos h21, G, carbonGame, TwoAttrGame.totalVal]
          norm_num <;> linarith only [hprod, hV1]
        · have hprod := mul_pos hV1 (sub_pos.mpr hp20)
          simp only [if_neg h21, add_zero, G, carbonGame, TwoAttrGame.totalVal]
          norm_num <;> linarith only [hprod]
    · -- Mask .both
      refine sum_neg_of_forall_lt G I p hIne fun t ht => ?_
      have hv_eq : G.totalVal t = G.totalVal t₁ := by
        have hc := hcert t ht
        simp only [TwoAttrGame.cert, Prod.mk.injEq, Option.some.injEq] at hc
        simp only [TwoAttrGame.totalVal, hc.1, hc.2]
      have hbase_ge : G.totalVal t₁ - G.cost t₁ .both ≤
          G.payoff (carbonBasePrice a) t₁ (carbonBaseStrat t₁) := by
        rcases t₁ with ⟨i₁, j₁⟩
        fin_cases i₁ <;> fin_cases j₁ <;>
          simp [G, carbonGame, carbonBaseStrat, carbonBasePrice,
            TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost, TwoAttrGame.totalVal] <;> linarith
      linarith
  exact (not_lt_of_ge hcred) hsum_neg

theorem unified_carbon_single_game_neologism_and_menu_resolution
    (a c₂ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc2_lo : (63 : ℝ) / 20 < c₂) (hc2_hi : c₂ < (199 : ℝ) / 60) :
    let G := carbonGame a c₂ ha1
    let P_base := carbonBasePrice a
    let P_menu := carbonMenuPrice
    IsStrictPBE G carbonBaseStrat P_base ∧
    (∀ m : Mask, ∃ t, carbonBaseStrat t = m) ∧
    (∀ (m : Mask) (c : Option ℝ × Option ℝ) (p : ℝ) (I : Finset CarbonType),
      ¬ IsCredibleNeologism G (fun t => G.payoff P_base t (carbonBaseStrat t)) m c p I) ∧
    (∀ t, carbonMenuStrat t = .empty ∨ carbonMenuStrat t = .attr1) ∧
    IsStrictPBE G carbonMenuStrat P_menu ∧
    (∀ t, G.payoff P_base t (carbonBaseStrat t) < G.payoff P_menu t (carbonMenuStrat t)) ∧
    (∑ t : CarbonType, G.weight t * G.payoff P_base t (carbonBaseStrat t) <
     ∑ t : CarbonType, G.weight t * G.payoff P_menu t (carbonMenuStrat t)) := by
  have hgain : ∀ t : CarbonType,
      (carbonGame a c₂ ha1).payoff (carbonBasePrice a) t (carbonBaseStrat t) <
      (carbonGame a c₂ ha1).payoff carbonMenuPrice t (carbonMenuStrat t) := by
    intro t; rcases t with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [carbonGame, carbonBaseStrat, carbonMenuStrat, carbonBasePrice, carbonMenuPrice,
        TwoAttrGame.payoff, TwoAttrGame.cert, TwoAttrGame.cost] <;> linarith
  refine ⟨carbon_base_pbe a c₂ ha1 hc2_lo hc2_hi, ?_,
    carbon_no_neologism a c₂ ha0 ha1 hc2_lo hc2_hi, ?_,
    carbon_menu_pbe a c₂ ha1 hc2_lo, hgain, ?_⟩
  · intro m; cases m
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(2, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(2, 1), rfl⟩
  · intro t; unfold carbonMenuStrat; split_ifs <;> simp
  · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ =>
      mul_lt_mul_of_pos_left (hgain t) ((carbonGame a c₂ ha1).weight_pos t)

end PartB

end VerrecchiaPalomarUpgrade

end
