module

public import MultiattrDisclosure.Defs
public import MultiattrDisclosure.Core

@[expose] public section

namespace MultiattrDisclosure

open scoped BigOperators Classical

theorem hard_disclosure_optimal_and_silence {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (d : ℝ) (hd : 0 ≤ d) :
    (∀ s : Finset I, payoff w d s ≤ payoff w d (choice w d) ∧
      (payoff w d s = payoff w d (choice w d) → s.card ≤ (choice w d).card)) ∧
    (choice w d = ∅ ↔ (∀ i, w i < 0) ∨ gain w < d) :=
  ⟨fun s => Core.T2.hard_optimal w d hd s, Core.T2.silence_iff w d⟩

theorem two_channel_covariance_nonneg {J : Type} [Fintype J]
    (w f g j : J → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hc : ∀ i, f i * g i ≤ j i) (hord : ∀ i k, 0 ≤ (f i - f k) * (g i - g k)) :
    0 ≤ avg w j - avg w f * avg w g ∧
    (0 < avg w j - avg w f * avg w g ↔
      0 < avg w (fun i => j i - f i * g i) ∨
      0 < avg w (fun i => f i * g i) - avg w f * avg w g) :=
  Core.T2.covariance_two_channels w f g j hw h1 hc hord

theorem verrecchia_dimensional_phase_transition :
    (∀ t : ℝ, 0 < t → NU2 t < t * MU2 t) ∧
    (∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧ PU3 t = 0 ∧ NU3 t = t * MU3 t ∧
      ∀ y : ℝ, 0 < y → PU3 y = 0 → y = t) ∧
    (∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧ PL2 t = 0 ∧
      ∀ y : ℝ, 0 < y → PL2 y = 0 → y = t) := by
  refine ⟨Core.T3.uniform_two_negative, ?_, ?_⟩
  · obtain ⟨t, h1, h2, h0⟩ := Core.T3.uniform_three_bracket
    have hpos : 0 < t := by linarith
    have hres := Core.T3.uniform_three_residual t
    have hnu : NU3 t = t * MU3 t := by
      change Core.T3.NU3 t = t * Core.T3.MU3 t
      rw [show Core.T3.PU3 t = 0 from h0] at hres
      linarith
    refine ⟨t, h1, h2, h0, hnu, ?_⟩
    intro y hy hy0
    exact Core.T3.unique_positive_root Core.T3.PU3 Core.T3.PU3_strict y t hy hpos hy0 h0
  · obtain ⟨t, h1, h2, h0⟩ := Core.T3.linear_two_bracket
    have hpos : 0 < t := by linarith
    refine ⟨t, h1, h2, h0, ?_⟩
    intro y hy hy0
    exact Core.T3.unique_positive_root Core.T3.PL2 Core.T3.PL2_strict y t hy hpos hy0 h0

theorem single_neologism_failure_on_hypercube :
    5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
    (∀ Q : ℝ, 0 < silenceMass 1 (13 / 20) Q →
      silenceNumerator 1 (13 / 20) Q / silenceMass 1 (13 / 20) Q - Q < 0) ∧
    (∀ Q : ℝ, 0 < silenceMass 0 (137 / 200) Q →
      silenceNumerator 0 (137 / 200) Q / silenceMass 0 (137 / 200) Q - Q < 0) :=
  ⟨Core.T4.p_equation, Core.T4.carbon_A_silence, Core.T4.carbon_zero_silence⟩

theorem menu_neologism_pool_equality_and_bayes {Θ S : Type}
    (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S) (mean : Set Θ → ℝ)
    (hdom : ∀ s, A s ≤ B s)
    (ha : ∀ t, Optimal A (C t) (a t))
    (hb : ∀ t, Optimal B (C t) (b t))
    (hnt : ∀ t, NoBoundaryTie A B (C t) (b t))
    (s : S) (hs : Improves A B s)
    (hprice : mean (Pool b s) = B s) :
    StrictPool A B C a b s = Pool b s ∧
    mean (StrictPool A B C a b s) = B s :=
  ⟨Core.T5.pool_equality A B C a b hdom ha hb hnt s hs,
   Core.T5.menu_bayes A B C a b mean hdom ha hb hnt s hs hprice⟩

end MultiattrDisclosure
