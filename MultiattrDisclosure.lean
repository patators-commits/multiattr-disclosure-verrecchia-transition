module

public import MultiattrDisclosure.Defs
public import MultiattrDisclosure.Core

@[expose] public section

namespace MultiattrDisclosure

open MeasureTheory
open scoped BigOperators Classical

/-! ### Bridges to `MultiattrDisclosure.Core` -/

private def toCoreGame {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) : Core.T1.Game K Θ :=
  ⟨G.x, G.cost, G.weight, G.weight_pos, G.weight_sum⟩

private lemma bayes_iff_core {K : ℕ} {Θ : Type} [Fintype Θ]
    (G : Game K Θ) (P : Price K Θ) (σ : Θ → Mask K) :
    Bayes G P σ ↔ Core.T1.Bayes (toCoreGame G) P σ := by
  have hsum : ∀ t s,
      (∑ u : Θ, if σ u = s ∧ Same G s t u then G.weight u * (gameValue G u - P t s) else 0) =
      (∑ u : Θ, if σ u = s ∧ Core.T1.Same (toCoreGame G) s t u then
        (toCoreGame G).weight u * (Core.T1.value (toCoreGame G) u - P t s) else 0) := by
    intro t s
    apply Finset.sum_congr rfl
    intro u _
    have hsame : Same G s t u ↔ Core.T1.Same (toCoreGame G) s t u := Iff.rfl
    by_cases hc : σ u = s ∧ Same G s t u
    · have hc' : σ u = s ∧ Core.T1.Same (toCoreGame G) s t u := ⟨hc.1, hsame.mp hc.2⟩
      simp [hc, hc']
      rfl
    · have hc' : ¬ (σ u = s ∧ Core.T1.Same (toCoreGame G) s t u) :=
        fun h => hc ⟨h.1, hsame.mpr h.2⟩
      simp [hc, hc']
  constructor
  · intro hb t s
    rw [← hsum t s]
    exact hb t s
  · intro hb t s
    rw [hsum t s]
    exact hb t s

private lemma pbe_iff_core {K : ℕ} {Θ : Type} [Fintype Θ]
    (G : Game K Θ) (P : Price K Θ) (σ : Θ → Mask K) :
    PBE G P σ ↔ Core.T1.PBE (toCoreGame G) P σ := by
  unfold PBE Core.T1.PBE
  rw [bayes_iff_core]
  rfl

private lemma positiveMask_eq_core {I : Type} [Fintype I] (w : I → ℝ) :
    positiveMask w = Core.T2.positiveMask w := by
  ext i
  simp [positiveMask, Core.T2.positiveMask]

private lemma score_eq_core {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (s : Finset I) :
    score w s = Core.T2.score w s := by
  unfold score Core.T2.score
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

private lemma choice_eq_core {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (d : ℝ) :
    choice w d = Core.T2.choice w d := by
  unfold choice Core.T2.choice
  rw [positiveMask_eq_core]
  have hg : gain w = Core.T2.gain w := rfl
  rw [hg]

private lemma payoff_eq_core {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (d : ℝ) (s : Finset I) :
    payoff w d s = Core.T2.payoff w d s := by
  unfold payoff Core.T2.payoff
  rw [score_eq_core]

private lemma flatPrice_eq_core {I : Type} [Fintype I] [DecidableEq I]
    (x p : I → ℝ) (s : Finset I) :
    flatPrice x p s = Core.T2.flatPrice x p s := by
  unfold flatPrice Core.T2.flatPrice
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

theorem verifiable_disclosure_pbe_unraveling_and_obstructions :
    (∀ {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ),
      (∃ p : Price K Θ, Floor G p) ∧
      ∀ p : Price K Θ, Floor G p →
        ((∃ P : Price K Θ, PBE G P (fun _ => Finset.univ)) ↔ Marginal G p)) ∧
    (∀ {I : Type} [Fintype I] [DecidableEq I] (x p c : I → ℝ) (c₀ d : ℝ),
      0 ≤ d →
      (∀ s : Finset I,
        flatPrice x p s - (c₀ + ∑ i, if i ∈ s then c i else 0) =
          (∑ i, p i) - c₀ + score (fun i => x i - p i - c i) s) ∧
      (∀ s : Finset I,
        payoff (fun i => x i - p i - c i) d s ≤
          payoff (fun i => x i - p i - c i) d (choice (fun i => x i - p i - c i) d) ∧
        (payoff (fun i => x i - p i - c i) d s =
          payoff (fun i => x i - p i - c i) d (choice (fun i => x i - p i - c i) d) →
          s.card ≤ (choice (fun i => x i - p i - c i) d).card)) ∧
      (choice (fun i => x i - p i - c i) d = ∅ ↔
        (∀ i, x i - p i - c i < 0) ∨ gain (fun i => x i - p i - c i) < d)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → x + y - bundleCost x y < 4 / 5 * max x y) ∧
    ¬ ∃ s q h l : ℝ, ThreeAtomSystem s q h l := by
  refine ⟨?_, ?_, Core.T1.bundle_failure, Core.T1.three_atom_no_equilibrium⟩
  · intro K Θ _ G
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := Core.T1.floor_exists (toCoreGame G)
      exact ⟨p, ⟨hp.attained, hp.lower⟩⟩
    · intro p hp
      have hcore := Core.T1.unraveling_iff (toCoreGame G) p ⟨hp.attained, hp.lower⟩
      have hex : (∃ P : Price K Θ, PBE G P (fun _ => Finset.univ)) ↔
          (∃ P : Price K Θ, Core.T1.PBE (toCoreGame G) P (fun _ => Finset.univ)) :=
        exists_congr (fun P => pbe_iff_core G P (fun _ => Finset.univ))
      exact hex.trans hcore
  · intro I _ _ x p c c₀ d hd
    let w : I → ℝ := fun i => x i - p i - c i
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [flatPrice_eq_core, score_eq_core]
      have hcsum : (∑ i : I, if i ∈ s then c i else 0) =
          (∑ i : I, @ite ℝ (i ∈ s) (Classical.propDecidable _) (c i) 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [hi]
      convert Core.T2.flat_decomposition x p c s c₀ using 2
    · intro s
      rw [payoff_eq_core, choice_eq_core, payoff_eq_core]
      exact Core.T2.hard_optimal w d hd s
    · rw [choice_eq_core]
      exact Core.T2.silence_iff w d

/-! ### Theorem 2: Verrecchia `(K, γ₁)` Phase Transition & Shell Dichotomy -/

private def toCoreLaw {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) : Core.T3.Law Ω K :=
  ⟨L.μ, L.x, L.p, L.c, L.F, L.f, L.c_pos, L.F_pos, L.F_lt⟩

private lemma silent_eq_core {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) (δ : ℝ) :
    silent L δ = Core.T3.silent (toCoreLaw L) δ := by
  ext ω
  change choice (W L ω) δ = ∅ ↔ Core.T2.choice (Core.T3.W (toCoreLaw L) ω) δ = ∅
  rw [← choice_eq_core]
  rfl

private lemma mass_eq_core {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) (δ : ℝ) :
    mass L δ = Core.T3.mass (toCoreLaw L) δ := by
  unfold mass Core.T3.mass
  rw [silent_eq_core]
  rfl

private lemma numerator_eq_core {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) (δ : ℝ) :
    numerator L δ = Core.T3.numerator (toCoreLaw L) δ := by
  unfold numerator Core.T3.numerator
  rw [silent_eq_core]
  rfl

private lemma phi_eq_core {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) (δ : ℝ) :
    phi L δ = Core.T3.phi (toCoreLaw L) δ := by
  unfold phi Core.T3.phi
  rw [numerator_eq_core, mass_eq_core]

private lemma toCoreRegular {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) (i : Fin K) (h : Regular L i) :
    Core.T3.Regular (toCoreLaw L) i where
  mass_zero := by rw [← mass_eq_core]; exact h.mass_zero
  numerator_zero := by rw [← numerator_eq_core]; exact h.numerator_zero
  mass_deriv := by
    have hfun : Core.T3.mass (toCoreLaw L) = mass L := funext (fun δ => (mass_eq_core L δ).symm)
    rw [hfun]
    exact h.mass_deriv
  band_deriv := h.band_deriv
  remainder_deriv := by
    have hfun : (fun δ => Core.T3.numerator (toCoreLaw L) δ -
        ((K : ℝ) * (toCoreLaw L).c / (toCoreLaw L).F) * Core.T3.band (toCoreLaw L) i δ) =
        (fun δ => numerator L δ - ((K : ℝ) * L.c / L.F) * band L i δ) := by
      funext δ
      rw [← numerator_eq_core]
      rfl
    rw [hfun]
    exact h.remainder_deriv
  continuous := by
    have hfun : Core.T3.phi (toCoreLaw L) = phi L := funext (fun δ => (phi_eq_core L δ).symm)
    rw [hfun]
    exact h.continuous
  mass_pos := fun δ hδ => by rw [← mass_eq_core]; exact h.mass_pos δ hδ
  upper := by
    obtain ⟨B, hB⟩ := h.upper
    exact ⟨B, fun δ hδ => by rw [← phi_eq_core]; exact hB δ hδ⟩

private lemma toCoreShell {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (L : Law Ω K) {M N : ℝ → ℝ} {τ cap : ℝ} (h : ShellBridge L M N τ cap) :
    Core.T3.ShellBridge (toCoreLaw L) M N τ cap where
  tau_pos := h.tau_pos
  cap_pos := h.cap_pos
  mass_formula := fun t ht hc => by rw [← mass_eq_core]; exact h.mass_formula t ht hc
  numerator_formula := fun t ht hc => by rw [← numerator_eq_core]; exact h.numerator_formula t ht hc

theorem verrecchia_general_k_gamma_phase_transition_and_shell_dichotomy :
    (∀ {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (i : Fin K),
      Regular L i →
      1 < (K : ℝ) * L.c * L.f / L.F →
      ∃ δ : ℝ, 0 < δ ∧ 0 < mass L δ ∧ phi L δ = δ ∧
        numerator L δ = δ * mass L δ ∧ (K : ℝ) * L.p < bundlePrice L δ) ∧
    ((∀ k : ℕ, 1 < (k : ℝ) * (1 / 2) ↔ 3 ≤ k) ∧ (1 : ℝ) < 2 * (2 / 3)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L2 : Law Ω 2) {τ cap : ℝ},
      ShellBridge L2 MU2 NU2 τ cap →
      (∀ t, cap < t → phi L2 (τ * t) ≤ τ * cap) →
      (∀ t : ℝ, 0 < t → phi L2 (τ * t) < τ * t) ∧
      (∀ δ : ℝ, 0 < δ → phi L2 δ ≠ δ)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L3 : Law Ω 3) {τ cap : ℝ},
      ShellBridge L3 MU3 NU3 τ cap →
      129 / 100 ≤ cap →
      ∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧ PU3 t = 0 ∧ phi L3 (τ * t) = τ * t ∧
        ∀ y : ℝ, 0 < y → y ≤ cap → phi L3 (τ * y) = τ * y → y = t) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L2' : Law Ω 2) {τ cap : ℝ},
      ShellBridge L2' ML2 NL2 τ cap →
      731 / 1000 ≤ cap →
      ∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧ PL2 t = 0 ∧ phi L2' (τ * t) = τ * t ∧
        ∀ y : ℝ, 0 < y → y ≤ cap → phi L2' (τ * y) = τ * y → y = t) := by
  refine ⟨?_, ⟨Core.T3.uniform_threshold, Core.T3.linear_threshold⟩, ?_, ?_, ?_⟩
  · intro Ω _ K L i hreg hs
    obtain ⟨δ, hδ, hnum, hbp⟩ := Core.T3.phase_transition (toCoreLaw L) i (toCoreRegular L i hreg) hs
    rw [← numerator_eq_core, ← mass_eq_core] at hnum
    have hmp : 0 < mass L δ := hreg.mass_pos δ hδ
    have hphi : phi L δ = δ := by
      unfold phi
      exact (div_eq_iff hmp.ne').mpr hnum
    exact ⟨δ, hδ, hmp, hphi, hnum, hbp⟩
  · intro Ω _ L2 τ cap hsb hup
    have hup' : ∀ t, cap < t → Core.T3.phi (toCoreLaw L2) (τ * t) ≤ τ * cap := by
      intro t ht
      rw [← phi_eq_core]
      exact hup t ht
    have hlt : ∀ t : ℝ, 0 < t → phi L2 (τ * t) < τ * t := by
      intro t ht
      rw [phi_eq_core]
      exact Core.T3.uniform_two_global (toCoreLaw L2) (toCoreShell L2 hsb) hup' t ht
    refine ⟨hlt, ?_⟩
    intro δ hδ
    have ht : 0 < δ / τ := div_pos hδ hsb.tau_pos
    have hmul : τ * (δ / τ) = δ := mul_div_cancel₀ δ hsb.tau_pos.ne'
    have hstrict := hlt (δ / τ) ht
    rw [hmul] at hstrict
    exact ne_of_lt hstrict
  · intro Ω _ L3 τ cap hsb hcap
    obtain ⟨t, h1, h2, hroot⟩ := Core.T3.uniform_three_bracket
    have htpos : 0 < t := by linarith
    have htcap : t ≤ cap := by linarith
    have hnu : Core.T3.NU3 t = t * Core.T3.MU3 t := by
      have hr := Core.T3.uniform_three_residual t
      rw [hroot] at hr
      linarith
    have hmu : 0 < Core.T3.MU3 t := by
      unfold Core.T3.MU3
      positivity
    have hfixed : phi L3 (τ * t) = τ * t := by
      rw [phi_eq_core]
      exact Core.T3.shell_fixed (toCoreLaw L3) (toCoreShell L3 hsb) htpos htcap hmu hnu
    refine ⟨t, h1, h2, hroot, hfixed, ?_⟩
    intro y hy hycap hfy
    unfold phi at hfy
    rw [hsb.mass_formula y hy hycap, hsb.numerator_formula y hy hycap] at hfy
    have hmuy : 0 < MU3 y := by unfold MU3; positivity
    have hdiv := (div_eq_iff hmuy.ne').mp hfy
    have htau := hsb.tau_pos
    have hnuy : Core.T3.NU3 y = y * Core.T3.MU3 y := by
      change τ * Core.T3.NU3 y = τ * y * Core.T3.MU3 y at hdiv
      nlinarith
    have hry := Core.T3.uniform_three_residual y
    have hpy : Core.T3.PU3 y = 0 := by nlinarith
    exact Core.T3.unique_positive_root Core.T3.PU3 Core.T3.PU3_strict y t hy htpos hpy hroot
  · intro Ω _ L2' τ cap hsb hcap
    obtain ⟨t, h1, h2, hroot⟩ := Core.T3.linear_two_bracket
    have htpos : 0 < t := by linarith
    have htcap : t ≤ cap := by linarith
    have hnl : Core.T3.NL2 t = t * Core.T3.ML2 t := by
      have hr := Core.T3.linear_two_residual t
      rw [hroot] at hr
      linarith
    have hml : 0 < Core.T3.ML2 t := by
      unfold Core.T3.ML2 Core.T3.oneMass Core.T3.twoMass
      positivity
    have hfixed : phi L2' (τ * t) = τ * t := by
      rw [phi_eq_core]
      exact Core.T3.shell_fixed (toCoreLaw L2') (toCoreShell L2' hsb) htpos htcap hml hnl
    refine ⟨t, h1, h2, hroot, hfixed, ?_⟩
    intro y hy hycap hfy
    unfold phi at hfy
    rw [hsb.mass_formula y hy hycap, hsb.numerator_formula y hy hycap] at hfy
    have hmly : 0 < ML2 y := by unfold ML2 oneMass twoMass; positivity
    have hdiv := (div_eq_iff hmly.ne').mp hfy
    have htau := hsb.tau_pos
    have hnly : Core.T3.NL2 y = y * Core.T3.ML2 y := by
      change τ * Core.T3.NL2 y = τ * y * Core.T3.ML2 y at hdiv
      nlinarith
    have hry := Core.T3.linear_two_residual y
    have hpy : Core.T3.PL2 y = 0 := by nlinarith
    exact Core.T3.unique_positive_root Core.T3.PL2 Core.T3.PL2_strict y t hy htpos hpy hroot

/-! ### Theorem 3: Baseline `2^[2]` Equilibrium & 4-Channel Single-Neologism Failure -/

private lemma massM_eq_core (z : ℝ) : massM z = Core.T4.M z := by
  unfold massM Core.T4.M
  by_cases h : cutoffP < z
  · have h' : Core.T4.p < z := h
    simp [h, h']
    rfl
  · have h' : ¬ Core.T4.p < z := h
    simp [h, h']

private lemma numN_eq_core (z : ℝ) : numN z = Core.T4.N z := by
  unfold numN Core.T4.N
  by_cases h : cutoffP < z
  · have h' : Core.T4.p < z := h
    simp [h, h']
    rfl
  · have h' : ¬ Core.T4.p < z := h
    simp [h, h']

private lemma silenceMass_eq_core (a w Q : ℝ) :
    silenceMass a w Q = Core.T4.silenceMass a w Q := by
  unfold silenceMass Core.T4.silenceMass
  rw [massM_eq_core, massM_eq_core]
  rfl

private lemma silenceNumerator_eq_core (a w Q : ℝ) :
    silenceNumerator a w Q = Core.T4.silenceNumerator a w Q := by
  unfold silenceNumerator Core.T4.silenceNumerator
  rw [numN_eq_core, massM_eq_core, numN_eq_core, massM_eq_core]
  rfl

private lemma hits_eq_core (x u q : ℝ) : hits x u q = Core.T4.hits x u q := by
  unfold hits Core.T4.hits
  by_cases h : u < q <;> simp [h]
  rfl

private lemma partialMass_eq_core (a w x q : ℝ) :
    partialMass a w x q = Core.T4.partialMass a w x q := by
  unfold partialMass Core.T4.partialMass
  rw [hits_eq_core, hits_eq_core]
  rfl

private lemma partialNumerator_eq_core (a w x q : ℝ) :
    partialNumerator a w x q = Core.T4.partialNumerator a w x q := by
  unfold partialNumerator Core.T4.partialNumerator
  rw [hits_eq_core, hits_eq_core]
  rfl

private lemma lowCost_eq_core (a : ℝ) : lowCost a = Core.T4.lowCost a := by
  unfold lowCost Core.T4.lowCost
  by_cases h : a = 0 <;> simp [h]

theorem hypercube_baseline_equilibrium_and_four_channel_neologism_failure :
    (5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
      63 + 11 * (cutoffP - 19 / 5) = cutoffP * (7 + (cutoffP - 19 / 5))) ∧
    (∀ a w : ℝ, Carbon a w →
      (1 - w) * a + w * 10 = priorTarget ∧
      max a (a - lowCost a) = a ∧
      max a (10 - 79 / 25) = cutoffB ∧
      a < cutoffB ∧ cutoffB < priorTarget ∧
      (∀ Q : ℝ, ¬ CredibleSilenceNeologism a w Q) ∧
      (∀ x₁ q : ℝ, ¬ CredibleCoord1Neologism a w x₁ q) ∧
      (∀ x₂ c₂ price₂ q : ℝ,
        ¬ CredibleCoord2Neologism (max price₂ (x₂ - c₂) + c₂ - x₂) q) ∧
      (∀ x₁ x₂ c₁ c₂ U Q : ℝ, ¬ CredibleFullNeologism x₁ x₂ c₁ c₂ U Q)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ q : ℝ, 0 < partialMass 0 (137 / 200) 11 q ∧
        -ε < partialNumerator 0 (137 / 200) 11 q / partialMass 0 (137 / 200) 11 q - q ∧
        partialNumerator 0 (137 / 200) 11 q / partialMass 0 (137 / 200) 11 q - q < 0) := by
  refine ⟨⟨Core.T4.p_equation, Core.T4.first_bayes⟩, ?_, ?_⟩
  · intro a w hc
    have hpar := Core.T4.carbon_parameters a w hc
    have hsec := Core.T4.second_coordinate a w hc
    refine ⟨hpar.2.2.2.2.1, ?_, hsec.2.1, hpar.2.2.2.2.2.1, hpar.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
    · rw [lowCost_eq_core]
      exact hsec.1
    · intro Q ⟨hm, hge⟩
      rw [silenceMass_eq_core] at hm hge
      rw [silenceNumerator_eq_core] at hge
      have hlt := (div_lt_iff₀ hm).mpr (Core.T4.silence_safe a w Q hc hm)
      linarith
    · intro x₁ q ⟨hx, hm, hge⟩
      rw [partialMass_eq_core] at hm hge
      rw [partialNumerator_eq_core] at hge
      have hlt := (div_lt_iff₀ hm).mpr (Core.T4.partial_one_safe a w x₁ q hc hx hm)
      linarith
    · intro x₂ c₂ price₂ q ⟨hr, hm, hge⟩
      rw [massM_eq_core] at hm hge
      rw [numN_eq_core] at hge
      have hlt := (div_lt_iff₀ hm).mpr (Core.T4.partial_two_safe q _ hr hm)
      linarith
    · intro x₁ x₂ c₁ c₂ U Q ⟨hopt, hent, hge⟩
      have hlt := Core.T4.full_safe x₁ x₂ c₁ c₂ U Q hopt hent
      linarith
  · intro ε hε
    obtain ⟨q, hm, h1, h2⟩ := Core.T4.no_uniform_gap ε hε
    rw [← partialMass_eq_core] at hm h1 h2
    rw [← partialNumerator_eq_core] at h1 h2
    exact ⟨q, hm, h1, h2⟩

/-! ### Theorem 4: Bayesian Menu-Neologism Stability & Constructive `2^[2]` Carbon Resolution -/

theorem bayesian_menu_neologism_stability_and_carbon_resolution :
    (∀ {Θ S : Type} [Fintype Θ]
      (weight val : Θ → ℝ) (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S),
      (∀ s, A s ≤ B s) →
      (∀ t, Optimal A (C t) (a t)) →
      IsBayesianMenuEquilibrium weight val C B b →
      (∀ t, NoBoundaryTie A B (C t) (b t)) →
      ∀ s : S, Improves A B s → (Pool b s).Nonempty →
        (StrictPool A B C a b s).Nonempty ∧
        StrictPool A B C a b s = Pool b s ∧
        bayesPoolMean weight val (StrictPool A B C a b s) = B s) ∧
    (∀ a w : ℝ, Carbon a w →
      (∀ t : CarbonType, 0 < carbonWeight a w t) ∧
      (∀ s : Fin 2, Improves carbonBaseMenu carbonPoolMenu s) ∧
      (∀ t : CarbonType, Optimal carbonBaseMenu (carbonMenuCost t) (carbonMenuChoice t)) ∧
      IsBayesianMenuEquilibrium (carbonWeight a w) (carbonVal a)
        carbonMenuCost carbonPoolMenu carbonMenuChoice ∧
      (∀ t : CarbonType, NoBoundaryTie carbonBaseMenu carbonPoolMenu
        (carbonMenuCost t) (carbonMenuChoice t)) ∧
      (∀ s : Fin 2,
        (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost
          carbonMenuChoice carbonMenuChoice s).Nonempty ∧
        bayesPoolMean (carbonWeight a w) (carbonVal a)
          (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost
            carbonMenuChoice carbonMenuChoice s) = carbonPoolMenu s)) ∧
    ((∀ s : Fin 3, tieA s ≤ tieB s) ∧
      Optimal tieA (fun _ => 0) 2 ∧
      Optimal tieB (fun _ => 0) 1 ∧
      Improves tieA tieB 1 ∧
      StrictPool tieA tieB (fun (_ : PUnit) (_ : Fin 3) => 0)
        (fun _ => 2) (fun _ => 1) 1 ≠ Pool (fun (_ : PUnit) => (1 : Fin 3)) 1) := by
  have hgen :
      ∀ {Θ S : Type} [Fintype Θ]
        (weight val : Θ → ℝ) (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S),
        (∀ s, A s ≤ B s) →
        (∀ t, Optimal A (C t) (a t)) →
        IsBayesianMenuEquilibrium weight val C B b →
        (∀ t, NoBoundaryTie A B (C t) (b t)) →
        ∀ s : S, Improves A B s → (Pool b s).Nonempty →
          (StrictPool A B C a b s).Nonempty ∧
          StrictPool A B C a b s = Pool b s ∧
          bayesPoolMean weight val (StrictPool A B C a b s) = B s := by
    intro Θ S _ weight val A B C a b hdom ha hbEq hnt s hs hne
    have heq : StrictPool A B C a b s = Pool b s :=
      Core.T5.pool_equality A B C a b hdom ha hbEq.1 hnt s hs
    refine ⟨by rwa [heq], heq, ?_⟩
    rw [heq]
    exact hbEq.2 s hne
  refine ⟨hgen, ?_, ?_⟩
  · intro a w hc
    obtain ⟨hp_lo, hp_hi⟩ := Core.T4.p_bounds
    have hpar := Core.T4.carbon_parameters a w hc
    have hw_pos : 0 < w := hpar.2.2.1
    have hw_lt : w < 1 := hpar.2.2.2.1
    have hmean_x2 : (1 - w) * a + w * 10 = priorTarget := hpar.2.2.2.2.1
    have hbt : cutoffB < priorTarget := hpar.2.2.2.2.2.2
    have hm_pos : ∀ r : Fin 3, 0 < carbonRegionMass r := by
      intro r
      fin_cases r <;> dsimp [carbonRegionMass, cutoffP] <;>
        unfold Core.T4.p at hp_lo hp_hi <;> linarith
    have hwt_pos : ∀ t : CarbonType, 0 < carbonWeight a w t := by
      rintro ⟨r, hi⟩
      dsimp [carbonWeight]
      cases hi
      · dsimp
        exact mul_pos (hm_pos r) (by linarith)
      · dsimp
        exact mul_pos (hm_pos r) hw_pos
    have himp : ∀ s : Fin 2, Improves carbonBaseMenu carbonPoolMenu s := by
      intro s
      fin_cases s <;> unfold Improves carbonBaseMenu carbonPoolMenu <;> linarith
    have hdom : ∀ s : Fin 2, carbonBaseMenu s ≤ carbonPoolMenu s :=
      fun s => (himp s).le
    have hopt_base : ∀ t : CarbonType,
        Optimal carbonBaseMenu (carbonMenuCost t) (carbonMenuChoice t) := by
      rintro ⟨r, hi⟩ s
      fin_cases r <;> fin_cases s <;>
        dsimp [carbonMenuChoice, carbonBaseMenu, carbonMenuCost, cutoffP] <;>
        unfold Core.T4.p at hp_lo hp_hi <;> linarith
    have hopt_pool : ∀ t : CarbonType,
        Optimal carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t) := by
      rintro ⟨r, hi⟩ s
      fin_cases r <;> fin_cases s <;>
        dsimp [carbonMenuChoice, carbonPoolMenu, carbonMenuCost, cutoffP] <;>
        unfold Core.T4.p at hp_lo hp_hi <;> linarith
    have huniq_pool : ∀ t : CarbonType, ∀ s : Fin 2,
        carbonPoolMenu s - carbonMenuCost t s =
          carbonPoolMenu (carbonMenuChoice t) - carbonMenuCost t (carbonMenuChoice t) →
          s = carbonMenuChoice t := by
      rintro ⟨r, hi⟩ s heq
      fin_cases r <;> fin_cases s <;>
        dsimp [carbonMenuChoice, carbonPoolMenu, carbonMenuCost, cutoffP] at heq ⊢ <;>
        unfold Core.T4.p at hp_lo hp_hi <;>
        first | rfl | linarith
    have hnt : ∀ t : CarbonType,
        NoBoundaryTie carbonBaseMenu carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t) :=
      fun t => Core.T5.unique_implies_no_boundary
        carbonBaseMenu carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t) (huniq_pool t)
    have hbayes_pool : ∀ s : Fin 2, (Pool carbonMenuChoice s).Nonempty →
        bayesPoolMean (carbonWeight a w) (carbonVal a) (Pool carbonMenuChoice s) =
          carbonPoolMenu s := by
      intro s _
      unfold bayesPoolMean
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      fin_cases s
      · change ((∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 0 then
                carbonWeight a w (r, hi) * carbonVal a (r, hi) else 0) /
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 0 then carbonWeight a w (r, hi) else 0)) =
          carbonPoolMenu 0
        have hden :
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 0 then carbonWeight a w (r, hi) else 0) =
            7 + (cutoffP - 19 / 5) := by
          rw [Fin.sum_univ_three]
          simp only [Fintype.sum_bool, Pool, Set.mem_ofPred_eq, carbonMenuChoice, carbonWeight,
            carbonRegionMass]
          norm_num
          ring
        have hnum :
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 0 then
                carbonWeight a w (r, hi) * carbonVal a (r, hi) else 0) =
            (cutoffP + priorTarget) * (7 + (cutoffP - 19 / 5)) := by
          rw [Fin.sum_univ_three]
          simp only [Fintype.sum_bool, Pool, Set.mem_ofPred_eq, carbonMenuChoice, carbonWeight,
            carbonRegionMass, carbonVal, carbonRegionX1]
          norm_num
          have hfb : 63 + 11 * (cutoffP - 19 / 5) = cutoffP * (7 + (cutoffP - 19 / 5)) :=
            Core.T4.first_bayes
          linear_combination hfb + (7 + (cutoffP - 19 / 5)) * hmean_x2
        have hden_pos : 0 < 7 + (cutoffP - 19 / 5) := by
          dsimp [cutoffP]
          unfold Core.T4.p at hp_lo
          linarith
        rw [hnum, hden]
        dsimp [carbonPoolMenu]
        exact mul_div_cancel_right₀ (cutoffP + priorTarget) hden_pos.ne'
      · change ((∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 1 then
                carbonWeight a w (r, hi) * carbonVal a (r, hi) else 0) /
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 1 then carbonWeight a w (r, hi) else 0)) =
          carbonPoolMenu 1
        have hden :
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 1 then carbonWeight a w (r, hi) else 0) =
            54 / 5 - cutoffP := by
          rw [Fin.sum_univ_three]
          simp only [Fintype.sum_bool, Pool, Set.mem_ofPred_eq, carbonMenuChoice, carbonWeight,
            carbonRegionMass]
          norm_num
          ring
        have hnum :
            (∑ r : Fin 3, ∑ hi : Bool,
              if (r, hi) ∈ Pool carbonMenuChoice 1 then
                carbonWeight a w (r, hi) * carbonVal a (r, hi) else 0) =
            (11 + priorTarget) * (54 / 5 - cutoffP) := by
          rw [Fin.sum_univ_three]
          simp only [Fintype.sum_bool, Pool, Set.mem_ofPred_eq, carbonMenuChoice, carbonWeight,
            carbonRegionMass, carbonVal, carbonRegionX1]
          norm_num
          linear_combination (54 / 5 - cutoffP) * hmean_x2
        have hden_pos : 0 < 54 / 5 - cutoffP := by
          dsimp [cutoffP]
          unfold Core.T4.p at hp_hi
          linarith
        rw [hnum, hden]
        dsimp [carbonPoolMenu]
        exact mul_div_cancel_right₀ (11 + priorTarget) hden_pos.ne'
    have hbEq : IsBayesianMenuEquilibrium (carbonWeight a w) (carbonVal a)
        carbonMenuCost carbonPoolMenu carbonMenuChoice := ⟨hopt_pool, hbayes_pool⟩
    refine ⟨hwt_pos, himp, hopt_base, hbEq, hnt, ?_⟩
    intro s
    have hpool_ne : (Pool carbonMenuChoice s).Nonempty := by
      fin_cases s
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(2, false), rfl⟩
    have hres := hgen (carbonWeight a w) (carbonVal a)
      carbonBaseMenu carbonPoolMenu carbonMenuCost carbonMenuChoice carbonMenuChoice
      hdom hopt_base hbEq hnt s (himp s) hpool_ne
    exact ⟨hres.1, hres.2.2⟩
  · have htc := Core.T5.tie_counterexample
    have hA : tieA = Core.T5.tieA := by
      funext s; unfold tieA Core.T5.tieA; rfl
    have hB : tieB = Core.T5.tieB := by
      funext s; unfold tieB Core.T5.tieB; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hA, hB]; exact htc.1
    · rw [hA]; exact htc.2.1
    · rw [hB]; exact htc.2.2.1
    · rw [hA, hB]; exact htc.2.2.2.1
    · intro heq
      have hmemP : PUnit.unit ∈ Pool (fun (_ : PUnit) => (1 : Fin 3)) 1 := rfl
      rw [← heq] at hmemP
      have hlt : tieA 2 - 0 < tieB 1 - 0 := hmemP.2
      rw [hA, hB] at hlt
      exact htc.2.2.2.2 (by linarith)

end MultiattrDisclosure
